module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_12795.SemidiscreteNonlinIBP
public import Papers.arxiv_1911_12795.WheelerDualityError

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sound Nonlinear Error Pairing Bounds (Eqs. (3.23)–(3.24) without Lemma 3.2)

Companion to `Papers.arxiv_1911_12795.SemidiscreteNonlinIBP`, proving the nonlinear flux
difference bound `abs_brokenNonlinDiffPair_error_le` shared by both the semidiscrete and fully
discrete error analyses of Danumjaya and Balaje (`arXiv:1911.12795v1`, Sections 3.2 and 4.2).

## Main declarations

* `abs_brokenNonlinDiffPair_error_le`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`, lines 656–703):
  - Eq. (3.23)–Eq. (3.24) (without the false inverse inequality Lemma 3.2):
    `abs_brokenNonlinDiffPair_error_le`.

## Formalization notes

* Eq. (3.24) (`main.tex`, lines 683–703): the paper invokes the false inverse inequality
  Lemma 3.2 on `∑_n [f(u^h) - f(u)] {θ(x_n)}` to claim `O(h^μ)` `L²` accuracy
  for all `β ≥ 3`. Replacing Lemma 3.2 by the broken polynomial inverse trace on `{θ}` and
  the projection `H^{μ-2}` energy bound on `[η]` proves `C (‖θ‖² + ‖θ‖_ℰ²)` plus
  `C h^{2μ + min 0 (β - 5)} ‖u‖_{H^s}²`, giving optimal `O(h^{μ - 2})` energy and
  `O(h^{μ + (β - 5)/2})` `L²` for `β ≥ 3`, and optimal `O(h^μ)` `L²` for `β ≥ 5`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Set
open scoped ContDiff ENNReal NNReal Topology

private lemma abs_nonlin_vol_error_le {N : ℕ} [NeZero N] {a b β σ₀ σ₁ s C_P M_f : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)
    (hCP_pos : 0 < C_P) (hMf : 0 ≤ M_f)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf'_bd : ∀ y, |f' y| ≤ M_f)
    (u_b η : BrokenHs hx s) (θ : BrokenHs hx s) (u_h : BrokenHs hx s)
    (hu_diff_eq : u_h - u_b = θ - η)
    (hθ_poinc : (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i θ).1 y) ^ 2) ≤
      C_P * rosenauEnergyNormSq hx β σ₀ σ₁ θ)
    (hθ_en_nn : 0 ≤ rosenauEnergyNormSq hx β σ₀ σ₁ θ) :
    |∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        (f (u_h.1 y) - f (u_b.1 y)) *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i θ).1 y| ≤
      M_f * (‖θ.1‖ ^ 2 + (C_P / 2) * rosenauEnergyNormSq hx β σ₀ σ₁ θ + ‖η.1‖ ^ 2) := by
  have hu_diff_L2 : ‖u_h.1 - u_b.1‖ ^ 2 ≤ 2 * ‖θ.1‖ ^ 2 + 2 * ‖η.1‖ ^ 2 := by
    have h1 : u_h.1 - u_b.1 = θ.1 - η.1 := congrArg Subtype.val hu_diff_eq
    rw [h1]
    have h2 : ‖θ.1 - η.1‖ ≤ ‖θ.1‖ + ‖η.1‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (θ.1 - η.1), norm_nonneg θ.1, norm_nonneg η.1,
      sq_nonneg (‖θ.1‖ - ‖η.1‖)]
  let A : Fin N → ℝ := fun i ↦ Real.sqrt (∫ y in Ioo (x i.castSucc) (x i.succ),
    (u_h.1 y - u_b.1 y) ^ 2)
  let B : Fin N → ℝ := fun i ↦ Real.sqrt (∫ y in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i θ).1 y) ^ 2)
  have hcell : ∀ i : Fin N, |∫ y in Ioo (x i.castSucc) (x i.succ),
      (f (u_h.1 y) - f (u_b.1 y)) *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i θ).1 y| ≤
      M_f * (A i * B i) := fun i ↦ by
    set dθ := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i θ).1
    set ed := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i (u_h - u_b)).1
    have hae_ed : (ed : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
        fun y ↦ u_h.1 y - u_b.1 y := by
      have h1 : (ed : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
          (u_h - u_b).1 := by
        dsimp only [ed]
        rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]
        exact brokenCell_value_ae_eq hx i (u_h - u_b)
      filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset (cell_subset_Ioo hx i)
        (Lp.coeFn_sub u_h.1 u_b.1)] with y hy1 hy2
      exact hy1.trans hy2
    have hae_le : (fun y ↦ |(f (u_h.1 y) - f (u_b.1 y)) * dθ y|) ≤ᵐ[
        volume.restrict (Ioo (x i.castSucc) (x i.succ))]
        fun y ↦ M_f * (|ed y| * |dθ y|) := by
      filter_upwards [hae_ed] with y hy
      rw [abs_mul, hy]
      exact (mul_le_mul_of_nonneg_right (mvt_lip_le hf hf'_bd (u_h.1 y) (u_b.1 y))
        (abs_nonneg _)).trans_eq (mul_assoc _ _ _)
    have hstep1 : |∫ y in Ioo (x i.castSucc) (x i.succ),
        (f (u_h.1 y) - f (u_b.1 y)) * dθ y| ≤
        M_f * ∫ y in Ioo (x i.castSucc) (x i.succ), |ed y| * |dθ y| := by
      refine abs_integral_le_integral_abs.trans ?_
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (((Lp.memLp ed).norm.integrable_mul (Lp.memLp dθ).norm).const_mul M_f) hae_le
    have hinner : ∫ y in Ioo (x i.castSucc) (x i.succ), |ed y| * |dθ y| =
        @inner ℝ _ _ |ed| |dθ| := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_abs ed, Lp.coeFn_abs dθ] with y hed hdθ
      rw [RCLike.inner_apply, conj_trivial, hed, hdθ, mul_comm]
    have hnorm_ed : ‖(|ed| : Lp ℝ 2 _)‖ = A i := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq |ed|]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_abs ed, hae_ed] with y h1 h2
      rw [h1, Real.norm_eq_abs, abs_abs, sq_abs, h2]
    have hnorm_dθ : ‖(|dθ| : Lp ℝ 2 _)‖ = B i := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq |dθ|]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_abs dθ] with y h1
      rw [h1, Real.norm_eq_abs, abs_abs, sq_abs]
    have hcs : ∫ y in Ioo (x i.castSucc) (x i.succ), |ed y| * |dθ y| ≤ A i * B i := by
      rw [hinner, ← hnorm_ed, ← hnorm_dθ]
      exact (le_abs_self _).trans (abs_real_inner_le_norm |ed| |dθ|)
    exact hstep1.trans (mul_le_mul_of_nonneg_left hcs hMf)
  have hAsq : ∑ i : Fin N, (A i) ^ 2 = ‖u_h.1 - u_b.1‖ ^ 2 := by
    have h_eq : ∀ i : Fin N, (A i) ^ 2 =
        ∫ y in Ioo (x i.castSucc) (x i.succ), ‖u_h.1 y - u_b.1 y‖ ^ 2 := fun i ↦ by
      dsimp [A]
      rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [sq_abs]
    simp_rw [h_eq]
    rw [← Lp.integral_norm_sq_eq_norm_sq (u_h.1 - u_b.1)]
    have hint : IntegrableOn (fun y ↦ ‖(u_h.1 - u_b.1) y‖ ^ 2) (Ioo a b) volume :=
      (Lp.memLp (u_h.1 - u_b.1)).integrable_sq.congr
        (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
    have hint2 : IntegrableOn (fun y ↦ ‖u_h.1 y - u_b.1 y‖ ^ 2) (Ioo a b) volume :=
      hint.congr_fun_ae (by filter_upwards [Lp.coeFn_sub u_h.1 u_b.1] with y hy; rw [hy]; rfl)
    have heq_ab : ∫ y in Ioo a b, ‖(u_h.1 - u_b.1) y‖ ^ 2 =
        ∫ y in Ioo a b, ‖u_h.1 y - u_b.1 y‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u_h.1 u_b.1] with y hy
      rw [hy]; rfl
    rw [heq_ab, ← setIntegral_congr_set (iUnion_cells_ae_eq_Ioo hx),
      ← sum_setIntegral_Ioo_eq_biUnion hx hint2]
  have hBsq : ∑ i : Fin N, (B i) ^ 2 = ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i θ).1 y) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_cs : |∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
      (f (u_h.1 y) - f (u_b.1 y)) *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i θ).1 y| ≤
      M_f * (Real.sqrt (‖u_h.1 - u_b.1‖ ^ 2) *
        Real.sqrt (C_P * rosenauEnergyNormSq hx β σ₀ σ₁ θ)) := by
    have habs : |∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        (f (u_h.1 y) - f (u_b.1 y)) *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i θ).1 y| ≤
        M_f * ∑ i : Fin N, A i * B i := by
      calc |∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
            (f (u_h.1 y) - f (u_b.1 y)) *
              wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i θ).1 y|
          ≤ ∑ i : Fin N, |∫ y in Ioo (x i.castSucc) (x i.succ),
              (f (u_h.1 y) - f (u_b.1 y)) *
                wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i θ).1 y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, M_f * (A i * B i) := Finset.sum_le_sum fun i _ ↦ hcell i
        _ = M_f * ∑ i : Fin N, A i * B i := (Finset.mul_sum ..).symm
    have hcs0 : ∑ i : Fin N, A i * B i ≤
        Real.sqrt (∑ i : Fin N, (A i) ^ 2) * Real.sqrt (∑ i : Fin N, (B i) ^ 2) :=
      (le_abs_self (∑ i : Fin N, A i * B i)).trans (finset_cs_abs_pair Finset.univ A B)
    rw [hAsq, hBsq] at hcs0
    have hle_B : Real.sqrt (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i θ).1 y) ^ 2) ≤
        Real.sqrt (C_P * rosenauEnergyNormSq hx β σ₀ σ₁ θ) := Real.sqrt_le_sqrt hθ_poinc
    exact habs.trans (mul_le_mul_of_nonneg_left
      (hcs0.trans (mul_le_mul_of_nonneg_left hle_B (Real.sqrt_nonneg _))) hMf)
  have hamgm : Real.sqrt (‖u_h.1 - u_b.1‖ ^ 2) *
      Real.sqrt (C_P * rosenauEnergyNormSq hx β σ₀ σ₁ θ) ≤
      (1 / 2 : ℝ) * ‖u_h.1 - u_b.1‖ ^ 2 +
        (C_P / 2) * rosenauEnergyNormSq hx β σ₀ σ₁ θ := by
    set r1 := Real.sqrt (‖u_h.1 - u_b.1‖ ^ 2)
    set r2 := Real.sqrt (C_P * rosenauEnergyNormSq hx β σ₀ σ₁ θ)
    have hr1 : r1 ^ 2 = ‖u_h.1 - u_b.1‖ ^ 2 := Real.sq_sqrt (sq_nonneg _)
    have hr2 : r2 ^ 2 = C_P * rosenauEnergyNormSq hx β σ₀ σ₁ θ :=
      Real.sq_sqrt (mul_nonneg hCP_pos.le hθ_en_nn)
    have hsq : 0 ≤ (r1 - r2) ^ 2 := sq_nonneg _
    linarith [show (r1 - r2) ^ 2 = r1 ^ 2 - 2 * (r1 * r2) + r2 ^ 2 by ring]
  have hfin : (1 / 2 : ℝ) * ‖u_h.1 - u_b.1‖ ^ 2 +
      (C_P / 2) * rosenauEnergyNormSq hx β σ₀ σ₁ θ ≤
      ‖θ.1‖ ^ 2 + (C_P / 2) * rosenauEnergyNormSq hx β σ₀ σ₁ θ + ‖η.1‖ ^ 2 := by
    linarith [hu_diff_L2]
  exact hsum_cs.trans (mul_le_mul_of_nonneg_left (hamgm.trans hfin) hMf)

private lemma sq_lip_single_le {M f1 g1 x1 y1 : ℝ} (hM : 0 ≤ M)
    (h1 : |f1 - g1| ≤ M * |x1 - y1|) :
    (f1 - g1) ^ 2 ≤ 2 * M ^ 2 * (x1 ^ 2 + y1 ^ 2) := by
  have ha : |f1 - g1| ≤ M * (|x1| + |y1|) :=
    h1.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) hM)
  have hpow := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs, mul_pow] at hpow
  have h2xy : (|x1| + |y1|) ^ 2 ≤ 2 * (x1 ^ 2 + y1 ^ 2) := by
    nlinarith only [sq_nonneg (|x1| - |y1|), sq_abs x1, sq_abs y1]
  exact (hpow.trans (mul_le_mul_of_nonneg_left h2xy (sq_nonneg M))).trans_eq (by ring)

private lemma sq_lip_sum_le {M f1 g1 f2 g2 x1 y1 x2 y2 : ℝ} (hM : 0 ≤ M)
    (h1 : |f1 - g1| ≤ M * |x1 - y1|) (h2 : |f2 - g2| ≤ M * |x2 - y2|) :
    ((1 / 2 : ℝ) * ((f1 - g1) + (f2 - g2))) ^ 2 ≤
      2 * M ^ 2 * ((1 / 2 : ℝ) * (x1 ^ 2 + x2 ^ 2) + (1 / 2 : ℝ) * (y1 ^ 2 + y2 ^ 2)) := by
  have h1sq := sq_lip_single_le hM h1
  have h2sq := sq_lip_single_le hM h2
  have havg : ((1 / 2 : ℝ) * ((f1 - g1) + (f2 - g2))) ^ 2 ≤
      (1 / 2 : ℝ) * ((f1 - g1) ^ 2 + (f2 - g2) ^ 2) := by
    nlinarith only [sq_nonneg ((f1 - g1) - (f2 - g2))]
  calc ((1 / 2 : ℝ) * ((f1 - g1) + (f2 - g2))) ^ 2
      ≤ (1 / 2 : ℝ) * ((f1 - g1) ^ 2 + (f2 - g2) ^ 2) := havg
    _ ≤ (1 / 2 : ℝ) * (2 * M ^ 2 * (x1 ^ 2 + y1 ^ 2) + 2 * M ^ 2 * (x2 ^ 2 + y2 ^ 2)) := by
        linarith only [h1sq, h2sq]
    _ = 2 * M ^ 2 * ((1 / 2 : ℝ) * (x1 ^ 2 + x2 ^ 2) + (1 / 2 : ℝ) * (y1 ^ 2 + y2 ^ 2)) := by ring

private lemma abs_nonlin_bdry_avg_jump_error_le {N : ℕ} [NeZero N]
    {a b γ β σ₀ σ₁ s μ K_bm C_tr C_L2 C_H1 M_f : ℝ} {k : ℕ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)
    (hγ : IsQuasiUniform hx γ) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s)
    (hCtr_nn : 0 ≤ C_tr) (hKbm_nn : 0 ≤ K_bm) (hCL2_nn : 0 ≤ C_L2) (hCH1_nn : 0 ≤ C_H1)
    (hMf : 0 ≤ M_f)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf'_bd : ∀ y, |f' y| ≤ M_f)
    (u : IntervalHs a b s) (u_h : BrokenHsPolySpace hx s k) (θ : BrokenHsPolySpace hx s k)
    (u_b η : BrokenHs hx s) (hu_diff_eq : u_h.1 - u_b = θ.1 - η)
    (hbm_le : (meshSize hx) ^ (β - 1) ≤ K_bm)
    (hθ_tr : ∑ n : Fin (N + 1), (nodeAvg hx 0 n θ.1) ^ 2 ≤
      C_tr * (meshSize hx)⁻¹ * ‖θ.1.1‖ ^ 2)
    (hθ_tr_j : ∑ n : Fin (N + 1), (nodeJump hx 0 n θ.1) ^ 2 ≤
      C_tr * (meshSize hx)⁻¹ * ‖θ.1.1‖ ^ 2)
    (hη_l2 : ‖η.1‖ ^ 2 ≤ C_L2 * (meshSize hx) ^ (2 * μ) * intervalHsNormSq u)
    (hη_h1 : (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i η).1 y) ^ 2) ≤
      C_H1 * (meshSize hx) ^ (2 * (μ - 1)) * intervalHsNormSq u)
    (hθ_en_nn : 0 ≤ rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) :
    |∑ n : Fin (N + 1),
      (if hn0 : n.1 = 0 then
        (f (brokenTraceRight hx 0 0 (NeZero.pos N) u_h.1) -
          f (brokenTraceRight hx 0 0 (NeZero.pos N) u_b)) * nodeJump hx 0 0 θ.1
       else if hnN : n.1 < N then
        ((1 / 2 : ℝ) *
          ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
            f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b)) +
           (f (brokenTraceRight hx 0 n hnN u_h.1) -
            f (brokenTraceRight hx 0 n hnN u_b)))) * nodeJump hx 0 n θ.1
       else
        (f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_h.1) -
          f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_b)) *
          nodeJump hx 0 (Fin.last N) θ.1)| ≤
      M_f * ((2 * (K_bm / σ₀) * C_tr) * ‖θ.1.1‖ ^ 2 +
        ((2 * (K_bm / σ₀) + 1 / 2) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) +
        (K_bm / σ₀ * (4 * γ * C_L2 + 4 * C_H1)) *
          (meshSize hx) ^ (2 * μ) * intervalHsNormSq u) := by
  set h := meshSize hx
  have hh : 0 < h := meshSize_pos hx
  have hγ_pos := hγ.pos
  have hE_u_nn := intervalHsNormSq_nonneg u
  let avgDiff : Fin (N + 1) → ℝ := fun n ↦
    if hn0 : n.1 = 0 then
      f (brokenTraceRight hx 0 0 (NeZero.pos N) u_h.1) -
        f (brokenTraceRight hx 0 0 (NeZero.pos N) u_b)
    else if hnN : n.1 < N then
      (1 / 2 : ℝ) *
        ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
          f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b)) +
         (f (brokenTraceRight hx 0 n hnN u_h.1) -
          f (brokenTraceRight hx 0 n hnN u_b)))
    else
      f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_h.1) -
        f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_b)
  have hsum_eq : (∑ n : Fin (N + 1),
      if hn0 : n.1 = 0 then
        (f (brokenTraceRight hx 0 0 (NeZero.pos N) u_h.1) -
          f (brokenTraceRight hx 0 0 (NeZero.pos N) u_b)) * nodeJump hx 0 0 θ.1
      else if hnN : n.1 < N then
        ((1 / 2 : ℝ) *
          ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
            f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b)) +
           (f (brokenTraceRight hx 0 n hnN u_h.1) -
            f (brokenTraceRight hx 0 n hnN u_b)))) * nodeJump hx 0 n θ.1
      else
        (f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_h.1) -
          f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_b)) *
          nodeJump hx 0 (Fin.last N) θ.1) =
      ∑ n : Fin (N + 1), avgDiff n * nodeJump hx 0 n θ.1 :=
    Finset.sum_congr rfl fun n _ ↦ by
      dsimp [avgDiff]
      by_cases hn0 : n.1 = 0
      · have hneq : n = 0 := Fin.ext hn0; subst hneq; simp
      · by_cases hnN : n.1 < N
        · simp only [hn0, hnN, ↓reduceDIte]
        · have hneq : n = Fin.last N := Fin.ext (by rw [Fin.val_last]; have := n.2; omega)
          subst hneq; simp [NeZero.ne N]
  rw [hsum_eq]
  have hcs := finset_cs_abs_pair Finset.univ avgDiff (fun n ↦ nodeJump hx 0 n θ.1)
  have havgDiff_sq : ∑ n : Fin (N + 1), (avgDiff n) ^ 2 ≤
      2 * M_f ^ 2 * (2 * C_tr * h⁻¹ * ‖θ.1.1‖ ^ 2 +
        4 * γ * h⁻¹ * ‖η.1‖ ^ 2 +
        4 * h * ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i η).1 y) ^ 2) := by
    have hterm_le : ∀ n : Fin (N + 1), (avgDiff n) ^ 2 ≤
        2 * M_f ^ 2 *
          ((if hn0 : n.1 = 0 then (brokenTraceRight hx 0 0 (NeZero.pos N) θ.1) ^ 2
            else if hnN : n.1 < N then
              (1 / 2 : ℝ) * ((brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) θ.1) ^ 2 +
                (brokenTraceRight hx 0 n hnN θ.1) ^ 2)
            else (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) θ.1) ^ 2) +
           (if hn0 : n.1 = 0 then (brokenTraceRight hx 0 0 (NeZero.pos N) η) ^ 2
            else if hnN : n.1 < N then
              (1 / 2 : ℝ) * ((brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) η) ^ 2 +
                (brokenTraceRight hx 0 n hnN η) ^ 2)
            else (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) η) ^ 2)) := fun n ↦ by
      dsimp [avgDiff]
      have he_sub : u_h.1 - u_b = θ.1 - η := hu_diff_eq
      by_cases hn0 : n.1 = 0
      · have hneq : n = 0 := Fin.ext hn0; subst hneq
        simp only [Fin.val_zero, ↓reduceDIte]
        have hmv := mvt_lip_le hf hf'_bd
          (brokenTraceRight hx 0 0 (NeZero.pos N) u_h.1)
          (brokenTraceRight hx 0 0 (NeZero.pos N) u_b)
        have hdif : brokenTraceRight hx 0 0 (NeZero.pos N) u_h.1 -
            brokenTraceRight hx 0 0 (NeZero.pos N) u_b =
            brokenTraceRight hx 0 0 (NeZero.pos N) θ.1 -
            brokenTraceRight hx 0 0 (NeZero.pos N) η := by
          rw [← map_sub, ← map_sub, he_sub]
        rw [hdif] at hmv
        exact sq_lip_single_le hMf hmv
      · by_cases hnN : n.1 < N
        · simp only [hn0, hnN, ↓reduceDIte]
          have hmL := mvt_lip_le hf hf'_bd
            (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1)
            (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b)
          have hmR := mvt_lip_le hf hf'_bd
            (brokenTraceRight hx 0 n hnN u_h.1) (brokenTraceRight hx 0 n hnN u_b)
          have hdL : brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1 -
              brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b =
              brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) θ.1 -
              brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) η := by
            rw [← map_sub, ← map_sub, he_sub]
          have hdR : brokenTraceRight hx 0 n hnN u_h.1 -
              brokenTraceRight hx 0 n hnN u_b =
              brokenTraceRight hx 0 n hnN θ.1 - brokenTraceRight hx 0 n hnN η := by
            rw [← map_sub, ← map_sub, he_sub]
          rw [hdL] at hmL
          rw [hdR] at hmR
          exact sq_lip_sum_le hMf hmL hmR
        · have hneq : n = Fin.last N := Fin.ext (by rw [Fin.val_last]; have := n.2; omega)
          subst hneq
          simp only [Fin.val_last, NeZero.ne N, lt_self_iff_false, ↓reduceDIte]
          have hmL := mvt_lip_le hf hf'_bd
            (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_h.1)
            (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_b)
          have hdL : brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_h.1 -
              brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_b =
              brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) θ.1 -
              brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) η := by
            rw [← map_sub, ← map_sub, he_sub]
          rw [hdL] at hmL
          exact sq_lip_single_le hMf hmL
    have hθ_node_sum : (∑ n : Fin (N + 1),
        (if hn0 : n.1 = 0 then (brokenTraceRight hx 0 0 (NeZero.pos N) θ.1) ^ 2
         else if hnN : n.1 < N then
           (1 / 2 : ℝ) * ((brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) θ.1) ^ 2 +
             (brokenTraceRight hx 0 n hnN θ.1) ^ 2)
         else (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) θ.1) ^ 2)) ≤
        2 * C_tr * h⁻¹ * ‖θ.1.1‖ ^ 2 := by
      have hnode_le2 : ∀ n : Fin (N + 1),
          (if hn0 : n.1 = 0 then (brokenTraceRight hx 0 0 (NeZero.pos N) θ.1) ^ 2
           else if hnN : n.1 < N then
             (1 / 2 : ℝ) * ((brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) θ.1) ^ 2 +
               (brokenTraceRight hx 0 n hnN θ.1) ^ 2)
           else (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) θ.1) ^ 2) ≤
          (nodeAvg hx 0 n θ.1) ^ 2 + (nodeJump hx 0 n θ.1) ^ 2 := by
        intro n
        by_cases hn0 : n.1 = 0
        · have hneq : n = 0 := Fin.ext hn0; subst hneq
          simp only [Fin.val_zero, ↓reduceDIte, nodeAvg_zero_node, nodeJump_zero_node, neg_sq]
          linarith [sq_nonneg (brokenTraceRight hx 0 0 (NeZero.pos N) θ.1)]
        · by_cases hnN : n.1 < N
          · simp only [hn0, hnN, ↓reduceDIte, nodeAvg_def, nodeJump_def,
              LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul]
            set L := brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) θ.1
            set R := brokenTraceRight hx 0 n hnN θ.1
            nlinarith only [sq_nonneg (L - R)]
          · have hneq : n = Fin.last N := Fin.ext (by rw [Fin.val_last]; have := n.2; omega)
            subst hneq
            simp only [Fin.val_last, NeZero.ne N, lt_self_iff_false, ↓reduceDIte,
              nodeAvg_last_node, nodeJump_last_node]
            linarith [sq_nonneg (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) θ.1)]
      calc ∑ n : Fin (N + 1),
            (if hn0 : n.1 = 0 then (brokenTraceRight hx 0 0 (NeZero.pos N) θ.1) ^ 2
             else if hnN : n.1 < N then
               (1 / 2 : ℝ) * ((brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) θ.1) ^ 2 +
                 (brokenTraceRight hx 0 n hnN θ.1) ^ 2)
             else (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) θ.1) ^ 2)
          ≤ ∑ n : Fin (N + 1), ((nodeAvg hx 0 n θ.1) ^ 2 + (nodeJump hx 0 n θ.1) ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ hnode_le2 n
        _ = ∑ n, (nodeAvg hx 0 n θ.1) ^ 2 + ∑ n, (nodeJump hx 0 n θ.1) ^ 2 :=
            Finset.sum_add_distrib
        _ ≤ C_tr * h⁻¹ * ‖θ.1.1‖ ^ 2 + C_tr * h⁻¹ * ‖θ.1.1‖ ^ 2 := add_le_add hθ_tr hθ_tr_j
        _ = 2 * C_tr * h⁻¹ * ‖θ.1.1‖ ^ 2 := by ring
    have hη_node_sum := node_trace_sq_sum_le_broken_H1 hx hγ hs η
    let fθ : Fin (N + 1) → ℝ := fun n ↦
      if hn0 : n.1 = 0 then (brokenTraceRight hx 0 0 (NeZero.pos N) θ.1) ^ 2
      else if hnN : n.1 < N then
        (1 / 2 : ℝ) * ((brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) θ.1) ^ 2 +
          (brokenTraceRight hx 0 n hnN θ.1) ^ 2)
      else (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) θ.1) ^ 2
    let fη : Fin (N + 1) → ℝ := fun n ↦
      if hn0 : n.1 = 0 then (brokenTraceRight hx 0 0 (NeZero.pos N) η) ^ 2
      else if hnN : n.1 < N then
        (1 / 2 : ℝ) * ((brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) η) ^ 2 +
          (brokenTraceRight hx 0 n hnN η) ^ 2)
      else (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) η) ^ 2
    calc ∑ n : Fin (N + 1), (avgDiff n) ^ 2
        ≤ ∑ n : Fin (N + 1), 2 * M_f ^ 2 * (fθ n + fη n) :=
          Finset.sum_le_sum fun n _ ↦ hterm_le n
      _ = 2 * M_f ^ 2 * ((∑ n : Fin (N + 1), fθ n) + ∑ n : Fin (N + 1), fη n) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * M_f ^ 2 * (2 * C_tr * h⁻¹ * ‖θ.1.1‖ ^ 2 +
            (4 * γ * h⁻¹ * ‖η.1‖ ^ 2 +
             4 * h * ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
               (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1
                 (brokenCell hx i η).1 y) ^ 2)) := by
          gcongr
      _ = _ := by ring
  have hjmp_bd : ∑ n : Fin (N + 1), (nodeJump hx 0 n θ.1) ^ 2 ≤
      (h ^ β / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 := by
    have h1 : ∑ n : Fin (N + 1), (σ₀ / h ^ β) * (nodeJump hx 0 n θ.1) ^ 2 ≤
        rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 := by
      rw [rosenauEnergyNormSq_def]
      have hvol_nn : 0 ≤ ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i θ.1).1 y) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hsum_le : ∑ n : Fin (N + 1), σ₀ / h ^ β * (nodeJump hx 0 n θ.1) ^ 2 ≤
          ∑ n : Fin (N + 1), (σ₀ / h ^ β * (nodeJump hx 0 n θ.1) ^ 2 +
            σ₁ / h * (nodeJump hx 1 n θ.1) ^ 2) :=
        Finset.sum_le_sum fun n _ ↦ le_add_of_nonneg_right (by positivity)
      linarith
    rw [← Finset.mul_sum] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ h ^ β / σ₀ by positivity)
    have hid : (h ^ β / σ₀) * (σ₀ / h ^ β) = 1 := by
      have hp := (Real.rpow_pos_of_pos hh β).ne'
      calc (h ^ β / σ₀) * (σ₀ / h ^ β) = (h ^ β * σ₀) / (σ₀ * h ^ β) := div_mul_div_comm ..
        _ = 1 := (div_eq_one_iff_eq (mul_ne_zero hσ₀.ne' hp)).mpr (mul_comm _ _)
    rwa [← mul_assoc, hid, one_mul] at hmul
  have hpow_split : h ^ β * h⁻¹ = h ^ (β - 1) := by
    rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; ring_nf
  have hpow_mul1 : h ^ β * h = h ^ (β - 1) * h ^ (2 : ℝ) := by
    have h1 : h ^ β * h = h ^ (β + 1) := by
      conv_lhs => arg 2; rw [← Real.rpow_one h]
      rw [← Real.rpow_add hh]
    have h2 : h ^ (β - 1) * h ^ (2 : ℝ) = h ^ (β + 1) := by
      rw [← Real.rpow_add hh]; ring_nf
    rw [h1, h2]
  have hA_fin : (∑ n : Fin (N + 1), (avgDiff n) ^ 2) * (h ^ β / σ₀) ≤
      M_f ^ 2 * (4 * (K_bm / σ₀) * C_tr * ‖θ.1.1‖ ^ 2 +
        2 * (K_bm / σ₀) * (4 * γ * C_L2 + 4 * C_H1) * h ^ (2 * μ) * intervalHsNormSq u) := by
    have h1 := mul_le_mul_of_nonneg_right havgDiff_sq (show (0 : ℝ) ≤ h ^ β / σ₀ by positivity)
    have hsub2 : h ^ (2 : ℝ) * h ^ (2 * (μ - 1)) = h ^ (2 * μ) := by
      rw [← Real.rpow_add hh]; ring_nf
    have h_inner : 2 * M_f ^ 2 * (2 * C_tr * h⁻¹ * ‖θ.1.1‖ ^ 2 + 4 * γ * h⁻¹ * ‖η.1‖ ^ 2 +
        4 * h * ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i η).1 y) ^ 2) *
        (h ^ β / σ₀) ≤
        M_f ^ 2 * (4 * (K_bm / σ₀) * C_tr * ‖θ.1.1‖ ^ 2 +
          2 * (K_bm / σ₀) * (4 * γ * C_L2 * h ^ (2 * μ) * intervalHsNormSq u +
            4 * C_H1 * h ^ (2 * μ) * intervalHsNormSq u)) := by
      have hh1_le : h⁻¹ * (h ^ β / σ₀) ≤ K_bm / σ₀ := by
        rw [mul_div_assoc', mul_comm h⁻¹ _, hpow_split]
        exact div_le_div_of_nonneg_right hbm_le hσ₀.le
      have h_t1 : 2 * C_tr * h⁻¹ * ‖θ.1.1‖ ^ 2 * (h ^ β / σ₀) ≤
          2 * (K_bm / σ₀) * C_tr * ‖θ.1.1‖ ^ 2 := by
        calc 2 * C_tr * h⁻¹ * ‖θ.1.1‖ ^ 2 * (h ^ β / σ₀)
            = (h⁻¹ * (h ^ β / σ₀)) * (2 * C_tr * ‖θ.1.1‖ ^ 2) := by ring
          _ ≤ (K_bm / σ₀) * (2 * C_tr * ‖θ.1.1‖ ^ 2) := by gcongr
          _ = 2 * (K_bm / σ₀) * C_tr * ‖θ.1.1‖ ^ 2 := by ring
      have h_t2 : 4 * γ * h⁻¹ * ‖η.1‖ ^ 2 * (h ^ β / σ₀) ≤
          (K_bm / σ₀) * (4 * γ * C_L2 * h ^ (2 * μ) * intervalHsNormSq u) := by
        calc 4 * γ * h⁻¹ * ‖η.1‖ ^ 2 * (h ^ β / σ₀)
            = (h⁻¹ * (h ^ β / σ₀)) * (4 * γ * ‖η.1‖ ^ 2) := by ring
          _ ≤ (K_bm / σ₀) * (4 * γ * (C_L2 * h ^ (2 * μ) * intervalHsNormSq u)) := by gcongr
          _ = (K_bm / σ₀) * (4 * γ * C_L2 * h ^ (2 * μ) * intervalHsNormSq u) := by ring
      have h_t3 : 4 * h * (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i η).1 y) ^ 2) *
          (h ^ β / σ₀) ≤
          (K_bm / σ₀) * (4 * C_H1 * h ^ (2 * μ) * intervalHsNormSq u) := by
        calc 4 * h * (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
            (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i η).1 y) ^ 2) *
            (h ^ β / σ₀)
            = (h ^ (β - 1) / σ₀) * (4 * h ^ (2 : ℝ) *
                (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
                  (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1
                    (brokenCell hx i η).1 y) ^ 2)) := by
              rw [show (4 : ℝ) * h * _ * (h ^ β / σ₀) =
                  ((h ^ β * h) / σ₀) * (4 * ∑ i : Fin N, _) by ring,
                hpow_mul1]; ring
          _ ≤ (K_bm / σ₀) *
                (4 * h ^ (2 : ℝ) * (C_H1 * h ^ (2 * (μ - 1)) * intervalHsNormSq u)) := by
              gcongr
          _ = (K_bm / σ₀) *
                (4 * C_H1 * (h ^ (2 : ℝ) * h ^ (2 * (μ - 1))) * intervalHsNormSq u) := by
              ring
          _ = (K_bm / σ₀) * (4 * C_H1 * h ^ (2 * μ) * intervalHsNormSq u) := by rw [hsub2]
      have hsum_inner := add_le_add (add_le_add h_t1 h_t2) h_t3
      have hmul2 := mul_le_mul_of_nonneg_left hsum_inner (show (0 : ℝ) ≤ 2 * M_f ^ 2 by positivity)
      calc 2 * M_f ^ 2 * (2 * C_tr * h⁻¹ * ‖θ.1.1‖ ^ 2 + 4 * γ * h⁻¹ * ‖η.1‖ ^ 2 +
              4 * h * ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
                (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1
                  (brokenCell hx i η).1 y) ^ 2) *
            (h ^ β / σ₀)
          = 2 * M_f ^ 2 * (2 * C_tr * h⁻¹ * ‖θ.1.1‖ ^ 2 * (h ^ β / σ₀) +
              4 * γ * h⁻¹ * ‖η.1‖ ^ 2 * (h ^ β / σ₀) +
              4 * h * (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
                (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1
                  (brokenCell hx i η).1 y) ^ 2) *
                (h ^ β / σ₀)) := by ring
        _ ≤ 2 * M_f ^ 2 * (2 * (K_bm / σ₀) * C_tr * ‖θ.1.1‖ ^ 2 +
              K_bm / σ₀ * (4 * γ * C_L2 * h ^ (2 * μ) * intervalHsNormSq u) +
              K_bm / σ₀ * (4 * C_H1 * h ^ (2 * μ) * intervalHsNormSq u)) := hmul2
        _ = M_f ^ 2 * (4 * (K_bm / σ₀) * C_tr * ‖θ.1.1‖ ^ 2 +
              2 * (K_bm / σ₀) * (4 * γ * C_L2 * h ^ (2 * μ) * intervalHsNormSq u +
                4 * C_H1 * h ^ (2 * μ) * intervalHsNormSq u)) := by ring
    exact h1.trans (h_inner.trans_eq (by ring))
  have hprod_sqrt : Real.sqrt (∑ n : Fin (N + 1), (avgDiff n) ^ 2) *
      Real.sqrt (∑ n : Fin (N + 1), (nodeJump hx 0 n θ.1) ^ 2) ≤
      M_f * (Real.sqrt (4 * (K_bm / σ₀) * C_tr * ‖θ.1.1‖ ^ 2 +
        2 * (K_bm / σ₀) * (4 * γ * C_L2 + 4 * C_H1) * h ^ (2 * μ) * intervalHsNormSq u) *
        Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1)) := by
    have heq_s : Real.sqrt (∑ n, (avgDiff n) ^ 2) * Real.sqrt (∑ n, (nodeJump hx 0 n θ.1) ^ 2) ≤
        Real.sqrt ((∑ n, (avgDiff n) ^ 2) * (h ^ β / σ₀)) *
          Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) := by
      have hB1 : Real.sqrt (∑ n, (nodeJump hx 0 n θ.1) ^ 2) ≤
          Real.sqrt (h ^ β / σ₀) * Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hjmp_bd
      calc Real.sqrt (∑ n, (avgDiff n) ^ 2) * Real.sqrt (∑ n, (nodeJump hx 0 n θ.1) ^ 2)
          ≤ Real.sqrt (∑ n, (avgDiff n) ^ 2) *
              (Real.sqrt (h ^ β / σ₀) * Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1)) :=
            mul_le_mul_of_nonneg_left hB1 (Real.sqrt_nonneg _)
        _ = (Real.sqrt (∑ n, (avgDiff n) ^ 2) * Real.sqrt (h ^ β / σ₀)) *
              Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) := by ring
        _ = Real.sqrt ((∑ n, (avgDiff n) ^ 2) * (h ^ β / σ₀)) *
              Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) := by
            rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine heq_s.trans ?_
    have hA_rt : Real.sqrt ((∑ n, (avgDiff n) ^ 2) * (h ^ β / σ₀)) ≤
        M_f * Real.sqrt (4 * (K_bm / σ₀) * C_tr * ‖θ.1.1‖ ^ 2 +
          2 * (K_bm / σ₀) * (4 * γ * C_L2 + 4 * C_H1) * h ^ (2 * μ) * intervalHsNormSq u) := by
      rw [← Real.sqrt_sq hMf, ← Real.sqrt_mul (sq_nonneg M_f)]
      exact Real.sqrt_le_sqrt hA_fin
    calc Real.sqrt ((∑ n, (avgDiff n) ^ 2) * (h ^ β / σ₀)) *
          Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1)
        ≤ (M_f * Real.sqrt _) * Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) :=
          mul_le_mul_of_nonneg_right hA_rt (Real.sqrt_nonneg _)
      _ = _ := by ring
  set Q1 := 4 * (K_bm / σ₀) * C_tr * ‖θ.1.1‖ ^ 2 +
    2 * (K_bm / σ₀) * (4 * γ * C_L2 + 4 * C_H1) * h ^ (2 * μ) * intervalHsNormSq u
  have hQ1_nn : 0 ≤ Q1 := by
    have : 0 ≤ h ^ (2 * μ) := Real.rpow_nonneg hh.le _
    positivity
  have hamgm : Real.sqrt Q1 * Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) ≤
      (1 / 2 : ℝ) * Q1 + (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 := by
    set r1 := Real.sqrt Q1
    set r2 := Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1)
    have hr1 : r1 ^ 2 = Q1 := Real.sq_sqrt hQ1_nn
    have hr2 : r2 ^ 2 = rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 := Real.sq_sqrt hθ_en_nn
    have hsq : 0 ≤ (r1 - r2) ^ 2 := sq_nonneg _
    linarith [show (r1 - r2) ^ 2 = r1 ^ 2 - 2 * (r1 * r2) + r2 ^ 2 by ring]
  have hQ1_sim : (1 / 2 : ℝ) * Q1 + (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 ≤
      (2 * (K_bm / σ₀) * C_tr) * ‖θ.1.1‖ ^ 2 +
        ((2 * (K_bm / σ₀) + 1 / 2) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) +
        (K_bm / σ₀ * (4 * γ * C_L2 + 4 * C_H1)) * h ^ (2 * μ) * intervalHsNormSq u := by
    dsimp [Q1]
    have h_pos2 : 0 ≤ 2 * (K_bm / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 := by positivity
    linarith
  exact hcs.trans (hprod_sqrt.trans (mul_le_mul_of_nonneg_left (hamgm.trans hQ1_sim) hMf))

private lemma abs_nonlin_bdry_jump_avg_error_le {N : ℕ} [NeZero N]
    {a b β σ₀ σ₁ s μ K_bm K_b3 C_tr C_en M_f : ℝ} {k : ℕ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s)
    (hCtr_nn : 0 ≤ C_tr) (hKbm_nn : 0 ≤ K_bm) (h1_b3 : 1 ≤ K_b3) (hCen_nn : 0 ≤ C_en)
    (hMf : 0 ≤ M_f)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf'_bd : ∀ y, |f' y| ≤ M_f)
    (u : IntervalHs a b s) (hu_cl : IsClamped (hx.lt_of_pos (NeZero.pos N)) u)
    (u_h : BrokenHsPolySpace hx s k) (θ : BrokenHsPolySpace hx s k)
    (u_b η : BrokenHs hx s) (hu_b_eq : u_b = brokenHsOfGlobal hx s u)
    (hu_diff_eq : u_h.1 - u_b = θ.1 - η)
    (hbm_le : (meshSize hx) ^ (β - 1) ≤ K_bm)
    (hθ_tr : ∑ n : Fin (N + 1), (nodeAvg hx 0 n θ.1) ^ 2 ≤
      C_tr * (meshSize hx)⁻¹ * ‖θ.1.1‖ ^ 2)
    (hη_en : rosenauEnergyNormSq hx β σ₀ σ₁ η ≤
      C_en * (meshSize hx) ^ (2 * (μ - 2)) * intervalHsNormSq u)
    (hθ_en_nn : 0 ≤ rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) :
    |∑ n : Fin (N + 1),
      (if hn0 : n.1 = 0 then (0 : ℝ)
       else if hnN : n.1 < N then
        ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
          f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b)) -
         (f (brokenTraceRight hx 0 n hnN u_h.1) -
          f (brokenTraceRight hx 0 n hnN u_b))) * nodeAvg hx 0 n θ.1
       else 0)| ≤
      M_f * ((C_tr * K_bm / σ₀ + C_tr / 2) * ‖θ.1.1‖ ^ 2 +
        (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 +
        (K_b3 / σ₀ * C_en) * (meshSize hx) ^ (2 * μ + (β - 5)) * intervalHsNormSq u) := by
  set h := meshSize hx
  have hh : 0 < h := meshSize_pos hx
  have hE_u_nn := intervalHsNormSq_nonneg u
  have hη_en_nn := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le η
  let jmpDiff : Fin (N + 1) → ℝ := fun n ↦
    if hn0 : n.1 = 0 then 0
    else if hnN : n.1 < N then
      (f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
        f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b)) -
       (f (brokenTraceRight hx 0 n hnN u_h.1) -
        f (brokenTraceRight hx 0 n hnN u_b))
    else 0
  have hsum_eq : (∑ n : Fin (N + 1),
      if hn0 : n.1 = 0 then (0 : ℝ)
      else if hnN : n.1 < N then
        ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
          f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b)) -
         (f (brokenTraceRight hx 0 n hnN u_h.1) -
          f (brokenTraceRight hx 0 n hnN u_b))) * nodeAvg hx 0 n θ.1
      else 0) =
      ∑ n : Fin (N + 1), jmpDiff n * nodeAvg hx 0 n θ.1 :=
    Finset.sum_congr rfl fun n _ ↦ by
      dsimp [jmpDiff]
      by_cases hn0 : n.1 = 0
      · simp [hn0]
      · by_cases hnN : n.1 < N <;> simp [hn0, hnN]
  rw [hsum_eq]
  have hcs := finset_cs_abs_pair Finset.univ jmpDiff (fun n ↦ nodeAvg hx 0 n θ.1)
  have hjmpDiff_sq : ∑ n : Fin (N + 1), (jmpDiff n) ^ 2 ≤
      2 * M_f ^ 2 * (h ^ β / σ₀) *
        (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 + rosenauEnergyNormSq hx β σ₀ σ₁ η) := by
    have hpt : ∀ n : Fin (N + 1), (jmpDiff n) ^ 2 ≤
        2 * M_f ^ 2 * ((nodeJump hx 0 n θ.1) ^ 2 + (nodeJump hx 0 n η) ^ 2) := fun n ↦ by
      dsimp [jmpDiff]
      by_cases hn0 : n.1 = 0
      · simp only [hn0, ↓reduceDIte, zero_pow two_ne_zero]; positivity
      · by_cases hnN : n.1 < N
        · simp only [hn0, hnN, ↓reduceDIte]
          have hu_eq :
              brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b =
                brokenTraceRight hx 0 n hnN u_b := by
            rw [hu_b_eq]; exact (brokenTrace_clamped_left_right_eq hx hs u hu_cl n).2.1 hn0 hnN
          have hf_eq : (f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
              f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b)) -
              (f (brokenTraceRight hx 0 n hnN u_h.1) -
              f (brokenTraceRight hx 0 n hnN u_b)) =
              f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
              f (brokenTraceRight hx 0 n hnN u_h.1) := by
            rw [hu_eq]; ring
          rw [hf_eq]
          have hmv := mvt_lip_le hf hf'_bd
            (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1)
            (brokenTraceRight hx 0 n hnN u_h.1)
          have hjmp_uh : brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1 -
              brokenTraceRight hx 0 n hnN u_h.1 = nodeJump hx 0 n u_h.1 := by
            rw [nodeJump_def]; simp only [hn0, hnN, ↓reduceDIte, LinearMap.sub_apply]
          have hjmp_u : nodeJump hx 0 n u_b = 0 := by
            rw [nodeJump_def]; simp only [hn0, hnN, ↓reduceDIte, LinearMap.sub_apply, hu_eq,
              sub_self]
          have hjmp_eq : nodeJump hx 0 n u_h.1 = nodeJump hx 0 n θ.1 - nodeJump hx 0 n η := by
            have h1 : nodeJump hx 0 n (u_h.1 - u_b) = nodeJump hx 0 n (θ.1 - η) := by
              rw [hu_diff_eq]
            rw [map_sub, map_sub, hjmp_u, sub_zero] at h1
            exact h1
          have h1 : |f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
              f (brokenTraceRight hx 0 n hnN u_h.1)| ≤
              M_f * (|nodeJump hx 0 n θ.1| + |nodeJump hx 0 n η|) :=
            hmv.trans (by
              rw [hjmp_uh, hjmp_eq]
              exact mul_le_mul_of_nonneg_left (abs_sub _ _) hMf)
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2
          nlinarith only [h2, sq_nonneg M_f,
            sq_nonneg (|nodeJump hx 0 n θ.1| - |nodeJump hx 0 n η|),
            sq_abs (nodeJump hx 0 n θ.1), sq_abs (nodeJump hx 0 n η)]
        · simp only [hn0, hnN, ↓reduceDIte, zero_pow two_ne_zero]; positivity
    have hjmp_sum : ∀ v : BrokenHs hx s, ∑ n : Fin (N + 1), (nodeJump hx 0 n v) ^ 2 ≤
        (h ^ β / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ v := fun v ↦ by
      have h1 : ∑ n : Fin (N + 1), (σ₀ / h ^ β) * (nodeJump hx 0 n v) ^ 2 ≤
          rosenauEnergyNormSq hx β σ₀ σ₁ v := by
        rw [rosenauEnergyNormSq_def]
        have hvol_nn : 0 ≤ ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
            (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 y) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        have hsum_le : ∑ n : Fin (N + 1), σ₀ / h ^ β * (nodeJump hx 0 n v) ^ 2 ≤
            ∑ n : Fin (N + 1), (σ₀ / h ^ β * (nodeJump hx 0 n v) ^ 2 +
              σ₁ / h * (nodeJump hx 1 n v) ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ le_add_of_nonneg_right (by positivity)
        linarith
      rw [← Finset.mul_sum] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ h ^ β / σ₀ by positivity)
      have hid : (h ^ β / σ₀) * (σ₀ / h ^ β) = 1 := by
        have hp := (Real.rpow_pos_of_pos hh β).ne'
        calc (h ^ β / σ₀) * (σ₀ / h ^ β) = (h ^ β * σ₀) / (σ₀ * h ^ β) := div_mul_div_comm ..
          _ = 1 := (div_eq_one_iff_eq (mul_ne_zero hσ₀.ne' hp)).mpr (mul_comm _ _)
      rwa [← mul_assoc, hid, one_mul] at hmul
    calc ∑ n : Fin (N + 1), (jmpDiff n) ^ 2
        ≤ ∑ n : Fin (N + 1), 2 * M_f ^ 2 * ((nodeJump hx 0 n θ.1) ^ 2 + (nodeJump hx 0 n η) ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ hpt n
      _ = 2 * M_f ^ 2 * (∑ n, (nodeJump hx 0 n θ.1) ^ 2 + ∑ n, (nodeJump hx 0 n η) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * M_f ^ 2 * ((h ^ β / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 +
            (h ^ β / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ η) := by
          gcongr; exacts [hjmp_sum θ.1, hjmp_sum η]
      _ = 2 * M_f ^ 2 * (h ^ β / σ₀) *
            (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 + rosenauEnergyNormSq hx β σ₀ σ₁ η) := by ring
  have hprod : Real.sqrt (∑ n, (jmpDiff n) ^ 2) * Real.sqrt (∑ n, (nodeAvg hx 0 n θ.1) ^ 2) ≤
      M_f * (Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) *
        Real.sqrt (2 * C_tr * K_bm / σ₀ * ‖θ.1.1‖ ^ 2) +
        Real.sqrt (2 * (K_b3 / σ₀) * C_en * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u) *
          Real.sqrt (C_tr * ‖θ.1.1‖ ^ 2)) := by
    have heq_rpow : h ^ β = h ^ (β - 1) * h := by
      conv_lhs => rw [show β = (β - 1) + 1 by ring, Real.rpow_add hh, Real.rpow_one]
    have hA_rt : Real.sqrt (∑ n, (jmpDiff n) ^ 2) ≤
        M_f * Real.sqrt (h ^ (β - 1) / σ₀ * (2 * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 +
          2 * rosenauEnergyNormSq hx β σ₀ σ₁ η)) * Real.sqrt h := by
      have hid : 2 * M_f ^ 2 * (h ^ β / σ₀) * (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 +
          rosenauEnergyNormSq hx β σ₀ σ₁ η) =
          M_f ^ 2 * (h ^ (β - 1) / σ₀ * (2 * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 +
            2 * rosenauEnergyNormSq hx β σ₀ σ₁ η)) * h := by
        rw [heq_rpow]; ring
      rw [← Real.sqrt_sq hMf, ← Real.sqrt_mul (sq_nonneg M_f), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hjmpDiff_sq.trans_eq hid)
    have hB_rt : Real.sqrt (∑ n, (nodeAvg hx 0 n θ.1) ^ 2) ≤
        Real.sqrt (C_tr * ‖θ.1.1‖ ^ 2) * Real.sqrt h⁻¹ := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hθ_tr.trans_eq (by ring))
    have hmul_rt : Real.sqrt h * Real.sqrt h⁻¹ = 1 := by
      rw [← Real.sqrt_mul hh.le, mul_inv_cancel₀ hh.ne', Real.sqrt_one]
    have hsplit : Real.sqrt (2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 +
          2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ η) ≤
        Real.sqrt (2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) +
          Real.sqrt (2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ η) := by
      have h1 : 0 ≤ 2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 := by positivity
      have h2 : 0 ≤ 2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ η := by positivity
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [Real.sq_sqrt (add_nonneg h1 h2), add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg
        (Real.sqrt_nonneg (2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1))
        (Real.sqrt_nonneg (2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ η)))]
    have hterm1 : Real.sqrt (2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) *
        Real.sqrt (C_tr * ‖θ.1.1‖ ^ 2) ≤
        Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) *
          Real.sqrt (2 * C_tr * K_bm / σ₀ * ‖θ.1.1‖ ^ 2) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hθ_en_nn]
      refine Real.sqrt_le_sqrt ?_
      calc (2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) * (C_tr * ‖θ.1.1‖ ^ 2)
          = rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 * (2 * C_tr * h ^ (β - 1) / σ₀ * ‖θ.1.1‖ ^ 2) := by
            ring
        _ ≤ rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 * (2 * C_tr * K_bm / σ₀ * ‖θ.1.1‖ ^ 2) := by
            gcongr
    have hterm2 : Real.sqrt (2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ η) ≤
        Real.sqrt (2 * (K_b3 / σ₀) * C_en * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u) := by
      refine Real.sqrt_le_sqrt ?_
      have hpow_direct : h ^ (β - 1) * h ^ (2 * (μ - 2)) = h ^ (2 * μ + (β - 5)) := by
        rw [← Real.rpow_add hh]; ring_nf
      calc 2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ η
          ≤ 2 * (h ^ (β - 1) / σ₀) * (C_en * h ^ (2 * (μ - 2)) * intervalHsNormSq u) := by
            gcongr
        _ = 2 * (1 / σ₀) * C_en * (h ^ (β - 1) * h ^ (2 * (μ - 2))) * intervalHsNormSq u := by
            ring
        _ = 2 * (1 / σ₀) * C_en * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u := by
            rw [hpow_direct]
        _ ≤ 2 * (K_b3 / σ₀) * C_en * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u := by gcongr
    calc Real.sqrt (∑ n, (jmpDiff n) ^ 2) * Real.sqrt (∑ n, (nodeAvg hx 0 n θ.1) ^ 2)
        ≤ (M_f * Real.sqrt (h ^ (β - 1) / σ₀ * (2 * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 +
            2 * rosenauEnergyNormSq hx β σ₀ σ₁ η)) * Real.sqrt h) *
            (Real.sqrt (C_tr * ‖θ.1.1‖ ^ 2) * Real.sqrt h⁻¹) :=
          mul_le_mul hA_rt hB_rt (Real.sqrt_nonneg _) (by positivity)
      _ = M_f * (Real.sqrt (2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 +
            2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ η) *
            Real.sqrt (C_tr * ‖θ.1.1‖ ^ 2)) * (Real.sqrt h * Real.sqrt h⁻¹) := by ring_nf
      _ = M_f * (Real.sqrt (2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 +
            2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ η) *
            Real.sqrt (C_tr * ‖θ.1.1‖ ^ 2)) := by rw [hmul_rt, mul_one]
      _ ≤ M_f * ((Real.sqrt (2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) +
            Real.sqrt (2 * (h ^ (β - 1) / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ η)) *
            Real.sqrt (C_tr * ‖θ.1.1‖ ^ 2)) := by gcongr
      _ ≤ M_f * (Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) *
            Real.sqrt (2 * C_tr * K_bm / σ₀ * ‖θ.1.1‖ ^ 2) +
            Real.sqrt (2 * (K_b3 / σ₀) * C_en * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u) *
              Real.sqrt (C_tr * ‖θ.1.1‖ ^ 2)) := by
          rw [add_mul]
          exact mul_le_mul_of_nonneg_left (add_le_add hterm1
            (mul_le_mul_of_nonneg_right hterm2 (Real.sqrt_nonneg _))) hMf
  have hamgm1 : Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) *
      Real.sqrt (2 * C_tr * K_bm / σ₀ * ‖θ.1.1‖ ^ 2) ≤
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 + C_tr * K_bm / σ₀ * ‖θ.1.1‖ ^ 2 := by
    set r1 := Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ θ.1)
    set r2 := Real.sqrt (2 * C_tr * K_bm / σ₀ * ‖θ.1.1‖ ^ 2)
    have hr1 : r1 ^ 2 = rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 := Real.sq_sqrt hθ_en_nn
    have hr2 : r2 ^ 2 = 2 * (C_tr * K_bm / σ₀ * ‖θ.1.1‖ ^ 2) := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hsq : 0 ≤ (r1 - r2) ^ 2 := sq_nonneg _
    linarith only [hsq, hr1, hr2, show (r1 - r2) ^ 2 = r1 ^ 2 - 2 * (r1 * r2) + r2 ^ 2 by ring]
  have hamgm2 : Real.sqrt (2 * (K_b3 / σ₀) * C_en * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u) *
      Real.sqrt (C_tr * ‖θ.1.1‖ ^ 2) ≤
      (K_b3 / σ₀) * C_en * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u +
        (C_tr / 2) * ‖θ.1.1‖ ^ 2 := by
    set r1 := Real.sqrt (2 * (K_b3 / σ₀) * C_en * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u)
    set r2 := Real.sqrt (C_tr * ‖θ.1.1‖ ^ 2)
    have hr1 : r1 ^ 2 = 2 * ((K_b3 / σ₀) * C_en * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u) := by
      rw [Real.sq_sqrt (by have := Real.rpow_nonneg hh.le (2 * μ + (β - 5)); positivity)]; ring
    have hr2 : r2 ^ 2 = C_tr * ‖θ.1.1‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hsq : 0 ≤ (r1 - r2) ^ 2 := sq_nonneg _
    linarith only [hsq, hr1, hr2, show (r1 - r2) ^ 2 = r1 ^ 2 - 2 * (r1 * r2) + r2 ^ 2 by ring]
  exact hcs.trans (hprod.trans (mul_le_mul_of_nonneg_left (by linarith) hMf))

/-- **Nonlinear error pairing bound (Eq. (3.23)–Eq. (3.24), without Lemma 3.2)**:
for any `γ`-quasi-uniform mesh `hx`, `3 ≤ β`, `0 < σ₀, σ₁`, `7 / 2 < s`, `3 ≤ k`, `|f'| ≤ M_f`,
clamped `u : IntervalHs a b s`, `u_h : BrokenHsPolySpace hx s k`, setting `ũ = wheelerProj u`,
`η = u - ũ`, and `θ = u_h - ũ`:
`|brokenNonlinDiffPair hx f' u_h.1 (brokenHsOfGlobal hx s u) θ.1| ≤`
`C * M_f * (‖θ‖² + ‖θ‖_ℰ²) + C * M_f * h^{2μ + min 0 (β - 5)} ‖u‖_{H^s}²`. -/
theorem abs_brokenNonlinDiffPair_error_le (k : ℕ) (hk : 3 ≤ k) {a b γ β σ₀ σ₁ s : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s) :
    let μ := min ((k : ℝ) + 1) s
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
        (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
          rosenauBilinear hx β σ₀ σ₁ v.1 v.1) →
      ∀ {M_f : ℝ} (_hMf : 0 ≤ M_f) {f f' : ℝ → ℝ}
        (_hf : ∀ y, HasDerivAt f (f' y) y) (_hf'_cont : Continuous f')
        (_hf'_bd : ∀ y, |f' y| ≤ M_f)
        (u : IntervalHs a b s), IsClamped (hx.lt_of_pos (NeZero.pos N)) u →
        ∀ (u_h : BrokenHsPolySpace hx s k),
        let u_tilde := wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u
        let θ : BrokenHsPolySpace hx s k := u_h - u_tilde
        |brokenNonlinDiffPair hx f' u_h.1 (brokenHsOfGlobal hx s u) θ.1| ≤
          C * M_f * (‖θ.1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) +
            C * M_f * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq u := by
  intro μ
  obtain ⟨C_P, hCP_pos, hP⟩ := exists_broken_poincare_le hab hγ_pos (by linarith : 1 ≤ β) hσ₀ hσ₁
  obtain ⟨C_tr, hCtr_pos, htr_poly⟩ := exists_broken_poly_trace_sq_le_L2 k hγ_pos
  obtain ⟨C_en, hCen_pos, hen⟩ := exists_wheeler_energy_error_le hk hs hγ_pos hβ hσ₀ hσ₁
  obtain ⟨C_L2, hCL2_pos, hL2⟩ := exists_wheeler_L2_error_le hk hs hγ_pos hβ hσ₀ hσ₁
  obtain ⟨C_H1, hCH1_pos, hH1⟩ := exists_wheeler_H1_error_le hk hs hγ_pos hβ hσ₀ hσ₁
  have hmax_pos : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set K_bm := (max (b - a) 1) ^ (β - 1)
  set K_b3 := (max (b - a) 1) ^ (β - 3)
  set K_b5 := (max (b - a) 1) ^ (max 0 (β - 5))
  set K_h2 := (max (b - a) 1) ^ (2 : ℝ)
  set C_θ : ℝ := 1 + C_P / 2 + (K_bm / σ₀) * (2 * C_tr + 2) +
    (1 / 2 + C_tr * K_bm / σ₀ + C_tr / 2)
  set C_u : ℝ := C_L2 * K_h2 +
    (K_bm / σ₀ * (4 * γ * C_L2 * K_h2 + 4 * C_H1 * K_h2)) +
    (K_b3 / σ₀ * C_en * K_b5)
  refine ⟨max C_θ C_u, lt_of_lt_of_le (by positivity : 0 < C_θ) (le_max_left _ _),
    fun {N} _ {x} hx hγ hcoerc {M_f} hMf {f f'} hf hf'_cont hf'_bd u hu_cl u_h ↦ ?_⟩
  intro u_tilde θ
  set u_b : BrokenHs hx s := brokenHsOfGlobal hx s u
  set η : BrokenHs hx s := u_b - u_tilde.1
  set h := meshSize hx
  have hh := meshSize_pos hx
  have hmax_ge1 : 1 ≤ max (b - a) 1 := le_max_right _ _
  have hh_le_max : h ≤ max (b - a) 1 := (meshSize_le_sub hx).trans (le_max_left _ _)
  have hbm_le : h ^ (β - 1) ≤ K_bm := Real.rpow_le_rpow hh.le hh_le_max (by linarith)
  have h1_b3 : (1 : ℝ) ≤ K_b3 := Real.one_le_rpow hmax_ge1 (by linarith)
  have hmin_neg : 0 ≤ -min 0 (β - 5) ∧ -min 0 (β - 5) ≤ 2 := by
    rcases le_total (β - 5) 0 with hle | hge
    · rw [min_eq_right hle]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_left hge]; norm_num
  have hexp_2mu : h ^ (2 * μ) ≤ K_h2 * h ^ (2 * μ + min 0 (β - 5)) := by
    have hs1 : h ^ (2 * μ) = h ^ (-min 0 (β - 5)) * h ^ (2 * μ + min 0 (β - 5)) := by
      rw [← Real.rpow_add hh, add_comm (-min 0 (β - 5)), add_neg_cancel_right]
    rw [hs1]
    have hpow_le : h ^ (-min 0 (β - 5)) ≤ K_h2 := calc
      h ^ (-min 0 (β - 5)) ≤ (max (b - a) 1) ^ (-min 0 (β - 5)) :=
        Real.rpow_le_rpow hh.le hh_le_max hmin_neg.1
      _ ≤ (max (b - a) 1) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hmax_ge1 hmin_neg.2
    exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hh.le _)
  have hexp_b5 : h ^ (2 * μ + (β - 5)) ≤ K_b5 * h ^ (2 * μ + min 0 (β - 5)) := by
    have hs1 : h ^ (2 * μ + (β - 5)) =
        h ^ (max 0 (β - 5)) * h ^ (2 * μ + min 0 (β - 5)) := by
      rw [← Real.rpow_add hh]; congr 1
      rcases le_total (β - 5) 0 with hle | hge
      · rw [max_eq_left hle, min_eq_right hle]; ring
      · rw [max_eq_right hge, min_eq_left hge]; ring
    rw [hs1]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hh.le hh_le_max (le_max_left _ _)) (Real.rpow_nonneg hh.le _)
  have hθ_en_nn := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le θ.1
  have hu_diff_eq : u_h.1 - u_b = θ.1 - η := by dsimp [θ, η]; abel
  have hvol_bd := abs_nonlin_vol_error_le hx hCP_pos hMf hf hf'_bd u_b η θ.1 u_h.1
    hu_diff_eq (hP hx hγ hs θ.1).1 hθ_en_nn
  have hb1_bd := abs_nonlin_bdry_avg_jump_error_le hx hγ hσ₀ hσ₁ hs hCtr_pos.le (by positivity)
    hCL2_pos.le hCH1_pos.le hMf hf hf'_bd u u_h θ u_b η hu_diff_eq hbm_le (htr_poly hx hγ hs θ).1
    (htr_poly hx hγ hs θ).2 (hL2 hx hγ hcoerc u hu_cl) (hH1 hx hγ hcoerc u hu_cl) hθ_en_nn
  have hb2_bd := abs_nonlin_bdry_jump_avg_error_le hx hσ₀ hσ₁ hs hCtr_pos.le (by positivity)
    h1_b3 hCen_pos.le hMf hf hf'_bd u hu_cl u_h θ u_b η rfl hu_diff_eq hbm_le
    (htr_poly hx hγ hs θ).1 (hen hx hγ hcoerc u hu_cl) hθ_en_nn
  rw [brokenNonlinDiffPair_eq_ibp hx (by linarith) hf hf'_cont u_h.1 u_b θ.1]
  let S1 : ℝ := ∑ n : Fin (N + 1),
    if hn0 : n.1 = 0 then
      (f (brokenTraceRight hx 0 0 (NeZero.pos N) u_h.1) -
        f (brokenTraceRight hx 0 0 (NeZero.pos N) u_b)) * nodeJump hx 0 0 θ.1
    else if hnN : n.1 < N then
      ((1 / 2 : ℝ) *
        ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
          f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b)) +
         (f (brokenTraceRight hx 0 n hnN u_h.1) -
          f (brokenTraceRight hx 0 n hnN u_b)))) * nodeJump hx 0 n θ.1
    else
      (f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_h.1) -
        f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_b)) *
          nodeJump hx 0 (Fin.last N) θ.1
  let S2 : ℝ := ∑ n : Fin (N + 1),
    if hn0 : n.1 = 0 then (0 : ℝ)
    else if hnN : n.1 < N then
      ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
        f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b)) -
       (f (brokenTraceRight hx 0 n hnN u_h.1) -
        f (brokenTraceRight hx 0 n hnN u_b))) * nodeAvg hx 0 n θ.1
    else 0
  let Svol : ℝ := ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
    (f (u_h.1.1 y) - f (u_b.1 y)) *
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i θ.1).1 y
  have hsplit_bdry :
      (∑ n : Fin (N + 1),
        if hn0 : n.1 = 0 then
          (f (brokenTraceRight hx 0 0 (NeZero.pos N) u_h.1) -
            f (brokenTraceRight hx 0 0 (NeZero.pos N) u_b)) * nodeJump hx 0 0 θ.1
        else if hnN : n.1 < N then
          ((1 / 2 : ℝ) *
            ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
              f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b)) +
             (f (brokenTraceRight hx 0 n hnN u_h.1) -
              f (brokenTraceRight hx 0 n hnN u_b)))) * nodeJump hx 0 n θ.1 +
          ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_h.1) -
            f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) u_b)) -
           (f (brokenTraceRight hx 0 n hnN u_h.1) -
            f (brokenTraceRight hx 0 n hnN u_b))) * nodeAvg hx 0 n θ.1
        else
          (f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_h.1) -
            f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) u_b)) *
              nodeJump hx 0 (Fin.last N) θ.1) = S1 + S2 := by
    dsimp only [S1, S2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn0 : n.1 = 0
    · have hneq : n = 0 := Fin.ext hn0; subst hneq; simp
    · by_cases hnN : n.1 < N
      · simp only [hn0, hnN, ↓reduceDIte]
      · have hneq : n = Fin.last N := Fin.ext (by rw [Fin.val_last]; have := n.2; omega)
        subst hneq; simp [NeZero.ne N]
  change |(∑ n : Fin (N + 1), _) - Svol| ≤ _
  rw [hsplit_bdry]
  have htri : |(S1 + S2) - Svol| ≤ |S1| + |S2| + |Svol| := by
    have h1 := abs_sub (S1 + S2) Svol
    have h2 := abs_add_le S1 S2
    linarith
  have hsum_bd := htri.trans (add_le_add (add_le_add hb1_bd hb2_bd) hvol_bd)
  have hu_pow_le : M_f * (‖η.1‖ ^ 2 +
      (K_bm / σ₀ * (4 * γ * C_L2 + 4 * C_H1)) * h ^ (2 * μ) * intervalHsNormSq u +
      (K_b3 / σ₀ * C_en) * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u) ≤
      C_u * M_f * h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq u := by
    have hη_pow : ‖η.1‖ ^ 2 ≤ C_L2 * K_h2 * h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq u := by
      calc ‖η.1‖ ^ 2 ≤ C_L2 * h ^ (2 * μ) * intervalHsNormSq u := hL2 hx hγ hcoerc u hu_cl
        _ ≤ C_L2 * (K_h2 * h ^ (2 * μ + min 0 (β - 5))) * intervalHsNormSq u := by
            have := intervalHsNormSq_nonneg u; gcongr
        _ = C_L2 * K_h2 * h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq u := by ring
    have hbm_pow : (K_bm / σ₀ * (4 * γ * C_L2 + 4 * C_H1)) * h ^ (2 * μ) * intervalHsNormSq u ≤
        (K_bm / σ₀ * (4 * γ * C_L2 * K_h2 + 4 * C_H1 * K_h2)) *
          h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq u := by
      have := intervalHsNormSq_nonneg u
      calc (K_bm / σ₀ * (4 * γ * C_L2 + 4 * C_H1)) * h ^ (2 * μ) * intervalHsNormSq u
          ≤ (K_bm / σ₀ * (4 * γ * C_L2 + 4 * C_H1)) *
              (K_h2 * h ^ (2 * μ + min 0 (β - 5))) * intervalHsNormSq u := by
            gcongr
        _ = (K_bm / σ₀ * (4 * γ * C_L2 * K_h2 + 4 * C_H1 * K_h2)) *
              h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq u := by ring
    have hb5_pow : (K_b3 / σ₀ * C_en) * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u ≤
        (K_b3 / σ₀ * C_en * K_b5) * h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq u := by
      have := intervalHsNormSq_nonneg u
      calc (K_b3 / σ₀ * C_en) * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u
          ≤ (K_b3 / σ₀ * C_en) * (K_b5 * h ^ (2 * μ + min 0 (β - 5))) * intervalHsNormSq u := by
            gcongr
        _ = (K_b3 / σ₀ * C_en * K_b5) * h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq u := by ring
    have htot := add_le_add (add_le_add hη_pow hbm_pow) hb5_pow
    exact (mul_le_mul_of_nonneg_left htot hMf).trans_eq (by dsimp [C_u]; ring)
  have hθ_bd : M_f * ((1 + (2 * (K_bm / σ₀) * C_tr) + (C_tr * K_bm / σ₀ + C_tr / 2)) *
      ‖θ.1.1‖ ^ 2 +
      ((C_P / 2 + (2 * (K_bm / σ₀) + 1 / 2) + 1 / 2) *
        rosenauEnergyNormSq hx β σ₀ σ₁ θ.1)) ≤
      C_θ * M_f * (‖θ.1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) := by
    have h1 : 1 + (2 * (K_bm / σ₀) * C_tr) + (C_tr * K_bm / σ₀ + C_tr / 2) ≤ C_θ := by
      dsimp [C_θ]
      have : 0 ≤ C_P / 2 + (K_bm / σ₀) * 2 + 1 / 2 := by positivity
      linarith
    have h2 : C_P / 2 + (2 * (K_bm / σ₀) + 1 / 2) + 1 / 2 ≤ C_θ := by
      dsimp [C_θ]
      have hnn :
          0 ≤ (1 / 2 : ℝ) + (K_bm / σ₀) * (2 * C_tr) + C_tr * K_bm / σ₀ + C_tr / 2 := by
        positivity
      have heq : 1 + C_P / 2 + (K_bm / σ₀) * (2 * C_tr + 2) +
            (1 / 2 + C_tr * K_bm / σ₀ + C_tr / 2) =
          (C_P / 2 + (2 * (K_bm / σ₀) + 1 / 2) + 1 / 2) +
            ((1 / 2 : ℝ) + (K_bm / σ₀) * (2 * C_tr) + C_tr * K_bm / σ₀ + C_tr / 2) := by ring
      linarith only [hnn, heq]
    have hsum_θ := add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖θ.1.1‖))
      (mul_le_mul_of_nonneg_right h2 hθ_en_nn)
    exact (mul_le_mul_of_nonneg_left hsum_θ hMf).trans_eq (by ring)
  have hsplit_all :
      M_f * ((2 * (K_bm / σ₀) * C_tr) * ‖θ.1.1‖ ^ 2 +
        ((2 * (K_bm / σ₀) + 1 / 2) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) +
        (K_bm / σ₀ * (4 * γ * C_L2 + 4 * C_H1)) * h ^ (2 * μ) * intervalHsNormSq u) +
      M_f * ((C_tr * K_bm / σ₀ + C_tr / 2) * ‖θ.1.1‖ ^ 2 +
        (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 +
        (K_b3 / σ₀ * C_en) * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u) +
      M_f * (‖θ.1.1‖ ^ 2 + (C_P / 2) * rosenauEnergyNormSq hx β σ₀ σ₁ θ.1 + ‖η.1‖ ^ 2) =
      M_f * ((1 + (2 * (K_bm / σ₀) * C_tr) + (C_tr * K_bm / σ₀ + C_tr / 2)) * ‖θ.1.1‖ ^ 2 +
        ((C_P / 2 + (2 * (K_bm / σ₀) + 1 / 2) + 1 / 2) *
          rosenauEnergyNormSq hx β σ₀ σ₁ θ.1)) +
      M_f * (‖η.1‖ ^ 2 +
        (K_bm / σ₀ * (4 * γ * C_L2 + 4 * C_H1)) * h ^ (2 * μ) * intervalHsNormSq u +
        (K_b3 / σ₀ * C_en) * h ^ (2 * μ + (β - 5)) * intervalHsNormSq u) := by ring
  have hmax1 : C_θ * M_f * (‖θ.1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) ≤
      max C_θ C_u * M_f * (‖θ.1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) := by
    gcongr; exact le_max_left _ _
  have hmax2 : C_u * M_f * h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq u ≤
      max C_θ C_u * M_f * h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq u := by
    have : 0 ≤ h ^ (2 * μ + min 0 (β - 5)) := Real.rpow_nonneg hh.le _
    have := intervalHsNormSq_nonneg u
    gcongr; exact le_max_right _ _
  linarith [hsum_bd, hsplit_all, hu_pow_le, hθ_bd, hmax1, hmax2]

end Papers.arxiv_1911_12795

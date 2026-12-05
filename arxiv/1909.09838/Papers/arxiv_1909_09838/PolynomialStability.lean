module

public import PaperLib.Analysis.Semigroups.BorichevTomilov
public import Papers.arxiv_1909_09838.PolynomialResolvent

/-!
# Coupled Wave System with Localized Kelvin–Voigt Damping: Polynomial Stability

Completes the left-hand multiplier contradiction on `(-1, 0)` and proves the polynomial resolvent
bound `‖R(i ω, A)‖ ≤ K (1 + |ω|) ^ 12` along the imaginary axis (Proposition 5.1, Eq. `(5.1)`)
and polynomial stability of order `1 / 12` (Theorem 5.1) for the coupled 1D wave semigroup on
`(-1, 1)` with localized Kelvin–Voigt damping `a = d · 1_{[0, 1]}` (`c > 0`, `d > 0`) from Fathi
Hassine and Nadia Souayeh, *Stability for coupled waves with locally disturbed Kelvin-Voigt
damping* (`arXiv:1909.09838v1`, `main.tex`, Section 5):

* `resolvent_imag_poly_bound_coupledWaveOp`: explicit polynomial bound
  `‖R(i ω, A)‖ ≤ K (1 + |ω|) ^ 12` for all `ω : ℝ`, proved by contradiction via the multiplier
  chain on `(0, 1)` and `(-1, 0)` with conjugation symmetry for `ω ≤ -1` and compactness on
  `[-1, 1]`.
* `limsup_resolvent_imag_poly_coupledWaveOp`: equivalent `limsup` bound
  `limsup_{|ω| → ∞} |ω|^{-12} ‖R(i ω, A)‖ < ∞`.
* `coupledWaveSemigroup_isPolynomiallyStable`: polynomial stability of order `1 / 12` for
  `coupledWaveSemigroup hc hd.le` via the Borichev–Tomilov characterization (Theorem 5.2,
  `StronglyContinuousSemigroup.isPolynomiallyStableOfOrder_iff_resolvent_poly_imag`).

## Source correspondence

* `arXiv:1909.09838v1` (`main.tex`):
  - Section 5, Proposition 5.1 (Eq. `(5.1)`, `main.tex:1042–1235`):
    `resolvent_imag_poly_bound_coupledWaveOp`, `limsup_resolvent_imag_poly_coupledWaveOp`.
  - Section 5, Theorem 5.1 (`main.tex:1027–1029`):
    `coupledWaveSemigroup_isPolynomiallyStable`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_09838

open Filter _root_.MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.Semigroups
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Undamped-side (`(-1, 0)`) multiplier energy estimate -/

section LeftMultiplier

private lemma left_pointwise_re_id (b s : ℝ) (u1 du1 v1 dv1 gTL cdv1 rU rV : ℂ)
    (ht1 : gTL = (-((b : ℂ) ^ (2 : ℕ))) * u1 + ((b : ℂ) * Complex.I) * v1 - rU)
    (ht2 : cdv1 = (-((b : ℂ) ^ (2 : ℕ))) * v1 - ((b : ℂ) * Complex.I) * u1 - rV) :
    (((b ^ (2 : ℕ) : ℝ) : ℂ) * ((s : ℂ) * (du1 * star u1)) +
      (s : ℂ) * (gTL * star du1) +
      ((b ^ (2 : ℕ) : ℝ) : ℂ) * ((s : ℂ) * (dv1 * star v1)) +
      (s : ℂ) * (cdv1 * star dv1)).re =
    (((b : ℂ) * Complex.I) * ((s : ℂ) * (v1 * star du1 + dv1 * star u1)) -
      (s : ℂ) * (rU * star du1) - (s : ℂ) * (rV * star dv1)).re := by
  have halg :
      ((b ^ (2 : ℕ) : ℝ) : ℂ) * ((s : ℂ) * (du1 * star u1)) + (s : ℂ) * (gTL * star du1) +
        ((b ^ (2 : ℕ) : ℝ) : ℂ) * ((s : ℂ) * (dv1 * star v1)) + (s : ℂ) * (cdv1 * star dv1) =
      ((b : ℂ) * Complex.I) * ((s : ℂ) * (v1 * star du1 + dv1 * star u1)) -
        (s : ℂ) * (rU * star du1) - (s : ℂ) * (rV * star dv1) +
        (((b : ℂ) ^ (2 : ℕ)) * (s : ℂ) * (du1 * star u1 - star (du1 * star u1)) +
         ((b : ℂ) ^ (2 : ℕ)) * (s : ℂ) * (dv1 * star v1 - star (dv1 * star v1)) -
         ((b : ℂ) * Complex.I) * (s : ℂ) * (dv1 * star u1 + star (dv1 * star u1))) := by
    rw [ht1, ht2]; simp only [star_mul, star_star, Complex.ofReal_pow]; ring
  have hre := congrArg Complex.re halg; simp only [Complex.add_re, Complex.sub_re] at hre
  have him_z (w : ℂ) : (((b : ℂ) * Complex.I) * (s : ℂ) * (w + star w)).re = 0 := by simp
  have hre_diff (w : ℂ) : (((b : ℂ) ^ (2 : ℕ)) * (s : ℂ) * (w - star w)).re = 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; simp
  simp only [him_z, hre_diff, add_zero, sub_zero] at hre; exact hre

private lemma seqRes_step7_left_int_id {c : ℝ} {hc : 0 < c} {d : ℝ} (b : ℝ)
    (U : (coupledWaveOp c hc d).domain)
    (remU remV : Lp ℂ 2 (volume.restrict (omegaLeft : Set ℝ)))
    (hgTL_eq : W12Complex.grad (TL U) =
      (-((b : ℂ) ^ (2 : ℕ))) • W12Complex.value (u1L U) +
        ((b : ℂ) * Complex.I) • W12Complex.value (v1L U) - remU)
    (hcdv1L_eq : (c : ℂ) • W12Complex.grad (dv1L U) =
      (-((b : ℂ) ^ (2 : ℕ))) • W12Complex.value (v1L U) -
        ((b : ℂ) * Complex.I) • W12Complex.value (u1L U) - remV) :
    b ^ (2 : ℕ) * (∫ t in Ioo (-1 : ℝ) 0, ((t + 1 : ℝ) : ℂ) *
        (W12Complex.grad (u1L U) t * star (W12Complex.value (u1L U) t))).re +
      (∫ t in Ioo (-1 : ℝ) 0, ((t + 1 : ℝ) : ℂ) *
        (W12Complex.grad (TL U) t * star (W12Complex.grad (u1L U) t))).re +
      b ^ (2 : ℕ) * (∫ t in Ioo (-1 : ℝ) 0, ((t + 1 : ℝ) : ℂ) *
        (W12Complex.grad (v1L U) t * star (W12Complex.value (v1L U) t))).re +
      c * (∫ t in Ioo (-1 : ℝ) 0, ((t + 1 : ℝ) : ℂ) *
        (W12Complex.grad (dv1L U) t * star (W12Complex.grad (v1L U) t))).re =
    (((b : ℂ) * Complex.I) *
      (trL0 (v1L U) * star (trL0 (u1L U)) -
        ⟪W12Complex.value (u1L U), W12Complex.value (v1L U)⟫_ℂ)).re -
    (∫ t in Ioo (-1 : ℝ) 0, ((t + 1 : ℝ) : ℂ) *
      (remU t * star (W12Complex.grad (u1L U) t))).re -
    (∫ t in Ioo (-1 : ℝ) 0, ((t + 1 : ℝ) : ℂ) *
      (remV t * star (W12Complex.grad (v1L U) t))).re := by
  have hwL : Continuous (fun t : ℝ ↦ t + 1) := by fun_prop
  have hi_gu := integrableOn_real_mul_inner hwL
    (W12Complex.grad (u1L U)) (W12Complex.value (u1L U))
  have hi_gTL := integrableOn_real_mul_inner hwL
    (W12Complex.grad (TL U)) (W12Complex.grad (u1L U))
  have hi_gv := integrableOn_real_mul_inner hwL
    (W12Complex.grad (v1L U)) (W12Complex.value (v1L U))
  have hi_gdv := integrableOn_real_mul_inner hwL
    (W12Complex.grad (dv1L U)) (W12Complex.grad (v1L U))
  have hi_remU := integrableOn_real_mul_inner hwL remU (W12Complex.grad (u1L U))
  have hi_remV := integrableOn_real_mul_inner hwL remV (W12Complex.grad (v1L U))
  have hi_coup : IntegrableOn (fun t ↦ ((t + 1 : ℝ) : ℂ) *
      (W12Complex.value (v1L U) t * star (W12Complex.grad (u1L U) t) +
        W12Complex.grad (v1L U) t * star (W12Complex.value (u1L U) t)))
      (Ioo (-1 : ℝ) 0) volume :=
    ((integrableOn_real_mul_inner hwL (W12Complex.value (v1L U))
      (W12Complex.grad (u1L U))).add
      (integrableOn_real_mul_inner hwL (W12Complex.grad (v1L U))
        (W12Complex.value (u1L U)))).congr
      (Eventually.of_forall fun t ↦ by dsimp only [Pi.add_apply]; ring)
  have hcross := congrArg (fun w : ℂ ↦ (((b : ℂ) * Complex.I) * w).re)
    (ibp_left_cross_zero_zero (u1L U) (v1L U))
  rw [mul_add, Complex.add_re] at hcross
  rw [mul_sub]
  simp only [← Complex.reCLM_apply, map_sub] at hcross ⊢
  rw [← Complex.reCLM.integral_comp_comm hi_gu, ← Complex.reCLM.integral_comp_comm hi_gTL,
    ← Complex.reCLM.integral_comp_comm hi_gv, ← Complex.reCLM.integral_comp_comm hi_gdv,
    ← Complex.reCLM.integral_comp_comm hi_remU, ← Complex.reCLM.integral_comp_comm hi_remV]
  have hbc := hi_coup.bdd_mul (c := ‖(b : ℂ) * Complex.I‖) aestronglyMeasurable_const
    (Eventually.of_forall fun _ ↦ le_rfl)
  have hcongr : ∫ t in Ioo (-1 : ℝ) 0,
      (((b ^ (2 : ℕ) * Complex.reCLM (((t + 1 : ℝ) : ℂ) *
        (W12Complex.grad (u1L U) t * star (W12Complex.value (u1L U) t))) +
      Complex.reCLM (((t + 1 : ℝ) : ℂ) *
        (W12Complex.grad (TL U) t * star (W12Complex.grad (u1L U) t)))) +
      b ^ (2 : ℕ) * Complex.reCLM (((t + 1 : ℝ) : ℂ) *
        (W12Complex.grad (v1L U) t * star (W12Complex.value (v1L U) t)))) +
      c * Complex.reCLM (((t + 1 : ℝ) : ℂ) *
        (W12Complex.grad (dv1L U) t * star (W12Complex.grad (v1L U) t)))) =
      ∫ t in Ioo (-1 : ℝ) 0, (Complex.reCLM (((b : ℂ) * Complex.I) * (((t + 1 : ℝ) : ℂ) *
          (W12Complex.value (v1L U) t * star (W12Complex.grad (u1L U) t) +
            W12Complex.grad (v1L U) t * star (W12Complex.value (u1L U) t)))) -
        Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (remU t * star (W12Complex.grad (u1L U) t))) -
        Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (remV t * star (W12Complex.grad (v1L U) t)))) := by
    refine integral_congr_ae ?_
    have hae1 : (W12Complex.grad (TL U) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)]
        fun t ↦ (-((b : ℂ) ^ (2 : ℕ))) * W12Complex.value (u1L U) t +
          ((b : ℂ) * Complex.I) * W12Complex.value (v1L U) t - remU t := by
      rw [hgTL_eq]; filter_upwards [Lp.coeFn_sub _ remU,
        Lp.coeFn_add _ (((b : ℂ) * Complex.I) • W12Complex.value (v1L U)),
        Lp.coeFn_smul (-((b : ℂ) ^ (2 : ℕ))) (W12Complex.value (u1L U)),
        Lp.coeFn_smul ((b : ℂ) * Complex.I) (W12Complex.value (v1L U))] with t h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
    have hae2 : (((c : ℂ) • W12Complex.grad (dv1L U) : Lp ℂ 2 _) : ℝ → ℂ) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 0)]
        fun t ↦ (-((b : ℂ) ^ (2 : ℕ))) * W12Complex.value (v1L U) t -
          ((b : ℂ) * Complex.I) * W12Complex.value (u1L U) t - remV t := by
      rw [hcdv1L_eq]; filter_upwards [Lp.coeFn_sub _ remV,
        Lp.coeFn_sub _ (((b : ℂ) * Complex.I) • W12Complex.value (u1L U)),
        Lp.coeFn_smul (-((b : ℂ) ^ (2 : ℕ))) (W12Complex.value (v1L U)),
        Lp.coeFn_smul ((b : ℂ) * Complex.I) (W12Complex.value (u1L U))] with t h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
    filter_upwards [hae1, hae2,
      Lp.coeFn_smul (c : ℂ) (W12Complex.grad (dv1L U))] with t ht1 ht2 hsc
    have hsc' : (c : ℂ) * W12Complex.grad (dv1L U) t =
        (-((b : ℂ) ^ (2 : ℕ))) * W12Complex.value (v1L U) t -
          ((b : ℂ) * Complex.I) * W12Complex.value (u1L U) t - remV t := by
      simpa only [hsc, Pi.smul_apply, smul_eq_mul] using ht2
    have hcre : c * (((t + 1 : ℝ) : ℂ) *
        (W12Complex.grad (dv1L U) t * star (W12Complex.grad (v1L U) t))).re =
        (((t + 1 : ℝ) : ℂ) * (((c : ℂ) * W12Complex.grad (dv1L U) t) *
          star (W12Complex.grad (v1L U) t))).re := by
      rw [← Complex.re_ofReal_mul]; congr 1; ring
    simp only [Complex.reCLM_apply]; rw [hcre]
    have hlp := left_pointwise_re_id b (t + 1) _ (W12Complex.grad (u1L U) t) _
      (W12Complex.grad (v1L U) t) _ _ _ _ ht1 hsc'
    simpa only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] using hlp
  have hgu_i : Integrable (fun t ↦ b ^ (2 : ℕ) * Complex.reCLM (((t + 1 : ℝ) : ℂ) *
      (W12Complex.grad (u1L U) t * star (W12Complex.value (u1L U) t))))
      (volume.restrict (Ioo (-1 : ℝ) 0)) :=
    (Complex.reCLM.integrable_comp hi_gu).const_mul (b ^ (2 : ℕ))
  have hgTL_i : Integrable (fun t ↦ Complex.reCLM (((t + 1 : ℝ) : ℂ) *
      (W12Complex.grad (TL U) t * star (W12Complex.grad (u1L U) t))))
      (volume.restrict (Ioo (-1 : ℝ) 0)) :=
    Complex.reCLM.integrable_comp hi_gTL
  have hgv_i : Integrable (fun t ↦ b ^ (2 : ℕ) * Complex.reCLM (((t + 1 : ℝ) : ℂ) *
      (W12Complex.grad (v1L U) t * star (W12Complex.value (v1L U) t))))
      (volume.restrict (Ioo (-1 : ℝ) 0)) :=
    (Complex.reCLM.integrable_comp hi_gv).const_mul (b ^ (2 : ℕ))
  have hgdv_i : Integrable (fun t ↦ c * Complex.reCLM (((t + 1 : ℝ) : ℂ) *
      (W12Complex.grad (dv1L U) t * star (W12Complex.grad (v1L U) t))))
      (volume.restrict (Ioo (-1 : ℝ) 0)) :=
    (Complex.reCLM.integrable_comp hi_gdv).const_mul c
  have hbc_i : Integrable (fun t ↦ Complex.reCLM (((b : ℂ) * Complex.I) *
      (((t + 1 : ℝ) : ℂ) * (W12Complex.value (v1L U) t *
        star (W12Complex.grad (u1L U) t) +
        W12Complex.grad (v1L U) t * star (W12Complex.value (u1L U) t)))))
      (volume.restrict (Ioo (-1 : ℝ) 0)) :=
    Complex.reCLM.integrable_comp hbc
  have hremU_i : Integrable (fun t ↦ Complex.reCLM (((t + 1 : ℝ) : ℂ) *
      (remU t * star (W12Complex.grad (u1L U) t))))
      (volume.restrict (Ioo (-1 : ℝ) 0)) :=
    Complex.reCLM.integrable_comp hi_remU
  have hremV_i : Integrable (fun t ↦ Complex.reCLM (((t + 1 : ℝ) : ℂ) *
      (remV t * star (W12Complex.grad (v1L U) t))))
      (volume.restrict (Ioo (-1 : ℝ) 0)) :=
    Complex.reCLM.integrable_comp hi_remV
  have hlhs_int :
      (∫ t in Ioo (-1 : ℝ) 0,
        (((b ^ (2 : ℕ) * Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (W12Complex.grad (u1L U) t * star (W12Complex.value (u1L U) t))) +
        Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (W12Complex.grad (TL U) t * star (W12Complex.grad (u1L U) t)))) +
        b ^ (2 : ℕ) * Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (W12Complex.grad (v1L U) t * star (W12Complex.value (v1L U) t)))) +
        c * Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (W12Complex.grad (dv1L U) t * star (W12Complex.grad (v1L U) t))))) =
      b ^ (2 : ℕ) * (∫ t in Ioo (-1 : ℝ) 0, Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (W12Complex.grad (u1L U) t * star (W12Complex.value (u1L U) t)))) +
        (∫ t in Ioo (-1 : ℝ) 0, Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (W12Complex.grad (TL U) t * star (W12Complex.grad (u1L U) t)))) +
        b ^ (2 : ℕ) * (∫ t in Ioo (-1 : ℝ) 0, Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (W12Complex.grad (v1L U) t * star (W12Complex.value (v1L U) t)))) +
        c * (∫ t in Ioo (-1 : ℝ) 0, Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (W12Complex.grad (dv1L U) t * star (W12Complex.grad (v1L U) t)))) := by
    have s1 := integral_add ((hgu_i.add hgTL_i).add hgv_i) hgdv_i
    have s2 := integral_add (hgu_i.add hgTL_i) hgv_i
    have s3 := integral_add hgu_i hgTL_i
    dsimp only [Pi.add_apply] at s1 s2 s3
    rw [s1, s2, s3, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hrhs_int :
      (∫ t in Ioo (-1 : ℝ) 0, (Complex.reCLM (((b : ℂ) * Complex.I) *
          (((t + 1 : ℝ) : ℂ) * (W12Complex.value (v1L U) t *
            star (W12Complex.grad (u1L U) t) +
            W12Complex.grad (v1L U) t * star (W12Complex.value (u1L U) t)))) -
        Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (remU t * star (W12Complex.grad (u1L U) t))) -
        Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (remV t * star (W12Complex.grad (v1L U) t))))) =
      Complex.reCLM (((b : ℂ) * Complex.I) * (∫ t in Ioo (-1 : ℝ) 0,
          ((t + 1 : ℝ) : ℂ) * (W12Complex.value (v1L U) t *
            star (W12Complex.grad (u1L U) t) +
            W12Complex.grad (v1L U) t * star (W12Complex.value (u1L U) t)))) -
        (∫ t in Ioo (-1 : ℝ) 0, Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (remU t * star (W12Complex.grad (u1L U) t)))) -
        (∫ t in Ioo (-1 : ℝ) 0, Complex.reCLM (((t + 1 : ℝ) : ℂ) *
          (remV t * star (W12Complex.grad (v1L U) t)))) := by
    have r1 := integral_sub (hbc_i.sub hremU_i) hremV_i
    have r2 := integral_sub hbc_i hremU_i
    dsimp only [Pi.sub_apply] at r1 r2
    rw [r1, r2, Complex.reCLM.integral_comp_comm hbc, MeasureTheory.integral_const_mul]
  rw [hlhs_int, hrhs_int] at hcongr
  linarith [hcross, hcongr]

private lemma seqRes_step7_left_energy {c : ℝ} (hc : 0 < c) {d : ℝ}
    (β : ℕ → ℝ) (Y : ℕ → (coupledWaveOp c hc d).domain)
    (hβ1 : ∀ n, 1 ≤ β n) (hY1 : ∀ n, ‖(Y n : CoupledWaveSpace c hc)‖ = 1)
    (hW0 : Tendsto (fun n ↦ ‖scaledRes (β n) (Y n)‖) atTop (𝓝 0))
    (hβ_ge2 : ∀ᶠ n in atTop, 2 ≤ β n)
    (h_b3_TR0 : Tendsto (fun n ↦ (β n) ^ (3 : ℕ) * ‖trR0 (TR (Y n))‖) atTop (𝓝 0))
    (h_b7_u1R0 : Tendsto (fun n ↦ (β n) ^ (7 : ℕ) * ‖trR0 (u1R (Y n))‖) atTop (𝓝 0))
    (h_dv1R0 : Tendsto (fun n ↦ ‖trR0 (dv1R (Y n))‖) atTop (𝓝 0))
    (h_b1_v1R0 : Tendsto (fun n ↦ β n * ‖trR0 (v1R (Y n))‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (β n) ^ (2 : ℕ) * ‖W12Complex.value (u1L (Y n))‖ ^ 2 +
      ‖W12Complex.grad (u1L (Y n))‖ ^ 2 + (β n) ^ (2 : ℕ) * ‖W12Complex.value (v1L (Y n))‖ ^ 2 +
      c * ‖W12Complex.grad (v1L (Y n))‖ ^ 2) atTop (𝓝 0) := by
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ zero_lt_one.trans_le (hβ1 n)
  have h_b1_u1L0 : Tendsto (fun n ↦ β n * ‖trL0 (u1L (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_ev_le (fun n ↦ mul_nonneg (hβ_pos n).le (norm_nonneg _))
      (Eventually.of_forall fun n ↦ ?_) h_b7_u1R0
    rw [show trL0 (u1L (Y n)) = trR0 (u1R (Y n)) from trace_zero_left_eq_right _]
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ (hβ1 n) (show 1 ≤ 7 by norm_num)) (norm_nonneg _)
  have h_TL0 : Tendsto (fun n ↦ ‖trL0 (TL (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_ev_le (fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ ?_) h_b3_TR0
    rw [show trL0 (TL (Y n)) = trR0 (TR (Y n)) from trace_zero_left_eq_right _]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hβ1 n))
  have h_b1_v1L0 : Tendsto (fun n ↦ β n * ‖trL0 (v1L (Y n))‖) atTop (𝓝 0) := by
    simpa only [show ∀ n, trL0 (v1L (Y n)) = trR0 (v1R (Y n)) from
      fun n ↦ trace_zero_left_eq_right _] using h_b1_v1R0
  have h_dv1L0 : Tendsto (fun n ↦ ‖trL0 (dv1L (Y n))‖) atTop (𝓝 0) := by
    simpa only [show ∀ n, trL0 (dv1L (Y n)) = trR0 (dv1R (Y n)) from
      fun n ↦ trace_zero_left_eq_right _] using h_dv1R0
  set Crem : ℝ := 3 + 2 / Real.sqrt c
  refine tendsto_zero_of_ev_le (fun _ ↦ by positivity) ?_
    (by simpa using (((((((h_b1_u1L0.pow 2).add (h_TL0.pow 2)).add (h_b1_v1L0.pow 2)).add
      ((h_dv1L0.pow 2).const_mul c)).add ((h_b1_v1L0.mul h_b1_u1L0).const_mul 2)).add
      (hW0.const_mul (2 * Crem + 2 * Crem / Real.sqrt c))).const_mul 2))
  filter_upwards [hβ_ge2] with n hβ2
  have hibp_u1 := ibp_left_linear_weight (a := -1) (b := 0) (by norm_num) (u1L (Y n))
  have hibp_TL := ibp_left_linear_weight (a := -1) (b := 0) (by norm_num) (TL (Y n))
  have hibp_v1 := ibp_left_linear_weight (a := -1) (b := 0) (by norm_num) (v1L (Y n))
  have hibp_dv1 := ibp_left_linear_weight (a := -1) (b := 0) (by norm_num) (dv1L (Y n))
  simp only [sub_neg_eq_add, zero_add, one_mul] at hibp_u1 hibp_TL hibp_v1 hibp_dv1
  rw [value_TL] at hibp_TL; rw [value_dv1L] at hibp_dv1
  have h1L := scaledRes_eq1L (hβ_pos n).ne' (Y n)
  have h2L := scaledRes_eq2L (hβ_pos n).ne' (Y n)
  have h3L := scaledRes_eq3L (hβ_pos n).ne' (Y n)
  have h4L := scaledRes_eq4L (hβ_pos n).ne' (Y n)
  set remU : Lp ℂ 2 (volume.restrict (omegaLeft : Set ℝ)) :=
    (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • (lpRestrictLeftL (scaledRes (β n) (Y n)).u2 +
      ((β n : ℂ) * Complex.I) • lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).u1.1) +
      lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).v1.1))
  set remV : Lp ℂ 2 (volume.restrict (omegaLeft : Set ℝ)) :=
    (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • (lpRestrictLeftL (scaledRes (β n) (Y n)).v2 +
      ((β n : ℂ) * Complex.I) • lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).v1.1) -
      lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).u1.1))
  have hz2 : ((β n : ℂ) * Complex.I) * ((β n : ℂ) * Complex.I) = -((β n : ℂ) ^ (2 : ℕ)) := by
    rw [mul_mul_mul_comm, Complex.I_mul_I]; ring
  have hgTL_eq : W12Complex.grad (TL (Y n)) =
      (-((β n : ℂ) ^ (2 : ℕ))) • W12Complex.value (u1L (Y n)) +
        ((β n : ℂ) * Complex.I) • W12Complex.value (v1L (Y n)) - remU := by
    have h1' := congrArg (fun f ↦ ((β n : ℂ) * Complex.I) • f) h1L
    rw [smul_sub, smul_smul, hz2, smul_smul, mul_comm ((β n : ℂ) * Complex.I)] at h1'
    dsimp only [remU]; rw [smul_add, smul_add]
    have hsum : (-((β n : ℂ) ^ (2 : ℕ))) • W12Complex.value (u1L (Y n)) -
        W12Complex.grad (TL (Y n)) + ((β n : ℂ) * Complex.I) • W12Complex.value (v1L (Y n)) =
        (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictLeftL (scaledRes (β n) (Y n)).u2 +
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • (((β n : ℂ) * Complex.I) •
            lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).u1.1)) +
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) •
            lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).v1.1) := by
      calc (-((β n : ℂ) ^ (2 : ℕ))) • W12Complex.value (u1L (Y n)) -
              W12Complex.grad (TL (Y n)) + ((β n : ℂ) * Complex.I) • W12Complex.value (v1L (Y n))
          = ((-((β n : ℂ) ^ (2 : ℕ))) • W12Complex.value (u1L (Y n)) -
                ((β n : ℂ) * Complex.I) • W12Complex.value (u2L (Y n))) +
              (((β n : ℂ) * Complex.I) • W12Complex.value (u2L (Y n)) -
                W12Complex.grad (TL (Y n)) + W12Complex.value (v2L (Y n))) +
              (((β n : ℂ) * Complex.I) • W12Complex.value (v1L (Y n)) -
                W12Complex.value (v2L (Y n))) := by abel
        _ = _ := by rw [h1', h3L, h2L]; module
    rw [eq_comm, sub_eq_iff_eq_add]; calc
      (-((β n : ℂ) ^ (2 : ℕ))) • W12Complex.value (u1L (Y n)) +
          ((β n : ℂ) * Complex.I) • W12Complex.value (v1L (Y n))
        = (-((β n : ℂ) ^ (2 : ℕ))) • W12Complex.value (u1L (Y n)) -
            W12Complex.grad (TL (Y n)) + ((β n : ℂ) * Complex.I) • W12Complex.value (v1L (Y n)) +
            W12Complex.grad (TL (Y n)) := by abel
      _ = _ := by rw [hsum]; abel
  have hcdv1L_eq : (c : ℂ) • W12Complex.grad (dv1L (Y n)) =
      (-((β n : ℂ) ^ (2 : ℕ))) • W12Complex.value (v1L (Y n)) -
        ((β n : ℂ) * Complex.I) • W12Complex.value (u1L (Y n)) - remV := by
    have h2' := congrArg (fun f ↦ ((β n : ℂ) * Complex.I) • f) h2L
    rw [smul_sub, smul_smul, hz2, smul_smul, mul_comm ((β n : ℂ) * Complex.I)] at h2'
    dsimp only [remV]; rw [smul_sub, smul_add]
    have hsum : (-((β n : ℂ) ^ (2 : ℕ))) • W12Complex.value (v1L (Y n)) -
        (c : ℂ) • W12Complex.grad (dv1L (Y n)) -
        ((β n : ℂ) * Complex.I) • W12Complex.value (u1L (Y n)) =
        (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • lpRestrictLeftL (scaledRes (β n) (Y n)).v2 +
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) • (((β n : ℂ) * Complex.I) •
            lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).v1.1)) -
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) •
            lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).u1.1) := by
      calc (-((β n : ℂ) ^ (2 : ℕ))) • W12Complex.value (v1L (Y n)) -
              (c : ℂ) • W12Complex.grad (dv1L (Y n)) -
              ((β n : ℂ) * Complex.I) • W12Complex.value (u1L (Y n))
          = ((-((β n : ℂ) ^ (2 : ℕ))) • W12Complex.value (v1L (Y n)) -
                ((β n : ℂ) * Complex.I) • W12Complex.value (v2L (Y n))) +
              (((β n : ℂ) * Complex.I) • W12Complex.value (v2L (Y n)) -
                (c : ℂ) • W12Complex.grad (dv1L (Y n)) - W12Complex.value (u2L (Y n))) -
              (((β n : ℂ) * Complex.I) • W12Complex.value (u1L (Y n)) -
                W12Complex.value (u2L (Y n))) := by abel
        _ = _ := by rw [h2', h4L, h1L]; module
    rw [eq_comm, sub_eq_iff_eq_add]; calc
      (-((β n : ℂ) ^ (2 : ℕ))) • W12Complex.value (v1L (Y n)) -
          ((β n : ℂ) * Complex.I) • W12Complex.value (u1L (Y n))
        = (-((β n : ℂ) ^ (2 : ℕ))) • W12Complex.value (v1L (Y n)) -
            (c : ℂ) • W12Complex.grad (dv1L (Y n)) -
            ((β n : ℂ) * Complex.I) • W12Complex.value (u1L (Y n)) +
            (c : ℂ) • W12Complex.grad (dv1L (Y n)) := by abel
      _ = _ := by rw [hsum]; abel
  have hrem_le :
      ‖remU‖ ≤ Crem * ‖scaledRes (β n) (Y n)‖ ∧ ‖remV‖ ≤ Crem * ‖scaledRes (β n) (Y n)‖ := by
    have hu1' := (norm_restrict_val_le_of_w12Zero (scaledRes (β n) (Y n)).u1.2).1.trans
      (mul_le_mul_of_nonneg_left (norm_grad_u1_le (scaledRes (β n) (Y n))) (by norm_num))
    have hv1' := (norm_restrict_val_le_of_w12Zero (scaledRes (β n) (Y n)).v1.2).1.trans
      (mul_le_mul_of_nonneg_left (norm_grad_v1_le (scaledRes (β n) (Y n))) (by norm_num))
    have hu2' := (norm_lpRestrictLeftL_le _).trans (norm_u2_le (scaledRes (β n) (Y n)))
    have hv2' := (norm_lpRestrictLeftL_le _).trans (norm_v2_le (scaledRes (β n) (Y n)))
    have hinv12 := inv_pow_le_one (hβ1 n) 12
    have hinv_nn : 0 ≤ (β n)⁻¹ ^ (12 : ℕ) := pow_nonneg (inv_nonneg.mpr (hβ_pos n).le) 12
    have hb1_12 : (β n)⁻¹ ^ (12 : ℕ) * β n ≤ 1 := by
      simpa [mul_comm] using pow_mul_inv_pow_le_one (hβ1 n) (show 1 ≤ 12 by norm_num)
    constructor
    · dsimp only [remU, Crem]
      rw [norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hβ_pos n).le]
      set u2r := lpRestrictLeftL (scaledRes (β n) (Y n)).u2
      set u1r := lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).u1.1)
      set v1r := lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).v1.1)
      have hs : ‖u2r + ((β n : ℂ) * Complex.I) • u1r + v1r‖ ≤
          ‖u2r‖ + (β n * ‖u1r‖ + ‖v1r‖) := by
        calc ‖u2r + ((β n : ℂ) * Complex.I) • u1r + v1r‖
            ≤ ‖u2r + ((β n : ℂ) * Complex.I) • u1r‖ + ‖v1r‖ := norm_add_le _ _
          _ ≤ (‖u2r‖ + ‖((β n : ℂ) * Complex.I) • u1r‖) + ‖v1r‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ = ‖u2r‖ + (β n * ‖u1r‖ + ‖v1r‖) := by
              rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_of_nonneg (hβ_pos n).le]; ring
      calc (β n)⁻¹ ^ (12 : ℕ) * ‖u2r + ((β n : ℂ) * Complex.I) • u1r + v1r‖
          ≤ (β n)⁻¹ ^ (12 : ℕ) * (‖u2r‖ + (β n * ‖u1r‖ + ‖v1r‖)) :=
            mul_le_mul_of_nonneg_left hs hinv_nn
        _ = ((β n)⁻¹ ^ (12 : ℕ)) * ‖u2r‖ + ((β n)⁻¹ ^ (12 : ℕ) * β n) * ‖u1r‖ +
              ((β n)⁻¹ ^ (12 : ℕ)) * ‖v1r‖ := by ring
        _ ≤ 1 * ‖scaledRes (β n) (Y n)‖ + 1 * (2 * ‖scaledRes (β n) (Y n)‖) +
              1 * (2 * (1 / Real.sqrt c * ‖scaledRes (β n) (Y n)‖)) := by gcongr
        _ = (3 + 2 / Real.sqrt c) * ‖scaledRes (β n) (Y n)‖ := by ring
    · dsimp only [remV, Crem]
      rw [norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hβ_pos n).le]
      set v2r := lpRestrictLeftL (scaledRes (β n) (Y n)).v2
      set v1r := lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).v1.1)
      set u1r := lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).u1.1)
      have hs : ‖v2r + ((β n : ℂ) * Complex.I) • v1r - u1r‖ ≤
          ‖v2r‖ + (β n * ‖v1r‖ + ‖u1r‖) := by
        calc ‖v2r + ((β n : ℂ) * Complex.I) • v1r - u1r‖
            ≤ ‖v2r + ((β n : ℂ) * Complex.I) • v1r‖ + ‖u1r‖ := norm_sub_le _ _
          _ ≤ (‖v2r‖ + ‖((β n : ℂ) * Complex.I) • v1r‖) + ‖u1r‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ = ‖v2r‖ + (β n * ‖v1r‖ + ‖u1r‖) := by
              rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_of_nonneg (hβ_pos n).le]; ring
      calc (β n)⁻¹ ^ (12 : ℕ) * ‖v2r + ((β n : ℂ) * Complex.I) • v1r - u1r‖
          ≤ (β n)⁻¹ ^ (12 : ℕ) * (‖v2r‖ + (β n * ‖v1r‖ + ‖u1r‖)) :=
            mul_le_mul_of_nonneg_left hs hinv_nn
        _ = ((β n)⁻¹ ^ (12 : ℕ)) * ‖v2r‖ + ((β n)⁻¹ ^ (12 : ℕ) * β n) * ‖v1r‖ +
              ((β n)⁻¹ ^ (12 : ℕ)) * ‖u1r‖ := by ring
        _ ≤ 1 * ‖scaledRes (β n) (Y n)‖ + 1 * (2 * (1 / Real.sqrt c * ‖scaledRes (β n) (Y n)‖)) +
              1 * (2 * ‖scaledRes (β n) (Y n)‖) := by gcongr
        _ = (3 + 2 / Real.sqrt c) * ‖scaledRes (β n) (Y n)‖ := by ring
  have hsum_int := seqRes_step7_left_int_id (β n) (Y n) remU remV hgTL_eq hcdv1L_eq
  have h_coup_bd : |(((β n : ℂ) * Complex.I) *
      (trL0 (v1L (Y n)) * star (trL0 (u1L (Y n))) -
        ⟪W12Complex.value (u1L (Y n)), W12Complex.value (v1L (Y n))⟫_ℂ)).re| ≤
      (β n * ‖trL0 (v1L (Y n))‖) * (β n * ‖trL0 (u1L (Y n))‖) +
      (β n * ‖W12Complex.value (u1L (Y n))‖) * ‖W12Complex.value (v1L (Y n))‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hβ_pos n).le]
    refine ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hβ_pos n).le).trans_eq
      (mul_add _ _ _)).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_star]
      calc β n * (‖trL0 (v1L (Y n))‖ * ‖trL0 (u1L (Y n))‖)
          ≤ (β n * β n) * (‖trL0 (v1L (Y n))‖ * ‖trL0 (u1L (Y n))‖) :=
            mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_left (hβ_pos n).le (hβ1 n)) (by positivity)
        _ = (β n * ‖trL0 (v1L (Y n))‖) * (β n * ‖trL0 (u1L (Y n))‖) := by ring
    · exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hβ_pos n).le).trans_eq (by ring)
  have h_remU_bd : |(∫ t in Ioo (-1 : ℝ) 0,
      ((t + 1 : ℝ) : ℂ) * (remU t * star (W12Complex.grad (u1L (Y n)) t))).re| ≤
      Crem * ‖scaledRes (β n) (Y n)‖ := by
    have hgu : ‖W12Complex.grad (u1L (Y n))‖ ≤ 1 := by
      rw [u1L_def, ← lpRestrictLeftL_grad]
      exact (norm_lpRestrictLeftL_le _).trans ((norm_grad_u1_le _).trans_eq (hY1 n))
    simpa [mul_one] using (abs_re_add_one_inner_le remU (W12Complex.grad (u1L (Y n)))).trans
      (mul_le_mul hrem_le.1 hgu (norm_nonneg _) (by dsimp only [Crem]; positivity))
  have h_remV_bd : |(∫ t in Ioo (-1 : ℝ) 0,
      ((t + 1 : ℝ) : ℂ) * (remV t * star (W12Complex.grad (v1L (Y n)) t))).re| ≤
      (Crem / Real.sqrt c) * ‖scaledRes (β n) (Y n)‖ := by
    have hgv : ‖W12Complex.grad (v1L (Y n))‖ ≤ 1 / Real.sqrt c := by
      rw [v1L_def, ← lpRestrictLeftL_grad]
      exact (norm_lpRestrictLeftL_le _).trans
        ((norm_grad_v1_le _).trans_eq (by rw [hY1 n, mul_one]))
    refine (abs_re_add_one_inner_le remV (W12Complex.grad (v1L (Y n)))).trans ?_
    refine (mul_le_mul hrem_le.2 hgv (norm_nonneg _)
      (by dsimp only [Crem]; positivity)).trans_eq ?_
    ring
  have hamgm_coup := arith_step7_amgm
    (vu := ‖W12Complex.value (u1L (Y n))‖) (vv := ‖W12Complex.value (v1L (Y n))‖) hβ2
  have h4eq :
      (β n) ^ (2 : ℕ) * ‖trL0 (u1L (Y n))‖ ^ 2 + ‖trL0 (TL (Y n))‖ ^ 2 +
        (β n) ^ (2 : ℕ) * ‖trL0 (v1L (Y n))‖ ^ 2 + c * ‖trL0 (dv1L (Y n))‖ ^ 2 =
      (β n) ^ (2 : ℕ) * ‖W12Complex.value (u1L (Y n))‖ ^ 2 + ‖W12Complex.grad (u1L (Y n))‖ ^ 2 +
        (β n) ^ (2 : ℕ) * ‖W12Complex.value (v1L (Y n))‖ ^ 2 +
          c * ‖W12Complex.grad (v1L (Y n))‖ ^ 2 +
        2 * ((β n) ^ (2 : ℕ) * (∫ t in Ioo (-1 : ℝ) 0, ((t + 1 : ℝ) : ℂ) *
            (W12Complex.grad (u1L (Y n)) t * star (W12Complex.value (u1L (Y n)) t))).re +
          (∫ t in Ioo (-1 : ℝ) 0, ((t + 1 : ℝ) : ℂ) *
            (W12Complex.grad (TL (Y n)) t * star (W12Complex.grad (u1L (Y n)) t))).re +
          (β n) ^ (2 : ℕ) * (∫ t in Ioo (-1 : ℝ) 0, ((t + 1 : ℝ) : ℂ) *
            (W12Complex.grad (v1L (Y n)) t * star (W12Complex.value (v1L (Y n)) t))).re +
          c * (∫ t in Ioo (-1 : ℝ) 0, ((t + 1 : ℝ) : ℂ) *
            (W12Complex.grad (dv1L (Y n)) t * star (W12Complex.grad (v1L (Y n)) t))).re) := by
    rw [trL0_def, trL0_def, trL0_def, trL0_def]
    linear_combination
      (β n) ^ (2 : ℕ) * hibp_u1 + hibp_TL + (β n) ^ (2 : ℕ) * hibp_v1 + c * hibp_dv1
  rw [hsum_int, ← mul_pow, ← mul_pow] at h4eq
  have hrem_ring : (2 * Crem + 2 * Crem / Real.sqrt c) * ‖scaledRes (β n) (Y n)‖ =
      2 * (Crem * ‖scaledRes (β n) (Y n)‖) +
        2 * ((Crem / Real.sqrt c) * ‖scaledRes (β n) (Y n)‖) := by ring
  linarith [(abs_le.mp h_coup_bd).1, (abs_le.mp h_remU_bd).2, (abs_le.mp h_remV_bd).2,
    hamgm_coup, hrem_ring, sq_nonneg ‖W12Complex.grad (u1L (Y n))‖,
    mul_nonneg hc.le (sq_nonneg ‖W12Complex.grad (v1L (Y n))‖)]

private lemma not_exists_seqRes_tendsto_zero {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d)
    (β : ℕ → ℝ) (Y : ℕ → (coupledWaveOp c hc d).domain)
    (hβ1 : ∀ n, 1 ≤ β n) (hY1 : ∀ n, ‖(Y n : CoupledWaveSpace c hc)‖ = 1)
    (hW0 : Tendsto (fun n ↦ ‖scaledRes (β n) (Y n)‖) atTop (𝓝 0)) : False := by
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ zero_lt_one.trans_le (hβ1 n)
  obtain ⟨hβ_ge2, h_b7_gu1R, h_b3_vu2R, h_b2_vv1R, h_b1_vv2R,
    h_gv1R, h_b3_TR0, h_b7_u1R0, h_dv1R0, h_b1_v1R0⟩ :=
    seqRes_right_bounds hc hd β Y hβ1 hY1 hW0
  have h_left_sum :=
    seqRes_step7_left_energy hc β Y hβ1 hY1 hW0 hβ_ge2 h_b3_TR0 h_b7_u1R0 h_dv1R0 h_b1_v1R0
  have h_bu1L : Tendsto (fun n ↦ β n * ‖W12Complex.value (u1L (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (fun n ↦ mul_nonneg (hβ_pos n).le (norm_nonneg _)) ?_
    refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun n ↦ ?_) h_left_sum
    rw [mul_pow]; linarith [sq_nonneg ‖W12Complex.grad (u1L (Y n))‖,
      mul_nonneg (sq_nonneg (β n)) (sq_nonneg ‖W12Complex.value (v1L (Y n))‖),
      mul_nonneg hc.le (sq_nonneg ‖W12Complex.grad (v1L (Y n))‖)]
  have h_bv1L : Tendsto (fun n ↦ β n * ‖W12Complex.value (v1L (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (fun n ↦ mul_nonneg (hβ_pos n).le (norm_nonneg _)) ?_
    refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun n ↦ ?_) h_left_sum
    rw [mul_pow]
    linarith [mul_nonneg (sq_nonneg (β n)) (sq_nonneg ‖W12Complex.value (u1L (Y n))‖),
      sq_nonneg ‖W12Complex.grad (u1L (Y n))‖,
      mul_nonneg hc.le (sq_nonneg ‖W12Complex.grad (v1L (Y n))‖)]
  have h_gu1L : Tendsto (fun n ↦ ‖W12Complex.grad (u1L (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (fun _ ↦ norm_nonneg _) ?_
    refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun n ↦ ?_) h_left_sum
    linarith [mul_nonneg (sq_nonneg (β n)) (sq_nonneg ‖W12Complex.value (u1L (Y n))‖),
      mul_nonneg (sq_nonneg (β n)) (sq_nonneg ‖W12Complex.value (v1L (Y n))‖),
      mul_nonneg hc.le (sq_nonneg ‖W12Complex.grad (v1L (Y n))‖)]
  have h_gv1L : Tendsto (fun n ↦ ‖W12Complex.grad (v1L (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (fun _ ↦ norm_nonneg _) ?_
    refine tendsto_zero_of_ev_le (fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun n ↦ ?_) (by simpa using h_left_sum.div_const c)
    rw [le_div_iff₀ hc, mul_comm]
    linarith [mul_nonneg (sq_nonneg (β n)) (sq_nonneg ‖W12Complex.value (u1L (Y n))‖),
      sq_nonneg ‖W12Complex.grad (u1L (Y n))‖,
      mul_nonneg (sq_nonneg (β n)) (sq_nonneg ‖W12Complex.value (v1L (Y n))‖)]
  have h_vu2L : Tendsto (fun n ↦ ‖W12Complex.value (u2L (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_ev_le (fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ ?_) (by simpa using h_bu1L.add (hW0.const_mul 2))
    have h1 := scaledRes_eq1L (hβ_pos n).ne' (Y n)
    have h1' : W12Complex.value (u2L (Y n)) =
        ((β n : ℂ) * Complex.I) • W12Complex.value (u1L (Y n)) -
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) •
            lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).u1.1) := by
      rw [← h1]; abel
    have huW' := (norm_restrict_val_le_of_w12Zero (scaledRes (β n) (Y n)).u1.2).1.trans
      (mul_le_mul_of_nonneg_left (norm_grad_u1_le (scaledRes (β n) (Y n))) (by norm_num))
    rw [h1']; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hβ_pos n).le]
    · exact (norm_inv12_smul_le (hβ1 n) _).trans huW'
  have h_vv2L : Tendsto (fun n ↦ ‖W12Complex.value (v2L (Y n))‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_ev_le (fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ ?_)
      (by simpa using h_bv1L.add (hW0.const_mul (2 / Real.sqrt c)))
    have h2 := scaledRes_eq2L (hβ_pos n).ne' (Y n)
    have h2' : W12Complex.value (v2L (Y n)) =
        ((β n : ℂ) * Complex.I) • W12Complex.value (v1L (Y n)) -
          (((β n : ℂ)⁻¹) ^ (12 : ℕ)) •
            lpRestrictLeftL (W12Complex.value (scaledRes (β n) (Y n)).v1.1) := by
      rw [← h2]; abel
    have hvW' := (norm_restrict_val_le_of_w12Zero (scaledRes (β n) (Y n)).v1.2).1.trans
      (mul_le_mul_of_nonneg_left (norm_grad_v1_le (scaledRes (β n) (Y n))) (by norm_num))
    rw [h2']; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hβ_pos n).le]
    · exact (norm_inv12_smul_le (hβ1 n) _).trans (hvW'.trans_eq (by ring))
  have h_gu1R := tendsto_zero_of_ev_le (fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun n ↦ le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hβ1 n)))
    h_b7_gu1R
  have h_vu2R := tendsto_zero_of_ev_le (fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun n ↦ le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hβ1 n)))
    h_b3_vu2R
  have h_vv2R := tendsto_zero_of_ev_le (fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun n ↦ le_mul_of_one_le_left (norm_nonneg _) (hβ1 n)) h_b1_vv2R
  have h_norm_sq_lim : Tendsto (fun n ↦ ‖(Y n : CoupledWaveSpace c hc)‖ ^ 2) atTop (𝓝 0) := by
    have hlim := ((((((h_gu1L.pow 2).add (h_gu1R.pow 2)).add
      (((h_gv1L.pow 2).add (h_gv1R.pow 2)).const_mul c)).add
      ((h_vu2L.pow 2).add (h_vu2R.pow 2))).add ((h_vv2L.pow 2).add (h_vv2R.pow 2))))
    simp only [zero_pow two_ne_zero, add_zero, mul_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [norm_sq_eq (Y n : CoupledWaveSpace c hc),
      norm_sq_lp_omegaFull_eq_add (W12Complex.grad (Y n : CoupledWaveSpace c hc).u1.1),
      norm_sq_lp_omegaFull_eq_add (W12Complex.grad (Y n : CoupledWaveSpace c hc).v1.1),
      norm_sq_lp_omegaFull_eq_add (Y n : CoupledWaveSpace c hc).u2,
      norm_sq_lp_omegaFull_eq_add (Y n : CoupledWaveSpace c hc).v2,
      lpRestrictLeftL_grad, lpRestrictRightL_grad, lpRestrictLeftL_grad, lpRestrictRightL_grad,
      ← value_u2L, ← value_u2R, ← value_v2L, ← value_v2R]; rfl
  exact zero_ne_one (tendsto_nhds_unique h_norm_sq_lim (by simp [hY1]))

end LeftMultiplier

/-! ### 2. A priori resolvent estimates on `i ℝ` -/

section AprioriResolvent

private lemma conjCL_imag_mul_smul {c : ℝ} {hc : 0 < c} (ω : ℝ) (U : CoupledWaveSpace c hc) :
    conjCL c hc (((ω : ℂ) * Complex.I) • U) =
      (((-ω : ℝ) : ℂ) * Complex.I) • conjCL c hc U := by
  let z : ℂ := (ω : ℂ) * Complex.I; let z' : ℂ := ((-ω : ℝ) : ℂ) * Complex.I
  have hstar : star z = z' := by dsimp only [z, z']; simp
  apply CoupledWaveSpace.ext
  · apply Subtype.ext; apply W12Complex.ext_value; apply Lp.ext
    filter_upwards [W12Complex.value_conj_ae (z • U).u1.1,
      Lp.coeFn_smul z (W12Complex.value U.u1.1),
      Lp.coeFn_smul z' (W12Complex.value (conjCL c hc U).u1.1),
      W12Complex.value_conj_ae U.u1.1] with x h1 h2 h3 h4
    change (W12Complex.value (z • U).u1.1.conj) x =
      (W12Complex.value (z' • (conjCL c hc U).u1).1) x
    rw [u1_conj] at h3
    have hrhs : (W12Complex.value (z' • (conjCL c hc U).u1).1) x =
        z' * star ((W12Complex.value U.u1.1) x) := by
      rw [Submodule.coe_smul_of_tower, u1_conj, ← W12Complex.valueL_apply, map_smul,
        W12Complex.valueL_apply, h3, Pi.smul_apply, smul_eq_mul, h4]
    rw [h1, u1_smul, Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply, map_smul,
      W12Complex.valueL_apply, h2, Pi.smul_apply, smul_eq_mul, star_mul, hstar, hrhs, mul_comm]
  · apply Subtype.ext; apply W12Complex.ext_value; apply Lp.ext
    filter_upwards [W12Complex.value_conj_ae (z • U).v1.1,
      Lp.coeFn_smul z (W12Complex.value U.v1.1),
      Lp.coeFn_smul z' (W12Complex.value (conjCL c hc U).v1.1),
      W12Complex.value_conj_ae U.v1.1] with x h1 h2 h3 h4
    change (W12Complex.value (z • U).v1.1.conj) x =
      (W12Complex.value (z' • (conjCL c hc U).v1).1) x
    rw [v1_conj] at h3
    have hrhs : (W12Complex.value (z' • (conjCL c hc U).v1).1) x =
        z' * star ((W12Complex.value U.v1.1) x) := by
      rw [Submodule.coe_smul_of_tower, v1_conj, ← W12Complex.valueL_apply, map_smul,
        W12Complex.valueL_apply, h3, Pi.smul_apply, smul_eq_mul, h4]
    rw [h1, v1_smul, Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply, map_smul,
      W12Complex.valueL_apply, h2, Pi.smul_apply, smul_eq_mul, star_mul, hstar, hrhs, mul_comm]
  · apply Lp.ext; filter_upwards [u2_conj_ae (z • U), Lp.coeFn_smul z U.u2,
      Lp.coeFn_smul z' (conjCL c hc U).u2, u2_conj_ae U] with x h1 h2 h3 h4
    rw [h1, u2_smul, h2, Pi.smul_apply, smul_eq_mul, star_mul, hstar, u2_smul, h3,
      Pi.smul_apply, smul_eq_mul, h4, mul_comm]
  · apply Lp.ext; filter_upwards [v2_conj_ae (z • U), Lp.coeFn_smul z U.v2,
      Lp.coeFn_smul z' (conjCL c hc U).v2, v2_conj_ae U] with x h1 h2 h3 h4
    rw [h1, v2_smul, h2, Pi.smul_apply, smul_eq_mul, star_mul, hstar, v2_smul, h3,
      Pi.smul_apply, smul_eq_mul, h4, mul_comm]

private lemma exists_apriori_resolvent_ge_one {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 1 ≤ β → ∀ U : (coupledWaveOp c hc d).domain,
      ‖(U : CoupledWaveSpace c hc)‖ ≤ K * β ^ (12 : ℕ) *
        ‖((β : ℂ) * Complex.I) • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U‖ := by
  by_contra! hnot
  choose β hβ1 U₀ hlt using fun n : ℕ ↦ hnot (n + 1 : ℝ) (by positivity)
  have hU₀_pos : ∀ n, 0 < ‖(U₀ n : CoupledWaveSpace c hc)‖ := fun n ↦
    lt_of_le_of_lt (by positivity) (hlt n)
  let Y : ℕ → (coupledWaveOp c hc d).domain := fun n ↦
    ((‖(U₀ n : CoupledWaveSpace c hc)‖ : ℂ)⁻¹) • U₀ n
  have hY1 : ∀ n, ‖(Y n : CoupledWaveSpace c hc)‖ = 1 := fun n ↦ by
    dsimp only [Y]; rw [SetLike.val_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hU₀_pos n).le, inv_mul_cancel₀ (hU₀_pos n).ne']
  have hW_le : ∀ n, ‖scaledRes (β n) (Y n)‖ ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hsm : scaledRes (β n) (Y n) = ((‖(U₀ n : CoupledWaveSpace c hc)‖ : ℂ)⁻¹) •
        (((β n : ℂ) ^ (12 : ℕ)) • (((β n : ℂ) * Complex.I) • (U₀ n : CoupledWaveSpace c hc) -
          coupledWaveOp c hc d (U₀ n))) := by
      rw [scaledRes_def]; dsimp only [Y]; rw [SetLike.val_smul, (coupledWaveOp c hc d).map_smul,
        smul_comm ((β n : ℂ) * Complex.I), ← smul_sub, smul_comm ((β n : ℂ) ^ (12 : ℕ))]
    rw [hsm, norm_smul, norm_smul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hU₀_pos n).le, Real.norm_of_nonneg (zero_le_one.trans (hβ1 n)),
      inv_mul_le_iff₀ (hU₀_pos n), mul_one_div, le_div_iff₀' (by positivity : (0 : ℝ) < n + 1)]
    have hlt' := hlt n; linarith
  exact not_exists_seqRes_tendsto_zero hc hd β Y hβ1 hY1
    (tendsto_zero_of_ev_le (fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hW_le) tendsto_one_div_add_atTop_nhds_zero_nat)

private lemma resolvent_imag_bound_of_ge_one {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d)
    {K : ℝ} (hK : 0 < K)
    (hap : ∀ β : ℝ, 1 ≤ β → ∀ U : (coupledWaveOp c hc d).domain,
      ‖(U : CoupledWaveSpace c hc)‖ ≤ K * β ^ (12 : ℕ) *
        ‖((β : ℂ) * Complex.I) • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U‖)
    {β : ℝ} (hβ : 1 ≤ β) :
    ‖LinearPMap.resolvent (coupledWaveOp c hc d) ((β : ℂ) * Complex.I)‖ ≤ K * β ^ (12 : ℕ) := by
  have hmem := mul_comm (β : ℂ) Complex.I ▸ imag_mem_resolventSet_coupledWaveOp hc hd β
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
  let U : (coupledWaveOp c hc d).domain :=
    ⟨LinearPMap.resolvent (coupledWaveOp c hc d) ((β : ℂ) * Complex.I) F,
      LinearPMap.resolvent_mem_domain hmem F⟩
  simpa only [U, LinearPMap.smul_sub_apply_resolvent hmem F] using hap β hβ U

private lemma resolvent_imag_bound_of_le_neg_one {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d)
    {K : ℝ} (hK : 0 < K)
    (hap : ∀ β : ℝ, 1 ≤ β → ∀ U : (coupledWaveOp c hc d).domain,
      ‖(U : CoupledWaveSpace c hc)‖ ≤ K * β ^ (12 : ℕ) *
        ‖((β : ℂ) * Complex.I) • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U‖)
    {ω : ℝ} (hω : ω ≤ -1) :
    ‖LinearPMap.resolvent (coupledWaveOp c hc d) ((ω : ℂ) * Complex.I)‖ ≤
      K * (-ω) ^ (12 : ℕ) := by
  have hmem := mul_comm (ω : ℂ) Complex.I ▸ imag_mem_resolventSet_coupledWaveOp hc hd ω
  have hβ : 1 ≤ -ω := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
  let U : (coupledWaveOp c hc d).domain :=
    ⟨LinearPMap.resolvent (coupledWaveOp c hc d) ((ω : ℂ) * Complex.I) F,
      LinearPMap.resolvent_mem_domain hmem F⟩
  let Uc : (coupledWaveOp c hc d).domain := ⟨conjCL c hc U, conjCL_mem_coupledWaveDomain U.2⟩
  have hconj_eq :
      (((-ω : ℝ) : ℂ) * Complex.I) • (Uc : CoupledWaveSpace c hc) - coupledWaveOp c hc d Uc =
        conjCL c hc (((ω : ℂ) * Complex.I) • (U : CoupledWaveSpace c hc) -
          coupledWaveOp c hc d U) := by
    dsimp only [Uc]; rw [coupledWaveOp_conjCL U, map_sub, conjCL_imag_mul_smul]
  have hnorm_rhs : ‖(((-ω : ℝ) : ℂ) * Complex.I) • (Uc : CoupledWaveSpace c hc) -
      coupledWaveOp c hc d Uc‖ = ‖F‖ := by
    rw [hconj_eq, LinearPMap.smul_sub_apply_resolvent hmem F, norm_conj]
  calc ‖LinearPMap.resolvent (coupledWaveOp c hc d) ((ω : ℂ) * Complex.I) F‖
      = ‖conjCL c hc U‖ := (norm_conj (U : CoupledWaveSpace c hc)).symm
    _ ≤ K * (-ω) ^ (12 : ℕ) * ‖F‖ := by simpa only [Uc, hnorm_rhs] using hap (-ω) hβ Uc

end AprioriResolvent

/-! ### 3. Polynomial resolvent bound (Proposition 5.1) and polynomial stability (Theorem 5.1) -/

section MainTheorems

/-- **Proposition 5.1 (Eq. `(5.1)`, polynomial resolvent bound)**: for every `c > 0` and
`d > 0`, the imaginary-axis resolvent of `coupledWaveOp c hc d` satisfies
`‖R(i ω, A)‖ ≤ K * (1 + |ω|) ^ (12 : ℝ)` for all `ω : ℝ`. -/
theorem resolvent_imag_poly_bound_coupledWaveOp {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, ∀ ω : ℝ,
      ‖LinearPMap.resolvent (coupledWaveOp c hc d) ((ω : ℂ) * Complex.I)‖ ≤
        K * (1 + |ω|) ^ (12 : ℝ) := by
  obtain ⟨K₀, hK₀, hap⟩ := exists_apriori_resolvent_ge_one hc hd
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
    (continuous_norm_resolvent_imag hc hd).continuousOn
  refine ⟨max K₀ (max M₀ 0), fun ω ↦ ?_⟩
  set K : ℝ := max K₀ (max M₀ 0)
  have hK_nn : 0 ≤ K := le_trans (le_max_right M₀ 0) (le_max_right K₀ _)
  have hpow_ge1 : (1 : ℝ) ≤ (1 + |ω|) ^ (12 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg ω]) (by norm_num)
  rcases le_total ω (-1) with hle | hge1
  · have hpow : (-ω) ^ (12 : ℕ) ≤ (1 + |ω|) ^ (12 : ℝ) := by
      rw [← Real.rpow_natCast (-ω) 12]
      exact Real.rpow_le_rpow (by linarith) (by linarith [neg_le_abs ω]) (by norm_num)
    exact (resolvent_imag_bound_of_le_neg_one hc hd hK₀ hap hle).trans
      (mul_le_mul (le_max_left K₀ _) hpow (by positivity) hK_nn)
  · rcases le_total 1 ω with hge | hle1
    · have hpow : ω ^ (12 : ℕ) ≤ (1 + |ω|) ^ (12 : ℝ) := by
        rw [← Real.rpow_natCast ω 12]
        exact Real.rpow_le_rpow (by linarith) (by linarith [le_abs_self ω]) (by norm_num)
      exact (resolvent_imag_bound_of_ge_one hc hd hK₀ hap hge).trans
        (mul_le_mul (le_max_left K₀ _) hpow (by positivity) hK_nn)
    · have hb := hM₀ ω ⟨hge1, hle1⟩; rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      have hM_le : M₀ ≤ K := (le_max_left M₀ 0).trans (le_max_right K₀ _)
      calc ‖LinearPMap.resolvent (coupledWaveOp c hc d) ((ω : ℂ) * Complex.I)‖
          ≤ M₀ := hb
        _ ≤ K * 1 := by linarith
        _ ≤ K * (1 + |ω|) ^ (12 : ℝ) := mul_le_mul_of_nonneg_left hpow_ge1 hK_nn

/-- **Theorem 5.1**: for every `c > 0` and `d > 0`, the contraction semigroup
generated by `coupledWaveOp c hc d` is polynomially stable of order `1 / 12` in
`CoupledWaveSpace c hc`. -/
theorem coupledWaveSemigroup_isPolynomiallyStable {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    (coupledWaveSemigroup hc hd.le).toStronglyContinuousSemigroup.IsPolynomiallyStableOfOrder
      (1 / 12) := by
  have hS := coupledWaveSemigroup_isComplexLinear hc hd.le
  have hb := (coupledWaveSemigroup hc hd.le).hasGrowthBound
  refine (StronglyContinuousSemigroup.isPolynomiallyStableOfOrder_iff_resolvent_poly_imag
    hS hb (by norm_num : (0 : ℝ) < 1 / 12)).2 ⟨fun ω ↦ ?_, ?_⟩
  · rw [coupledWaveSemigroup_complexGenerator hc hd.le, mul_comm]
    exact imag_mem_resolventSet_coupledWaveOp hc hd ω
  · obtain ⟨K, hK⟩ := resolvent_imag_poly_bound_coupledWaveOp hc hd
    refine ⟨K, fun ω ↦ ?_⟩
    rw [coupledWaveSemigroup_complexGenerator hc hd.le, show (1 : ℝ) / (1 / 12) = 12 by norm_num]
    exact hK ω

/-- **Proposition 5.1 (Eq. `(5.1)`, `limsup` form)**: for every `c > 0` and `d > 0`,
`limsup_{|ω| → ∞} |ω|^{-12} ‖R(i ω, A)‖ < ∞`. -/
theorem limsup_resolvent_imag_poly_coupledWaveOp {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    Filter.limsup (fun ω : ℝ ↦
      ENNReal.ofReal (|ω| ^ (-(12 : ℝ)) *
        ‖LinearPMap.resolvent (coupledWaveOp c hc d) ((ω : ℂ) * Complex.I)‖))
      (Filter.cocompact ℝ) < ⊤ := by
  have hS := coupledWaveSemigroup_isComplexLinear hc hd.le
  have hb := (coupledWaveSemigroup hc hd.le).hasGrowthBound
  have hpoly :=
    ((StronglyContinuousSemigroup.isPolynomiallyStableOfOrder_iff_limsup_poly_resolvent_imag
      hS hb (by norm_num : (0 : ℝ) < 1 / 12)).1
      (coupledWaveSemigroup_isPolynomiallyStable hc hd)).2
  have heq : (fun ω : ℝ ↦
      ENNReal.ofReal (|ω| ^ (-(12 : ℝ)) *
        ‖LinearPMap.resolvent (coupledWaveOp c hc d) ((ω : ℂ) * Complex.I)‖)) =
      (fun ω : ℝ ↦
        ENNReal.ofReal (|ω| ^ (-((1 : ℝ) / (1 / 12))) *
          ‖LinearPMap.resolvent
            ((coupledWaveSemigroup hc hd.le).toStronglyContinuousSemigroup.complexGenerator hS)
            ((ω : ℂ) * Complex.I)‖)) := by
    ext ω
    rw [coupledWaveSemigroup_complexGenerator hc hd.le, show (1 : ℝ) / (1 / 12) = 12 by norm_num]
  rwa [heq]

end MainTheorems

end Papers.arxiv_1909_09838

end

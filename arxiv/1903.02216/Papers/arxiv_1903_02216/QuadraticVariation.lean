module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, Nguyen Ngoc Tu, "Error bounds
   in normal approximation for the squared-length of total spin in the mean field classical
   $N$-vector models", arXiv:1903.02216, https://arxiv.org/abs/1903.02216, DOI:
   https://doi.org/10.1214/19-ECP218. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1903_02216.TwoSiteQuadraticBound

/-!
# Conditional Quadratic Variation Concentration ( (iii))

This module formalizes **Proposition 2.1 (iii)** of Lê Văn Thành and Nguyen
Ngoc Tu (`arXiv:1903.02216`) for the Glauber exchangeable pair $(W_n, W_n')$ in the supercritical
phase $\beta > N \ge 2$:
$$\mathbb{E}\left|\frac{1}{2\lambda} \mathbb{E}\left[(W_n - W_n')^2 \mid W_n\right] - B^2\right|
  \le \frac{C}{\sqrt{n}}.$$

Following Section 2 (–), the conditional second moment given
the spin configuration $\sigma$ is decomposed into $R_2, R_3, R_4, R_5$. The terms $R_2, R_3, R_5$
are bounded in $L^1(P_{n,\beta})$ by $O(n^{5/2})$ via Lemma A.1 and Lemma A.2, while $R_4$ is
bounded in `TwoSiteQuadraticBound` via two-site von
Mises–Fisher decoupling (`twoSite_gibbs_exchange_bound`) and Lemma A.3.

## Source correspondence

* Section 2, Proposition 2.1 (iii), equations–: `condSqBase`,
  `condExp_scaledSpinSqFluctLift_sub_step_sq`,
  `expectation_abs_condExp_sq_sub_asymptoticVariance_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_1903_02216

/-! ### Exact Single-Site Conditional Quadratic Increment -/

section ConditionalQuadratic

/-- Exact conditional second moment $\mathbb{E}[(W_n - W_n')^2 \mid \sigma]$ on configuration
space. -/
def condSqBase {N n : ℕ} (β b : ℝ) (σ : SpinConfig N n) : ℝ :=
  (4 * β ^ 4 / ((n : ℝ) ^ 4 * b ^ 4)) *
    ∑ i : Fin n,
      (⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2 -
        2 * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ *
          (Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) *
            (β / (n : ℝ)) * ‖cavitySpin σ i‖ ^ 2) +
        ‖cavitySpin σ i‖ ^ 2 *
          (1 - ((N : ℝ) - 1) *
            Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖)))

private lemma continuous_cavitySpin {N n : ℕ} (i : Fin n) :
    Continuous fun σ : SpinConfig N n ↦ cavitySpin σ i := by
  have hS_cont : Continuous (@totalSpin N n) := continuous_totalSpin
  simp_rw [cavitySpin_def]
  exact hS_cont.sub (continuous_subtype_val.comp (continuous_apply i))

private lemma continuous_condSqBase {N n : ℕ} (hN : 2 ≤ N) (β b : ℝ) :
    Continuous (@condSqBase N n β b) := by
  unfold condSqBase
  have hν1 : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  have hc_cont : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦ cavitySpin σ i :=
    continuous_cavitySpin
  have hq_cont : Continuous (Real.besselIRatioDiv (besselOrder N)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Real.analyticAt_besselIRatioDiv hν1 t).continuousAt
  have hterm : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
      ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2 -
        2 * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ *
          (Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) *
            (β / (n : ℝ)) * ‖cavitySpin σ i‖ ^ 2) +
        ‖cavitySpin σ i‖ ^ 2 *
          (1 - ((N : ℝ) - 1) *
            Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖)) := by
    intro i
    have hi_cont : Continuous fun σ : SpinConfig N n ↦ ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ :=
      (hc_cont i).inner (continuous_subtype_val.comp (continuous_apply i))
    have hq_i : Continuous fun σ : SpinConfig N n ↦
        Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) :=
      hq_cont.comp (continuous_const.mul (hc_cont i).norm)
    exact ((hi_cont.pow 2).sub
      ((continuous_const.mul hi_cont).mul
        ((hq_i.mul continuous_const).mul ((hc_cont i).norm.pow 2)))).add
      (((hc_cont i).norm.pow 2).mul (continuous_const.sub (continuous_const.mul hq_i)))
  fun_prop

/-- Exact conditional expectation $\mathbb{E}[(W_n - W_n')^2 \mid W_n]$ expressed via
`condSqBase`. -/
theorem condExp_scaledSpinSqFluctLift_sub_step_sq {N n : ℕ} (hN : 2 ≤ N) [NeZero n]
    {β b : ℝ} (hβ : 0 < β) :
    let mW := MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance
    (gibbsStepMeasure N n β)[fun ω ↦
      (scaledSpinSqFluctLift β b ω - scaledSpinSqFluctStep β b ω) ^ 2 | mW]
      =ᵐ[gibbsStepMeasure N n β]
      (gibbsStepMeasure N n β)[fun ω ↦ condSqBase β b ω.1 | mW] := by
  have : NeZero N := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hf_cont : Continuous fun ω : GibbsStepSpace N n ↦
      (scaledSpinSqFluctLift β b ω - scaledSpinSqFluctStep β b ω) ^ 2 := by
    have hc1 : Continuous (@scaledSpinSqFluctLift N n β b) :=
      (continuous_scaledSpinSqFluct β b).comp continuous_fst
    have hc2 : Continuous (@scaledSpinSqFluctStep N n β b) :=
      continuous_scaledSpinSqFluctStep β b
    exact (hc1.sub hc2).pow 2
  have hg_cont : Continuous (@condSqBase N n β b) := continuous_condSqBase hN β b
  refine condExp_comap_fst_eq β b hf_cont hg_cont fun σ ↦ ?_
  have hterm : ∀ i : Fin n,
      (∫ u : SpherePoint N,
        (scaledSpinSqFluctLift β b (σ, i, u) - scaledSpinSqFluctStep β b (σ, i, u)) ^ 2
        ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i)) =
      (4 * β ^ 4 / ((n : ℝ) ^ 3 * b ^ 4)) *
        (⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2 -
          2 * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ *
            (Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) *
              (β / (n : ℝ)) * ‖cavitySpin σ i‖ ^ 2) +
          ‖cavitySpin σ i‖ ^ 2 *
            (1 - ((N : ℝ) - 1) *
              Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖))) := by
    intro i
    set c := cavitySpin σ i
    set v := (β / (n : ℝ)) • c
    have hpt_u : ∀ u : SpherePoint N,
        (scaledSpinSqFluctLift β b (σ, i, u) - scaledSpinSqFluctStep β b (σ, i, u)) ^ 2 =
        (4 * β ^ 4 / ((n : ℝ) ^ 3 * b ^ 4)) *
          (⟪c, (σ i : VecN N)⟫_ℝ ^ 2 -
            2 * ⟪c, (σ i : VecN N)⟫_ℝ * ⟪c, (u : VecN N)⟫_ℝ +
            ⟪(u : VecN N), c⟫_ℝ ^ 2) := by
      intro u
      rw [scaledSpinSqFluctLift_def, scaledSpinSqFluctStep_def,
        scaledSpinSqFluct_def, scaledSpinSqFluct_def]
      have hS : totalSpin σ = c + (σ i : VecN N) := by
        dsimp only [c]; rw [cavitySpin_def]; abel
      have hS' : totalSpin (stepConfig σ i u) = c + (u : VecN N) := totalSpin_stepConfig σ i u
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      rw [hS, hS', norm_add_sq_real, norm_add_sq_real,
        norm_eq_of_mem_sphere (σ i), norm_eq_of_mem_sphere u]
      calc (Real.sqrt (n : ℝ) * ((β ^ 2 / ((n : ℝ) ^ 2 * b ^ 2)) *
              (‖c‖ ^ 2 + 2 * ⟪c, (σ i : VecN N)⟫_ℝ + 1 ^ 2) - 1) -
            Real.sqrt (n : ℝ) * ((β ^ 2 / ((n : ℝ) ^ 2 * b ^ 2)) *
              (‖c‖ ^ 2 + 2 * ⟪c, (u : VecN N)⟫_ℝ + 1 ^ 2) - 1)) ^ 2
          = (4 * β ^ 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) /
              ((n : ℝ) ^ 4 * b ^ 4)) *
              (⟪c, (σ i : VecN N)⟫_ℝ ^ 2 -
                2 * ⟪c, (σ i : VecN N)⟫_ℝ * ⟪c, (u : VecN N)⟫_ℝ +
                ⟪c, (u : VecN N)⟫_ℝ ^ 2) := by ring
        _ = _ := by
            rw [hsq, real_inner_comm (u : VecN N) c]
            field_simp [hn_pos.ne']
    simp_rw [hpt_u, integral_const_mul]
    congr 1
    have hi0 : Integrable (fun _u : SpherePoint N ↦ ⟪c, (σ i : VecN N)⟫_ℝ ^ 2) (vmfMeasure N v) :=
      integrable_const _
    have hi1 : Integrable (fun u : SpherePoint N ↦
        2 * ⟪c, (σ i : VecN N)⟫_ℝ * ⟪c, (u : VecN N)⟫_ℝ) (vmfMeasure N v) :=
      (continuous_const.mul
        (continuous_const.inner continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : SpherePoint N ↦ ⟪(u : VecN N), c⟫_ℝ ^ 2) (vmfMeasure N v) :=
      ((continuous_subtype_val.inner continuous_const).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub01 :
        (∫ u : SpherePoint N, ⟪c, (σ i : VecN N)⟫_ℝ ^ 2 -
          2 * ⟪c, (σ i : VecN N)⟫_ℝ * ⟪c, (u : VecN N)⟫_ℝ ∂vmfMeasure N v) =
        (∫ _u : SpherePoint N, ⟪c, (σ i : VecN N)⟫_ℝ ^ 2 ∂vmfMeasure N v) -
        ∫ u : SpherePoint N, 2 * ⟪c, (σ i : VecN N)⟫_ℝ * ⟪c, (u : VecN N)⟫_ℝ ∂vmfMeasure N v :=
      integral_sub hi0 hi1
    have hadd012 :
        (∫ u : SpherePoint N,
          (⟪c, (σ i : VecN N)⟫_ℝ ^ 2 - 2 * ⟪c, (σ i : VecN N)⟫_ℝ * ⟪c, (u : VecN N)⟫_ℝ) +
            ⟪(u : VecN N), c⟫_ℝ ^ 2 ∂vmfMeasure N v) =
        (∫ u : SpherePoint N,
          ⟪c, (σ i : VecN N)⟫_ℝ ^ 2 - 2 * ⟪c, (σ i : VecN N)⟫_ℝ * ⟪c, (u : VecN N)⟫_ℝ
          ∂vmfMeasure N v) +
        ∫ u : SpherePoint N, ⟪(u : VecN N), c⟫_ℝ ^ 2 ∂vmfMeasure N v :=
      integral_add (hi0.sub hi1) hi2
    rw [hadd012, hsub01, integral_const, probReal_univ, one_smul, integral_const_mul]
    have hmom1 : (∫ u : SpherePoint N, ⟪c, (u : VecN N)⟫_ℝ ∂vmfMeasure N v) =
        Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖c‖) * (β / (n : ℝ)) * ‖c‖ ^ 2 := by
      rw [integral_inner ((continuous_subtype_val.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))) c, integral_vmfMeasure_coe hN v]
      have hv_norm : ‖v‖ = (β / (n : ℝ)) * ‖c‖ := by
        dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [hv_norm]
      dsimp only [v]
      rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hmom2 : (∫ u : SpherePoint N, ⟪(u : VecN N), c⟫_ℝ ^ 2 ∂vmfMeasure N v) =
        ‖c‖ ^ 2 * (1 - ((N : ℝ) - 1) *
          Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖c‖)) := by
      have hcongr : (fun u : SpherePoint N ↦ ⟪(u : VecN N), c⟫_ℝ ^ 2) =
          fun u : SpherePoint N ↦ ((β / (n : ℝ)) ^ 2)⁻¹ * ⟪(u : VecN N), v⟫_ℝ ^ 2 := by
        funext u
        dsimp only [v]
        rw [inner_smul_right]
        field_simp [hβ.ne', hn_pos.ne']
      rw [hcongr, integral_const_mul, integral_vmfMeasure_inner_self_sq hN v]
      have hv_norm : ‖v‖ = (β / (n : ℝ)) * ‖c‖ := by
        dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [hv_norm]
      field_simp [hβ.ne', hn_pos.ne']
    rw [hmom1, hmom2]
  simp_rw [hterm, ← Finset.mul_sum]
  unfold condSqBase
  field_simp [hn_pos.ne']
  congr 2
  ext x
  ring

end ConditionalQuadratic

/-! ### Remainder Terms $R_2, R_3, R_4, R_5$ and Proposition 2.1 (iii) -/

section RemainderBounds

private def remTermR2 {N n : ℕ} (β b : ℝ) (σ : SpinConfig N n) : ℝ :=
  ∑ i : Fin n,
    (1 - ((N : ℝ) - 1) / β) *
      (‖cavitySpin σ i‖ ^ 2 - (n : ℝ) ^ 2 * b ^ 2 / β ^ 2)

private def remTermR3 {N n : ℕ} (β b : ℝ) (σ : SpinConfig N n) : ℝ :=
  ∑ i : Fin n,
    (‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ - (n : ℝ) ^ 2 * b ^ 3 / β ^ 3)

private def remTermR51 {N n : ℕ} (β : ℝ) (σ : SpinConfig N n) : ℝ :=
  ∑ i : Fin n,
    ((N : ℝ) - 1) *
      (Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) - β⁻¹) *
      ‖cavitySpin σ i‖ ^ 2

private def remTermR52 {N n : ℕ} (β b : ℝ) (σ : SpinConfig N n) : ℝ :=
  ∑ i : Fin n,
    (besselRatio N ((β / (n : ℝ)) * ‖cavitySpin σ i‖) - b / β) *
      ‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ

private lemma integrable_remTermR5_abs_sum {N n : ℕ} (hN : 2 ≤ N) (β b : ℝ) :
    Integrable (fun σ : SpinConfig N n ↦ |remTermR51 β σ| + 2 * |remTermR52 β b σ|)
      (gibbsMeasure N n β) := by
  have : NeZero N := ⟨by omega⟩
  unfold remTermR51 remTermR52
  have hν1 : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  have hc_cont : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦ cavitySpin σ i :=
    continuous_cavitySpin
  have hq_cont : Continuous (Real.besselIRatioDiv (besselOrder N)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Real.analyticAt_besselIRatioDiv hν1 t).continuousAt
  have hf_cont : Continuous (besselRatio N) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Real.analyticAt_besselIRatio hν1 t).continuousAt
  have hc1 : Continuous fun σ : SpinConfig N n ↦
      |∑ i : Fin n, ((N : ℝ) - 1) *
        (Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) - β⁻¹) *
        ‖cavitySpin σ i‖ ^ 2| := by
    have hterm : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
        ((N : ℝ) - 1) *
          (Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) - β⁻¹) *
          ‖cavitySpin σ i‖ ^ 2 := fun i ↦
      (continuous_const.mul ((hq_cont.comp (continuous_const.mul (hc_cont i).norm)).sub
        continuous_const)).mul ((hc_cont i).norm.pow 2)
    fun_prop
  have hc2 : Continuous fun σ : SpinConfig N n ↦
      |∑ i : Fin n, (besselRatio N ((β / (n : ℝ)) * ‖cavitySpin σ i‖) - b / β) *
        ‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ| := by
    have hterm : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
        (besselRatio N ((β / (n : ℝ)) * ‖cavitySpin σ i‖) - b / β) *
          ‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ := fun i ↦
      (((hf_cont.comp (continuous_const.mul (hc_cont i).norm)).sub continuous_const).mul
        (hc_cont i).norm).mul ((hc_cont i).inner (continuous_subtype_val.comp (continuous_apply i)))
    fun_prop
  exact (hc1.add (continuous_const.mul hc2)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma condSqBase_sub_asymptoticVariance_eq {N n : ℕ} (hN : 2 ≤ N) [NeZero n]
    {β : ℝ} (hβ : (N : ℝ) < β) (σ : SpinConfig N n) :
    let b := spontaneousMag hN hβ
    let lam := (1 - β * deriv (besselRatio N) b) / (n : ℝ)
    (1 / (2 * lam)) * condSqBase β b σ - asymptoticVariance N β b =
      (2 * β ^ 4 / ((n : ℝ) ^ 3 * b ^ 4 * (1 - β * deriv (besselRatio N) b))) *
        (remTermR2 β b σ - (2 * b / β) * remTermR3 β b σ + remTermR4 β b σ -
          remTermR51 β σ - 2 * remTermR52 β b σ) := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set b := spontaneousMag hN hβ
  have hb : 0 < b := spontaneousMag_pos hN hβ
  have hstab : 0 < 1 - β * deriv (besselRatio N) b :=
    one_sub_beta_mul_deriv_besselRatio_pos hN hβ
  have hfb : besselRatio N b = b / β := by
    have hb_eq := spontaneousMag_eq hN hβ
    field_simp [hβ_pos.ne']
    linarith
  have hB2_eq : asymptoticVariance N β b =
      (2 * β ^ 4 / ((n : ℝ) ^ 3 * b ^ 4 * (1 - β * deriv (besselRatio N) b))) *
        ∑ _i : Fin n,
          (2 * (1 - ((N : ℝ) - 1) / β) * ((n : ℝ) ^ 2 * b ^ 2 / β ^ 2) -
            (2 * b / β) * ((n : ℝ) ^ 2 * b ^ 3 / β ^ 3)) := by
    rw [asymptoticVariance_def, hfb]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne', hβ_pos.ne', hb.ne', hstab.ne']
    ring
  dsimp only
  rw [hB2_eq]
  unfold condSqBase remTermR2 remTermR3 remTermR51 remTermR52
  simp_rw [remTermR4_def]
  have hpref : (1 / (2 * ((1 - β * deriv (besselRatio N) b) / (n : ℝ)))) *
      (4 * β ^ 4 / ((n : ℝ) ^ 4 * b ^ 4)) =
      2 * β ^ 4 / ((n : ℝ) ^ 3 * b ^ 4 * (1 - β * deriv (besselRatio N) b)) := by
    field_simp [hn_pos.ne', hb.ne', hstab.ne']
    ring
  rw [← mul_assoc, hpref, ← mul_sub]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set c := ‖cavitySpin σ i‖
  set u := ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ
  set q := Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * c)
  have hf_eq : besselRatio N ((β / (n : ℝ)) * c) = (β / (n : ℝ)) * c * q := by
    by_cases hc0 : c = 0
    · simp [hc0, besselRatio_def]
    · have hx_ne : (β / (n : ℝ)) * c ≠ 0 := mul_ne_zero (by positivity) hc0
      dsimp only [q]
      rw [besselRatio_def, Real.besselIRatioDiv_eq_div (besselOrder N) hx_ne]
      field_simp [hx_ne]
  rw [hf_eq]
  field_simp [hn_pos.ne', hβ_pos.ne']
  ring

private lemma cube_mul_div_sqrt_eq {n : ℕ} [NeZero n] (C : ℝ) :
    (n : ℝ) ^ 3 * (C / Real.sqrt (n : ℝ)) = C * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  calc (n : ℝ) ^ 3 * (C / Real.sqrt (n : ℝ))
      = (n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
          (C / Real.sqrt (n : ℝ)) := by rw [hsq]; ring
    _ = C * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by field_simp [hsqn.ne']

private lemma cube_mul_div_sqrt_add_div_le {n : ℕ} [NeZero n] {C β : ℝ} (hβ : 0 ≤ β) :
    (n : ℝ) ^ 3 * (C / Real.sqrt (n : ℝ) + β / (n : ℝ)) ≤
      (C + β) * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  have hsq1 : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  calc (n : ℝ) ^ 3 * (C / Real.sqrt (n : ℝ) + β / (n : ℝ))
      = C * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) + β * (n : ℝ) ^ 2 := by
        have h3 : (n : ℝ) ^ 3 * (β / (n : ℝ)) = β * (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
        rw [mul_add, cube_mul_div_sqrt_eq, h3]
    _ ≤ C * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) + β * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
        refine add_le_add_right ?_ _
        calc β * (n : ℝ) ^ 2 = β * ((n : ℝ) ^ 2 * 1) := by ring
          _ ≤ β * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)) hβ
    _ = (C + β) * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by ring

private lemma expectation_abs_remTermR2_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      ∫ σ : SpinConfig N n, |remTermR2 β b σ| ∂gibbsMeasure N n β ≤ C * (n : ℝ) ^ (5 / 2 : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  set b := spontaneousMag hN hβ
  have hb := spontaneousMag_pos hN hβ
  obtain ⟨C_m, hCm_pos, hmag1⟩ := expectation_abs_magnetization_sub_le hN hβ
  let K : ℝ := |1 - ((N : ℝ) - 1) / β| * (1 + b / β) * (C_m + β)
  have hK_pos : 0 < K := by
    have h1 : 0 < 1 - ((N : ℝ) - 1) / β := by
      rw [sub_pos, div_lt_one hβ_pos]
      linarith
    dsimp only [K]; positivity
  refine ⟨K, hK_pos, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hpt : ∀ σ : SpinConfig N n,
      |remTermR2 β b σ| ≤
        |1 - ((N : ℝ) - 1) / β| * (1 + b / β) * (n : ℝ) ^ 3 *
          (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by
    intro σ
    unfold remTermR2
    calc |∑ i : Fin n, (1 - ((N : ℝ) - 1) / β) *
            (‖cavitySpin σ i‖ ^ 2 - (n : ℝ) ^ 2 * b ^ 2 / β ^ 2)|
        ≤ ∑ i : Fin n, |(1 - ((N : ℝ) - 1) / β) *
            (‖cavitySpin σ i‖ ^ 2 - (n : ℝ) ^ 2 * b ^ 2 / β ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, |1 - ((N : ℝ) - 1) / β| * (1 + b / β) * (n : ℝ) ^ 2 *
            (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, mul_assoc |1 - ((N : ℝ) - 1) / β|, mul_assoc |1 - ((N : ℝ) - 1) / β|]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hfac : ‖cavitySpin σ i‖ ^ 2 - (n : ℝ) ^ 2 * b ^ 2 / β ^ 2 =
              (‖cavitySpin σ i‖ + (n : ℝ) * b / β) *
                (‖cavitySpin σ i‖ - (n : ℝ) * b / β) := by ring
          rw [hfac, abs_mul]
          have hsum_le : |‖cavitySpin σ i‖ + (n : ℝ) * b / β| ≤ (1 + b / β) * (n : ℝ) := by
            rw [abs_of_nonneg (by positivity)]
            linarith [norm_cavitySpin_le σ i, show (n : ℝ) * b / β = (b / β) * (n : ℝ) by ring]
          have hsub_le : |‖cavitySpin σ i‖ - (n : ℝ) * b / β| ≤
              (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) * (n : ℝ) := by
            have htri : |‖cavitySpin σ i‖ - (n : ℝ) * b / β| ≤
                |‖cavitySpin σ i‖ - ‖totalSpin σ‖| + |‖totalSpin σ‖ - (n : ℝ) * b / β| :=
              abs_sub_le _ _ _
            have h2 : |‖totalSpin σ‖ - (n : ℝ) * b / β| ≤
                (n : ℝ) * |β * ‖totalSpin σ‖ / (n : ℝ) - b| := by
              have heq : ‖totalSpin σ‖ - (n : ℝ) * b / β =
                  ((n : ℝ) / β) * (β * ‖totalSpin σ‖ / (n : ℝ) - b) := by
                field_simp [hn_pos.ne', hβ_pos.ne']
              rw [heq, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) / β)]
              have hβ_gt1 : 1 ≤ β := by
                have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
                linarith
              have hdiv_le : (n : ℝ) / β ≤ (n : ℝ) := div_le_self hn_pos.le hβ_gt1
              exact mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg _)
            have h1 := abs_norm_cavitySpin_sub_norm_totalSpin_le σ i
            have hβ_gt1 : 1 ≤ β := by
              have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
              linarith
            have hunit : (1 : ℝ) ≤ (β / (n : ℝ)) * (n : ℝ) := by
              rw [div_mul_cancel₀ _ hn_pos.ne']
              exact hβ_gt1
            linarith
          calc |‖cavitySpin σ i‖ + (n : ℝ) * b / β| * |‖cavitySpin σ i‖ - (n : ℝ) * b / β|
              ≤ ((1 + b / β) * (n : ℝ)) *
                  ((|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) * (n : ℝ)) :=
                mul_le_mul hsum_le hsub_le (abs_nonneg _) (by positivity)
            _ = (1 + b / β) * (n : ℝ) ^ 2 *
                  (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by ring
      _ = |1 - ((N : ℝ) - 1) / β| * (1 + b / β) * (n : ℝ) ^ 3 *
            (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hrpow : (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hn_pos]
    norm_num
  have hi_lhs : Integrable (fun σ : SpinConfig N n ↦ |remTermR2 β b σ|) (gibbsMeasure N n β) := by
    unfold remTermR2
    have hc_cont : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦ cavitySpin σ i :=
      continuous_cavitySpin
    have hcont : Continuous fun σ : SpinConfig N n ↦
        |∑ i : Fin n, (1 - ((N : ℝ) - 1) / β) *
          (‖cavitySpin σ i‖ ^ 2 - (n : ℝ) ^ 2 * b ^ 2 / β ^ 2)| := by
      have hterm : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
          (1 - ((N : ℝ) - 1) / β) * (‖cavitySpin σ i‖ ^ 2 - (n : ℝ) ^ 2 * b ^ 2 / β ^ 2) :=
        fun i ↦ continuous_const.mul (((hc_cont i).norm.pow 2).sub continuous_const)
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_rhs : Integrable (fun σ : SpinConfig N n ↦
      |1 - ((N : ℝ) - 1) / β| * (1 + b / β) * (n : ℝ) ^ 3 *
        (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ))) (gibbsMeasure N n β) := by
    have hcont : Continuous fun σ : SpinConfig N n ↦
        |1 - ((N : ℝ) - 1) / β| * (1 + b / β) * (n : ℝ) ^ 3 *
          (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by
      have hc := continuous_totalSpin (N := N) (n := n)
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ σ : SpinConfig N n, |remTermR2 β b σ| ∂gibbsMeasure N n β
      ≤ ∫ σ : SpinConfig N n,
          |1 - ((N : ℝ) - 1) / β| * (1 + b / β) * (n : ℝ) ^ 3 *
            (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ))
          ∂gibbsMeasure N n β := integral_mono hi_lhs hi_rhs hpt
    _ = |1 - ((N : ℝ) - 1) / β| * (1 + b / β) * (n : ℝ) ^ 3 *
          ((∫ σ : SpinConfig N n, |β * ‖totalSpin σ‖ / (n : ℝ) - b| ∂gibbsMeasure N n β) +
            β / (n : ℝ)) := by
        rw [integral_const_mul,
          integral_add
            (((by have hc := continuous_totalSpin (N := N) (n := n); fun_prop :
              Continuous fun σ : SpinConfig N n ↦
                |β * ‖totalSpin σ‖ / (n : ℝ) - b|)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (integrable_const _),
          integral_const, probReal_univ, one_smul]
    _ ≤ |1 - ((N : ℝ) - 1) / β| * (1 + b / β) * (n : ℝ) ^ 3 *
          (C_m / Real.sqrt (n : ℝ) + β / (n : ℝ)) := by gcongr; exact hmag1 n
    _ ≤ K * (n : ℝ) ^ (5 / 2 : ℝ) := by
        rw [hrpow]
        dsimp only [K]
        have h1 := cube_mul_div_sqrt_add_div_le (n := n) (C := C_m) hβ_pos.le
        calc |1 - ((N : ℝ) - 1) / β| * (1 + b / β) * (n : ℝ) ^ 3 *
              (C_m / Real.sqrt (n : ℝ) + β / (n : ℝ))
            = |1 - ((N : ℝ) - 1) / β| * (1 + b / β) *
                ((n : ℝ) ^ 3 * (C_m / Real.sqrt (n : ℝ) + β / (n : ℝ))) := by ring
          _ ≤ |1 - ((N : ℝ) - 1) / β| * (1 + b / β) *
                ((C_m + β) * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) := by gcongr
          _ = |1 - ((N : ℝ) - 1) / β| * (1 + b / β) * (C_m + β) *
                ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by ring

private lemma expectation_abs_remTermR3_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      ∫ σ : SpinConfig N n, |remTermR3 β b σ| ∂gibbsMeasure N n β ≤ C * (n : ℝ) ^ (5 / 2 : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  set b := spontaneousMag hN hβ
  have hb : 0 < b := spontaneousMag_pos hN hβ
  obtain ⟨C_m, hCm_pos, hmag1⟩ := expectation_abs_magnetization_sub_le hN hβ
  let K : ℝ := (1 + b / β + (b / β) ^ 2) * C_m + 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK_pos, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  have hpt : ∀ σ : SpinConfig N n,
      |remTermR3 β b σ| ≤
        (1 + b / β + (b / β) ^ 2) * (n : ℝ) ^ 3 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| +
          2 * (n : ℝ) ^ 2 := by
    intro σ
    unfold remTermR3
    have hsplit : ∑ i : Fin n,
        (‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ - (n : ℝ) ^ 2 * b ^ 3 / β ^ 3) =
        (‖totalSpin σ‖ ^ 3 - ((n : ℝ) * b / β) ^ 3) +
          ∑ i : Fin n,
            (‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ -
              ‖totalSpin σ‖ * ⟪totalSpin σ, (σ i : VecN N)⟫_ℝ) := by
      have hS3 : ∑ i : Fin n, (‖totalSpin σ‖ * ⟪totalSpin σ, (σ i : VecN N)⟫_ℝ -
          (n : ℝ) ^ 2 * b ^ 3 / β ^ 3) =
          ‖totalSpin σ‖ ^ 3 - ((n : ℝ) * b / β) ^ 3 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, ← totalSpin_def,
          real_inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      rw [← hS3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    have hcube : |‖totalSpin σ‖ ^ 3 - ((n : ℝ) * b / β) ^ 3| ≤
        (1 + b / β + (b / β) ^ 2) * (n : ℝ) ^ 3 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| := by
      set r := ‖totalSpin σ‖
      set m := (n : ℝ) * b / β
      have hfac : r ^ 3 - m ^ 3 = (r ^ 2 + r * m + m ^ 2) * (r - m) := by ring
      have hquad : |r ^ 2 + r * m + m ^ 2| ≤ (1 + b / β + (b / β) ^ 2) * (n : ℝ) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hr_le : r ≤ (n : ℝ) := norm_totalSpin_le σ
        have hm_eq : m = (b / β) * (n : ℝ) := by dsimp only [m]; ring
        have hr2 : r ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_le 2
        have hrm : r * m ≤ (b / β) * (n : ℝ) ^ 2 := by
          calc r * m ≤ (n : ℝ) * ((b / β) * (n : ℝ)) := by
                rw [hm_eq]; exact mul_le_mul_of_nonneg_right hr_le (by positivity)
            _ = (b / β) * (n : ℝ) ^ 2 := by ring
        have hm2 : m ^ 2 = (b / β) ^ 2 * (n : ℝ) ^ 2 := by rw [hm_eq]; ring
        linarith
      have hsub : |r - m| ≤ (n : ℝ) * |β * r / (n : ℝ) - b| := by
        have heq : r - m = ((n : ℝ) / β) * (β * r / (n : ℝ) - b) := by
          dsimp only [m]; field_simp [hn_pos.ne', hβ_pos.ne']
        rw [heq, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) / β)]
        have hβ_gt1 : 1 ≤ β := by
          have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        exact mul_le_mul_of_nonneg_right (div_le_self hn_pos.le hβ_gt1) (abs_nonneg _)
      rw [hfac, abs_mul]
      calc |r ^ 2 + r * m + m ^ 2| * |r - m|
          ≤ ((1 + b / β + (b / β) ^ 2) * (n : ℝ) ^ 2) * ((n : ℝ) * |β * r / (n : ℝ) - b|) :=
            mul_le_mul hquad hsub (abs_nonneg _) (by positivity)
        _ = (1 + b / β + (b / β) ^ 2) * (n : ℝ) ^ 3 * |β * r / (n : ℝ) - b| := by ring
    have hdiff_sum : |∑ i : Fin n,
        (‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ -
          ‖totalSpin σ‖ * ⟪totalSpin σ, (σ i : VecN N)⟫_ℝ)| ≤ 2 * (n : ℝ) ^ 2 := by
      calc |∑ i : Fin n,
            (‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ -
              ‖totalSpin σ‖ * ⟪totalSpin σ, (σ i : VecN N)⟫_ℝ)|
          ≤ ∑ i : Fin n,
              |‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ -
                ‖totalSpin σ‖ * ⟪totalSpin σ, (σ i : VecN N)⟫_ℝ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, 2 * (n : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 : ‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ -
                ‖totalSpin σ‖ * ⟪totalSpin σ, (σ i : VecN N)⟫_ℝ =
                (‖cavitySpin σ i‖ - ‖totalSpin σ‖) * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ -
                  ‖totalSpin σ‖ * 1 := by
              have hin : ⟪totalSpin σ, (σ i : VecN N)⟫_ℝ =
                  ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ + 1 := by
                rw [cavitySpin_def, inner_sub_left, real_inner_self_eq_norm_sq,
                  norm_eq_of_mem_sphere (σ i)]
                ring
              rw [hin]; ring
            rw [h1]
            have hin_abs : |⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ| ≤ (n : ℝ) := by
              calc |⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ|
                  ≤ ‖cavitySpin σ i‖ * ‖(σ i : VecN N)‖ := abs_real_inner_le_norm _ _
                _ ≤ (n : ℝ) * 1 := by
                    rw [norm_eq_of_mem_sphere (σ i)]
                    exact mul_le_mul_of_nonneg_right (norm_cavitySpin_le σ i) zero_le_one
                _ = (n : ℝ) := mul_one _
            calc |(‖cavitySpin σ i‖ - ‖totalSpin σ‖) * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ -
                    ‖totalSpin σ‖ * 1|
                ≤ |(‖cavitySpin σ i‖ - ‖totalSpin σ‖) * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ| +
                    |‖totalSpin σ‖ * 1| := abs_sub _ _
              _ ≤ 1 * (n : ℝ) + (n : ℝ) := by
                  rw [abs_mul, abs_mul, abs_one, mul_one, abs_of_nonneg (norm_nonneg _)]
                  exact add_le_add
                    (mul_le_mul (abs_norm_cavitySpin_sub_norm_totalSpin_le σ i) hin_abs
                      (abs_nonneg _) zero_le_one)
                    (norm_totalSpin_le σ)
              _ = 2 * (n : ℝ) := by ring
        _ = 2 * (n : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    exact (abs_add_le _ _).trans (add_le_add hcube hdiff_sum)
  have hrpow : (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hn_pos]
    norm_num
  have hi_lhs : Integrable (fun σ : SpinConfig N n ↦ |remTermR3 β b σ|) (gibbsMeasure N n β) := by
    unfold remTermR3
    have hc_cont : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦ cavitySpin σ i :=
      continuous_cavitySpin
    have hcont : Continuous fun σ : SpinConfig N n ↦
        |∑ i : Fin n, (‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ -
          (n : ℝ) ^ 2 * b ^ 3 / β ^ 3)| := by
      have hterm : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
          ‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ -
            (n : ℝ) ^ 2 * b ^ 3 / β ^ 3 := fun i ↦
        ((hc_cont i).norm.mul ((hc_cont i).inner
          (continuous_subtype_val.comp (continuous_apply i)))).sub continuous_const
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_rhs : Integrable (fun σ : SpinConfig N n ↦
      (1 + b / β + (b / β) ^ 2) * (n : ℝ) ^ 3 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| +
        2 * (n : ℝ) ^ 2) (gibbsMeasure N n β) := by
    have hcont : Continuous fun σ : SpinConfig N n ↦
        (1 + b / β + (b / β) ^ 2) * (n : ℝ) ^ 3 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| +
          2 * (n : ℝ) ^ 2 := by
      have hc := continuous_totalSpin (N := N) (n := n)
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ σ : SpinConfig N n, |remTermR3 β b σ| ∂gibbsMeasure N n β
      ≤ ∫ σ : SpinConfig N n,
          ((1 + b / β + (b / β) ^ 2) * (n : ℝ) ^ 3 * |β * ‖totalSpin σ‖ / (n : ℝ) - b| +
            2 * (n : ℝ) ^ 2)
          ∂gibbsMeasure N n β := integral_mono hi_lhs hi_rhs hpt
    _ = (1 + b / β + (b / β) ^ 2) * (n : ℝ) ^ 3 *
          (∫ σ : SpinConfig N n, |β * ‖totalSpin σ‖ / (n : ℝ) - b| ∂gibbsMeasure N n β) +
          2 * (n : ℝ) ^ 2 := by
        rw [integral_add
          (((by have hc := continuous_totalSpin (N := N) (n := n); fun_prop :
            Continuous fun σ : SpinConfig N n ↦
              (1 + b / β + (b / β) ^ 2) * (n : ℝ) ^ 3 *
                |β * ‖totalSpin σ‖ / (n : ℝ) - b|)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ (1 + b / β + (b / β) ^ 2) * (n : ℝ) ^ 3 * (C_m / Real.sqrt (n : ℝ)) +
          2 * (n : ℝ) ^ 2 := by gcongr; exact hmag1 n
    _ ≤ K * (n : ℝ) ^ (5 / 2 : ℝ) := by
        rw [hrpow]
        dsimp only [K]
        have h1 : (n : ℝ) ^ 3 * (C_m / Real.sqrt (n : ℝ)) =
            C_m * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := cube_mul_div_sqrt_eq C_m
        have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
          have hsq1 : 1 ≤ Real.sqrt (n : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
          calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by gcongr
        nlinarith [show 0 ≤ (1 + b / β + (b / β) ^ 2) by positivity]

private lemma expectation_abs_remTermR5_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      ∫ σ : SpinConfig N n, (|remTermR51 β σ| + 2 * |remTermR52 β b σ|) ∂gibbsMeasure N n β ≤
        C * (n : ℝ) ^ (5 / 2 : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  have hN1_nn : 0 ≤ (N : ℝ) - 1 := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set b := spontaneousMag hN hβ
  have hb : 0 < b := spontaneousMag_pos hN hβ
  obtain ⟨C_m, hCm_pos, hmag1⟩ := expectation_abs_magnetization_sub_le hN hβ
  have hqb : Real.besselIRatioDiv (besselOrder N) b = β⁻¹ := by
    rw [Real.besselIRatioDiv_eq_div (besselOrder N) hb.ne', ← besselRatio_def]
    have hb_eq := spontaneousMag_eq hN hβ
    field_simp [hb.ne', hβ_pos.ne']
    linarith
  have hfb : besselRatio N b = b / β := by
    have hb_eq := spontaneousMag_eq hN hβ
    field_simp [hβ_pos.ne']
    linarith
  let K : ℝ := (5 * ((N : ℝ) - 1) + 2) * (C_m + β)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK_pos, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  have hpt : ∀ σ : SpinConfig N n,
      |remTermR51 β σ| + 2 * |remTermR52 β b σ| ≤
        (5 * ((N : ℝ) - 1) + 2) * (n : ℝ) ^ 3 *
          (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by
    intro σ
    have hbi_sub : ∀ i : Fin n,
        |(β / (n : ℝ)) * ‖cavitySpin σ i‖ - b| ≤
          |β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ) := by
      intro i
      have h1 : (β / (n : ℝ)) * ‖cavitySpin σ i‖ - b =
          (β * ‖totalSpin σ‖ / (n : ℝ) - b) +
            (β / (n : ℝ)) * (‖cavitySpin σ i‖ - ‖totalSpin σ‖) := by ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      gcongr
      rw [abs_mul, abs_of_pos (by positivity : 0 < β / (n : ℝ))]
      exact mul_le_of_le_one_right (by positivity) (abs_norm_cavitySpin_sub_norm_totalSpin_le σ i)
    have hr51 : |remTermR51 β σ| ≤
        5 * ((N : ℝ) - 1) * (n : ℝ) ^ 3 *
          (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by
      unfold remTermR51
      calc |∑ i : Fin n, ((N : ℝ) - 1) *
              (Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) - β⁻¹) *
              ‖cavitySpin σ i‖ ^ 2|
          ≤ ∑ i : Fin n, |((N : ℝ) - 1) *
              (Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) - β⁻¹) *
              ‖cavitySpin σ i‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, 5 * ((N : ℝ) - 1) * (n : ℝ) ^ 2 *
              (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hN1_nn,
              abs_of_nonneg (sq_nonneg ‖cavitySpin σ i‖), ← hqb]
            have hlip := abs_besselIRatioDiv_sub_le hN
              (by positivity : 0 ≤ (β / (n : ℝ)) * ‖cavitySpin σ i‖) hb.le
            have hcsq : ‖cavitySpin σ i‖ ^ 2 ≤ (n : ℝ) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_cavitySpin_le σ i) 2
            calc ((N : ℝ) - 1) *
                  |Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) -
                    Real.besselIRatioDiv (besselOrder N) b| * ‖cavitySpin σ i‖ ^ 2
                ≤ ((N : ℝ) - 1) * (5 * |(β / (n : ℝ)) * ‖cavitySpin σ i‖ - b|) * (n : ℝ) ^ 2 := by
                  gcongr
              _ ≤ ((N : ℝ) - 1) * (5 * (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ))) *
                    (n : ℝ) ^ 2 := by
                  gcongr; exact hbi_sub i
              _ = 5 * ((N : ℝ) - 1) * (n : ℝ) ^ 2 *
                    (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by ring
        _ = 5 * ((N : ℝ) - 1) * (n : ℝ) ^ 3 *
              (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hr52 : |remTermR52 β b σ| ≤
        (n : ℝ) ^ 3 * (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by
      unfold remTermR52
      calc |∑ i : Fin n, (besselRatio N ((β / (n : ℝ)) * ‖cavitySpin σ i‖) - b / β) *
              ‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ|
          ≤ ∑ i : Fin n, |(besselRatio N ((β / (n : ℝ)) * ‖cavitySpin σ i‖) - b / β) *
              ‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (n : ℝ) ^ 2 * (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), ← hfb]
            have hlip := abs_besselRatio_sub_le hN
              (by positivity : 0 ≤ (β / (n : ℝ)) * ‖cavitySpin σ i‖) hb.le
            have hin_abs : |⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ| ≤ (n : ℝ) := by
              calc |⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ|
                  ≤ ‖cavitySpin σ i‖ * ‖(σ i : VecN N)‖ := abs_real_inner_le_norm _ _
                _ ≤ (n : ℝ) * 1 := by
                    rw [norm_eq_of_mem_sphere (σ i)]
                    exact mul_le_mul_of_nonneg_right (norm_cavitySpin_le σ i) zero_le_one
                _ = (n : ℝ) := mul_one _
            have hc_le : ‖cavitySpin σ i‖ ≤ (n : ℝ) := norm_cavitySpin_le σ i
            calc |besselRatio N ((β / (n : ℝ)) * ‖cavitySpin σ i‖) - besselRatio N b| *
                  ‖cavitySpin σ i‖ * |⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ|
                ≤ |(β / (n : ℝ)) * ‖cavitySpin σ i‖ - b| * (n : ℝ) * (n : ℝ) := by gcongr
              _ ≤ (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) * (n : ℝ) * (n : ℝ) := by
                  gcongr; exact hbi_sub i
              _ = (n : ℝ) ^ 2 * (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by ring
        _ = (n : ℝ) ^ 3 * (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hdiff_nn : 0 ≤ |β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ) := by positivity
    nlinarith
  have hrpow : (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hn_pos]
    norm_num
  have hi_lhs : Integrable (fun σ : SpinConfig N n ↦ |remTermR51 β σ| + 2 * |remTermR52 β b σ|)
      (gibbsMeasure N n β) := integrable_remTermR5_abs_sum hN β b
  have hi_rhs : Integrable (fun σ : SpinConfig N n ↦
      (5 * ((N : ℝ) - 1) + 2) * (n : ℝ) ^ 3 *
        (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ))) (gibbsMeasure N n β) := by
    have hcont : Continuous fun σ : SpinConfig N n ↦
        (5 * ((N : ℝ) - 1) + 2) * (n : ℝ) ^ 3 *
          (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ)) := by
      have hc := continuous_totalSpin (N := N) (n := n)
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ σ : SpinConfig N n, (|remTermR51 β σ| + 2 * |remTermR52 β b σ|) ∂gibbsMeasure N n β
      ≤ ∫ σ : SpinConfig N n,
          (5 * ((N : ℝ) - 1) + 2) * (n : ℝ) ^ 3 *
            (|β * ‖totalSpin σ‖ / (n : ℝ) - b| + β / (n : ℝ))
          ∂gibbsMeasure N n β := integral_mono hi_lhs hi_rhs hpt
    _ = (5 * ((N : ℝ) - 1) + 2) * (n : ℝ) ^ 3 *
          ((∫ σ : SpinConfig N n, |β * ‖totalSpin σ‖ / (n : ℝ) - b| ∂gibbsMeasure N n β) +
            β / (n : ℝ)) := by
        rw [integral_const_mul,
          integral_add
            (((by have hc := continuous_totalSpin (N := N) (n := n); fun_prop :
              Continuous fun σ : SpinConfig N n ↦
                |β * ‖totalSpin σ‖ / (n : ℝ) - b|)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (integrable_const _),
          integral_const, probReal_univ, one_smul]
    _ ≤ (5 * ((N : ℝ) - 1) + 2) * (n : ℝ) ^ 3 *
          (C_m / Real.sqrt (n : ℝ) + β / (n : ℝ)) := by gcongr; exact hmag1 n
    _ ≤ K * (n : ℝ) ^ (5 / 2 : ℝ) := by
        rw [hrpow]
        dsimp only [K]
        have h1 := cube_mul_div_sqrt_add_div_le (n := n) (C := C_m) hβ_pos.le
        calc (5 * ((N : ℝ) - 1) + 2) * (n : ℝ) ^ 3 *
              (C_m / Real.sqrt (n : ℝ) + β / (n : ℝ))
            = (5 * ((N : ℝ) - 1) + 2) *
                ((n : ℝ) ^ 3 * (C_m / Real.sqrt (n : ℝ) + β / (n : ℝ))) := by ring
          _ ≤ (5 * ((N : ℝ) - 1) + 2) * ((C_m + β) * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) := by
              gcongr
          _ = (5 * ((N : ℝ) - 1) + 2) * (C_m + β) * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by ring

/-- **Proposition 2.1 (iii)**: for $\beta > N \ge 2$,
$$\mathbb{E}\left|\frac{1}{2\lambda} \mathbb{E}\left[(W_n - W_n')^2 \mid W_n\right] - B^2\right|
  \le \frac{C}{\sqrt{n}}.$$ -/
theorem expectation_abs_condExp_sq_sub_asymptoticVariance_le {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      let lam := (1 - β * deriv (besselRatio N) b) / (n : ℝ)
      let mW := MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance
      ∫ ω : GibbsStepSpace N n,
        |(1 / (2 * lam)) *
          ((gibbsStepMeasure N n β)[fun ω' ↦
            (scaledSpinSqFluctLift β b ω' - scaledSpinSqFluctStep β b ω') ^ 2 | mW] ω) -
          asymptoticVariance N β b| ∂gibbsStepMeasure N n β ≤
        C / Real.sqrt (n : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  set b := spontaneousMag hN hβ
  have hb : 0 < b := spontaneousMag_pos hN hβ
  have hstab : 0 < 1 - β * deriv (besselRatio N) b :=
    one_sub_beta_mul_deriv_besselRatio_pos hN hβ
  obtain ⟨C₂, hC₂_pos, hR2⟩ := expectation_abs_remTermR2_le hN hβ
  obtain ⟨C₃, hC₃_pos, hR3⟩ := expectation_abs_remTermR3_le hN hβ
  obtain ⟨C₄, hC₄_pos, hR4⟩ := expectation_abs_remTermR4_le hN hβ
  obtain ⟨C₅, hC₅_pos, hR5⟩ := expectation_abs_remTermR5_le hN hβ
  let pref : ℝ := 2 * β ^ 4 / (b ^ 4 * (1 - β * deriv (besselRatio N) b))
  have hpref_pos : 0 < pref := by dsimp only [pref]; positivity
  refine ⟨pref * (C₂ + (2 * b / β) * C₃ + C₄ + C₅),
    mul_pos hpref_pos (by positivity), fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set lam := (1 - β * deriv (besselRatio N) b) / (n : ℝ)
  have hmW :
      MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) (inferInstance : MeasurableSpace ℝ) ≤
        (inferInstance : MeasurableSpace (GibbsStepSpace N n)) :=
    ((continuous_scaledSpinSqFluct β b).comp continuous_fst).measurable.comap_le
  have hcond_cont : Continuous (@condSqBase N n β b) := continuous_condSqBase hN β b
  have hcond_int : Integrable (fun ω' : GibbsStepSpace N n ↦ (1 / (2 * lam)) * condSqBase β b ω'.1)
      (gibbsStepMeasure N n β) :=
    ((continuous_const.mul (hcond_cont.comp continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hce_eq : (fun ω : GibbsStepSpace N n ↦
        (1 / (2 * lam)) *
          ((gibbsStepMeasure N n β)[fun ω' ↦
            (scaledSpinSqFluctLift β b ω' - scaledSpinSqFluctStep β b ω') ^ 2 |
              MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance] ω) -
          asymptoticVariance N β b) =ᵐ[gibbsStepMeasure N n β]
      (gibbsStepMeasure N n β)[fun ω' : GibbsStepSpace N n ↦
        (1 / (2 * lam)) * condSqBase β b ω'.1 - asymptoticVariance N β b |
          MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance] := by
    have h1 := condExp_scaledSpinSqFluctLift_sub_step_sq (N := N) (n := n) hN (b := b) hβ_pos
    have hsmul :
        (gibbsStepMeasure N n β)[(1 / (2 * lam)) •
          (fun ω' : GibbsStepSpace N n ↦ condSqBase β b ω'.1) |
            MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance]
          =ᵐ[gibbsStepMeasure N n β]
        (1 / (2 * lam)) •
          (gibbsStepMeasure N n β)[fun ω' : GibbsStepSpace N n ↦ condSqBase β b ω'.1 |
            MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance] :=
      condExp_smul (1 / (2 * lam))
        (fun ω' : GibbsStepSpace N n ↦ condSqBase β b ω'.1)
        (MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance)
    have hsub := condExp_sub
      (f := (1 / (2 * lam)) • (fun ω' : GibbsStepSpace N n ↦ condSqBase β b ω'.1))
      hcond_int
      (integrable_const (asymptoticVariance N β b))
      (MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance)
    have hconst := condExp_const (μ := gibbsStepMeasure N n β) hmW (asymptoticVariance N β b)
    have hsub_fn :
        (fun ω' : GibbsStepSpace N n ↦
          (1 / (2 * lam)) * condSqBase β b ω'.1 - asymptoticVariance N β b) =
        ((1 / (2 * lam)) • (fun ω' : GibbsStepSpace N n ↦ condSqBase β b ω'.1)) -
          fun _ ↦ asymptoticVariance N β b := rfl
    filter_upwards [h1, hsmul, hsub, Filter.EventuallyEq.of_eq hconst] with ω h1w h2w h3w h4w
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h2w h3w
    rw [hsub_fn, h1w, ← h2w, h3w, h4w]
  have habs_congr : (∫ ω : GibbsStepSpace N n,
        |(1 / (2 * lam)) *
          ((gibbsStepMeasure N n β)[fun ω' ↦
            (scaledSpinSqFluctLift β b ω' - scaledSpinSqFluctStep β b ω') ^ 2 |
              MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance] ω) -
          asymptoticVariance N β b| ∂gibbsStepMeasure N n β) =
      ∫ ω : GibbsStepSpace N n,
        |(gibbsStepMeasure N n β)[fun ω' : GibbsStepSpace N n ↦
          (1 / (2 * lam)) * condSqBase β b ω'.1 - asymptoticVariance N β b |
            MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance] ω|
        ∂gibbsStepMeasure N n β :=
    integral_congr_ae (hce_eq.mono fun _ hω ↦ congrArg abs hω)
  have hce_le : (∫ ω : GibbsStepSpace N n,
        |(gibbsStepMeasure N n β)[fun ω' : GibbsStepSpace N n ↦
          (1 / (2 * lam)) * condSqBase β b ω'.1 - asymptoticVariance N β b |
            MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance] ω|
        ∂gibbsStepMeasure N n β) ≤
      ∫ ω : GibbsStepSpace N n,
        |(1 / (2 * lam)) * condSqBase β b ω.1 - asymptoticVariance N β b|
        ∂gibbsStepMeasure N n β :=
    integral_abs_condExp_le _
  have hmarg : (∫ ω : GibbsStepSpace N n,
        |(1 / (2 * lam)) * condSqBase β b ω.1 - asymptoticVariance N β b|
        ∂gibbsStepMeasure N n β) =
      ∫ σ : SpinConfig N n,
        |(1 / (2 * lam)) * condSqBase β b σ - asymptoticVariance N β b|
        ∂gibbsMeasure N n β := by
    rw [← gibbsStepMeasure_map_fst N n β]
    exact (integral_map continuous_fst.measurable.aemeasurable
      ((continuous_const.mul hcond_cont).sub continuous_const).abs.aestronglyMeasurable).symm
  have hpt_decomp : ∀ σ : SpinConfig N n,
      |(1 / (2 * lam)) * condSqBase β b σ - asymptoticVariance N β b| ≤
        (pref / (n : ℝ) ^ 3) *
          (|remTermR2 β b σ| + (2 * b / β) * |remTermR3 β b σ| + |remTermR4 β b σ| +
            (|remTermR51 β σ| + 2 * |remTermR52 β b σ|)) := by
    intro σ
    rw [condSqBase_sub_asymptoticVariance_eq hN hβ σ, abs_mul,
      abs_of_pos (by positivity :
        0 < 2 * β ^ 4 / ((n : ℝ) ^ 3 * b ^ 4 * (1 - β * deriv (besselRatio N) b)))]
    have hpref_eq : 2 * β ^ 4 / ((n : ℝ) ^ 3 * b ^ 4 * (1 - β * deriv (besselRatio N) b)) =
        pref / (n : ℝ) ^ 3 := by
      dsimp only [pref]
      field_simp [hn_pos.ne', hβ_pos.ne', hb.ne', hstab.ne']
    rw [hpref_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |remTermR2 β b σ - (2 * b / β) * remTermR3 β b σ + remTermR4 β b σ -
            remTermR51 β σ - 2 * remTermR52 β b σ|
        ≤ |remTermR2 β b σ - (2 * b / β) * remTermR3 β b σ + remTermR4 β b σ| +
            |remTermR51 β σ + 2 * remTermR52 β b σ| := by
          have heq : remTermR2 β b σ - (2 * b / β) * remTermR3 β b σ + remTermR4 β b σ -
              remTermR51 β σ - 2 * remTermR52 β b σ =
            (remTermR2 β b σ - (2 * b / β) * remTermR3 β b σ + remTermR4 β b σ) -
              (remTermR51 β σ + 2 * remTermR52 β b σ) := by ring
          rw [heq]; exact abs_sub _ _
      _ ≤ (|remTermR2 β b σ - (2 * b / β) * remTermR3 β b σ| + |remTermR4 β b σ|) +
            (|remTermR51 β σ| + 2 * |remTermR52 β b σ|) := by
          refine add_le_add (abs_add_le _ _) ?_
          calc |remTermR51 β σ + 2 * remTermR52 β b σ|
              ≤ |remTermR51 β σ| + |2 * remTermR52 β b σ| := abs_add_le _ _
            _ = |remTermR51 β σ| + 2 * |remTermR52 β b σ| := by
                rw [abs_mul (2 : ℝ) (remTermR52 β b σ), abs_of_pos (a := (2 : ℝ)) two_pos]
      _ ≤ (|remTermR2 β b σ| + (2 * b / β) * |remTermR3 β b σ| + |remTermR4 β b σ|) +
            (|remTermR51 β σ| + 2 * |remTermR52 β b σ|) := by
          gcongr
          calc |remTermR2 β b σ - (2 * b / β) * remTermR3 β b σ|
              ≤ |remTermR2 β b σ| + |(2 * b / β) * remTermR3 β b σ| := abs_sub _ _
            _ = |remTermR2 β b σ| + (2 * b / β) * |remTermR3 β b σ| := by
                rw [abs_mul (2 * b / β) (remTermR3 β b σ),
                  abs_of_pos (a := 2 * b / β) (by positivity)]
  have hi_r2 : Integrable (fun σ : SpinConfig N n ↦ |remTermR2 β b σ|) (gibbsMeasure N n β) := by
    unfold remTermR2
    have hS_cont : Continuous (@totalSpin N n) := continuous_totalSpin
    have hc_cont : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦ cavitySpin σ i := fun i ↦ by
      simp_rw [cavitySpin_def]
      exact hS_cont.sub (continuous_subtype_val.comp (continuous_apply i))
    have hcont : Continuous fun σ : SpinConfig N n ↦
        |∑ i : Fin n,
          (1 - ((N : ℝ) - 1) / β) * (‖cavitySpin σ i‖ ^ 2 - (n : ℝ) ^ 2 * b ^ 2 / β ^ 2)| := by
      have hterm : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
          (1 - ((N : ℝ) - 1) / β) * (‖cavitySpin σ i‖ ^ 2 - (n : ℝ) ^ 2 * b ^ 2 / β ^ 2) :=
        fun i ↦ continuous_const.mul (((hc_cont i).norm.pow 2).sub continuous_const)
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_r3 : Integrable (fun σ : SpinConfig N n ↦ (2 * b / β) * |remTermR3 β b σ|)
      (gibbsMeasure N n β) := by
    unfold remTermR3
    have hS_cont : Continuous (@totalSpin N n) := continuous_totalSpin
    have hc_cont : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦ cavitySpin σ i := fun i ↦ by
      simp_rw [cavitySpin_def]
      exact hS_cont.sub (continuous_subtype_val.comp (continuous_apply i))
    have hcont : Continuous fun σ : SpinConfig N n ↦
        (2 * b / β) * |∑ i : Fin n,
          (‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ -
            (n : ℝ) ^ 2 * b ^ 3 / β ^ 3)| := by
      have hterm : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
          ‖cavitySpin σ i‖ * ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ -
            (n : ℝ) ^ 2 * b ^ 3 / β ^ 3 := fun i ↦
        ((hc_cont i).norm.mul ((hc_cont i).inner
          (continuous_subtype_val.comp (continuous_apply i)))).sub continuous_const
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_r4 : Integrable (fun σ : SpinConfig N n ↦ |remTermR4 β b σ|) (gibbsMeasure N n β) := by
    simp_rw [remTermR4_def]
    have hS_cont : Continuous (@totalSpin N n) := continuous_totalSpin
    have hc_cont : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦ cavitySpin σ i := fun i ↦ by
      simp_rw [cavitySpin_def]
      exact hS_cont.sub (continuous_subtype_val.comp (continuous_apply i))
    have hcont : Continuous fun σ : SpinConfig N n ↦
        |∑ i : Fin n, (⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2 -
          (1 - ((N : ℝ) - 1) / β) * ((n : ℝ) ^ 2 * b ^ 2 / β ^ 2))| := by
      have hterm : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦
          ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ ^ 2 -
            (1 - ((N : ℝ) - 1) / β) * ((n : ℝ) ^ 2 * b ^ 2 / β ^ 2) := fun i ↦
        (((hc_cont i).inner (continuous_subtype_val.comp (continuous_apply i))).pow 2).sub
          continuous_const
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_r5 : Integrable (fun σ : SpinConfig N n ↦ |remTermR51 β σ| + 2 * |remTermR52 β b σ|)
      (gibbsMeasure N n β) := integrable_remTermR5_abs_sum hN β b
  have hsum_int : Integrable (fun σ : SpinConfig N n ↦
      (pref / (n : ℝ) ^ 3) *
        (|remTermR2 β b σ| + (2 * b / β) * |remTermR3 β b σ| + |remTermR4 β b σ| +
          (|remTermR51 β σ| + 2 * |remTermR52 β b σ|))) (gibbsMeasure N n β) :=
    (((hi_r2.add hi_r3).add hi_r4).add hi_r5).const_mul (pref / (n : ℝ) ^ 3)
  have hpow_div : (n : ℝ) ^ (5 / 2 : ℝ) / (n : ℝ) ^ 3 = (Real.sqrt (n : ℝ))⁻¹ := by
    have hrpow : (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hn_pos]
      norm_num
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    rw [hrpow]
    calc ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) / (n : ℝ) ^ 3
        = ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) /
            ((n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by rw [hsq]; ring
      _ = (Real.sqrt (n : ℝ))⁻¹ := by field_simp [hn_pos.ne', hsqn.ne']
  calc ∫ ω : GibbsStepSpace N n,
        |(1 / (2 * lam)) *
          ((gibbsStepMeasure N n β)[fun ω' ↦
            (scaledSpinSqFluctLift β b ω' - scaledSpinSqFluctStep β b ω') ^ 2 |
              MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance] ω) -
          asymptoticVariance N β b| ∂gibbsStepMeasure N n β
      ≤ ∫ σ : SpinConfig N n,
          |(1 / (2 * lam)) * condSqBase β b σ - asymptoticVariance N β b|
          ∂gibbsMeasure N n β := by
        rw [habs_congr]; exact hce_le.trans_eq hmarg
    _ ≤ ∫ σ : SpinConfig N n,
          (pref / (n : ℝ) ^ 3) *
            (|remTermR2 β b σ| + (2 * b / β) * |remTermR3 β b σ| + |remTermR4 β b σ| +
              (|remTermR51 β σ| + 2 * |remTermR52 β b σ|))
          ∂gibbsMeasure N n β :=
        integral_mono
          (((continuous_const.mul hcond_cont).sub
            continuous_const).abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          hsum_int hpt_decomp
    _ = (pref / (n : ℝ) ^ 3) *
          ((∫ σ : SpinConfig N n, |remTermR2 β b σ| ∂gibbsMeasure N n β) +
            (2 * b / β) * (∫ σ : SpinConfig N n, |remTermR3 β b σ| ∂gibbsMeasure N n β) +
            (∫ σ : SpinConfig N n, |remTermR4 β b σ| ∂gibbsMeasure N n β) +
            ∫ σ : SpinConfig N n, (|remTermR51 β σ| + 2 * |remTermR52 β b σ|)
              ∂gibbsMeasure N n β) := by
        rw [integral_const_mul]
        congr 1
        have h1234 :
            (∫ σ : SpinConfig N n,
              (|remTermR2 β b σ| + (2 * b / β) * |remTermR3 β b σ| + |remTermR4 β b σ|) +
                (|remTermR51 β σ| + 2 * |remTermR52 β b σ|) ∂gibbsMeasure N n β) =
            (∫ σ : SpinConfig N n,
              |remTermR2 β b σ| + (2 * b / β) * |remTermR3 β b σ| + |remTermR4 β b σ|
              ∂gibbsMeasure N n β) +
            ∫ σ : SpinConfig N n,
              |remTermR51 β σ| + 2 * |remTermR52 β b σ| ∂gibbsMeasure N n β :=
          integral_add ((hi_r2.add hi_r3).add hi_r4) hi_r5
        have h123 :
            (∫ σ : SpinConfig N n,
              (|remTermR2 β b σ| + (2 * b / β) * |remTermR3 β b σ|) + |remTermR4 β b σ|
              ∂gibbsMeasure N n β) =
            (∫ σ : SpinConfig N n,
              |remTermR2 β b σ| + (2 * b / β) * |remTermR3 β b σ| ∂gibbsMeasure N n β) +
            ∫ σ : SpinConfig N n, |remTermR4 β b σ| ∂gibbsMeasure N n β :=
          integral_add (hi_r2.add hi_r3) hi_r4
        have h12 :
            (∫ σ : SpinConfig N n,
              |remTermR2 β b σ| + (2 * b / β) * |remTermR3 β b σ| ∂gibbsMeasure N n β) =
            (∫ σ : SpinConfig N n, |remTermR2 β b σ| ∂gibbsMeasure N n β) +
            ∫ σ : SpinConfig N n, (2 * b / β) * |remTermR3 β b σ| ∂gibbsMeasure N n β :=
          integral_add hi_r2 hi_r3
        rw [h1234, h123, h12, integral_const_mul]
    _ ≤ (pref / (n : ℝ) ^ 3) *
          (C₂ * (n : ℝ) ^ (5 / 2 : ℝ) + (2 * b / β) * (C₃ * (n : ℝ) ^ (5 / 2 : ℝ)) +
            C₄ * (n : ℝ) ^ (5 / 2 : ℝ) + C₅ * (n : ℝ) ^ (5 / 2 : ℝ)) := by
        gcongr
        · exact hR2 n
        · exact hR3 n
        · exact hR4 n
        · exact hR5 n
    _ = pref * (C₂ + (2 * b / β) * C₃ + C₄ + C₅) / Real.sqrt (n : ℝ) := by
        have h1 : (pref / (n : ℝ) ^ 3) *
              (C₂ * (n : ℝ) ^ (5 / 2 : ℝ) + (2 * b / β) * (C₃ * (n : ℝ) ^ (5 / 2 : ℝ)) +
                C₄ * (n : ℝ) ^ (5 / 2 : ℝ) + C₅ * (n : ℝ) ^ (5 / 2 : ℝ)) =
            pref * (C₂ + (2 * b / β) * C₃ + C₄ + C₅) * ((n : ℝ) ^ (5 / 2 : ℝ) / (n : ℝ) ^ 3) := by
          ring
        rw [h1, hpow_div, ← div_eq_mul_inv]

end RemainderBounds

end Papers.arxiv_1903_02216

end

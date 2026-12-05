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

public import PaperLib.Probability.SteinMethod.ExchangeablePair.ApproxLinearBound
public import Papers.arxiv_1903_02216.Concentration
public import Papers.arxiv_1903_02216.MagnetizationConcentration

/-!
# Exchangeable-Pair Regression and Conditional Second-Moment Bounds

This module formalizes **Proposition 2.1** of Lê Văn Thành and Nguyen Ngoc Tu
(`arXiv:1903.02216`) for the Glauber exchangeable pair $(W_n, W_n')$ in the supercritical phase
$\beta > N \ge 2$:

1. **Part (i)** (`abs_scaledSpinSqFluctLift_sub_step_le`, `expectation_scaledSpinSqFluct_sq_le`):
   uniform increment bound $|W_n - W_n'| \le 4\beta^2 b^{-2} n^{-1/2}$ and uniform second-moment
   bound $\mathbb{E}_{P_{n,\beta}}[W_n^2] \le C$.
2. **Part (ii)** (`isApproxLinearSteinPair_scaledSpinSqFluct`,
   `expectation_abs_fluctRemainder_le`): approximate linear regression
   $\mathbb{E}[W_n - W_n' \mid W_n] = \lambda (W_n + R)$ with $\lambda = (1 - \beta f'(b)) / n$
   and $\mathbb{E}|R| \le C n^{-1/2}$.
3. **Part (iii)** (`expectation_abs_condExp_sq_sub_asymptoticVariance_le`): conditional quadratic
   variation concentration
   $\mathbb{E}\left|\frac{1}{2\lambda} \mathbb{E}[(W_n - W_n')^2 \mid W_n] - B^2\right|
     \le C n^{-1/2}$.

## Source correspondence

* Section 2, Proposition 2.1, equations–: `abs_scaledSpinSqFluctLift_sub_step_le`,
  `expectation_scaledSpinSqFluct_sq_le`, `isApproxLinearSteinPair_scaledSpinSqFluct`,
  `expectation_abs_fluctRemainder_le`, `expectation_abs_condExp_sq_sub_asymptoticVariance_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_1903_02216

/-! ### Proposition 2.1 (i): Bounded Increment and Uniform Second Moment -/

section PartOne

/-- **Proposition 2.1 (i), first half**: for $N \ge 2$, $n \ge 1$, $\beta > 0$,
and $b > 0$, the single-site Glauber update satisfies
$$|W_n(\sigma) - W_n'(\sigma, I, U)| \le \frac{4\beta^2}{b^2 \sqrt{n}}.$$ -/
theorem abs_scaledSpinSqFluctLift_sub_step_le {N n : ℕ} [NeZero n]
    {β b : ℝ} (hβ : 0 < β) (hb : 0 < b) (ω : GibbsStepSpace N n) :
    |scaledSpinSqFluctLift β b ω - scaledSpinSqFluctStep β b ω| ≤
      4 * β ^ 2 / (b ^ 2 * Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set S := totalSpin ω.1
  set S' := totalSpin (stepConfig ω.1 ω.2.1 ω.2.2)
  have hdiff : scaledSpinSqFluctLift β b ω - scaledSpinSqFluctStep β b ω =
      (Real.sqrt (n : ℝ) * (β ^ 2 / ((n : ℝ) ^ 2 * b ^ 2))) *
        ((‖S‖ + ‖S'‖) * (‖S‖ - ‖S'‖)) := by
    dsimp only [S, S']
    rw [scaledSpinSqFluctLift_def, scaledSpinSqFluctStep_def,
      scaledSpinSqFluct_def, scaledSpinSqFluct_def]
    ring
  have hsum_le : |‖S‖ + ‖S'‖| ≤ 2 * (n : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    linarith [norm_totalSpin_le ω.1, norm_totalSpin_le (stepConfig ω.1 ω.2.1 ω.2.2)]
  have hsub_le : |‖S‖ - ‖S'‖| ≤ 2 := by
    have hS_eq : S = cavitySpin ω.1 ω.2.1 + (ω.1 ω.2.1 : VecN N) := by
      dsimp only [S]
      rw [cavitySpin_def]
      abel
    have hS'_eq : S' = cavitySpin ω.1 ω.2.1 + (ω.2.2 : VecN N) :=
      totalSpin_stepConfig ω.1 ω.2.1 ω.2.2
    calc |‖S‖ - ‖S'‖|
        ≤ ‖S - S'‖ := abs_norm_sub_norm_le S S'
      _ = ‖(ω.1 ω.2.1 : VecN N) - (ω.2.2 : VecN N)‖ := by
          rw [hS_eq, hS'_eq, add_sub_add_left_eq_sub]
      _ ≤ ‖(ω.1 ω.2.1 : VecN N)‖ + ‖(ω.2.2 : VecN N)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eq_of_mem_sphere _, norm_eq_of_mem_sphere _]; norm_num
  rw [hdiff, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc Real.sqrt (n : ℝ) * (β ^ 2 / ((n : ℝ) ^ 2 * b ^ 2)) * (|‖S‖ + ‖S'‖| * |‖S‖ - ‖S'‖|)
      ≤ Real.sqrt (n : ℝ) * (β ^ 2 / ((n : ℝ) ^ 2 * b ^ 2)) * ((2 * (n : ℝ)) * 2) := by
        gcongr
    _ = 4 * β ^ 2 / (b ^ 2 * Real.sqrt (n : ℝ)) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc Real.sqrt (n : ℝ) * (β ^ 2 / ((n : ℝ) ^ 2 * b ^ 2)) * ((2 * (n : ℝ)) * 2)
            = (4 * β ^ 2 * Real.sqrt (n : ℝ) * (n : ℝ)) /
                (b ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (n : ℝ)) := by
              rw [hsq]; ring
          _ = 4 * β ^ 2 / (b ^ 2 * Real.sqrt (n : ℝ)) := by
              field_simp [hsqn.ne', hn_pos.ne', hb.ne']

/-- **Proposition 2.1 (i), second half**: in the supercritical regime
$\beta > N \ge 2$, $\sup_{n \ge 1} \mathbb{E}_{P_{n,\beta}}[W_n^2] < \infty$. -/
theorem expectation_scaledSpinSqFluct_sq_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      ∫ σ : SpinConfig N n, (scaledSpinSqFluct β b σ) ^ 2 ∂gibbsMeasure N n β ≤ C := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  set b := spontaneousMag hN hβ
  have hb : 0 < b := spontaneousMag_pos hN hβ
  obtain ⟨C₁, hC₁_pos, hlemA1⟩ := expectation_sq_sub_spontaneousMag_le hN hβ
  let K : ℝ := ((β / b + 1) / b) ^ 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K * C₁, mul_pos hK_pos hC₁_pos, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hpt : ∀ σ : SpinConfig N n,
      (scaledSpinSqFluct β b σ) ^ 2 ≤ K * ((n : ℝ) * (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2) := by
    intro σ
    set r := ‖totalSpin σ‖
    have hr_nn : 0 ≤ r := norm_nonneg _
    have hr_le : r ≤ (n : ℝ) := norm_totalSpin_le σ
    have hfac : scaledSpinSqFluct β b σ =
        Real.sqrt (n : ℝ) * ((β * r / ((n : ℝ) * b) + 1) * ((β * r / (n : ℝ) - b) / b)) := by
      rw [scaledSpinSqFluct_def]
      dsimp only [r]
      field_simp [hn_pos.ne', hb.ne']
      ring
    have hV_nonneg : 0 ≤ β * r / ((n : ℝ) * b) + 1 := by positivity
    have hV_le : β * r / ((n : ℝ) * b) + 1 ≤ β / b + 1 := by
      have h1 : β * r / ((n : ℝ) * b) ≤ β * (n : ℝ) / ((n : ℝ) * b) := by gcongr
      have h2 : β * (n : ℝ) / ((n : ℝ) * b) = β / b := by field_simp [hn_pos.ne', hb.ne']
      linarith
    have hprod_le : ((β * r / ((n : ℝ) * b) + 1) * ((β * r / (n : ℝ) - b) / b)) ^ 2 ≤
        K * (β * r / (n : ℝ) - b) ^ 2 := by
      rw [mul_pow, div_pow]
      have hsq_le : (β * r / ((n : ℝ) * b) + 1) ^ 2 ≤ (β / b + 1) ^ 2 :=
        pow_le_pow_left₀ hV_nonneg hV_le 2
      calc (β * r / ((n : ℝ) * b) + 1) ^ 2 * ((β * r / (n : ℝ) - b) ^ 2 / b ^ 2)
          ≤ (β / b + 1) ^ 2 * ((β * r / (n : ℝ) - b) ^ 2 / b ^ 2) :=
            mul_le_mul_of_nonneg_right hsq_le (by positivity)
        _ = K * (β * r / (n : ℝ) - b) ^ 2 := by dsimp only [K]; ring
    rw [hfac, mul_pow, Real.sq_sqrt hn_pos.le]
    calc (n : ℝ) * ((β * r / ((n : ℝ) * b) + 1) * ((β * r / (n : ℝ) - b) / b)) ^ 2
        ≤ (n : ℝ) * (K * (β * r / (n : ℝ) - b) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_le hn_pos.le
      _ = K * ((n : ℝ) * (β * r / (n : ℝ) - b) ^ 2) := by ring
  have hi_lhs : Integrable (fun σ : SpinConfig N n ↦ (scaledSpinSqFluct β b σ) ^ 2)
      (gibbsMeasure N n β) :=
    ((continuous_scaledSpinSqFluct β b).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_rhs : Integrable (fun σ : SpinConfig N n ↦
      K * ((n : ℝ) * (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2)) (gibbsMeasure N n β) := by
    have hcont : Continuous fun σ : SpinConfig N n ↦
        K * ((n : ℝ) * (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2) := by
      have hc := continuous_totalSpin (N := N) (n := n)
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ σ : SpinConfig N n, (scaledSpinSqFluct β b σ) ^ 2 ∂gibbsMeasure N n β
      ≤ ∫ σ : SpinConfig N n,
          K * ((n : ℝ) * (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2) ∂gibbsMeasure N n β :=
        integral_mono hi_lhs hi_rhs hpt
    _ = K * ((n : ℝ) * ∫ σ : SpinConfig N n,
          (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2 ∂gibbsMeasure N n β) := by
        simp_rw [integral_const_mul]
    _ ≤ K * ((n : ℝ) * (C₁ / (n : ℝ))) := by
        gcongr
        exact hlemA1 n
    _ = K * C₁ := by field_simp [hn_pos.ne']

/-- Uniform $L^1$ bound $\sup_{n \ge 1} \mathbb{E}_{P_{n,\beta}}|W_n| < \infty$. -/
theorem expectation_abs_scaledSpinSqFluct_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      ∫ σ : SpinConfig N n, |scaledSpinSqFluct β b σ| ∂gibbsMeasure N n β ≤ C := by
  have : NeZero N := ⟨by omega⟩
  set b := spontaneousMag hN hβ
  obtain ⟨C₂, hC₂_pos, hW2⟩ := expectation_scaledSpinSqFluct_sq_le hN hβ
  refine ⟨Real.sqrt C₂, Real.sqrt_pos.mpr hC₂_pos, fun n _ ↦ ?_⟩
  let m : ℝ := ∫ σ : SpinConfig N n, |scaledSpinSqFluct β b σ| ∂gibbsMeasure N n β
  have hi1 : Integrable (fun σ : SpinConfig N n ↦ |scaledSpinSqFluct β b σ|)
      (gibbsMeasure N n β) :=
    (continuous_scaledSpinSqFluct β b).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun σ : SpinConfig N n ↦ (scaledSpinSqFluct β b σ) ^ 2)
      (gibbsMeasure N n β) :=
    ((continuous_scaledSpinSqFluct β b).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvar_nn : 0 ≤ ∫ σ : SpinConfig N n,
      (|scaledSpinSqFluct β b σ| - m) ^ 2 ∂gibbsMeasure N n β :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ σ : SpinConfig N n, (|scaledSpinSqFluct β b σ| - m) ^ 2 =
      (scaledSpinSqFluct β b σ) ^ 2 - 2 * m * |scaledSpinSqFluct β b σ| + m ^ 2 := fun σ ↦ by
    calc (|scaledSpinSqFluct β b σ| - m) ^ 2
        = |scaledSpinSqFluct β b σ| ^ 2 - 2 * m * |scaledSpinSqFluct β b σ| + m ^ 2 := by ring
      _ = (scaledSpinSqFluct β b σ) ^ 2 - 2 * m * |scaledSpinSqFluct β b σ| + m ^ 2 := by
          rw [sq_abs]
  simp_rw [hexp] at hvar_nn
  have hsub_int : Integrable (fun σ : SpinConfig N n ↦
      (scaledSpinSqFluct β b σ) ^ 2 - 2 * m * |scaledSpinSqFluct β b σ|)
      (gibbsMeasure N n β) :=
    hi2.sub (hi1.const_mul (2 * m))
  rw [integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub hi2 (hi1.const_mul (2 * m)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hvar_nn
  have hsq_le : m ^ 2 ≤
      ∫ σ : SpinConfig N n, (scaledSpinSqFluct β b σ) ^ 2 ∂gibbsMeasure N n β := by
    dsimp only [m] at hvar_nn ⊢
    linarith
  exact Real.le_sqrt_of_sq_le (hsq_le.trans (hW2 n))

end PartOne

/-! ### Conditional Expectation Disintegration Given $W_n$ -/

section ConditionalExpectations

/-- Disintegration identity for conditional expectations on `GibbsStepSpace N n` given the
$\sigma$-algebra generated by `scaledSpinSqFluctLift β b`. -/
theorem condExp_comap_fst_eq {N n : ℕ} [NeZero N] [NeZero n] (β b : ℝ)
    {f : GibbsStepSpace N n → ℝ} (hf : Continuous f)
    {g : SpinConfig N n → ℝ} (hg : Continuous g)
    (hdisint : ∀ σ : SpinConfig N n,
      ((n : ℝ))⁻¹ * ∑ i : Fin n, ∫ u : SpherePoint N, f (σ, i, u)
        ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i) = g σ) :
    let mW := MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance
    (gibbsStepMeasure N n β)[f | mW] =ᵐ[gibbsStepMeasure N n β]
      (gibbsStepMeasure N n β)[fun ω ↦ g ω.1 | mW] := by
  have hf_int : Integrable f (gibbsStepMeasure N n β) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_int : Integrable (fun ω : GibbsStepSpace N n ↦ g ω.1) (gibbsStepMeasure N n β) :=
    (hg.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlift_meas : Measurable (@scaledSpinSqFluctLift N n β b) :=
    ((continuous_scaledSpinSqFluct β b).comp continuous_fst).measurable
  dsimp only
  have hmW :
      MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) (inferInstance : MeasurableSpace ℝ) ≤
        (inferInstance : MeasurableSpace (GibbsStepSpace N n)) :=
    hlift_meas.comap_le
  have : IsFiniteMeasure ((gibbsStepMeasure N n β).trim hmW) := isFiniteMeasure_trim hmW
  refine ae_eq_condExp_of_forall_setIntegral_eq hmW hg_int
    (fun t _ _ ↦ (integrable_condExp (μ := gibbsStepMeasure N n β)
      (m := MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b)
        (inferInstance : MeasurableSpace ℝ))
      (f := f)).integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  rintro t ⟨s, hs, rfl⟩ _
  rw [setIntegral_condExp hmW hf_int ⟨s, hs, rfl⟩]
  let A : Set (SpinConfig N n) := scaledSpinSqFluct β b ⁻¹' s
  have hA : MeasurableSet A := (continuous_scaledSpinSqFluct β b).measurable hs
  have hset : scaledSpinSqFluctLift β b ⁻¹' s = Prod.fst ⁻¹' A := rfl
  rw [hset]
  have hdens_cont := continuous_gibbsStepDensity N n β
  have hdens_nn : ∀ ω, 0 ≤ gibbsStepDensity N n β ω := fun ω ↦ by
    rw [gibbsStepDensity_def]
    have hZ := partitionFunction_pos N n β
    have hv := vmfPartition_pos N ((β / (n : ℝ)) • cavitySpin ω.1 ω.2.1)
    positivity
  have hstep_set : ∀ h : GibbsStepSpace N n → ℝ, Continuous h →
      (∫ ω in Prod.fst ⁻¹' A, h ω ∂gibbsStepMeasure N n β) =
      ∫ σ in A, (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
        (((n : ℝ))⁻¹ * ∑ i : Fin n, ∫ u : SpherePoint N, h (σ, i, u)
          ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i))
        ∂uniformSpinMeasure N n := by
    intro h hh
    have hh_int : Integrable h (gibbsStepMeasure N n β) :=
      hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_indicator (continuous_fst.measurable hA), gibbsStepMeasure_def]
    change (∫ x, (Prod.fst ⁻¹' A).indicator h x
        ∂(gibbsStepBaseMeasure N n).withDensity (ENNReal.ofReal ∘ gibbsStepDensity N n β)) = _
    rw [integral_withDensity_eq_integral_toReal_smul
        (ENNReal.measurable_ofReal.comp hdens_cont.measurable)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    dsimp only [Function.comp_apply]
    simp_rw [ENNReal.toReal_ofReal (hdens_nn _), smul_eq_mul]
    have hprod_int : Integrable (fun ω : GibbsStepSpace N n ↦
        gibbsStepDensity N n β ω * (Prod.fst ⁻¹' A).indicator h ω)
        (gibbsStepBaseMeasure N n) := by
      have hdom : Integrable (fun ω : GibbsStepSpace N n ↦
          gibbsStepDensity N n β ω * |h ω|) (gibbsStepBaseMeasure N n) :=
        (hdens_cont.mul hh.abs).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      refine hdom.mono' ((hdens_cont.measurable.mul
        (hh.measurable.indicator (continuous_fst.measurable hA))).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hdens_nn ω)]
      refine mul_le_mul_of_nonneg_left ?_ (hdens_nn ω)
      by_cases hω : ω ∈ Prod.fst ⁻¹' A <;> simp [hω]
    rw [gibbsStepBaseMeasure_def, integral_prod _ hprod_int, ← integral_indicator hA]
    refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
    by_cases hσ : σ ∈ A
    · have hpre : ∀ p : Fin n × SpherePoint N, (σ, p) ∈ Prod.fst ⁻¹' A := fun _ ↦ hσ
      simp_rw [indicator_of_mem (hpre _), indicator_of_mem hσ]
      have hi_int : Integrable (fun p : Fin n × SpherePoint N ↦
          gibbsStepDensity N n β (σ, p) * h (σ, p))
          ((uniformIndexMeasure n).prod (sphereUniformMeasure N)) :=
        ((hdens_cont.mul hh).comp
          (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [integral_prod _ hi_int]
      have hunif : ∀ φ : Fin n → ℝ,
          (∫ i : Fin n, φ i ∂uniformIndexMeasure n) = ((n : ℝ))⁻¹ * ∑ i : Fin n, φ i := by
        intro φ
        rw [uniformIndexMeasure_def, integral_smul_measure, integral_count φ,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
      rw [hunif]
      have hterm : ∀ i : Fin n,
          (∫ u : SpherePoint N, gibbsStepDensity N n β (σ, i, u) * h (σ, i, u)
            ∂sphereUniformMeasure N) =
          (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
            (∫ u : SpherePoint N, h (σ, i, u) ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i)) := by
        intro i
        rw [integral_vmfMeasure]
        simp_rw [gibbsStepDensity_def]
        have hcongr : (fun u : SpherePoint N ↦
            (Real.exp (-β * hamiltonian σ) / partitionFunction N n β) *
              (Real.exp ⟪(u : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ /
                vmfPartition N ((β / (n : ℝ)) • cavitySpin σ i)) * h (σ, i, u)) =
            fun u : SpherePoint N ↦
              ((Real.exp (-β * hamiltonian σ) / partitionFunction N n β) /
                vmfPartition N ((β / (n : ℝ)) • cavitySpin σ i)) *
                (Real.exp ⟪(u : VecN N), (β / (n : ℝ)) • cavitySpin σ i⟫_ℝ * h (σ, i, u)) := by
          funext u; ring
        rw [hcongr, integral_const_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    · have hnot_pre : ∀ p : Fin n × SpherePoint N, (σ, p) ∉ Prod.fst ⁻¹' A := fun _ hp ↦ hσ hp
      simp_rw [indicator_of_notMem (hnot_pre _), indicator_of_notMem hσ, mul_zero, integral_zero]
  rw [hstep_set f hf, hstep_set (fun ω ↦ g ω.1) (hg.comp continuous_fst)]
  refine setIntegral_congr_fun hA fun σ _ ↦ ?_
  rw [hdisint σ]
  have hconst : ((n : ℝ))⁻¹ * ∑ i : Fin n, ∫ _u : SpherePoint N, g σ
      ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i) = g σ := by
    simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  rw [hconst]

/-- Exact single-site Glauber drift $\mathbb{E}[W_n - W_n' \mid \sigma]$ on configuration space. -/
def condDeltaBase {N n : ℕ} (β b : ℝ) (σ : SpinConfig N n) : ℝ :=
  (2 * Real.sqrt (n : ℝ) * β ^ 2 / ((n : ℝ) ^ 3 * b ^ 2)) *
    ((‖totalSpin σ‖ ^ 2 - (n : ℝ)) -
      ∑ i : Fin n,
        Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) *
          (β / (n : ℝ)) * ‖cavitySpin σ i‖ ^ 2)

private lemma continuous_condDeltaBase {N n : ℕ} (hN : 2 ≤ N) (β b : ℝ) :
    Continuous (@condDeltaBase N n β b) := by
  have : NeZero N := ⟨by omega⟩
  unfold condDeltaBase
  have hν1 : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  have hS_cont : Continuous (@totalSpin N n) := continuous_totalSpin
  have hc_cont : ∀ i : Fin n, Continuous fun σ : SpinConfig N n ↦ cavitySpin σ i := fun i ↦ by
    simp_rw [cavitySpin_def]
    exact hS_cont.sub (continuous_subtype_val.comp (continuous_apply i))
  have hq_cont : Continuous (Real.besselIRatioDiv (besselOrder N)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (Real.analyticAt_besselIRatioDiv hν1 t).continuousAt
  refine continuous_const.mul ((hS_cont.norm.pow 2).sub continuous_const |>.sub (by fun_prop))

/-- Exact single-site Glauber conditional expectation $\mathbb{E}[W_n - W_n' \mid W_n]$ expressed
via `condDeltaBase`. -/
theorem condExp_scaledSpinSqFluctLift_sub_step {N n : ℕ} (hN : 2 ≤ N) [NeZero n]
    {β b : ℝ} (hβ : 0 < β) :
    let mW := MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance
    (gibbsStepMeasure N n β)[fun ω ↦
        scaledSpinSqFluctLift β b ω - scaledSpinSqFluctStep β b ω | mW]
      =ᵐ[gibbsStepMeasure N n β]
      (gibbsStepMeasure N n β)[fun ω ↦ condDeltaBase β b ω.1 | mW] := by
  have : NeZero N := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hf_cont : Continuous fun ω : GibbsStepSpace N n ↦
      scaledSpinSqFluctLift β b ω - scaledSpinSqFluctStep β b ω := by
    have hc1 : Continuous (@scaledSpinSqFluctLift N n β b) :=
      (continuous_scaledSpinSqFluct β b).comp continuous_fst
    have hc2 : Continuous (@scaledSpinSqFluctStep N n β b) :=
      continuous_scaledSpinSqFluctStep β b
    exact hc1.sub hc2
  have hg_cont : Continuous (@condDeltaBase N n β b) := continuous_condDeltaBase hN β b
  refine condExp_comap_fst_eq β b hf_cont hg_cont fun σ ↦ ?_
  have hterm : ∀ i : Fin n,
      (∫ u : SpherePoint N,
        (scaledSpinSqFluctLift β b (σ, i, u) - scaledSpinSqFluctStep β b (σ, i, u))
        ∂vmfMeasure N ((β / (n : ℝ)) • cavitySpin σ i)) =
      (2 * Real.sqrt (n : ℝ) * β ^ 2 / ((n : ℝ) ^ 2 * b ^ 2)) *
        (⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ -
          Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) *
            (β / (n : ℝ)) * ‖cavitySpin σ i‖ ^ 2) := by
    intro i
    set c := cavitySpin σ i
    set v := (β / (n : ℝ)) • c
    have hpt_u : ∀ u : SpherePoint N,
        scaledSpinSqFluctLift β b (σ, i, u) - scaledSpinSqFluctStep β b (σ, i, u) =
        (2 * Real.sqrt (n : ℝ) * β ^ 2 / ((n : ℝ) ^ 2 * b ^ 2)) *
          (⟪c, (σ i : VecN N)⟫_ℝ - ⟪c, (u : VecN N)⟫_ℝ) := by
      intro u
      rw [scaledSpinSqFluctLift_def, scaledSpinSqFluctStep_def,
        scaledSpinSqFluct_def, scaledSpinSqFluct_def]
      have hS : totalSpin σ = c + (σ i : VecN N) := by
        dsimp only [c]; rw [cavitySpin_def]; abel
      have hS' : totalSpin (stepConfig σ i u) = c + (u : VecN N) := totalSpin_stepConfig σ i u
      rw [hS, hS', norm_add_sq_real, norm_add_sq_real,
        norm_eq_of_mem_sphere (σ i), norm_eq_of_mem_sphere u]
      ring
    simp_rw [hpt_u, integral_const_mul]
    congr 1
    have hi_c : Integrable (fun _u : SpherePoint N ↦ ⟪c, (σ i : VecN N)⟫_ℝ) (vmfMeasure N v) :=
      integrable_const _
    have hi_u : Integrable (fun u : SpherePoint N ↦ ⟪c, (u : VecN N)⟫_ℝ) (vmfMeasure N v) :=
      (continuous_const.inner continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi_c hi_u, integral_const, probReal_univ, one_smul]
    congr 1
    rw [integral_inner ((continuous_subtype_val.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))) c,
      integral_vmfMeasure_coe hN v]
    have hv_norm : ‖v‖ = (β / (n : ℝ)) * ‖c‖ := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hv_norm]
    dsimp only [v]
    rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_inner : ∑ i : Fin n, ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ =
      ‖totalSpin σ‖ ^ 2 - (n : ℝ) := by
    have hterm_i : ∀ i : Fin n,
        ⟪cavitySpin σ i, (σ i : VecN N)⟫_ℝ = ⟪totalSpin σ, (σ i : VecN N)⟫_ℝ - 1 := by
      intro i
      rw [cavitySpin_def, inner_sub_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (σ i)]
      ring
    simp_rw [hterm_i, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← inner_sum, ← totalSpin_def,
      real_inner_self_eq_norm_sq]
  rw [Finset.sum_sub_distrib, hsum_inner]
  unfold condDeltaBase
  field_simp [hn_pos.ne']

end ConditionalExpectations

/-! ### Proposition 2.1 (ii): Approximate Linear Regression and Remainder Bound -/

section PartTwo

/-- Smooth extension $g(x) = x^2 (f(x) / x)$ of $x \mapsto x f(x)$ to all $x \in \mathbb{R}$. -/
def auxXG (N : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 * Real.besselIRatioDiv (besselOrder N) x

/-- Definitional unfolding of `auxXG`. -/
theorem auxXG_def (N : ℕ) (x : ℝ) :
    auxXG N x = x ^ 2 * Real.besselIRatioDiv (besselOrder N) x := by
  rw [auxXG]

/-- For $x \ne 0$, `auxXG N x = x * besselRatio N x`. -/
theorem auxXG_eq_mul_besselRatio (N : ℕ) {x : ℝ} (hx : x ≠ 0) :
    auxXG N x = x * besselRatio N x := by
  rw [auxXG_def, Real.besselIRatioDiv_eq_div (besselOrder N) hx, besselRatio_def]
  field_simp [hx]

/-- Smoothness `ContDiff ℝ ⊤ (auxXG N)` for $N \ge 2$. -/
theorem contDiff_auxXG {N : ℕ} (hN : 2 ≤ N) : ContDiff ℝ ⊤ (auxXG N) := by
  have hν1 : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  have hq : ContDiff ℝ ⊤ (Real.besselIRatioDiv (besselOrder N)) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ (Real.analyticAt_besselIRatioDiv hν1 x).contDiffAt
  exact (contDiff_id.pow 2).mul hq

/-- Derivative of `auxXG N` at $x \ne 0$: $g'(x) = f(x) + x f'(x)$. -/
theorem deriv_auxXG_eq {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ≠ 0) :
    deriv (auxXG N) x = besselRatio N x + x * deriv (besselRatio N) x := by
  have hν1 : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  have heq : auxXG N =ᶠ[𝓝 x] fun t : ℝ ↦ t * besselRatio N t := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact auxXG_eq_mul_besselRatio N ht
  have hf : HasDerivAt (besselRatio N) (deriv (besselRatio N) x) x :=
    (Real.analyticAt_besselIRatio hν1 x).differentiableAt.hasDerivAt
  have hmul : HasDerivAt (fun t : ℝ ↦ t * besselRatio N t)
      (1 * besselRatio N x + x * deriv (besselRatio N) x) x :=
    (hasDerivAt_id x).mul hf
  rw [heq.deriv_eq, hmul.deriv, one_mul]

/-- Derivative of `auxXG N` at $x = 0$ vanishes: $g'(0) = 0$. -/
theorem deriv_auxXG_zero {N : ℕ} (hN : 2 ≤ N) : deriv (auxXG N) 0 = 0 := by
  have hν1 : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  have hq : DifferentiableAt ℝ (Real.besselIRatioDiv (besselOrder N)) 0 :=
    (Real.analyticAt_besselIRatioDiv hν1 0).differentiableAt
  have hderiv : HasDerivAt (fun x : ℝ ↦ x ^ 2 * Real.besselIRatioDiv (besselOrder N) x)
      ((↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) * Real.besselIRatioDiv (besselOrder N) 0 +
        (0 : ℝ) ^ 2 * deriv (Real.besselIRatioDiv (besselOrder N)) 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul hq.hasDerivAt
  have heq : auxXG N = fun x : ℝ ↦ x ^ 2 * Real.besselIRatioDiv (besselOrder N) x :=
    funext fun x ↦ auxXG_def N x
  rw [heq, hderiv.deriv]
  norm_num

/-- Global Lipschitz bound $|g(x) - g(y)| \le (1 + \beta) |x - y|$ for $x, y \in [0, \beta]$. -/
theorem abs_auxXG_sub_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β)
    {x y : ℝ} (hx : x ∈ Icc 0 β) (hy : y ∈ Icc 0 β) :
    |auxXG N x - auxXG N y| ≤ (1 + β) * |x - y| := by
  have hν : 0 ≤ besselOrder N := besselOrder_nonneg hN
  have hν2 : -1 / 2 ≤ besselOrder N := by linarith
  have hν1 : -1 < besselOrder N := by linarith
  have hdiff : Differentiable ℝ (auxXG N) := (contDiff_auxXG hN).differentiable (by decide)
  have hbound : ∀ t ∈ Icc 0 β, ‖deriv (auxXG N) t‖ ≤ 1 + β := by
    intro t ht
    rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [deriv_auxXG_zero hN, abs_zero]; positivity
    · rw [deriv_auxXG_eq hN ht_pos.ne']
      obtain ⟨hf'_pos, hf'_lt, hf'_le1⟩ := besselRatio_deriv_bounds hN ht_pos
      have hf_nn : 0 ≤ besselRatio N t := Real.besselIRatio_nonneg hν1 ht.1
      have hf_le1 : besselRatio N t ≤ 1 := (Real.besselIRatio_lt_one hν2 t).le
      rw [abs_of_nonneg (by positivity)]
      nlinarith [ht.2]
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hdiff t) hbound
      (convex_Icc 0 β) hy hx

/-- Second-order Taylor bound $|g(x) - (g(b) + g'(b)(x - b))| \le 3 (x - b)^2$ for $x \ge 0$,
$b > 0$, and $N \ge 2$. -/
theorem abs_auxXG_taylor_le {N : ℕ} (hN : 2 ≤ N) {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    |auxXG N x - (auxXG N b + deriv (auxXG N) b * (x - b))| ≤ 3 * (x - b) ^ 2 := by
  have hc_top : ContDiff ℝ ⊤ (auxXG N) := contDiff_auxXG hN
  have hd1_c : ContDiff ℝ 2 (deriv (auxXG N)) :=
    (contDiff_succ_iff_deriv.mp (hc_top.of_le (le_top : ((2 : WithTop ℕ∞) + 1) ≤ ⊤))).2.2
  have hd1_diff : Differentiable ℝ (deriv (auxXG N)) := hd1_c.differentiable (by decide)
  have hd1_cont : Continuous (deriv (auxXG N)) := hd1_c.continuous
  have hd2_cont : Continuous (deriv (deriv (auxXG N))) := hd1_c.continuous_deriv (by decide)
  have hd2_bound : ∀ t : ℝ, 0 ≤ t → |deriv (deriv (auxXG N)) t| ≤ 6 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have htend : Tendsto (deriv (deriv (auxXG N))) (𝓝[>] 0)
          (𝓝 (deriv (deriv (auxXG N)) 0)) :=
        hd2_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), |deriv (deriv (auxXG N)) s| ≤ 6 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        have heq_s : deriv (auxXG N) =ᶠ[𝓝 s] deriv (fun u : ℝ ↦ u * besselRatio N u) := by
          filter_upwards [eventually_ne_nhds hs.ne'] with u hu
          have heq_u : auxXG N =ᶠ[𝓝 u] fun w : ℝ ↦ w * besselRatio N w := by
            filter_upwards [eventually_ne_nhds hu] with w hw
            exact auxXG_eq_mul_besselRatio N hw
          exact heq_u.deriv_eq
        rw [heq_s.deriv_eq]
        exact (abs_deriv_deriv_mul_besselRatio_lt_six hN hs).le
      exact le_of_tendsto htend.abs hev
    · have heq_t : deriv (auxXG N) =ᶠ[𝓝 t] deriv (fun u : ℝ ↦ u * besselRatio N u) := by
        filter_upwards [eventually_ne_nhds ht_pos.ne'] with u hu
        have heq_u : auxXG N =ᶠ[𝓝 u] fun w : ℝ ↦ w * besselRatio N w := by
          filter_upwards [eventually_ne_nhds hu] with w hw
          exact auxXG_eq_mul_besselRatio N hw
        exact heq_u.deriv_eq
      rw [heq_t.deriv_eq]
      exact (abs_deriv_deriv_mul_besselRatio_lt_six hN ht_pos).le
  have hd1_lip : ∀ t : ℝ, 0 ≤ t → |deriv (auxXG N) t - deriv (auxXG N) b| ≤ 6 * |t - b| := by
    intro t ht
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ hd1_diff s)
        (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hd2_bound s hs)
        (convex_Ici 0) hb.le ht
  have hftc : auxXG N x - (auxXG N b + deriv (auxXG N) b * (x - b)) =
      ∫ t in b..x, (deriv (auxXG N) t - deriv (auxXG N) b) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ((hc_top.differentiable (by decide)) t).hasDerivAt)
      (hd1_cont.intervalIntegrable b x)
    rw [intervalIntegral.integral_sub (hd1_cont.intervalIntegrable b x)
      intervalIntegrable_const, h1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hlin1 : Continuous fun t : ℝ ↦ (6 : ℝ) * (t - b) := by fun_prop
  have hlin2 : Continuous fun t : ℝ ↦ (6 : ℝ) * (b - t) := by fun_prop
  have hdiff_cont : Continuous fun t : ℝ ↦ deriv (auxXG N) t - deriv (auxXG N) b := by fun_prop
  rw [hftc]
  rcases le_total b x with hbx | hxb
  · have hmono :
        (∫ t in b..x, (deriv (auxXG N) t - deriv (auxXG N) b)) ≤ ∫ t in b..x, (6 : ℝ) * (t - b) :=
      intervalIntegral.integral_mono_on hbx
        (hdiff_cont.intervalIntegrable b x)
        (hlin1.intervalIntegrable b x)
        fun t ht ↦ by
          have h1 := (abs_le.mp (hd1_lip t (hb.le.trans ht.1))).2
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h1
          exact h1
    have hmono_lo :
        (∫ t in b..x, -((6 : ℝ) * (t - b))) ≤
          ∫ t in b..x, (deriv (auxXG N) t - deriv (auxXG N) b) :=
      intervalIntegral.integral_mono_on hbx
        (hlin1.neg.intervalIntegrable b x)
        (hdiff_cont.intervalIntegrable b x)
        fun t ht ↦ by
          have h1 := (abs_le.mp (hd1_lip t (hb.le.trans ht.1))).1
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h1
          linarith
    have hint_lin : (∫ t in b..x, (6 : ℝ) * (t - b)) = 3 * (x - b) ^ 2 := by
      have hderiv : ∀ t ∈ uIcc b x,
          HasDerivAt (fun s : ℝ ↦ 3 * (s - b) ^ 2) (6 * (t - b)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s - b) ^ 2) (2 * (t - b)) t := by
          simpa [Nat.cast_ofNat] using ((hasDerivAt_id' t).sub_const b).fun_pow 2
        convert h1.const_mul 3 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hlin1.intervalIntegrable b x)]
      ring
    rw [intervalIntegral.integral_neg, hint_lin] at hmono_lo
    rw [hint_lin] at hmono
    exact abs_le.mpr ⟨hmono_lo, hmono⟩
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hmono :
        (∫ t in x..b, (deriv (auxXG N) t - deriv (auxXG N) b)) ≤ ∫ t in x..b, (6 : ℝ) * (b - t) :=
      intervalIntegral.integral_mono_on hxb
        (hdiff_cont.intervalIntegrable x b)
        (hlin2.intervalIntegrable x b)
        fun t ht ↦ by
          have h1 := (abs_le.mp (hd1_lip t (hx.trans ht.1))).2
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h1
          exact h1
    have hmono_lo :
        (∫ t in x..b, -((6 : ℝ) * (b - t))) ≤
          ∫ t in x..b, (deriv (auxXG N) t - deriv (auxXG N) b) :=
      intervalIntegral.integral_mono_on hxb
        (hlin2.neg.intervalIntegrable x b)
        (hdiff_cont.intervalIntegrable x b)
        fun t ht ↦ by
          have h1 := (abs_le.mp (hd1_lip t (hx.trans ht.1))).1
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h1
          linarith
    have hint_lin : (∫ t in x..b, (6 : ℝ) * (b - t)) = 3 * (x - b) ^ 2 := by
      have hderiv : ∀ t ∈ uIcc x b,
          HasDerivAt (fun s : ℝ ↦ -(3 * (b - s) ^ 2)) (6 * (b - t)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ b - s) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub b
        have h2 : HasDerivAt (fun s : ℝ ↦ (b - s) ^ 2) (-(2 * (b - t))) t := by
          have hp := h1.fun_pow 2
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hp
          convert hp using 1
          ring
        convert (h2.const_mul 3).neg using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hlin2.intervalIntegrable x b)]
      ring
    rw [intervalIntegral.integral_neg, hint_lin] at hmono_lo
    rw [hint_lin] at hmono
    exact abs_le.mpr ⟨hmono_lo, hmono⟩

/-- Linear-regression remainder on configuration space before conditioning on $W_n$. -/
def fluctRemainderBase {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) (n : ℕ)
    (σ : SpinConfig N n) : ℝ :=
  let b := spontaneousMag hN hβ
  let lam := (1 - β * deriv (besselRatio N) b) / (n : ℝ)
  lam⁻¹ * condDeltaBase β b σ - scaledSpinSqFluct β b σ

/-- Conditional linear-regression remainder $R$ given $W_n$ in Proposition 2.1 (ii). -/
def fluctRemainder {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) (n : ℕ)
    (ω : GibbsStepSpace N n) : ℝ :=
  let b := spontaneousMag hN hβ
  let mW := MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance
  (gibbsStepMeasure N n β)[fun ω' ↦ fluctRemainderBase hN hβ n ω'.1 | mW] ω

/-- **Proposition 2.1 (ii), remainder bound**: for $\beta > N \ge 2$,
$\mathbb{E}|R| \le C n^{-1/2}$. -/
theorem expectation_abs_fluctRemainder_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      ∫ ω : GibbsStepSpace N n, |fluctRemainder hN hβ n ω| ∂gibbsStepMeasure N n β ≤
        C / Real.sqrt (n : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  set b := spontaneousMag hN hβ
  have hb : 0 < b := spontaneousMag_pos hN hβ
  have hstab : 0 < 1 - β * deriv (besselRatio N) b :=
    one_sub_beta_mul_deriv_besselRatio_pos hN hβ
  obtain ⟨C_W2, hCW2_pos, hW2⟩ := expectation_scaledSpinSqFluct_sq_le hN hβ
  have hg'_abs : |deriv (auxXG N) b| ≤ 1 + β := by
    have hb_mem : b ∈ Icc 0 β := ⟨hb.le, (spontaneousMag_lt_beta hN hβ).le⟩
    have hnu : -1 / 2 ≤ besselOrder N := by linarith [besselOrder_nonneg hN]
    have hnu1 : -1 < besselOrder N := by linarith
    rw [deriv_auxXG_eq hN hb.ne']
    obtain ⟨hf'_pos, _, hf'_le1⟩ := besselRatio_deriv_bounds hN hb
    have hf_nn : 0 ≤ besselRatio N b := Real.besselIRatio_nonneg hnu1 hb.le
    have hf_le1 : besselRatio N b ≤ 1 := (Real.besselIRatio_lt_one hnu b).le
    rw [abs_of_nonneg (by positivity)]
    nlinarith [hb_mem.2]
  let C_pt : ℝ := (1 - β * deriv (besselRatio N) b)⁻¹ *
    ((2 * β / b ^ 2) * ((1 + β) * β + (1 + β) * b / 2 + 3 * b ^ 2 + β))
  have hCpt_pos : 0 < C_pt := by dsimp only [C_pt]; positivity
  refine ⟨C_pt * (1 + C_W2), mul_pos hCpt_pos (by linarith), fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hce_le : ∫ ω : GibbsStepSpace N n, |fluctRemainder hN hβ n ω| ∂gibbsStepMeasure N n β ≤
      ∫ ω : GibbsStepSpace N n, |fluctRemainderBase hN hβ n ω.1| ∂gibbsStepMeasure N n β :=
    integral_abs_condExp_le (fun ω' : GibbsStepSpace N n ↦ fluctRemainderBase hN hβ n ω'.1)
  have hbase_cont : Continuous (fluctRemainderBase hN hβ n) :=
    (continuous_const.mul (continuous_condDeltaBase hN β b)).sub
      (continuous_scaledSpinSqFluct β b)
  have hmarg : ∫ ω : GibbsStepSpace N n, |fluctRemainderBase hN hβ n ω.1| ∂gibbsStepMeasure N n β =
      ∫ σ : SpinConfig N n, |fluctRemainderBase hN hβ n σ| ∂gibbsMeasure N n β := by
    rw [← gibbsStepMeasure_map_fst N n β,
      integral_map continuous_fst.measurable.aemeasurable hbase_cont.abs.aestronglyMeasurable]
  have hpt : ∀ σ : SpinConfig N n,
      |fluctRemainderBase hN hβ n σ| ≤
        (C_pt / Real.sqrt (n : ℝ)) * (1 + (scaledSpinSqFluct β b σ) ^ 2) := by
    intro σ
    set r := ‖totalSpin σ‖
    set x := β * r / (n : ℝ)
    set W := scaledSpinSqFluct β b σ
    set V := β * r / ((n : ℝ) * b) + 1
    have hr_nn : 0 ≤ r := norm_nonneg _
    have hr_le : r ≤ (n : ℝ) := norm_totalSpin_le σ
    have hx_mem : x ∈ Icc 0 β := by
      refine ⟨by positivity, ?_⟩
      dsimp only [x]
      calc β * r / (n : ℝ) ≤ β * (n : ℝ) / (n : ℝ) := by gcongr
        _ = β := by field_simp [hn_pos.ne']
    have hV_ge : 1 ≤ V := by
      dsimp only [V]
      linarith [show 0 ≤ β * r / ((n : ℝ) * b) by positivity]
    have hxb_eq : x - b = b * W / (2 * Real.sqrt (n : ℝ)) - b * W ^ 2 / (2 * (n : ℝ) * V ^ 2) := by
      have hW_eq : W = Real.sqrt (n : ℝ) *
          ((β * r / ((n : ℝ) * b) + 1) * (β * r / ((n : ℝ) * b) - 1)) := by
        dsimp only [W, r]
        rw [scaledSpinSqFluct_def]
        field_simp [hn_pos.ne', hb.ne']
        ring
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      dsimp only [x, V]
      rw [hW_eq]
      have hV_ne : β * r / ((n : ℝ) * b) + 1 ≠ 0 := by linarith
      calc β * r / (n : ℝ) - b
          = b * (β * r / ((n : ℝ) * b) - 1) := by field_simp [hn_pos.ne', hb.ne']
        _ = b * (Real.sqrt (n : ℝ) * ((β * r / ((n : ℝ) * b) + 1) * (β * r / ((n : ℝ) * b) - 1))) /
              (2 * Real.sqrt (n : ℝ)) -
            b * (Real.sqrt (n : ℝ) *
              ((β * r / ((n : ℝ) * b) + 1) * (β * r / ((n : ℝ) * b) - 1))) ^ 2 /
              (2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (β * r / ((n : ℝ) * b) + 1) ^ 2) := by
            field_simp [hsqn.ne', hV_ne]
            ring
        _ = _ := by rw [hsq]
    have hxb_sq : (x - b) ^ 2 = b ^ 2 * W ^ 2 / ((n : ℝ) * V ^ 2) := by
      have hW_eq : W = Real.sqrt (n : ℝ) * (V * (β * r / ((n : ℝ) * b) - 1)) := by
        dsimp only [W, V, r]
        rw [scaledSpinSqFluct_def]
        field_simp [hn_pos.ne', hb.ne']
        ring
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      rw [hW_eq]
      dsimp only [x]
      have hV_ne : V ≠ 0 := by linarith
      calc (β * r / (n : ℝ) - b) ^ 2
          = (b * (β * r / ((n : ℝ) * b) - 1)) ^ 2 := by
            congr 1; field_simp [hn_pos.ne', hb.ne']
        _ = b ^ 2 * (Real.sqrt (n : ℝ) * (V * (β * r / ((n : ℝ) * b) - 1))) ^ 2 /
              ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * V ^ 2) := by
            field_simp [hsqn.ne', hV_ne]
        _ = _ := by rw [hsq]
    have hb_eq : besselRatio N b = b / β := by
      have h := spontaneousMag_eq hN hβ
      dsimp only [b]
      field_simp [hβ_pos.ne']
      linarith
    have hgb : auxXG N b = b ^ 2 / β := by
      rw [auxXG_eq_mul_besselRatio N hb.ne', hb_eq]
      ring
    have hg'b : deriv (auxXG N) b = b / β + b * deriv (besselRatio N) b := by
      rw [deriv_auxXG_eq hN hb.ne', hb_eq]
    have hdrift_eq : condDeltaBase β b σ =
        2 * W / (n : ℝ) + 2 / Real.sqrt (n : ℝ) -
          2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2) -
          (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, auxXG N ((β / (n : ℝ)) * ‖cavitySpin σ i‖)) := by
      unfold condDeltaBase
      have hterm_i : ∀ i : Fin n,
          Real.besselIRatioDiv (besselOrder N) ((β / (n : ℝ)) * ‖cavitySpin σ i‖) *
            (β / (n : ℝ)) * ‖cavitySpin σ i‖ ^ 2 =
          ((n : ℝ) / β) * auxXG N ((β / (n : ℝ)) * ‖cavitySpin σ i‖) := by
        intro i
        rw [auxXG_def]
        field_simp [hn_pos.ne', hβ_pos.ne']
      simp_rw [hterm_i, ← Finset.mul_sum]
      dsimp only [W, r]
      rw [scaledSpinSqFluct_def]
      field_simp [hn_pos.ne', hβ_pos.ne', hb.ne']
      rw [Real.sq_sqrt hn_pos.le]
      ring
    set remT := auxXG N x - (auxXG N b + deriv (auxXG N) b * (x - b))
    have hremT_le : |remT| ≤ 3 * b ^ 2 * W ^ 2 / (n : ℝ) := by
      have h1 := abs_auxXG_taylor_le hN hb hx_mem.1
      rw [hxb_sq] at h1
      have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV_ge
      calc |remT| ≤ 3 * (b ^ 2 * W ^ 2 / ((n : ℝ) * V ^ 2)) := h1
        _ ≤ 3 * (b ^ 2 * W ^ 2 / ((n : ℝ) * 1)) := by gcongr
        _ = 3 * b ^ 2 * W ^ 2 / (n : ℝ) := by ring
    set avgDiff :=
      (n : ℝ)⁻¹ * ∑ i : Fin n, (auxXG N x - auxXG N ((β / (n : ℝ)) * ‖cavitySpin σ i‖))
    have havgDiff_le : |avgDiff| ≤ (1 + β) * β / (n : ℝ) := by
      have hterm_i : ∀ i : Fin n,
          |auxXG N x - auxXG N ((β / (n : ℝ)) * ‖cavitySpin σ i‖)| ≤ (1 + β) * (β / (n : ℝ)) := by
        intro i
        have hxi_mem : (β / (n : ℝ)) * ‖cavitySpin σ i‖ ∈ Icc 0 β := by
          refine ⟨by positivity, ?_⟩
          calc (β / (n : ℝ)) * ‖cavitySpin σ i‖ ≤ (β / (n : ℝ)) * (n : ℝ) :=
                mul_le_mul_of_nonneg_left (norm_cavitySpin_le σ i) (by positivity)
            _ = β := div_mul_cancel₀ _ hn_pos.ne'
        have hdiff_i : |x - (β / (n : ℝ)) * ‖cavitySpin σ i‖| ≤ β / (n : ℝ) := by
          have h1 : x - (β / (n : ℝ)) * ‖cavitySpin σ i‖ =
              (β / (n : ℝ)) * (‖totalSpin σ‖ - ‖cavitySpin σ i‖) := by
            dsimp only [x, r]; ring
          rw [h1, abs_mul, abs_of_pos (by positivity : 0 < β / (n : ℝ)), abs_sub_comm]
          exact mul_le_of_le_one_right (by positivity)
            (abs_norm_cavitySpin_sub_norm_totalSpin_le σ i)
        exact (abs_auxXG_sub_le hN hβ_pos hx_mem hxi_mem).trans
          (mul_le_mul_of_nonneg_left hdiff_i (by positivity))
      dsimp only [avgDiff]
      rw [abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ)⁻¹)]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, (auxXG N x - auxXG N ((β / (n : ℝ)) * ‖cavitySpin σ i‖))|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |auxXG N x - auxXG N ((β / (n : ℝ)) * ‖cavitySpin σ i‖)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 + β) * (β / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_i i) (by positivity)
        _ = (1 + β) * β / (n : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    have hsum_split : (n : ℝ)⁻¹ * ∑ i : Fin n, auxXG N ((β / (n : ℝ)) * ‖cavitySpin σ i‖) =
        auxXG N x - avgDiff := by
      dsimp only [avgDiff]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      ring
    have haux_x : auxXG N x = auxXG N b + deriv (auxXG N) b * (x - b) + remT := by
      dsimp only [remT]; ring
    let lam := (1 - β * deriv (besselRatio N) b) / (n : ℝ)
    have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
    have hrem_alg : condDeltaBase β b σ - lam * W =
        (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * avgDiff +
          (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * deriv (auxXG N) b *
            (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2)) -
          (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * remT -
          2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2) := by
      rw [hdrift_eq, hsum_split, haux_x, hgb, hg'b, hxb_eq]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      dsimp only [lam]
      have hV_ne : V ≠ 0 := by linarith
      calc 2 * W / (n : ℝ) + 2 / Real.sqrt (n : ℝ) -
            2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2) -
            (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) *
              (b ^ 2 / β + (b / β + b * deriv (besselRatio N) b) *
                (b * W / (2 * Real.sqrt (n : ℝ)) - b * W ^ 2 / (2 * (n : ℝ) * V ^ 2)) +
                remT - avgDiff) -
            (1 - β * deriv (besselRatio N) b) / (n : ℝ) * W
          = (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * avgDiff +
              (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * (b / β + b * deriv (besselRatio N) b) *
                (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2)) -
              (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * remT -
              2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2) +
              W * (1 + β * deriv (besselRatio N) b) *
                (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) - (n : ℝ)) /
                ((n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
            field_simp [hn_pos.ne', hsqn.ne', hβ_pos.ne', hb.ne', hV_ne]
            ring
        _ = _ := by rw [hsq]; ring
    have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV_ge
    have hmid_le : |deriv (auxXG N) b * (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2))| ≤
        (1 + β) * b * W ^ 2 / (2 * (n : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b * W ^ 2 / (2 * (n : ℝ) * V ^ 2))]
      calc |deriv (auxXG N) b| * (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2))
          ≤ (1 + β) * (b * W ^ 2 / (2 * (n : ℝ) * 1)) := by gcongr
        _ = (1 + β) * b * W ^ 2 / (2 * (n : ℝ)) := by ring
    have hnum_le : |condDeltaBase β b σ - lam * W| ≤
        ((2 * β / b ^ 2) * ((1 + β) * β + (1 + β) * b / 2 + 3 * b ^ 2 + β) /
          ((n : ℝ) * Real.sqrt (n : ℝ))) * (1 + W ^ 2) := by
      have htri : |(2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * avgDiff +
            (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * deriv (auxXG N) b *
              (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2)) -
            (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * remT -
            2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2)| ≤
          (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) *
            (|avgDiff| + |deriv (auxXG N) b * (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2))| + |remT|) +
            2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2) := by
        have h1 : (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * avgDiff +
              (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * deriv (auxXG N) b *
                (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2)) -
              (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * remT =
            (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) *
              (avgDiff + deriv (auxXG N) b * (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2)) - remT) := by ring
        calc |(2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * avgDiff +
                (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * deriv (auxXG N) b *
                  (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2)) -
                (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * remT -
                2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2)|
            ≤ |(2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * avgDiff +
                  (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * deriv (auxXG N) b *
                    (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2)) -
                  (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * remT| +
                |2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2)| := abs_sub _ _
          _ ≤ (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) *
                (|avgDiff| + |deriv (auxXG N) b * (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2))| + |remT|) +
                2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2) := by
              rw [h1, abs_mul,
                abs_of_pos (by positivity : 0 < 2 * β / (Real.sqrt (n : ℝ) * b ^ 2)),
                abs_of_pos (by positivity :
                  0 < 2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2))]
              gcongr
              calc |avgDiff + deriv (auxXG N) b * (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2)) - remT|
                  ≤ |avgDiff + deriv (auxXG N) b * (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2))| + |remT| :=
                    abs_sub _ _
                _ ≤ |avgDiff| + |deriv (auxXG N) b * (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2))| +
                      |remT| := by
                    gcongr
                    exact abs_add_le _ _
      calc |condDeltaBase β b σ - lam * W|
          = |(2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * avgDiff +
              (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * deriv (auxXG N) b *
                (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2)) -
              (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) * remT -
              2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2)| := congrArg abs hrem_alg
        _ ≤ (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) *
              (|avgDiff| + |deriv (auxXG N) b * (b * W ^ 2 / (2 * (n : ℝ) * V ^ 2))| + |remT|) +
              2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2) := htri
        _ ≤ (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) *
              ((1 + β) * β / (n : ℝ) + (1 + β) * b * W ^ 2 / (2 * (n : ℝ)) +
                3 * b ^ 2 * W ^ 2 / (n : ℝ)) +
              2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2) := by
            gcongr
        _ ≤ ((2 * β / b ^ 2) * ((1 + β) * β + (1 + β) * b / 2 + 3 * b ^ 2 + β) /
              ((n : ℝ) * Real.sqrt (n : ℝ))) * (1 + W ^ 2) := by
            have hpoly : (1 + β) * β + β + ((1 + β) * b / 2 + 3 * b ^ 2) * W ^ 2 ≤
                ((1 + β) * β + (1 + β) * b / 2 + 3 * b ^ 2 + β) * (1 + W ^ 2) := by
              have ha : (1 + β) * β + β ≤
                  (1 + β) * β + (1 + β) * b / 2 + 3 * b ^ 2 + β := by
                linarith [show 0 ≤ (1 + β) * b / 2 + 3 * b ^ 2 by positivity]
              have hb2 : ((1 + β) * b / 2 + 3 * b ^ 2) * W ^ 2 ≤
                  ((1 + β) * β + (1 + β) * b / 2 + 3 * b ^ 2 + β) * W ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (by linarith [show 0 ≤ (1 + β) * β + β by positivity]) (sq_nonneg W)
              linarith
            calc (2 * β / (Real.sqrt (n : ℝ) * b ^ 2)) *
                  ((1 + β) * β / (n : ℝ) + (1 + β) * b * W ^ 2 / (2 * (n : ℝ)) +
                    3 * b ^ 2 * W ^ 2 / (n : ℝ)) +
                  2 * β ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ) * b ^ 2)
                = ((2 * β / b ^ 2) / ((n : ℝ) * Real.sqrt (n : ℝ))) *
                    ((1 + β) * β + β + ((1 + β) * b / 2 + 3 * b ^ 2) * W ^ 2) := by
                  field_simp [hn_pos.ne', hsqn.ne', hb.ne']
                  ring
              _ ≤ ((2 * β / b ^ 2) / ((n : ℝ) * Real.sqrt (n : ℝ))) *
                    (((1 + β) * β + (1 + β) * b / 2 + 3 * b ^ 2 + β) * (1 + W ^ 2)) := by
                  gcongr
              _ = ((2 * β / b ^ 2) * ((1 + β) * β + (1 + β) * b / 2 + 3 * b ^ 2 + β) /
                    ((n : ℝ) * Real.sqrt (n : ℝ))) * (1 + W ^ 2) := by ring
    have hrem_eq : fluctRemainderBase hN hβ n σ = lam⁻¹ * (condDeltaBase β b σ - lam * W) := by
      have hstab_raw : 1 - β * deriv (besselRatio N) (spontaneousMag hN hβ) ≠ 0 := hstab.ne'
      dsimp only [fluctRemainderBase, lam, W]
      field_simp [hn_pos.ne', hstab_raw]
      ring
    rw [hrem_eq, abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
    calc lam⁻¹ * |condDeltaBase β b σ - lam * W|
        ≤ lam⁻¹ * (((2 * β / b ^ 2) * ((1 + β) * β + (1 + β) * b / 2 + 3 * b ^ 2 + β) /
            ((n : ℝ) * Real.sqrt (n : ℝ))) * (1 + W ^ 2)) :=
          mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hlam_pos.le)
      _ = (C_pt / Real.sqrt (n : ℝ)) * (1 + W ^ 2) := by
          have hlam_inv : lam⁻¹ = (n : ℝ) * (1 - β * deriv (besselRatio N) b)⁻¹ := by
            dsimp only [lam]
            rw [inv_div]
            ring
          rw [hlam_inv]
          dsimp only [C_pt]
          field_simp [hn_pos.ne', hsqn.ne']
  have hi_lhs : Integrable (fun σ : SpinConfig N n ↦ |fluctRemainderBase hN hβ n σ|)
      (gibbsMeasure N n β) :=
    hbase_cont.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_W2 : Integrable (fun σ : SpinConfig N n ↦ (scaledSpinSqFluct β b σ) ^ 2)
      (gibbsMeasure N n β) :=
    ((continuous_scaledSpinSqFluct β b).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_rhs : Integrable (fun σ : SpinConfig N n ↦
      (C_pt / Real.sqrt (n : ℝ)) * (1 + (scaledSpinSqFluct β b σ) ^ 2))
      (gibbsMeasure N n β) :=
    ((integrable_const (1 : ℝ)).add hi_W2).const_mul (C_pt / Real.sqrt (n : ℝ))
  calc ∫ ω : GibbsStepSpace N n, |fluctRemainder hN hβ n ω| ∂gibbsStepMeasure N n β
      ≤ ∫ σ : SpinConfig N n, |fluctRemainderBase hN hβ n σ| ∂gibbsMeasure N n β :=
        hce_le.trans_eq hmarg
    _ ≤ ∫ σ : SpinConfig N n,
          (C_pt / Real.sqrt (n : ℝ)) * (1 + (scaledSpinSqFluct β b σ) ^ 2)
          ∂gibbsMeasure N n β :=
        integral_mono hi_lhs hi_rhs hpt
    _ = (C_pt / Real.sqrt (n : ℝ)) *
          (1 + ∫ σ : SpinConfig N n, (scaledSpinSqFluct β b σ) ^ 2 ∂gibbsMeasure N n β) := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hi_W2,
          integral_const, probReal_univ, one_smul]
    _ ≤ (C_pt / Real.sqrt (n : ℝ)) * (1 + C_W2) := by
        gcongr
        exact hW2 n
    _ = C_pt * (1 + C_W2) / Real.sqrt (n : ℝ) := by ring

/-- **Proposition 2.1 (ii), approximate Stein pair**: for $\beta > N \ge 2$
and $n \ge 1$, $(W_n, W_n')$ is an approximate $\lambda$-linear Stein exchangeable pair with
$\lambda = (1 - \beta f'(b)) / n \in (0, 1)$ and remainder `fluctRemainder hN hβ n`. -/
theorem isApproxLinearSteinPair_scaledSpinSqFluct {N n : ℕ} (hN : 2 ≤ N) [NeZero n]
    {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    let lam := (1 - β * deriv (besselRatio N) b) / (n : ℝ)
    ProbabilityTheory.IsApproxLinearSteinPair
      (MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) Real.measurableSpace)
      (gibbsStepMeasure N n β) lam
      (@scaledSpinSqFluctLift N n β b) (@scaledSpinSqFluctStep N n β b)
      (fluctRemainder hN hβ n) := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set b := spontaneousMag hN hβ
  set lam := (1 - β * deriv (besselRatio N) b) / (n : ℝ)
  have hlam : 0 < lam := div_pos (one_sub_beta_mul_deriv_besselRatio_pos hN hβ) hn_pos
  have hW_cont : Continuous (@scaledSpinSqFluctLift N n β b) :=
    (continuous_scaledSpinSqFluct β b).comp continuous_fst
  have hW_int : Integrable (@scaledSpinSqFluctLift N n β b) (gibbsStepMeasure N n β) :=
    hW_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexch := gibbs_step_exchangeablePair (N := N) (n := n) β b
  have hW'_int : Integrable (@scaledSpinSqFluctStep N n β b) (gibbsStepMeasure N n β) :=
    (continuous_scaledSpinSqFluctStep β b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR_int : Integrable (fluctRemainder hN hβ n) (gibbsStepMeasure N n β) :=
    integrable_condExp
  have hbase_cont : Continuous (fluctRemainderBase hN hβ n) :=
    (continuous_const.mul (continuous_condDeltaBase hN β b)).sub
      (continuous_scaledSpinSqFluct β b)
  have hbase_int : Integrable (fun ω : GibbsStepSpace N n ↦ fluctRemainderBase hN hβ n ω.1)
      (gibbsStepMeasure N n β) :=
    (hbase_cont.comp continuous_fst).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlift_meas : Measurable (@scaledSpinSqFluctLift N n β b) := hW_cont.measurable
  have hmW :
      MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) Real.measurableSpace ≤
        (inferInstance : MeasurableSpace (GibbsStepSpace N n)) :=
    hlift_meas.comap_le
  have : IsFiniteMeasure ((gibbsStepMeasure N n β).trim hmW) := isFiniteMeasure_trim hmW
  have hW_meas_mW :
      Measurable[MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) Real.measurableSpace]
        (@scaledSpinSqFluctLift N n β b) :=
    comap_measurable (@scaledSpinSqFluctLift N n β b)
  rw [ProbabilityTheory.isApproxLinearSteinPair_iff]
  refine ⟨hmW, hlam, hW_meas_mW, hW_int, hW'_int, hR_int, hexch, ?_⟩
  have hdrift := condExp_scaledSpinSqFluctLift_sub_step (N := N) (n := n) hN (b := b) hβ_pos
  have hcond_eq : (fun ω : GibbsStepSpace N n ↦ condDeltaBase β b ω.1) =
      lam • (scaledSpinSqFluctLift β b +
        fun ω : GibbsStepSpace N n ↦ fluctRemainderBase hN hβ n ω.1) := by
    have hstab_raw : 1 - β * deriv (besselRatio N) (spontaneousMag hN hβ) ≠ 0 :=
      (one_sub_beta_mul_deriv_besselRatio_pos hN hβ).ne'
    funext ω
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [scaledSpinSqFluctLift_def]
    dsimp only [fluctRemainderBase, lam]
    field_simp [hn_pos.ne', hstab_raw]
    ring
  have hce_lin :
      (gibbsStepMeasure N n β)[fun ω ↦ condDeltaBase β b ω.1 |
        MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) Real.measurableSpace] =ᵐ[
          gibbsStepMeasure N n β]
      fun ω ↦ lam * (scaledSpinSqFluctLift β b ω + fluctRemainder hN hβ n ω) := by
    rw [hcond_eq]
    have hsmul := condExp_smul (μ := gibbsStepMeasure N n β) lam
      (scaledSpinSqFluctLift β b +
        fun ω : GibbsStepSpace N n ↦ fluctRemainderBase hN hβ n ω.1)
      (MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) Real.measurableSpace)
    have hadd := condExp_add (μ := gibbsStepMeasure N n β) hW_int hbase_int
      (MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) Real.measurableSpace)
    have hW_ce := condExp_of_stronglyMeasurable hmW hW_meas_mW.stronglyMeasurable hW_int
    filter_upwards [hsmul, hadd] with ω h1 h2
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, hW_ce]
    rfl
  exact hdrift.trans hce_lin

end PartTwo

end Papers.arxiv_1903_02216

end

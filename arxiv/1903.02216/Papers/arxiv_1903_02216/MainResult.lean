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

public import PaperLib.Probability.SteinMethod.ExchangeablePair.KolmogorovBound
public import Papers.arxiv_1903_02216.QuadraticVariation

/-!
# Normal Approximation Bounds for the Squared-Length of Total Spin

This module formalizes **Proposition 1.2**, **Proposition 1.3**, **Corollary 1.4**, and the main
result
**Theorem 1.1** (, equations  and ) of Lê Văn Thành
and Nguyen Ngoc Tu (`arXiv:1903.02216`): in the supercritical phase $\beta > N \ge 2$, there exists
a constant $C > 0$ depending only on $N$ and $\beta$ such that for all $n \ge 1$,
$$d_{\mathrm{W}}\!\left(\mathcal{L}(W_n / B), \mathcal{N}(0, 1)\right) \le C n^{-1/2}$$
and
$$d_{\mathrm{K}}\!\left(\mathcal{L}(W_n / B), \mathcal{N}(0, 1)\right) \le C n^{-1/2}.$$

## Source correspondence

* Section 1:
  - Proposition 1.2: `approxLinearStein_wasserstein_test_bound`,
    `approxLinearStein_wassersteinEDist_bound`.
  - Proposition 1.3: `shaoZhang_kolmogorov_bound`.
  - Corollary 1.4: `bounded_increment_kolmogorov_bound`.
  - Theorem 1.1, equation:
    `wassersteinEDist_scaledSpinSqFluct_div_le`,
    `abs_integral_sub_gaussianReal_scaledSpinSqFluct_div_le`.
  - Theorem 1.1, equation:
    `kolmogorovSmirnovDist_scaledSpinSqFluct_div_le`, `abs_prob_le_sub_gaussianReal_cdf_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_1903_02216

/-! ### Stein Exchangeable-Pair Normal Approximation Bounds (Propositions 1.2, 1.3 & Cor. 1.4) -/

section SteinBounds

/-- **Proposition 1.2 (, test-function form)**: Eichelsbacher–Löwe /
Chen–Goldstein–Shao Stein bound for any $1$-Lipschitz test function $h : \mathbb{R} \to \mathbb{R}$.
-/
theorem approxLinearStein_wasserstein_test_bound {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ}
    {W W' R : Ω → ℝ} (h : IsApproxLinearSteinPair m P lam W W' R) (hW3 : MemLp W 3 P)
    {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    |∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1| ≤
      Real.sqrt (2 / Real.pi) *
        (∫ x, |1 - (1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x| ∂P) +
      (1 / (2 * lam)) * (∫ x, |W x - W' x| ^ 3 ∂P) +
      2 * ∫ x, |R x| ∂P :=
  h.abs_integral_sub_gaussianReal_le hW3 hg

/-- **Proposition 1.2 (, $1$-Wasserstein distance form)**: bound on
`TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1)`. -/
theorem approxLinearStein_wassersteinEDist_bound {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ}
    {W W' R : Ω → ℝ} (h : IsApproxLinearSteinPair m P lam W W' R) (hW3 : MemLp W 3 P) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) *
          (∫ x, |1 - (1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x| ∂P) +
        (1 / (2 * lam)) * (∫ x, |W x - W' x| ^ 3 ∂P) +
        2 * ∫ x, |R x| ∂P) :=
  h.wassersteinEDist_map_gaussianReal_le hW3

/-- **Proposition 1.3**: Shao–Zhang Kolmogorov–Smirnov normal
approximation bound for exchangeable pairs with symmetric dominating increment $\Delta^*$. -/
theorem shaoZhang_kolmogorov_bound {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} {W W' R Δ_star : Ω → ℝ}
    (h : IsApproxLinearSteinPair m P lam W W' R) (hW2 : MemLp W 2 P)
    (hΔ_meas : Measurable Δ_star) (hΔ_dom : ∀ x, |W x - W' x| ≤ Δ_star x)
    (hΔ_symm : P.map (fun x ↦ (W x, W' x, Δ_star x)) = P.map (fun x ↦ (W' x, W x, Δ_star x)))
    (hΔ_mem : MemLp Δ_star 2 P) :
    kolmogorovSmirnovDist (P.map W) (gaussianReal 0 1) ≤
      (∫ x, |1 - (1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x| ∂P) +
        (1 / lam) * (∫ x, |(P[fun y ↦ (W y - W' y) * Δ_star y | m]) x| ∂P) +
        ∫ x, |R x| ∂P :=
  h.kolmogorovSmirnovDist_map_gaussianReal_le hW2 hΔ_meas hΔ_dom hΔ_symm hΔ_mem

/-- **Corollary 1.4**: Kolmogorov–Smirnov bound when $|W - W'| \le a$. -/
theorem bounded_increment_kolmogorov_bound {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {lam a : ℝ}
    {W W' R : Ω → ℝ} (h : IsApproxLinearSteinPair m P lam W W' R) (hW2 : MemLp W 2 P)
    (ha : ∀ x, |W x - W' x| ≤ a) :
    kolmogorovSmirnovDist (P.map W) (gaussianReal 0 1) ≤
      (∫ x, |1 - (1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x| ∂P) +
        ((∫ x, |W x| ∂P) + 1) * a +
        ∫ x, |R x| ∂P :=
  h.kolmogorovSmirnovDist_map_gaussianReal_le_of_abs_sub_le hW2 ha

end SteinBounds

/-! ### Positive-Scale Normalization of Approximate Stein Pairs -/

section ScaleNormalization

private lemma isApproxLinearSteinPair_const_mul {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ}
    (c : ℝ) {W W' R : Ω → ℝ} (h : IsApproxLinearSteinPair m P lam W W' R) :
    IsApproxLinearSteinPair m P lam (fun x ↦ c * W x) (fun x ↦ c * W' x) (fun x ↦ c * R x) := by
  rcases isApproxLinearSteinPair_iff.mp h with
    ⟨hm, hlam, hWm, hW_int, hW'_int, hR_int, hexch, hreg⟩
  rcases isExchangeablePair_iff.mp hexch with ⟨hW, hW', hpair⟩
  refine isApproxLinearSteinPair_iff.mpr ⟨hm, hlam, hWm.const_mul c, hW_int.const_mul c,
    hW'_int.const_mul c, hR_int.const_mul c, ?_, ?_⟩
  · rw [isExchangeablePair_iff]
    refine ⟨hW.const_mul c, hW'.const_mul c, ?_⟩
    let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (c * p.1, c * p.2)
    have hφ : Measurable φ := by fun_prop
    calc P.map (fun x ↦ (c * W x, c * W' x))
        = (P.map (fun x ↦ (W x, W' x))).map φ := (Measure.map_map hφ (hW.prodMk hW')).symm
      _ = (P.map (fun x ↦ (W' x, W x))).map φ := by rw [hpair]
      _ = P.map (fun x ↦ (c * W' x, c * W x)) := Measure.map_map hφ (hW'.prodMk hW)
  · have hfn : (fun x ↦ c * W x - c * W' x) = c • (fun x ↦ W x - W' x) :=
      funext fun x ↦ by simp [smul_eq_mul]; ring
    have hsmul := condExp_smul (μ := P) (m₀ := m₀) c (fun x ↦ W x - W' x) m
    rw [hfn]
    filter_upwards [hsmul, hreg] with x hx1 hx2
    simp only [Pi.smul_apply, smul_eq_mul] at hx1
    rw [hx1, hx2]
    ring

private lemma condExp_const_mul_sub_sq {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} (c : ℝ)
    (W W' : Ω → ℝ) :
    P[fun y ↦ (c * W y - c * W' y) ^ 2 | m] =ᵐ[P]
      fun x ↦ c ^ 2 * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x := by
  have hfn : (fun y ↦ (c * W y - c * W' y) ^ 2) = (c ^ 2) • (fun y ↦ (W y - W' y) ^ 2) :=
    funext fun y ↦ by simp [smul_eq_mul]; ring
  rw [hfn]
  have hsmul := condExp_smul (μ := P) (m₀ := m₀) (c ^ 2) (fun y ↦ (W y - W' y) ^ 2) m
  filter_upwards [hsmul] with x hx
  simpa [Pi.smul_apply, smul_eq_mul] using hx

end ScaleNormalization

/-! ### Main Theorem (, Equations  and ) -/

section MainTheorem

private lemma scaledSpinSqFluct_div_stein_estimates {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    let B := Real.sqrt (asymptoticVariance N β b)
    ∃ (C_V C_3 C_R a_inc C_W1 : ℝ),
      0 < C_V ∧ 0 < C_3 ∧ 0 < C_R ∧ 0 < a_inc ∧ 0 < C_W1 ∧
      ∀ (n : ℕ) [NeZero n],
        let P := gibbsStepMeasure N n β
        let lam := (1 - β * deriv (besselRatio N) b) / (n : ℝ)
        let W_norm : GibbsStepSpace N n → ℝ := fun ω ↦ B⁻¹ * scaledSpinSqFluctLift β b ω
        let W'_norm : GibbsStepSpace N n → ℝ := fun ω ↦ B⁻¹ * scaledSpinSqFluctStep β b ω
        let R_norm : GibbsStepSpace N n → ℝ := fun ω ↦ B⁻¹ * fluctRemainder hN hβ n ω
        IsApproxLinearSteinPair
          (MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance)
          P lam W_norm W'_norm R_norm ∧
        MemLp W_norm 3 P ∧
        MemLp W_norm 2 P ∧
        (∫ ω, |1 - (1 / (2 * lam)) *
          (P[fun y ↦ (W_norm y - W'_norm y) ^ 2 |
            MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance]) ω| ∂P) ≤
          C_V / Real.sqrt (n : ℝ) ∧
        (1 / (2 * lam)) * (∫ ω, |W_norm ω - W'_norm ω| ^ 3 ∂P) ≤ C_3 / Real.sqrt (n : ℝ) ∧
        (∫ ω, |R_norm ω| ∂P) ≤ C_R / Real.sqrt (n : ℝ) ∧
        (∀ ω, |W_norm ω - W'_norm ω| ≤ a_inc / Real.sqrt (n : ℝ)) ∧
        (∫ ω, |W_norm ω| ∂P) ≤ C_W1 := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  set b := spontaneousMag hN hβ
  have hb : 0 < b := spontaneousMag_pos hN hβ
  have hstab : 0 < 1 - β * deriv (besselRatio N) b :=
    one_sub_beta_mul_deriv_besselRatio_pos hN hβ
  have hB2_pos : 0 < asymptoticVariance N β b := asymptoticVariance_pos hN hβ
  set B := Real.sqrt (asymptoticVariance N β b)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hB2_pos
  have hB_sq : B ^ 2 = asymptoticVariance N β b := Real.sq_sqrt hB2_pos.le
  obtain ⟨C_R0, hCR0_pos, hR_bound⟩ := expectation_abs_fluctRemainder_le hN hβ
  obtain ⟨C_V0, hCV0_pos, hV_bound⟩ := expectation_abs_condExp_sq_sub_asymptoticVariance_le hN hβ
  obtain ⟨C_W10, hCW10_pos, hW1_bound⟩ := expectation_abs_scaledSpinSqFluct_le hN hβ
  let a₀ : ℝ := 4 * β ^ 2 / b ^ 2
  have ha₀_pos : 0 < a₀ := by dsimp only [a₀]; positivity
  let c_lam : ℝ := 1 - β * deriv (besselRatio N) b
  refine ⟨C_V0 / B ^ 2, (a₀ / B) ^ 3 / (2 * c_lam), C_R0 / B, a₀ / B, C_W10 / B,
    by positivity, by positivity, by positivity, by positivity, by positivity, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  let P := gibbsStepMeasure N n β
  let lam := c_lam / (n : ℝ)
  have hlam : 0 < lam := div_pos hstab hn_pos
  let W_norm : GibbsStepSpace N n → ℝ := fun ω ↦ B⁻¹ * scaledSpinSqFluctLift β b ω
  let W'_norm : GibbsStepSpace N n → ℝ := fun ω ↦ B⁻¹ * scaledSpinSqFluctStep β b ω
  let R_norm : GibbsStepSpace N n → ℝ := fun ω ↦ B⁻¹ * fluctRemainder hN hβ n ω
  have hpair_norm : IsApproxLinearSteinPair
      (MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance)
      P lam W_norm W'_norm R_norm :=
    isApproxLinearSteinPair_const_mul B⁻¹
      (isApproxLinearSteinPair_scaledSpinSqFluct hN hβ)
  have hW_norm_cont : Continuous W_norm :=
    continuous_const.mul ((continuous_scaledSpinSqFluct β b).comp continuous_fst)
  have hW'_norm_cont : Continuous W'_norm :=
    continuous_const.mul (continuous_scaledSpinSqFluctStep β b)
  have hW3 : MemLp W_norm 3 P :=
    hW_norm_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW2 : MemLp W_norm 2 P :=
    hW_norm_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hpair_norm, hW3, hW2, ?_, ?_, ?_, ?_, ?_⟩
  · have hce := condExp_const_mul_sub_sq
      (m := MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance) (P := P) B⁻¹
      (@scaledSpinSqFluctLift N n β b) (@scaledSpinSqFluctStep N n β b)
    have hcongr :
        (fun ω ↦ |1 - (1 / (2 * lam)) *
          (P[fun y ↦ (W_norm y - W'_norm y) ^ 2 |
            MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance]) ω|) =ᵐ[P]
        fun ω ↦ (B ^ 2)⁻¹ *
          |(1 / (2 * lam)) * (P[fun y ↦ (scaledSpinSqFluctLift β b y -
            scaledSpinSqFluctStep β b y) ^ 2 |
              MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance]) ω -
            asymptoticVariance N β b| := by
      filter_upwards [hce] with ω hω
      dsimp only [W_norm, W'_norm]
      rw [hω, ← hB_sq]
      have h1 : 1 - (1 / (2 * lam)) * ((B⁻¹) ^ 2 *
            (P[fun y ↦ (scaledSpinSqFluctLift β b y - scaledSpinSqFluctStep β b y) ^ 2 |
              MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance]) ω) =
          -(B ^ 2)⁻¹ * ((1 / (2 * lam)) *
            (P[fun y ↦ (scaledSpinSqFluctLift β b y - scaledSpinSqFluctStep β b y) ^ 2 |
              MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance]) ω -
              B ^ 2) := by
        field_simp [hB_pos.ne', hlam.ne']
        ring
      rw [h1, abs_mul, abs_neg, abs_of_pos (by positivity)]
    rw [integral_congr_ae hcongr, integral_const_mul]
    calc (B ^ 2)⁻¹ * ∫ ω, |(1 / (2 * lam)) * (P[fun y ↦ (scaledSpinSqFluctLift β b y -
            scaledSpinSqFluctStep β b y) ^ 2 |
              MeasurableSpace.comap (@scaledSpinSqFluctLift N n β b) inferInstance]) ω -
            asymptoticVariance N β b| ∂P
        ≤ (B ^ 2)⁻¹ * (C_V0 / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hV_bound n) (by positivity)
      _ = (C_V0 / B ^ 2) / Real.sqrt (n : ℝ) := by ring
  · have hinc : ∀ ω : GibbsStepSpace N n,
        |W_norm ω - W'_norm ω| ^ 3 ≤ ((a₀ / B) / Real.sqrt (n : ℝ)) ^ 3 := by
      intro ω
      have h1 : |W_norm ω - W'_norm ω| ≤ (a₀ / B) / Real.sqrt (n : ℝ) := by
        have heq : W_norm ω - W'_norm ω =
            B⁻¹ * (scaledSpinSqFluctLift β b ω - scaledSpinSqFluctStep β b ω) := by
          dsimp only [W_norm, W'_norm]; ring
        rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hB_pos)]
        calc B⁻¹ * |scaledSpinSqFluctLift β b ω - scaledSpinSqFluctStep β b ω|
            ≤ B⁻¹ * (4 * β ^ 2 / (b ^ 2 * Real.sqrt (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (abs_scaledSpinSqFluctLift_sub_step_le hβ_pos hb ω)
                (inv_nonneg.mpr hB_pos.le)
          _ = (a₀ / B) / Real.sqrt (n : ℝ) := by dsimp only [a₀]; ring
      exact pow_le_pow_left₀ (abs_nonneg _) h1 3
    have hint3 : Integrable (fun ω ↦ |W_norm ω - W'_norm ω| ^ 3) P :=
      (((hW_norm_cont.sub hW'_norm_cont).abs.pow 3).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    calc (1 / (2 * lam)) * (∫ ω, |W_norm ω - W'_norm ω| ^ 3 ∂P)
        ≤ (1 / (2 * lam)) * (∫ _ω : GibbsStepSpace N n, ((a₀ / B) / Real.sqrt (n : ℝ)) ^ 3 ∂P) :=
          mul_le_mul_of_nonneg_left (integral_mono hint3 (integrable_const _) hinc) (by positivity)
      _ = (1 / (2 * lam)) * ((a₀ / B) / Real.sqrt (n : ℝ)) ^ 3 := by
          rw [integral_const, probReal_univ, one_smul]
      _ = ((a₀ / B) ^ 3 / (2 * c_lam)) / Real.sqrt (n : ℝ) := by
          dsimp only [lam]
          calc (1 / (2 * (c_lam / (n : ℝ)))) * ((a₀ / B) / Real.sqrt (n : ℝ)) ^ 3
              = ((a₀ / B) ^ 3 / (2 * c_lam)) *
                  ((n : ℝ) / (Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) := by
                field_simp [c_lam, hstab.ne', hn_pos.ne', hsqn.ne']
            _ = ((a₀ / B) ^ 3 / (2 * c_lam)) / Real.sqrt (n : ℝ) := by
                rw [hsq]
                field_simp [c_lam, hstab.ne', hn_pos.ne', hsqn.ne']
  · have hcongr : (fun ω : GibbsStepSpace N n ↦ |R_norm ω|) =
        fun ω ↦ B⁻¹ * |fluctRemainder hN hβ n ω| := by
      funext ω; dsimp only [R_norm]; rw [abs_mul, abs_of_pos (inv_pos.mpr hB_pos)]
    rw [hcongr, integral_const_mul]
    calc B⁻¹ * ∫ ω, |fluctRemainder hN hβ n ω| ∂P
        ≤ B⁻¹ * (C_R0 / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hR_bound n) (inv_nonneg.mpr hB_pos.le)
      _ = (C_R0 / B) / Real.sqrt (n : ℝ) := by ring
  · intro ω
    have heq : W_norm ω - W'_norm ω =
        B⁻¹ * (scaledSpinSqFluctLift β b ω - scaledSpinSqFluctStep β b ω) := by
      dsimp only [W_norm, W'_norm]; ring
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hB_pos)]
    calc B⁻¹ * |scaledSpinSqFluctLift β b ω - scaledSpinSqFluctStep β b ω|
        ≤ B⁻¹ * (4 * β ^ 2 / (b ^ 2 * Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (abs_scaledSpinSqFluctLift_sub_step_le hβ_pos hb ω)
            (inv_nonneg.mpr hB_pos.le)
      _ = (a₀ / B) / Real.sqrt (n : ℝ) := by dsimp only [a₀]; ring
  · have hcongr : (fun ω : GibbsStepSpace N n ↦ |W_norm ω|) =
        (fun σ : SpinConfig N n ↦ B⁻¹ * |scaledSpinSqFluct β b σ|) ∘ Prod.fst := by
      funext ω
      dsimp only [W_norm, Function.comp_apply]; rw [scaledSpinSqFluctLift_def]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hB_pos)]
    have hcont : Continuous fun σ : SpinConfig N n ↦ B⁻¹ * |scaledSpinSqFluct β b σ| :=
      continuous_const.mul (continuous_scaledSpinSqFluct β b).abs
    have hmap_int :
        (∫ ω : GibbsStepSpace N n,
          ((fun σ : SpinConfig N n ↦ B⁻¹ * |scaledSpinSqFluct β b σ|) ∘ Prod.fst) ω ∂P) =
        ∫ σ : SpinConfig N n, B⁻¹ * |scaledSpinSqFluct β b σ| ∂(P.map Prod.fst) :=
      (integral_map continuous_fst.measurable.aemeasurable hcont.aestronglyMeasurable).symm
    rw [hcongr, hmap_int, gibbsStepMeasure_map_fst, integral_const_mul]
    calc B⁻¹ * ∫ σ : SpinConfig N n, |scaledSpinSqFluct β b σ| ∂gibbsMeasure N n β
        ≤ B⁻¹ * C_W10 := mul_le_mul_of_nonneg_left (hW1_bound n) (inv_nonneg.mpr hB_pos.le)
      _ = C_W10 / B := by ring

/-- **Theorem 1.1 (, equation , Wasserstein distance)**:
in the supercritical phase $\beta > N \ge 2$, there exists $C > 0$ depending only on $N$ and
$\beta$ such that for all $n \ge 1$,
$$d_{\mathrm{W}}\!\left(\mathcal{L}(W_n / B), \mathcal{N}(0, 1)\right) \le C n^{-1/2}.$$ -/
theorem wassersteinEDist_scaledSpinSqFluct_div_le {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    let B := Real.sqrt (asymptoticVariance N β b)
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      TauCeti.wassersteinEDist 1
        ((gibbsMeasure N n β).map fun σ : SpinConfig N n ↦ scaledSpinSqFluct β b σ / B)
        (gaussianReal 0 1) ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have : NeZero N := ⟨by omega⟩
  set b := spontaneousMag hN hβ
  set B := Real.sqrt (asymptoticVariance N β b)
  obtain ⟨C_V, C_3, C_R, _a_inc, _C_W1, hCV, hC3, hCR, _, _, hest⟩ :=
    scaledSpinSqFluct_div_stein_estimates hN hβ
  refine ⟨Real.sqrt (2 / Real.pi) * C_V + C_3 + 2 * C_R, by positivity, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨hpair, hW3, _, h1, h2, h3, _, _⟩ := hest n
  let P := gibbsStepMeasure N n β
  let W_norm : GibbsStepSpace N n → ℝ := fun ω ↦ B⁻¹ * scaledSpinSqFluctLift β b ω
  have hmap_eq : P.map W_norm =
      (gibbsMeasure N n β).map fun σ : SpinConfig N n ↦ scaledSpinSqFluct β b σ / B := by
    have hfn : W_norm = (fun σ : SpinConfig N n ↦ scaledSpinSqFluct β b σ / B) ∘ Prod.fst := by
      funext ω; dsimp only [W_norm, Function.comp_apply]; rw [scaledSpinSqFluctLift_def]; ring
    rw [hfn, ← Measure.map_map
      ((continuous_scaledSpinSqFluct β b).div_const B).measurable continuous_fst.measurable,
      gibbsStepMeasure_map_fst]
  have hrpow : (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
  rw [← hmap_eq]
  calc TauCeti.wassersteinEDist 1 (P.map W_norm) (gaussianReal 0 1)
      ≤ ENNReal.ofReal (Real.sqrt (2 / Real.pi) * _ + _ + 2 * _) :=
        hpair.wassersteinEDist_map_gaussianReal_le hW3
    _ ≤ ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (C_V / Real.sqrt (n : ℝ)) +
          (C_3 / Real.sqrt (n : ℝ)) + 2 * (C_R / Real.sqrt (n : ℝ))) := by gcongr
    _ = ENNReal.ofReal ((Real.sqrt (2 / Real.pi) * C_V + C_3 + 2 * C_R) *
          (Real.sqrt (n : ℝ))⁻¹) := by ring_nf
    _ = ENNReal.ofReal ((Real.sqrt (2 / Real.pi) * C_V + C_3 + 2 * C_R) *
          (n : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [hrpow]

/-- **Theorem 1.1 (, equation , $1$-Lipschitz test functions)**:
for every $1$-Lipschitz function $h : \mathbb{R} \to \mathbb{R}$,
$\left|\mathbb{E}[h(W_n / B)] - \mathbb{E}[h(Z)]\right| \le C n^{-1/2}$. -/
theorem abs_integral_sub_gaussianReal_scaledSpinSqFluct_div_le {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    let B := Real.sqrt (asymptoticVariance N β b)
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] {h : ℝ → ℝ}, LipschitzWith 1 h →
      |∫ σ : SpinConfig N n, h (scaledSpinSqFluct β b σ / B) ∂gibbsMeasure N n β -
        ∫ z : ℝ, h z ∂gaussianReal 0 1| ≤
        C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have : NeZero N := ⟨by omega⟩
  set b := spontaneousMag hN hβ
  set B := Real.sqrt (asymptoticVariance N β b)
  obtain ⟨C_V, C_3, C_R, _a_inc, _C_W1, hCV, hC3, hCR, _, _, hest⟩ :=
    scaledSpinSqFluct_div_stein_estimates hN hβ
  refine ⟨Real.sqrt (2 / Real.pi) * C_V + C_3 + 2 * C_R, by positivity, fun n _ h hh ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨hpair, hW3, _, h1, h2, h3, _, _⟩ := hest n
  let P := gibbsStepMeasure N n β
  let W_norm : GibbsStepSpace N n → ℝ := fun ω ↦ B⁻¹ * scaledSpinSqFluctLift β b ω
  have hint_eq : (∫ σ : SpinConfig N n, h (scaledSpinSqFluct β b σ / B) ∂gibbsMeasure N n β) =
      ∫ ω : GibbsStepSpace N n, h (W_norm ω) ∂P := by
    have hfn : (fun ω : GibbsStepSpace N n ↦ h (W_norm ω)) =
        (fun σ : SpinConfig N n ↦ h (scaledSpinSqFluct β b σ / B)) ∘ Prod.fst := by
      funext ω; dsimp only [W_norm, Function.comp_apply]; rw [scaledSpinSqFluctLift_def]; ring_nf
    have hcont : Continuous fun σ : SpinConfig N n ↦ h (scaledSpinSqFluct β b σ / B) :=
      hh.continuous.comp ((continuous_scaledSpinSqFluct β b).div_const B)
    have hmap_int :
        (∫ ω : GibbsStepSpace N n,
          ((fun σ : SpinConfig N n ↦ h (scaledSpinSqFluct β b σ / B)) ∘ Prod.fst) ω ∂P) =
        ∫ σ : SpinConfig N n, h (scaledSpinSqFluct β b σ / B) ∂(P.map Prod.fst) :=
      (integral_map continuous_fst.measurable.aemeasurable hcont.aestronglyMeasurable).symm
    rw [hfn, hmap_int, gibbsStepMeasure_map_fst]
  have hrpow : (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
  rw [hint_eq]
  calc |∫ ω, h (W_norm ω) ∂P - ∫ z, h z ∂gaussianReal 0 1|
      ≤ Real.sqrt (2 / Real.pi) * _ + _ + 2 * _ :=
        hpair.abs_integral_sub_gaussianReal_le hW3 hh
    _ ≤ Real.sqrt (2 / Real.pi) * (C_V / Real.sqrt (n : ℝ)) + (C_3 / Real.sqrt (n : ℝ)) +
          2 * (C_R / Real.sqrt (n : ℝ)) := by gcongr
    _ = (Real.sqrt (2 / Real.pi) * C_V + C_3 + 2 * C_R) * (Real.sqrt (n : ℝ))⁻¹ := by ring
    _ = (Real.sqrt (2 / Real.pi) * C_V + C_3 + 2 * C_R) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hrpow]

/-- **Theorem 1.1 (, equation , Kolmogorov distance)**:
in the supercritical phase $\beta > N \ge 2$, there exists $C > 0$ depending only on $N$ and
$\beta$ such that for all $n \ge 1$,
$$d_{\mathrm{K}}\!\left(\mathcal{L}(W_n / B), \mathcal{N}(0, 1)\right) \le C n^{-1/2}.$$ -/
theorem kolmogorovSmirnovDist_scaledSpinSqFluct_div_le {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    let B := Real.sqrt (asymptoticVariance N β b)
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      kolmogorovSmirnovDist
        ((gibbsMeasure N n β).map fun σ : SpinConfig N n ↦ scaledSpinSqFluct β b σ / B)
        (gaussianReal 0 1) ≤
        C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have : NeZero N := ⟨by omega⟩
  set b := spontaneousMag hN hβ
  set B := Real.sqrt (asymptoticVariance N β b)
  obtain ⟨C_V, _C_3, C_R, a_inc, C_W1, hCV, _, hCR, hainc, hCW1, hest⟩ :=
    scaledSpinSqFluct_div_stein_estimates hN hβ
  refine ⟨C_V + (C_W1 + 1) * a_inc + C_R, by positivity, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨hpair, _, hW2, h1, _, h3, ha, hW1⟩ := hest n
  let P := gibbsStepMeasure N n β
  let W_norm : GibbsStepSpace N n → ℝ := fun ω ↦ B⁻¹ * scaledSpinSqFluctLift β b ω
  have hmap_eq : P.map W_norm =
      (gibbsMeasure N n β).map fun σ : SpinConfig N n ↦ scaledSpinSqFluct β b σ / B := by
    have hfn : W_norm = (fun σ : SpinConfig N n ↦ scaledSpinSqFluct β b σ / B) ∘ Prod.fst := by
      funext ω; dsimp only [W_norm, Function.comp_apply]; rw [scaledSpinSqFluctLift_def]; ring
    rw [hfn, ← Measure.map_map
      ((continuous_scaledSpinSqFluct β b).div_const B).measurable continuous_fst.measurable,
      gibbsStepMeasure_map_fst]
  have hrpow : (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
  rw [← hmap_eq]
  calc kolmogorovSmirnovDist (P.map W_norm) (gaussianReal 0 1)
      ≤ _ + _ * (a_inc / Real.sqrt (n : ℝ)) + _ :=
        hpair.kolmogorovSmirnovDist_map_gaussianReal_le_of_abs_sub_le hW2 ha
    _ ≤ (C_V / Real.sqrt (n : ℝ)) + (C_W1 + 1) * (a_inc / Real.sqrt (n : ℝ)) +
          (C_R / Real.sqrt (n : ℝ)) := by gcongr
    _ = (C_V + (C_W1 + 1) * a_inc + C_R) * (Real.sqrt (n : ℝ))⁻¹ := by ring
    _ = (C_V + (C_W1 + 1) * a_inc + C_R) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hrpow]

/-- **Theorem 1.1 (, equation , pointwise CDF form)**:
for all $n \ge 1$ and $z \in \mathbb{R}$,
$\left|P_{n,\beta}(W_n / B \le z) - \Phi(z)\right| \le C n^{-1/2}$. -/
theorem abs_prob_le_sub_gaussianReal_cdf_le {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : (N : ℝ) < β) :
    let b := spontaneousMag hN hβ
    let B := Real.sqrt (asymptoticVariance N β b)
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (z : ℝ),
      |(gibbsMeasure N n β).real {σ : SpinConfig N n | scaledSpinSqFluct β b σ / B ≤ z} -
        cdf (gaussianReal 0 1) z| ≤
        C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have : NeZero N := ⟨by omega⟩
  set b := spontaneousMag hN hβ
  set B := Real.sqrt (asymptoticVariance N β b)
  obtain ⟨C, hC_pos, hks⟩ := kolmogorovSmirnovDist_scaledSpinSqFluct_div_le hN hβ
  refine ⟨C, hC_pos, fun n _ z ↦ ?_⟩
  have hmeas : Measurable fun σ : SpinConfig N n ↦ scaledSpinSqFluct β b σ / B :=
    ((continuous_scaledSpinSqFluct β b).div_const B).measurable
  have hcdf_eq : cdf ((gibbsMeasure N n β).map
        fun σ : SpinConfig N n ↦ scaledSpinSqFluct β b σ / B) z =
      (gibbsMeasure N n β).real {σ : SpinConfig N n | scaledSpinSqFluct β b σ / B ≤ z} := by
    rw [cdf_eq_real, Measure.real_def, Measure.map_apply hmeas measurableSet_Iic]
    rfl
  rw [← hcdf_eq]
  exact (abs_cdf_sub_le_kolmogorovSmirnovDist _ _ z).trans (hks n)

end MainTheorem

end Papers.arxiv_1903_02216

end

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

public import Papers.arxiv_1903_02216.FreeEnergyPotential

/-!
# Mean-Square Concentration of Empirical Magnetization

This module formalizes **Lemma A.1** of Lê Văn Thành and Nguyen Ngoc Tu
(`arXiv:1903.02216`): in the supercritical phase $\beta > N \ge 2$, there exists a constant $C > 0$
depending only on $N$ and $\beta$ such that for all $n \ge 1$,
$$\mathbb{E}_{P_{n,\beta}}\left[\left(\frac{\beta \|S_n(\sigma)\|}{n} - b\right)^2\right]
  \le \frac{C}{n}.$$

The proof combines the Hubbard–Stratonovich Gaussian-Gibbs reduction and quadratic free-energy
potential bounds (`Papers.arxiv_1903_02216.FreeEnergyPotential`) with a one-dimensional
Laplace ratio estimate on $(0, \infty)$ around $r_0 = b / \sqrt{\beta} > 0$.

## Source correspondence

* Appendix, Lemma A.1: `expectation_sq_sub_spontaneousMag_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_1903_02216

/-! ### Laplace Ratio Bound and Lemma A.1 -/

section MagnetizationConcentration

private lemma continuous_freeEnergyPotential (N : ℕ) [NeZero N] (β : ℝ) :
    Continuous (freeEnergyPotential N β) := by
  have hrad_cont : Continuous (radialVmfPartition N) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    have hrad_eq : radialVmfPartition N = fun t : ℝ ↦
        ∫ x : SpherePoint N, Real.exp ⟪(x : VecN N), t • (unitAxis N : VecN N)⟫_ℝ
          ∂sphereUniformMeasure N := by
      funext t
      rw [radialVmfPartition_def, vmfPartition_def]
    rw [hrad_eq]
    refine continuousAt_of_dominated (bound := fun _ : SpherePoint N ↦ Real.exp (|t₀| + 1))
      (Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun x : SpherePoint N ↦
        Real.exp ⟪(x : VecN N), t • (unitAxis N : VecN N)⟫_ℝ).aestronglyMeasurable)
      (Filter.Eventually.mono (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht ↦
        Eventually.of_forall fun x ↦ ?_)
      (integrable_const _)
      (Eventually.of_forall fun x ↦ (by fun_prop : Continuous fun t : ℝ ↦
        Real.exp ⟪(x : VecN N), t • (unitAxis N : VecN N)⟫_ℝ).continuousAt)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, inner_smul_right]
    have ht_le : |t| ≤ |t₀| + 1 := by
      have hd : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
      have htri : |t| ≤ |t - t₀| + |t₀| := by
        simpa using abs_add_le (t - t₀) t₀
      linarith
    have hinner_le : |⟪(x : VecN N), (unitAxis N : VecN N)⟫_ℝ| ≤ 1 := by
      calc |⟪(x : VecN N), (unitAxis N : VecN N)⟫_ℝ|
          ≤ ‖(x : VecN N)‖ * ‖(unitAxis N : VecN N)‖ := abs_real_inner_le_norm _ _
        _ = 1 * 1 := by rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere (unitAxis N)]
        _ = 1 := mul_one 1
    calc t * ⟪(x : VecN N), (unitAxis N : VecN N)⟫_ℝ
        ≤ |t * ⟪(x : VecN N), (unitAxis N : VecN N)⟫_ℝ| := le_abs_self _
      _ = |t| * |⟪(x : VecN N), (unitAxis N : VecN N)⟫_ℝ| := abs_mul _ _
      _ ≤ (|t₀| + 1) * 1 :=
          mul_le_mul ht_le hinner_le (abs_nonneg _) (by positivity)
      _ = |t₀| + 1 := mul_one _
  have hfun : freeEnergyPotential N β = fun r : ℝ ↦
      r ^ 2 / 2 - Real.log (radialVmfPartition N (Real.sqrt β * r)) := by
    funext r
    exact freeEnergyPotential_def N β r
  rw [hfun]
  exact ((continuous_pow 2).div_const 2).sub
    ((hrad_cont.comp (continuous_const.mul continuous_id)).log fun r ↦ (vmfPartition_pos N _).ne')

/-- One-dimensional Laplace ratio bound on $(0, \infty)$ for the radial free-energy density
$r^{N-1} \exp(-n (\Phi_\beta(r) - \Phi_\beta(r_0)))$. -/
private lemma laplace_ratio_bound {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    let _ : NeZero N := ⟨by omega⟩
    let r₀ := spontaneousMag hN hβ / Real.sqrt β
    let Δ : ℝ → ℝ := fun r ↦ freeEnergyPotential N β r - freeEnergyPotential N β r₀
    ∃ C_lap : ℝ, 0 < C_lap ∧ ∀ (n : ℕ) [NeZero n],
      (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * (r - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ r))) /
        (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r))) ≤
        C_lap / (n : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  have hsqβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  set r₀ := spontaneousMag hN hβ / Real.sqrt β
  have hr₀ : 0 < r₀ := div_pos (spontaneousMag_pos hN hβ) hsqβ
  let Δ : ℝ → ℝ := fun r ↦ freeEnergyPotential N β r - freeEnergyPotential N β r₀
  obtain ⟨κ, hκ, hlow, hup⟩ := freeEnergyPotential_quad_bounds hN hβ
  have hsqκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  -- Finite Gaussian moment constant
  -- `M_num := ∫ t : ℝ, (1 + |t| / √κ) ^ (N - 1) * t ^ 2 * exp (-t ^ 2)`.
  let ψ : ℝ → ℝ := fun t ↦ (1 + |t| / Real.sqrt κ) ^ (N - 1) * t ^ 2 * Real.exp (-t ^ 2)
  have hψ_cont : Continuous ψ :=
    (((continuous_const.add (continuous_abs.div_const _)).pow (N - 1)).mul (continuous_pow 2)).mul
      (Real.continuous_exp.comp (continuous_pow 2).neg)
  have hψ_int : Integrable ψ := by
    let v_half : NNReal := ⟨(2 : ℝ)⁻¹, by norm_num⟩
    have hv_half : v_half ≠ 0 := by
      rw [ne_eq, ← NNReal.coe_eq_zero]
      exact inv_ne_zero (by norm_num)
    let γ₁ : Measure ℝ := gaussianReal 0 v_half
    have hγ₁ : γ₁ = volume.withDensity (fun t : ℝ ↦
        ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2))) := by
      dsimp only [γ₁]
      rw [gaussianReal_of_var_ne_zero 0 hv_half, gaussianPDF_def]
      refine withDensity_congr_ae (Eventually.of_forall fun t ↦ congrArg ENNReal.ofReal ?_)
      have hv_coe : (v_half : ℝ) = (2 : ℝ)⁻¹ := rfl
      rw [gaussianPDFReal_def]
      dsimp only
      rw [sub_zero, hv_coe]
      have h2π : 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi := by ring
      rw [h2π]
      congr 2
      ring
    have hid : MemLp (id : ℝ → ℝ) ((N + 1 : ℕ) : ℝ≥0∞) γ₁ := by
      simpa using memLp_id_gaussianReal (μ := 0) (v := v_half) (N + 1 : NNReal)
    have hbase : Integrable (fun t : ℝ ↦ |t| ^ (N + 1)) γ₁ := by
      have h := hid.integrable_norm_rpow (Nat.cast_ne_zero.mpr (by omega)) ENNReal.coe_ne_top
      convert h using 2 with t
      rw [id_eq, Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast]
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) γ₁ := integrable_const 1
    have hint_γ₁ : Integrable (fun t : ℝ ↦ (1 + |t| / Real.sqrt κ) ^ (N - 1) * t ^ 2) γ₁ := by
      refine ((h1.add hbase).const_mul ((2 * (1 + (Real.sqrt κ)⁻¹)) ^ (N - 1))).mono'
        (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by positivity), abs_pow]
      have h1t : 1 + |t| / Real.sqrt κ ≤ (1 + (Real.sqrt κ)⁻¹) * (1 + |t|) := by
        rw [div_eq_mul_inv]; nlinarith [abs_nonneg t, inv_nonneg.mpr hsqκ.le]
      have hpow1 : (1 + |t| / Real.sqrt κ) ^ (N - 1) ≤
          (1 + (Real.sqrt κ)⁻¹) ^ (N - 1) * (1 + |t|) ^ (N - 1) := by
        calc (1 + |t| / Real.sqrt κ) ^ (N - 1)
            ≤ ((1 + (Real.sqrt κ)⁻¹) * (1 + |t|)) ^ (N - 1) :=
              pow_le_pow_left₀ (by positivity) h1t _
          _ = (1 + (Real.sqrt κ)⁻¹) ^ (N - 1) * (1 + |t|) ^ (N - 1) := mul_pow _ _ _
      have hpow2 : (1 + |t|) ^ (N - 1) * |t| ^ 2 ≤ 2 ^ (N - 1) * (1 + |t| ^ (N + 1)) := by
        rcases le_or_gt |t| 1 with ht1 | ht1
        · have ha : (1 + |t|) ^ (N - 1) ≤ 2 ^ (N - 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
          have hb : |t| ^ 2 ≤ 1 + |t| ^ (N + 1) := by
            have : |t| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht1 2
            nlinarith [pow_nonneg (abs_nonneg t) (N + 1)]
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |t|) (N - 1)]
        · have ha : (1 + |t|) ^ (N - 1) ≤ (2 * |t|) ^ (N - 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
          rw [mul_pow] at ha
          have hexp : N - 1 + 2 = N + 1 := by omega
          have hb : |t| ^ (N - 1) * |t| ^ 2 = |t| ^ (N + 1) := by
            rw [← pow_add, hexp]
          have h2pow : (1 : ℝ) ≤ 2 ^ (N - 1) := one_le_pow₀ (by norm_num)
          nlinarith [pow_nonneg (abs_nonneg t) (N - 1), pow_nonneg (abs_nonneg t) 2]
      calc (1 + |t| / Real.sqrt κ) ^ (N - 1) * |t| ^ 2
          ≤ ((1 + (Real.sqrt κ)⁻¹) ^ (N - 1) * (1 + |t|) ^ (N - 1)) * |t| ^ 2 :=
            mul_le_mul_of_nonneg_right hpow1 (sq_nonneg _)
        _ = (1 + (Real.sqrt κ)⁻¹) ^ (N - 1) * ((1 + |t|) ^ (N - 1) * |t| ^ 2) := by ring
        _ ≤ (1 + (Real.sqrt κ)⁻¹) ^ (N - 1) * (2 ^ (N - 1) * (1 + |t| ^ (N + 1))) :=
            mul_le_mul_of_nonneg_left hpow2 (by positivity)
        _ = (2 * (1 + (Real.sqrt κ)⁻¹)) ^ (N - 1) * (1 + |t| ^ (N + 1)) := by
            rw [mul_pow]; ring
    rw [hγ₁, integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      at hint_γ₁
    have hc : (0 : ℝ) < (Real.sqrt Real.pi)⁻¹ := by positivity
    exact (hint_γ₁.const_mul (Real.sqrt Real.pi)).congr (Eventually.of_forall fun t ↦ by
      dsimp only [ψ]
      rw [ENNReal.toReal_ofReal (by positivity)]
      field_simp [hc.ne'])
  set M_num : ℝ := ∫ t : ℝ, ψ t
  have hM_pos : 0 < M_num := by
    refine integral_pos_of_integrable_nonneg_ne_zero hψ_cont hψ_int
      (fun t ↦ by dsimp only [ψ]; positivity) (x := 1) ?_
    dsimp only [ψ]; positivity
  let C_lap : ℝ :=
    ((r₀ + 1) ^ (N - 1) * (Real.sqrt κ)⁻¹ ^ 3 * M_num) / (r₀ ^ (N - 1) * Real.exp (-1 / 2))
  refine ⟨C_lap, by dsimp only [C_lap]; positivity, ?_⟩
  intro n _
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqnκ : 0 < Real.sqrt ((n : ℝ) * κ) := Real.sqrt_pos.mpr (mul_pos hn_pos hκ)
  -- Numerator upper bound on `(0, ∞)`.
  let g_dom : ℝ → ℝ := fun r ↦
    (r₀ + 1) ^ (N - 1) * (1 + |r - r₀|) ^ (N - 1) * (r - r₀) ^ 2 *
      Real.exp (-((n : ℝ) * κ) * (r - r₀) ^ 2)
  have hg_dom_int : Integrable g_dom := by
    have h1 : Integrable (fun u : ℝ ↦
        (r₀ + 1) ^ (N - 1) * (1 + |u|) ^ (N - 1) * u ^ 2 * Real.exp (-((n : ℝ) * κ) * u ^ 2)) := by
      have hscale : (fun u : ℝ ↦
          (r₀ + 1) ^ (N - 1) * (1 + |u|) ^ (N - 1) * u ^ 2 * Real.exp (-((n : ℝ) * κ) * u ^ 2)) =
          fun u : ℝ ↦ ((r₀ + 1) ^ (N - 1) * (Real.sqrt ((n : ℝ) * κ))⁻¹ ^ 2) *
            ((1 + |Real.sqrt ((n : ℝ) * κ) * u| / Real.sqrt ((n : ℝ) * κ)) ^ (N - 1) *
              (Real.sqrt ((n : ℝ) * κ) * u) ^ 2 *
              Real.exp (-(Real.sqrt ((n : ℝ) * κ) * u) ^ 2)) := by
        funext u
        have hmul_abs : |Real.sqrt ((n : ℝ) * κ) * u| / Real.sqrt ((n : ℝ) * κ) = |u| := by
          rw [abs_mul, abs_of_pos hsqnκ, mul_div_cancel_left₀ _ hsqnκ.ne']
        have hsq_u : (Real.sqrt ((n : ℝ) * κ) * u) ^ 2 = ((n : ℝ) * κ) * u ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hκ.le)]
        have hsq_c : Real.sqrt ((n : ℝ) * κ) ^ 2 = (n : ℝ) * κ :=
          Real.sq_sqrt (mul_nonneg hn_pos.le hκ.le)
        rw [hmul_abs, hsq_u]
        field_simp [hsqnκ.ne']
        nlinarith [hsq_c]
      have hψ_n : Integrable (fun t : ℝ ↦
          (1 + |t| / Real.sqrt ((n : ℝ) * κ)) ^ (N - 1) * t ^ 2 * Real.exp (-t ^ 2)) := by
        refine hψ_int.mono' (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        dsimp only [ψ]
        have hsq_le : Real.sqrt κ ≤ Real.sqrt ((n : ℝ) * κ) :=
          Real.sqrt_le_sqrt (le_mul_of_one_le_left hκ.le hn_ge1)
        gcongr
      rw [hscale]
      exact (hψ_n.comp_mul_left' hsqnκ.ne').const_mul _
    have htrans := h1.comp_add_right (-r₀)
    exact htrans.congr (Eventually.of_forall fun r ↦ by
      dsimp only [g_dom, Function.comp_apply]
      rw [sub_eq_add_neg])
  have hnum_intOn : IntegrableOn
      (fun r : ℝ ↦ r ^ (N - 1) * (r - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ r))) (Ioi (0 : ℝ)) := by
    have hmeas : AEStronglyMeasurable
        (fun r : ℝ ↦ r ^ (N - 1) * (r - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ r)))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hc := continuous_freeEnergyPotential N β
      dsimp only [Δ]
      exact (((continuous_pow (N - 1)).mul ((continuous_id.sub continuous_const).pow 2)).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (hc.sub continuous_const)).neg)).aestronglyMeasurable
    refine hg_dom_int.integrableOn.mono' hmeas
      (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦ ?_)
    have hr_nonneg : 0 ≤ r := le_of_lt hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [g_dom]
    have hr_bound : r ≤ (r₀ + 1) * (1 + |r - r₀|) := by
      have htri : r ≤ r₀ + |r - r₀| := by
        have : r - r₀ ≤ |r - r₀| := le_abs_self _
        linarith
      nlinarith [abs_nonneg (r - r₀)]
    have hr_pow : r ^ (N - 1) ≤ (r₀ + 1) ^ (N - 1) * (1 + |r - r₀|) ^ (N - 1) := by
      calc r ^ (N - 1) ≤ ((r₀ + 1) * (1 + |r - r₀|)) ^ (N - 1) :=
            pow_le_pow_left₀ hr_nonneg hr_bound _
        _ = (r₀ + 1) ^ (N - 1) * (1 + |r - r₀|) ^ (N - 1) := mul_pow _ _ _
    have hexp_le : Real.exp (-((n : ℝ) * Δ r)) ≤ Real.exp (-((n : ℝ) * κ) * (r - r₀) ^ 2) := by
      rw [Real.exp_le_exp]
      have h1 := hlow r hr_nonneg
      nlinarith
    gcongr
  have hnum_le : (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * (r - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ r))) ≤
      ((r₀ + 1) ^ (N - 1) * (Real.sqrt κ)⁻¹ ^ 3 * M_num) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    calc (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * (r - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ r)))
        ≤ ∫ r in Ioi (0 : ℝ), g_dom r := by
          refine setIntegral_mono_on hnum_intOn hg_dom_int.integrableOn measurableSet_Ioi
            fun r hr ↦ ?_
          dsimp only [g_dom]
          have hr_nonneg : 0 ≤ r := le_of_lt hr
          have hr_bound : r ≤ (r₀ + 1) * (1 + |r - r₀|) := by
            have htri : r ≤ r₀ + |r - r₀| := by
              have : r - r₀ ≤ |r - r₀| := le_abs_self _
              linarith
            nlinarith [abs_nonneg (r - r₀)]
          have hr_pow : r ^ (N - 1) ≤ (r₀ + 1) ^ (N - 1) * (1 + |r - r₀|) ^ (N - 1) := by
            calc r ^ (N - 1) ≤ ((r₀ + 1) * (1 + |r - r₀|)) ^ (N - 1) :=
                  pow_le_pow_left₀ hr_nonneg hr_bound _
              _ = (r₀ + 1) ^ (N - 1) * (1 + |r - r₀|) ^ (N - 1) := mul_pow _ _ _
          have hexp_le : Real.exp (-((n : ℝ) * Δ r)) ≤
              Real.exp (-((n : ℝ) * κ) * (r - r₀) ^ 2) := by
            rw [Real.exp_le_exp]
            have h1 := hlow r hr_nonneg
            nlinarith
          gcongr
      _ ≤ ∫ r : ℝ, g_dom r :=
          setIntegral_le_integral hg_dom_int
            (Eventually.of_forall fun r ↦ by dsimp only [g_dom]; positivity)
      _ = ∫ u : ℝ, (r₀ + 1) ^ (N - 1) * (1 + |u|) ^ (N - 1) * u ^ 2 *
            Real.exp (-((n : ℝ) * κ) * u ^ 2) := by
          rw [← integral_add_right_eq_self g_dom r₀]
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only [g_dom]
          rw [add_sub_cancel_right]
      _ ≤ ((r₀ + 1) ^ (N - 1) * (Real.sqrt κ)⁻¹ ^ 3 * M_num) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          let f_scaled : ℝ → ℝ := fun t ↦
            (r₀ + 1) ^ (N - 1) * (1 + |t| / Real.sqrt ((n : ℝ) * κ)) ^ (N - 1) *
              (t / Real.sqrt ((n : ℝ) * κ)) ^ 2 * Real.exp (-t ^ 2)
          have hcomp : (fun u : ℝ ↦ (r₀ + 1) ^ (N - 1) * (1 + |u|) ^ (N - 1) * u ^ 2 *
              Real.exp (-((n : ℝ) * κ) * u ^ 2)) =
              fun u : ℝ ↦ f_scaled (Real.sqrt ((n : ℝ) * κ) * u) := by
            funext u
            dsimp only [f_scaled]
            have hmul_abs : |Real.sqrt ((n : ℝ) * κ) * u| / Real.sqrt ((n : ℝ) * κ) = |u| := by
              rw [abs_mul, abs_of_pos hsqnκ, mul_div_cancel_left₀ _ hsqnκ.ne']
            have hdiv_u : (Real.sqrt ((n : ℝ) * κ) * u) / Real.sqrt ((n : ℝ) * κ) = u :=
              mul_div_cancel_left₀ _ hsqnκ.ne'
            have hsq_u : (Real.sqrt ((n : ℝ) * κ) * u) ^ 2 = ((n : ℝ) * κ) * u ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hκ.le)]
            rw [hmul_abs, hdiv_u, hsq_u, neg_mul]
          rw [hcomp, Measure.integral_comp_mul_left f_scaled (Real.sqrt ((n : ℝ) * κ)),
            abs_of_nonneg (inv_nonneg.mpr hsqnκ.le), smul_eq_mul]
          have hle_ψ : ∀ t : ℝ, f_scaled t ≤
              ((r₀ + 1) ^ (N - 1) * (Real.sqrt ((n : ℝ) * κ))⁻¹ ^ 2) * ψ t := by
            intro t
            dsimp only [f_scaled, ψ]
            have hsq_le : Real.sqrt κ ≤ Real.sqrt ((n : ℝ) * κ) :=
              Real.sqrt_le_sqrt (le_mul_of_one_le_left hκ.le hn_ge1)
            have hdiv1 : |t| / Real.sqrt ((n : ℝ) * κ) ≤ |t| / Real.sqrt κ :=
              div_le_div_of_nonneg_left (abs_nonneg t) hsqκ hsq_le
            have hpow1 : (1 + |t| / Real.sqrt ((n : ℝ) * κ)) ^ (N - 1) ≤
                (1 + |t| / Real.sqrt κ) ^ (N - 1) :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
            have hsq_t : (t / Real.sqrt ((n : ℝ) * κ)) ^ 2 =
                (Real.sqrt ((n : ℝ) * κ))⁻¹ ^ 2 * t ^ 2 := by ring
            rw [hsq_t]
            calc (r₀ + 1) ^ (N - 1) * (1 + |t| / Real.sqrt ((n : ℝ) * κ)) ^ (N - 1) *
                  ((Real.sqrt ((n : ℝ) * κ))⁻¹ ^ 2 * t ^ 2) * Real.exp (-t ^ 2)
                ≤ (r₀ + 1) ^ (N - 1) * (1 + |t| / Real.sqrt κ) ^ (N - 1) *
                  ((Real.sqrt ((n : ℝ) * κ))⁻¹ ^ 2 * t ^ 2) * Real.exp (-t ^ 2) := by
                  gcongr
              _ = ((r₀ + 1) ^ (N - 1) * (Real.sqrt ((n : ℝ) * κ))⁻¹ ^ 2) *
                  ((1 + |t| / Real.sqrt κ) ^ (N - 1) * t ^ 2 * Real.exp (-t ^ 2)) := by ring
          have hint_f : Integrable f_scaled := by
            have hcomp_int : Integrable (fun u : ℝ ↦ f_scaled (Real.sqrt ((n : ℝ) * κ) * u)) := by
              rw [← hcomp]
              have htrans := hg_dom_int.comp_add_right r₀
              exact htrans.congr (Eventually.of_forall fun u ↦ by
                dsimp only [g_dom, Function.comp_apply]
                rw [add_sub_cancel_right])
            exact (integrable_comp_mul_left_iff f_scaled hsqnκ.ne').mp hcomp_int
          have hint_bound : (∫ t : ℝ, f_scaled t) ≤
              ((r₀ + 1) ^ (N - 1) * (Real.sqrt ((n : ℝ) * κ))⁻¹ ^ 2) * M_num := by
            calc (∫ t : ℝ, f_scaled t)
                ≤ ∫ t : ℝ, ((r₀ + 1) ^ (N - 1) * (Real.sqrt ((n : ℝ) * κ))⁻¹ ^ 2) * ψ t :=
                  integral_mono hint_f (hψ_int.const_mul _) hle_ψ
              _ = ((r₀ + 1) ^ (N - 1) * (Real.sqrt ((n : ℝ) * κ))⁻¹ ^ 2) * M_num :=
                  integral_const_mul _ _
          have hsq_split : Real.sqrt ((n : ℝ) * κ) = Real.sqrt (n : ℝ) * Real.sqrt κ :=
            Real.sqrt_mul hn_pos.le κ
          calc (Real.sqrt ((n : ℝ) * κ))⁻¹ * ∫ t : ℝ, f_scaled t
              ≤ (Real.sqrt ((n : ℝ) * κ))⁻¹ *
                  (((r₀ + 1) ^ (N - 1) * (Real.sqrt ((n : ℝ) * κ))⁻¹ ^ 2) * M_num) :=
                mul_le_mul_of_nonneg_left hint_bound (by positivity)
            _ = ((r₀ + 1) ^ (N - 1) * (Real.sqrt κ)⁻¹ ^ 3 * M_num) /
                  ((n : ℝ) * Real.sqrt (n : ℝ)) := by
                rw [hsq_split]
                have hsqn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
                field_simp [hsqn.ne', hsqκ.ne']
                nlinarith [hsqn_sq]
  -- Denominator lower bound on `[r₀, r₀ + (√n)⁻¹] ⊆ (0, ∞)`.
  have hden_int : IntegrableOn (fun r : ℝ ↦ r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r)))
      (Ioi (0 : ℝ)) := by
    have hdom2 : Integrable (fun r : ℝ ↦
        (r₀ + 1) ^ (N - 1) * (1 + |r - r₀|) ^ (N - 1) *
          Real.exp (-((n : ℝ) * κ) * (r - r₀) ^ 2)) := by
      let v_n : NNReal := ⟨(2 * ((n : ℝ) * κ))⁻¹, by positivity⟩
      have hv_n : v_n ≠ 0 := by
        rw [ne_eq, ← NNReal.coe_eq_zero]
        exact inv_ne_zero (by positivity)
      let γ_n : Measure ℝ := gaussianReal r₀ v_n
      have hid_n : MemLp (fun r : ℝ ↦ r - r₀) ((N - 1 : ℕ) : ℝ≥0∞) γ_n :=
        (memLp_id_gaussianReal (μ := r₀) (v := v_n) ((N - 1 : ℕ) : NNReal)).sub (memLp_const r₀)
      have hbase_n : Integrable (fun r : ℝ ↦ |r - r₀| ^ (N - 1)) γ_n := by
        rcases eq_or_ne (N - 1) 0 with h0 | hne
        · simp [h0]
        · have h := hid_n.integrable_norm_rpow (Nat.cast_ne_zero.mpr hne) ENNReal.coe_ne_top
          convert h using 2 with r
          rw [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast]
      have hint_γn : Integrable (fun r : ℝ ↦
          (r₀ + 1) ^ (N - 1) * (1 + |r - r₀|) ^ (N - 1)) γ_n := by
        refine (((integrable_const (1 : ℝ)).add hbase_n).const_mul
          ((r₀ + 1) ^ (N - 1) * 2 ^ (N - 1))).mono' (by fun_prop) (Eventually.of_forall fun r ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h12 : (1 + |r - r₀|) ^ (N - 1) ≤ 2 ^ (N - 1) * (1 + |r - r₀| ^ (N - 1)) := by
          rcases le_or_gt |r - r₀| 1 with hr1 | hr1
          · have ha : (1 + |r - r₀|) ^ (N - 1) ≤ 2 ^ (N - 1) :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
            nlinarith [pow_nonneg (abs_nonneg (r - r₀)) (N - 1),
              one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N - 1)]
          · have ha : (1 + |r - r₀|) ^ (N - 1) ≤ (2 * |r - r₀|) ^ (N - 1) :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
            rw [mul_pow] at ha
            nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N - 1)]
        calc (r₀ + 1) ^ (N - 1) * (1 + |r - r₀|) ^ (N - 1)
            ≤ (r₀ + 1) ^ (N - 1) * (2 ^ (N - 1) * (1 + |r - r₀| ^ (N - 1))) :=
              mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = (r₀ + 1) ^ (N - 1) * 2 ^ (N - 1) * (1 + |r - r₀| ^ (N - 1)) := by ring
      dsimp only [γ_n] at hint_γn
      rw [gaussianReal_of_var_ne_zero r₀ hv_n, gaussianPDF_def,
        integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        at hint_γn
      have hv_coe : (v_n : ℝ) = (2 * ((n : ℝ) * κ))⁻¹ := rfl
      let c_norm := Real.sqrt (2 * Real.pi * (v_n : ℝ))
      have hc_pos : 0 < c_norm := by
        dsimp only [c_norm]
        rw [hv_coe]
        positivity
      exact (hint_γn.const_mul c_norm).congr (Eventually.of_forall fun r ↦ by
        dsimp only [c_norm]
        rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
        dsimp only
        have hexp : -(r - r₀) ^ 2 / (2 * (v_n : ℝ)) = -((n : ℝ) * κ) * (r - r₀) ^ 2 := by
          rw [hv_coe]
          field_simp [hn_pos.ne', hκ.ne']
        rw [hexp]
        field_simp [hc_pos.ne'])
    have hmeas2 : AEStronglyMeasurable
        (fun r : ℝ ↦ r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r)))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hc := continuous_freeEnergyPotential N β
      dsimp only [Δ]
      exact ((continuous_pow (N - 1)).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (hc.sub continuous_const)).neg)).aestronglyMeasurable
    refine hdom2.integrableOn.mono' hmeas2
      (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦ ?_)
    have hr_nonneg : 0 ≤ r := le_of_lt hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hr_bound : r ≤ (r₀ + 1) * (1 + |r - r₀|) := by
      have : r - r₀ ≤ |r - r₀| := le_abs_self _
      nlinarith [abs_nonneg (r - r₀)]
    have hr_pow : r ^ (N - 1) ≤ (r₀ + 1) ^ (N - 1) * (1 + |r - r₀|) ^ (N - 1) := by
      calc r ^ (N - 1) ≤ ((r₀ + 1) * (1 + |r - r₀|)) ^ (N - 1) :=
            pow_le_pow_left₀ hr_nonneg hr_bound _
        _ = (r₀ + 1) ^ (N - 1) * (1 + |r - r₀|) ^ (N - 1) := mul_pow _ _ _
    have hexp_le : Real.exp (-((n : ℝ) * Δ r)) ≤ Real.exp (-((n : ℝ) * κ) * (r - r₀) ^ 2) := by
      rw [Real.exp_le_exp]
      have h1 := hlow r hr_nonneg
      nlinarith
    gcongr
  have hden_ge : (r₀ ^ (N - 1) * Real.exp (-1 / 2)) / Real.sqrt (n : ℝ) ≤
      ∫ r in Ioi (0 : ℝ), r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r)) := by
    have hstep_le : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hn_ge1)
    have hsub : Icc r₀ (r₀ + (Real.sqrt (n : ℝ))⁻¹) ⊆ Ioi (0 : ℝ) := fun r hr ↦
      hr₀.trans_le hr.1
    calc (r₀ ^ (N - 1) * Real.exp (-1 / 2)) / Real.sqrt (n : ℝ)
        = ∫ _ in Icc r₀ (r₀ + (Real.sqrt (n : ℝ))⁻¹), r₀ ^ (N - 1) * Real.exp (-1 / 2) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul, div_eq_mul_inv, mul_comm]
      _ ≤ ∫ r in Icc r₀ (r₀ + (Real.sqrt (n : ℝ))⁻¹),
            r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r)) := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            (hden_int.mono_set hsub) measurableSet_Icc fun r hr ↦ ?_
          have hr_nn : 0 ≤ r := hr₀.le.trans hr.1
          have hr_pow : r₀ ^ (N - 1) ≤ r ^ (N - 1) := pow_le_pow_left₀ hr₀.le hr.1 _
          have hr_mem : r ∈ Icc r₀ (r₀ + 1) := ⟨hr.1, by linarith [hr.2]⟩
          have hΔ_le : Δ r ≤ (1 / 2) * (r - r₀) ^ 2 := hup r hr_mem
          have hdiff_sq : (r - r₀) ^ 2 ≤ (n : ℝ)⁻¹ := by
            have h1 : 0 ≤ r - r₀ := sub_nonneg.mpr hr.1
            have h2 : r - r₀ ≤ (Real.sqrt (n : ℝ))⁻¹ := by linarith [hr.2]
            calc (r - r₀) ^ 2 ≤ ((Real.sqrt (n : ℝ))⁻¹) ^ 2 := pow_le_pow_left₀ h1 h2 2
              _ = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn_pos.le]
          have hexp_ge : Real.exp (-1 / 2) ≤ Real.exp (-((n : ℝ) * Δ r)) := by
            rw [Real.exp_le_exp]
            have hmul : (n : ℝ) * Δ r ≤ 1 / 2 := by
              calc (n : ℝ) * Δ r ≤ (n : ℝ) * ((1 / 2) * (r - r₀) ^ 2) :=
                    mul_le_mul_of_nonneg_left hΔ_le hn_pos.le
                _ ≤ (n : ℝ) * ((1 / 2) * (n : ℝ)⁻¹) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_sq (by norm_num))
                      hn_pos.le
                _ = 1 / 2 := by field_simp [hn_pos.ne']
            linarith
          gcongr
      _ ≤ ∫ r in Ioi (0 : ℝ), r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r)) :=
          setIntegral_mono_set hden_int
            (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦ by
              have := le_of_lt hr; positivity)
            (Eventually.of_forall hsub)
  have hden_pos : 0 < ∫ r in Ioi (0 : ℝ), r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r)) :=
    lt_of_lt_of_le (div_pos (mul_pos (pow_pos hr₀ _) (Real.exp_pos _)) hsqn) hden_ge
  calc (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * (r - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ r))) /
        (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r)))
      ≤ (((r₀ + 1) ^ (N - 1) * (Real.sqrt κ)⁻¹ ^ 3 * M_num) / ((n : ℝ) * Real.sqrt (n : ℝ))) /
          ((r₀ ^ (N - 1) * Real.exp (-1 / 2)) / Real.sqrt (n : ℝ)) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = C_lap / (n : ℝ) := by
        dsimp only [C_lap]
        field_simp [hn_pos.ne', hsqn.ne', hr₀.ne']

private lemma integrable_finset_sum_pi {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_norm_sq_stdGaussian (N : ℕ) :
    Integrable (fun z : VecN N ↦ ‖z‖ ^ 2) (stdGaussian (VecN N)) := by
  let γ₁ : Measure ℝ := gaussianReal 0 1
  have hpi : stdGaussian (VecN N) =
      (Measure.pi fun _ : Fin N ↦ γ₁).map (WithLp.toLp 2) :=
    (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin N)).symm
  have htoLp : (WithLp.toLp 2 : (Fin N → ℝ) → VecN N) = (EuclideanSpace.equiv (Fin N) ℝ).symm := rfl
  let e : (Fin N → ℝ) ≃ᵐ VecN N :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toHomeomorph.toMeasurableEquiv
  have he : (WithLp.toLp 2 : (Fin N → ℝ) → VecN N) = e := rfl
  rw [hpi, he, e.measurableEmbedding.integrable_map_iff]
  have hcongr : ((fun z : VecN N ↦ ‖z‖ ^ 2) ∘ e) =
      fun x : Fin N → ℝ ↦ ∑ i : Fin N, x i ^ 2 := by
    funext x
    simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hcongr]
  refine integrable_finset_sum_pi _ fun i _ ↦ ?_
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ γ₁) i
  have hsq_meas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ 2)
      ((Measure.pi fun _ : Fin N ↦ γ₁).map (Function.eval i)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).aestronglyMeasurable
  refine (integrable_map_measure hsq_meas (measurable_pi_apply i).aemeasurable).mp ?_
  rw [hmp.map_eq]
  simpa [γ₁] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq

/-- **Mean-square concentration of the empirical magnetization** (Lemma A.1, ):
for $N \ge 2$ and $\beta > N$, there exists $C > 0$ depending only on $N$ and $\beta$ such that
for all $n \ge 1$,
$$\mathbb{E}_{P_{n,\beta}}\left[\left(\frac{\beta \|S_n(\sigma)\|}{n} - b\right)^2\right]
  \le \frac{C}{n}.$$ -/
theorem expectation_sq_sub_spontaneousMag_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : (N : ℝ) < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      ∫ σ : SpinConfig N n,
        (β * ‖totalSpin σ‖ / (n : ℝ) - spontaneousMag hN hβ) ^ 2 ∂gibbsMeasure N n β ≤
        C / (n : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < N).trans hβ
  have hsqβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  set b := spontaneousMag hN hβ
  set r₀ := b / Real.sqrt β
  have hr₀ : 0 < r₀ := div_pos (spontaneousMag_pos hN hβ) hsqβ
  have hsq_r₀ : Real.sqrt β * r₀ = b := mul_div_cancel₀ b hsqβ.ne'
  obtain ⟨C_lap, hC_lap, hlap⟩ := laplace_ratio_bound hN hβ
  refine ⟨2 * β * (N : ℝ) + 2 * β * C_lap, by positivity, ?_⟩
  intro n _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let γ := stdGaussian (VecN N)
  -- Step 1: Pointwise bound `(β ‖S‖ / n - b)² ≤ (2β / n) ‖z‖² + 2β (‖(√n)⁻¹ z + (√β/n) S‖ - r₀)²`.
  have hpt : ∀ (σ : SpinConfig N n) (z : VecN N),
      (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2 ≤
        (2 * β / (n : ℝ)) * ‖z‖ ^ 2 +
          2 * β *
            (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 := by
    intro σ z
    let y : VecN N := (Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ
    have hdiff_norm : |Real.sqrt β * ‖totalSpin σ‖ / (n : ℝ) - ‖y‖| ≤
        (Real.sqrt (n : ℝ))⁻¹ * ‖z‖ := by
      have hm_norm : ‖(Real.sqrt β / (n : ℝ)) • totalSpin σ‖ =
          Real.sqrt β * ‖totalSpin σ‖ / (n : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        ring
      rw [← hm_norm]
      calc |‖(Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - ‖y‖|
          ≤ ‖(Real.sqrt β / (n : ℝ)) • totalSpin σ - y‖ := abs_norm_sub_norm_le _ _
        _ = ‖-((Real.sqrt (n : ℝ))⁻¹ • z)‖ := by dsimp only [y]; congr 1; abel
        _ = (Real.sqrt (n : ℝ))⁻¹ * ‖z‖ := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hdiff_sq : (Real.sqrt β * ‖totalSpin σ‖ / (n : ℝ) - ‖y‖) ^ 2 ≤
        ‖z‖ ^ 2 / (n : ℝ) := by
      calc (Real.sqrt β * ‖totalSpin σ‖ / (n : ℝ) - ‖y‖) ^ 2
          = |Real.sqrt β * ‖totalSpin σ‖ / (n : ℝ) - ‖y‖| ^ 2 := (sq_abs _).symm
        _ ≤ ((Real.sqrt (n : ℝ))⁻¹ * ‖z‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hdiff_norm 2
        _ = ‖z‖ ^ 2 / (n : ℝ) := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
            ring
    have hfac : β * ‖totalSpin σ‖ / (n : ℝ) - b =
        Real.sqrt β * (Real.sqrt β * ‖totalSpin σ‖ / (n : ℝ) - r₀) := by
      have hsqβ_mul : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ_pos.le
      rw [← hsq_r₀]
      calc β * ‖totalSpin σ‖ / (n : ℝ) - Real.sqrt β * r₀
          = (Real.sqrt β * Real.sqrt β) * ‖totalSpin σ‖ / (n : ℝ) - Real.sqrt β * r₀ := by
            rw [hsqβ_mul]
        _ = Real.sqrt β * (Real.sqrt β * ‖totalSpin σ‖ / (n : ℝ) - r₀) := by ring
    rw [hfac, mul_pow, Real.sq_sqrt hβ_pos.le]
    have hquad2 : (Real.sqrt β * ‖totalSpin σ‖ / (n : ℝ) - r₀) ^ 2 ≤
        2 * (Real.sqrt β * ‖totalSpin σ‖ / (n : ℝ) - ‖y‖) ^ 2 + 2 * (‖y‖ - r₀) ^ 2 := by
      nlinarith [sq_nonneg ((Real.sqrt β * ‖totalSpin σ‖ / (n : ℝ) - ‖y‖) - (‖y‖ - r₀))]
    calc β * (Real.sqrt β * ‖totalSpin σ‖ / (n : ℝ) - r₀) ^ 2
        ≤ β * (2 * (Real.sqrt β * ‖totalSpin σ‖ / (n : ℝ) - ‖y‖) ^ 2 + 2 * (‖y‖ - r₀) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad2 hβ_pos.le
      _ ≤ β * (2 * (‖z‖ ^ 2 / (n : ℝ)) + 2 * (‖y‖ - r₀) ^ 2) := by
          gcongr
      _ = (2 * β / (n : ℝ)) * ‖z‖ ^ 2 + 2 * β * (‖y‖ - r₀) ^ 2 := by ring
  -- Step 2: Integrate over `z ~ γ` for each `σ`, then over `σ ~ gibbsMeasure N n β`.
  have hz_int : ∀ σ : SpinConfig N n,
      (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2 ≤
        (2 * β * (N : ℝ)) / (n : ℝ) +
          2 * β * ∫ z : VecN N,
            (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 ∂γ := by
    intro σ
    have hi_z1 : Integrable (fun z : VecN N ↦ (2 * β / (n : ℝ)) * ‖z‖ ^ 2) γ :=
      (integrable_norm_sq_stdGaussian N).const_mul _
    have hi_z2 : Integrable (fun z : VecN N ↦
        2 * β *
          (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2) γ := by
      have h1 : Integrable (fun z : VecN N ↦ ‖z‖ ^ 2) γ := integrable_norm_sq_stdGaussian N
      refine ((h1.add (integrable_const (1 : ℝ))).const_mul
        (4 * β * ((Real.sqrt (n : ℝ))⁻¹ ^ 2 + (Real.sqrt β + r₀) ^ 2))).mono'
        (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hm_norm : ‖(Real.sqrt β / (n : ℝ)) • totalSpin σ‖ ≤ Real.sqrt β := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (Real.sqrt β / (n : ℝ)) * ‖totalSpin σ‖
            ≤ (Real.sqrt β / (n : ℝ)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left (norm_totalSpin_le σ) (by positivity)
          _ = Real.sqrt β := div_mul_cancel₀ _ hn_pos.ne'
      have hy_norm : ‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ ≤
          (Real.sqrt (n : ℝ))⁻¹ * ‖z‖ + Real.sqrt β := by
        calc ‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖
            ≤ ‖(Real.sqrt (n : ℝ))⁻¹ • z‖ + ‖(Real.sqrt β / (n : ℝ)) • totalSpin σ‖ :=
              norm_add_le _ _
          _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ‖z‖ + Real.sqrt β := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
              linarith
      have hdiff_abs : |‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀| ≤
          (Real.sqrt (n : ℝ))⁻¹ * ‖z‖ + (Real.sqrt β + r₀) := by
        rw [abs_le]
        constructor <;>
          linarith [norm_nonneg ((Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ)]
      have hsq_le : (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 ≤
          2 * ((Real.sqrt (n : ℝ))⁻¹ ^ 2 * ‖z‖ ^ 2 + (Real.sqrt β + r₀) ^ 2) := by
        calc (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2
            = |‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀| ^ 2 :=
              (sq_abs _).symm
          _ ≤ ((Real.sqrt (n : ℝ))⁻¹ * ‖z‖ + (Real.sqrt β + r₀)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
          _ ≤ 2 * (((Real.sqrt (n : ℝ))⁻¹ * ‖z‖) ^ 2 + (Real.sqrt β + r₀) ^ 2) := by
              nlinarith [sq_nonneg ((Real.sqrt (n : ℝ))⁻¹ * ‖z‖ - (Real.sqrt β + r₀))]
          _ = 2 * ((Real.sqrt (n : ℝ))⁻¹ ^ 2 * ‖z‖ ^ 2 + (Real.sqrt β + r₀) ^ 2) := by ring
      have ha : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ ^ 2 := sq_nonneg _
      have hb : 0 ≤ (Real.sqrt β + r₀) ^ 2 := sq_nonneg _
      have hz : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
      have hsum : (Real.sqrt (n : ℝ))⁻¹ ^ 2 * ‖z‖ ^ 2 + (Real.sqrt β + r₀) ^ 2 ≤
          ((Real.sqrt (n : ℝ))⁻¹ ^ 2 + (Real.sqrt β + r₀) ^ 2) * (‖z‖ ^ 2 + 1) := by
        nlinarith
      calc 2 * β *
            (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2
          ≤ 2 * β * (2 * ((Real.sqrt (n : ℝ))⁻¹ ^ 2 * ‖z‖ ^ 2 + (Real.sqrt β + r₀) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = 4 * β * ((Real.sqrt (n : ℝ))⁻¹ ^ 2 * ‖z‖ ^ 2 + (Real.sqrt β + r₀) ^ 2) := by ring
        _ ≤ 4 * β * (((Real.sqrt (n : ℝ))⁻¹ ^ 2 + (Real.sqrt β + r₀) ^ 2) * (‖z‖ ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 4 * β * ((Real.sqrt (n : ℝ))⁻¹ ^ 2 + (Real.sqrt β + r₀) ^ 2) * (‖z‖ ^ 2 + 1) := by
            ring
    have hint_le : (∫ _ : VecN N, (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2 ∂γ) ≤
        ∫ z : VecN N, ((2 * β / (n : ℝ)) * ‖z‖ ^ 2 +
          2 * β *
            (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2) ∂γ :=
      integral_mono (integrable_const _) (hi_z1.add hi_z2) (hpt σ)
    rw [integral_const, probReal_univ, one_smul, integral_add hi_z1 hi_z2, integral_const_mul,
      integral_const_mul, integral_stdGaussian_norm_sq N] at hint_le
    calc (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2
        ≤ (2 * β / (n : ℝ)) * (N : ℝ) +
            2 * β * ∫ z : VecN N,
              (‖(Real.sqrt (n : ℝ))⁻¹ • z +
                (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 ∂γ :=
          hint_le
      _ = (2 * β * (N : ℝ)) / (n : ℝ) +
            2 * β * ∫ z : VecN N,
              (‖(Real.sqrt (n : ℝ))⁻¹ • z +
                (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 ∂γ := by
          ring
  -- Step 3: Apply `gibbs_gaussian_radial_integral` to `g₁ r = 1` and `g₂ r = (r - r₀) ^ 2`.
  have hg1 := gibbs_gaussian_radial_integral (N := N) (n := n) hN hβ_pos
    (g := fun _ : ℝ ↦ (1 : ℝ)) continuous_const (Cg := 1) (fun r ↦ by
      rw [abs_one]; nlinarith [sq_nonneg r])
  dsimp only at hg1
  have hg2 := gibbs_gaussian_radial_integral (N := N) (n := n) hN hβ_pos
    (g := fun r : ℝ ↦ (r - r₀) ^ 2) ((continuous_id.sub continuous_const).pow 2)
    (Cg := 2 * (1 + r₀ ^ 2)) (fun r ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (r + r₀), sq_nonneg r, sq_nonneg r₀])
  dsimp only at hg2
  -- Step 4: Polar coordinates on `VecN N` reduce the ratio to `laplace_ratio_bound`.
  let Δ : ℝ → ℝ := fun r ↦ freeEnergyPotential N β r - freeEnergyPotential N β r₀
  have hZ_pos : 0 < partitionFunction N n β := partitionFunction_pos N n β
  let K := ((2 * Real.pi) ^ (-(N : ℝ) / 2) * (Real.sqrt (n : ℝ)) ^ N) /
    partitionFunction N n β
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let c₀ : ℝ := Real.exp ((n : ℝ) * freeEnergyPotential N β r₀)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  rw [integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul] at hg1
  simp_rw [one_mul] at hg1
  have hpolar1 : (∫ y : VecN N, Real.exp (-((n : ℝ) * freeEnergyPotential N β ‖y‖))) * c₀ =
      ((volume : Measure (VecN N)).toSphere univ).toReal *
        ∫ r in Ioi (0 : ℝ), r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r)) := by
    have hcongr : (fun y : VecN N ↦ Real.exp (-((n : ℝ) * freeEnergyPotential N β ‖y‖)) * c₀) =
        fun y : VecN N ↦ Real.exp (-((n : ℝ) * Δ ‖y‖)) := by
      funext y
      dsimp only [c₀, Δ]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← integral_mul_const, hcongr]
    have hint_y : Integrable (fun y : VecN N ↦ Real.exp (-((n : ℝ) * Δ ‖y‖))) := by
      have h1 : Integrable
          (fun y : VecN N ↦ Real.exp (-((n : ℝ) * freeEnergyPotential N β ‖y‖))) := by
        by_contra hnot
        have hzero := integral_undef hnot
        rw [hzero, mul_zero] at hg1
        linarith
      exact (h1.mul_const c₀).congr (Eventually.of_forall fun y ↦ congrFun hcongr y)
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_y, finrank_euclideanSpace_fin]
    have hrad_int : (∫ r in Ioi (0 : ℝ),
        r ^ (N - 1) • ∫ u : SpherePoint N, Real.exp (-((n : ℝ) * Δ ‖r • (u : VecN N)‖))
          ∂(volume : Measure (VecN N)).toSphere) =
        ∫ r in Ioi (0 : ℝ), ((volume : Measure (VecN N)).toSphere univ).toReal *
          (r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hnorm_ru : ∀ u : SpherePoint N, ‖r • (u : VecN N)‖ = r := fun u ↦ by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), norm_eq_of_mem_sphere u, mul_one]
      simp_rw [hnorm_ru]
      rw [integral_const, Measure.real, smul_eq_mul, smul_eq_mul]
      ring
    rw [hrad_int, integral_const_mul]
  have hpolar2 : (∫ y : VecN N, (‖y‖ - r₀) ^ 2 *
      Real.exp (-((n : ℝ) * freeEnergyPotential N β ‖y‖))) * c₀ =
      ((volume : Measure (VecN N)).toSphere univ).toReal *
        ∫ r in Ioi (0 : ℝ), r ^ (N - 1) * (r - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ r)) := by
    have hcongr : (fun y : VecN N ↦ ((‖y‖ - r₀) ^ 2 *
        Real.exp (-((n : ℝ) * freeEnergyPotential N β ‖y‖))) * c₀) =
        fun y : VecN N ↦ (‖y‖ - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ ‖y‖)) := by
      funext y
      dsimp only [c₀, Δ]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [← integral_mul_const, hcongr]
    have hint_y : Integrable (fun y : VecN N ↦
        (‖y‖ - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ ‖y‖))) := by
      have h1 : Integrable (fun y : VecN N ↦
          (‖y‖ - r₀) ^ 2 * Real.exp (-((n : ℝ) * freeEnergyPotential N β ‖y‖))) := by
        obtain ⟨κ, hκ, hlow, _⟩ := freeEnergyPotential_quad_bounds hN hβ
        have hdom : Integrable (fun y : VecN N ↦
            (2 * (1 + r₀ ^ 2) * Real.exp ((n : ℝ) * (-freeEnergyPotential N β r₀ + κ * r₀ ^ 2))) *
              ((1 + ‖y‖ ^ 2) * Real.exp (-((n : ℝ) * κ / 2) * ‖y‖ ^ 2))) :=
          (integrable_one_add_norm_sq_mul_exp_neg_sq N (by positivity)).const_mul _
        have hc := continuous_freeEnergyPotential N β
        have hmeas : AEStronglyMeasurable (fun y : VecN N ↦
            (‖y‖ - r₀) ^ 2 * Real.exp (-((n : ℝ) * freeEnergyPotential N β ‖y‖))) :=
          (((continuous_norm.sub continuous_const).pow 2).mul
            (Real.continuous_exp.comp
              (continuous_const.mul (hc.comp continuous_norm)).neg)).aestronglyMeasurable
        refine hdom.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 : κ * (‖y‖ - r₀) ^ 2 ≤
            freeEnergyPotential N β ‖y‖ - freeEnergyPotential N β r₀ := hlow ‖y‖ (norm_nonneg y)
        have hsq1 : (‖y‖ - r₀) ^ 2 ≤ 2 * (1 + r₀ ^ 2) * (1 + ‖y‖ ^ 2) := by
          nlinarith [sq_nonneg (‖y‖ + r₀), sq_nonneg ‖y‖, sq_nonneg r₀, sq_nonneg (‖y‖ * r₀)]
        have hsq2 : ‖y‖ ^ 2 / 2 - r₀ ^ 2 ≤ (‖y‖ - r₀) ^ 2 := by
          nlinarith [sq_nonneg (‖y‖ - 2 * r₀)]
        have hpot : -freeEnergyPotential N β ‖y‖ ≤
            (-freeEnergyPotential N β r₀ + κ * r₀ ^ 2) - (κ / 2) * ‖y‖ ^ 2 := by
          nlinarith
        have hexp_le : Real.exp (-((n : ℝ) * freeEnergyPotential N β ‖y‖)) ≤
            Real.exp ((n : ℝ) * (-freeEnergyPotential N β r₀ + κ * r₀ ^ 2)) *
              Real.exp (-((n : ℝ) * κ / 2) * ‖y‖ ^ 2) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have hnpot := mul_le_mul_of_nonneg_left hpot hn_pos.le
          linarith
        calc (‖y‖ - r₀) ^ 2 * Real.exp (-((n : ℝ) * freeEnergyPotential N β ‖y‖))
            ≤ (2 * (1 + r₀ ^ 2) * (1 + ‖y‖ ^ 2)) *
                (Real.exp ((n : ℝ) * (-freeEnergyPotential N β r₀ + κ * r₀ ^ 2)) *
                  Real.exp (-((n : ℝ) * κ / 2) * ‖y‖ ^ 2)) :=
              mul_le_mul hsq1 hexp_le (Real.exp_pos _).le (by positivity)
          _ = (2 * (1 + r₀ ^ 2) * Real.exp ((n : ℝ) * (-freeEnergyPotential N β r₀ + κ * r₀ ^ 2))) *
                ((1 + ‖y‖ ^ 2) * Real.exp (-((n : ℝ) * κ / 2) * ‖y‖ ^ 2)) := by ring
      exact (h1.mul_const c₀).congr (Eventually.of_forall fun y ↦ congrFun hcongr y)
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_y, finrank_euclideanSpace_fin]
    have hrad_int : (∫ r in Ioi (0 : ℝ),
        r ^ (N - 1) • ∫ u : SpherePoint N,
          (‖r • (u : VecN N)‖ - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ ‖r • (u : VecN N)‖))
          ∂(volume : Measure (VecN N)).toSphere) =
        ∫ r in Ioi (0 : ℝ), ((volume : Measure (VecN N)).toSphere univ).toReal *
          (r ^ (N - 1) * (r - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ r))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hnorm_ru : ∀ u : SpherePoint N, ‖r • (u : VecN N)‖ = r := fun u ↦ by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), norm_eq_of_mem_sphere u, mul_one]
      simp_rw [hnorm_ru]
      rw [integral_const, Measure.real, smul_eq_mul, smul_eq_mul]
      ring
    rw [hrad_int, integral_const_mul]
  have hsphere_pos : 0 < ((volume : Measure (VecN N)).toSphere univ).toReal := by
    have h1 := congrArg (· * c₀) hg1
    rw [one_mul, mul_assoc, hpolar1] at h1
    by_contra hle
    have h0 : ((volume : Measure (VecN N)).toSphere univ).toReal = 0 :=
      le_antisymm (le_of_not_gt hle) ENNReal.toReal_nonneg
    rw [h0, zero_mul, mul_zero] at h1
    linarith [hc₀_pos]
  have hdouble_le : (∫ σ : SpinConfig N n,
      (∫ z : VecN N,
        (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 ∂γ)
      ∂gibbsMeasure N n β) ≤ C_lap / (n : ℝ) := by
    have hnum_eq := congrArg (· * c₀) hg2
    rw [mul_assoc, hpolar2] at hnum_eq
    have hden_eq := congrArg (· * c₀) hg1
    rw [one_mul, mul_assoc, hpolar1] at hden_eq
    have hratio : (∫ σ : SpinConfig N n,
        (∫ z : VecN N,
          (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 ∂γ)
        ∂gibbsMeasure N n β) =
        (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * (r - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ r))) /
          (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r))) := by
      have hden_ne : (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r))) ≠ 0 := by
        intro h0
        rw [h0, mul_zero, mul_zero] at hden_eq
        linarith [hc₀_pos]
      calc (∫ σ : SpinConfig N n,
            (∫ z : VecN N,
              (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 ∂γ)
            ∂gibbsMeasure N n β)
          = ((∫ σ : SpinConfig N n,
              (∫ z : VecN N,
                (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 ∂γ)
              ∂gibbsMeasure N n β) * c₀) / c₀ := by field_simp [hc₀_pos.ne']
        _ = (K * (((volume : Measure (VecN N)).toSphere univ).toReal *
              ∫ r in Ioi (0 : ℝ), r ^ (N - 1) * (r - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ r)))) /
            (K * (((volume : Measure (VecN N)).toSphere univ).toReal *
              ∫ r in Ioi (0 : ℝ), r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r)))) := by
            rw [hnum_eq, hden_eq]
        _ = (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * (r - r₀) ^ 2 * Real.exp (-((n : ℝ) * Δ r))) /
            (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * Real.exp (-((n : ℝ) * Δ r))) := by
            field_simp [hK_pos.ne', hsphere_pos.ne', hden_ne]
    rw [hratio]
    exact hlap n
  have hS_cont : Continuous (totalSpin : SpinConfig N n → VecN N) := by
    have hS_eq : (totalSpin : SpinConfig N n → VecN N) = fun σ ↦ ∑ i : Fin n, (σ i : VecN N) :=
      funext fun σ ↦ totalSpin_def σ
    rw [hS_eq]
    fun_prop
  have hi_lhs : Integrable (fun σ : SpinConfig N n ↦
      (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2) (gibbsMeasure N n β) :=
    ((((continuous_const.mul hS_cont.norm).div_const (n : ℝ)).sub
      continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_rhs_int : Integrable (fun σ : SpinConfig N n ↦
      ∫ z : VecN N,
        (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 ∂γ)
      (gibbsMeasure N n β) := by
    have hcont : Continuous (fun σ : SpinConfig N n ↦
        ∫ z : VecN N,
          (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 ∂γ) := by
      refine continuous_of_dominated (bound := fun z : VecN N ↦
          2 * ((Real.sqrt (n : ℝ))⁻¹ ^ 2 * ‖z‖ ^ 2 + (Real.sqrt β + r₀) ^ 2))
        (fun σ ↦ (by fun_prop : Continuous fun z : VecN N ↦
          (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ -
            r₀) ^ 2).aestronglyMeasurable)
        (fun σ ↦ Eventually.of_forall fun z ↦ ?_)
        ?_
        (Eventually.of_forall fun z ↦ by fun_prop)
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hm_norm : ‖(Real.sqrt β / (n : ℝ)) • totalSpin σ‖ ≤ Real.sqrt β := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc (Real.sqrt β / (n : ℝ)) * ‖totalSpin σ‖
              ≤ (Real.sqrt β / (n : ℝ)) * (n : ℝ) :=
                mul_le_mul_of_nonneg_left (norm_totalSpin_le σ) (by positivity)
            _ = Real.sqrt β := div_mul_cancel₀ _ hn_pos.ne'
        have hy_norm : ‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ ≤
            (Real.sqrt (n : ℝ))⁻¹ * ‖z‖ + Real.sqrt β := by
          calc ‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖
              ≤ ‖(Real.sqrt (n : ℝ))⁻¹ • z‖ + ‖(Real.sqrt β / (n : ℝ)) • totalSpin σ‖ :=
                norm_add_le _ _
            _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ‖z‖ + Real.sqrt β := by
                rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
        have hdiff_abs :
            |‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀| ≤
              (Real.sqrt (n : ℝ))⁻¹ * ‖z‖ + (Real.sqrt β + r₀) := by
          rw [abs_le]
          constructor <;>
            linarith [norm_nonneg ((Real.sqrt (n : ℝ))⁻¹ • z +
              (Real.sqrt β / (n : ℝ)) • totalSpin σ)]
        calc (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2
            = |‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀| ^ 2 :=
              (sq_abs _).symm
          _ ≤ ((Real.sqrt (n : ℝ))⁻¹ * ‖z‖ + (Real.sqrt β + r₀)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
          _ ≤ 2 * (((Real.sqrt (n : ℝ))⁻¹ * ‖z‖) ^ 2 + (Real.sqrt β + r₀) ^ 2) := by
              nlinarith [sq_nonneg ((Real.sqrt (n : ℝ))⁻¹ * ‖z‖ - (Real.sqrt β + r₀))]
          _ = 2 * ((Real.sqrt (n : ℝ))⁻¹ ^ 2 * ‖z‖ ^ 2 + (Real.sqrt β + r₀) ^ 2) := by ring
      · exact (((integrable_norm_sq_stdGaussian N).const_mul ((Real.sqrt (n : ℝ))⁻¹ ^ 2)).add
          (integrable_const _)).const_mul 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ σ : SpinConfig N n, (β * ‖totalSpin σ‖ / (n : ℝ) - b) ^ 2 ∂gibbsMeasure N n β
      ≤ ∫ σ : SpinConfig N n, ((2 * β * (N : ℝ)) / (n : ℝ) +
          2 * β * ∫ z : VecN N,
            (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 ∂γ)
          ∂gibbsMeasure N n β :=
        integral_mono hi_lhs ((integrable_const _).add (hi_rhs_int.const_mul _)) hz_int
    _ = (2 * β * (N : ℝ)) / (n : ℝ) +
          2 * β * ∫ σ : SpinConfig N n,
            (∫ z : VecN N,
              (‖(Real.sqrt (n : ℝ))⁻¹ • z + (Real.sqrt β / (n : ℝ)) • totalSpin σ‖ - r₀) ^ 2 ∂γ)
            ∂gibbsMeasure N n β := by
        rw [integral_add (integrable_const _) (hi_rhs_int.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]
    _ ≤ (2 * β * (N : ℝ)) / (n : ℝ) + 2 * β * (C_lap / (n : ℝ)) := by gcongr
    _ = (2 * β * (N : ℝ) + 2 * β * C_lap) / (n : ℝ) := by ring

end MagnetizationConcentration

end Papers.arxiv_1903_02216

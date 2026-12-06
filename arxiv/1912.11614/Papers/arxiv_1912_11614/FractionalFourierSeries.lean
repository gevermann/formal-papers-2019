module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "Generalized Fourier
   transform applied to fractional derivatives and Quantum Statistics Distributions",
   arXiv:1912.11614 (v1), https://arxiv.org/abs/1912.11614. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1912_11614.FractionalExamples
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues

/-!
# Fourier Series and Fractional Half-Derivatives

This file formalizes Section IV.A (Eqs. (48)–(53)) of Cyril Belardinelli,
*"Generalized Fourier transform applied to fractional derivatives and Quantum Statistics
Distributions"* (`arXiv:1912.11614v1`).

## Main results

- **Sawtooth Fourier series (Eq. (48))**: `tendsto_sum_sawtoothFourierTerm`, the uniform Gibbs
  partial-sum bound `abs_sum_sawtoothFourierTerm_le`, and weak-* convergence
  `tendsto_sum_sawtoothDist` of the Fourier sine series to the `2π`-periodic sawtooth
  distribution `periodicSawtoothDist`.
- **Half-derivative of the sawtooth wave (Eqs. (49)–(50))**: termwise identity
  `lizorkinDistFracDeriv_half_sawtoothTerm` and full periodic weak-* convergence
  `tendsto_sum_lizorkinDistFracDeriv_half_sawtooth` in `𝒵'(ℝ, ℂ)`.
- **Absolute-value Fourier series (Eqs. (51)–(52))**: `hasSum_abs_fourier_series`,
  `hasSum_periodicAbs_fourier_series`, and weak-* convergence `tendsto_sum_periodicAbsDist`
  to `periodicAbsDist` (indexing the cosine sum from `n = 0` as repaired from the source's
  `n = 1` lower-index typo).
- **Half-derivative of `|x|` (Eq. (53))**: termwise identity
  `lizorkinDistFracDeriv_half_absCosTerm` and full periodic weak-* convergence
  `tendsto_sum_lizorkinDistFracDeriv_half_periodicAbs` in `𝒵'(ℝ, ℂ)` (the constant `π/2`
  term is annihilated in `𝒵'(ℝ, ℂ)` by `toLizorkin_constDist_eq_zero`).
-/

open Filter MeasureTheory Set Topology
open scoped Distribution SchwartzMap

public section

noncomputable section

namespace Papers.arxiv_1912_11614

/-! ### Bounded measurable functions as tempered distributions -/

private lemma integrable_bounded_mul_schwartz {f : ℝ → ℝ} {C : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bound : ∀ x : ℝ, |f x| ≤ C)
    (φ : 𝓢(ℝ, ℂ)) : Integrable (fun x : ℝ ↦ (f x : ℂ) * φ x) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (f x : ℂ) * φ x) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas).mul
      φ.continuous.aestronglyMeasurable
  refine ((φ.integrable (μ := volume)).norm.const_mul C).mono' hmeas ?_
  filter_upwards with x
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hf_bound x) (norm_nonneg _)

/-- Tempered distribution `φ ↦ ∫ x, (f x : ℂ) * φ x` associated with a measurable function
`f : ℝ → ℝ` satisfying `|f x| ≤ C` everywhere. -/
private def boundedMeasurableToTempered (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : AEStronglyMeasurable f volume) (hf_bound : ∀ x : ℝ, |f x| ≤ C) : 𝓢'(ℝ, ℂ) :=
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∫ x : ℝ, (f x : ℂ) * φ x
      map_add' := fun φ ψ ↦ by
        have hfun : (fun x : ℝ ↦ (f x : ℂ) * (φ + ψ) x) =
            (fun x : ℝ ↦ (f x : ℂ) * φ x + (f x : ℂ) * ψ x) := funext fun x ↦ by
          simp only [add_apply]; ring
        rw [hfun, integral_add (integrable_bounded_mul_schwartz hf_meas hf_bound φ)
          (integrable_bounded_mul_schwartz hf_meas hf_bound ψ)]
      map_smul' := fun a φ ↦ by
        have hfun : (fun x : ℝ ↦ (f x : ℂ) * (a • φ) x) =
            (fun x : ℝ ↦ a * ((f x : ℂ) * φ x)) := funext fun x ↦ by
          simp only [smul_apply, smul_eq_mul]; ring
        rw [hfun, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  { toLinearMap := L
    cont := by
      let K : ℝ := 2 * C * ∫ x : ℝ, (1 + x ^ 2)⁻¹
      have hK : 0 ≤ K :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
      refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℝ ℝ ℂ)
        (norm_withSeminorms ℝ ℂ) (L.restrictScalars ℝ) fun _ ↦
        ⟨{(0, 0), (2, 0)}, ⟨K, hK⟩, fun φ ↦ ?_⟩
      change ‖∫ x : ℝ, (f x : ℂ) * φ x‖ ≤
        K * ({(0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℝ ℝ ℂ) φ
      set S : ℝ := ({(0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℝ ℝ ℂ) φ
      have hS0 : SchwartzMap.seminorm ℝ 0 0 φ ≤ S :=
        Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ ℝ ℂ)
          (b := (0, 0)) (by simp)) φ
      have hS2 : SchwartzMap.seminorm ℝ 2 0 φ ≤ S :=
        Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ ℝ ℂ)
          (b := (2, 0)) (by simp)) φ
      have hbound : ∀ x : ℝ, ‖(f x : ℂ) * φ x‖ ≤ (2 * C * S) * (1 + x ^ 2)⁻¹ := by
        intro x
        have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
        have h0 : ‖φ x‖ ≤ S := by
          have h := φ.le_seminorm ℝ 0 0 x
          rw [pow_zero, one_mul, iteratedFDeriv_zero_eq_comp] at h
          simp only [Function.comp_apply, LinearIsometryEquiv.norm_map] at h
          exact h.trans hS0
        have h2 : x ^ 2 * ‖φ x‖ ≤ S := by
          have h := φ.le_seminorm ℝ 2 0 x
          rw [Real.norm_eq_abs, sq_abs, iteratedFDeriv_zero_eq_comp] at h
          simp only [Function.comp_apply, LinearIsometryEquiv.norm_map] at h
          exact h.trans hS2
        have hφ : ‖φ x‖ ≤ 2 * S * (1 + x ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hpos]
          linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |f x| * ‖φ x‖
            ≤ C * (2 * S * (1 + x ^ 2)⁻¹) :=
              mul_le_mul (hf_bound x) hφ (norm_nonneg _) hC
          _ = (2 * C * S) * (1 + x ^ 2)⁻¹ := by ring
      calc ‖∫ x : ℝ, (f x : ℂ) * φ x‖
          ≤ ∫ x : ℝ, ‖(f x : ℂ) * φ x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, (2 * C * S) * (1 + x ^ 2)⁻¹ :=
            integral_mono (integrable_bounded_mul_schwartz hf_meas hf_bound φ).norm
              (integrable_inv_one_add_sq.const_mul _) hbound
        _ = (2 * C * S) * ∫ x : ℝ, (1 + x ^ 2)⁻¹ := integral_const_mul _ _
        _ = K * S := by dsimp only [K]; ring }

/-- Integral formula for `cosPlaneWave a` evaluated on a Schwartz function `φ`. -/
theorem cosPlaneWave_apply (a : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    cosPlaneWave a φ = ∫ x : ℝ, ((Real.cos (a * x) : ℝ) : ℂ) * φ x := by
  rw [cosPlaneWave_def, smul_apply, add_apply, expPlaneWave_apply, expPlaneWave_apply,
    smul_eq_mul]
  have hint : ∀ b : ℝ,
      Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) * φ x) := fun b ↦ by
    refine (φ.integrable (μ := volume)).norm.mono'
      ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (Complex.I * (b : ℂ) * (x : ℂ))).aestronglyMeasurable.mul
        φ.continuous.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, show Complex.I * (b : ℂ) * (x : ℂ) = ((b * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← integral_add (hint a) (hint (-a)), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : Complex.I * (a : ℂ) * (x : ℂ) = ((a * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : Complex.I * ((-a : ℝ) : ℂ) * (x : ℂ) = -((a * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2]; ring

/-- Integral formula for `sinPlaneWave a` evaluated on a Schwartz function `φ`. -/
theorem sinPlaneWave_apply (a : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    sinPlaneWave a φ = ∫ x : ℝ, ((Real.sin (a * x) : ℝ) : ℂ) * φ x := by
  rw [sinPlaneWave_def, smul_apply, sub_apply, expPlaneWave_apply, expPlaneWave_apply,
    smul_eq_mul]
  have hint : ∀ b : ℝ,
      Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) * φ x) := fun b ↦ by
    refine (φ.integrable (μ := volume)).norm.mono'
      ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (Complex.I * (b : ℂ) * (x : ℂ))).aestronglyMeasurable.mul
        φ.continuous.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, show Complex.I * (b : ℂ) * (x : ℂ) = ((b * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← integral_sub (hint a) (hint (-a)), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : Complex.I * (a : ℂ) * (x : ℂ) = ((a * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : Complex.I * ((-a : ℝ) : ℂ) * (x : ℂ) = -((a * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2]
  field_simp [Complex.I_ne_zero]
  ring_nf; simp only [Complex.I_sq]; ring

/-! ### Periodic sawtooth extension of `f(x) = x` and uniform Gibbs bound (Eq. (48)) -/

/-- The `2π`-periodic sawtooth function equal to `x` on `[-π, π)`. -/
def periodicSawtooth (x : ℝ) : ℝ :=
  x - (⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)

/-- `periodicSawtooth x = x` on `[-π, π)`. -/
theorem periodicSawtooth_eq_self {x : ℝ} (hx1 : -Real.pi ≤ x) (hx2 : x < Real.pi) :
    periodicSawtooth x = x := by
  unfold periodicSawtooth
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfl : ⌊(x + Real.pi) / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    exact ⟨by rw [Int.cast_zero]; exact div_nonneg (by linarith) h2pi.le,
      by rw [Int.cast_zero, zero_add, div_lt_one h2pi]; linarith⟩
  rw [hfl, Int.cast_zero, zero_mul, sub_zero]

/-- `periodicSawtooth x ∈ [-π, π)` for every `x : ℝ`. -/
theorem periodicSawtooth_mem_Ico (x : ℝ) :
    periodicSawtooth x ∈ Set.Ico (-Real.pi) Real.pi := by
  unfold periodicSawtooth
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlo : (⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℝ) ≤ (x + Real.pi) / (2 * Real.pi) :=
    Int.floor_le _
  have hhi : (x + Real.pi) / (2 * Real.pi) < (⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  rw [le_div_iff₀ h2pi] at hlo
  rw [div_lt_iff₀ h2pi] at hhi
  exact ⟨by linarith, by linarith⟩

/-- Uniform bound `|periodicSawtooth x| ≤ π`. -/
theorem abs_periodicSawtooth_le (x : ℝ) : |periodicSawtooth x| ≤ Real.pi := by
  have hm := periodicSawtooth_mem_Ico x
  exact abs_le.mpr ⟨hm.1, hm.2.le⟩

/-- `periodicSawtooth` is measurable. -/
theorem measurable_periodicSawtooth : Measurable periodicSawtooth := by
  unfold periodicSawtooth
  have harg : Measurable fun x : ℝ ↦ (x + Real.pi) / (2 * Real.pi) :=
    (measurable_id.add measurable_const).div_const _
  have hfl : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable' fun n ↦ by
    have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {n} = Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
      ext y; simp
    rw [hpre]; exact measurableSet_Ico
  exact measurable_id.sub
    (((measurable_from_top.comp hfl).comp harg).mul measurable_const)

/-- The `2π`-periodic sawtooth tempered distribution in `𝓢'(ℝ, ℂ)`. -/
def periodicSawtoothDist : 𝓢'(ℝ, ℂ) :=
  boundedMeasurableToTempered periodicSawtooth Real.pi_pos.le
    measurable_periodicSawtooth.aestronglyMeasurable abs_periodicSawtooth_le

/-- Integral evaluation of `periodicSawtoothDist` on a Schwartz function `φ`. -/
@[simp]
theorem periodicSawtoothDist_apply (φ : 𝓢(ℝ, ℂ)) :
    periodicSawtoothDist φ = ∫ x : ℝ, (periodicSawtooth x : ℂ) * φ x := by rfl

/-- The `n`-th Fourier sine term `2 (-1)^n sin((n + 1) x) / (n + 1)` of `f(x) = x` on `(-π, π)`
(Eq. (48)). -/
def sawtoothFourierTerm (n : ℕ) (x : ℝ) : ℝ :=
  2 * (-1 : ℝ) ^ n * Real.sin ((n + 1 : ℝ) * x) / (n + 1 : ℝ)

/-- The `n`-th Fourier sine mode of `f(x) = x` as a tempered distribution in `𝓢'(ℝ, ℂ)`. -/
def sawtoothModeDist (n : ℕ) : 𝓢'(ℝ, ℂ) :=
  (((2 * (-1 : ℝ) ^ n / (n + 1 : ℝ) : ℝ) : ℂ)) • sinPlaneWave (n + 1 : ℝ)

/-- Integral evaluation of `sawtoothModeDist n`. -/
theorem sawtoothModeDist_apply (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    sawtoothModeDist n φ = ∫ x : ℝ, (sawtoothFourierTerm n x : ℂ) * φ x := by
  rw [sawtoothModeDist, smul_apply, sinPlaneWave_apply, smul_eq_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [sawtoothFourierTerm]; push_cast; ring

private def dirichletAltSum (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * Real.cos ((n + 1 : ℝ) * t)

private lemma two_cos_half_mul_dirichletAltSum (N : ℕ) (t : ℝ) :
    2 * Real.cos (t / 2) * dirichletAltSum N t =
      Real.cos (t / 2) + (-1 : ℝ) ^ (N + 1) * Real.cos ((N + 1 / 2 : ℝ) * t) := by
  induction N with
  | zero => simp [dirichletAltSum, div_eq_inv_mul]
  | succ N ih =>
    rw [dirichletAltSum, Finset.sum_range_succ, mul_add, ← dirichletAltSum, ih]
    have hprod : 2 * Real.cos (t / 2) * ((-1 : ℝ) ^ N * Real.cos ((N + 1 : ℝ) * t)) =
        (-1 : ℝ) ^ N * (Real.cos ((N + 3 / 2 : ℝ) * t) + Real.cos ((N + 1 / 2 : ℝ) * t)) := by
      have h1 : (N + 3 / 2 : ℝ) * t = t / 2 + (N + 1 : ℝ) * t := by ring
      have h2 : (N + 1 / 2 : ℝ) * t = (N + 1 : ℝ) * t - t / 2 := by ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    rw [hprod]
    have ha : ((N + 1 : ℕ) : ℝ) + 1 / 2 = N + 3 / 2 := by push_cast; ring
    rw [ha, pow_succ (-1 : ℝ) (N + 1), pow_succ (-1 : ℝ) N]; ring

private lemma hasDerivAt_sawtoothHalfSum (N : ℕ) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * Real.sin ((n + 1 : ℝ) * y) / (n + 1 : ℝ))
      (dirichletAltSum N t) t := by
  have hterm : ∀ n ∈ Finset.range N,
      HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ n * Real.sin ((n + 1 : ℝ) * y) / (n + 1 : ℝ))
        ((-1 : ℝ) ^ n * Real.cos ((n + 1 : ℝ) * t)) t := by
    intro n _
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    have hlin : HasDerivAt (fun y : ℝ ↦ (n + 1 : ℝ) * y) (n + 1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n + 1 : ℝ)
    refine (((Real.hasDerivAt_sin _).comp t hlin).const_mul ((-1 : ℝ) ^ n) |>.div_const
      (n + 1 : ℝ)).congr_deriv ?_
    field_simp [hn]
  convert HasDerivAt.sum hterm using 1
  · ext y; simp
  · simp [dirichletAltSum]

private lemma tendsto_integral_cos_div_cos_half {x : ℝ} (hx1 : -Real.pi < x) (hx2 : x < Real.pi) :
    Tendsto
      (fun N : ℕ ↦ ∫ t in (0 : ℝ)..x, Real.cos ((N + 1 / 2 : ℝ) * t) / (2 * Real.cos (t / 2)))
      atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ (2 * Real.cos (t / 2))⁻¹
  let g' : ℝ → ℝ := fun t ↦ Real.sin (t / 2) / (4 * Real.cos (t / 2) ^ 2)
  have hcos_pos : ∀ t ∈ uIcc (0 : ℝ) x, 0 < Real.cos (t / 2) := by
    intro t ht
    apply Real.cos_pos_of_mem_Ioo
    rcases Set.mem_uIcc.mp ht with ⟨h0, hx⟩ | ⟨hx, h0⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith⟩
    · exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hg_deriv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt g (g' t) t := by
    intro t ht
    have hc : Real.cos (t / 2) ≠ 0 := (hcos_pos t ht).ne'
    have hhalf : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have hden : HasDerivAt (fun y : ℝ ↦ 2 * Real.cos (y / 2))
        (2 * (-Real.sin (t / 2) * (1 / 2))) t := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_cos (t / 2)).comp t hhalf).const_mul 2
    refine (hden.inv (mul_ne_zero two_ne_zero hc)).congr_deriv ?_
    dsimp only [g']; field_simp [hc]; ring
  have hg'_cont : ContinuousOn g' (uIcc (0 : ℝ) x) := by
    intro t ht
    have hc : Real.cos (t / 2) ≠ 0 := (hcos_pos t ht).ne'
    have hnum : ContinuousAt (fun y : ℝ ↦ Real.sin (y / 2)) t :=
      Real.continuous_sin.continuousAt.comp (continuous_id.div_const 2).continuousAt
    have hden : ContinuousAt (fun y : ℝ ↦ 4 * Real.cos (y / 2) ^ 2) t :=
      continuousAt_const.mul
        ((Real.continuous_cos.continuousAt.comp (continuous_id.div_const 2).continuousAt).pow 2)
    exact (hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc))).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_uIcc.image_of_continuousOn hg'_cont.norm).bddAbove
  let C : ℝ := |g x| + max 0 M * |x|
  have hbound : ∀ N : ℕ,
      ‖∫ t in (0 : ℝ)..x, Real.cos ((N + 1 / 2 : ℝ) * t) / (2 * Real.cos (t / 2))‖ ≤
        C / (N + 1 / 2 : ℝ) := by
    intro N
    have hN : (0 : ℝ) < N + 1 / 2 := by positivity
    let v : ℝ → ℝ := fun t ↦ Real.sin ((N + 1 / 2 : ℝ) * t) / (N + 1 / 2 : ℝ)
    have hv_abs : ∀ t : ℝ, |v t| ≤ (N + 1 / 2 : ℝ)⁻¹ := fun t ↦ by
      dsimp only [v]
      rw [abs_div, abs_of_pos hN, div_le_iff₀ hN, inv_mul_cancel₀ hN.ne']
      exact Real.abs_sin_le_one _
    have hv_deriv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt v (Real.cos ((N + 1 / 2 : ℝ) * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun y : ℝ ↦ (N + 1 / 2 : ℝ) * y) (N + 1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (N + 1 / 2 : ℝ)
      refine (((Real.hasDerivAt_sin _).comp t hlin).div_const (N + 1 / 2 : ℝ)).congr_deriv ?_
      field_simp [hN.ne']
    have hv'_int : IntervalIntegrable (fun t : ℝ ↦ Real.cos ((N + 1 / 2 : ℝ) * t)) volume 0 x :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hg_deriv hv_deriv hg'_cont.intervalIntegrable hv'_int
    have heq : (∫ t in (0 : ℝ)..x, Real.cos ((N + 1 / 2 : ℝ) * t) / (2 * Real.cos (t / 2))) =
        ∫ t in (0 : ℝ)..x, g t * Real.cos ((N + 1 / 2 : ℝ) * t) :=
      intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g]; ring
    rw [heq, hibp]
    have hv0 : v 0 = 0 := by simp [v]
    rw [hv0, mul_zero, sub_zero]
    have hint_le : ‖∫ t in (0 : ℝ)..x, g' t * v t‖ ≤
        (max 0 M * (N + 1 / 2 : ℝ)⁻¹) * |x - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hgt : |g' t| ≤ max 0 M :=
        (hM ⟨t, Set.uIoc_subset_uIcc ht, rfl⟩).trans (le_max_right 0 M)
      exact mul_le_mul hgt (hv_abs t) (abs_nonneg _) (le_max_left 0 M)
    rw [sub_zero] at hint_le
    calc ‖g x * v x - ∫ t in (0 : ℝ)..x, g' t * v t‖
        ≤ ‖g x * v x‖ + ‖∫ t in (0 : ℝ)..x, g' t * v t‖ := norm_sub_le _ _
      _ ≤ |g x| * (N + 1 / 2 : ℝ)⁻¹ + max 0 M * (N + 1 / 2 : ℝ)⁻¹ * |x| := by
          rw [Real.norm_eq_abs, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hv_abs x) (abs_nonneg _)) hint_le
      _ = C / (N + 1 / 2 : ℝ) := by dsimp only [C]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  simpa using tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1 / 2 : ℝ) tendsto_natCast_atTop_atTop)

/-- Pointwise convergence of the Fourier series of `f(x) = x` on `(-π, π)` (Eq. (48)):
`x = 2 ∑_{n=1}^∞ (-1)^{n-1} sin(nx) / n`. -/
theorem tendsto_sum_sawtoothFourierTerm {x : ℝ} (hx1 : -Real.pi < x) (hx2 : x < Real.pi) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, sawtoothFourierTerm n x) atTop (𝓝 x) := by
  have hcos_pos : ∀ t ∈ uIcc (0 : ℝ) x, 0 < Real.cos (t / 2) := by
    intro t ht
    apply Real.cos_pos_of_mem_Ioo
    rcases Set.mem_uIcc.mp ht with ⟨h0, hx⟩ | ⟨hx, h0⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith⟩
    · exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hsum_eq : ∀ N : ℕ, ∑ n ∈ Finset.range N, sawtoothFourierTerm n x =
      x + 2 * (-1 : ℝ) ^ (N + 1) *
        ∫ t in (0 : ℝ)..x, Real.cos ((N + 1 / 2 : ℝ) * t) / (2 * Real.cos (t / 2)) := by
    intro N
    have hdir_cont : Continuous (dirichletAltSum N) := by
      unfold dirichletAltSum
      induction N with
      | zero => simp [continuous_const]
      | succ k ihk => simp only [Finset.sum_range_succ]; exact ihk.add (by fun_prop)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_sawtoothHalfSum N t) (hdir_cont.intervalIntegrable 0 x)
    simp only [mul_zero, Real.sin_zero, zero_div, Finset.sum_const_zero, sub_zero] at hftc
    have hcongr : (∫ t in (0 : ℝ)..x, dirichletAltSum N t) =
        ∫ t in (0 : ℝ)..x,
          (1 / 2 + (-1 : ℝ) ^ (N + 1) *
            (Real.cos ((N + 1 / 2 : ℝ) * t) / (2 * Real.cos (t / 2)))) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hc0 : Real.cos (t / 2) ≠ 0 := (hcos_pos t ht).ne'
      have hmul := two_cos_half_mul_dirichletAltSum N t
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hc0)
      calc (2 * Real.cos (t / 2)) * dirichletAltSum N t
          = Real.cos (t / 2) + (-1 : ℝ) ^ (N + 1) * Real.cos ((N + 1 / 2 : ℝ) * t) := hmul
        _ = (2 * Real.cos (t / 2)) * (1 / 2 + (-1 : ℝ) ^ (N + 1) *
              (Real.cos ((N + 1 / 2 : ℝ) * t) / (2 * Real.cos (t / 2)))) := by
            field_simp [hc0]
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ (-1 : ℝ) ^ (N + 1) *
          (Real.cos ((N + 1 / 2 : ℝ) * t) / (2 * Real.cos (t / 2)))) volume 0 x := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
      intro t ht
      exact mul_ne_zero two_ne_zero (hcos_pos t ht).ne'
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul] at hftc
    have h2 : ∑ n ∈ Finset.range N, sawtoothFourierTerm n x =
        2 * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * Real.sin ((n + 1 : ℝ) * x) / (n + 1 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [sawtoothFourierTerm]; ring
    rw [h2, ← hftc]; ring
  simp_rw [hsum_eq]
  have hrem := tendsto_integral_cos_div_cos_half hx1 hx2
  have hrem0 : Tendsto
      (fun N : ℕ ↦ 2 * (-1 : ℝ) ^ (N + 1) *
        ∫ t in (0 : ℝ)..x, Real.cos ((N + 1 / 2 : ℝ) * t) / (2 * Real.cos (t / 2)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hrem ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by simpa using hrem.const_mul 2)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos zero_lt_two]
    simp only [one_div]
    exact le_rfl
  simpa using tendsto_const_nhds.add hrem0

private def dirichletSinSum (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, Real.sin ((j + 1 : ℝ) * t)

private lemma two_sin_half_mul_dirichletSinSum (k : ℕ) (t : ℝ) :
    2 * Real.sin (t / 2) * dirichletSinSum k t =
      Real.cos (t / 2) - Real.cos ((k + 1 / 2 : ℝ) * t) := by
  induction k with
  | zero => simp [dirichletSinSum, div_eq_inv_mul]
  | succ k ih =>
    rw [dirichletSinSum, Finset.sum_range_succ, mul_add, ← dirichletSinSum, ih]
    have hprod : 2 * Real.sin (t / 2) * Real.sin ((k + 1 : ℝ) * t) =
        Real.cos ((k + 1 / 2 : ℝ) * t) - Real.cos ((k + 3 / 2 : ℝ) * t) := by
      have h1 : (k + 1 / 2 : ℝ) * t = (k + 1 : ℝ) * t - t / 2 := by ring
      have h2 : (k + 3 / 2 : ℝ) * t = (k + 1 : ℝ) * t + t / 2 := by ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
    rw [hprod]
    have ha : ((k + 1 : ℕ) : ℝ) + 1 / 2 = k + 3 / 2 := by push_cast; ring
    rw [ha]; ring

private lemma abs_dirichletSinSum_le {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) (k : ℕ) :
    |dirichletSinSum k t| ≤ Real.pi / t := by
  have hsin_lb : t / Real.pi ≤ Real.sin (t / 2) := by
    have h := Real.mul_le_sin (by linarith : (0 : ℝ) ≤ t / 2) (by linarith : t / 2 ≤ Real.pi / 2)
    have heq : 2 / Real.pi * (t / 2) = t / Real.pi := by field_simp [Real.pi_ne_zero]
    rwa [heq] at h
  have hsin_pos : 0 < Real.sin (t / 2) := lt_of_lt_of_le (div_pos ht0 Real.pi_pos) hsin_lb
  have hmul : |2 * Real.sin (t / 2)| * |dirichletSinSum k t| ≤ 2 := by
    rw [← abs_mul, two_sin_half_mul_dirichletSinSum]
    calc |Real.cos (t / 2) - Real.cos ((k + 1 / 2 : ℝ) * t)|
        ≤ |Real.cos (t / 2)| + |Real.cos ((k + 1 / 2 : ℝ) * t)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  rw [abs_of_pos (mul_pos zero_lt_two hsin_pos)] at hmul
  have hle : |dirichletSinSum k t| ≤ 1 / Real.sin (t / 2) := by
    rw [le_div_iff₀ hsin_pos]; linarith
  calc |dirichletSinSum k t|
      ≤ 1 / Real.sin (t / 2) := hle
    _ ≤ 1 / (t / Real.pi) :=
        one_div_le_one_div_of_le (div_pos ht0 Real.pi_pos) hsin_lb
    _ = Real.pi / t := by field_simp [ht0.ne', Real.pi_ne_zero]

private lemma abel_sum_sin_div (M d : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.Ico M (M + d + 1), Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ) =
      dirichletSinSum (M + d + 1) t / (M + d + 1 : ℝ) -
        dirichletSinSum M t / (M + 1 : ℝ) +
        ∑ n ∈ Finset.Ico M (M + d),
          dirichletSinSum (n + 1) t * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by
  induction d with
  | zero =>
    have hdiff : Real.sin ((M + 1 : ℝ) * t) =
        dirichletSinSum (M + 1) t - dirichletSinSum M t := by
      simp [dirichletSinSum, Finset.sum_range_succ]
    simp only [add_zero, Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.Ico_self,
      Finset.sum_empty, hdiff]
    ring
  | succ d ih =>
    have hstep : Finset.Ico M (M + (d + 1) + 1) =
        insert (M + d + 1) (Finset.Ico M (M + d + 1)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : M + d + 1 ∉ Finset.Ico M (M + d + 1) := by simp
    have hstep2 : Finset.Ico M (M + (d + 1)) =
        insert (M + d) (Finset.Ico M (M + d)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem2 : M + d ∉ Finset.Ico M (M + d) := by simp
    rw [hstep, Finset.sum_insert hnotmem, ih, hstep2, Finset.sum_insert hnotmem2]
    have hdiff : Real.sin (((M + d + 1 : ℕ) : ℝ) * t + t) =
        dirichletSinSum (M + d + 2) t - dirichletSinSum (M + d + 1) t := by
      have harg : ((M + d + 1 : ℕ) : ℝ) * t + t = (((M + d + 1 : ℕ) : ℝ) + 1) * t := by ring
      rw [harg]
      simp only [dirichletSinSum, Finset.sum_range_succ]
      ring
    have hsin : Real.sin (((M + d + 1 : ℕ) + 1 : ℝ) * t) =
        dirichletSinSum (M + (d + 1) + 1) t - dirichletSinSum (M + d + 1) t := by
      have harg : (((M + d + 1 : ℕ) : ℝ) + 1) * t = ((M + d + 1 : ℕ) : ℝ) * t + t := by ring
      rw [harg, hdiff]
      congr 1
    rw [hsin]
    have hcast1 : ((M + (d + 1) : ℕ) : ℝ) = (M : ℝ) + (d : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((M + d : ℕ) : ℝ) = (M : ℝ) + (d : ℝ) := by push_cast; ring
    push_cast
    ring

private lemma abs_sum_sin_div_le_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) (N : ℕ) :
    |∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ)| ≤ 1 + 2 * Real.pi := by
  let M : ℕ := min N ⌊1 / t⌋₊
  have hMN : M ≤ N := min_le_left _ _
  have hMfl : M ≤ ⌊1 / t⌋₊ := min_le_right _ _
  rw [← Finset.sum_range_add_sum_Ico _ hMN]
  have hhead : |∑ n ∈ Finset.range M, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ)| ≤ 1 := by
    calc |∑ n ∈ Finset.range M, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ)|
        ≤ ∑ n ∈ Finset.range M, |Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range M, t := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
          rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
          calc |Real.sin ((n + 1 : ℝ) * t)|
              ≤ |(n + 1 : ℝ) * t| := Real.abs_sin_le_abs
            _ = t * (n + 1 : ℝ) := by rw [abs_of_pos (mul_pos hn ht0)]; ring
      _ = (M : ℝ) * t := by simp
      _ ≤ (⌊1 / t⌋₊ : ℝ) * t := by
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMfl) ht0.le
      _ ≤ (1 / t) * t :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) ht0.le
      _ = 1 := by field_simp [ht0.ne']
  have htail : |∑ n ∈ Finset.Ico M N, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ)| ≤ 2 * Real.pi := by
    by_cases hlt : M < N
    · have hMeq : M = ⌊1 / t⌋₊ := by
        dsimp only [M] at hlt ⊢
        exact min_eq_right (by omega)
      have hM_gt : 1 / t < (M : ℝ) + 1 := by
        rw [hMeq]; exact Nat.lt_floor_add_one (1 / t)
      have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hinv_le : 1 / ((M : ℝ) + 1) ≤ t := by
        rw [div_le_iff₀ hM1_pos]
        have h := (div_lt_iff₀ ht0).mp hM_gt
        linarith
      obtain ⟨d, hd⟩ : ∃ d : ℕ, N = M + d + 1 := ⟨N - M - 1, by omega⟩
      rw [hd, abel_sum_sin_div M d t]
      set B : ℝ := Real.pi / t
      have hB : 0 ≤ B := by positivity
      have htel : ∑ n ∈ Finset.Ico M (M + d), (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) =
          1 / (M + 1 : ℝ) - 1 / (M + d + 1 : ℝ) := by
        clear hd hlt hMeq hM_gt hinv_le
        induction d with
        | zero => simp
        | succ d ihd =>
          have hstep : Finset.Ico M (M + (d + 1)) = insert (M + d) (Finset.Ico M (M + d)) := by
            ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hstep, Finset.sum_insert (by simp), ihd]
          push_cast; ring
      have hsum_bd : |∑ n ∈ Finset.Ico M (M + d),
          dirichletSinSum (n + 1) t * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))| ≤
          B * (1 / (M + 1 : ℝ) - 1 / (M + d + 1 : ℝ)) := by
        calc |∑ n ∈ Finset.Ico M (M + d),
                dirichletSinSum (n + 1) t * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))|
            ≤ ∑ n ∈ Finset.Ico M (M + d),
                |dirichletSinSum (n + 1) t * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.Ico M (M + d), B * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              have hdiff_nonneg : 0 ≤ 1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ) := by
                have h1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
                have h2 : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
                linarith [one_div_le_one_div_of_le h1 h2]
              rw [abs_mul, abs_of_nonneg hdiff_nonneg]
              exact mul_le_mul_of_nonneg_right (abs_dirichletSinSum_le ht0 htpi (n + 1))
                hdiff_nonneg
          _ = B * ∑ n ∈ Finset.Ico M (M + d), (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by
              rw [Finset.mul_sum]
          _ = B * (1 / (M + 1 : ℝ) - 1 / (M + d + 1 : ℝ)) := by rw [htel]
      have hterm1 : |dirichletSinSum (M + d + 1) t / (M + d + 1 : ℝ)| ≤
          B / (M + d + 1 : ℝ) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (M + d + 1 : ℝ))]
        exact div_le_div_of_nonneg_right (abs_dirichletSinSum_le ht0 htpi _) (by positivity)
      have hterm2 : |dirichletSinSum M t / (M + 1 : ℝ)| ≤ B / (M + 1 : ℝ) := by
        rw [abs_div, abs_of_pos hM1_pos]
        exact div_le_div_of_nonneg_right (abs_dirichletSinSum_le ht0 htpi _) hM1_pos.le
      calc |dirichletSinSum (M + d + 1) t / (M + d + 1 : ℝ) -
              dirichletSinSum M t / (M + 1 : ℝ) +
              ∑ n ∈ Finset.Ico M (M + d),
                dirichletSinSum (n + 1) t * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))|
          ≤ |dirichletSinSum (M + d + 1) t / (M + d + 1 : ℝ) -
              dirichletSinSum M t / (M + 1 : ℝ)| +
            |∑ n ∈ Finset.Ico M (M + d),
              dirichletSinSum (n + 1) t * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))| := abs_add_le _ _
        _ ≤ (|dirichletSinSum (M + d + 1) t / (M + d + 1 : ℝ)| +
              |dirichletSinSum M t / (M + 1 : ℝ)|) +
            B * (1 / (M + 1 : ℝ) - 1 / (M + d + 1 : ℝ)) :=
            add_le_add (abs_sub _ _) hsum_bd
        _ ≤ (B / (M + d + 1 : ℝ) + B / (M + 1 : ℝ)) +
            B * (1 / (M + 1 : ℝ) - 1 / (M + d + 1 : ℝ)) := by linarith
        _ = 2 * B * (1 / ((M : ℝ) + 1)) := by ring
        _ ≤ 2 * B * t := mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 2 * Real.pi := by dsimp only [B]; field_simp [ht0.ne']
    · have hMeq : M = N := le_antisymm hMN (not_lt.mp hlt)
      rw [hMeq, Finset.Ico_self, Finset.sum_empty, abs_zero]
      positivity
  calc |∑ n ∈ Finset.range M, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ) +
          ∑ n ∈ Finset.Ico M N, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ)|
      ≤ |∑ n ∈ Finset.range M, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ)| +
          |∑ n ∈ Finset.Ico M N, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ)| := abs_add_le _ _
    _ ≤ 1 + 2 * Real.pi := add_le_add hhead htail

private lemma abs_sum_sin_div_le (N : ℕ) (t : ℝ) :
    |∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ)| ≤ 1 + 2 * Real.pi := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let m : ℤ := ⌊t / (2 * Real.pi)⌋
  let u : ℝ := t - (m : ℝ) * (2 * Real.pi)
  have hu0 : 0 ≤ u := by
    have h := (le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi)))
    dsimp only [u, m]; linarith
  have hu2pi : u < 2 * Real.pi := by
    have h := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
    dsimp only [u, m]; linarith
  have hred : ∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ) =
      ∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * u) / (n + 1 : ℝ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    have harg : (n + 1 : ℝ) * t =
        (n + 1 : ℝ) * u + (((n + 1 : ℕ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [u]; push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  rw [hred]
  by_cases hu_zero : u = 0
  · simp only [hu_zero, mul_zero, Real.sin_zero, zero_div, Finset.sum_const_zero, abs_zero]
    positivity
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
    rcases lt_trichotomy u Real.pi with hlt | heq | hgt
    · exact abs_sum_sin_div_le_of_mem_Ioo hu_pos hlt N
    · have hzero : ∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * u) / (n + 1 : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        rw [heq, show (n + 1 : ℝ) * Real.pi = ((n + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi, zero_div]
      rw [hzero, abs_zero]; positivity
    · let v : ℝ := 2 * Real.pi - u
      have hv0 : 0 < v := by dsimp only [v]; linarith
      have hvpi : v < Real.pi := by dsimp only [v]; linarith
      have hneg : ∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * u) / (n + 1 : ℝ) =
          -∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * v) / (n + 1 : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hsin : Real.sin ((n + 1 : ℝ) * u) = -Real.sin ((n + 1 : ℝ) * v) := by
          have harg : (n + 1 : ℝ) * u =
              -((n + 1 : ℝ) * v) + (((n + 1 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
            dsimp only [v]; push_cast; ring
          rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg]
        rw [hsin]; ring
      rw [hneg, abs_neg]
      exact abs_sum_sin_div_le_of_mem_Ioo hv0 hvpi N

/-- Uniform Gibbs bound on the partial sums of the Fourier sine series of `f(x) = x` (Eq. (48)):
`|∑_{n=0}^{N-1} sawtoothFourierTerm n x| ≤ 2 (1 + 2π)` for all `N : ℕ` and `x : ℝ`. -/
theorem abs_sum_sawtoothFourierTerm_le (N : ℕ) (x : ℝ) :
    |∑ n ∈ Finset.range N, sawtoothFourierTerm n x| ≤ 2 * (1 + 2 * Real.pi) := by
  have heq : ∑ n ∈ Finset.range N, sawtoothFourierTerm n x =
      2 * ∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * (Real.pi - x)) / (n + 1 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsin : Real.sin ((n + 1 : ℝ) * (Real.pi - x)) =
        (-1 : ℝ) ^ n * Real.sin ((n + 1 : ℝ) * x) := by
      have harg : (n + 1 : ℝ) * (Real.pi - x) =
          ((n + 1 : ℕ) : ℝ) * Real.pi - (n + 1 : ℝ) * x := by push_cast; ring
      rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_sub,
        pow_succ (-1 : ℝ) n]
      ring
    dsimp only [sawtoothFourierTerm]; rw [hsin]; ring
  rw [heq, abs_mul, abs_of_pos zero_lt_two]
  exact mul_le_mul_of_nonneg_left (abs_sum_sin_div_le N (Real.pi - x)) zero_le_two

/-- Almost-everywhere convergence of the Fourier sine series to `periodicSawtooth` on `ℝ`. -/
theorem tendsto_sum_sawtoothFourierTerm_ae :
    ∀ᵐ x ∂volume, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, sawtoothFourierTerm n x)
      atTop (𝓝 (periodicSawtooth x)) := by
  have hcount : (Set.range (fun m : ℤ ↦ (2 * (m : ℝ) - 1) * Real.pi)).Countable :=
    Set.countable_range _
  have hnull : volume (Set.range (fun m : ℤ ↦ (2 * (m : ℝ) - 1) * Real.pi)) = 0 :=
    hcount.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  have hm := periodicSawtooth_mem_Ico x
  have hne : periodicSawtooth x ≠ -Real.pi := by
    intro hpi
    apply hx
    refine ⟨⌊(x + Real.pi) / (2 * Real.pi)⌋, ?_⟩
    unfold periodicSawtooth at hpi
    linarith
  have hgt : -Real.pi < periodicSawtooth x := lt_of_le_of_ne hm.1 (Ne.symm hne)
  have hper : ∀ n : ℕ, sawtoothFourierTerm n x = sawtoothFourierTerm n (periodicSawtooth x) := by
    intro n
    dsimp only [sawtoothFourierTerm]
    congr 2
    have harg : (n + 1 : ℝ) * x =
        (n + 1 : ℝ) * periodicSawtooth x +
          (((n + 1 : ℕ) * ⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      unfold periodicSawtooth; push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  simp_rw [hper]
  exact tendsto_sum_sawtoothFourierTerm hgt hm.2

/-- Weak-* convergence in `𝓢'(ℝ, ℂ)` of the Fourier sine series of `f(x) = x` to
`periodicSawtoothDist` (Eq. (48)). -/
theorem tendsto_sum_sawtoothDist (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, sawtoothModeDist n φ)
      atTop (𝓝 (periodicSawtoothDist φ)) := by
  have hint_term : ∀ n : ℕ, Integrable (fun x : ℝ ↦ (sawtoothFourierTerm n x : ℂ) * φ x) :=
    fun n ↦ by
      refine integrable_bounded_mul_schwartz (C := 2)
        (by unfold sawtoothFourierTerm; fun_prop :
          Continuous fun x : ℝ ↦ sawtoothFourierTerm n x).aestronglyMeasurable
        (fun x ↦ ?_) φ
      dsimp only [sawtoothFourierTerm]
      have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_pow, abs_neg, abs_one,
        one_pow, mul_one, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
      calc 2 * |Real.sin ((n + 1 : ℝ) * x)| / (n + 1 : ℝ)
          ≤ 2 * 1 / 1 :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) zero_le_two) zero_lt_one hn
        _ = 2 := by norm_num
  have hcont_sum : ∀ N : ℕ, Continuous fun x : ℝ ↦ ∑ n ∈ Finset.range N, sawtoothFourierTerm n x :=
    fun N ↦ by
      induction N with
      | zero => simp [continuous_const]
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (by unfold sawtoothFourierTerm; fun_prop)
  have hint_sum : ∀ N : ℕ,
      Integrable (fun x : ℝ ↦ ((∑ n ∈ Finset.range N, sawtoothFourierTerm n x : ℝ) : ℂ) * φ x) :=
    fun N ↦ integrable_bounded_mul_schwartz (hcont_sum N).aestronglyMeasurable
      (abs_sum_sawtoothFourierTerm_le N) φ
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, sawtoothModeDist n φ =
      ∫ x : ℝ, ((∑ n ∈ Finset.range N, sawtoothFourierTerm n x : ℝ) : ℂ) * φ x := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, sawtoothModeDist_apply,
        ← integral_add (hint_sum k) (hint_term k)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Finset.sum_range_succ, Complex.ofReal_add, add_mul]
  simp_rw [hsum, periodicSawtoothDist_apply]
  refine tendsto_integral_of_dominated_convergence
    (fun x : ℝ ↦ (2 * (1 + 2 * Real.pi)) * ‖φ x‖) ?_
    ((φ.integrable (μ := volume)).norm.const_mul _) ?_ ?_
  · intro N
    exact (Complex.continuous_ofReal.comp (hcont_sum N)).aestronglyMeasurable.mul
      φ.continuous.aestronglyMeasurable
  · intro N
    filter_upwards with x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_sum_sawtoothFourierTerm_le N x) (norm_nonneg _)
  · filter_upwards [tendsto_sum_sawtoothFourierTerm_ae] with x hx
    exact ((Complex.continuous_ofReal.tendsto _).comp hx).mul tendsto_const_nhds

/-! ### Half-derivative of the sawtooth wave in `𝒵'(ℝ, ℂ)` (Eqs. (49)–(50)) -/

/-- The `n`-th term `√2 (-1)^n (sin((n + 1) x) + cos((n + 1) x)) / √(n + 1)` of the
half-derivative series of `f(x) = x` (Eq. (50)). -/
def sawtoothHalfDerivTerm (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * (-1 : ℝ) ^ n *
    (Real.sin ((n + 1 : ℝ) * x) + Real.cos ((n + 1 : ℝ) * x)) / Real.sqrt (n + 1 : ℝ)

/-- Termwise half-derivative identity for the Fourier sine series of `f(x) = x` in `𝒵'(ℝ, ℂ)`
(Eq. (50)). -/
theorem lizorkinDistFracDeriv_half_sawtoothTerm (n : ℕ) :
    lizorkinDistFracDeriv (1 / 2)
        (TemperedDistribution.toLizorkin
          (((2 * (-1 : ℝ) ^ n / (n + 1 : ℝ) : ℝ) : ℂ) • sinPlaneWave (n + 1 : ℝ))) =
      (((Real.sqrt 2 * (-1 : ℝ) ^ n / Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ)) •
        (TemperedDistribution.toLizorkin (sinPlaneWave (n + 1 : ℝ)) +
          TemperedDistribution.toLizorkin (cosPlaneWave (n + 1 : ℝ))) := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [map_smul, map_smul, lizorkinDistFracDeriv_half_sinPlaneWave hn, smul_smul,
    ← Complex.ofReal_mul, add_comm (TemperedDistribution.toLizorkin (cosPlaneWave _))]
  congr 1
  have hsqrt : Real.sqrt ((n + 1 : ℝ) / 2) = Real.sqrt (n + 1 : ℝ) / Real.sqrt 2 :=
    Real.sqrt_div hn.le 2
  have hn_sq : Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) = (n + 1 : ℝ) :=
    Real.mul_self_sqrt hn.le
  have h2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hn_ne : Real.sqrt (n + 1 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn
  rw [hsqrt]
  congr 1
  calc (2 * (-1 : ℝ) ^ n / (n + 1 : ℝ)) * (Real.sqrt (n + 1 : ℝ) / Real.sqrt 2)
      = (Real.sqrt 2 * Real.sqrt 2 * (-1 : ℝ) ^ n /
          (Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ))) *
          (Real.sqrt (n + 1 : ℝ) / Real.sqrt 2) := by rw [h2_sq, hn_sq]
    _ = Real.sqrt 2 * (-1 : ℝ) ^ n / Real.sqrt (n + 1 : ℝ) := by
          field_simp [h2_ne, hn_ne]

/-- Integral representation of the `n`-th half-derivative mode of `periodicSawtoothDist` on
`𝒵(ℝ, ℂ)`. -/
theorem lizorkinDistFracDeriv_half_sawtoothModeDist_apply (n : ℕ)
    (φ : SchwartzMap.lizorkinSubmodule ℝ) :
    lizorkinDistFracDeriv (1 / 2) (TemperedDistribution.toLizorkin (sawtoothModeDist n)) φ =
      ∫ x : ℝ, (sawtoothHalfDerivTerm n x : ℂ) * (φ : 𝓢(ℝ, ℂ)) x := by
  dsimp only [sawtoothModeDist]
  rw [lizorkinDistFracDeriv_half_sawtoothTerm n, smul_apply, add_apply,
    TemperedDistribution.toLizorkin_apply, TemperedDistribution.toLizorkin_apply,
    sinPlaneWave_apply, cosPlaneWave_apply, smul_eq_mul]
  have hint_s : Integrable (fun x : ℝ ↦ ((Real.sin ((n + 1 : ℝ) * x) : ℝ) : ℂ) *
      (φ : 𝓢(ℝ, ℂ)) x) :=
    integrable_bounded_mul_schwartz (C := 1) (by fun_prop : Continuous _).aestronglyMeasurable
      (fun x ↦ Real.abs_sin_le_one _) (φ : 𝓢(ℝ, ℂ))
  have hint_c : Integrable (fun x : ℝ ↦ ((Real.cos ((n + 1 : ℝ) * x) : ℝ) : ℂ) *
      (φ : 𝓢(ℝ, ℂ)) x) :=
    integrable_bounded_mul_schwartz (C := 1) (by fun_prop : Continuous _).aestronglyMeasurable
      (fun x ↦ Real.abs_cos_le_one _) (φ : 𝓢(ℝ, ℂ))
  rw [← integral_add hint_s hint_c, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [sawtoothHalfDerivTerm]; push_cast; ring

/-- Full periodic weak-* half-derivative of the sawtooth wave in `𝒵'(ℝ, ℂ)` (Eq. (50)):
`∑_{n=0}^{N-1} ⟨sawtoothHalfDerivTerm n, φ⟩ → ∂^{1/2} periodicSawtoothDist (φ)` for every
`φ ∈ 𝒵(ℝ, ℂ)`. -/
theorem tendsto_sum_lizorkinDistFracDeriv_half_sawtooth
    (φ : SchwartzMap.lizorkinSubmodule ℝ) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        ∫ x : ℝ, (sawtoothHalfDerivTerm n x : ℂ) * (φ : 𝓢(ℝ, ℂ)) x)
      atTop
      (𝓝 (lizorkinDistFracDeriv (1 / 2)
        (TemperedDistribution.toLizorkin periodicSawtoothDist) φ)) := by
  have hterm : ∀ n : ℕ,
      (∫ x : ℝ, (sawtoothHalfDerivTerm n x : ℂ) * (φ : 𝓢(ℝ, ℂ)) x) =
        sawtoothModeDist n ((lizorkinFracDerivAdjCLM (1 / 2) φ : SchwartzMap.lizorkinSubmodule ℝ) :
          𝓢(ℝ, ℂ)) := fun n ↦ by
    rw [← lizorkinDistFracDeriv_half_sawtoothModeDist_apply n φ, lizorkinDistFracDeriv_apply,
      TemperedDistribution.toLizorkin_apply]
  simp_rw [hterm]
  rw [lizorkinDistFracDeriv_apply, TemperedDistribution.toLizorkin_apply]
  exact tendsto_sum_sawtoothDist _

/-! ### Periodic extension of `g(x) = |x|` and its half-derivative (Eqs. (51)–(53)) -/

/-- The `2π`-periodic extension of `g(x) = |x|` from `[-π, π]`. -/
def periodicAbs (x : ℝ) : ℝ := |periodicSawtooth x|

/-- `periodicAbs x = |x|` on `[-π, π]`. -/
theorem periodicAbs_eq_abs {x : ℝ} (hx1 : -Real.pi ≤ x) (hx2 : x ≤ Real.pi) :
    periodicAbs x = |x| := by
  unfold periodicAbs
  rcases lt_or_eq_of_le hx2 with hlt | rfl
  · rw [periodicSawtooth_eq_self hx1 hlt]
  · have hpi : periodicSawtooth Real.pi = -Real.pi := by
      unfold periodicSawtooth
      have hdiv : (Real.pi + Real.pi) / (2 * Real.pi) = 1 := by field_simp [Real.pi_ne_zero]; ring
      rw [hdiv, Int.floor_one, Int.cast_one, one_mul]; ring
    rw [hpi, abs_neg]

/-- Uniform bound `|periodicAbs x| ≤ π`. -/
theorem abs_periodicAbs_le (x : ℝ) : |periodicAbs x| ≤ Real.pi := by
  unfold periodicAbs
  rw [abs_abs]
  exact abs_periodicSawtooth_le x

/-- The `2π`-periodic absolute-value tempered distribution in `𝓢'(ℝ, ℂ)`. -/
def periodicAbsDist : 𝓢'(ℝ, ℂ) :=
  boundedMeasurableToTempered periodicAbs Real.pi_pos.le
    (continuous_abs.measurable.comp measurable_periodicSawtooth).aestronglyMeasurable
    abs_periodicAbs_le

/-- Integral evaluation of `periodicAbsDist` on a Schwartz function `φ`. -/
@[simp]
theorem periodicAbsDist_apply (φ : 𝓢(ℝ, ℂ)) :
    periodicAbsDist φ = ∫ x : ℝ, (periodicAbs x : ℂ) * φ x := by rfl

/-- The `n`-th cosine term `-(4 / π) cos((2n + 1) x) / (2n + 1)^2` in the Fourier series of
`g(x) = |x|` on `[-π, π]` (repaired Eq. (52), indexed from `n = 0`). -/
def absFourierCosTerm (n : ℕ) (x : ℝ) : ℝ :=
  -(4 / Real.pi) * (Real.cos ((2 * n + 1 : ℝ) * x) / (2 * n + 1 : ℝ) ^ 2)

@[simp]
theorem absFourierCosTerm_def (n : ℕ) (x : ℝ) :
    absFourierCosTerm n x =
      -(4 / Real.pi) * (Real.cos ((2 * n + 1 : ℝ) * x) / (2 * n + 1 : ℝ) ^ 2) := by rfl

/-- The `n`-th cosine mode of `g(x) = |x|` as a tempered distribution in `𝓢'(ℝ, ℂ)`. -/
def absModeDist (n : ℕ) : 𝓢'(ℝ, ℂ) :=
  (((-(4 / Real.pi) / (2 * n + 1 : ℝ) ^ 2 : ℝ) : ℂ)) • cosPlaneWave (2 * n + 1 : ℝ)

/-- Integral evaluation of `absModeDist n`. -/
theorem absModeDist_apply (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    absModeDist n φ = ∫ x : ℝ, (absFourierCosTerm n x : ℂ) * φ x := by
  rw [absModeDist, smul_apply, cosPlaneWave_apply, smul_eq_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [absFourierCosTerm]; push_cast; ring

/-- Pointwise Fourier series of `g(x) = |x|` on `[-π, π]` (repaired Eq. (52)):
`|x| = π/2 - (4/π) ∑_{n=0}^∞ cos((2n + 1) x) / (2n + 1)^2`. -/
theorem hasSum_abs_fourier_series {x : ℝ} (hx1 : -Real.pi ≤ x) (hx2 : x ≤ Real.pi) :
    HasSum (fun n : ℕ ↦ absFourierCosTerm n x) (|x| - Real.pi / 2) := by
  suffices hnonneg : ∀ {y : ℝ}, 0 ≤ y → y ≤ Real.pi →
      HasSum (fun n : ℕ ↦ absFourierCosTerm n y) (y - Real.pi / 2) by
    by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0]; exact hnonneg hx0 hx2
    · have hnx0 : 0 ≤ -x := by linarith
      have hnxpi : -x ≤ Real.pi := by linarith
      rw [abs_of_neg (lt_of_not_ge hx0)]
      simpa [absFourierCosTerm, Real.cos_neg] using hnonneg hnx0 hnxpi
  intro y hy0 hypi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  have hy1 : y / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy0 (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  have hy2 : y / (2 * Real.pi) + 1 / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hy1.1], by
      have hle : y / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
      linarith⟩
  have hb2 : ∀ t : ℝ, Polynomial.eval t
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)) = t ^ 2 - t + 1 / 6 := by
    intro t
    rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1),
      bernoulli'_two, bernoulli_one, bernoulli_zero]
    simp; ring
  have hs1 : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * y))
      (y ^ 2 / 4 - Real.pi * y / 2 + Real.pi ^ 2 / 6) := by
    have h := hasSum_one_div_nat_pow_mul_cos one_ne_zero hy1
    rw [mul_one, hb2] at h
    convert h using 1
    · ext n; rw [show 2 * Real.pi * (n : ℝ) * (y / (2 * Real.pi)) = (n : ℝ) * y by
        field_simp [hpi_ne]]
    · simp only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_one]
      field_simp [hpi_ne]; ring
  have hs2 : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 * ((-1 : ℝ) ^ n * Real.cos ((n : ℝ) * y)))
      (y ^ 2 / 4 - Real.pi ^ 2 / 12) := by
    have h := hasSum_one_div_nat_pow_mul_cos one_ne_zero hy2
    rw [mul_one, hb2] at h
    convert h using 1
    · ext n
      have harg : 2 * Real.pi * (n : ℝ) * (y / (2 * Real.pi) + 1 / 2) =
          (n : ℝ) * y + (n : ℝ) * Real.pi := by field_simp [hpi_ne]
      rw [harg, Real.cos_add_nat_mul_pi]
    · simp only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_one]
      field_simp [hpi_ne]; ring
  let f : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * y) -
      1 / (n : ℝ) ^ 2 * ((-1 : ℝ) ^ n * Real.cos ((n : ℝ) * y))) / 2
  have hsub : HasSum f
      ((y ^ 2 / 4 - Real.pi * y / 2 + Real.pi ^ 2 / 6 - (y ^ 2 / 4 - Real.pi ^ 2 / 12)) / 2) :=
    (hs1.sub hs2).div_const 2
  have hodd_sub : HasSum (fun k : Set.range (fun m : ℕ ↦ 2 * m + 1) ↦ f k.1)
      ((y ^ 2 / 4 - Real.pi * y / 2 + Real.pi ^ 2 / 6 - (y ^ 2 / 4 - Real.pi ^ 2 / 12)) / 2) := by
    refine (hasSum_subtype_iff_of_support_subset (f := f) ?_).mpr hsub
    intro n hn
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exfalso
      have hev : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      simp only [Function.mem_support, ne_eq, f] at hn
      apply hn; rw [hev]; ring
    · exact ⟨m, rfl⟩
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun a b h ↦
    Nat.mul_left_cancel zero_lt_two (Nat.succ.inj h)
  have hodd : HasSum (fun m : ℕ ↦ Real.cos ((2 * m + 1 : ℝ) * y) / (2 * m + 1 : ℝ) ^ 2)
      ((y ^ 2 / 4 - Real.pi * y / 2 + Real.pi ^ 2 / 6 - (y ^ 2 / 4 - Real.pi ^ 2 / 12)) / 2) := by
    refine (((Equiv.ofInjective (fun m : ℕ ↦ 2 * m + 1) hinj).hasSum_iff).mpr hodd_sub).congr_fun
      fun m ↦ ?_
    have hodd_pow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    simp only [Function.comp_apply, Equiv.ofInjective_apply, f]; rw [hodd_pow]; push_cast; ring
  convert hodd.mul_left (-(4 / Real.pi)) using 1
  · ext m; dsimp only [absFourierCosTerm]
  · field_simp [hpi_ne]; ring

/-- Everywhere pointwise Fourier series of `periodicAbs` on `ℝ` (repaired Eq. (52)). -/
theorem hasSum_periodicAbs_fourier_series (x : ℝ) :
    HasSum (fun n : ℕ ↦ absFourierCosTerm n x) (periodicAbs x - Real.pi / 2) := by
  have hm := periodicSawtooth_mem_Ico x
  have hper : ∀ n : ℕ, absFourierCosTerm n x = absFourierCosTerm n (periodicSawtooth x) := by
    intro n
    dsimp only [absFourierCosTerm]
    congr 2
    have harg : (2 * n + 1 : ℝ) * x =
        (2 * n + 1 : ℝ) * periodicSawtooth x +
          (((2 * n + 1 : ℕ) * ⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      unfold periodicSawtooth; push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  simp_rw [hper]
  exact hasSum_abs_fourier_series hm.1 hm.2.le

/-- Uniform Weierstrass bound on the partial sums of the cosine series for `periodicAbs`. -/
theorem abs_sum_absFourierCosTerm_le (N : ℕ) (x : ℝ) :
    |∑ n ∈ Finset.range N, absFourierCosTerm n x| ≤ Real.pi / 2 := by
  have h0 : HasSum (fun n : ℕ ↦ -(absFourierCosTerm n 0)) (Real.pi / 2) := by
    simpa using (hasSum_abs_fourier_series (x := 0) (by linarith [Real.pi_pos])
      Real.pi_pos.le).neg
  have hnonneg : ∀ n : ℕ, 0 ≤ -(absFourierCosTerm n 0) := fun n ↦ by
    simp only [absFourierCosTerm, mul_zero, Real.cos_zero, neg_mul, neg_neg]
    positivity
  calc |∑ n ∈ Finset.range N, absFourierCosTerm n x|
      ≤ ∑ n ∈ Finset.range N, |absFourierCosTerm n x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N, -(absFourierCosTerm n 0) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        simp only [absFourierCosTerm, mul_zero, Real.cos_zero, neg_mul, neg_neg, abs_neg,
          abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi),
          abs_of_pos (by positivity : (0 : ℝ) < (2 * n + 1 : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)) (by positivity)
    _ ≤ Real.pi / 2 :=
        (h0.summable.sum_le_tsum (Finset.range N) (fun n _ ↦ hnonneg n)).trans_eq h0.tsum_eq

/-- Weak-* convergence in `𝓢'(ℝ, ℂ)` of the Fourier cosine series of `g(x) = |x|` to
`periodicAbsDist` (repaired Eq. (52)). -/
theorem tendsto_sum_periodicAbsDist (φ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun N : ℕ ↦ constDist ((Real.pi / 2 : ℝ) : ℂ) φ + ∑ n ∈ Finset.range N, absModeDist n φ)
      atTop (𝓝 (periodicAbsDist φ)) := by
  have hint_term : ∀ n : ℕ, Integrable (fun x : ℝ ↦ (absFourierCosTerm n x : ℂ) * φ x) :=
    fun n ↦ by
      refine integrable_bounded_mul_schwartz (C := 4 / Real.pi)
        (by unfold absFourierCosTerm; fun_prop :
          Continuous fun x : ℝ ↦ absFourierCosTerm n x).aestronglyMeasurable
        (fun x ↦ ?_) φ
      dsimp only [absFourierCosTerm]
      have hn : (1 : ℝ) ≤ (2 * n + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [abs_mul, abs_neg, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < (2 * n + 1 : ℝ) ^ 2)]
      calc 4 / Real.pi * (|Real.cos ((2 * n + 1 : ℝ) * x)| / (2 * n + 1 : ℝ) ^ 2)
          ≤ 4 / Real.pi * (1 / 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) zero_lt_one hn
        _ = 4 / Real.pi := by ring
  have hcont_sum : ∀ N : ℕ, Continuous fun x : ℝ ↦ ∑ n ∈ Finset.range N, absFourierCosTerm n x :=
    fun N ↦ by
      induction N with
      | zero => simp [continuous_const]
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (by unfold absFourierCosTerm; fun_prop)
  have hint_sum : ∀ N : ℕ,
      Integrable (fun x : ℝ ↦ ((∑ n ∈ Finset.range N, absFourierCosTerm n x : ℝ) : ℂ) * φ x) :=
    fun N ↦ integrable_bounded_mul_schwartz (hcont_sum N).aestronglyMeasurable
      (abs_sum_absFourierCosTerm_le N) φ
  have hsum_cos : ∀ N : ℕ, ∑ n ∈ Finset.range N, absModeDist n φ =
      ∫ x : ℝ, ((∑ n ∈ Finset.range N, absFourierCosTerm n x : ℝ) : ℂ) * φ x := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, absModeDist_apply,
        ← integral_add (hint_sum k) (hint_term k)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Finset.sum_range_succ, Complex.ofReal_add, add_mul]
  have hsum : ∀ N : ℕ,
      constDist ((Real.pi / 2 : ℝ) : ℂ) φ + ∑ n ∈ Finset.range N, absModeDist n φ =
        ∫ x : ℝ, (((Real.pi / 2 + ∑ n ∈ Finset.range N, absFourierCosTerm n x : ℝ) : ℂ)) *
          φ x := by
    intro N
    have hc : constDist ((Real.pi / 2 : ℝ) : ℂ) φ =
        ∫ x : ℝ, ((Real.pi / 2 : ℝ) : ℂ) * φ x := by
      rw [constDist_apply, ← integral_const_mul]
    rw [hc, hsum_cos N, ← integral_add
      (integrable_bounded_mul_schwartz (C := Real.pi / 2) aestronglyMeasurable_const
        (fun _ ↦ by rw [abs_of_pos (by positivity)]) φ) (hint_sum N)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.ofReal_add, add_mul]
  simp_rw [hsum, periodicAbsDist_apply]
  refine tendsto_integral_of_dominated_convergence
    (fun x : ℝ ↦ Real.pi * ‖φ x‖) ?_ ((φ.integrable (μ := volume)).norm.const_mul _) ?_ ?_
  · intro N
    exact (Complex.continuous_ofReal.comp
      (continuous_const.add (hcont_sum N))).aestronglyMeasurable.mul
      φ.continuous.aestronglyMeasurable
  · intro N
    filter_upwards with x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd : |Real.pi / 2 + ∑ n ∈ Finset.range N, absFourierCosTerm n x| ≤ Real.pi := by
      have h1 : |Real.pi / 2| = Real.pi / 2 := abs_of_pos (by positivity)
      have h2 := abs_sum_absFourierCosTerm_le N x
      have h3 := abs_add_le (Real.pi / 2) (∑ n ∈ Finset.range N, absFourierCosTerm n x)
      linarith
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  · filter_upwards with x
    have hpt : Tendsto (fun N : ℕ ↦ Real.pi / 2 + ∑ n ∈ Finset.range N, absFourierCosTerm n x)
        atTop (𝓝 (periodicAbs x)) := by
      convert (tendsto_const_nhds (x := Real.pi / 2)).add
        (hasSum_periodicAbs_fourier_series x).tendsto_sum_nat using 1
      congr 1; ring
    exact ((Complex.continuous_ofReal.tendsto _).comp hpt).mul tendsto_const_nhds

/-- The `n`-th term `-(4 / (π √2)) (cos((2n + 1) x) - sin((2n + 1) x)) / (√(2n + 1) (2n + 1))`
of the half-derivative series of `g(x) = |x|` (repaired Eq. (53)). -/
def absHalfDerivTerm (n : ℕ) (x : ℝ) : ℝ :=
  -(4 / (Real.pi * Real.sqrt 2)) *
    ((Real.cos ((2 * n + 1 : ℝ) * x) - Real.sin ((2 * n + 1 : ℝ) * x)) /
      (Real.sqrt (2 * n + 1 : ℝ) * (2 * n + 1 : ℝ)))

/-- Termwise half-derivative identity for the Fourier cosine series of `g(x) = |x|` in
`𝒵'(ℝ, ℂ)` (repaired Eq. (53)). -/
theorem lizorkinDistFracDeriv_half_absCosTerm (n : ℕ) :
    lizorkinDistFracDeriv (1 / 2)
        (TemperedDistribution.toLizorkin
          (((-(4 / Real.pi) / (2 * n + 1 : ℝ) ^ 2 : ℝ) : ℂ) • cosPlaneWave (2 * n + 1 : ℝ))) =
      (((-(4 / (Real.pi * Real.sqrt 2)) /
          (Real.sqrt (2 * n + 1 : ℝ) * (2 * n + 1 : ℝ)) : ℝ) : ℂ)) •
        (TemperedDistribution.toLizorkin (cosPlaneWave (2 * n + 1 : ℝ)) -
          TemperedDistribution.toLizorkin (sinPlaneWave (2 * n + 1 : ℝ))) := by
  have hn : (0 : ℝ) < (2 * n + 1 : ℝ) := by positivity
  rw [map_smul, map_smul, lizorkinDistFracDeriv_half_cosPlaneWave hn, smul_smul,
    ← Complex.ofReal_mul]; congr 1
  have hn_sq : Real.sqrt (2 * n + 1 : ℝ) * Real.sqrt (2 * n + 1 : ℝ) = (2 * n + 1 : ℝ) :=
    Real.mul_self_sqrt hn.le
  rw [Real.sqrt_div hn.le 2]; congr 1
  have hne : Real.sqrt (2 * n + 1 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn
  conv_lhs => rw [← hn_sq]
  field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, hne, Real.pi_ne_zero]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  rw [pow_succ, Real.sq_sqrt (by positivity)]

/-- Integral representation of the `n`-th half-derivative mode of `periodicAbsDist` on `𝒵(ℝ, ℂ)`. -/
theorem lizorkinDistFracDeriv_half_absModeDist_apply (n : ℕ)
    (φ : SchwartzMap.lizorkinSubmodule ℝ) :
    lizorkinDistFracDeriv (1 / 2) (TemperedDistribution.toLizorkin (absModeDist n)) φ =
      ∫ x : ℝ, (absHalfDerivTerm n x : ℂ) * (φ : 𝓢(ℝ, ℂ)) x := by
  dsimp only [absModeDist]
  rw [lizorkinDistFracDeriv_half_absCosTerm n, smul_apply, sub_apply,
    TemperedDistribution.toLizorkin_apply, TemperedDistribution.toLizorkin_apply,
    cosPlaneWave_apply, sinPlaneWave_apply, smul_eq_mul]
  have hint_c : Integrable (fun x : ℝ ↦ ((Real.cos ((2 * n + 1 : ℝ) * x) : ℝ) : ℂ) *
      (φ : 𝓢(ℝ, ℂ)) x) :=
    integrable_bounded_mul_schwartz (C := 1) (by fun_prop : Continuous _).aestronglyMeasurable
      (fun x ↦ Real.abs_cos_le_one _) (φ : 𝓢(ℝ, ℂ))
  have hint_s : Integrable (fun x : ℝ ↦ ((Real.sin ((2 * n + 1 : ℝ) * x) : ℝ) : ℂ) *
      (φ : 𝓢(ℝ, ℂ)) x) :=
    integrable_bounded_mul_schwartz (C := 1) (by fun_prop : Continuous _).aestronglyMeasurable
      (fun x ↦ Real.abs_sin_le_one _) (φ : 𝓢(ℝ, ℂ))
  rw [← integral_sub hint_c hint_s, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [absHalfDerivTerm]; push_cast; ring

/-- Full periodic weak-* half-derivative of `g(x) = |x|` in `𝒵'(ℝ, ℂ)` (repaired Eq. (53)):
`∑_{n=0}^{N-1} ⟨absHalfDerivTerm n, φ⟩ → ∂^{1/2} periodicAbsDist (φ)` for every `φ ∈ 𝒵(ℝ, ℂ)`.
The constant `π/2` term of Eq. (52) vanishes in `𝒵'(ℝ, ℂ)` by `toLizorkin_constDist_eq_zero`. -/
theorem tendsto_sum_lizorkinDistFracDeriv_half_periodicAbs
    (φ : SchwartzMap.lizorkinSubmodule ℝ) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        ∫ x : ℝ, (absHalfDerivTerm n x : ℂ) * (φ : 𝓢(ℝ, ℂ)) x)
      atTop
      (𝓝 (lizorkinDistFracDeriv (1 / 2)
        (TemperedDistribution.toLizorkin periodicAbsDist) φ)) := by
  have hconst0 : constDist ((Real.pi / 2 : ℝ) : ℂ)
      ((lizorkinFracDerivAdjCLM (1 / 2) φ : SchwartzMap.lizorkinSubmodule ℝ) : 𝓢(ℝ, ℂ)) = 0 := by
    have h := congrArg (fun u ↦ u (lizorkinFracDerivAdjCLM (1 / 2) φ))
      (toLizorkin_constDist_eq_zero ((Real.pi / 2 : ℝ) : ℂ))
    simpa [TemperedDistribution.toLizorkin_apply] using h
  have hterm : ∀ n : ℕ,
      (∫ x : ℝ, (absHalfDerivTerm n x : ℂ) * (φ : 𝓢(ℝ, ℂ)) x) =
        absModeDist n ((lizorkinFracDerivAdjCLM (1 / 2) φ : SchwartzMap.lizorkinSubmodule ℝ) :
          𝓢(ℝ, ℂ)) := fun n ↦ by
    rw [← lizorkinDistFracDeriv_half_absModeDist_apply n φ, lizorkinDistFracDeriv_apply,
      TemperedDistribution.toLizorkin_apply]
  have hseq : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ∫ x : ℝ, (absHalfDerivTerm n x : ℂ) * (φ : 𝓢(ℝ, ℂ)) x) =
        constDist ((Real.pi / 2 : ℝ) : ℂ)
          ((lizorkinFracDerivAdjCLM (1 / 2) φ : SchwartzMap.lizorkinSubmodule ℝ) : 𝓢(ℝ, ℂ)) +
          ∑ n ∈ Finset.range N,
            absModeDist n ((lizorkinFracDerivAdjCLM (1 / 2) φ : SchwartzMap.lizorkinSubmodule ℝ) :
              𝓢(ℝ, ℂ)) := fun N ↦ by
    rw [hconst0, zero_add]; simp_rw [hterm]
  simp_rw [hseq]
  rw [lizorkinDistFracDeriv_apply, TemperedDistribution.toLizorkin_apply]
  exact tendsto_sum_periodicAbsDist _

end Papers.arxiv_1912_11614

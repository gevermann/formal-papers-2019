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

public import Papers.arxiv_1912_11614.PowerTransforms
public import Papers.arxiv_1912_11614.QuantumStatistics
public import Papers.arxiv_1912_11614.FractionalExamples
public import Papers.arxiv_1912_11614.FractionalFourierSeries
public import Papers.arxiv_1912_11614.SincPowerIntegrals

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

This module records compiling counterexamples on genuine carriers for the mathematical
discrepancies identified in Cyril Belardinelli, *Generalized Fourier transform applied to
fractional derivatives and Quantum Statistics Distributions* (`arXiv:1912.11614v1`), together
with explicit links to the sharp repaired theorems proved in the main modules.

## Main declarations

* `Papers.arxiv_1912_11614.erratum1_halfIntPow_neg_freq_counterexample`: Section II.C,
  Eq. (19) — full-line symmetric Abel-damped integral of $x^{n + 1/2}$ vanishes for $k < 0$,
  disagreeing with $2\Gamma(n + 3/2)(ik)^{-n - 3/2}$ at $n = 0, k = -1$.
* `Papers.arxiv_1912_11614.bumpFreqTwo`,
  `Papers.arxiv_1912_11614.psiBumpFreqTwoSchwartz`,
  `Papers.arxiv_1912_11614.lizorkinBumpFreqTwo`,
  `Papers.arxiv_1912_11614.erratum2_half_deriv_cos_counterexample`,
  `Papers.arxiv_1912_11614.erratum2_half_deriv_sin_counterexample`: Section IV,
  Eq. (39) — second-iterate half-derivatives of $\cos(ax)$ and $\sin(ax)$ carry a
  factor $a$, disagreeing with $-\sin(ax)$ and $+\cos(ax)$ at $a = 2$ on an explicit non-zero
  Lizorkin test function.
* `Papers.arxiv_1912_11614.erratum3_heaviside_half_deriv_derivative_counterexample`:
  Section IV, Eq. (41) — derivative of $1/\sqrt{\pi x}$ at $x = 1$ is
  $-1/(2\sqrt{\pi}) \ne -2/\sqrt{\pi}$.
* `Papers.arxiv_1912_11614.erratum4_abs_fourier_series_lower_index_counterexample`: Section IV.A,
  Eqs. (52)–(53) — truncating the Fourier cosine series of $|x|$ to $n \ge 1$ omits the
  $n = 0$ mode and evaluates to $4/\pi \ne 0$ at $x = 0$.
* `Papers.arxiv_1912_11614.erratum5_halfLine_sinc_div_self_even_nonintegrable`: Section V.A,
  Eq. (60) & Appendix A, Eq. (A8) — $\sin^2(x)/x$ is not integrable on $(0, \infty)$,
  requiring $2 \le m \lor \mathrm{Odd}\ n$.
* `Papers.arxiv_1912_11614.erratum6_sin_cube_div_self_typo`: Section V.A, Eq. (61) —
  $\int_0^\infty \sin^3(x)/x\,\mathrm{d}x = \pi/4 \ne (\pi/4)\pi$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped Real RCLike SchwartzMap Topology

namespace Papers.arxiv_1912_11614

/-! ### Discrepancy 1: Half-integer power Fourier transform for `k < 0` (Section II.C, Eq. (19)) -/

/-- Counterexample to Eq. (19) for negative frequencies (`n = 0, k = -1`):
under symmetric Abel damping `exp(-ε |x|)`, the full-line integral converges to `0` as `ε → 0⁺`,
whereas the paper's unrestricted formula `2 Γ(3/2) (-i)^(-3/2)` is nonzero. -/
theorem erratum1_halfIntPow_neg_freq_counterexample :
    Tendsto
      (fun ε : ℝ ↦ ∫ x : ℝ,
        (x : ℂ) ^ ((0 : ℤ) + 1 / 2 : ℂ) *
          Complex.exp (-Complex.I * ((-1 : ℝ) : ℂ) * (x : ℂ) - (ε : ℂ) * ((|x| : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 0) ∧
    (2 * Complex.Gamma ((0 : ℤ) + 3 / 2 : ℂ) *
      (Complex.I * ((-1 : ℝ) : ℂ)) ^ (-(0 : ℤ) - 3 / 2 : ℂ) ≠ 0) := by
  refine ⟨tendsto_integral_halfIntPow_neg_freq (by norm_num) (by norm_num), ?_⟩
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_
  · have h32 : ((0 : ℤ) + 3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
    rw [h32, Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos (by norm_num)).ne'
  · rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h0, _⟩
    have : Complex.I * ((-1 : ℝ) : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    exact this h0

/-! ### Discrepancy 2: Missing factor `a` in `∂^{1/2}² cos`, `sin` (Section IV, Eq. (39)) -/

/-- Smooth radial bump centered at `2` supported in `(3/2, 5/2)` and equal to `1` on
`[7/4, 9/4]`. -/
def bumpFreqTwo : ContDiffBump (2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Smooth compactly supported Schwartz function in `Ψ(ℝ)` localized in `(3/2, 5/2)` with value
`1` at `k = 2`. -/
def psiBumpFreqTwoSchwartz : 𝓢(ℝ, ℂ) :=
  (bumpFreqTwo.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bumpFreqTwo.contDiff)

lemma psiBumpFreqTwo_mem_psiSubmodule :
    psiBumpFreqTwoSchwartz ∈ SchwartzMap.psiSubmodule ℝ := by
  refine SchwartzMap.mem_flatSubmodule_of_disjoint_tsupport
    (Set.disjoint_singleton_right.mpr fun h0 ↦ ?_)
  have hmem : (0 : ℝ) ∈ Metric.closedBall (2 : ℝ) (1 / 2) :=
    bumpFreqTwo.tsupport_eq ▸ closure_minimal
      ((Function.support_comp_subset Complex.ofReal_zero bumpFreqTwo).trans subset_closure)
      (isClosed_tsupport _) h0
  rw [Metric.mem_closedBall, Real.dist_eq] at hmem
  norm_num at hmem

private lemma psiBumpFreqTwo_apply (k : ℝ) :
    psiBumpFreqTwoSchwartz k = ((bumpFreqTwo k : ℝ) : ℂ) := rfl

private lemma psiBumpFreqTwo_two : psiBumpFreqTwoSchwartz 2 = 1 := by
  rw [psiBumpFreqTwo_apply,
    bumpFreqTwo.one_of_mem_closedBall
      (Metric.mem_closedBall_self (by dsimp [bumpFreqTwo]; norm_num)),
    Complex.ofReal_one]

private lemma psiBumpFreqTwo_neg_two : psiBumpFreqTwoSchwartz (-2) = 0 := by
  rw [psiBumpFreqTwo_apply]
  have hnot : (-2 : ℝ) ∉ Function.support bumpFreqTwo := by
    rw [bumpFreqTwo.support_eq, Metric.mem_ball, Real.dist_eq]
    dsimp [bumpFreqTwo]
    norm_num
  rw [Function.notMem_support.mp hnot, Complex.ofReal_zero]

/-- Explicit Lizorkin test function `φ ∈ 𝒵(ℝ)` whose physics-normalized Fourier transform is
`psiBumpFreqTwoSchwartz`, so `ℱ[φ](2) = 1` and `ℱ[φ](-2) = 0`. -/
def lizorkinBumpFreqTwo : SchwartzMap.lizorkinSubmodule ℝ :=
  ⟨SchwartzMap.fourierPhysInvCLM ℝ ℂ psiBumpFreqTwoSchwartz,
    SchwartzMap.mem_psiSubmodule_iff_fourierPhysInvCLM_mem_lizorkinSubmodule.mp
      psiBumpFreqTwo_mem_psiSubmodule⟩

private lemma expPlaneWave_lizorkinBumpFreqTwo (a : ℝ) :
    expPlaneWave a (lizorkinBumpFreqTwo : 𝓢(ℝ, ℂ)) = psiBumpFreqTwoSchwartz (-a) := by
  rw [expPlaneWave_apply]
  have hft : (SchwartzMap.fourierPhysCLM ℝ ℂ (lizorkinBumpFreqTwo : 𝓢(ℝ, ℂ))) (-a) =
      psiBumpFreqTwoSchwartz (-a) := by
    change (SchwartzMap.fourierPhysCLM ℝ ℂ
      (SchwartzMap.fourierPhysInvCLM ℝ ℂ psiBumpFreqTwoSchwartz)) (-a) = _
    rw [SchwartzMap.fourierPhysCLM_fourierPhysInvCLM]
  rw [← hft, SchwartzMap.fourierPhysCLM_apply_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  push_cast
  ring_nf

private lemma toLizorkin_cosPlaneWave_two_bump :
    TemperedDistribution.toLizorkin (cosPlaneWave 2) lizorkinBumpFreqTwo = (1 / 2 : ℂ) := by
  rw [TemperedDistribution.toLizorkin_apply, cosPlaneWave_def, smul_apply, add_apply, smul_eq_mul,
    expPlaneWave_lizorkinBumpFreqTwo 2, expPlaneWave_lizorkinBumpFreqTwo (-2),
    neg_neg, psiBumpFreqTwo_neg_two, psiBumpFreqTwo_two]
  ring

private lemma toLizorkin_sinPlaneWave_two_bump :
    TemperedDistribution.toLizorkin (sinPlaneWave 2) lizorkinBumpFreqTwo =
      -(1 / (2 * Complex.I) : ℂ) := by
  rw [TemperedDistribution.toLizorkin_apply, sinPlaneWave_def, smul_apply, sub_apply, smul_eq_mul,
    expPlaneWave_lizorkinBumpFreqTwo 2, expPlaneWave_lizorkinBumpFreqTwo (-2),
    neg_neg, psiBumpFreqTwo_neg_two, psiBumpFreqTwo_two]
  ring

/-- Counterexample to Eq. (39) at `a = 2`:
`∂^{1/2}(∂^{1/2} cos(2x)) = -2 sin(2x) ≠ -sin(2x)`, witnessed on `lizorkinBumpFreqTwo`. -/
theorem erratum2_half_deriv_cos_counterexample :
    lizorkinDistFracDeriv (1 / 2)
        (lizorkinDistFracDeriv (1 / 2)
          (TemperedDistribution.toLizorkin (cosPlaneWave 2))) lizorkinBumpFreqTwo ≠
      (-TemperedDistribution.toLizorkin (sinPlaneWave 2)) lizorkinBumpFreqTwo := by
  rw [lizorkinDistFracDeriv_half_half_cosPlaneWave (by norm_num), smul_apply,
    neg_apply, toLizorkin_sinPlaneWave_two_bump, smul_eq_mul]
  push_cast
  field_simp [Complex.I_ne_zero]
  norm_num

/-- Counterexample to Eq. (39) at `a = 2`:
`∂^{1/2}(∂^{1/2} sin(2x)) = 2 cos(2x) ≠ cos(2x)`, witnessed on `lizorkinBumpFreqTwo`. -/
theorem erratum2_half_deriv_sin_counterexample :
    lizorkinDistFracDeriv (1 / 2)
        (lizorkinDistFracDeriv (1 / 2)
          (TemperedDistribution.toLizorkin (sinPlaneWave 2))) lizorkinBumpFreqTwo ≠
      (TemperedDistribution.toLizorkin (cosPlaneWave 2)) lizorkinBumpFreqTwo := by
  rw [lizorkinDistFracDeriv_half_half_sinPlaneWave (by norm_num), smul_apply,
    toLizorkin_cosPlaneWave_two_bump, smul_eq_mul]
  push_cast
  norm_num

/-! ### Discrepancy 3: Derivative of `1 / √(π x)` (Section IV, Eq. (41)) -/

/-- Counterexample to Eq. (41) at `x = 1`:
`d/dx (1 / √(π x))|_{x = 1} = -1 / (2 √π) ≠ -2 / √π`. -/
theorem erratum3_heaviside_half_deriv_derivative_counterexample :
    deriv heavisideHalfDerivPos 1 = -(1 / (2 * Real.sqrt Real.pi)) ∧
      deriv heavisideHalfDerivPos 1 ≠ -(2 / Real.sqrt Real.pi) := by
  have hd := (hasDerivAt_heavisideHalfDerivPos (zero_lt_one : (0 : ℝ) < 1)).deriv
  rw [Real.one_rpow, mul_one] at hd
  refine ⟨hd, ?_⟩
  rw [hd]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  intro h
  have h2 : (1 : ℝ) / (2 * Real.sqrt Real.pi) = 2 / Real.sqrt Real.pi := by linarith
  field_simp [hsqrt] at h2
  linarith

/-! ### Discrepancy 4: Lower index in Fourier series of `|x|` (Section IV.A, Eqs. (52)–(53)) -/

/-- Counterexample to Eq. (52) at `x = 0`:
the true series indexed from `n = 0` sums to `|0| = 0`, whereas starting at `n = 1` omits the
`n = 0` term `-4/π` and evaluates to `4/π ≠ 0`. -/
theorem erratum4_abs_fourier_series_lower_index_counterexample :
    Real.pi / 2 + ∑' n : ℕ, absFourierCosTerm (n + 1) 0 = 4 / Real.pi ∧
      Real.pi / 2 + ∑' n : ℕ, absFourierCosTerm (n + 1) 0 ≠ |(0 : ℝ)| := by
  have hfull := hasSum_abs_fourier_series
    (by linarith [Real.pi_pos] : -Real.pi ≤ (0 : ℝ))
    (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi)
  rw [abs_zero, zero_sub] at hfull
  have hshift := (hasSum_nat_add_iff' 1).mpr hfull
  simp only [Finset.sum_range_one] at hshift
  have h0 : absFourierCosTerm 0 0 = -(4 / Real.pi) := by
    rw [absFourierCosTerm_def]
    norm_num
  rw [h0] at hshift
  have hval : Real.pi / 2 + ∑' n : ℕ, absFourierCosTerm (n + 1) 0 = 4 / Real.pi := by
    rw [hshift.tsum_eq]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, abs_zero]
  exact div_ne_zero four_ne_zero Real.pi_ne_zero

/-! ### Discrepancy 5: Divergence of `∫_0^∞ sin^n(x)/x^m dx` when `m = 1` and `n` is even -/

/-- Counterexample to Section V.A, Eq. (60) and Appendix A, Eq. (A8) at `n = 2, m = 1`:
`sin^2(x)/x` is non-negative and not Lebesgue-integrable on `(0, ∞)` (its integral diverges to
`+∞`), whereas Eq. (60)/(A8) omits `2l = n` (`l = 1`) and assigns the finite value
`(1 / 2) * log 2`. -/
theorem erratum5_halfLine_sinc_div_self_even_nonintegrable :
    ¬ IntegrableOn (fun x : ℝ ↦ Real.sin x ^ 2 / x) (Set.Ioi 0) := by
  intro hint
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc ((k : ℝ) * Real.pi + Real.pi / 4)
    ((k : ℝ) * Real.pi + 3 * Real.pi / 4)
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm)).symm
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hij' : (i + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have h1 : x ≤ (i : ℝ) * Real.pi + 3 * Real.pi / 4 := hxi.2
    have h2 : (j : ℝ) * Real.pi + Real.pi / 4 < x := hxj.1
    nlinarith [Real.pi_pos]
  have hsub : ∀ k : ℕ, I k ⊆ Set.Ioi 0 := by
    intro k x hx
    dsimp only [I] at hx
    simp only [Set.mem_Ioi]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (k : ℝ) * Real.pi + Real.pi / 4 < x := hx.1
    have h2 : (0 : ℝ) ≤ (k : ℝ) * Real.pi := mul_nonneg hk Real.pi_pos.le
    linarith [Real.pi_pos]
  have hmeas : ∀ k : ℕ, MeasurableSet (I k) := fun _ ↦ measurableSet_Ioc
  have hsum_int : Summable (fun k : ℕ ↦ ∫ x in I k, Real.sin x ^ 2 / x) :=
    (hasSum_integral_iUnion hmeas hdisj (hint.mono_set (Set.iUnion_subset hsub))).summable
  have hlower : ∀ k : ℕ, (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1)) ≤
      ∫ x in I k, Real.sin x ^ 2 / x := by
    intro k
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlen : ((k : ℝ) * Real.pi + 3 * Real.pi / 4) -
        ((k : ℝ) * Real.pi + Real.pi / 4) = Real.pi / 2 := by ring
    have hle_end : (k : ℝ) * Real.pi + Real.pi / 4 ≤ (k : ℝ) * Real.pi + 3 * Real.pi / 4 := by
      linarith
    have hconst : (∫ _ in I k, ((1 / 2 : ℝ) / (((k : ℝ) + 1) * Real.pi))) =
        (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1)) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hle_end), hlen, smul_eq_mul]
      field_simp [hpi.ne']
      norm_num
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp [I])) (hint.mono_set (hsub k))
      (hmeas k) fun x hx ↦ ?_
    have hxpos : 0 < x := hsub k hx
    have hxup : x ≤ ((k : ℝ) + 1) * Real.pi := by linarith [hx.2]
    have hsin : (1 / 2 : ℝ) ≤ Real.sin x ^ 2 := by
      have hshift : Real.sin x = (-1 : ℝ) ^ k * Real.sin (x - (k : ℝ) * Real.pi) := by
        have hx' : x = (x - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi := by ring
        conv_lhs => rw [hx', Real.sin_add_nat_mul_pi]
      have hsq : Real.sin x ^ 2 = Real.sin (x - (k : ℝ) * Real.pi) ^ 2 := by
        rw [hshift, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hsq]
      have ht1 : Real.pi / 4 ≤ x - (k : ℝ) * Real.pi := by linarith [hx.1]
      have ht2 : x - (k : ℝ) * Real.pi ≤ 3 * Real.pi / 4 := by linarith [hx.2]
      have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin (x - (k : ℝ) * Real.pi) := by
        by_cases hmid : x - (k : ℝ) * Real.pi ≤ Real.pi / 2
        · rw [← Real.sin_pi_div_four]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hmid ht1
        · push Not at hmid
          have hsym : Real.sin (x - (k : ℝ) * Real.pi) =
              Real.sin (Real.pi - (x - (k : ℝ) * Real.pi)) := (Real.sin_pi_sub _).symm
          rw [hsym, ← Real.sin_pi_div_four]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hsq2 : (Real.sqrt 2 / 2) ^ 2 ≤ Real.sin (x - (k : ℝ) * Real.pi) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_ge 2
      have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    exact div_le_div₀ (by positivity) hsin (by positivity) hxup
  have hharm : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlower hsum_int
  have hharm' : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
    convert hharm.mul_left 4 using 1
    ext k
    ring
  have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hharm'
  exact Real.not_summable_one_div_natCast hshift

/-! ### Discrepancy 6: Typographical extra factor `π` in Eq. (61) for `∫_0^∞ sin^3(x)/x dx` -/

/-- Counterexample to the printed RHS `(π/4) π` in Section V.A, Eq. (61):
`∫_0^∞ sin^3(x)/x dx = π/4 ≠ (π/4) π`. -/
theorem erratum6_sin_cube_div_self_typo :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x ^ 3 / x)
      atTop (𝓝 (Real.pi / 4)) ∧
    Real.pi / 4 ≠ (Real.pi / 4) * Real.pi := by
  refine ⟨tendsto_integral_sin_cube_div_self, ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt : 1 < Real.pi := by linarith [Real.two_le_pi]
  intro h
  nlinarith

end Papers.arxiv_1912_11614

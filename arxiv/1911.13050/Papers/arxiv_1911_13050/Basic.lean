module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ren, Cunhua Pan, Yansha Deng, Maged
   Elkashlan, Arumugam Nallanathan, "Joint Power and Blocklength Optimization for URLLC in a
   Factory Automation Scenario", arXiv:1911.13050 (v1), https://arxiv.org/abs/1911.13050.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.FiniteBlocklength.Dispersion
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.GaussianTail.SzarekWerner
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finite-Blocklength Rate, Error Probability, and Blocklength Energy Cost

This module establishes the foundational definitions and analytical API for Hong Ren, Cunhua Pan,
Yansha Deng, Maged Elkashlan, and Arumugam Nallanathan, *Joint Power and Blocklength Optimization
for URLLC in a Factory Automation Scenario* (`arXiv:1911.13050v1`), Section II and Section III.A:

1. **Normalized channel gains and finite-blocklength error probability**:
   `normChannelGain` ($\|\tilde h\|^2 / \sigma^2$), `fblArg` and `fblErr` (bridging the paper's
   normal-approximation formula `\label{dwfaref}` directly to the canonical
   `InformationTheory.fblNormalArgScalar` and `InformationTheory.fblDecodingError` carriers),
   continuity, strict SNR monotonicity, boundary limits, and unique SNR/power inversion.
2. **Gaussian quantile inversion and high-SNR ($V \approx 1$) approximation**:
   `qInv` ($Q^{-1}$), `highSnrArg`, `highSnrErr`, monotonicity in SNR and
   blocklength, and closed-form inversion `highSnrPower`.
3. **Minimum blocklength energy-cost function**:
   `energyCost` ($g(m) = (m/h)(2^{D/m} - 1)$), exact first and second derivatives (including the
   $1/h$ factor omitted in the paper's intermediate display), strict convexity, strict decrease
   on $(0, \infty)$, and finite-step stabilization of monotone bounded integer sequences.

## Main declarations

- `normChannelGain`, `normChannelGain_def`, `normChannelGain_pos`.
- `fblArg`, `fblArg_def`, `fblArg_eq_logb`, `fblArg_pos_iff`, `fblArg_nonneg_iff`,
  `strictMonoOn_fblArg_snr`, `continuousOn_fblArg_snr`, `tendsto_fblArg_snr_nhdsGT_zero`,
  `tendsto_fblArg_snr_atTop`.
- `fblErr`, `fblErr_def`, `fblErr_eq_gaussianQ`, `fblErr_pos`, `fblErr_lt_one`,
  `fblErr_lt_half_iff`, `fblErr_le_half_iff`, `strictAntiOn_fblErr_snr`,
  `continuousOn_fblErr_snr`, `tendsto_fblErr_snr_nhdsGT_zero`, `tendsto_fblErr_snr_atTop`,
  `exists_unique_power_eq_fblErr`, `exists_power_eq_fblErr_of_le`.
- `qInv`, `qInv_def`, `gaussianQ_qInv`, `qInv_gaussianQ`, `qInv_pos_of_mem_Ioo`,
  `strictAntiOn_qInv`.
- `highSnrArg`, `highSnrArg_def`, `highSnrArg_eq_logb`, `highSnrErr`, `highSnrErr_def`,
  `highSnrErr_pos`, `highSnrErr_lt_one`, `highSnrErr_lt_half_iff`, `highSnrErr_le_half_iff`,
  `strictMonoOn_highSnrArg_snr`, `strictAntiOn_highSnrErr_snr`,
  `strictMonoOn_highSnrArg_blocklength`, `strictAntiOn_highSnrErr_blocklength`,
  `highSnrPower`, `highSnrPower_def`, `highSnrPower_pos`, `highSnrErr_eq_iff_eq_highSnrPower`,
  `highSnrErr_le_iff_highSnrPower_le`.
- `energyCost`, `energyCost_def`, `energyCost_pos`, `hasDerivAt_energyCost`,
  `hasDerivAt_deriv_energyCost`, `strictConvexOn_energyCost`, `strictAntiOn_energyCost`,
  `tendsto_energyCost_nhdsGT_zero`.
- `exists_eq_succ_of_monotone_le`.

## Source correspondence

From `arXiv:1911.13050v1`:
- Section II: `normChannelGain`, `fblArg`, `fblErr`.
- Section III.A: `energyCost`,
  `hasDerivAt_energyCost`, `hasDerivAt_deriv_energyCost`, `strictConvexOn_energyCost`,
  `strictAntiOn_energyCost`, `highSnrArg`, `highSnrErr`, `exists_eq_succ_of_monotone_le`.
- Section IV: `highSnrPower`, `highSnrErr_eq_iff_eq_highSnrPower`.

## Formalization notes

- Lines 213--215 omit the leading factor $1/h_1$ from the formulas for $g'(m_1)$ and $g''(m_1)$
  when differentiating $g(m_1) = (m_1/h_1)(2^{D/m_1} - 1)$. Here `hasDerivAt_energyCost` and
  `hasDerivAt_deriv_energyCost` include the exact factor $1/h$.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_13050

open Filter Set PaperLib
open scoped Topology

/-! ### Normalized Channel Gains -/

/-- Normalized channel power gain $h = |\tilde h|^2 / \sigma^2$ for complex fading coefficient
$\tilde h \in \mathbb{C}$ and noise variance $\sigma^2 \in \mathbb{R}$. -/
def normChannelGain (hTil : ℂ) (σSq : ℝ) : ℝ :=
  ‖hTil‖ ^ 2 / σSq

/-- Defining formula for `normChannelGain`. -/
theorem normChannelGain_def (hTil : ℂ) (σSq : ℝ) :
    normChannelGain hTil σSq = ‖hTil‖ ^ 2 / σSq := by
  rw [normChannelGain]

/-- Normalized channel gain is strictly positive for nonzero fading and positive noise
variance. -/
theorem normChannelGain_pos {hTil : ℂ} {σSq : ℝ} (hh : hTil ≠ 0) (hσ : 0 < σSq) :
    0 < normChannelGain hTil σSq :=
  div_pos (sq_pos_of_pos (norm_pos_iff.mpr hh)) hσ

/-! ### Finite-Blocklength Normal-Approximation Argument and Error Probability -/

/-- Normal-approximation standardized argument $f(\gamma, m, D)$ from `\label{dwfaref}`, expressed
via `InformationTheory.fblNormalArgScalar` at blocklength $m$, SNR $\gamma$, and rate $D/m$. -/
def fblArg (γ m D : ℝ) : ℝ :=
  InformationTheory.fblNormalArgScalar m γ (D / m)

/-- Defining formula for `fblArg`. -/
theorem fblArg_def (γ m D : ℝ) :
    fblArg γ m D = InformationTheory.fblNormalArgScalar m γ (D / m) := by
  rw [fblArg]

/-- Base-2 form of `fblArg`, matching $\ln 2 \sqrt{m / V(\gamma)} (\log_2(1 + \gamma) - D / m)$
for $m > 0$ and $\gamma > 0$. -/
theorem fblArg_eq_logb {γ m : ℝ} (D : ℝ) (hm : 0 < m) (hγ : 0 < γ) :
    fblArg γ m D =
      Real.log 2 * Real.sqrt (m / InformationTheory.channelDispersion γ) *
        (Real.logb 2 (1 + γ) - D / m) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hV : 0 ≤ InformationTheory.channelDispersion γ :=
    InformationTheory.channelDispersion_nonneg hγ.le
  rw [fblArg_def, InformationTheory.fblNormalArgScalar_def, Real.sqrt_div hm.le, Real.logb]
  have hdiff : Real.log (1 + γ) - (D / m) * Real.log 2 =
      Real.log 2 * (Real.log (1 + γ) / Real.log 2 - D / m) := by
    field_simp [hlog2]
  rw [hdiff]
  ring

/-- `fblArg γ m D` is strictly positive iff $D / m < \log_2(1 + \gamma)$, for $m > 0$ and
$\gamma > 0$. -/
theorem fblArg_pos_iff {γ m D : ℝ} (hm : 0 < m) (hγ : 0 < γ) :
    0 < fblArg γ m D ↔ D / m < Real.logb 2 (1 + γ) := by
  rw [fblArg_eq_logb D hm hγ]
  have hVpos : 0 < InformationTheory.channelDispersion γ :=
    InformationTheory.channelDispersion_pos hγ
  have hfac : 0 < Real.log 2 * Real.sqrt (m / InformationTheory.channelDispersion γ) :=
    mul_pos (Real.log_pos one_lt_two) (Real.sqrt_pos.mpr (div_pos hm hVpos))
  rw [mul_pos_iff_of_pos_left hfac, sub_pos]

/-- `fblArg γ m D` is nonnegative iff $D / m \le \log_2(1 + \gamma)$, for $m > 0$ and
$\gamma > 0$. -/
theorem fblArg_nonneg_iff {γ m D : ℝ} (hm : 0 < m) (hγ : 0 < γ) :
    0 ≤ fblArg γ m D ↔ D / m ≤ Real.logb 2 (1 + γ) := by
  rw [fblArg_eq_logb D hm hγ]
  have hVpos : 0 < InformationTheory.channelDispersion γ :=
    InformationTheory.channelDispersion_pos hγ
  have hfac : 0 < Real.log 2 * Real.sqrt (m / InformationTheory.channelDispersion γ) :=
    mul_pos (Real.log_pos one_lt_two) (Real.sqrt_pos.mpr (div_pos hm hVpos))
  rw [mul_nonneg_iff_of_pos_left hfac, sub_nonneg]

/-- For $m > 0$ and $D \ge 0$, `γ ↦ fblArg γ m D` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_fblArg_snr {m D : ℝ} (hm : 0 < m) (hD : 0 ≤ D) :
    StrictMonoOn (fun γ ↦ fblArg γ m D) (Ioi 0) :=
  InformationTheory.strictMonoOn_fblNormalArgScalar_snr hm (div_nonneg hD hm.le)

/-- For any $m, D \in \mathbb{R}$, `γ ↦ fblArg γ m D` is continuous on $(0, \infty)$. -/
theorem continuousOn_fblArg_snr (m D : ℝ) :
    ContinuousOn (fun γ ↦ fblArg γ m D) (Ioi 0) := fun _ hγ ↦
  (InformationTheory.hasDerivAt_fblNormalArgScalar_snr m (D / m)
    (mem_Ioi.mp hγ)).continuousAt.continuousWithinAt

/-- As $\gamma \to 0^+$, `fblArg γ m D → -∞` whenever $m > 0$ and $D > 0$. -/
theorem tendsto_fblArg_snr_nhdsGT_zero {m D : ℝ} (hm : 0 < m) (hD : 0 < D) :
    Tendsto (fun γ ↦ fblArg γ m D) (𝓝[>] 0) atBot := by
  have hlog : Tendsto (fun γ : ℝ ↦ Real.log (1 + γ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun γ : ℝ ↦ 1 + γ) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun γ : ℝ ↦ 1 + γ) 0 := continuousAt_const.add continuousAt_id
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h2
    exact h2
  have hsub : Tendsto (fun γ : ℝ ↦ Real.log (1 + γ) - (D / m) * Real.log 2)
      (𝓝[>] 0) (𝓝 (0 - (D / m) * Real.log 2)) :=
    hlog.sub tendsto_const_nhds
  have hnum_lim : Tendsto (fun γ : ℝ ↦ Real.sqrt m * (Real.log (1 + γ) - (D / m) * Real.log 2))
      (𝓝[>] 0) (𝓝 (-(Real.sqrt m * ((D / m) * Real.log 2)))) := by
    simpa [zero_sub, mul_neg] using hsub.const_mul (Real.sqrt m)
  have hnum_neg : -(Real.sqrt m * ((D / m) * Real.log 2)) < 0 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsqrtm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
    exact neg_lt_zero.mpr (mul_pos hsqrtm (mul_pos (div_pos hD hm) hlog2))
  have hden_lim : Tendsto (fun γ : ℝ ↦ Real.sqrt (InformationTheory.channelDispersion γ))
      (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun γ : ℝ ↦ Real.sqrt (InformationTheory.channelDispersion γ)) 0 :=
        ((InformationTheory.hasDerivAt_channelDispersion (by norm_num)).continuousAt).sqrt
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact Real.sqrt_pos.mpr (InformationTheory.channelDispersion_pos hγ)
  exact (Tendsto.neg_mul_atTop hnum_neg hnum_lim hden_lim.inv_tendsto_nhdsGT_zero).congr
    fun γ ↦ by simp [fblArg_def, InformationTheory.fblNormalArgScalar_def, div_eq_mul_inv]

/-- As $\gamma \to +\infty$, `fblArg γ m D → +∞` whenever $m > 0$. -/
theorem tendsto_fblArg_snr_atTop {m : ℝ} (D : ℝ) (hm : 0 < m) :
    Tendsto (fun γ ↦ fblArg γ m D) atTop atTop := by
  have hsqrtm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hnum : Tendsto (fun γ : ℝ ↦ Real.sqrt m * (Real.log (1 + γ) - (D / m) * Real.log 2))
      atTop atTop := by
    have h1p : Tendsto (fun γ : ℝ ↦ 1 + γ) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    have hlog : Tendsto (fun γ : ℝ ↦ Real.log (1 + γ)) atTop atTop :=
      Real.tendsto_log_atTop.comp h1p
    have hsub : Tendsto (fun γ : ℝ ↦ Real.log (1 + γ) - (D / m) * Real.log 2) atTop atTop := by
      simpa [sub_eq_add_neg] using
        hlog.atTop_add (tendsto_const_nhds (x := -((D / m) * Real.log 2)))
    exact hsub.const_mul_atTop hsqrtm
  refine tendsto_atTop_mono' atTop ?_ hnum
  filter_upwards [eventually_gt_atTop 0, hnum.eventually_ge_atTop 0] with γ hγ hpos
  have hVpos : 0 < Real.sqrt (InformationTheory.channelDispersion γ) :=
    Real.sqrt_pos.mpr (InformationTheory.channelDispersion_pos hγ)
  have hVle : Real.sqrt (InformationTheory.channelDispersion γ) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (InformationTheory.channelDispersion_lt_one hγ).le
  rw [fblArg_def, InformationTheory.fblNormalArgScalar_def]
  exact le_div_self hpos hVpos hVle

/-- Finite-blocklength decoding error probability $\varepsilon = Q(f(\gamma, m, D))$ from
`\label{dwfaref}`, expressed via `InformationTheory.fblDecodingError`. -/
def fblErr (γ m D : ℝ) : ℝ :=
  InformationTheory.fblDecodingError m (fun _ : Fin 1 ↦ γ) (D / m)

/-- Defining formula for `fblErr`. -/
theorem fblErr_def (γ m D : ℝ) :
    fblErr γ m D = InformationTheory.fblDecodingError m (fun _ : Fin 1 ↦ γ) (D / m) := by
  rw [fblErr]

/-- Representation of `fblErr` via `ProbabilityTheory.gaussianQ` and `fblArg`. -/
theorem fblErr_eq_gaussianQ (γ m D : ℝ) :
    fblErr γ m D = ProbabilityTheory.gaussianQ (fblArg γ m D) := by
  simp [fblErr_def, InformationTheory.fblDecodingError_def,
    InformationTheory.fblNormalArg_const Nat.one_pos, fblArg_def]

/-- Decoding error probability `fblErr` is strictly positive everywhere. -/
theorem fblErr_pos (γ m D : ℝ) : 0 < fblErr γ m D :=
  InformationTheory.fblDecodingError_pos _ _ _

/-- Decoding error probability `fblErr` is strictly less than $1$ everywhere. -/
theorem fblErr_lt_one (γ m D : ℝ) : fblErr γ m D < 1 :=
  InformationTheory.fblDecodingError_lt_one _ _ _

/-- For $m > 0$ and $\gamma > 0$, `fblErr γ m D < 1 / 2` iff $D / m < \log_2(1 + \gamma)$. -/
theorem fblErr_lt_half_iff {γ m D : ℝ} (hm : 0 < m) (hγ : 0 < γ) :
    fblErr γ m D < 1 / 2 ↔ D / m < Real.logb 2 (1 + γ) := by
  rw [fblErr_eq_gaussianQ, ← ProbabilityTheory.gaussianQ_zero,
    ProbabilityTheory.strictAnti_gaussianQ.lt_iff_gt, fblArg_pos_iff hm hγ]

/-- For $m > 0$ and $\gamma > 0$, `fblErr γ m D ≤ 1 / 2` iff $D / m \le \log_2(1 + \gamma)$. -/
theorem fblErr_le_half_iff {γ m D : ℝ} (hm : 0 < m) (hγ : 0 < γ) :
    fblErr γ m D ≤ 1 / 2 ↔ D / m ≤ Real.logb 2 (1 + γ) := by
  rw [fblErr_eq_gaussianQ, ← ProbabilityTheory.gaussianQ_zero,
    ProbabilityTheory.strictAnti_gaussianQ.le_iff_ge, fblArg_nonneg_iff hm hγ]

/-- For $m > 0$ and $D \ge 0$, `γ ↦ fblErr γ m D` is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_fblErr_snr {m D : ℝ} (hm : 0 < m) (hD : 0 ≤ D) :
    StrictAntiOn (fun γ ↦ fblErr γ m D) (Ioi 0) :=
  InformationTheory.strictAntiOn_fblDecodingError_const_snr Nat.one_pos hm (div_nonneg hD hm.le)

/-- For any $m, D \in \mathbb{R}$, `γ ↦ fblErr γ m D` is continuous on $(0, \infty)$. -/
theorem continuousOn_fblErr_snr (m D : ℝ) :
    ContinuousOn (fun γ ↦ fblErr γ m D) (Ioi 0) := by
  have heq : (fun γ ↦ fblErr γ m D) = fun γ ↦ ProbabilityTheory.gaussianQ (fblArg γ m D) :=
    funext fun γ ↦ fblErr_eq_gaussianQ γ m D
  rw [heq]
  exact ProbabilityTheory.continuous_gaussianQ.comp_continuousOn (continuousOn_fblArg_snr m D)

/-- As $\gamma \to 0^+$, `fblErr γ m D → 1` whenever $m > 0$ and $D > 0$. -/
theorem tendsto_fblErr_snr_nhdsGT_zero {m D : ℝ} (hm : 0 < m) (hD : 0 < D) :
    Tendsto (fun γ ↦ fblErr γ m D) (𝓝[>] 0) (𝓝 1) := by
  have heq : (fun γ ↦ fblErr γ m D) = fun γ ↦ ProbabilityTheory.gaussianQ (fblArg γ m D) :=
    funext fun γ ↦ fblErr_eq_gaussianQ γ m D
  rw [heq]
  exact ProbabilityTheory.tendsto_gaussianQ_atBot.comp (tendsto_fblArg_snr_nhdsGT_zero hm hD)

/-- As $\gamma \to +\infty$, `fblErr γ m D → 0` whenever $m > 0$. -/
theorem tendsto_fblErr_snr_atTop {m : ℝ} (D : ℝ) (hm : 0 < m) :
    Tendsto (fun γ ↦ fblErr γ m D) atTop (𝓝 0) := by
  have heq : (fun γ ↦ fblErr γ m D) = fun γ ↦ ProbabilityTheory.gaussianQ (fblArg γ m D) :=
    funext fun γ ↦ fblErr_eq_gaussianQ γ m D
  rw [heq]
  exact ProbabilityTheory.tendsto_gaussianQ_atTop.comp (tendsto_fblArg_snr_atTop D hm)

/-- For positive channel gain $h > 0$, blocklength $m > 0$, packet size $D > 0$, and target
error probability $\varepsilon \in (0, 1)$, there exists a unique positive power $p > 0$
satisfying `fblErr (p * h) m D = ε`. -/
theorem exists_unique_power_eq_fblErr {h m D ε : ℝ} (hh : 0 < h) (hm : 0 < m) (hD : 0 < D)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃! p : ℝ, 0 < p ∧ fblErr (p * h) m D = ε := by
  have hcont : ContinuousOn (fun p : ℝ ↦ fblErr (p * h) m D) (Ioi 0) := by
    refine (continuousOn_fblErr_snr m D).comp (continuous_id.mul_const h).continuousOn ?_
    intro p hp
    exact mul_pos hp hh
  have hanti : StrictAntiOn (fun p : ℝ ↦ fblErr (p * h) m D) (Ioi 0) := by
    intro p₁ hp₁ p₂ hp₂ hlt
    exact strictAntiOn_fblErr_snr hm hD.le (mul_pos hp₁ hh) (mul_pos hp₂ hh)
      (mul_lt_mul_of_pos_right hlt hh)
  have ht0 : Tendsto (fun p : ℝ ↦ fblErr (p * h) m D) (𝓝[>] 0) (𝓝 1) := by
    have hmul : Tendsto (fun p : ℝ ↦ p * h) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun p : ℝ ↦ p * h) 0 := continuousAt_id.mul_const h
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact mul_pos hp hh
    exact (tendsto_fblErr_snr_nhdsGT_zero hm hD).comp hmul
  have htTop : Tendsto (fun p : ℝ ↦ fblErr (p * h) m D) atTop (𝓝 0) := by
    have hmul : Tendsto (fun p : ℝ ↦ p * h) atTop atTop :=
      tendsto_id.atTop_mul_const hh
    exact (tendsto_fblErr_snr_atTop D hm).comp hmul
  obtain ⟨p₁, hgt, hp₁_pos⟩ :=
    ((ht0.eventually (Ioi_mem_nhds hε1)).and self_mem_nhdsWithin).exists
  obtain ⟨p₂, hlt, hp₂_gt⟩ :=
    ((htTop.eventually (Iio_mem_nhds hε0)).and (eventually_gt_atTop p₁)).exists
  have hsub : Icc p₁ p₂ ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le hp₁_pos hx.1
  obtain ⟨p, hp_mem, hp_eq⟩ := intermediate_value_Icc' hp₂_gt.le (hcont.mono hsub)
    ⟨hlt.le, hgt.le⟩
  refine ⟨p, ⟨hsub hp_mem, hp_eq⟩, ?_⟩
  intro q ⟨hq_pos, hq_eq⟩
  exact hanti.injOn hq_pos (hsub hp_mem) (hq_eq.trans hp_eq.symm)

/-- If $p_{\mathrm{hi}} > 0$ already achieves `fblErr (p_hi * h) m D ≤ ε < 1`, then the unique
root $p^* > 0$ of `fblErr (p * h) m D = ε` satisfies $p^* \le p_{\mathrm{hi}}$. -/
theorem exists_power_eq_fblErr_of_le {h m D ε pHi : ℝ} (hh : 0 < h) (hm : 0 < m) (hD : 0 < D)
    (hpHi : 0 < pHi) (hε1 : ε < 1) (hle : fblErr (pHi * h) m D ≤ ε) :
    ∃ p : ℝ, 0 < p ∧ p ≤ pHi ∧ fblErr (p * h) m D = ε := by
  have hε0 : 0 < ε := lt_of_lt_of_le (fblErr_pos _ _ _) hle
  obtain ⟨p, ⟨hp_pos, hp_eq⟩, _⟩ := exists_unique_power_eq_fblErr hh hm hD hε0 hε1
  have hanti : StrictAntiOn (fun x : ℝ ↦ fblErr (x * h) m D) (Ioi 0) :=
    fun x₁ hx₁ x₂ hx₂ hlt ↦ strictAntiOn_fblErr_snr hm hD.le (mul_pos hx₁ hh) (mul_pos hx₂ hh)
      (mul_lt_mul_of_pos_right hlt hh)
  refine ⟨p, hp_pos, ?_, hp_eq⟩
  by_contra hgt
  push Not at hgt
  have hlt_err : fblErr (p * h) m D < fblErr (pHi * h) m D := hanti hpHi hp_pos hgt
  linarith

/-! ### Gaussian Quantile Inverse and High-SNR ($V \approx 1$) Approximation -/

/-- Inverse $Q^{-1}(\varepsilon)$ of the standard normal tail function
`ProbabilityTheory.gaussianQ`, defined via `-((gaussianReal 0 1).quantile ε)`. -/
def qInv (ε : ℝ) : ℝ :=
  -((ProbabilityTheory.gaussianReal 0 1).quantile ε)

/-- Defining formula for `qInv`. -/
theorem qInv_def (ε : ℝ) :
    qInv ε = -((ProbabilityTheory.gaussianReal 0 1).quantile ε) := by
  rw [qInv]

/-- Right-inverse property $Q(Q^{-1}(\varepsilon)) = \varepsilon$ for $\varepsilon \in (0, 1)$. -/
theorem gaussianQ_qInv {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ProbabilityTheory.gaussianQ (qInv ε) = ε := by
  rw [qInv_def]
  exact ProbabilityTheory.gaussianQ_neg_quantile_gaussianReal hε

/-- Left-inverse property $Q^{-1}(Q(x)) = x$ for every $x \in \mathbb{R}$. -/
theorem qInv_gaussianQ (x : ℝ) :
    qInv (ProbabilityTheory.gaussianQ x) = x := by
  apply ProbabilityTheory.strictAnti_gaussianQ.injective
  exact gaussianQ_qInv ⟨ProbabilityTheory.gaussianQ_pos x, ProbabilityTheory.gaussianQ_lt_one x⟩

/-- For $\varepsilon \in (0, 1/2)$, $Q^{-1}(\varepsilon) > 0$. -/
theorem qInv_pos_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Ioo 0 (1 / 2)) :
    0 < qInv ε := by
  rw [qInv_def, neg_pos]
  exact ProbabilityTheory.quantile_gaussianReal_zero_one_lt_zero hε

/-- `qInv` is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_qInv : StrictAntiOn qInv (Ioo 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  by_contra hle
  push Not at hle
  have hq : ProbabilityTheory.gaussianQ (qInv ε₂) ≤ ProbabilityTheory.gaussianQ (qInv ε₁) :=
    ProbabilityTheory.strictAnti_gaussianQ.antitone hle
  rw [gaussianQ_qInv hε₂, gaussianQ_qInv hε₁] at hq
  linarith

/-- High-SNR ($V \approx 1$) normal-approximation argument
$\tilde f(\gamma, m, D) = \ln 2 \sqrt{m}(\log_2(1 + \gamma) - D/m)
= \sqrt{m}(\ln(1 + \gamma) - (D/m)\ln 2)$ from `\label{sfreref}`. -/
def highSnrArg (γ m D : ℝ) : ℝ :=
  Real.sqrt m * (Real.log (1 + γ) - (D / m) * Real.log 2)

/-- Defining formula for `highSnrArg`. -/
theorem highSnrArg_def (γ m D : ℝ) :
    highSnrArg γ m D = Real.sqrt m * (Real.log (1 + γ) - (D / m) * Real.log 2) := by
  rw [highSnrArg]

/-- Base-2 form of `highSnrArg`, matching `\label{sfreref}`. -/
theorem highSnrArg_eq_logb (γ m D : ℝ) :
    highSnrArg γ m D = Real.log 2 * Real.sqrt m * (Real.logb 2 (1 + γ) - D / m) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [highSnrArg_def, Real.logb]
  field_simp [hlog2]

/-- High-SNR ($V \approx 1$) decoding error probability
$\tilde\varepsilon = Q(\tilde f(\gamma, m, D))$ from `\label{sfreref}`. -/
def highSnrErr (γ m D : ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ (highSnrArg γ m D)

/-- Defining formula for `highSnrErr`. -/
theorem highSnrErr_def (γ m D : ℝ) :
    highSnrErr γ m D = ProbabilityTheory.gaussianQ (highSnrArg γ m D) := by
  rw [highSnrErr]

/-- High-SNR decoding error probability is strictly positive everywhere. -/
theorem highSnrErr_pos (γ m D : ℝ) : 0 < highSnrErr γ m D :=
  ProbabilityTheory.gaussianQ_pos _

/-- High-SNR decoding error probability is strictly less than $1$ everywhere. -/
theorem highSnrErr_lt_one (γ m D : ℝ) : highSnrErr γ m D < 1 :=
  ProbabilityTheory.gaussianQ_lt_one _

/-- For $m > 0$, `highSnrErr γ m D < 1 / 2` iff $D / m < \log_2(1 + \gamma)$. -/
theorem highSnrErr_lt_half_iff {γ m D : ℝ} (hm : 0 < m) :
    highSnrErr γ m D < 1 / 2 ↔ D / m < Real.logb 2 (1 + γ) := by
  rw [highSnrErr_def, ← ProbabilityTheory.gaussianQ_zero,
    ProbabilityTheory.strictAnti_gaussianQ.lt_iff_gt, highSnrArg_eq_logb]
  have hfac : 0 < Real.log 2 * Real.sqrt m :=
    mul_pos (Real.log_pos one_lt_two) (Real.sqrt_pos.mpr hm)
  rw [mul_pos_iff_of_pos_left hfac, sub_pos]

/-- For $m > 0$, `highSnrErr γ m D ≤ 1 / 2` iff $D / m \le \log_2(1 + \gamma)$. -/
theorem highSnrErr_le_half_iff {γ m D : ℝ} (hm : 0 < m) :
    highSnrErr γ m D ≤ 1 / 2 ↔ D / m ≤ Real.logb 2 (1 + γ) := by
  rw [highSnrErr_def, ← ProbabilityTheory.gaussianQ_zero,
    ProbabilityTheory.strictAnti_gaussianQ.le_iff_ge, highSnrArg_eq_logb]
  have hfac : 0 < Real.log 2 * Real.sqrt m :=
    mul_pos (Real.log_pos one_lt_two) (Real.sqrt_pos.mpr hm)
  rw [mul_nonneg_iff_of_pos_left hfac, sub_nonneg]

/-- For $m > 0$, `γ ↦ highSnrArg γ m D` is strictly increasing on $(-1, \infty)$. -/
theorem strictMonoOn_highSnrArg_snr {m : ℝ} (D : ℝ) (hm : 0 < m) :
    StrictMonoOn (fun γ ↦ highSnrArg γ m D) (Ioi (-1)) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  dsimp only
  rw [highSnrArg_def, highSnrArg_def]
  refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr hm)
  exact sub_lt_sub_right (Real.log_lt_log (by linarith [mem_Ioi.mp hγ₁]) (by linarith)) _

/-- For $m > 0$, `γ ↦ highSnrErr γ m D` is strictly decreasing on $(-1, \infty)$. -/
theorem strictAntiOn_highSnrErr_snr {m : ℝ} (D : ℝ) (hm : 0 < m) :
    StrictAntiOn (fun γ ↦ highSnrErr γ m D) (Ioi (-1)) := fun _ h₁ _ h₂ hlt ↦
  ProbabilityTheory.strictAnti_gaussianQ (strictMonoOn_highSnrArg_snr D hm h₁ h₂ hlt)

/-- For $\gamma > 0$ and $D \ge 0$, `m ↦ highSnrArg γ m D` is strictly increasing on
`Ioi 0`. -/
theorem strictMonoOn_highSnrArg_blocklength {γ D : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D) :
    StrictMonoOn (fun m ↦ highSnrArg γ m D) (Ioi 0) := by
  intro m₁ hm₁ m₂ hm₂ hlt
  dsimp only
  have hm₁' : 0 < m₁ := mem_Ioi.mp hm₁
  have hm₂' : 0 < m₂ := mem_Ioi.mp hm₂
  have hlog_pos : 0 < Real.log (1 + γ) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrew : ∀ m : ℝ, 0 < m →
      highSnrArg γ m D = Real.sqrt m * Real.log (1 + γ) - (D * Real.log 2) / Real.sqrt m := by
    intro m hm
    have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    rw [highSnrArg_def, mul_sub]
    congr 1
    calc Real.sqrt m * ((D / m) * Real.log 2)
        = (D * Real.log 2) * (Real.sqrt m / m) := by ring
      _ = (D * Real.log 2) * (Real.sqrt m / (Real.sqrt m * Real.sqrt m)) := by
          rw [Real.mul_self_sqrt hm.le]
      _ = (D * Real.log 2) / Real.sqrt m := by field_simp [hsm]
  rw [hrew m₁ hm₁', hrew m₂ hm₂']
  have h1 : Real.sqrt m₁ * Real.log (1 + γ) < Real.sqrt m₂ * Real.log (1 + γ) :=
    mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt hm₁'.le hlt) hlog_pos
  have h2 : (D * Real.log 2) / Real.sqrt m₂ ≤ (D * Real.log 2) / Real.sqrt m₁ :=
    div_le_div_of_nonneg_left (mul_nonneg hD hlog2_pos.le) (Real.sqrt_pos.mpr hm₁')
      (Real.sqrt_le_sqrt hlt.le)
  linarith

/-- For $\gamma > 0$ and $D \ge 0$, `m ↦ highSnrErr γ m D` is strictly decreasing on
`Ioi 0`. -/
theorem strictAntiOn_highSnrErr_blocklength {γ D : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D) :
    StrictAntiOn (fun m ↦ highSnrErr γ m D) (Ioi 0) := fun _ h₁ _ h₂ hlt ↦
  ProbabilityTheory.strictAnti_gaussianQ
    (strictMonoOn_highSnrArg_blocklength hγ hD h₁ h₂ hlt)

/-- Closed-form transmit power
$p = \chi(m) = (2^{D/m + Q^{-1}(\varepsilon)/(\ln 2 \sqrt{m})} - 1)/h$
solving `highSnrErr (p * h) m D = ε`. -/
def highSnrPower (h m D ε : ℝ) : ℝ :=
  ((2 : ℝ) ^ (D / m + qInv ε / (Real.log 2 * Real.sqrt m)) - 1) / h

/-- Defining formula for `highSnrPower`. -/
theorem highSnrPower_def (h m D ε : ℝ) :
    highSnrPower h m D ε =
      ((2 : ℝ) ^ (D / m + qInv ε / (Real.log 2 * Real.sqrt m)) - 1) / h := by
  rw [highSnrPower]

/-- `highSnrPower h m D ε > 0` when $h > 0$, $m > 0$, $D > 0$, and $\varepsilon \in (0, 1/2)$. -/
theorem highSnrPower_pos {h m D ε : ℝ} (hh : 0 < h) (hm : 0 < m) (hD : 0 < D)
    (hε : ε ∈ Ioo 0 (1 / 2)) : 0 < highSnrPower h m D ε := by
  rw [highSnrPower_def]
  have hexp_pos : 0 < D / m + qInv ε / (Real.log 2 * Real.sqrt m) := by
    have h1 : 0 < D / m := div_pos hD hm
    have h2 : 0 < qInv ε / (Real.log 2 * Real.sqrt m) :=
      div_pos (qInv_pos_of_mem_Ioo hε) (mul_pos (Real.log_pos one_lt_two) (Real.sqrt_pos.mpr hm))
    linarith
  have hpow_gt : 1 < (2 : ℝ) ^ (D / m + qInv ε / (Real.log 2 * Real.sqrt m)) :=
    Real.one_lt_rpow one_lt_two hexp_pos
  exact div_pos (sub_pos.mpr hpow_gt) hh

/-- Exact inversion equivalence `highSnrErr (p * h) m D = ε ↔ p = highSnrPower h m D ε` for
$h > 0$, $m > 0$, $p > 0$, and $\varepsilon \in (0, 1)$. -/
theorem highSnrErr_eq_iff_eq_highSnrPower {h m D ε p : ℝ} (hh : 0 < h) (hm : 0 < m)
    (hp : 0 < p) (hε : ε ∈ Ioo 0 1) :
    highSnrErr (p * h) m D = ε ↔ p = highSnrPower h m D ε := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have h1ph : 0 < 1 + p * h := by positivity
  rw [highSnrErr_def]
  have hq_iff : ProbabilityTheory.gaussianQ (highSnrArg (p * h) m D) = ε ↔
      highSnrArg (p * h) m D = qInv ε := by
    constructor
    · intro heq
      rw [← heq, qInv_gaussianQ]
    · intro heq
      rw [heq, gaussianQ_qInv hε]
  rw [hq_iff, highSnrArg_def, highSnrPower_def]
  constructor
  · intro heq
    have hlog_eq : Real.log (1 + p * h) =
        Real.log 2 * (D / m + qInv ε / (Real.log 2 * Real.sqrt m)) := by
      have h1 : Real.log (1 + p * h) - (D / m) * Real.log 2 = qInv ε / Real.sqrt m := by
        rw [← heq]
        field_simp [hsm]
      calc Real.log (1 + p * h)
          = (D / m) * Real.log 2 + qInv ε / Real.sqrt m := by linarith
        _ = Real.log 2 * (D / m + qInv ε / (Real.log 2 * Real.sqrt m)) := by
            field_simp [hlog2, hsm]
    have h1ph_eq : 1 + p * h = (2 : ℝ) ^ (D / m + qInv ε / (Real.log 2 * Real.sqrt m)) := by
      rw [Real.rpow_def_of_pos zero_lt_two, ← hlog_eq, Real.exp_log h1ph]
    have hph : p * h = (2 : ℝ) ^ (D / m + qInv ε / (Real.log 2 * Real.sqrt m)) - 1 := by
      linarith
    exact (eq_div_iff hh.ne').mpr hph
  · intro hp_eq
    have hph : p * h = (2 : ℝ) ^ (D / m + qInv ε / (Real.log 2 * Real.sqrt m)) - 1 :=
      (eq_div_iff hh.ne').mp hp_eq
    have h1ph_eq : 1 + p * h = (2 : ℝ) ^ (D / m + qInv ε / (Real.log 2 * Real.sqrt m)) := by
      linarith
    rw [h1ph_eq, Real.rpow_def_of_pos zero_lt_two, Real.log_exp]
    field_simp [hlog2, hsm]
    ring

/-- Threshold equivalence `highSnrErr (p * h) m D ≤ ε ↔ highSnrPower h m D ε ≤ p` for $h > 0$,
$m > 0$, $p > 0$, and $\varepsilon \in (0, 1)$. -/
theorem highSnrErr_le_iff_highSnrPower_le {h m D ε p : ℝ} (hh : 0 < h) (hm : 0 < m)
    (hp : 0 < p) (hε : ε ∈ Ioo 0 1) :
    highSnrErr (p * h) m D ≤ ε ↔ highSnrPower h m D ε ≤ p := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have h1ph : 0 < 1 + p * h := by positivity
  rw [highSnrErr_def]
  have hq_iff : ProbabilityTheory.gaussianQ (highSnrArg (p * h) m D) ≤ ε ↔
      qInv ε ≤ highSnrArg (p * h) m D := by
    nth_rw 1 [← gaussianQ_qInv hε]
    exact ProbabilityTheory.strictAnti_gaussianQ.le_iff_ge
  rw [hq_iff, highSnrArg_def, highSnrPower_def]
  have hlog_iff : qInv ε ≤ Real.sqrt m * (Real.log (1 + p * h) - (D / m) * Real.log 2) ↔
      Real.log 2 * (D / m + qInv ε / (Real.log 2 * Real.sqrt m)) ≤ Real.log (1 + p * h) := by
    have h2 : Real.log 2 * (D / m + qInv ε / (Real.log 2 * Real.sqrt m)) =
        (D / m) * Real.log 2 + qInv ε / Real.sqrt m := by
      field_simp [hlog2, hsm]
    rw [h2]
    constructor
    · intro hle
      have h1 : qInv ε / Real.sqrt m ≤ Real.log (1 + p * h) - (D / m) * Real.log 2 :=
        (div_le_iff₀ (Real.sqrt_pos.mpr hm)).mpr (by linarith)
      linarith
    · intro hle
      have h1 : qInv ε / Real.sqrt m ≤ Real.log (1 + p * h) - (D / m) * Real.log 2 := by
        linarith
      have h3 : qInv ε ≤ (Real.log (1 + p * h) - (D / m) * Real.log 2) * Real.sqrt m :=
        (div_le_iff₀ (Real.sqrt_pos.mpr hm)).mp h1
      linarith
  rw [hlog_iff, div_le_iff₀ hh]
  constructor
  · intro hle
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_log h1ph, ← Real.rpow_def_of_pos zero_lt_two] at hexp
    linarith
  · intro hle
    have h1 : (2 : ℝ) ^ (D / m + qInv ε / (Real.log 2 * Real.sqrt m)) ≤ 1 + p * h := by
      linarith
    rw [Real.rpow_def_of_pos zero_lt_two] at h1
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at hlog

/-! ### Minimum Blocklength Energy-Cost Function $g(m) = (m/h)(2^{D/m} - 1)$ -/

/-- Minimum blocklength energy cost $g(m) = \frac{m}{h}(2^{D/m} - 1)$ from `\label{dewjfoireh}`,
the infimum energy $m p$ required for $D / m < \log_2(1 + p h)$. -/
def energyCost (h D m : ℝ) : ℝ :=
  (m / h) * ((2 : ℝ) ^ (D / m) - 1)

/-- Defining formula for `energyCost`. -/
theorem energyCost_def (h D m : ℝ) :
    energyCost h D m = (m / h) * ((2 : ℝ) ^ (D / m) - 1) := by
  rw [energyCost]

/-- `energyCost h D m > 0` for $h > 0$, $D > 0$, and $m > 0$. -/
theorem energyCost_pos {h D m : ℝ} (hh : 0 < h) (hD : 0 < D) (hm : 0 < m) :
    0 < energyCost h D m := by
  rw [energyCost_def]
  exact mul_pos (div_pos hm hh) (sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hD hm)))

/-- First derivative $g'(m) = \frac{1}{h}(2^{D/m} - 1 - \ln 2 \cdot \frac{D}{m} 2^{D/m})$ of
`energyCost h D` at $m \neq 0$, including the leading $1/h$ factor omitted on line 213 of the
source. -/
theorem hasDerivAt_energyCost (h D : ℝ) {m : ℝ} (hm : m ≠ 0) :
    HasDerivAt (energyCost h D)
      ((1 / h) * ((2 : ℝ) ^ (D / m) - 1 - Real.log 2 * (D / m) * (2 : ℝ) ^ (D / m))) m := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ D / x) (-D / m ^ 2) m := by
    simpa using (hasDerivAt_const m D).fun_div (hasDerivAt_id' m) hm
  have hexp : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (D / x))
      ((2 : ℝ) ^ (D / m) * Real.log 2 * (-D / m ^ 2)) m := by
    have heq : (fun x : ℝ ↦ (2 : ℝ) ^ (D / x)) = fun x : ℝ ↦ Real.exp (Real.log 2 * (D / x)) :=
      funext fun x ↦ Real.rpow_def_of_pos zero_lt_two (D / x)
    rw [heq]
    refine ((hdiv.const_mul (Real.log 2)).exp).congr_deriv ?_
    rw [← Real.rpow_def_of_pos zero_lt_two]
    ring
  have hsub : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (D / x) - 1)
      ((2 : ℝ) ^ (D / m) * Real.log 2 * (-D / m ^ 2)) m := hexp.sub_const 1
  have hlin : HasDerivAt (fun x : ℝ ↦ x / h) (1 / h) m :=
    (hasDerivAt_id' m).div_const h
  have hprod := hlin.fun_mul hsub
  have heq_fn : (fun x : ℝ ↦ (x / h) * ((2 : ℝ) ^ (D / x) - 1)) = energyCost h D :=
    funext fun x ↦ (energyCost_def h D x).symm
  rw [heq_fn] at hprod
  refine hprod.congr_deriv ?_
  field_simp [hm]
  ring

/-- Second derivative $g''(m) = \frac{1}{h} (\ln 2)^2 \frac{D^2}{m^3} 2^{D/m}$ of `energyCost h D`
at $m \neq 0$, including the leading $1/h$ factor omitted on line 215 of the source. -/
theorem hasDerivAt_deriv_energyCost (h D : ℝ) {m : ℝ} (hm : m ≠ 0) :
    HasDerivAt (deriv (energyCost h D))
      ((1 / h) * ((Real.log 2) ^ 2 * (D ^ 2 / m ^ 3) * (2 : ℝ) ^ (D / m))) m := by
  have hev : deriv (energyCost h D) =ᶠ[𝓝 m]
      fun x : ℝ ↦ (1 / h) * ((2 : ℝ) ^ (D / x) - 1 - Real.log 2 * (D / x) * (2 : ℝ) ^ (D / x)) := by
    filter_upwards [eventually_ne_nhds hm] with x hx
    exact (hasDerivAt_energyCost h D hx).deriv
  have hdiv : HasDerivAt (fun x : ℝ ↦ D / x) (-D / m ^ 2) m := by
    simpa using (hasDerivAt_const m D).fun_div (hasDerivAt_id' m) hm
  have hexp : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (D / x))
      ((2 : ℝ) ^ (D / m) * Real.log 2 * (-D / m ^ 2)) m := by
    have heq : (fun x : ℝ ↦ (2 : ℝ) ^ (D / x)) = fun x : ℝ ↦ Real.exp (Real.log 2 * (D / x)) :=
      funext fun x ↦ Real.rpow_def_of_pos zero_lt_two (D / x)
    rw [heq]
    refine ((hdiv.const_mul (Real.log 2)).exp).congr_deriv ?_
    rw [← Real.rpow_def_of_pos zero_lt_two]
    ring
  have hmul_term : HasDerivAt (fun x : ℝ ↦ Real.log 2 * (D / x) * (2 : ℝ) ^ (D / x))
      (Real.log 2 * (-D / m ^ 2) * (2 : ℝ) ^ (D / m) +
        Real.log 2 * (D / m) * ((2 : ℝ) ^ (D / m) * Real.log 2 * (-D / m ^ 2))) m :=
    (hdiv.const_mul (Real.log 2)).fun_mul hexp
  have hdiff := (hexp.sub_const 1).fun_sub hmul_term
  refine ((hdiff.const_mul (1 / h)).congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hm]
  ring

/-- For $h > 0$ and $D > 0$, `energyCost h D` is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_energyCost {h D : ℝ} (hh : 0 < h) (hD : 0 < D) :
    StrictConvexOn ℝ (Ioi 0) (energyCost h D) := by
  have hcont : ContinuousOn (energyCost h D) (Ioi 0) := fun m hm ↦
    (hasDerivAt_energyCost h D (mem_Ioi.mp hm).ne').continuousAt.continuousWithinAt
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) hcont fun m hm ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hm
  rw [Function.iterate_succ_apply', Function.iterate_one,
    (hasDerivAt_deriv_energyCost h D hm.ne').deriv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : 0 < (2 : ℝ) ^ (D / m) := Real.rpow_pos_of_pos zero_lt_two _
  positivity

/-- For $h > 0$ and $D > 0$, `energyCost h D` is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_energyCost {h D : ℝ} (hh : 0 < h) (hD : 0 < D) :
    StrictAntiOn (energyCost h D) (Ioi 0) := by
  have hcont : ContinuousOn (energyCost h D) (Ioi 0) := fun m hm ↦
    (hasDerivAt_energyCost h D (mem_Ioi.mp hm).ne').continuousAt.continuousWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0) hcont
    (fun m hm ↦ (hasDerivAt_energyCost h D (by
      rw [interior_Ioi, mem_Ioi] at hm
      exact hm.ne')).hasDerivWithinAt) fun m hm ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hm
  set t : ℝ := Real.log 2 * (D / m)
  have ht_pos : 0 < t := mul_pos (Real.log_pos one_lt_two) (div_pos hD hm)
  have h2pow : (2 : ℝ) ^ (D / m) = Real.exp t := Real.rpow_def_of_pos zero_lt_two (D / m)
  rw [h2pow]
  have hexp_neg : 1 - t < Real.exp (-t) := by
    have hlt := Real.add_one_lt_exp (neg_ne_zero.mpr ht_pos.ne')
    linarith
  have hmul_lt : Real.exp t * (1 - t) < 1 := by
    calc Real.exp t * (1 - t)
        < Real.exp t * Real.exp (-t) := mul_lt_mul_of_pos_left hexp_neg (Real.exp_pos t)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hneg : Real.exp t - 1 - t * Real.exp t < 0 := by linarith
  exact mul_neg_of_pos_of_neg (one_div_pos.mpr hh) hneg

/-- As $m \to 0^+$, `energyCost h D m → +∞` for $h > 0$ and $D > 0$. -/
theorem tendsto_energyCost_nhdsGT_zero {h D : ℝ} (hh : 0 < h) (hD : 0 < D) :
    Tendsto (energyCost h D) (𝓝[>] 0) atTop := by
  have hconst_pos : 0 < (D * Real.log 2) ^ 2 / (2 * h) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hlim : Tendsto (fun m : ℝ ↦ ((D * Real.log 2) ^ 2 / (2 * h)) * m⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hconst_pos
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hm' : 0 < m := mem_Ioi.mp hm
  set t : ℝ := Real.log 2 * (D / m)
  have ht_pos : 0 < t := mul_pos (Real.log_pos one_lt_two) (div_pos hD hm')
  have h2pow : (2 : ℝ) ^ (D / m) = Real.exp t := Real.rpow_def_of_pos zero_lt_two (D / m)
  have hexp_quad : t ^ 2 / 2 ≤ Real.exp t - 1 := by
    have hsum := Real.sum_le_exp_of_nonneg ht_pos.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat,
      div_one] at hsum
    linarith
  rw [energyCost_def, h2pow]
  calc ((D * Real.log 2) ^ 2 / (2 * h)) * m⁻¹
      = (m / h) * (t ^ 2 / 2) := by
        dsimp [t]
        field_simp [hh.ne', hm'.ne']
    _ ≤ (m / h) * (Real.exp t - 1) :=
        mul_le_mul_of_nonneg_left hexp_quad (div_pos hm' hh).le

/-! ### Finite-Step Stabilization of Bounded Monotone Integer Sequences -/

/-- Any monotone sequence $a : \mathbb{N} \to \mathbb{N}$ bounded above by $B \in \mathbb{N}$
reaches a fixed point $a(n) = a(n + 1)$ within at most $B - a(0)$ steps. -/
theorem exists_eq_succ_of_monotone_le {a : ℕ → ℕ} {B : ℕ} (hmono : Monotone a)
    (hbdd : ∀ n, a n ≤ B) :
    ∃ n ≤ B - a 0, a n = a (n + 1) := by
  by_contra hno
  push Not at hno
  have hstep : ∀ k ≤ B - a 0, a 0 + k ≤ a k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ B - a 0 := Nat.le_of_succ_le hk
      have hlt : a k < a (k + 1) := lt_of_le_of_ne (hmono (Nat.le_succ k)) (hno k hk')
      have := ih hk'
      omega
  have hge := hstep (B - a 0) le_rfl
  have hle := hbdd (B - a 0)
  have ha0 : a 0 ≤ B := hbdd 0
  have heq : a (B - a 0) = B := by omega
  have hnext : a (B - a 0 + 1) = B := by
    refine le_antisymm (hbdd (B - a 0 + 1)) ?_
    calc B = a (B - a 0) := heq.symm
      _ ≤ a (B - a 0 + 1) := hmono (Nat.le_succ (B - a 0))
  exact hno (B - a 0) le_rfl (heq.trans hnext.symm)

end Papers.arxiv_1911_13050

end

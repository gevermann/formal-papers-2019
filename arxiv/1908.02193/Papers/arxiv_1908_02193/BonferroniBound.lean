module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabaneet Das, Subir K. Bhandari, "Bound on
   FWER for correlated normal distribution", arXiv:1908.02193v2, https://arxiv.org/abs/1908.02193,
   DOI: https://doi.org/10.1016/j.spl.2020.108943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_1908_02193.BoundaryBehavior
public import Papers.arxiv_1908_02193.Derivatives
public import Papers.arxiv_1908_02193.QuantileScaling

/-!
# Asymptotic FWER Limits, Chord-Line Dominance, and the Equicorrelated Bonferroni Bound

This module formalizes the large-$n$ limit of the simultaneous acceptance probability $H_n(\rho, c)$
and family-wise error rate $\mathrm{FWER}_n(\rho, c)$ across $\rho \in [0, 1]$, global concavity and
convexity of those asymptotic limits on $[0, 1]$, eventual majorization of $\mathrm{FWER}_n$ by the
chord line $\mathscr{L}_n(\rho, \alpha_n)$ and by the linear envelope $\alpha_n[n - (n - 1)\rho]$,
classical finite-sample Bonferroni control, and the asymptotic Bonferroni bound $\alpha(1 - \rho)$
from Nabaneet Das and Subir K. Bhandari, *Bound on FWER for correlated normal distribution*
(`main.tex`, `arXiv:1908.02193v2`).

## Main declarations

- **Asymptotic acceptance probability and FWER on $[0, 1]$, and global limit concavity**:
  - `Papers.arxiv_1908_02193.asymptoticAcceptanceProb`,
    `Papers.arxiv_1908_02193.asymptoticAcceptanceProb_def`,
    `Papers.arxiv_1908_02193.asymptoticAcceptanceProb_zero`,
    `Papers.arxiv_1908_02193.asymptoticAcceptanceProb_of_ne_zero`,
    `Papers.arxiv_1908_02193.asymptoticFWER`, `Papers.arxiv_1908_02193.asymptoticFWER_def`,
    `Papers.arxiv_1908_02193.asymptoticFWER_zero`,
    `Papers.arxiv_1908_02193.asymptoticFWER_of_ne_zero`,
    `Papers.arxiv_1908_02193.asymptoticAcceptanceProb_add_asymptoticFWER`: the $[0, 1]$ scaling
    limits
    $\lim_{n \to \infty} H_n(\rho, c_n)$ and $\lim_{n \to \infty} \mathrm{FWER}_n(\rho, c_n)$ under
    $n\,Q(c_n) \to \alpha$.
  - `Papers.arxiv_1908_02193.tendsto_one_sub_pow_of_tendsto_mul`,
    `Papers.arxiv_1908_02193.tendsto_equicorrelatedAcceptanceProb_zero`,
    `Papers.arxiv_1908_02193.tendsto_equicorrelatedFWER_zero`,
    `Papers.arxiv_1908_02193.tendsto_fwerChordLine`,
    `Papers.arxiv_1908_02193.tendsto_equicorrelatedAcceptanceProb_of_pos`,
    `Papers.arxiv_1908_02193.tendsto_equicorrelatedFWER_of_pos`,
    `Papers.arxiv_1908_02193.tendstoUniformlyOn_equicorrelatedFWER_zero_Icc`,
    `Papers.arxiv_1908_02193.tendsto_equicorrelatedAcceptanceProb`,
    `Papers.arxiv_1908_02193.tendsto_equicorrelatedFWER`: independent-endpoint limit
    $1 - e^{-\alpha}$ at
    $\rho = 0$, collapse of $\mathrm{FWER}_n(\rho, c_n)$ to $0$ on $\rho \in (0, 1]$ (uniformly on
    $[a, 1]$ for every $a \in (0, 1]$), and unified pointwise convergence on $[0, 1]$.
  - `Papers.arxiv_1908_02193.concaveOn_asymptoticAcceptanceProb_Icc`,
    `Papers.arxiv_1908_02193.convexOn_asymptoticFWER_Icc`,
    `Papers.arxiv_1908_02193.asymptoticFWER_le_chord_limit`: global concavity of
    `asymptoticAcceptanceProb α` and convexity of `asymptoticFWER α` on $[0, 1]$ for $\alpha \ge 0$,
    together with the asymptotic chord inequality $(1 - \rho)(1 - e^{-\alpha})$.
- **Chord-line upper bound**:
  - `Papers.arxiv_1908_02193.fwerChordLine_nonneg`,
    `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_lt_fwerChordLine_on_Ioc`,
    `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_le_fwerChordLine_on_Icc`,
    `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_le_fwerChordLine`,
    `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_le_fwerChordLine_add_eps`,
    `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_chordLine_on_Icc`,
    `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_chordLine`,
    `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_chordLine_add_eps`: eventual
    dominance of
    $\mathrm{FWER}_n(\rho, c_n)$ by $\mathscr{L}_n(\rho, \alpha_n)$ uniformly on $[0, b]$ for every
    $b \in [0, 1)$, pointwise at every $\rho \in [0, 1]$, and uniformly up to $+\varepsilon$ across
    all of $[0, 1]$.
- **Linear envelope and equicorrelated Bonferroni bound**:
  - `Papers.arxiv_1908_02193.fwerChordLine_le_linearEnvelope`,
    `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_linearEnvelope_on_Icc`,
    `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_linearEnvelope`: algebraic and
    asymptotic
    majorization by the linear envelope $\alpha_n[n - (n - 1)\rho]$.
  - `Papers.arxiv_1908_02193.equicorrelatedFWER_le_mul_gaussianQ`,
    `Papers.arxiv_1908_02193.equicorrelatedFWER_bonferroniThreshold_le`: classical finite-sample
    Bonferroni union bound $\mathrm{FWER}_n(\rho, c) \le n\,Q(c)$ and level-$\alpha$ control under
    `bonferroniThreshold`.
  - `Papers.arxiv_1908_02193.tendsto_bonferroni_linearEnvelope`,
    `Papers.arxiv_1908_02193.asymptoticFWER_lt_mul_one_sub`,
    `Papers.arxiv_1908_02193.asymptoticFWER_le_mul_one_sub`,
    `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_bonferroniThreshold_lt_on_Icc`,
    `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_bonferroniThreshold_le_on_Icc`,
    `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_bonferroniThreshold_lt`,
    `Papers.arxiv_1908_02193.tendsto_equicorrelatedFWER_bonferroniThreshold`,
    `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_bonferroniThreshold_le_add_eps`,
    `Papers.arxiv_1908_02193.equicorrelatedFWER_bonferroniThreshold_one`,
    `Papers.arxiv_1908_02193.bonferroni_table1_benchmark`: asymptotic Bonferroni bound
    $\alpha(1 - \rho)$,
    boundary evaluation $\alpha / n$ at $\rho = 1$, and concrete parameter specialization at
    $\alpha = 0.05$, $\rho \in [0, 0.9]$.

## Source correspondence

`main.tex` (`arXiv:1908.02193v2`):
- Section 3 (`\label{theorem 1}`, Note 1 `line 84`, `lines 75–87`) and Section 5 (`lines 247–248`),
  asymptotic limit on $[0, 1]$ and its global concavity/convexity:
  `Papers.arxiv_1908_02193.asymptoticAcceptanceProb`,
  `Papers.arxiv_1908_02193.asymptoticAcceptanceProb_def`,
  `Papers.arxiv_1908_02193.asymptoticAcceptanceProb_zero`,
  `Papers.arxiv_1908_02193.asymptoticAcceptanceProb_of_ne_zero`,
  `Papers.arxiv_1908_02193.asymptoticFWER`, `Papers.arxiv_1908_02193.asymptoticFWER_def`,
  `Papers.arxiv_1908_02193.asymptoticFWER_zero`,
  `Papers.arxiv_1908_02193.asymptoticFWER_of_ne_zero`,
  `Papers.arxiv_1908_02193.asymptoticAcceptanceProb_add_asymptoticFWER`,
  `Papers.arxiv_1908_02193.tendsto_one_sub_pow_of_tendsto_mul`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedAcceptanceProb_zero`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedFWER_zero`,
  `Papers.arxiv_1908_02193.tendsto_fwerChordLine`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedAcceptanceProb_of_pos`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedFWER_of_pos`,
  `Papers.arxiv_1908_02193.tendstoUniformlyOn_equicorrelatedFWER_zero_Icc`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedFWER`,
  `Papers.arxiv_1908_02193.concaveOn_asymptoticAcceptanceProb_Icc`,
  `Papers.arxiv_1908_02193.convexOn_asymptoticFWER_Icc`,
  `Papers.arxiv_1908_02193.asymptoticFWER_le_chord_limit`.
- Section 3, Corollary 3.1.1 (`lines 90–92`) and Section 5, Theorem 5.1 (`lines 249–251`),
  chord-line upper bound:
  `Papers.arxiv_1908_02193.fwerChordLine_nonneg`,
  `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_lt_fwerChordLine_on_Ioc`,
  `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_le_fwerChordLine_on_Icc`,
  `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_le_fwerChordLine`,
  `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_le_fwerChordLine_add_eps`,
  `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_chordLine_on_Icc`,
  `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_chordLine`,
  `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_chordLine_add_eps`.
- Section 5 (`lines 253–262`) and Section 7, Table 1 (`\label{table:1}`, `lines 338–427`), linear
  envelope $\alpha_n[n - (n - 1)\rho]$ and Bonferroni $\alpha(1 - \rho)$ bound:
  `Papers.arxiv_1908_02193.fwerChordLine_le_linearEnvelope`,
  `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_linearEnvelope_on_Icc`,
  `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_linearEnvelope`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_le_mul_gaussianQ`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_bonferroniThreshold_le`,
  `Papers.arxiv_1908_02193.tendsto_bonferroni_linearEnvelope`,
  `Papers.arxiv_1908_02193.asymptoticFWER_lt_mul_one_sub`,
  `Papers.arxiv_1908_02193.asymptoticFWER_le_mul_one_sub`,
  `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_bonferroniThreshold_lt_on_Icc`,
  `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_bonferroniThreshold_le_on_Icc`,
  `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_bonferroniThreshold_lt`,
  `Papers.arxiv_1908_02193.tendsto_equicorrelatedFWER_bonferroniThreshold`,
  `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_bonferroniThreshold_le_add_eps`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_bonferroniThreshold_one`,
  `Papers.arxiv_1908_02193.bonferroni_table1_benchmark`.

## Formalization notes

- **Finite-$n$ boundary behavior near $\rho = 1$ in Corollary 3.1.1 and Section 5 (`lines 90–92,
  249–261`)**: As established in `Papers.arxiv_1908_02193.BoundaryBehavior`
  (`Papers.arxiv_1908_02193.exists_gt_fwerChordLine_Ioo`), for any fixed finite $n \ge 2$ and
  threshold
  $c$, the derivative blow-up $H_n'(\rho, c) \to +\infty$ as $\rho \to 1^-$ causes
  $\mathrm{FWER}_n(\rho, c)$ to exceed $\mathscr{L}_n(\rho, Q(c))$ in a neighborhood of $\rho = 1$
  that shrinks as $n \to \infty$; likewise, at $\rho = 1$,
  $\mathrm{FWER}_n(1, z_{\alpha / n}) = \alpha / n > 0 = \alpha(1 - 1)$
  (`Papers.arxiv_1908_02193.equicorrelatedFWER_bonferroniThreshold_one`). Accordingly, exact
  finite-$n$
  chord-line majorization holds uniformly on $[0, b]$ for every $b \in [0, 1)$
  (`Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_chordLine_on_Icc`) and pointwise at
  every
  $\rho \in [0, 1]$ (`Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_chordLine`), while
  global
  uniform dominance across $[0, 1]$ holds up to an arbitrary $o(1)$ additive error $+\varepsilon$
  (`Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_chordLine_add_eps`,
  `Papers.arxiv_1908_02193.eventually_equicorrelatedFWER_bonferroniThreshold_le_add_eps`) and
  holds
  without error in the $n \to \infty$ limit
  (`Papers.arxiv_1908_02193.asymptoticFWER_le_chord_limit`,
  `Papers.arxiv_1908_02193.asymptoticFWER_le_mul_one_sub`).
-/

public section

noncomputable section

open ProbabilityTheory Filter MeasureTheory Real Set
open scoped Topology NNReal

namespace Papers.arxiv_1908_02193

/-! ### Asymptotic acceptance probability, FWER, and global concavity on $[0, 1]$ -/

/-- The asymptotic simultaneous acceptance probability on $[0, 1]$ under $n\,\alpha_n \to \alpha$:
equal to $e^{-\alpha}$ under independence ($\rho = 0$) and $1$ at all nonzero correlations. -/
def asymptoticAcceptanceProb (α ρ : ℝ) : ℝ :=
  if ρ = 0 then Real.exp (-α) else 1

/-- Defining formula for `Papers.arxiv_1908_02193.asymptoticAcceptanceProb`. -/
theorem asymptoticAcceptanceProb_def (α ρ : ℝ) :
    asymptoticAcceptanceProb α ρ = if ρ = 0 then Real.exp (-α) else 1 := by rfl

@[simp, grind =]
theorem asymptoticAcceptanceProb_zero (α : ℝ) :
    asymptoticAcceptanceProb α 0 = Real.exp (-α) := by
  simp [asymptoticAcceptanceProb_def]

/-- Away from $\rho = 0$, `Papers.arxiv_1908_02193.asymptoticAcceptanceProb` equals $1$. -/
theorem asymptoticAcceptanceProb_of_ne_zero (α : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    asymptoticAcceptanceProb α ρ = 1 := by
  simp [asymptoticAcceptanceProb_def, hρ]

/-- The asymptotic family-wise error rate on $[0, 1]$ under $n\,\alpha_n \to \alpha$: equal to
$1 - e^{-\alpha}$ under independence ($\rho = 0$) and $0$ at all nonzero correlations. -/
def asymptoticFWER (α ρ : ℝ) : ℝ :=
  if ρ = 0 then 1 - Real.exp (-α) else 0

/-- Defining formula for `Papers.arxiv_1908_02193.asymptoticFWER`. -/
theorem asymptoticFWER_def (α ρ : ℝ) :
    asymptoticFWER α ρ = if ρ = 0 then 1 - Real.exp (-α) else 0 := by rfl

@[simp, grind =]
theorem asymptoticFWER_zero (α : ℝ) :
    asymptoticFWER α 0 = 1 - Real.exp (-α) := by
  simp [asymptoticFWER_def]

/-- Away from $\rho = 0$, `Papers.arxiv_1908_02193.asymptoticFWER` vanishes. -/
theorem asymptoticFWER_of_ne_zero (α : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    asymptoticFWER α ρ = 0 := by
  simp [asymptoticFWER_def, hρ]

/-- Complementarity identity `asymptoticAcceptanceProb α ρ + asymptoticFWER α ρ = 1`. -/
theorem asymptoticAcceptanceProb_add_asymptoticFWER (α ρ : ℝ) :
    asymptoticAcceptanceProb α ρ + asymptoticFWER α ρ = 1 := by
  rw [asymptoticAcceptanceProb_def, asymptoticFWER_def]
  split_ifs <;> ring

private lemma tendsto_zero_of_tendsto_nat_mul {αSeq : ℕ → ℝ} {α : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α)) :
    Tendsto αSeq atTop (nhds 0) := by
  have hprod := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlim
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega)) (αSeq n)

/-- Poisson-exponential limit $(1 - \alpha_n)^n \to e^{-\alpha}$ for any real sequence satisfying
$n\,\alpha_n \to \alpha$. -/
theorem tendsto_one_sub_pow_of_tendsto_mul {αSeq : ℕ → ℝ} {α : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α)) :
    Tendsto (fun n : ℕ ↦ (1 - αSeq n) ^ n) atTop (nhds (Real.exp (-α))) := by
  have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) * (-αSeq n)) atTop (nhds (-α)) := by
    simpa only [mul_neg] using hlim.neg
  simpa only [sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto hneg

/-- At zero correlation ($\rho = 0$), if $n\,Q(c_n) \to \alpha$, then the simultaneous acceptance
probability $H_n(0, c_n)$ converges to $e^{-\alpha}$. -/
theorem tendsto_equicorrelatedAcceptanceProb_zero {c : ℕ → ℝ} {α : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Tendsto (fun n : ℕ ↦ equicorrelatedAcceptanceProb n 0 (c n))
      atTop (nhds (Real.exp (-α))) := by
  simp_rw [equicorrelatedAcceptanceProb_zero]
  exact tendsto_one_sub_pow_of_tendsto_mul hc

/-- At zero correlation ($\rho = 0$), if $n\,Q(c_n) \to \alpha$, then the family-wise error rate
$\mathrm{FWER}_n(0, c_n)$ converges to $1 - e^{-\alpha}$. -/
theorem tendsto_equicorrelatedFWER_zero {c : ℕ → ℝ} {α : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α)) :
    Tendsto (fun n : ℕ ↦ equicorrelatedFWER n 0 (c n))
      atTop (nhds (1 - Real.exp (-α))) := by
  simp_rw [equicorrelatedFWER_eq_one_sub_acceptanceProb]
  exact (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_equicorrelatedAcceptanceProb_zero hc)

/-- When $n\,\alpha_n \to \alpha$, the chord line $\mathscr{L}_n(\rho, \alpha_n)$ converges to
$(1 - \rho)(1 - e^{-\alpha})$. -/
theorem tendsto_fwerChordLine {αSeq : ℕ → ℝ} {α : ℝ} (ρ : ℝ)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α)) :
    Tendsto (fun n : ℕ ↦ fwerChordLine n ρ (αSeq n))
      atTop (nhds ((1 - ρ) * (1 - Real.exp (-α)))) := by
  simp_rw [fwerChordLine_eq_affine_comb]
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_sub_pow_of_tendsto_mul hlim)).const_mul (1 - ρ)
  have h2 := (tendsto_zero_of_tendsto_nat_mul hlim).const_mul ρ
  simpa using h1.add h2

private lemma gaussianPDFReal_eq_mul_exp_sq_sub (x y : ℝ) :
    gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 y * Real.exp ((y ^ 2 - x ^ 2) / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
    mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma continuous_cdf_shift_pow (n : ℕ) (r c : ℝ) :
    Continuous (fun z ↦ cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ n) := by
  have hcdf : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).continuous
  have hshift : Continuous (equicorrelatedThresholdShift r c) := by
    rw [funext (equicorrelatedThresholdShift_def r c)]
    fun_prop
  exact (hcdf.comp hshift).pow n

private lemma integrable_cdf_shift_pow (n : ℕ) (r c : ℝ) :
    Integrable (fun z ↦ cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ n)
      (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).mono' (continuous_cdf_shift_pow n r c).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      have h0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift r c z)
      have h1 := cdf_le_one (gaussianReal 0 1) (equicorrelatedThresholdShift r c z)
      rw [Real.norm_of_nonneg (pow_nonneg h0 n)]
      exact pow_le_one₀ h0 h1)

private lemma tendsto_nat_mul_gaussianQ_shift_zero {c : ℕ → ℝ} {α ρ : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioo 0 1) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (equicorrelatedThresholdShift ρ (c n) z))
      atTop (nhds 0) := by
  have hc_top := tendsto_threshold_atTop hc
  have hs1ρ_pos : 0 < √(1 - ρ) := Real.sqrt_pos.mpr (sub_pos.mpr hρ.2)
  have hs1ρ_lt1 : √(1 - ρ) < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith [hρ.1])
  set s : ℝ := 1 / √(1 - ρ)
  have hs_gt1 : 1 < s := (one_lt_div hs1ρ_pos).mpr hs1ρ_lt1
  set κ : ℝ := (s - 1) / 2
  have hκ_pos : 0 < κ := half_pos (sub_pos.mpr hs_gt1)
  have h1κ_lt_s : 1 + κ < s := by dsimp only [κ]; linarith
  have hratio : Tendsto (fun n : ℕ ↦ equicorrelatedThresholdShift ρ (c n) z / c n)
      atTop (nhds s) := by
    have hnum : Tendsto (fun n : ℕ ↦ 1 + √ρ * z / c n) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hc_top)
    rw [add_zero] at hnum
    refine (hnum.div_const (√(1 - ρ))).congr' ?_
    filter_upwards [hc_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hcn
    rw [equicorrelatedThresholdShift_def]
    field_simp [hcn.ne', hs1ρ_pos.ne']
  have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-κ * c n ^ 2)) atTop (nhds 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ c n ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hc_top
    have hneg : Tendsto (fun n : ℕ ↦ -κ * c n ^ 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop hκ_pos)).congr
        fun n ↦ by dsimp only [Function.comp_apply]; ring
    exact Real.tendsto_exp_atBot.comp hneg
  have hmaj : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * gaussianPDFReal 0 1 (c n) / c n) * Real.exp (-κ * c n ^ 2)) atTop (nhds 0) := by
    simpa using (tendsto_mul_gaussianPDFReal_div_threshold hc).mul hexp_zero
  refine squeeze_zero' ?_ ?_ hmaj
  · exact Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (gaussianQ_nonneg _)
  · filter_upwards [hc_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hratio.eventually (eventually_gt_nhds h1κ_lt_s)] with n hcn hdn_div
    set d := equicorrelatedThresholdShift ρ (c n) z
    have hd_gt : (1 + κ) * c n < d := (lt_div_iff₀ hcn).mp hdn_div
    have hc_lt_d : c n < d := by nlinarith
    have hd_pos : 0 < d := hcn.trans hc_lt_d
    have hsq_diff : (c n ^ 2 - d ^ 2) / 2 ≤ -κ * c n ^ 2 := by
      have hsq_ge : ((1 + κ) * c n) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd_gt.le 2
      nlinarith [sq_nonneg (κ * c n)]
    have hQ_le : gaussianQ d ≤ gaussianPDFReal 0 1 (c n) / c n * Real.exp (-κ * c n ^ 2) := by
      calc
        gaussianQ d ≤ gaussianPDFReal 0 1 d / d :=
          ((lt_div_iff₀' hd_pos).mpr (mul_gaussianQ_lt_gaussianPDFReal d)).le
        _ ≤ gaussianPDFReal 0 1 d / c n :=
          div_le_div_of_nonneg_left (gaussianPDFReal_nonneg 0 1 d) hcn hc_lt_d.le
        _ = (gaussianPDFReal 0 1 (c n) / c n) * Real.exp ((c n ^ 2 - d ^ 2) / 2) := by
          rw [gaussianPDFReal_eq_mul_exp_sq_sub d (c n), mul_div_right_comm]
        _ ≤ (gaussianPDFReal 0 1 (c n) / c n) * Real.exp (-κ * c n ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq_diff)
            (div_nonneg (gaussianPDFReal_nonneg 0 1 (c n)) hcn.le)
    calc
      (n : ℝ) * gaussianQ d ≤
          (n : ℝ) * (gaussianPDFReal 0 1 (c n) / c n * Real.exp (-κ * c n ^ 2)) :=
        mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg n)
      _ = ((n : ℝ) * gaussianPDFReal 0 1 (c n) / c n) * Real.exp (-κ * c n ^ 2) := by ring

/-- For every positive correlation $\rho \in (0, 1]$ and any threshold sequence satisfying
$n\,Q(c_n) \to \alpha$, the acceptance probability $H_n(\rho, c_n)$ converges to $1$. -/
theorem tendsto_equicorrelatedAcceptanceProb_of_pos {c : ℕ → ℝ} {α ρ : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioc 0 1) :
    Tendsto (fun n : ℕ ↦ equicorrelatedAcceptanceProb n ρ (c n)) atTop (nhds 1) := by
  rcases eq_or_lt_of_le hρ.2 with rfl | hρ_lt
  · have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_gaussianQ_threshold_zero hc)
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (equicorrelatedAcceptanceProb_one hn (c n)).symm
  · simp_rw [equicorrelatedAcceptanceProb_eq_integral_gaussianReal ⟨hρ.1.le, hρ_lt⟩]
    have hmeas (n : ℕ) : AEStronglyMeasurable
        (fun z ↦ cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ n)
        (gaussianReal 0 1) :=
      (continuous_cdf_shift_pow n ρ (c n)).aestronglyMeasurable
    have hbound (n : ℕ) : ∀ᵐ z ∂gaussianReal 0 1,
        ‖cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ n‖ ≤ (1 : ℝ) :=
      ae_of_all _ fun z ↦ by
        have h0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z)
        have h1 := cdf_le_one (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z)
        rw [Real.norm_of_nonneg (pow_nonneg h0 n)]
        exact pow_le_one₀ h0 h1
    have hpt : ∀ᵐ z ∂gaussianReal 0 1,
        Tendsto (fun n : ℕ ↦ cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) ^ n)
          atTop (nhds (1 : ℝ)) :=
      ae_of_all _ fun z ↦ by
        have hpow := tendsto_one_sub_pow_of_tendsto_mul
          (tendsto_nat_mul_gaussianQ_shift_zero hc ⟨hρ.1, hρ_lt⟩ z)
        rw [neg_zero, Real.exp_zero] at hpow
        refine hpow.congr fun n ↦ ?_
        have hcdf_eq : cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ (c n) z) =
            1 - gaussianQ (equicorrelatedThresholdShift ρ (c n) z) := by
          linarith [gaussianQ_eq_one_sub_cdf (equicorrelatedThresholdShift ρ (c n) z)]
        rw [hcdf_eq]
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas
      (integrable_const (1 : ℝ)) hbound hpt

/-- For every positive correlation $\rho \in (0, 1]$ and any threshold sequence satisfying
$n\,Q(c_n) \to \alpha$, the family-wise error rate $\mathrm{FWER}_n(\rho, c_n)$ converges to $0$. -/
theorem tendsto_equicorrelatedFWER_of_pos {c : ℕ → ℝ} {α ρ : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Ioc 0 1) :
    Tendsto (fun n : ℕ ↦ equicorrelatedFWER n ρ (c n)) atTop (nhds 0) := by
  simp_rw [equicorrelatedFWER_eq_one_sub_acceptanceProb]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_equicorrelatedAcceptanceProb_of_pos hc hρ)

/-- Uniform convergence of $\mathrm{FWER}_n(\cdot, c_n)$ to $0$ on $[a, 1]$ for every $a \in (0, 1]$
when $n\,Q(c_n) \to \alpha$. -/
theorem tendstoUniformlyOn_equicorrelatedFWER_zero_Icc {c : ℕ → ℝ} {α a : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (ha : a ∈ Set.Ioc 0 1) :
    TendstoUniformlyOn (fun n ρ ↦ equicorrelatedFWER n ρ (c n)) (fun _ ↦ 0)
      atTop (Set.Icc a 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_equicorrelatedFWER_of_pos hc ha).eventually (eventually_lt_nhds hε)] with n hn hlt ρ hρ
  have hanti := (strictAntiOn_equicorrelatedFWER hn (c n)).antitoneOn
    ⟨ha.1.le, ha.2⟩ ⟨ha.1.le.trans hρ.1, hρ.2⟩ hρ.1
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (equicorrelatedFWER_nonneg n ρ (c n))]
  exact hanti.trans_lt hlt

/-- Unified pointwise convergence $H_n(\rho, c_n) \to \text{`asymptoticAcceptanceProb α ρ`}$ for
all $\rho \in [0, 1]$ when $n\,Q(c_n) \to \alpha$. -/
theorem tendsto_equicorrelatedAcceptanceProb {c : ℕ → ℝ} {α ρ : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Icc 0 1) :
    Tendsto (fun n : ℕ ↦ equicorrelatedAcceptanceProb n ρ (c n))
      atTop (nhds (asymptoticAcceptanceProb α ρ)) := by
  rcases eq_or_lt_of_le hρ.1 with rfl | hpos
  · rw [asymptoticAcceptanceProb_zero]
    exact tendsto_equicorrelatedAcceptanceProb_zero hc
  · rw [asymptoticAcceptanceProb_of_ne_zero α hpos.ne']
    exact tendsto_equicorrelatedAcceptanceProb_of_pos hc ⟨hpos, hρ.2⟩

/-- Unified pointwise convergence $\mathrm{FWER}_n(\rho, c_n) \to \text{`asymptoticFWER α ρ`}$ for
all $\rho \in [0, 1]$ when $n\,Q(c_n) \to \alpha$. -/
theorem tendsto_equicorrelatedFWER {c : ℕ → ℝ} {α ρ : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Icc 0 1) :
    Tendsto (fun n : ℕ ↦ equicorrelatedFWER n ρ (c n))
      atTop (nhds (asymptoticFWER α ρ)) := by
  rcases eq_or_lt_of_le hρ.1 with rfl | hpos
  · rw [asymptoticFWER_zero]
    exact tendsto_equicorrelatedFWER_zero hc
  · rw [asymptoticFWER_of_ne_zero α hpos.ne']
    exact tendsto_equicorrelatedFWER_of_pos hc ⟨hpos, hρ.2⟩

/-- For $\alpha \ge 0$, the asymptotic acceptance probability `asymptoticAcceptanceProb α` is
concave on the closed interval $[0, 1]$. -/
theorem concaveOn_asymptoticAcceptanceProb_Icc {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ (Set.Icc 0 1) (asymptoticAcceptanceProb α) := by
  have hexp_le : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hle_one (t : ℝ) : asymptoticAcceptanceProb α t ≤ 1 := by
    rw [asymptoticAcceptanceProb_def]
    split_ifs <;> linarith
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases hcomb : a * x + b * y = 0
  · have hax : a * asymptoticAcceptanceProb α x = a * Real.exp (-α) := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp
      · have hx0 : x = 0 := by nlinarith [hx.1, hy.1, hb]
        rw [hx0, asymptoticAcceptanceProb_zero]
    have hby : b * asymptoticAcceptanceProb α y = b * Real.exp (-α) := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · have hy0 : y = 0 := by nlinarith [hx.1, hy.1, ha]
        rw [hy0, asymptoticAcceptanceProb_zero]
    rw [hcomb, asymptoticAcceptanceProb_zero, hax, hby]
    exact le_of_eq (by linear_combination Real.exp (-α) * hab)
  · rw [asymptoticAcceptanceProb_of_ne_zero α hcomb]
    nlinarith [hle_one x, hle_one y]

/-- For $\alpha \ge 0$, the asymptotic family-wise error rate `asymptoticFWER α` is convex on the
closed interval $[0, 1]$. -/
theorem convexOn_asymptoticFWER_Icc {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ (Set.Icc 0 1) (asymptoticFWER α) := by
  have heq : asymptoticFWER α = fun ρ ↦ -asymptoticAcceptanceProb α ρ + 1 :=
    funext fun ρ ↦ by linarith [asymptoticAcceptanceProb_add_asymptoticFWER α ρ]
  rw [heq]
  exact (concaveOn_asymptoticAcceptanceProb_Icc hα).neg.add_const 1

/-- For $\alpha \ge 0$ and $\rho \in [0, 1]$, the asymptotic family-wise error rate is bounded above
by the asymptotic chord $(1 - \rho)(1 - e^{-\alpha})$. -/
theorem asymptoticFWER_le_chord_limit {α ρ : ℝ} (hα : 0 ≤ α) (hρ : ρ ∈ Set.Icc 0 1) :
    asymptoticFWER α ρ ≤ (1 - ρ) * (1 - Real.exp (-α)) := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    simp
  · rw [asymptoticFWER_of_ne_zero α hρ0]
    exact mul_nonneg (sub_nonneg.mpr hρ.2)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

/-! ### Chord-line upper bound on $[0, b]$ and $[0, 1]$ -/

/-- Nonnegativity of `Papers.arxiv_1908_02193.fwerChordLine` for $\rho \in [0, 1]$ and
$a \in [0, 1]$. -/
theorem fwerChordLine_nonneg (n : ℕ) {ρ a : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) :
    0 ≤ fwerChordLine n ρ a := by
  rw [fwerChordLine_eq_affine_comb]
  have hpow : (1 - a) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ha.2) (by linarith [ha.1])
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hρ.2) (sub_nonneg.mpr hpow))
    (mul_nonneg hρ.1 ha.1)

private lemma exists_scale_exp_add_gaussianQ_lt {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 1 ≤ M ∧ Real.exp (-M / 4) + gaussianQ (√M / 4) < η := by
  let M : ℝ := max 1 (48 / η)
  have hM1 : 1 ≤ M := le_max_left 1 (48 / η)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hM_ge : 48 / η ≤ M := le_max_right 1 (48 / η)
  refine ⟨M, hM1, ?_⟩
  have hQ : gaussianQ (√M / 4) ≤ (1 / 2) * Real.exp (-M / 32) := by
    have h := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := √M / 4) (by positivity)
    have hsq : -(√M / 4) ^ 2 / 2 = -M / 32 := by rw [div_pow, Real.sq_sqrt hM_pos.le]; ring
    rwa [hsq] at h
  have hexp_cmp : Real.exp (-M / 4) ≤ Real.exp (-M / 32) := Real.exp_le_exp.mpr (by linarith)
  have hexp_inv : Real.exp (-M / 32) ≤ 32 / (M + 32) := by
    have h1 : (M + 32) / 32 ≤ Real.exp (M / 32) := by linarith [Real.add_one_le_exp (M / 32)]
    have hprod : Real.exp (M / 32) * Real.exp (-M / 32) = 1 := by
      rw [← Real.exp_add, show M / 32 + -M / 32 = 0 by ring, Real.exp_zero]
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-M / 32))
    linarith
  have h48_lt : 48 / (M + 32) < η := by
    have hlt : 48 / (M + 32) < 48 / M :=
      div_lt_div_of_pos_left (by norm_num) hM_pos (by linarith)
    have hle : 48 / M ≤ η := (div_le_iff₀ hM_pos).mpr
      (((div_le_iff₀ hη).mp hM_ge).trans_eq (mul_comm _ _))
    exact hlt.trans_le hle
  have hmul32 : (3 / 2 : ℝ) * (32 / (M + 32)) = 48 / (M + 32) := by ring
  linarith

private lemma equicorrelatedFWER_div_sq_le {n : ℕ} {M c : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hc2 : 2 * M < c ^ 2)
    (hpdf : (n : ℝ) * gaussianPDFReal 0 1 c / c ≤ 1) :
    equicorrelatedFWER n (M / c ^ 2) c ≤ Real.exp (-M / 4) + gaussianQ (√M / 4) := by
  set r : ℝ := M / c ^ 2
  have hr_pos : 0 < r := by positivity
  have hr_half : r < 1 / 2 := (div_lt_iff₀ (pow_pos hc 2)).mpr (by linarith)
  have hr_lt1 : r < 1 := by linarith
  have hs1r_pos : 0 < √(1 - r) := Real.sqrt_pos.mpr (sub_pos.mpr hr_lt1)
  have hs1r_le : √(1 - r) ≤ 1 - r / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg r]⟩
  have hsr_eq : √r = √M / c := by dsimp only [r]; rw [Real.sqrt_div hM.le, Real.sqrt_sq hc.le]
  let g : ℝ → ℝ := fun z ↦ cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ n
  have hg_int : Integrable g (gaussianReal 0 1) := integrable_cdf_shift_pow n r c
  have hg_nonneg (z : ℝ) : 0 ≤ g z := pow_nonneg (cdf_nonneg (gaussianReal 0 1) _) n
  have hg_lb : ∀ z ∈ Set.Ioi (-√M / 4), 1 - Real.exp (-M / 4) ≤ g z := by
    intro z hz
    rw [Set.mem_Ioi] at hz
    set d : ℝ := equicorrelatedThresholdShift r c z
    have hnum_gt : c - M / (4 * c) < c + √r * z := by
      have hmul : (√M / c) * (-√M / 4) < (√M / c) * z :=
        mul_lt_mul_of_pos_left hz (div_pos (Real.sqrt_pos.mpr hM) hc)
      have hsqM : (√M / c) * (-√M / 4) = -(M / (4 * c)) := by
        have h1 : √M * √M = M := Real.mul_self_sqrt hM.le
        field_simp [hc.ne']
        linarith
      rw [hsr_eq]
      linarith
    have hnum_pos : 0 < c - M / (4 * c) :=
      sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
    have hd_ge : c + M / (4 * c) ≤ d := by
      rw [show d = (c + √r * z) / √(1 - r) from equicorrelatedThresholdShift_def r c z]
      have h1 : c + M / (4 * c) ≤ (c - M / (4 * c)) / (1 - r / 2) := by
        rw [le_div_iff₀ (by linarith)]
        dsimp only [r]
        have hident : (c - M / (4 * c)) - (c + M / (4 * c)) * (1 - M / c ^ 2 / 2) =
            M ^ 2 / (8 * c ^ 3) := by field_simp [hc.ne']; ring
        have hpos_rem : 0 ≤ M ^ 2 / (8 * c ^ 3) := by positivity
        linarith
      exact h1.trans (div_le_div₀ (by linarith) hnum_gt.le hs1r_pos hs1r_le)
    have hc_lt_d : c < d := by linarith [(by positivity : 0 < M / (4 * c))]
    have hd_pos : 0 < d := hc.trans hc_lt_d
    have hsq_le : (c ^ 2 - d ^ 2) / 2 ≤ -M / 4 := by
      have hd2 : (c + M / (4 * c)) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd_ge 2
      have hexp_sq : (c + M / (4 * c)) ^ 2 = c ^ 2 + M / 2 + (M / (4 * c)) ^ 2 := by
        field_simp [hc.ne']
        ring
      nlinarith [sq_nonneg (M / (4 * c))]
    have hnQ : (n : ℝ) * gaussianQ d ≤ Real.exp (-M / 4) := by
      have hQ_ub : gaussianQ d ≤ (gaussianPDFReal 0 1 c / c) * Real.exp (-M / 4) := by
        calc
          gaussianQ d ≤ gaussianPDFReal 0 1 d / d :=
            ((lt_div_iff₀' hd_pos).mpr (mul_gaussianQ_lt_gaussianPDFReal d)).le
          _ ≤ gaussianPDFReal 0 1 d / c :=
            div_le_div_of_nonneg_left (gaussianPDFReal_nonneg 0 1 d) hc hc_lt_d.le
          _ = (gaussianPDFReal 0 1 c / c) * Real.exp ((c ^ 2 - d ^ 2) / 2) := by
            rw [gaussianPDFReal_eq_mul_exp_sq_sub d c, mul_div_right_comm]
          _ ≤ (gaussianPDFReal 0 1 c / c) * Real.exp (-M / 4) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq_le)
              (div_nonneg (gaussianPDFReal_nonneg 0 1 c) hc.le)
      calc
        (n : ℝ) * gaussianQ d ≤ (n : ℝ) * ((gaussianPDFReal 0 1 c / c) * Real.exp (-M / 4)) :=
          mul_le_mul_of_nonneg_left hQ_ub (Nat.cast_nonneg n)
        _ = ((n : ℝ) * gaussianPDFReal 0 1 c / c) * Real.exp (-M / 4) := by ring
        _ ≤ 1 * Real.exp (-M / 4) := mul_le_mul_of_nonneg_right hpdf (Real.exp_nonneg _)
        _ = Real.exp (-M / 4) := one_mul _
    have hbernoulli := one_add_mul_le_pow (a := -gaussianQ d) (by linarith [gaussianQ_lt_one d]) n
    have hcdf_eq : cdf (gaussianReal 0 1) d = 1 + -gaussianQ d := by
      linarith [gaussianQ_eq_one_sub_cdf d]
    dsimp only [g]
    rw [hcdf_eq]
    linarith
  have hmeas_Ioi : (gaussianReal 0 1).real (Set.Ioi (-√M / 4)) = 1 - gaussianQ (√M / 4) := by
    rw [← gaussianQ_eq_measureReal_Ioi, show -√M / 4 = -(√M / 4) by ring, gaussianQ_neg]
  have hint_lb : (1 - Real.exp (-M / 4)) * (1 - gaussianQ (√M / 4)) ≤
      equicorrelatedAcceptanceProb n r c := by
    rw [equicorrelatedAcceptanceProb_eq_integral_gaussianReal ⟨hr_pos.le, hr_lt1⟩ c, ← hmeas_Ioi]
    exact (setIntegral_ge_of_const_le_real measurableSet_Ioi (measure_lt_top _ _).ne hg_lb
      hg_int.integrableOn).trans (setIntegral_le_integral hg_int (ae_of_all _ hg_nonneg))
  rw [equicorrelatedFWER_eq_one_sub_acceptanceProb]
  linarith [mul_nonneg (Real.exp_nonneg (-M / 4)) (gaussianQ_nonneg (√M / 4))]

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 ≤ (1 - x) * (2 * x + 1) := by nlinarith
  have h2 : (1 - x) * (2 * x + 1) ≤ (1 - x) * Real.exp (2 * x) :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * x)) (by linarith)
  have hprod : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by
    rw [← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg (-2 * x))
  rwa [one_mul, mul_assoc, hprod, mul_one] at h3

private lemma shift_bounds_on_Icc_neg_one_zero {M c r z : ℝ}
    (hM : 1 ≤ M) (hc : 0 < c) (hc2 : 4 * M < c ^ 2)
    (hr : r ∈ Set.Ioc 0 (M / c ^ 2)) (hz : z ∈ Set.Icc (-1 : ℝ) 0) :
    c / 2 < c - √M / c ∧ c - √M / c ≤ equicorrelatedThresholdShift r c z ∧
      equicorrelatedThresholdShift r c z ≤ c + 2 * M / c := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hsM_ge1 : 1 ≤ √M := Real.le_sqrt_of_sq_le (by linarith)
  have hr_quarter : r < 1 / 4 := hr.2.trans_lt ((div_lt_iff₀ (pow_pos hc 2)).mpr (by linarith))
  have h1r_pos : 0 < 1 - r := by linarith
  have hs1r_pos : 0 < √(1 - r) := Real.sqrt_pos.mpr h1r_pos
  have hs1r_le1 : √(1 - r) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hr.1])
  have h1r_le_sqrt : 1 - r ≤ √(1 - r) := Real.le_sqrt_of_sq_le (by nlinarith [hr.1, hr_quarter])
  have hsr_le : √r ≤ √M / c :=
    (Real.sqrt_le_sqrt hr.2).trans_eq (by rw [Real.sqrt_div hM_pos.le, Real.sqrt_sq hc.le])
  have h2sM_lt_c : 2 * √M < c := by
    have hsq : (2 * √M) ^ 2 < c ^ 2 := by rw [mul_pow, Real.sq_sqrt hM_pos.le]; linarith
    nlinarith [Real.sqrt_pos.mpr hM_pos]
  have hhalf_lt : c / 2 < c - √M / c := by
    have hdiv : √M / c < c / 2 := (div_lt_div_iff₀ hc two_pos).mpr (by nlinarith)
    linarith
  have hlo_num : c - √M / c ≤ c + √r * z := by
    have h1 : -√r ≤ √r * z := by nlinarith [hz.1, Real.sqrt_nonneg r]
    linarith [hsr_le]
  refine ⟨hhalf_lt, ?_, ?_⟩
  · rw [equicorrelatedThresholdShift_def, le_div_iff₀ hs1r_pos]
    nlinarith [hs1r_le1, hhalf_lt]
  · rw [equicorrelatedThresholdShift_def]
    have hcz_le : c + √r * z ≤ c := by nlinarith [hz.2, Real.sqrt_nonneg r]
    have h1 : (c + √r * z) / √(1 - r) ≤ c / (1 - r) :=
      div_le_div₀ hc.le hcz_le h1r_pos h1r_le_sqrt
    refine h1.trans ((div_le_iff₀ h1r_pos).mpr ?_)
    have hr_le : 1 - M / c ^ 2 ≤ 1 - r := sub_le_sub_left hr.2 1
    have hident : (c + 2 * M / c) * (1 - M / c ^ 2) - c = M * (c ^ 2 - 2 * M) / c ^ 3 := by
      field_simp [hc.ne']
      ring
    have hrem : 0 ≤ M * (c ^ 2 - 2 * M) / c ^ 3 :=
      div_nonneg (mul_nonneg hM_pos.le (by linarith)) (pow_nonneg hc.le 3)
    have hprod := mul_le_mul_of_nonneg_left hr_le (by positivity : 0 ≤ c + 2 * M / c)
    linarith

private lemma deriv_equicorrelatedAcceptanceProb_ge_on_Ioc {n : ℕ} {M c r : ℝ}
    (hn : 2 ≤ n) (hM : 1 ≤ M) (hc : 0 < c) (hc2 : 4 * M < c ^ 2)
    (hpdf : (n : ℝ) * gaussianPDFReal 0 1 c / c ≤ 1)
    (hr : r ∈ Set.Ioc 0 (M / c ^ 2)) :
    (1 / 4) * Real.exp (-4 * Real.exp (√M)) * Real.exp (-5 * M) * gaussianPDFReal 0 1 1 *
        ((n : ℝ) * gaussianPDFReal 0 1 c / c) ^ 2 * c ^ 2 ≤
      deriv (fun s ↦ equicorrelatedAcceptanceProb n s c) r := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hr_quarter : r < 1 / 4 := hr.2.trans_lt ((div_lt_iff₀ (pow_pos hc 2)).mpr (by linarith))
  have hr_ioo : r ∈ Set.Ioo 0 1 := ⟨hr.1, by linarith⟩
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_ioo.2
  have hφ1_pos : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
  have hφc_pos : 0 < gaussianPDFReal 0 1 c := gaussianPDFReal_pos 0 1 c one_ne_zero
  let g : ℝ → ℝ := fun z ↦
    cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ (n - 2) *
      gaussianPDFReal 0 1 (equicorrelatedThresholdShift r c z) ^ 2 * gaussianPDFReal 0 1 z
  have hg_cont : Continuous g := by
    have hφ : Continuous (gaussianPDFReal 0 1) :=
      (TauCeti.Probability.contDiff_gaussianPDFReal (n := (1 : WithTop ℕ∞)) 0 1).continuous
    have hshift : Continuous (equicorrelatedThresholdShift r c) := by
      rw [funext (equicorrelatedThresholdShift_def r c)]
      fun_prop
    exact (continuous_cdf_shift_pow (n - 2) r c).mul ((hφ.comp hshift).pow 2) |>.mul hφ
  have hg_int : Integrable g := by
    have hφ_int : Integrable (gaussianPDFReal 0 1) :=
      ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp (integrable_const (1 : ℝ))).congr
        (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_one])
    refine hφ_int.mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [g]
    set d : ℝ := equicorrelatedThresholdShift r c z
    have hcdf0 := cdf_nonneg (gaussianReal 0 1) d
    have hφ0 := gaussianPDFReal_nonneg 0 1 d
    have hφ1 : gaussianPDFReal 0 1 d ≤ 1 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hsp : (√(2 * π))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi]))
      have hexp : Real.exp (-(d ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hexp).trans hsp
    have hφz0 := gaussianPDFReal_nonneg 0 1 z
    rw [Real.norm_of_nonneg (by positivity)]
    have hp1 : cdf (gaussianReal 0 1) d ^ (n - 2) ≤ 1 :=
      pow_le_one₀ hcdf0 (cdf_le_one (gaussianReal 0 1) d)
    have hp2 : gaussianPDFReal 0 1 d ^ 2 ≤ 1 := pow_le_one₀ hφ0 hφ1
    exact mul_le_of_le_one_left hφz0
      ((mul_le_of_le_one_right (pow_nonneg hcdf0 (n - 2)) hp2).trans hp1)
  have hg_nonneg (z : ℝ) : 0 ≤ g z := by
    dsimp only [g]
    have hcdf0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift r c z)
    have hφ0 := gaussianPDFReal_nonneg 0 1 (equicorrelatedThresholdShift r c z)
    have hφz0 := gaussianPDFReal_nonneg 0 1 z
    positivity
  let m₀ : ℝ := Real.exp (-4 * Real.exp (√M)) * Real.exp (-5 * M) *
    gaussianPDFReal 0 1 1 * gaussianPDFReal 0 1 c ^ 2
  have hg_lb : ∀ z ∈ Set.Icc (-1 : ℝ) 0, m₀ ≤ g z := by
    intro z hz
    obtain ⟨hhalf_lt, hd_lo, hd_hi⟩ := shift_bounds_on_Icc_neg_one_zero hM hc hc2 hr hz
    set d : ℝ := equicorrelatedThresholdShift r c z
    have hd_gt_half : c / 2 < d := hhalf_lt.trans_le hd_lo
    have hd_pos : 0 < d := (half_pos hc).trans hd_gt_half
    have hφd_sq_ge : Real.exp (-5 * M) * gaussianPDFReal 0 1 c ^ 2 ≤ gaussianPDFReal 0 1 d ^ 2 := by
      have hd_sq_le : d ^ 2 ≤ c ^ 2 + 5 * M := by
        have h1 : d ^ 2 ≤ (c + 2 * M / c) ^ 2 := pow_le_pow_left₀ hd_pos.le hd_hi 2
        have h2 : (c + 2 * M / c) ^ 2 = c ^ 2 + 4 * M + 4 * M ^ 2 / c ^ 2 := by
          field_simp [hc.ne']; ring
        have h3 : 4 * M ^ 2 / c ^ 2 < M := (div_lt_iff₀ (pow_pos hc 2)).mpr (by nlinarith)
        linarith
      rw [gaussianPDFReal_eq_mul_exp_sq_sub d c, mul_pow, ← Real.exp_nat_mul,
        show (2 : ℕ) * ((c ^ 2 - d ^ 2) / 2) = c ^ 2 - d ^ 2 by push_cast; ring,
        mul_comm (Real.exp (-5 * M))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
    have hcdf_pow_ge : Real.exp (-4 * Real.exp (√M)) ≤ cdf (gaussianReal 0 1) d ^ (n - 2) := by
      have hQd_half : gaussianQ d ≤ 1 / 2 := by
        rw [← gaussianQ_zero]
        exact (strictAnti_gaussianQ hd_pos).le
      have hQd_ub : gaussianQ d ≤ 2 * Real.exp (√M) * (gaussianPDFReal 0 1 c / c) := by
        have hgordon : gaussianQ d ≤ gaussianPDFReal 0 1 d / d :=
          ((lt_div_iff₀' hd_pos).mpr (mul_gaussianQ_lt_gaussianPDFReal d)).le
        have hden : gaussianPDFReal 0 1 d / d ≤ 2 * (gaussianPDFReal 0 1 d / c) :=
          (div_le_div_of_nonneg_left (gaussianPDFReal_nonneg 0 1 d) (half_pos hc)
            hd_gt_half.le).trans_eq (by ring)
        have hd_sq_ge : c ^ 2 - 2 * √M ≤ d ^ 2 := by
          have h1 : (c - √M / c) ^ 2 ≤ d ^ 2 :=
            pow_le_pow_left₀ (by linarith [hhalf_lt, half_pos hc]) hd_lo 2
          have h2 : (c - √M / c) ^ 2 = c ^ 2 - 2 * √M + (√M / c) ^ 2 := by
            field_simp [hc.ne']; ring
          nlinarith [sq_nonneg (√M / c)]
        have hφd_ub : gaussianPDFReal 0 1 d ≤ gaussianPDFReal 0 1 c * Real.exp (√M) := by
          rw [gaussianPDFReal_eq_mul_exp_sq_sub d c]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hφc_pos.le
        calc
          gaussianQ d ≤ 2 * (gaussianPDFReal 0 1 d / c) := hgordon.trans hden
          _ ≤ 2 * (gaussianPDFReal 0 1 c * Real.exp (√M) / c) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hφd_ub hc.le) zero_le_two
          _ = 2 * Real.exp (√M) * (gaussianPDFReal 0 1 c / c) := by ring
      have hexp_step : Real.exp (-2 * gaussianQ d) ≤ cdf (gaussianReal 0 1) d := by
        have hcdf_eq : cdf (gaussianReal 0 1) d = 1 - gaussianQ d := by
          linarith [gaussianQ_eq_one_sub_cdf d]
        rw [hcdf_eq]
        exact exp_neg_two_mul_le_one_sub (gaussianQ_nonneg d) hQd_half
      have hpow_exp : Real.exp (((n - 2 : ℕ) : ℝ) * (-2 * gaussianQ d)) ≤
          cdf (gaussianReal 0 1) d ^ (n - 2) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_nonneg _) hexp_step (n - 2)
      have hexp_arg : -4 * Real.exp (√M) ≤ ((n - 2 : ℕ) : ℝ) * (-2 * gaussianQ d) := by
        have hn_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 2)
        have hprod1 : ((n - 2 : ℕ) : ℝ) * (2 * gaussianQ d) ≤ (n : ℝ) * (2 * gaussianQ d) :=
          mul_le_mul_of_nonneg_right hn_le (mul_nonneg zero_le_two (gaussianQ_nonneg d))
        have hprod2 : (n : ℝ) * (2 * gaussianQ d) ≤
            4 * Real.exp (√M) * ((n : ℝ) * gaussianPDFReal 0 1 c / c) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQd_ub zero_le_two)
            (Nat.cast_nonneg n)).trans_eq (by ring)
        have hprod3 := mul_le_of_le_one_right (by positivity : 0 ≤ 4 * Real.exp (√M)) hpdf
        linarith
      exact (Real.exp_le_exp.mpr hexp_arg).trans hpow_exp
    have hφz_ge : gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 z := by
      have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨hz.1, by linarith [hz.2]⟩
      have heven : gaussianPDFReal 0 1 z = gaussianPDFReal 0 1 |z| := by
        rcases abs_choice z with h | h <;> rw [h]
        exact (TauCeti.Probability.gaussianPDFReal_zero_neg 1 z).symm
      rw [heven]
      exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 (abs_nonneg z) zero_le_one hz_abs
    dsimp only [m₀, g]
    have hcdf_d0 := cdf_nonneg (gaussianReal 0 1) d
    have hφd0 := gaussianPDFReal_nonneg 0 1 d
    have h12 := mul_le_mul hcdf_pow_ge hφd_sq_ge (by positivity) (by positivity)
    have h123 := mul_le_mul h12 hφz_ge hφ1_pos.le (by positivity)
    linarith
  have hint_lb : m₀ ≤ ∫ z, g z := by
    have hvol : volume.real (Set.Icc (-1 : ℝ) 0) = 1 := by
      rw [Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      norm_num
    have hset := setIntegral_ge_of_const_le_real measurableSet_Icc measure_Icc_lt_top.ne hg_lb
      hg_int.integrableOn
    rw [hvol, mul_one] at hset
    exact hset.trans (setIntegral_le_integral hg_int (ae_of_all _ hg_nonneg))
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnum_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hpre_ge : (n : ℝ) ^ 2 / 4 ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * (1 - r)) := by
    have hnum : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have hden : 2 * (1 - r) ≤ 2 := by linarith [hr.1]
    have hdiv := div_le_div₀ hnum_nn hnum (by positivity) hden
    linarith
  rw [deriv_equicorrelatedAcceptanceProb_eq_plackett hn hr_ioo c]
  have hm₀_nonneg : 0 ≤ m₀ := by dsimp only [m₀]; positivity
  calc
    (1 / 4) * Real.exp (-4 * Real.exp (√M)) * Real.exp (-5 * M) * gaussianPDFReal 0 1 1 *
        ((n : ℝ) * gaussianPDFReal 0 1 c / c) ^ 2 * c ^ 2
      = ((n : ℝ) ^ 2 / 4) * m₀ := by dsimp only [m₀]; field_simp [hc.ne']
    _ ≤ ((n : ℝ) * ((n : ℝ) - 1) / (2 * (1 - r))) * ∫ z, g z :=
        mul_le_mul hpre_ge hint_lb hm₀_nonneg (div_nonneg hnum_nn (by positivity))

/-- For $\alpha \in (0, 1)$, $b \in [0, 1)$, and any threshold sequence satisfying
$n\,Q(c_n) \to \alpha$, the family-wise error rate eventually lies strictly below the chord line
$\mathscr{L}_n(\rho, Q(c_n))$ simultaneously for all $\rho \in (0, b]$. -/
theorem eventually_equicorrelatedFWER_lt_fwerChordLine_on_Ioc {c : ℕ → ℝ} {α b : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hb : b ∈ Set.Ico 0 1) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Ioc 0 b,
      equicorrelatedFWER n ρ (c n) < fwerChordLine n ρ (gaussianQ (c n)) := by
  rcases eq_or_lt_of_le hb.1 with rfl | hb_pos
  · exact Eventually.of_forall fun _ ρ hρ ↦ False.elim (lt_irrefl 0 (hρ.1.trans_le hρ.2))
  · have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
    have hexp_lt1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hα.1])
    let η : ℝ := (1 - b) * (1 - Real.exp (-α)) / 2
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    obtain ⟨M, hM1, hM_lt⟩ := exists_scale_exp_add_gaussianQ_lt hη_pos
    have hM_pos : 0 < M := zero_lt_one.trans_le hM1
    let K : ℝ := (1 / 4) * Real.exp (-4 * Real.exp (√M)) * Real.exp (-5 * M) *
      gaussianPDFReal 0 1 1
    have hK_pos : 0 < K := by
      dsimp only [K]
      have hφ1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
      positivity
    have hc_top := tendsto_threshold_atTop hc
    have hsq_top : Tendsto (fun n : ℕ ↦ c n ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hc_top
    have hpdf_lim := tendsto_mul_gaussianPDFReal_div_threshold hc
    have hslope_top : Tendsto (fun n : ℕ ↦
        K * ((n : ℝ) * gaussianPDFReal 0 1 (c n) / c n) ^ 2 * c n ^ 2) atTop atTop := by
      have hcoef : Tendsto (fun n : ℕ ↦ K * ((n : ℝ) * gaussianPDFReal 0 1 (c n) / c n) ^ 2)
          atTop (nhds (K * α ^ 2)) := (hpdf_lim.pow 2).const_mul K
      exact hcoef.pos_mul_atTop (mul_pos hK_pos (pow_pos hα.1 2)) hsq_top
    have hchord_lim : Tendsto (fun n : ℕ ↦
        (1 - b) * (1 - gaussianQ (c n) - (1 - gaussianQ (c n)) ^ n)) atTop (nhds (2 * η)) := by
      have hsub := (((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_gaussianQ_threshold_zero hc)).sub
        (tendsto_one_sub_pow_of_tendsto_mul hc)).const_mul (1 - b)
      have heq : (1 - b) * (1 - 0 - Real.exp (-α)) = 2 * η := by dsimp only [η]; ring
      rwa [heq] at hsub
    filter_upwards [eventually_ge_atTop 2,
      hc_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hsq_top.eventually (eventually_gt_atTop (max (4 * M) (M / b))),
      hpdf_lim.eventually (eventually_lt_nhds hα.2),
      hslope_top.eventually (eventually_gt_atTop (1 : ℝ)),
      hchord_lim.eventually (eventually_gt_nhds (by linarith : η < 2 * η))]
      with n hn2 hcn hc2_max hpdf_lt1 hslope_gt1 hchord_gt ρ hρ
    have hc2_4M : 4 * M < c n ^ 2 := (le_max_left _ _).trans_lt hc2_max
    have hc2_Mb : M / b < c n ^ 2 := (le_max_right _ _).trans_lt hc2_max
    set r_n : ℝ := M / c n ^ 2
    have hrn_pos : 0 < r_n := div_pos hM_pos (pow_pos hcn 2)
    have hrn_lt_b : r_n < b :=
      (div_lt_iff₀ (pow_pos hcn 2)).mpr (((div_lt_iff₀ hb_pos).mp hc2_Mb).trans_eq (mul_comm _ _))
    rcases le_or_gt ρ r_n with hρ_le | hρ_gt
    · let H : ℝ → ℝ := fun s ↦ equicorrelatedAcceptanceProb n s (c n)
      have hρ_lt1 : ρ < 1 := (hρ_le.trans_lt hrn_lt_b).trans hb.2
      have hcont : ContinuousOn H (Set.Icc 0 ρ) :=
        (continuousOn_equicorrelatedAcceptanceProb (by omega : 0 < n) (c n)).mono
          (fun s hs ↦ ⟨hs.1, hs.2.trans hρ_lt1.le⟩)
      have hdiff : DifferentiableOn ℝ H (Set.Ioo 0 ρ) :=
        (differentiableOn_equicorrelatedAcceptanceProb n (c n)).mono
          (fun s hs ↦ ⟨hs.1, hs.2.trans hρ_lt1⟩)
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope H hρ.1 hcont hdiff
      have hderiv_gt1 : 1 < deriv H ξ :=
        hslope_gt1.trans_le (deriv_equicorrelatedAcceptanceProb_ge_on_Ioc hn2 hM1 hcn hc2_4M
          hpdf_lt1.le ⟨hξ_mem.1, hξ_mem.2.le.trans hρ_le⟩)
      rw [hξ_eq, sub_zero, lt_div_iff₀ hρ.1, one_mul] at hderiv_gt1
      set q : ℝ := gaussianQ (c n)
      have hS_le1 : 1 - q - (1 - q) ^ n ≤ 1 := by
        have hq0 : 0 ≤ q := gaussianQ_nonneg (c n)
        have hpow0 : 0 ≤ (1 - q) ^ n := pow_nonneg (by linarith [gaussianQ_lt_one (c n)]) n
        linarith
      have hmul_le : ρ * (1 - q - (1 - q) ^ n) ≤ ρ := mul_le_of_le_one_right hρ.1.le hS_le1
      have hH0 : H 0 = (1 - q) ^ n := equicorrelatedAcceptanceProb_zero n (c n)
      rw [fwerChordLine_def, equicorrelatedFWER_eq_one_sub_acceptanceProb]
      dsimp only [H] at hderiv_gt1 hH0
      linarith
    · have hfwer_rn : equicorrelatedFWER n r_n (c n) < η :=
        (equicorrelatedFWER_div_sq_le hM_pos hcn (by linarith) hpdf_lt1.le).trans_lt hM_lt
      have hfwer_lt : equicorrelatedFWER n ρ (c n) < η :=
        (strictAntiOn_equicorrelatedFWER hn2 (c n)
          ⟨hrn_pos.le, (hrn_lt_b.trans hb.2).le⟩ ⟨hρ.1.le, hρ.2.trans hb.2.le⟩ hρ_gt).trans hfwer_rn
      set q : ℝ := gaussianQ (c n)
      set S : ℝ := 1 - q - (1 - q) ^ n
      have hS_pos : 0 < S := pos_of_mul_pos_right (hη_pos.trans hchord_gt) h1b_pos.le
      have hchord_ge : (1 - b) * S ≤ fwerChordLine n ρ q := by
        rw [fwerChordLine_def]
        have h1 := mul_le_mul_of_nonneg_right (sub_le_sub_left hρ.2 1) hS_pos.le
        linarith [gaussianQ_nonneg (c n)]
      exact hfwer_lt.trans (hchord_gt.trans_le hchord_ge)

/-- For $\alpha \in (0, 1)$, $b \in [0, 1)$, and any threshold sequence satisfying
$n\,Q(c_n) \to \alpha$, the family-wise error rate is eventually bounded above by the chord line
$\mathscr{L}_n(\rho, Q(c_n))$ uniformly across all $\rho \in [0, b]$. -/
theorem eventually_equicorrelatedFWER_le_fwerChordLine_on_Icc {c : ℕ → ℝ} {α b : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hb : b ∈ Set.Ico 0 1) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc 0 b,
      equicorrelatedFWER n ρ (c n) ≤ fwerChordLine n ρ (gaussianQ (c n)) := by
  filter_upwards [eventually_equicorrelatedFWER_lt_fwerChordLine_on_Ioc hα hc hb] with n hn ρ hρ
  rcases eq_or_lt_of_le hρ.1 with rfl | hpos
  · exact (equicorrelatedFWER_zero_eq_fwerChordLine n (c n)).le
  · exact (hn ρ ⟨hpos, hρ.2⟩).le

/-- Pointwise eventual chord-line upper bound on $[0, 1]$: for every $\rho \in [0, 1]$ and any
threshold sequence with $n\,Q(c_n) \to \alpha \in (0, 1)$, eventually
$\mathrm{FWER}_n(\rho, c_n) \le \mathscr{L}_n(\rho, Q(c_n))$. -/
theorem eventually_equicorrelatedFWER_le_fwerChordLine {c : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hρ : ρ ∈ Set.Icc 0 1) :
    ∀ᶠ n in atTop, equicorrelatedFWER n ρ (c n) ≤ fwerChordLine n ρ (gaussianQ (c n)) := by
  rcases eq_or_lt_of_le hρ.2 with rfl | hlt
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (equicorrelatedFWER_one_eq_fwerChordLine hn (c n)).le
  · filter_upwards [eventually_equicorrelatedFWER_le_fwerChordLine_on_Icc hα hc ⟨hρ.1, hlt⟩]
      with n hn
    exact hn ρ ⟨hρ.1, le_rfl⟩

/-- Global uniform asymptotic chord-line bound across $[0, 1]$: for every $\varepsilon > 0$ and any
threshold sequence with $n\,Q(c_n) \to \alpha \in (0, 1)$, eventually
$\mathrm{FWER}_n(\rho, c_n) \le \mathscr{L}_n(\rho, Q(c_n)) + \varepsilon$ for all
$\rho \in [0, 1]$. -/
theorem eventually_equicorrelatedFWER_le_fwerChordLine_add_eps {c : ℕ → ℝ} {α ε : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianQ (c n)) atTop (nhds α))
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc 0 1,
      equicorrelatedFWER n ρ (c n) ≤ fwerChordLine n ρ (gaussianQ (c n)) + ε := by
  have hhalf_ico : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_ioc : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  filter_upwards [eventually_ge_atTop 2,
    eventually_equicorrelatedFWER_le_fwerChordLine_on_Icc hα hc hhalf_ico,
    (tendsto_equicorrelatedFWER_of_pos hc hhalf_ioc).eventually (eventually_lt_nhds hε)]
    with n hn2 hleft hright ρ hρ
  rcases le_total ρ (1 / 2) with hle | hge
  · linarith [hleft ρ ⟨hρ.1, hle⟩]
  · have hanti := (strictAntiOn_equicorrelatedFWER hn2 (c n)).antitoneOn
      ⟨by norm_num, by norm_num⟩ hρ hge
    have hnonneg := fwerChordLine_nonneg n hρ
      ⟨gaussianQ_nonneg (c n), (gaussianQ_lt_one (c n)).le⟩
    linarith

/-- Uniform eventual chord-line upper bound on $[0, b]$ ($b \in [0, 1)$) in terms of a
per-hypothesis test-size sequence $\alpha_n$ satisfying $n\,\alpha_n \to \alpha \in (0, 1)$ and its
critical values $z_{\alpha_n}$. -/
theorem eventually_fwer_criticalValue_le_chordLine_on_Icc {αSeq : ℕ → ℝ} {α b : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α))
    (hb : b ∈ Set.Ico 0 1) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc 0 b,
      equicorrelatedFWER n ρ (gaussianCriticalValue (αSeq n)) ≤
        fwerChordLine n ρ (αSeq n) := by
  filter_upwards [eventually_mem_Ioo_of_tendsto_mul hα.1 hlim,
    eventually_equicorrelatedFWER_le_fwerChordLine_on_Icc hα
      (tendsto_mul_gaussianQ_gaussianCriticalValue hα.1 hlim) hb] with n hmem hbound ρ hρ
  simpa [gaussianQ_gaussianCriticalValue hmem] using hbound ρ hρ

/-- Pointwise eventual chord-line upper bound on $[0, 1]$ in terms of a per-hypothesis test-size
sequence $\alpha_n$ satisfying $n\,\alpha_n \to \alpha \in (0, 1)$ and its critical values
$z_{\alpha_n}$. -/
theorem eventually_fwer_criticalValue_le_chordLine {αSeq : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α))
    (hρ : ρ ∈ Set.Icc 0 1) :
    ∀ᶠ n in atTop,
      equicorrelatedFWER n ρ (gaussianCriticalValue (αSeq n)) ≤
        fwerChordLine n ρ (αSeq n) := by
  filter_upwards [eventually_mem_Ioo_of_tendsto_mul hα.1 hlim,
    eventually_equicorrelatedFWER_le_fwerChordLine hα
      (tendsto_mul_gaussianQ_gaussianCriticalValue hα.1 hlim) hρ] with n hmem hbound
  simpa [gaussianQ_gaussianCriticalValue hmem] using hbound

/-- Global uniform $\varepsilon$-asymptotic chord-line bound across $[0, 1]$ for per-hypothesis test
sizes $\alpha_n$ satisfying $n\,\alpha_n \to \alpha \in (0, 1)$. -/
theorem eventually_fwer_criticalValue_le_chordLine_add_eps {αSeq : ℕ → ℝ} {α ε : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α))
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc 0 1,
      equicorrelatedFWER n ρ (gaussianCriticalValue (αSeq n)) ≤
        fwerChordLine n ρ (αSeq n) + ε := by
  filter_upwards [eventually_mem_Ioo_of_tendsto_mul hα.1 hlim,
    eventually_equicorrelatedFWER_le_fwerChordLine_add_eps hα
      (tendsto_mul_gaussianQ_gaussianCriticalValue hα.1 hlim) hε] with n hmem hbound ρ hρ
  simpa [gaussianQ_gaussianCriticalValue hmem] using hbound ρ hρ

/-! ### Linear envelope $\alpha_n[n - (n - 1)\rho]$ and equicorrelated Bonferroni bound -/

/-- Algebraic linear-envelope upper bound $\mathscr{L}_n(\rho, a) \le a[n - (n - 1)\rho]$ for all
$n \in \mathbb{N}$, $\rho \in [0, 1]$, and $a \in [0, 1]$. -/
theorem fwerChordLine_le_linearEnvelope (n : ℕ) {ρ a : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (ha : a ∈ Set.Icc 0 1) :
    fwerChordLine n ρ a ≤ a * ((n : ℝ) - ((n : ℝ) - 1) * ρ) := by
  have hbern : 1 - (1 - a) ^ n ≤ (n : ℝ) * a := by
    have h := one_add_mul_le_pow (a := -a) (by linarith [ha.2]) n
    linarith [show (1 + -a) ^ n = (1 - a) ^ n by ring]
  rw [fwerChordLine_eq_affine_comb]
  have hmul : (1 - ρ) * (1 - (1 - a) ^ n) ≤ (1 - ρ) * ((n : ℝ) * a) :=
    mul_le_mul_of_nonneg_left hbern (sub_nonneg.mpr hρ.2)
  linarith

/-- Uniform eventual linear-envelope bound $\mathrm{FWER}_n(\rho, z_{\alpha_n}) \le
\alpha_n[n - (n - 1)\rho]$ across $\rho \in [0, b]$ for every $b \in [0, 1)$ when
$n\,\alpha_n \to \alpha \in (0, 1)$. -/
theorem eventually_fwer_criticalValue_le_linearEnvelope_on_Icc {αSeq : ℕ → ℝ} {α b : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α))
    (hb : b ∈ Set.Ico 0 1) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc 0 b,
      equicorrelatedFWER n ρ (gaussianCriticalValue (αSeq n)) ≤
        αSeq n * ((n : ℝ) - ((n : ℝ) - 1) * ρ) := by
  filter_upwards [eventually_mem_Ioo_of_tendsto_mul hα.1 hlim,
    eventually_fwer_criticalValue_le_chordLine_on_Icc hα hlim hb] with n hmem hchord ρ hρ
  exact (hchord ρ hρ).trans
    (fwerChordLine_le_linearEnvelope n ⟨hρ.1, hρ.2.trans hb.2.le⟩ ⟨hmem.1.le, hmem.2.le⟩)

/-- Pointwise eventual linear-envelope bound $\mathrm{FWER}_n(\rho, z_{\alpha_n}) \le
\alpha_n[n - (n - 1)\rho]$ for every $\rho \in [0, 1]$ when $n\,\alpha_n \to \alpha \in (0, 1)$. -/
theorem eventually_fwer_criticalValue_le_linearEnvelope {αSeq : ℕ → ℝ} {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * αSeq n) atTop (nhds α))
    (hρ : ρ ∈ Set.Icc 0 1) :
    ∀ᶠ n in atTop,
      equicorrelatedFWER n ρ (gaussianCriticalValue (αSeq n)) ≤
        αSeq n * ((n : ℝ) - ((n : ℝ) - 1) * ρ) := by
  filter_upwards [eventually_mem_Ioo_of_tendsto_mul hα.1 hlim,
    eventually_fwer_criticalValue_le_chordLine hα hlim hρ] with n hmem hchord
  exact hchord.trans (fwerChordLine_le_linearEnvelope n hρ ⟨hmem.1.le, hmem.2.le⟩)

/-- Classical finite-sample Bonferroni union bound $\mathrm{FWER}_n(\rho, c) \le n\,Q(c)$ for all
$n \in \mathbb{N}$, $\rho \in [0, 1]$, and $c \in \mathbb{R}$. -/
theorem equicorrelatedFWER_le_mul_gaussianQ (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (c : ℝ) :
    equicorrelatedFWER n ρ c ≤ (n : ℝ) * gaussianQ c := by
  have hevent : {x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < x i} =
      ⋃ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | c < x i} := by ext x; simp
  have hcoord (i : Fin n) :
      (equicorrelatedGaussian n ρ).real {x : EuclideanSpace ℝ (Fin n) | c < x i} =
        gaussianQ c := by
    rw [(hasLaw_eval_equicorrelatedGaussian hρ i).measureReal_eq
      (p := fun y : ℝ ↦ c < y) measurableSet_Ioi]
    exact (gaussianQ_eq_measureReal_Ioi c).symm
  rw [equicorrelatedFWER_def, hevent]
  exact (measureReal_iUnion_fintype_le _).trans_eq (by simp [hcoord])

/-- Classical finite-sample Bonferroni FWER control: for $0 < \alpha < n$ and $\rho \in [0, 1]$,
testing at `bonferroniThreshold α n` controls the family-wise error rate at level $\alpha$. -/
theorem equicorrelatedFWER_bonferroniThreshold_le {α : ℝ} {n : ℕ} {ρ : ℝ}
    (hα : 0 < α) (hn : α < (n : ℝ)) (hρ : ρ ∈ Set.Icc 0 1) :
    equicorrelatedFWER n ρ (bonferroniThreshold α n) ≤ α := by
  have hn_ne : (n : ℝ) ≠ 0 := (hα.trans hn).ne'
  calc
    equicorrelatedFWER n ρ (bonferroniThreshold α n) ≤
        (n : ℝ) * gaussianQ (bonferroniThreshold α n) :=
      equicorrelatedFWER_le_mul_gaussianQ n hρ (bonferroniThreshold α n)
    _ = (n : ℝ) * (α / (n : ℝ)) := by rw [gaussianQ_bonferroniThreshold hα hn]
    _ = α := mul_div_cancel₀ α hn_ne

/-- Under Bonferroni test sizes $\alpha_n = \alpha / n$, the linear envelope
$(\alpha / n)[n - (n - 1)\rho]$ converges to $\alpha(1 - \rho)$ as $n \to \infty$. -/
theorem tendsto_bonferroni_linearEnvelope (α ρ : ℝ) :
    Tendsto (fun n : ℕ ↦ (α / (n : ℝ)) * ((n : ℝ) - ((n : ℝ) - 1) * ρ))
      atTop (nhds (α * (1 - ρ))) := by
  have hrem : Tendsto (fun n : ℕ ↦ α * (1 - ρ) + (α * ρ) / (n : ℝ))
      atTop (nhds (α * (1 - ρ) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hrem
  refine hrem.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]
  ring

/-- For $\alpha > 0$ and $\rho \in [0, 1)$, the asymptotic family-wise error rate lies strictly
below the Bonferroni correlation bound $\alpha(1 - \rho)$. -/
theorem asymptoticFWER_lt_mul_one_sub {α ρ : ℝ} (hα : 0 < α) (hρ : ρ ∈ Set.Ico 0 1) :
    asymptoticFWER α ρ < α * (1 - ρ) := by
  have h1_lt : 1 - Real.exp (-α) < α := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hα.ne')]
  calc
    asymptoticFWER α ρ ≤ (1 - ρ) * (1 - Real.exp (-α)) :=
      asymptoticFWER_le_chord_limit hα.le ⟨hρ.1, hρ.2.le⟩
    _ < (1 - ρ) * α := mul_lt_mul_of_pos_left h1_lt (sub_pos.mpr hρ.2)
    _ = α * (1 - ρ) := mul_comm _ _

/-- For $\alpha \ge 0$ and $\rho \in [0, 1]$, the asymptotic family-wise error rate is at most
$\alpha(1 - \rho)$. -/
theorem asymptoticFWER_le_mul_one_sub {α ρ : ℝ} (hα : 0 ≤ α) (hρ : ρ ∈ Set.Icc 0 1) :
    asymptoticFWER α ρ ≤ α * (1 - ρ) := by
  have h1_le : 1 - Real.exp (-α) ≤ α := by linarith [Real.add_one_le_exp (-α)]
  calc
    asymptoticFWER α ρ ≤ (1 - ρ) * (1 - Real.exp (-α)) := asymptoticFWER_le_chord_limit hα hρ
    _ ≤ (1 - ρ) * α := mul_le_mul_of_nonneg_left h1_le (sub_nonneg.mpr hρ.2)
    _ = α * (1 - ρ) := mul_comm _ _

private lemma tendsto_mul_div_natCast (α : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (α / (n : ℝ))) atTop (nhds α) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (mul_div_cancel₀ α (Nat.cast_ne_zero.mpr (by omega))).symm

/-- For $\alpha \in (0, 1)$ and every $b \in [0, 1)$, the Bonferroni procedure's family-wise error
rate eventually satisfies $\mathrm{FWER}_n(\rho, z_{\alpha / n}) < \alpha(1 - \rho)$ uniformly
across all $\rho \in [0, b]$. -/
theorem eventually_equicorrelatedFWER_bonferroniThreshold_lt_on_Icc {α b : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ico 0 1) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc 0 b,
      equicorrelatedFWER n ρ (bonferroniThreshold α n) < α * (1 - ρ) := by
  have hlim := tendsto_mul_div_natCast α
  have hexp_gt : -α + 1 < Real.exp (-α) := Real.add_one_lt_exp (neg_ne_zero.mpr hα.1.ne')
  set δ : ℝ := α - (1 - Real.exp (-α))
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hgap_pos : 0 < (1 - b) * δ := mul_pos (sub_pos.mpr hb.2) hδ_pos
  have herr_zero : Tendsto (fun n : ℕ ↦
      |Real.exp (-α) - (1 - α / (n : ℝ)) ^ n| + α / (n : ℝ)) atTop (nhds 0) := by
    have hpow := tendsto_one_sub_pow_of_tendsto_mul hlim
    have h1 : Tendsto (fun n : ℕ ↦ |Real.exp (-α) - (1 - α / (n : ℝ)) ^ n|) atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := Real.exp (-α))).sub hpow).abs
    have h2 : Tendsto (fun n : ℕ ↦ α / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.add h2
  filter_upwards [eventually_fwer_criticalValue_le_chordLine_on_Icc hα hlim hb,
    herr_zero.eventually (eventually_lt_nhds hgap_pos)] with n hchord herr ρ hρ
  rw [bonferroniThreshold_def]
  have hρ_le1 : ρ ≤ 1 := hρ.2.trans hb.2.le
  have hchord_diff : fwerChordLine n ρ (α / (n : ℝ)) - (1 - ρ) * (1 - Real.exp (-α)) ≤
      |Real.exp (-α) - (1 - α / (n : ℝ)) ^ n| + α / (n : ℝ) := by
    have hident : fwerChordLine n ρ (α / (n : ℝ)) - (1 - ρ) * (1 - Real.exp (-α)) =
        (1 - ρ) * (Real.exp (-α) - (1 - α / (n : ℝ)) ^ n) + ρ * (α / (n : ℝ)) := by
      rw [fwerChordLine_eq_affine_comb]
      ring
    rw [hident]
    have h1 : (1 - ρ) * (Real.exp (-α) - (1 - α / (n : ℝ)) ^ n) ≤
        |Real.exp (-α) - (1 - α / (n : ℝ)) ^ n| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hρ_le1)).trans
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hρ.1]))
    have h2 : ρ * (α / (n : ℝ)) ≤ α / (n : ℝ) :=
      mul_le_of_le_one_left (div_nonneg hα.1.le (Nat.cast_nonneg n)) hρ_le1
    linarith
  have hgap_le : (1 - b) * δ ≤ (1 - ρ) * δ :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hρ.2 1) hδ_pos.le
  have htarget : (1 - ρ) * (1 - Real.exp (-α)) + (1 - ρ) * δ = α * (1 - ρ) := by
    dsimp only [δ]; ring
  linarith [hchord ρ hρ]

/-- For $\alpha \in (0, 1)$ and every $b \in [0, 1)$, the Bonferroni procedure's family-wise error
rate is eventually bounded above by $\alpha(1 - \rho)$ uniformly across all $\rho \in [0, b]$. -/
theorem eventually_equicorrelatedFWER_bonferroniThreshold_le_on_Icc {α b : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ico 0 1) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc 0 b,
      equicorrelatedFWER n ρ (bonferroniThreshold α n) ≤ α * (1 - ρ) := by
  filter_upwards [eventually_equicorrelatedFWER_bonferroniThreshold_lt_on_Icc hα hb]
    with n hn ρ hρ
  exact (hn ρ hρ).le

/-- Pointwise eventual strict Bonferroni bound: for $\alpha \in (0, 1)$ and every
$\rho \in [0, 1)$, eventually $\mathrm{FWER}_n(\rho, z_{\alpha / n}) < \alpha(1 - \rho)$. -/
theorem eventually_equicorrelatedFWER_bonferroniThreshold_lt {α ρ : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hρ : ρ ∈ Set.Ico 0 1) :
    ∀ᶠ n in atTop, equicorrelatedFWER n ρ (bonferroniThreshold α n) < α * (1 - ρ) := by
  filter_upwards [eventually_equicorrelatedFWER_bonferroniThreshold_lt_on_Icc hα hρ] with n hn
  exact hn ρ ⟨hρ.1, le_rfl⟩

/-- Pointwise limit $\mathrm{FWER}_n(\rho, z_{\alpha / n}) \to \text{`asymptoticFWER α ρ`}$ on
$[0, 1]$ for every $\alpha > 0$. -/
theorem tendsto_equicorrelatedFWER_bonferroniThreshold {α ρ : ℝ}
    (hα : 0 < α) (hρ : ρ ∈ Set.Icc 0 1) :
    Tendsto (fun n : ℕ ↦ equicorrelatedFWER n ρ (bonferroniThreshold α n))
      atTop (nhds (asymptoticFWER α ρ)) :=
  tendsto_equicorrelatedFWER (tendsto_mul_gaussianQ_bonferroniThreshold hα) hρ

/-- Global uniform $\varepsilon$-asymptotic Bonferroni bound across all of $[0, 1]$: for
$\alpha \in (0, 1)$ and every $\varepsilon > 0$, eventually
$\mathrm{FWER}_n(\rho, z_{\alpha / n}) \le \alpha(1 - \rho) + \varepsilon$ for all
$\rho \in [0, 1]$. -/
theorem eventually_equicorrelatedFWER_bonferroniThreshold_le_add_eps {α ε : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc 0 1,
      equicorrelatedFWER n ρ (bonferroniThreshold α n) ≤ α * (1 - ρ) + ε := by
  have hhalf_ico : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_ioc : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  filter_upwards [eventually_ge_atTop 2,
    eventually_equicorrelatedFWER_bonferroniThreshold_lt_on_Icc hα hhalf_ico,
    (tendsto_equicorrelatedFWER_of_pos (tendsto_mul_gaussianQ_bonferroniThreshold hα.1)
      hhalf_ioc).eventually (eventually_lt_nhds hε)] with n hn2 hleft hright ρ hρ
  rcases le_total ρ (1 / 2) with hle | hge
  · linarith [hleft ρ ⟨hρ.1, hle⟩]
  · have hanti := (strictAntiOn_equicorrelatedFWER hn2 (bonferroniThreshold α n)).antitoneOn
      ⟨by norm_num, by norm_num⟩ hρ hge
    have hnonneg : 0 ≤ α * (1 - ρ) := mul_nonneg hα.1.le (sub_nonneg.mpr hρ.2)
    linarith

/-- Exact boundary value of the Bonferroni family-wise error rate at unit correlation ($\rho = 1$):
for $n \ge 1$ and $0 < \alpha < n$, $\mathrm{FWER}_n(1, z_{\alpha / n}) = \alpha / n$. -/
theorem equicorrelatedFWER_bonferroniThreshold_one {n : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hα : 0 < α) (hαn : α < (n : ℝ)) :
    equicorrelatedFWER n 1 (bonferroniThreshold α n) = α / (n : ℝ) := by
  rw [equicorrelatedFWER_one (by omega : 0 < n), gaussianQ_bonferroniThreshold hα hαn]

/-- Concrete specialization at significance level $\alpha = 1 / 20$ ($0.05$) and correlation range
$\rho \in [0, 9 / 10]$ ($[0, 0.9]$), establishing joint finite-sample level-$0.05$ control for all
$n \ge 1$, eventual uniform dominance by $(1 / 20)(1 - \rho)$ across $[0, 9 / 10]$, convergence to
$1 - e^{-1 / 20}$ at $\rho = 0$, and uniform decay to $0$ on $[1 / 10, 1]$. -/
theorem bonferroni_table1_benchmark :
    (∀ n : ℕ, 1 ≤ n → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      equicorrelatedFWER n ρ (bonferroniThreshold (1 / 20) n) ≤ 1 / 20) ∧
    (∀ᶠ n in atTop, ∀ ρ ∈ Set.Icc (0 : ℝ) (9 / 10),
      equicorrelatedFWER n ρ (bonferroniThreshold (1 / 20) n) < (1 / 20) * (1 - ρ)) ∧
    Tendsto (fun n : ℕ ↦ equicorrelatedFWER n 0 (bonferroniThreshold (1 / 20) n))
      atTop (nhds (1 - Real.exp (-(1 / 20)))) ∧
    TendstoUniformlyOn
      (fun n ρ ↦ equicorrelatedFWER n ρ (bonferroniThreshold (1 / 20) n))
      (fun _ ↦ 0) atTop (Set.Icc (1 / 10) 1) := by
  have hα_pos : (0 : ℝ) < 1 / 20 := by norm_num
  have hα_ioo : (1 / 20 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hb_ico : (9 / 10 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have ha_ioc : (1 / 10 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, eventually_equicorrelatedFWER_bonferroniThreshold_lt_on_Icc hα_ioo hb_ico,
    tendsto_equicorrelatedFWER_zero (tendsto_mul_gaussianQ_bonferroniThreshold hα_pos),
    tendstoUniformlyOn_equicorrelatedFWER_zero_Icc
      (tendsto_mul_gaussianQ_bonferroniThreshold hα_pos) ha_ioc⟩
  intro n hn ρ hρ
  have hn_gt : (1 / 20 : ℝ) < (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  exact equicorrelatedFWER_bonferroniThreshold_le hα_pos hn_gt hρ

end Papers.arxiv_1908_02193

end

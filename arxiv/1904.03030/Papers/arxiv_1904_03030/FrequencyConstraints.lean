module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Paturet, Uros Markovic, Stefanos
   Delikaraoglou, Evangelos Vrettos, Petros Aristidou, Gabriela Hug, "Stochastic Unit Commitment
   in Low-Inertia Grids", arXiv:1904.03030 (v1), https://arxiv.org/abs/1904.03030. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1904_03030.FrequencyDynamics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formulation of System Frequency Security Constraints and Nadir Linearization

This module formalizes the SI-scaled ENTSO-E system frequency security constraints (transient
frequency nadir, maximum Rate of Change of Frequency, and quasi-steady-state frequency deviation),
their exact trajectory-level and linear reformulations, the three-variable and one-variable
piece-wise linear (PWL) least-squares nadir approximations and epigraph representations, the joint
four-variable antitonicity of the post-contingency frequency nadir magnitude with respect to
`(M, D, R_g, F_g)`, the soundness of linear parameter-bound extraction, and the combinatorics of
post-outage synchronous unit commitment states under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_03030.FreqThresholds`, `Papers.arxiv_1904_03030.entsoeThresholds`:
  SI frequency security thresholds `(f_b, Δf_lim, ḟ_lim, Δf_{ss,lim})` and Continental Europe
  50 Hz ENTSO-E values (`50` Hz, `0.4` Hz, `0.5` Hz/s, `0.2` Hz).
* `Papers.arxiv_1904_03030.IsNadirConstrained`, `Papers.arxiv_1904_03030.IsRocofConstrained`,
  `Papers.arxiv_1904_03030.IsQssConstrained`, `Papers.arxiv_1904_03030.IsExactFreqConstrained`:
  exact SI-unit post-contingency frequency security predicates, with trajectory-level equivalences
  `isNadirConstrained_iff_forall_trajectory`, `isRocofConstrained_iff_forall_deriv` and linear
  reformulations `isRocofConstrained_iff_linear`, `isQssConstrained_iff_linear`.
* `Papers.arxiv_1904_03030.PwlPlane3D`, `Papers.arxiv_1904_03030.pwlMax3D`,
  `Papers.arxiv_1904_03030.pwlFitObjective`, `Papers.arxiv_1904_03030.PwlSegment1D`,
  `Papers.arxiv_1904_03030.pwlMax1D`, `Papers.arxiv_1904_03030.pwlFitObjective1D`:
  pointwise-maximum piece-wise linear approximations in three and one variables, with continuity,
  convexity (`convexOn_pwlMax3D`, `convexOn_pwlMax1D`), least-squares residual characterizations,
  epigraph reformulation (`epigraph_pwlMax3D_iff`), and exact tangent-line zero-residual fitting on
  the four-point evaluation grid `appendixAEvalPoints`.
* `Papers.arxiv_1904_03030.abs_freqNadir_antitone`,
  `Papers.arxiv_1904_03030.IsBoundExtractedNadir`,
  `Papers.arxiv_1904_03030.isNadirConstrained_of_isBoundExtractedNadir`:
  joint four-variable antitonicity of `|Δf_max|` over `(M, D, R_g, F_g)` in the underdamped regime
  and soundness of linear nadir parameter lower bounds `(F_g ≥ F_g^lim, R_g ≥ R_g^lim, M ≥ M^lim)`.
* `Papers.arxiv_1904_03030.postOutageCommitments`,
  `Papers.arxiv_1904_03030.card_postOutageCommitments`,
  `Papers.arxiv_1904_03030.postOutage_scaling`:
  enumeration of `2^{|ℐ| - 1}` post-outage generator commitment combinations and `2^{Δ|ℐ|}`
  combinatorial scaling.

## Source correspondence

* `\label{sec:FrequencyConstraints}`,
  `\label{qss_constr}` — `FreqThresholds`, `entsoeThresholds`, `IsNadirConstrained`,
  `IsRocofConstrained`, `IsQssConstrained`, `IsExactFreqConstrained`,
  `abs_baseFreq_mul_freqNadir_eq`, `isNadirConstrained_iff_forall_trajectory`,
  `isRocofConstrained_iff_forall_deriv`, `isRocofConstrained_iff_linear`,
  `isQssConstrained_iff_linear`, `qss_dev_le_nadir_dev`.
* `\label{subsec:PWL}`, `\label{eq:3d_pwl_obj}` — `PwlPlane3D`, `pwlMax3D`, `convexOn_pwlMax3D`,
  `pwlFitObjective`, `pwlFitObjective_nonneg`, `pwlFitObjective_eq_zero_iff`,
  `epigraph_pwlMax3D_iff`.
* `\label{appendixA}` — `PwlSegment1D`, `pwlMax1D`, `convexOn_pwlMax1D`, `pwlFitObjective1D`,
  `appendixAEvalPoints`, `pwlFitObjective1D_sq_appendixAEvalPoints_eq_zero`.
* `\label{subsec:new_approach}`, `\label{eq:limits_nadir}` — `abs_freqNadir_antitone`,
  `freqNadir_mono_of_nonneg`, `IsBoundExtractedNadir`,
  `isNadirConstrained_of_isBoundExtractedNadir`, `isExactFreqConstrained_of_linear_bounds`,
  `postOutageCommitments`, `card_postOutageCommitments`, `postOutage_scaling`,
  `card_postOutageCommitments_fin20`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1904_03030

/-! ### Part 1: SI Frequency Thresholds and Exact Nonlinear ENTSO-E Security Constraints -/

section ExactConstraints

/-- Prescribed SI system frequency security thresholds: nominal base frequency `f_b` (Hz),
Under-Frequency Load Shedding (UFLS) nadir trigger `Δf_lim` (Hz), maximum permissible Rate of
Change of Frequency `ḟ_lim` (Hz/s), and maximum permissible quasi-steady-state frequency deviation
`Δf_{ss,lim}` (Hz). -/
@[ext]
structure FreqThresholds where
  /-- Nominal grid base frequency `f_b` in Hz. -/
  baseFreq : ℝ
  /-- Maximum permissible transient frequency nadir magnitude `Δf_lim` (UFLS trigger) in Hz. -/
  nadirLim : ℝ
  /-- Maximum permissible Rate of Change of Frequency `ḟ_lim` in Hz/s. -/
  rocofLim : ℝ
  /-- Maximum permissible quasi-steady-state frequency deviation `Δf_{ss,lim}` in Hz. -/
  qssLim : ℝ

/-- Continental Europe ENTSO-E 50 Hz frequency security thresholds: `f_b = 50` Hz,
`Δf_lim = 2 / 5` Hz (`0.4` Hz UFLS trigger), `ḟ_lim = 1 / 2` Hz/s (`0.5` Hz/s), and
`Δf_{ss,lim} = 1 / 5` Hz (`0.2` Hz). -/
noncomputable def entsoeThresholds : FreqThresholds :=
  { baseFreq := 50, nadirLim := 2 / 5, rocofLim := 1 / 2, qssLim := 1 / 5 }

@[simp, grind =]
theorem entsoeThresholds_baseFreq : entsoeThresholds.baseFreq = 50 := rfl

@[simp, grind =]
theorem entsoeThresholds_nadirLim : entsoeThresholds.nadirLim = 2 / 5 := rfl

@[simp, grind =]
theorem entsoeThresholds_rocofLim : entsoeThresholds.rocofLim = 1 / 2 := rfl

@[simp, grind =]
theorem entsoeThresholds_qssLim : entsoeThresholds.qssLim = 1 / 5 := rfl

/-- Strict positivity of the ENTSO-E 50 Hz base frequency. -/
theorem entsoeThresholds_baseFreq_pos : 0 < entsoeThresholds.baseFreq := by
  rw [entsoeThresholds_baseFreq]; norm_num

/-- Strict positivity of the ENTSO-E 0.4 Hz UFLS nadir limit. -/
theorem entsoeThresholds_nadirLim_pos : 0 < entsoeThresholds.nadirLim := by
  rw [entsoeThresholds_nadirLim]; norm_num

/-- Strict positivity of the ENTSO-E 0.5 Hz/s RoCoF limit. -/
theorem entsoeThresholds_rocofLim_pos : 0 < entsoeThresholds.rocofLim := by
  rw [entsoeThresholds_rocofLim]; norm_num

/-- Strict positivity of the ENTSO-E 0.2 Hz quasi-steady-state frequency deviation limit. -/
theorem entsoeThresholds_qssLim_pos : 0 < entsoeThresholds.qssLim := by
  rw [entsoeThresholds_qssLim]; norm_num

/-- Exact SI post-contingency frequency nadir security constraint `|f_b Δf_max| ≤ Δf_lim`. -/
def IsNadirConstrained (th : FreqThresholds) (M T D Rg Fg dP : ℝ) : Prop :=
  |th.baseFreq * freqNadir M T D Rg Fg dP| ≤ th.nadirLim

@[simp, grind =]
theorem isNadirConstrained_iff {th : FreqThresholds} {M T D Rg Fg dP : ℝ} :
    IsNadirConstrained th M T D Rg Fg dP ↔
      |th.baseFreq * freqNadir M T D Rg Fg dP| ≤ th.nadirLim := Iff.rfl

/-- Exact algebraic identity matching the closed-form SI nadir magnitude
`|(f_b ΔP / (D + R_g)) (1 + √(T (R_g - F_g) / M) e^{-ζ ω_n t_m})|`. -/
theorem abs_baseFreq_mul_freqNadir_eq (th : FreqThresholds) (M T D Rg Fg dP : ℝ) :
    |th.baseFreq * freqNadir M T D Rg Fg dP| =
      |(th.baseFreq * dP / (D + Rg)) *
        (1 + Real.sqrt (T * (Rg - Fg) / M) *
          Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg *
            nadirTime M T D Rg Fg))| := by
  rw [freqNadir_def]
  have h : th.baseFreq * (-(dP / (D + Rg)) *
      (1 + Real.sqrt (T * (Rg - Fg) / M) *
        Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg *
          nadirTime M T D Rg Fg))) =
      -((th.baseFreq * dP / (D + Rg)) *
        (1 + Real.sqrt (T * (Rg - Fg) / M) *
          Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg *
            nadirTime M T D Rg Fg))) := by ring
  rw [h, abs_neg]

/-- Equivalence between `IsNadirConstrained` and the explicit closed-form SI nadir inequality. -/
theorem isNadirConstrained_iff_explicit {th : FreqThresholds} {M T D Rg Fg dP : ℝ} :
    IsNadirConstrained th M T D Rg Fg dP ↔
      |(th.baseFreq * dP / (D + Rg)) *
        (1 + Real.sqrt (T * (Rg - Fg) / M) *
          Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg *
            nadirTime M T D Rg Fg))| ≤ th.nadirLim := by
  rw [isNadirConstrained_iff, abs_baseFreq_mul_freqNadir_eq]

/-- Exact SI post-contingency Rate of Change of Frequency security constraint
`|f_b ΔP / M| ≤ ḟ_lim`. -/
def IsRocofConstrained (th : FreqThresholds) (M dP : ℝ) : Prop :=
  |th.baseFreq * dP / M| ≤ th.rocofLim

@[simp, grind =]
theorem isRocofConstrained_iff {th : FreqThresholds} {M dP : ℝ} :
    IsRocofConstrained th M dP ↔ |th.baseFreq * dP / M| ≤ th.rocofLim := Iff.rfl

/-- Equivalence between `IsRocofConstrained` and `|f_b ḟ_max| ≤ ḟ_lim`. -/
theorem isRocofConstrained_iff_maxRocof {th : FreqThresholds} {M dP : ℝ} :
    IsRocofConstrained th M dP ↔ |th.baseFreq * maxRocof M dP| ≤ th.rocofLim := by
  rw [isRocofConstrained_iff, maxRocof_def]
  have h : th.baseFreq * -(dP / M) = -(th.baseFreq * dP / M) := by ring
  rw [h, abs_neg]

/-- Exact SI post-contingency quasi-steady-state frequency security constraint
`|f_b ΔP / (D + R_g)| ≤ Δf_{ss,lim}`. -/
def IsQssConstrained (th : FreqThresholds) (D Rg dP : ℝ) : Prop :=
  |th.baseFreq * dP / (D + Rg)| ≤ th.qssLim

@[simp, grind =]
theorem isQssConstrained_iff {th : FreqThresholds} {D Rg dP : ℝ} :
    IsQssConstrained th D Rg dP ↔ |th.baseFreq * dP / (D + Rg)| ≤ th.qssLim := Iff.rfl

/-- Equivalence between `IsQssConstrained` and `|f_b Δf_ss| ≤ Δf_{ss,lim}`. -/
theorem isQssConstrained_iff_steadyStateFreqDev {th : FreqThresholds} {D Rg dP : ℝ} :
    IsQssConstrained th D Rg dP ↔ |th.baseFreq * steadyStateFreqDev D Rg dP| ≤ th.qssLim := by
  rw [isQssConstrained_iff, steadyStateFreqDev_def]
  have h : th.baseFreq * -(dP / (D + Rg)) = -(th.baseFreq * dP / (D + Rg)) := by ring
  rw [h, abs_neg]

/-- Combined post-contingency SI frequency security predicate requiring simultaneous satisfaction of
the nadir, RoCoF, and quasi-steady-state limits. -/
def IsExactFreqConstrained (th : FreqThresholds) (M T D Rg Fg dP : ℝ) : Prop :=
  IsNadirConstrained th M T D Rg Fg dP ∧
    IsRocofConstrained th M dP ∧
    IsQssConstrained th D Rg dP

@[simp, grind =]
theorem isExactFreqConstrained_iff {th : FreqThresholds} {M T D Rg Fg dP : ℝ} :
    IsExactFreqConstrained th M T D Rg Fg dP ↔
      IsNadirConstrained th M T D Rg Fg dP ∧
        IsRocofConstrained th M dP ∧
        IsQssConstrained th D Rg dP := Iff.rfl

/-- In the underdamped regime, the closed-form nadir constraint `IsNadirConstrained` holds if and
only if the SI frequency trajectory `f_b Δf(t)` stays within `[-Δf_lim, Δf_lim]` at every time
`t ≥ 0`. -/
theorem isNadirConstrained_iff_forall_trajectory {th : FreqThresholds} {M T D Rg Fg dP : ℝ}
    (h : IsUnderdampedSys M T D Rg Fg) :
    IsNadirConstrained th M T D Rg Fg dP ↔
      ∀ t ≥ 0, |th.baseFreq * freqDeviation M T D Rg Fg dP t| ≤ th.nadirLim := by
  rw [isNadirConstrained_iff]
  constructor
  · intro hnadir t ht
    calc |th.baseFreq * freqDeviation M T D Rg Fg dP t|
        = |th.baseFreq| * |freqDeviation M T D Rg Fg dP t| := abs_mul _ _
      _ ≤ |th.baseFreq| * |freqNadir M T D Rg Fg dP| :=
          mul_le_mul_of_nonneg_left (abs_freqDeviation_le_abs_freqNadir h dP ht) (abs_nonneg _)
      _ = |th.baseFreq * freqNadir M T D Rg Fg dP| := (abs_mul _ _).symm
      _ ≤ th.nadirLim := hnadir
  · intro htraj
    simpa [freqDeviation_nadirTime h dP] using htraj (nadirTime M T D Rg Fg) (nadirTime_pos h).le

/-- In the underdamped regime, the algebraic RoCoF constraint `IsRocofConstrained` holds if and only
if the instantaneous SI Rate of Change of Frequency `f_b Δf'(t)` stays within `[-ḟ_lim, ḟ_lim]` at
every time `t ≥ 0`. -/
theorem isRocofConstrained_iff_forall_deriv {th : FreqThresholds} {M T D Rg Fg dP : ℝ}
    (h : IsUnderdampedSys M T D Rg Fg) :
    IsRocofConstrained th M dP ↔
      ∀ t ≥ 0, |th.baseFreq * deriv (freqDeviation M T D Rg Fg dP) t| ≤ th.rocofLim := by
  rw [isRocofConstrained_iff_maxRocof]
  constructor
  · intro hrocof t ht
    calc |th.baseFreq * deriv (freqDeviation M T D Rg Fg dP) t|
        = |th.baseFreq| * |deriv (freqDeviation M T D Rg Fg dP) t| := abs_mul _ _
      _ ≤ |th.baseFreq| * |maxRocof M dP| :=
          mul_le_mul_of_nonneg_left (abs_deriv_freqDeviation_le_abs_maxRocof h dP ht) (abs_nonneg _)
      _ = |th.baseFreq * maxRocof M dP| := (abs_mul _ _).symm
      _ ≤ th.rocofLim := hrocof
  · intro hderiv
    simpa [deriv_freqDeviation_zero h dP] using hderiv 0 le_rfl

/-- Asymptotic trajectory bound: if `|f_b Δf(t)| ≤ Δf_{ss,lim}` for all `t ≥ 0` in an underdamped
system, then `IsQssConstrained` holds. -/
theorem isQssConstrained_of_forall_trajectory {th : FreqThresholds} {M T D Rg Fg dP : ℝ}
    (h : IsUnderdampedSys M T D Rg Fg)
    (htraj : ∀ t ≥ 0, |th.baseFreq * freqDeviation M T D Rg Fg dP t| ≤ th.qssLim) :
    IsQssConstrained th D Rg dP := by
  rw [isQssConstrained_iff_steadyStateFreqDev]
  have hlim : Tendsto (fun t ↦ |th.baseFreq * freqDeviation M T D Rg Fg dP t|) atTop
      (𝓝 |th.baseFreq * steadyStateFreqDev D Rg dP|) :=
    ((tendsto_freqDeviation_atTop h dP).const_mul th.baseFreq).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht using htraj t ht

/-- Linear reformulation of the RoCoF security constraint for a nonnegative power deficit `0 ≤ ΔP`
under positive base frequency `0 < f_b` and positive inertia `0 < M`:
`IsRocofConstrained th M dP ↔ ΔP ≤ (ḟ_lim / f_b) M`. -/
theorem isRocofConstrained_iff_linear {th : FreqThresholds} {M dP : ℝ}
    (hfb : 0 < th.baseFreq) (hM : 0 < M) (hdP : 0 ≤ dP) :
    IsRocofConstrained th M dP ↔ dP ≤ (th.rocofLim / th.baseFreq) * M := by
  rw [isRocofConstrained_iff,
    abs_of_nonneg (div_nonneg (mul_nonneg hfb.le hdP) hM.le), div_le_iff₀ hM,
    div_mul_eq_mul_div, le_div_iff₀' hfb]

/-- Linear reformulation of the quasi-steady-state frequency security constraint for a nonnegative
power deficit `0 ≤ ΔP` under positive base frequency `0 < f_b` and positive stiffness `0 < D + R_g`:
`IsQssConstrained th D Rg dP ↔ ΔP ≤ (Δf_{ss,lim} / f_b) (D + R_g)`. -/
theorem isQssConstrained_iff_linear {th : FreqThresholds} {D Rg dP : ℝ}
    (hfb : 0 < th.baseFreq) (hDR : 0 < D + Rg) (hdP : 0 ≤ dP) :
    IsQssConstrained th D Rg dP ↔ dP ≤ (th.qssLim / th.baseFreq) * (D + Rg) := by
  rw [isQssConstrained_iff,
    abs_of_nonneg (div_nonneg (mul_nonneg hfb.le hdP) hDR.le), div_le_iff₀ hDR,
    div_mul_eq_mul_div, le_div_iff₀' hfb]

/-- In any underdamped system, the SI quasi-steady-state frequency deviation magnitude never
exceeds the SI transient frequency nadir magnitude. -/
theorem qss_dev_le_nadir_dev {M T D Rg Fg : ℝ} (th : FreqThresholds)
    (h : IsUnderdampedSys M T D Rg Fg) (dP : ℝ) :
    |th.baseFreq * steadyStateFreqDev D Rg dP| ≤ |th.baseFreq * freqNadir M T D Rg Fg dP| := by
  rcases eq_or_ne dP 0 with rfl | hdP
  · rw [steadyStateFreqDev_def, freqNadir_def]; simp
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_steadyStateFreqDev_lt_abs_freqNadir h hdP).le
      (abs_nonneg _)

end ExactConstraints

/-! ### Part 2: Piece-Wise Linearization in Three Variables and One Variable -/

section PieceWiseLinearization

/-- Affine plane `a R_g + b F_g + c M + d` representing one segment of a three-variable piece-wise
linear approximation of the post-contingency frequency nadir surface. -/
@[ext]
structure PwlPlane3D where
  /-- Coefficient `a_ν` multiplying aggregate governor droop gain `R_g`. -/
  a : ℝ
  /-- Coefficient `b_ν` multiplying aggregate turbine power fraction gain `F_g`. -/
  b : ℝ
  /-- Coefficient `c_ν` multiplying aggregate inertia `M`. -/
  c : ℝ
  /-- Constant offset `d_ν`. -/
  d : ℝ

/-- Evaluate a three-variable affine segment `p` at `x = (R_g, F_g, M) : ℝ × ℝ × ℝ`. -/
def PwlPlane3D.eval (p : PwlPlane3D) (x : ℝ × ℝ × ℝ) : ℝ :=
  p.a * x.1 + p.b * x.2.1 + p.c * x.2.2 + p.d

@[simp, grind =]
theorem PwlPlane3D.eval_apply (p : PwlPlane3D) (x : ℝ × ℝ × ℝ) :
    p.eval x = p.a * x.1 + p.b * x.2.1 + p.c * x.2.2 + p.d := rfl

/-- Continuity of an individual three-variable affine segment `p.eval`. -/
theorem PwlPlane3D.continuous_eval (p : PwlPlane3D) : Continuous p.eval := by
  unfold PwlPlane3D.eval; fun_prop

private lemma PwlPlane3D.eval_combo (p : PwlPlane3D) (x y : ℝ × ℝ × ℝ) {u v : ℝ}
    (huv : u + v = 1) :
    p.eval (u • x + v • y) = u * p.eval x + v * p.eval y := by
  simp only [PwlPlane3D.eval_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  linear_combination p.d * huv.symm

/-- Convexity of an individual three-variable affine segment `p.eval` on `ℝ × ℝ × ℝ`. -/
theorem PwlPlane3D.convexOn_eval (p : PwlPlane3D) : ConvexOn ℝ univ p.eval :=
  ⟨convex_univ, fun x _ y _ _ _ _ _ huv ↦ (p.eval_combo x y huv).le⟩

/-- Pointwise maximum `max_{ν ∈ V} (a_ν R_g + b_ν F_g + c_ν M + d_ν)` over a nonempty finite family
of three-variable affine segments `Ψ : V → PwlPlane3D`. -/
noncomputable def pwlMax3D {V : Type*} [Fintype V] [Nonempty V]
    (Ψ : V → PwlPlane3D) (x : ℝ × ℝ × ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ν ↦ (Ψ ν).eval x)

theorem pwlMax3D_def {V : Type*} [Fintype V] [Nonempty V]
    (Ψ : V → PwlPlane3D) (x : ℝ × ℝ × ℝ) :
    pwlMax3D Ψ x = Finset.univ.sup' Finset.univ_nonempty (fun ν ↦ (Ψ ν).eval x) := rfl

/-- Every affine segment `(Ψ ν).eval x` is bounded above by the pointwise maximum `pwlMax3D Ψ x`. -/
theorem le_pwlMax3D {V : Type*} [Fintype V] [Nonempty V]
    (Ψ : V → PwlPlane3D) (x : ℝ × ℝ × ℝ) (ν : V) :
    (Ψ ν).eval x ≤ pwlMax3D Ψ x :=
  Finset.le_sup' (fun μ ↦ (Ψ μ).eval x) (Finset.mem_univ ν)

/-- Epigraph characterization of `pwlMax3D`: `pwlMax3D Ψ x ≤ t3` holds if and only if every segment
satisfies `(Ψ ν).eval x ≤ t3`. -/
@[simp, grind =]
theorem pwlMax3D_le_iff {V : Type*} [Fintype V] [Nonempty V]
    {Ψ : V → PwlPlane3D} {x : ℝ × ℝ × ℝ} {t3 : ℝ} :
    pwlMax3D Ψ x ≤ t3 ↔ ∀ ν : V, (Ψ ν).eval x ≤ t3 := by
  rw [pwlMax3D_def, Finset.sup'_le_iff]
  simp

/-- At each point `x`, some active segment `ν : V` attains `pwlMax3D Ψ x`. -/
theorem exists_eval_eq_pwlMax3D {V : Type*} [Fintype V] [Nonempty V]
    (Ψ : V → PwlPlane3D) (x : ℝ × ℝ × ℝ) :
    ∃ ν : V, (Ψ ν).eval x = pwlMax3D Ψ x := by
  obtain ⟨ν, _, hν⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun μ : V ↦ (Ψ μ).eval x)
  exact ⟨ν, hν.symm⟩

private lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace α]
    {s : Finset β} (hs : s.Nonempty) {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ s.sup' hs (fun b ↦ f b x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b => simpa using hf b (Finset.mem_singleton_self b)
  | cons b t hbt ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hf b (Finset.mem_cons_self b t)).max
      (ih fun c hc ↦ hf c (Finset.mem_cons_of_mem hc))

/-- Continuity of the three-variable piece-wise linear maximum `pwlMax3D Ψ`. -/
theorem continuous_pwlMax3D {V : Type*} [Fintype V] [Nonempty V] (Ψ : V → PwlPlane3D) :
    Continuous (pwlMax3D Ψ) :=
  continuous_finset_sup' Finset.univ_nonempty fun ν _ ↦ (Ψ ν).continuous_eval

/-- Global convexity of the three-variable piece-wise linear maximum `pwlMax3D Ψ` on `ℝ × ℝ × ℝ`. -/
theorem convexOn_pwlMax3D {V : Type*} [Fintype V] [Nonempty V] (Ψ : V → PwlPlane3D) :
    ConvexOn ℝ univ (pwlMax3D Ψ) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ pwlMax3D_le_iff.mpr fun ν ↦ ?_⟩
  calc (Ψ ν).eval (u • x + v • y)
      = u * (Ψ ν).eval x + v * (Ψ ν).eval y := (Ψ ν).eval_combo x y huv
    _ ≤ u * pwlMax3D Ψ x + v * pwlMax3D Ψ y :=
        add_le_add (mul_le_mul_of_nonneg_left (le_pwlMax3D Ψ x ν) hu)
          (mul_le_mul_of_nonneg_left (le_pwlMax3D Ψ y ν) hv)

/-- Least-squares fitting objective penalizing squared residuals between the three-variable PWL
maximum `pwlMax3D Ψ` and the frequency nadir magnitude `|Δf_max(R_g^(η), F_g^(η), M^(η))|` across
evaluation points `pts : H → ℝ × ℝ × ℝ` (ordered as `(R_g, F_g, M)`). -/
noncomputable def pwlFitObjective {H V : Type*} [Fintype H] [Fintype V] [Nonempty V]
    (pts : H → ℝ × ℝ × ℝ) (T D dP : ℝ) (Ψ : V → PwlPlane3D) : ℝ :=
  ∑ η : H, (pwlMax3D Ψ (pts η) - |freqNadir (pts η).2.2 T D (pts η).1 (pts η).2.1 dP|) ^ 2

theorem pwlFitObjective_def {H V : Type*} [Fintype H] [Fintype V] [Nonempty V]
    (pts : H → ℝ × ℝ × ℝ) (T D dP : ℝ) (Ψ : V → PwlPlane3D) :
    pwlFitObjective pts T D dP Ψ =
      ∑ η : H,
        (pwlMax3D Ψ (pts η) - |freqNadir (pts η).2.2 T D (pts η).1 (pts η).2.1 dP|) ^ 2 := rfl

/-- Nonnegativity of the three-variable PWL least-squares fitting objective. -/
theorem pwlFitObjective_nonneg {H V : Type*} [Fintype H] [Fintype V] [Nonempty V]
    (pts : H → ℝ × ℝ × ℝ) (T D dP : ℝ) (Ψ : V → PwlPlane3D) :
    0 ≤ pwlFitObjective pts T D dP Ψ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The three-variable PWL fitting objective vanishes if and only if `pwlMax3D Ψ` matches the exact
frequency nadir magnitude at every evaluation point `η : H`. -/
theorem pwlFitObjective_eq_zero_iff {H V : Type*} [Fintype H] [Fintype V] [Nonempty V]
    {pts : H → ℝ × ℝ × ℝ} {T D dP : ℝ} {Ψ : V → PwlPlane3D} :
    pwlFitObjective pts T D dP Ψ = 0 ↔
      ∀ η : H, pwlMax3D Ψ (pts η) = |freqNadir (pts η).2.2 T D (pts η).1 (pts η).2.1 dP| := by
  rw [pwlFitObjective_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Exact equivalence between the MILP epigraph threshold formulation
`∃ t_3, (∀ ν, (Ψ ν).eval x ≤ t_3) ∧ f_b t_3 ≤ Δf_lim` and the direct PWL threshold inequality
`f_b pwlMax3D Ψ x ≤ Δf_lim` under positive base frequency `0 < f_b`. -/
theorem epigraph_pwlMax3D_iff {V : Type*} [Fintype V] [Nonempty V]
    {th : FreqThresholds} {Ψ : V → PwlPlane3D} {x : ℝ × ℝ × ℝ} (hfb : 0 < th.baseFreq) :
    (∃ t3 : ℝ, (∀ ν : V, (Ψ ν).eval x ≤ t3) ∧ th.baseFreq * t3 ≤ th.nadirLim) ↔
      th.baseFreq * pwlMax3D Ψ x ≤ th.nadirLim :=
  ⟨fun ⟨_, hseg, hlim⟩ ↦ (mul_le_mul_of_nonneg_left (pwlMax3D_le_iff.mpr hseg) hfb.le).trans hlim,
    fun hlim ↦ ⟨pwlMax3D Ψ x, le_pwlMax3D Ψ x, hlim⟩⟩

/-- Whenever `pwlMax3D Ψ (R_g, F_g, M)` upper-bounds `|Δf_max|` (conservative PWL envelope) and
`0 ≤ f_b`, satisfaction of the PWL threshold `f_b pwlMax3D Ψ (R_g, F_g, M) ≤ Δf_lim` guarantees the
exact nonlinear nadir constraint `IsNadirConstrained`. -/
theorem isNadirConstrained_of_pwlMax3D_le {V : Type*} [Fintype V] [Nonempty V]
    {th : FreqThresholds} {Ψ : V → PwlPlane3D} {M T D Rg Fg dP : ℝ}
    (hfb : 0 ≤ th.baseFreq) (henv : |freqNadir M T D Rg Fg dP| ≤ pwlMax3D Ψ (Rg, Fg, M))
    (hlim : th.baseFreq * pwlMax3D Ψ (Rg, Fg, M) ≤ th.nadirLim) :
    IsNadirConstrained th M T D Rg Fg dP := by
  rw [isNadirConstrained_iff, abs_mul, abs_of_nonneg hfb]
  exact (mul_le_mul_of_nonneg_left henv hfb).trans hlim

/-- One-variable affine line `slope * x + intercept` used to illustrate the PWL fitting method. -/
@[ext]
structure PwlSegment1D where
  /-- Affine slope `a_ν`. -/
  slope : ℝ
  /-- Affine intercept `b_ν`. -/
  intercept : ℝ

/-- Evaluate a one-variable affine segment `s` at `x : ℝ`. -/
def PwlSegment1D.eval (s : PwlSegment1D) (x : ℝ) : ℝ := s.slope * x + s.intercept

@[simp, grind =]
theorem PwlSegment1D.eval_apply (s : PwlSegment1D) (x : ℝ) :
    s.eval x = s.slope * x + s.intercept := rfl

/-- Continuity of an individual one-variable affine segment `s.eval`. -/
theorem PwlSegment1D.continuous_eval (s : PwlSegment1D) : Continuous s.eval := by
  unfold PwlSegment1D.eval; fun_prop

/-- Pointwise maximum `max_{ν ∈ V} (a_ν x + b_ν)` of a nonempty finite family of 1D affine
segments. -/
noncomputable def pwlMax1D {V : Type*} [Fintype V] [Nonempty V]
    (ψ : V → PwlSegment1D) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ν ↦ (ψ ν).eval x)

theorem pwlMax1D_def {V : Type*} [Fintype V] [Nonempty V] (ψ : V → PwlSegment1D) (x : ℝ) :
    pwlMax1D ψ x = Finset.univ.sup' Finset.univ_nonempty (fun ν ↦ (ψ ν).eval x) := rfl

/-- Each 1D segment `(ψ ν).eval x` is bounded above by `pwlMax1D ψ x`. -/
theorem le_pwlMax1D {V : Type*} [Fintype V] [Nonempty V] (ψ : V → PwlSegment1D) (x : ℝ) (ν : V) :
    (ψ ν).eval x ≤ pwlMax1D ψ x :=
  Finset.le_sup' (fun μ ↦ (ψ μ).eval x) (Finset.mem_univ ν)

/-- Epigraph characterization of `pwlMax1D`. -/
@[simp, grind =]
theorem pwlMax1D_le_iff {V : Type*} [Fintype V] [Nonempty V] {ψ : V → PwlSegment1D} {x t : ℝ} :
    pwlMax1D ψ x ≤ t ↔ ∀ ν : V, (ψ ν).eval x ≤ t := by
  rw [pwlMax1D_def, Finset.sup'_le_iff]; simp

/-- Continuity of the 1D piece-wise linear maximum `pwlMax1D ψ`. -/
theorem continuous_pwlMax1D {V : Type*} [Fintype V] [Nonempty V] (ψ : V → PwlSegment1D) :
    Continuous (pwlMax1D ψ) :=
  continuous_finset_sup' Finset.univ_nonempty fun ν _ ↦ (ψ ν).continuous_eval

/-- Global convexity of the 1D piece-wise linear maximum `pwlMax1D ψ` on `ℝ`. -/
theorem convexOn_pwlMax1D {V : Type*} [Fintype V] [Nonempty V] (ψ : V → PwlSegment1D) :
    ConvexOn ℝ univ (pwlMax1D ψ) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ pwlMax1D_le_iff.mpr fun ν ↦ ?_⟩
  have hlin : (ψ ν).eval (u • x + v • y) = u * (ψ ν).eval x + v * (ψ ν).eval y := by
    simp only [PwlSegment1D.eval_apply, smul_eq_mul]
    linear_combination (ψ ν).intercept * huv.symm
  exact hlin.trans_le (add_le_add (mul_le_mul_of_nonneg_left (le_pwlMax1D ψ x ν) hu)
    (mul_le_mul_of_nonneg_left (le_pwlMax1D ψ y ν) hv))

/-- One-variable PWL least-squares fitting objective across evaluation points `pts : H → ℝ`. -/
noncomputable def pwlFitObjective1D {H V : Type*} [Fintype H] [Fintype V] [Nonempty V]
    (pts : H → ℝ) (f : ℝ → ℝ) (ψ : V → PwlSegment1D) : ℝ :=
  ∑ η : H, (pwlMax1D ψ (pts η) - f (pts η)) ^ 2

theorem pwlFitObjective1D_def {H V : Type*} [Fintype H] [Fintype V] [Nonempty V]
    (pts : H → ℝ) (f : ℝ → ℝ) (ψ : V → PwlSegment1D) :
    pwlFitObjective1D pts f ψ = ∑ η : H, (pwlMax1D ψ (pts η) - f (pts η)) ^ 2 := rfl

/-- Nonnegativity of the 1D PWL least-squares fitting objective. -/
theorem pwlFitObjective1D_nonneg {H V : Type*} [Fintype H] [Fintype V] [Nonempty V]
    (pts : H → ℝ) (f : ℝ → ℝ) (ψ : V → PwlSegment1D) :
    0 ≤ pwlFitObjective1D pts f ψ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Characterization of zero least-squares residual for `pwlFitObjective1D`. -/
theorem pwlFitObjective1D_eq_zero_iff {H V : Type*} [Fintype H] [Fintype V] [Nonempty V]
    {pts : H → ℝ} {f : ℝ → ℝ} {ψ : V → PwlSegment1D} :
    pwlFitObjective1D pts f ψ = 0 ↔ ∀ η : H, pwlMax1D ψ (pts η) = f (pts η) := by
  rw [pwlFitObjective1D_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Supporting-line exactness: if a family of affine segments `ψ : H → PwlSegment1D` touches `f` at
each evaluation point `(ψ η).eval (pts η) = f (pts η)` while lying globally below `f` at all
evaluation points `(ψ ν).eval (pts η) ≤ f (pts η)`, then `pwlFitObjective1D pts f ψ = 0`. -/
theorem pwlFitObjective1D_eq_zero_of_supporting {H : Type*} [Fintype H] [Nonempty H]
    {pts : H → ℝ} {f : ℝ → ℝ} {ψ : H → PwlSegment1D}
    (htouch : ∀ η : H, (ψ η).eval (pts η) = f (pts η))
    (hsupp : ∀ η ν : H, (ψ ν).eval (pts η) ≤ f (pts η)) :
    pwlFitObjective1D pts f ψ = 0 := by
  rw [pwlFitObjective1D_eq_zero_iff]
  intro η
  exact le_antisymm (pwlMax1D_le_iff.mpr (hsupp η))
    ((htouch η).symm.trans_le (le_pwlMax1D ψ (pts η) η))

/-- Four-point symmetric 1D PWL evaluation grid `(-7.5, -2.5, 2.5, 7.5)`. -/
noncomputable def appendixAEvalPoints : Fin 4 → ℝ
  | 0 => -15 / 2
  | 1 => -5 / 2
  | 2 => 5 / 2
  | 3 => 15 / 2

/-- Strict monotonicity of the four-point evaluation grid `appendixAEvalPoints`. -/
theorem appendixAEvalPoints_strictMono : StrictMono appendixAEvalPoints := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [appendixAEvalPoints] <;> norm_num

/-- Four supporting tangent segments `2 x_ν x - x_ν²` achieve exact zero least-squares PWL fitting
error for `x ↦ x²` at the four evaluation points `(-7.5, -2.5, 2.5, 7.5)`. -/
theorem pwlFitObjective1D_sq_appendixAEvalPoints_eq_zero :
    pwlFitObjective1D appendixAEvalPoints (fun x ↦ x ^ 2)
      (fun ν ↦ { slope := 2 * appendixAEvalPoints ν, intercept := -(appendixAEvalPoints ν ^ 2) }) =
      0 := by
  refine pwlFitObjective1D_eq_zero_of_supporting (fun η ↦ ?_) (fun η ν ↦ ?_)
  · simp only [PwlSegment1D.eval_apply]; ring
  · simp only [PwlSegment1D.eval_apply]
    nlinarith [sq_nonneg (appendixAEvalPoints η - appendixAEvalPoints ν)]

end PieceWiseLinearization

/-! ### Part 3: Four-Variable Joint Antitonicity of Frequency Nadir and Bound Extraction -/

section NadirAntitonicity

private lemma freqNadir_mul_disturbance (M T D Rg Fg dP : ℝ) :
    freqNadir M T D Rg Fg dP = dP * freqNadir M T D Rg Fg 1 := by
  rw [freqNadir_def, freqNadir_def]; ring

private lemma neg_freqNadir_one_pos {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    0 < -freqNadir M T D Rg Fg 1 := by
  rw [freqNadir_def]
  have h1 : 0 < 1 / (D + Rg) := div_pos one_pos h.add_droop_pos
  have h2 : 0 < 1 + Real.sqrt (T * (Rg - Fg) / M) *
      Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * nadirTime M T D Rg Fg) :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_pos (Real.sqrt_pos.mpr h.mul_sub_div_pos) (Real.exp_pos _)).le
  have hmul := mul_pos h1 h2
  linarith

private lemma abs_freqNadir_eq_abs_mul_unit {M T D Rg Fg : ℝ}
    (h : IsUnderdampedSys M T D Rg Fg) (dP : ℝ) :
    |freqNadir M T D Rg Fg dP| = |dP| * (-freqNadir M T D Rg Fg 1) := by
  have hneg : freqNadir M T D Rg Fg 1 < 0 := neg_pos.mp (neg_freqNadir_one_pos h)
  rw [freqNadir_mul_disturbance, abs_mul, abs_of_neg hneg]

private noncomputable def unitDrop (M T D Rg Fg t : ℝ) : ℝ :=
  -freqDeviation M T D Rg Fg 1 t

private lemma contDiff_unitDrop (M T D Rg Fg : ℝ) : ContDiff ℝ ⊤ (unitDrop M T D Rg Fg) :=
  (contDiff_freqDeviation M T D Rg Fg 1).neg

private lemma differentiable_unitDrop (M T D Rg Fg : ℝ) :
    Differentiable ℝ (unitDrop M T D Rg Fg) :=
  (contDiff_unitDrop M T D Rg Fg).differentiable (by decide)

private lemma deriv_unitDrop (M T D Rg Fg t : ℝ) :
    deriv (unitDrop M T D Rg Fg) t = -deriv (freqDeviation M T D Rg Fg 1) t :=
  ((contDiff_freqDeviation M T D Rg Fg 1).differentiable (by decide) t).hasDerivAt.neg.deriv

private lemma contDiff_deriv_unitDrop {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    ContDiff ℝ ⊤ (deriv (unitDrop M T D Rg Fg)) := by
  have heq : deriv (unitDrop M T D Rg Fg) = fun t ↦
      -(-(1 / M) * Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * t) *
        (Real.cos (dampedFreq M T D Rg Fg * t) +
          ((1 - dampingRatio M T D Rg Fg * T * naturalFreq M T D Rg) /
            (T * dampedFreq M T D Rg Fg)) *
          Real.sin (dampedFreq M T D Rg Fg * t))) := by
    ext t; rw [deriv_unitDrop, deriv_freqDeviation h 1 t]
  rw [heq]; fun_prop

private lemma unitDrop_zero (M T D Rg Fg : ℝ) : unitDrop M T D Rg Fg 0 = 0 := by
  simp [unitDrop]

private lemma unitDrop_nadirTime {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    unitDrop M T D Rg Fg (nadirTime M T D Rg Fg) = -freqNadir M T D Rg Fg 1 := by
  rw [unitDrop, freqDeviation_nadirTime h 1]

private lemma deriv_unitDrop_zero {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    deriv (unitDrop M T D Rg Fg) 0 = 1 / M := by
  rw [deriv_unitDrop, deriv_freqDeviation_zero h 1, maxRocof_def, neg_neg]

private lemma deriv_unitDrop_nadirTime {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    deriv (unitDrop M T D Rg Fg) (nadirTime M T D Rg Fg) = 0 := by
  rw [deriv_unitDrop, deriv_freqDeviation_nadirTime h 1, neg_zero]

private lemma deriv_unitDrop_pos_of_lt_nadirTime {M T D Rg Fg : ℝ}
    (h : IsUnderdampedSys M T D Rg Fg) {t : ℝ} (ht : t ∈ Ico 0 (nadirTime M T D Rg Fg)) :
    0 < deriv (unitDrop M T D Rg Fg) t := by
  rw [deriv_unitDrop, deriv_freqDeviation_eq_sin_sub h 1 t]
  set ωd := dampedFreq M T D Rg Fg
  set tm := nadirTime M T D Rg Fg
  have harg_pos : 0 < ωd * (tm - t) := mul_pos h.dampedFreq_pos (sub_pos.mpr ht.2)
  have harg_lt_pi : ωd * (tm - t) < Real.pi := by
    have hlt : tm - t < Real.pi / ωd := by linarith [nadirTime_lt_pi_div h, ht.1]
    rw [mul_comm]
    exact (lt_div_iff₀ h.dampedFreq_pos).mp hlt
  have hsin_pos : 0 < Real.sin (ωd * (tm - t)) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt_pi
  have hpref_pos : 0 < (1 / M) * (Real.sqrt (T * (Rg - Fg) / M) / (T * ωd)) *
      Real.exp (-dampingRatio M T D Rg Fg * naturalFreq M T D Rg * t) :=
    mul_pos (mul_pos (div_pos one_pos h.M_pos)
      (div_pos (Real.sqrt_pos.mpr h.mul_sub_div_pos) (mul_pos h.T_pos h.dampedFreq_pos)))
      (Real.exp_pos _)
  have hmul := mul_pos hpref_pos hsin_pos
  linarith

private lemma strictMonoOn_unitDrop {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    StrictMonoOn (unitDrop M T D Rg Fg) (Icc 0 (nadirTime M T D Rg Fg)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 _)
    (contDiff_unitDrop M T D Rg Fg).continuous.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  exact deriv_unitDrop_pos_of_lt_nadirTime h ⟨ht.1.le, ht.2⟩

private lemma unitDrop_pos_of_mem_Ioc {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    {t : ℝ} (ht : t ∈ Ioc 0 (nadirTime M T D Rg Fg)) :
    0 < unitDrop M T D Rg Fg t := by
  have h0 := strictMonoOn_unitDrop h ⟨le_rfl, (nadirTime_pos h).le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  rwa [unitDrop_zero] at h0

private noncomputable def mechPower (M T D Rg Fg t : ℝ) : ℝ :=
  1 - M * deriv (unitDrop M T D Rg Fg) t - D * unitDrop M T D Rg Fg t

private lemma differentiable_mechPower {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    Differentiable ℝ (mechPower M T D Rg Fg) := by
  unfold mechPower
  exact (differentiable_const 1 |>.sub
    (((contDiff_deriv_unitDrop h).differentiable (by decide)).const_mul M)).sub
    ((differentiable_unitDrop M T D Rg Fg).const_mul D)

private lemma mechPower_zero {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    mechPower M T D Rg Fg 0 = 0 := by
  unfold mechPower
  rw [deriv_unitDrop_zero h, unitDrop_zero, mul_one_div_cancel h.M_pos.ne']
  ring

private lemma mechPower_nadirTime {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) :
    mechPower M T D Rg Fg (nadirTime M T D Rg Fg) =
      1 - D * unitDrop M T D Rg Fg (nadirTime M T D Rg Fg) := by
  unfold mechPower
  rw [deriv_unitDrop_nadirTime h]
  ring

private lemma deriv_mechPower_eq {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg) (t : ℝ) :
    deriv (mechPower M T D Rg Fg) t =
      Fg * deriv (unitDrop M T D Rg Fg) t +
        (Rg * unitDrop M T D Rg Fg t - mechPower M T D Rg Fg t) / T := by
  have hd_dx : DifferentiableAt ℝ (deriv (unitDrop M T D Rg Fg)) t :=
    (contDiff_deriv_unitDrop h).differentiable (by decide) t
  have hd_x : DifferentiableAt ℝ (unitDrop M T D Rg Fg) t :=
    differentiable_unitDrop M T D Rg Fg t
  have hd_w : HasDerivAt (mechPower M T D Rg Fg)
      (0 - M * deriv (deriv (unitDrop M T D Rg Fg)) t - D * deriv (unitDrop M T D Rg Fg) t) t := by
    unfold mechPower
    exact ((hasDerivAt_const t (1 : ℝ)).sub (hd_dx.hasDerivAt.const_mul M)).sub
      (hd_x.hasDerivAt.const_mul D)
  have hdd : deriv (deriv (unitDrop M T D Rg Fg)) t =
      -deriv (deriv (freqDeviation M T D Rg Fg 1)) t := by
    have hfun : deriv (unitDrop M T D Rg Fg) =
        fun s ↦ -deriv (freqDeviation M T D Rg Fg 1) s := funext (deriv_unitDrop M T D Rg Fg)
    have hneg_d : DifferentiableAt ℝ (deriv (freqDeviation M T D Rg Fg 1)) t := by
      have hfun' : deriv (freqDeviation M T D Rg Fg 1) =
          fun s ↦ -deriv (unitDrop M T D Rg Fg) s := by ext s; rw [hfun, neg_neg]
      rw [hfun']; exact hd_dx.neg
    rw [hfun]; exact hneg_d.hasDerivAt.neg.deriv
  have hode := freqDeviation_physical_ode h 1 t
  have hT_ne : T ≠ 0 := h.T_pos.ne'
  rw [hd_w.deriv, hdd]
  unfold mechPower
  rw [deriv_unitDrop, unitDrop]
  field_simp
  linear_combination hode

private lemma droopMargin_pos_of_mem_Ioc {M T D Rg Fg : ℝ} (h : IsUnderdampedSys M T D Rg Fg)
    {t : ℝ} (ht : t ∈ Ioc 0 (nadirTime M T D Rg Fg)) :
    0 < Rg * unitDrop M T D Rg Fg t - mechPower M T D Rg Fg t := by
  set U : ℝ → ℝ := fun s ↦
    Real.exp (s / T) * (Rg * unitDrop M T D Rg Fg s - mechPower M T D Rg Fg s)
  have hT_ne : T ≠ 0 := h.T_pos.ne'
  have hU_deriv : ∀ s : ℝ, HasDerivAt U
      (Real.exp (s / T) * (Rg - Fg) * deriv (unitDrop M T D Rg Fg) s) s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (u / T)) (Real.exp (s / T) * (1 / T)) s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id s).div_const T).exp
    have hdiff_u : HasDerivAt (fun u ↦ Rg * unitDrop M T D Rg Fg u - mechPower M T D Rg Fg u)
        (Rg * deriv (unitDrop M T D Rg Fg) s - deriv (mechPower M T D Rg Fg) s) s :=
      ((differentiable_unitDrop M T D Rg Fg s).hasDerivAt.const_mul Rg).sub
        (differentiable_mechPower h s).hasDerivAt
    refine (hexp.mul hdiff_u).congr_deriv ?_
    rw [deriv_mechPower_eq h s]; field_simp; ring
  have hU_mono : StrictMonoOn U (Icc 0 (nadirTime M T D Rg Fg)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 _)
      (fun s _ ↦ (hU_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hU_deriv s).deriv]
    exact mul_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr h.turbine_lt_droop))
      (deriv_unitDrop_pos_of_lt_nadirTime h ⟨hs.1.le, hs.2⟩)
  have hU0 : U 0 = 0 := by simp [U, unitDrop_zero, mechPower_zero h]
  have hUt_pos : 0 < U t := hU0 ▸ hU_mono ⟨le_rfl, (nadirTime_pos h).le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  exact pos_of_mul_pos_right hUt_pos (Real.exp_pos _).le

private lemma tendsto_slope_comp_nhdsWithin_Ioi {x₁ x₂ w₁ w₂ τ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hτ_cont : ContinuousAt τ a) (hτ_lt : ∀ t ∈ Ioo a b, τ a < τ t)
    (hx₁_lt : ∀ t ∈ Ioo a b, x₁ a < x₁ t) (hx_eq : ∀ t ∈ Ico a b, x₂ (τ t) = x₁ t)
    (hx₁_d : HasDerivAt x₁ (deriv x₁ a) a) (hx₂_d : HasDerivAt x₂ (deriv x₂ (τ a)) (τ a))
    (hx₂_ne : deriv x₂ (τ a) ≠ 0) (hw₁_d : HasDerivAt w₁ (deriv w₁ a) a)
    (hw₂_d : HasDerivAt w₂ (deriv w₂ (τ a)) (τ a)) :
    Tendsto (fun t ↦ ((w₂ (τ t) - w₁ t) - (w₂ (τ a) - w₁ a)) / (t - a)) (𝓝[>] a)
      (𝓝 (deriv w₂ (τ a) * (deriv x₁ a / deriv x₂ (τ a)) - deriv w₁ a)) := by
  have hτ_nhds : Tendsto τ (𝓝[>] a) (𝓝[>] (τ a)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hτ_cont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht using hτ_lt t ht
  have hx₁_sl := hx₁_d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)
  have hx₂_sl := (hx₂_d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (τ a))).comp hτ_nhds
  have hw₁_sl := hw₁_d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)
  have hw₂_sl := (hw₂_d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (τ a))).comp hτ_nhds
  refine ((hw₂_sl.mul (hx₁_sl.div hx₂_sl hx₂_ne)).sub hw₁_sl).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  have hta : t - a ≠ 0 := sub_ne_zero.mpr ht.1.ne'
  have hτta : τ t - τ a ≠ 0 := sub_ne_zero.mpr (hτ_lt t ht).ne'
  have hxta : x₁ t - x₁ a ≠ 0 := sub_ne_zero.mpr (hx₁_lt t ht).ne'
  simp only [Pi.div_apply, Function.comp_apply, slope_def_field]
  rw [hx_eq t ⟨ht.1.le, ht.2⟩, hx_eq a ⟨le_rfl, hab⟩]
  field_simp; ring

private lemma exists_reparam_of_unitDrop_lt {M₁ M₂ T D₁ D₂ Rg₁ Rg₂ Fg₁ Fg₂ : ℝ}
    (h₁ : IsUnderdampedSys M₁ T D₁ Rg₁ Fg₁) (h₂ : IsUnderdampedSys M₂ T D₂ Rg₂ Fg₂)
    (hlt : unitDrop M₁ T D₁ Rg₁ Fg₁ (nadirTime M₁ T D₁ Rg₁ Fg₁) <
      unitDrop M₂ T D₂ Rg₂ Fg₂ (nadirTime M₂ T D₂ Rg₂ Fg₂)) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ τ 0 = 0 ∧
      StrictMonoOn τ (Icc 0 (nadirTime M₁ T D₁ Rg₁ Fg₁)) ∧
      (∀ t ∈ Icc 0 (nadirTime M₁ T D₁ Rg₁ Fg₁), τ t ∈ Ico 0 (nadirTime M₂ T D₂ Rg₂ Fg₂)) ∧
      (∀ t ∈ Icc 0 (nadirTime M₁ T D₁ Rg₁ Fg₁),
        unitDrop M₂ T D₂ Rg₂ Fg₂ (τ t) = unitDrop M₁ T D₁ Rg₁ Fg₁ t) := by
  set x₁ := unitDrop M₁ T D₁ Rg₁ Fg₁
  set x₂ := unitDrop M₂ T D₂ Rg₂ Fg₂
  set tm₁ := nadirTime M₁ T D₁ Rg₁ Fg₁
  set tm₂ := nadirTime M₂ T D₂ Rg₂ Fg₂
  have hx₁_mono : StrictMonoOn x₁ (Icc 0 tm₁) := strictMonoOn_unitDrop h₁
  have hx₂_mono : StrictMonoOn x₂ (Icc 0 tm₂) := strictMonoOn_unitDrop h₂
  have hx₂_cont : Continuous x₂ := (contDiff_unitDrop M₂ T D₂ Rg₂ Fg₂).continuous
  have hx₁_cont : Continuous x₁ := (contDiff_unitDrop M₁ T D₁ Rg₁ Fg₁).continuous
  have hx₂_0 : x₂ 0 = 0 := unitDrop_zero M₂ T D₂ Rg₂ Fg₂
  have hx₁_0 : x₁ 0 = 0 := unitDrop_zero M₁ T D₁ Rg₁ Fg₁
  have himg : x₂ '' Icc 0 tm₂ = Icc 0 (x₂ tm₂) := by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨hx₂_0 ▸ hx₂_mono.monotoneOn ⟨le_rfl, (nadirTime_pos h₂).le⟩ hs hs.1,
        hx₂_mono.monotoneOn hs ⟨(nadirTime_pos h₂).le, le_rfl⟩ hs.2⟩
    · simpa [hx₂_0] using intermediate_value_Icc (nadirTime_pos h₂).le hx₂_cont.continuousOn
  let e : Icc 0 tm₂ ≃o Icc 0 (x₂ tm₂) :=
    (hx₂_mono.orderIso x₂ (Icc 0 tm₂)).trans (Set.orderIsoOfEq _ _ himg)
  have he_cont : Continuous e.toEquiv := (hx₂_cont.comp continuous_subtype_val).subtype_mk _
  let _ : CompactSpace (Icc 0 tm₂) := isCompact_iff_compactSpace.mp isCompact_Icc
  have he_symm_cont : Continuous e.toEquiv.symm := he_cont.continuous_symm_of_equiv_compact_to_t2
  have hx₂_tm₂_nonneg : 0 ≤ x₂ tm₂ :=
    (hx₁_0 ▸ hx₁_mono.monotoneOn ⟨le_rfl, (nadirTime_pos h₁).le⟩
      ⟨(nadirTime_pos h₁).le, le_rfl⟩ (nadirTime_pos h₁).le).trans hlt.le
  let clamp : ℝ → Icc 0 (x₂ tm₂) := fun t ↦
    ⟨max 0 (min (x₁ t) (x₂ tm₂)), le_max_left _ _, max_le hx₂_tm₂_nonneg (min_le_right _ _)⟩
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (hx₁_cont.min continuous_const)).subtype_mk _
  let τ : ℝ → ℝ := fun t ↦ (e.toEquiv.symm (clamp t) : ℝ)
  have hτ_cont : Continuous τ := continuous_subtype_val.comp (he_symm_cont.comp hclamp_cont)
  have hclamp_eq : ∀ t ∈ Icc 0 tm₁, (clamp t : ℝ) = x₁ t := fun t ht ↦ by
    have h0 : 0 ≤ x₁ t := hx₁_0 ▸ hx₁_mono.monotoneOn ⟨le_rfl, (nadirTime_pos h₁).le⟩ ht ht.1
    have h1 : x₁ t ≤ x₂ tm₂ :=
      (hx₁_mono.monotoneOn ht ⟨(nadirTime_pos h₁).le, le_rfl⟩ ht.2).trans hlt.le
    simp [clamp, min_eq_left h1, max_eq_right h0]
  have hτ_mem_Icc : ∀ t, τ t ∈ Icc 0 tm₂ := fun t ↦ (e.toEquiv.symm (clamp t)).2
  have hτ_eq : ∀ t ∈ Icc 0 tm₁, x₂ (τ t) = x₁ t := fun t ht ↦
    (congrArg Subtype.val (e.toEquiv.apply_symm_apply (clamp t))).trans (hclamp_eq t ht)
  have hτ_zero : τ 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ Icc 0 tm₁ := ⟨le_rfl, (nadirTime_pos h₁).le⟩
    have hx₂_τ0 : x₂ (τ 0) = x₂ 0 := by rw [hτ_eq 0 h0_mem, hx₁_0, hx₂_0]
    exact hx₂_mono.injOn (hτ_mem_Icc 0) ⟨le_rfl, (nadirTime_pos h₂).le⟩ hx₂_τ0
  have hτ_mono : StrictMonoOn τ (Icc 0 tm₁) := fun a ha b hb hab ↦ by
    have hlt_x : x₂ (τ a) < x₂ (τ b) := by rw [hτ_eq a ha, hτ_eq b hb]; exact hx₁_mono ha hb hab
    exact (hx₂_mono.lt_iff_lt (hτ_mem_Icc a) (hτ_mem_Icc b)).mp hlt_x
  have hτ_mem_Ico : ∀ t ∈ Icc 0 tm₁, τ t ∈ Ico 0 tm₂ := fun t ht ↦ by
    refine ⟨(hτ_mem_Icc t).1, lt_of_le_of_ne (hτ_mem_Icc t).2 fun heq ↦ ?_⟩
    have hx_eq : x₁ t = x₂ tm₂ := by rw [← hτ_eq t ht, heq]
    linarith [hx₁_mono.monotoneOn ht ⟨(nadirTime_pos h₁).le, le_rfl⟩ ht.2]
  exact ⟨τ, hτ_cont, hτ_zero, hτ_mono, hτ_mem_Ico, hτ_eq⟩

private lemma neg_freqNadir_one_le_of_turbine_lt {M₁ M₂ T D₁ D₂ Rg₁ Rg₂ Fg₁ Fg₂ : ℝ}
    (h₁ : IsUnderdampedSys M₁ T D₁ Rg₁ Fg₁) (h₂ : IsUnderdampedSys M₂ T D₂ Rg₂ Fg₂)
    (hM : M₁ ≤ M₂) (hD : D₁ ≤ D₂) (hR : Rg₁ ≤ Rg₂) (hF : Fg₁ < Fg₂) :
    -freqNadir M₂ T D₂ Rg₂ Fg₂ 1 ≤ -freqNadir M₁ T D₁ Rg₁ Fg₁ 1 := by
  rw [← unitDrop_nadirTime h₁, ← unitDrop_nadirTime h₂]
  by_contra! hlt
  set x₁ := unitDrop M₁ T D₁ Rg₁ Fg₁
  set x₂ := unitDrop M₂ T D₂ Rg₂ Fg₂
  set w₁ := mechPower M₁ T D₁ Rg₁ Fg₁
  set w₂ := mechPower M₂ T D₂ Rg₂ Fg₂
  set tm₁ := nadirTime M₁ T D₁ Rg₁ Fg₁
  obtain ⟨τ, hτ_cont, hτ_zero, hτ_mono, hτ_Ico, hτ_eq⟩ := exists_reparam_of_unitDrop_lt h₁ h₂ hlt
  set δ : ℝ → ℝ := fun t ↦ w₂ (τ t) - w₁ t
  have hδ_cont : Continuous δ :=
    ((differentiable_mechPower h₂).continuous.comp hτ_cont).sub
      (differentiable_mechPower h₁).continuous
  have hδ_zero : δ 0 = 0 := by
    dsimp only [δ, w₁, w₂]
    rw [hτ_zero, mechPower_zero h₁, mechPower_zero h₂, sub_self]
  have hδ_tm₁_neg : δ tm₁ < 0 := by
    have htm₁_mem : tm₁ ∈ Icc 0 tm₁ := ⟨(nadirTime_pos h₁).le, le_rfl⟩
    have hdx₂_pos : 0 < deriv x₂ (τ tm₁) :=
      deriv_unitDrop_pos_of_lt_nadirTime h₂ (hτ_Ico tm₁ htm₁_mem)
    have hx₁_tm₁_pos : 0 < x₁ tm₁ := unitDrop_pos_of_mem_Ioc h₁ ⟨nadirTime_pos h₁, le_rfl⟩
    have hcalc : δ tm₁ = -M₂ * deriv x₂ (τ tm₁) - (D₂ - D₁) * x₁ tm₁ := by
      dsimp only [δ, w₁, w₂, x₁, x₂, tm₁]
      rw [mechPower_nadirTime h₁]
      unfold mechPower
      rw [hτ_eq (nadirTime M₁ T D₁ Rg₁ Fg₁) htm₁_mem]; ring
    rw [hcalc]
    linarith [mul_pos h₂.M_pos hdx₂_pos, mul_nonneg (sub_nonneg.mpr hD) hx₁_tm₁_pos.le]
  have h_exists_pos : ∃ t₁ ∈ Ioo 0 tm₁, 0 < δ t₁ := by
    have hdx₂_0 : deriv x₂ (τ 0) ≠ 0 := by
      rw [hτ_zero, deriv_unitDrop_zero h₂]; exact (div_pos one_pos h₂.M_pos).ne'
    have hlim0 := tendsto_slope_comp_nhdsWithin_Ioi (nadirTime_pos h₁) hτ_cont.continuousAt
      (fun t ht ↦ hτ_mono ⟨le_rfl, (nadirTime_pos h₁).le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1)
      (fun t ht ↦ strictMonoOn_unitDrop h₁ ⟨le_rfl, (nadirTime_pos h₁).le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1)
      (fun t ht ↦ hτ_eq t ⟨ht.1, ht.2.le⟩)
      (differentiable_unitDrop M₁ T D₁ Rg₁ Fg₁ 0).hasDerivAt
      (differentiable_unitDrop M₂ T D₂ Rg₂ Fg₂ (τ 0)).hasDerivAt hdx₂_0
      (differentiable_mechPower h₁ 0).hasDerivAt
      (differentiable_mechPower h₂ (τ 0)).hasDerivAt
    have hlim0_val : deriv w₂ (τ 0) * (deriv x₁ 0 / deriv x₂ (τ 0)) - deriv w₁ 0 =
        (Fg₂ - Fg₁) * deriv x₁ 0 := by
      rw [hτ_zero]; dsimp only [w₁, w₂, x₁, x₂]
      rw [deriv_mechPower_eq h₁ 0, deriv_mechPower_eq h₂ 0, unitDrop_zero, unitDrop_zero,
        mechPower_zero h₁, mechPower_zero h₂, deriv_unitDrop_zero h₂]
      have hM₂_ne : M₂ ≠ 0 := h₂.M_pos.ne'
      field_simp; ring
    rw [hlim0_val] at hlim0
    have hpos_lim : 0 < (Fg₂ - Fg₁) * deriv x₁ 0 :=
      mul_pos (sub_pos.mpr hF) (by rw [deriv_unitDrop_zero h₁]; exact div_pos one_pos h₁.M_pos)
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 tm₁ := Ioo_mem_nhdsGT (nadirTime_pos h₁)
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (δ t - δ 0) / (t - 0) :=
      (tendsto_order.mp hlim0).1 0 hpos_lim
    obtain ⟨t₁, ht₁_Ioo, ht₁_quot⟩ := (hev1.and hev2).exists
    rw [hδ_zero, sub_zero, sub_zero] at ht₁_quot
    exact ⟨t₁, ht₁_Ioo, (div_pos_iff_of_pos_right ht₁_Ioo.1).mp ht₁_quot⟩
  obtain ⟨t₁, ht₁_Ioo, ht₁_pos⟩ := h_exists_pos
  set S : Set ℝ := Icc 0 tm₁ ∩ {t | 0 ≤ δ t}
  have hS_compact : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hδ_cont)
  have ht₁_mem : t₁ ∈ S := ⟨⟨ht₁_Ioo.1.le, ht₁_Ioo.2.le⟩, ht₁_pos.le⟩
  have hS_bdd : BddAbove S := ⟨tm₁, fun t ht ↦ ht.1.2⟩
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_compact.isClosed.csSup_mem ⟨t₁, ht₁_mem⟩ hS_bdd
  have ht₀_pos : 0 < t₀ := ht₁_Ioo.1.trans_le (le_csSup hS_bdd ht₁_mem)
  have ht₀_lt_tm₁ : t₀ < tm₁ := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
    linarith [show 0 ≤ δ tm₁ from heq ▸ ht₀_mem.2]
  have hδ_neg_after : ∀ t ∈ Ioo t₀ tm₁, δ t < 0 := fun t ht ↦ by
    by_contra! hnonneg
    have ht_S : t ∈ S := ⟨⟨(ht₀_pos.trans ht.1).le, ht.2.le⟩, hnonneg⟩
    linarith [le_csSup hS_bdd ht_S, ht.1]
  have hδ_t₀_le : δ t₀ ≤ 0 := by
    refine le_of_tendsto
      (hδ_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t₀))) ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt_tm₁] with t ht using (hδ_neg_after t ht).le
  have hδ_t₀_eq : δ t₀ = 0 := le_antisymm hδ_t₀_le ht₀_mem.2
  have hw_eq_t₀ : w₂ (τ t₀) = w₁ t₀ := sub_eq_zero.mp hδ_t₀_eq
  have ht₀_Icc : t₀ ∈ Icc 0 tm₁ := ht₀_mem.1
  have hdx₁_t₀_pos : 0 < deriv x₁ t₀ :=
    deriv_unitDrop_pos_of_lt_nadirTime h₁ ⟨ht₀_pos.le, ht₀_lt_tm₁⟩
  have hdx₂_t₀_pos : 0 < deriv x₂ (τ t₀) :=
    deriv_unitDrop_pos_of_lt_nadirTime h₂ (hτ_Ico t₀ ht₀_Icc)
  have hlim_t₀ := tendsto_slope_comp_nhdsWithin_Ioi ht₀_lt_tm₁ hτ_cont.continuousAt
    (fun t ht ↦ hτ_mono ht₀_Icc ⟨(ht₀_pos.trans ht.1).le, ht.2.le⟩ ht.1)
    (fun t ht ↦ strictMonoOn_unitDrop h₁ ht₀_Icc ⟨(ht₀_pos.trans ht.1).le, ht.2.le⟩ ht.1)
    (fun t ht ↦ hτ_eq t ⟨(ht₀_pos.trans_le ht.1).le, ht.2.le⟩)
    (differentiable_unitDrop M₁ T D₁ Rg₁ Fg₁ t₀).hasDerivAt
    (differentiable_unitDrop M₂ T D₂ Rg₂ Fg₂ (τ t₀)).hasDerivAt hdx₂_t₀_pos.ne'
    (differentiable_mechPower h₁ t₀).hasDerivAt
    (differentiable_mechPower h₂ (τ t₀)).hasDerivAt
  have hslope_le_zero : deriv w₂ (τ t₀) * (deriv x₁ t₀ / deriv x₂ (τ t₀)) - deriv w₁ t₀ ≤ 0 := by
    refine le_of_tendsto hlim_t₀ ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt_tm₁] with t ht
    change (δ t - δ t₀) / (t - t₀) ≤ 0
    rw [hδ_t₀_eq, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hδ_neg_after t ht).le (sub_pos.mpr ht.1).le
  have hratio_le : deriv w₂ (τ t₀) / deriv x₂ (τ t₀) ≤ deriv w₁ t₀ / deriv x₁ t₀ := by
    have hmul : (deriv w₂ (τ t₀) / deriv x₂ (τ t₀) - deriv w₁ t₀ / deriv x₁ t₀) * deriv x₁ t₀ ≤
        0 := by
      have hid : (deriv w₂ (τ t₀) / deriv x₂ (τ t₀) - deriv w₁ t₀ / deriv x₁ t₀) * deriv x₁ t₀ =
          deriv w₂ (τ t₀) * (deriv x₁ t₀ / deriv x₂ (τ t₀)) - deriv w₁ t₀ := by
        have hne1 : deriv x₁ t₀ ≠ 0 := hdx₁_t₀_pos.ne'
        have hne2 : deriv x₂ (τ t₀) ≠ 0 := hdx₂_t₀_pos.ne'
        field_simp
      rwa [hid]
    linarith [nonpos_of_mul_nonpos_left hmul hdx₁_t₀_pos]
  set X := x₁ t₀
  set W := w₁ t₀
  have hX_pos : 0 < X := unitDrop_pos_of_mem_Ioc h₁ ⟨ht₀_pos, ht₀_lt_tm₁.le⟩
  have hx₂_eq_X : x₂ (τ t₀) = X := hτ_eq t₀ ht₀_Icc
  have hu₁_pos : 0 < Rg₁ * X - W := droopMargin_pos_of_mem_Ioc h₁ ⟨ht₀_pos, ht₀_lt_tm₁.le⟩
  have hu_le : Rg₁ * X - W ≤ Rg₂ * X - W := by nlinarith
  have hMdx₁_eq : M₁ * deriv x₁ t₀ = 1 - D₁ * X - W := by
    change M₁ * deriv x₁ t₀ = 1 - D₁ * X - mechPower M₁ T D₁ Rg₁ Fg₁ t₀; unfold mechPower; ring
  have hMdx₂_eq : M₂ * deriv x₂ (τ t₀) = 1 - D₂ * X - W := by
    rw [← hw_eq_t₀, ← hx₂_eq_X]; unfold w₂ mechPower; ring
  have hden₂_pos : 0 < 1 - D₂ * X - W := hMdx₂_eq ▸ mul_pos h₂.M_pos hdx₂_t₀_pos
  have hden_le : 1 - D₂ * X - W ≤ 1 - D₁ * X - W := by nlinarith
  have hT_ne : T ≠ 0 := h₁.T_pos.ne'
  have hr₁_eq : deriv w₁ t₀ / deriv x₁ t₀ =
      Fg₁ + M₁ * (Rg₁ * X - W) / (T * (1 - D₁ * X - W)) := by
    have hdw : deriv w₁ t₀ = Fg₁ * deriv x₁ t₀ + (Rg₁ * X - W) / T := deriv_mechPower_eq h₁ t₀
    have hdx_ne : deriv x₁ t₀ ≠ 0 := hdx₁_t₀_pos.ne'
    have hM₁_ne : M₁ ≠ 0 := h₁.M_pos.ne'
    calc deriv w₁ t₀ / deriv x₁ t₀
        = Fg₁ + (Rg₁ * X - W) / (T * deriv x₁ t₀) := by rw [hdw]; field_simp
      _ = Fg₁ + M₁ * (Rg₁ * X - W) / (T * (M₁ * deriv x₁ t₀)) := by field_simp
      _ = Fg₁ + M₁ * (Rg₁ * X - W) / (T * (1 - D₁ * X - W)) := by rw [hMdx₁_eq]
  have hr₂_eq : deriv w₂ (τ t₀) / deriv x₂ (τ t₀) =
      Fg₂ + M₂ * (Rg₂ * X - W) / (T * (1 - D₂ * X - W)) := by
    have hdw : deriv w₂ (τ t₀) = Fg₂ * deriv x₂ (τ t₀) + (Rg₂ * X - W) / T := by
      have h := deriv_mechPower_eq h₂ (τ t₀)
      change deriv w₂ (τ t₀) = Fg₂ * deriv x₂ (τ t₀) + (Rg₂ * x₂ (τ t₀) - w₂ (τ t₀)) / T at h
      rwa [hx₂_eq_X, hw_eq_t₀] at h
    have hdx_ne : deriv x₂ (τ t₀) ≠ 0 := hdx₂_t₀_pos.ne'
    have hM₂_ne : M₂ ≠ 0 := h₂.M_pos.ne'
    calc deriv w₂ (τ t₀) / deriv x₂ (τ t₀)
        = Fg₂ + (Rg₂ * X - W) / (T * deriv x₂ (τ t₀)) := by rw [hdw]; field_simp
      _ = Fg₂ + M₂ * (Rg₂ * X - W) / (T * (M₂ * deriv x₂ (τ t₀))) := by field_simp
      _ = Fg₂ + M₂ * (Rg₂ * X - W) / (T * (1 - D₂ * X - W)) := by rw [hMdx₂_eq]
  have hTden_pos : 0 < T * (1 - D₂ * X - W) := mul_pos h₁.T_pos hden₂_pos
  have hfrac_le : M₁ * (Rg₁ * X - W) / (T * (1 - D₁ * X - W)) ≤
      M₂ * (Rg₂ * X - W) / (T * (1 - D₂ * X - W)) :=
    (div_le_div_of_nonneg_left (mul_pos h₁.M_pos hu₁_pos).le hTden_pos
      (mul_le_mul_of_nonneg_left hden_le h₁.T_pos.le)).trans
      (div_le_div_of_nonneg_right (mul_le_mul hM hu_le hu₁_pos.le h₂.M_pos.le) hTden_pos.le)
  rw [hr₁_eq, hr₂_eq] at hratio_le
  linarith

private lemma continuousAt_freqNadir_turbine {M T D Rg Fg : ℝ}
    (h : IsUnderdampedSys M T D Rg Fg) :
    ContinuousAt (fun F ↦ freqNadir M T D Rg F 1) Fg := by
  have hζ_cont : Continuous (fun F : ℝ ↦ dampingRatio M T D Rg F) := by
    rw [funext (dampingRatio_def M T D Rg)]; fun_prop
  have hωd_cont : Continuous (fun F : ℝ ↦ dampedFreq M T D Rg F) := by
    rw [funext (dampedFreq_def M T D Rg)]
    exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (hζ_cont.pow 2)))
  have hA_cont : Continuous (fun F : ℝ ↦ Real.sqrt (T * (Rg - F) / M)) := by fun_prop
  have hA_ne : Real.sqrt (T * (Rg - Fg) / M) ≠ 0 := (Real.sqrt_pos.mpr h.mul_sub_div_pos).ne'
  have htm_cont : ContinuousAt (fun F : ℝ ↦ nadirTime M T D Rg F) Fg := by
    rw [funext (nadirTime_def M T D Rg)]
    have harg : ContinuousAt
        (fun F : ℝ ↦ (dampingRatio M T D Rg F * T * naturalFreq M T D Rg - 1) /
          Real.sqrt (T * (Rg - F) / M)) Fg :=
      (((hζ_cont.mul continuous_const).mul continuous_const |>.sub continuous_const).continuousAt)
        |>.div hA_cont.continuousAt hA_ne
    exact (Real.continuous_arccos.continuousAt.comp harg).div hωd_cont.continuousAt
      h.dampedFreq_pos.ne'
  rw [funext fun F ↦ freqNadir_def M T D Rg F 1]
  have hexp_arg : ContinuousAt
      (fun F : ℝ ↦ -dampingRatio M T D Rg F * naturalFreq M T D Rg * nadirTime M T D Rg F) Fg :=
    ((hζ_cont.neg.mul continuous_const).continuousAt).mul htm_cont
  exact continuousAt_const.mul (continuousAt_const.add
    (hA_cont.continuousAt.mul (Real.continuous_exp.continuousAt.comp hexp_arg)))

/-- Four-variable joint antitonicity of the post-contingency frequency nadir magnitude: increasing
any combination of aggregate inertia `M`, aggregate damping `D`, aggregate governor droop gain
`R_g`, and aggregate high-pressure turbine power fraction gain `F_g` within the underdamped regime
reduces or preserves `|freqNadir|` for every active power disturbance `dP`. -/
theorem abs_freqNadir_antitone {M₁ M₂ T D₁ D₂ Rg₁ Rg₂ Fg₁ Fg₂ : ℝ}
    (h₁ : IsUnderdampedSys M₁ T D₁ Rg₁ Fg₁) (h₂ : IsUnderdampedSys M₂ T D₂ Rg₂ Fg₂)
    (hM : M₁ ≤ M₂) (hD : D₁ ≤ D₂) (hR : Rg₁ ≤ Rg₂) (hF : Fg₁ ≤ Fg₂) (dP : ℝ) :
    |freqNadir M₂ T D₂ Rg₂ Fg₂ dP| ≤ |freqNadir M₁ T D₁ Rg₁ Fg₁ dP| := by
  rw [abs_freqNadir_eq_abs_mul_unit h₁ dP, abs_freqNadir_eq_abs_mul_unit h₂ dP]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg dP)
  have hζ_cont : ContinuousAt (fun ε : ℝ ↦ dampingRatio M₂ T D₂ Rg₂ (Fg₂ + ε)) 0 := by
    rw [funext fun ε ↦ dampingRatio_def M₂ T D₂ Rg₂ (Fg₂ + ε)]; fun_prop
  have hζ_0 : dampingRatio M₂ T D₂ Rg₂ (Fg₂ + 0) < 1 := by simpa using h₂.dampingRatio_lt_one
  have hev_ζ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dampingRatio M₂ T D₂ Rg₂ (Fg₂ + ε) < 1 :=
    (hζ_cont.tendsto.eventually (Iio_mem_nhds hζ_0)).filter_mono nhdsWithin_le_nhds
  have hev_Ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (Rg₂ - Fg₂) :=
    Ioo_mem_nhdsGT (sub_pos.mpr h₂.turbine_lt_droop)
  have hlim_nadir : Tendsto (fun ε : ℝ ↦ -freqNadir M₂ T D₂ Rg₂ (Fg₂ + ε) 1) (𝓝[>] 0)
      (𝓝 (-freqNadir M₂ T D₂ Rg₂ Fg₂ 1)) := by
    have hadd : ContinuousAt (fun ε : ℝ ↦ Fg₂ + ε) 0 := by fun_prop
    have hFn : ContinuousAt (fun F : ℝ ↦ freqNadir M₂ T D₂ Rg₂ F 1) (Fg₂ + 0) := by
      simpa only [add_zero] using continuousAt_freqNadir_turbine h₂
    have hcomp : ContinuousAt (fun ε : ℝ ↦ freqNadir M₂ T D₂ Rg₂ (Fg₂ + ε) 1) 0 :=
      ContinuousAt.comp (g := fun F ↦ freqNadir M₂ T D₂ Rg₂ F 1) hFn hadd
    simpa only [add_zero] using
      (hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).neg
  refine le_of_tendsto hlim_nadir ?_
  filter_upwards [hev_Ioo, hev_ζ] with ε hε_Ioo hε_ζ
  have h₂_ε : IsUnderdampedSys M₂ T D₂ Rg₂ (Fg₂ + ε) := by
    rw [isUnderdampedSys_iff]
    exact ⟨h₂.M_pos, h₂.T_pos, h₂.add_droop_pos,
      by linarith [h₂.add_turbine_nonneg, hε_Ioo.1], by linarith [hε_Ioo.2], hε_ζ⟩
  exact neg_freqNadir_one_le_of_turbine_lt h₁ h₂_ε hM hD hR (by linarith [hε_Ioo.1])

/-- Signed monotonicity of `freqNadir` for nonnegative power deficits `0 ≤ dP`: increasing
`(M, D, R_g, F_g)` within the underdamped regime raises the signed nadir `Δf_max` closer to `0`. -/
theorem freqNadir_mono_of_nonneg {M₁ M₂ T D₁ D₂ Rg₁ Rg₂ Fg₁ Fg₂ dP : ℝ}
    (h₁ : IsUnderdampedSys M₁ T D₁ Rg₁ Fg₁) (h₂ : IsUnderdampedSys M₂ T D₂ Rg₂ Fg₂)
    (hM : M₁ ≤ M₂) (hD : D₁ ≤ D₂) (hR : Rg₁ ≤ Rg₂) (hF : Fg₁ ≤ Fg₂) (hdP : 0 ≤ dP) :
    freqNadir M₁ T D₁ Rg₁ Fg₁ dP ≤ freqNadir M₂ T D₂ Rg₂ Fg₂ dP := by
  have h_anti := abs_freqNadir_antitone h₁ h₂ hM hD hR hF dP
  have hle1 : freqNadir M₁ T D₁ Rg₁ Fg₁ dP ≤ 0 := by
    rw [freqNadir_mul_disturbance]
    exact mul_nonpos_of_nonneg_of_nonpos hdP (neg_pos.mp (neg_freqNadir_one_pos h₁)).le
  have hle2 : freqNadir M₂ T D₂ Rg₂ Fg₂ dP ≤ 0 := by
    rw [freqNadir_mul_disturbance]
    exact mul_nonpos_of_nonneg_of_nonpos hdP (neg_pos.mp (neg_freqNadir_one_pos h₂)).le
  rw [abs_of_nonpos hle1, abs_of_nonpos hle2] at h_anti
  linarith

/-- Linear nadir bound-extraction constraints `F_g ≥ F_g^lim`, `R_g ≥ R_g^lim`, and `M ≥ M^lim`
used to substitute the nonlinear nadir constraint in the MILP unit commitment model. -/
def IsBoundExtractedNadir (F_lim R_lim M_lim Fg Rg M : ℝ) : Prop :=
  F_lim ≤ Fg ∧ R_lim ≤ Rg ∧ M_lim ≤ M

@[simp, grind =]
theorem isBoundExtractedNadir_iff {F_lim R_lim M_lim Fg Rg M : ℝ} :
    IsBoundExtractedNadir F_lim R_lim M_lim Fg Rg M ↔
      F_lim ≤ Fg ∧ R_lim ≤ Rg ∧ M_lim ≤ M := Iff.rfl

/-- Soundness of linear bound extraction: if a reference limit point `(M_lim, D_lim, R_lim, F_lim)`
is underdamped and satisfies the exact nonlinear nadir constraint `IsNadirConstrained`, then every
underdamped operating point `(M, D, R_g, F_g)` satisfying `D_lim ≤ D` and
`IsBoundExtractedNadir F_lim R_lim M_lim Fg Rg M` also satisfies `IsNadirConstrained`. -/
theorem isNadirConstrained_of_isBoundExtractedNadir
    {th : FreqThresholds} {M_lim M T D_lim D R_lim Rg F_lim Fg dP : ℝ}
    (h_lim : IsUnderdampedSys M_lim T D_lim R_lim F_lim)
    (h_feas : IsNadirConstrained th M_lim T D_lim R_lim F_lim dP)
    (h_sys : IsUnderdampedSys M T D Rg Fg)
    (hD : D_lim ≤ D)
    (h_ext : IsBoundExtractedNadir F_lim R_lim M_lim Fg Rg M) :
    IsNadirConstrained th M T D Rg Fg dP := by
  rw [isBoundExtractedNadir_iff] at h_ext
  rw [isNadirConstrained_iff, abs_mul] at h_feas ⊢
  exact (mul_le_mul_of_nonneg_left
    (abs_freqNadir_antitone h_lim h_sys h_ext.2.2 hD h_ext.2.1 h_ext.1 dP)
    (abs_nonneg th.baseFreq)).trans h_feas

/-- Trajectory-level soundness of linear bound extraction: under the hypotheses of
`isNadirConstrained_of_isBoundExtractedNadir`, the SI frequency trajectory `f_b Δf(t)` remains
within `[-Δf_lim, Δf_lim]` for all `t ≥ 0`. -/
theorem trajectory_nadir_bound_of_isBoundExtractedNadir
    {th : FreqThresholds} {M_lim M T D_lim D R_lim Rg F_lim Fg dP : ℝ}
    (h_lim : IsUnderdampedSys M_lim T D_lim R_lim F_lim)
    (h_feas : IsNadirConstrained th M_lim T D_lim R_lim F_lim dP)
    (h_sys : IsUnderdampedSys M T D Rg Fg)
    (hD : D_lim ≤ D)
    (h_ext : IsBoundExtractedNadir F_lim R_lim M_lim Fg Rg M)
    {t : ℝ} (ht : 0 ≤ t) :
    |th.baseFreq * freqDeviation M T D Rg Fg dP t| ≤ th.nadirLim :=
  (isNadirConstrained_iff_forall_trajectory h_sys).mp
    (isNadirConstrained_of_isBoundExtractedNadir h_lim h_feas h_sys hD h_ext) t ht

/-- Complete MILP-linearized frequency security soundness: linear RoCoF, linear QSS, and linear
bound-extracted nadir inequalities jointly guarantee `IsExactFreqConstrained`. -/
theorem isExactFreqConstrained_of_linear_bounds
    {th : FreqThresholds} {M_lim M T D_lim D R_lim Rg F_lim Fg dP : ℝ}
    (hfb : 0 < th.baseFreq) (hdP : 0 ≤ dP)
    (h_lim : IsUnderdampedSys M_lim T D_lim R_lim F_lim)
    (h_feas : IsNadirConstrained th M_lim T D_lim R_lim F_lim dP)
    (h_sys : IsUnderdampedSys M T D Rg Fg)
    (hD : D_lim ≤ D)
    (h_ext : IsBoundExtractedNadir F_lim R_lim M_lim Fg Rg M)
    (h_rocof : dP ≤ (th.rocofLim / th.baseFreq) * M)
    (h_qss : dP ≤ (th.qssLim / th.baseFreq) * (D + Rg)) :
    IsExactFreqConstrained th M T D Rg Fg dP :=
  ⟨isNadirConstrained_of_isBoundExtractedNadir h_lim h_feas h_sys hD h_ext,
    (isRocofConstrained_iff_linear hfb h_sys.M_pos hdP).mpr h_rocof,
    (isQssConstrained_iff_linear hfb h_sys.add_droop_pos hdP).mpr h_qss⟩

end NadirAntitonicity

/-! ### Part 4: Post-Outage Commitment Combinatorics and ENTSO-E Benchmark Verification -/

section PostOutageAndBenchmark

/-- Finite set of all post-outage binary commitment vectors `u : I → Bool` after the forced outage
`u i₀ = false` of synchronous generator `i₀ : I`. -/
noncomputable def postOutageCommitments (I : Type*) [Fintype I] (i₀ : I) : Finset (I → Bool) := by
  classical exact Finset.univ.filter (fun u ↦ u i₀ = false)

@[simp, grind =]
theorem mem_postOutageCommitments {I : Type*} [Fintype I] (i₀ : I) (u : I → Bool) :
    u ∈ postOutageCommitments I i₀ ↔ u i₀ = false := by
  classical simp [postOutageCommitments]

/-- Exact count `2^{|I| - 1}` of post-outage synchronous generator commitment combinations after
an outage of generator `i₀ : I`. -/
theorem card_postOutageCommitments {I : Type*} [Fintype I] (i₀ : I) :
    (postOutageCommitments I i₀).card = 2 ^ (Fintype.card I - 1) := by
  classical
  unfold postOutageCommitments
  let emb : ({i : I // i ≠ i₀} → Bool) ↪ (I → Bool) :=
    ⟨fun v i ↦ if h : i = i₀ then false else v ⟨i, h⟩, fun v₁ v₂ heq ↦ by
      ext ⟨i, hi⟩
      simpa [hi] using congrFun heq i⟩
  have hmap : Finset.univ.map emb = Finset.univ.filter (fun u : I → Bool ↦ u i₀ = false) := by
    ext u
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨by rintro ⟨v, rfl⟩; simp [emb], fun hu ↦ ⟨fun j ↦ u j.1, ?_⟩⟩
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [emb, hu]
    · simp [emb, hi]
  have hcard : Fintype.card {i : I // i ≠ i₀} = Fintype.card I - 1 := by
    let _ : Unique {i : I // i = i₀} := ⟨⟨⟨i₀, rfl⟩⟩, fun ⟨_, hi⟩ ↦ Subtype.ext hi⟩
    have h1 : Fintype.card {i : I // i = i₀} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, h1]
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcard]

/-- Exponential scaling `2^{(n + d) - 1} = 2^{n - 1} * 2^d` of post-outage commitment combinations
when `d` additional generators are added to a nonempty fleet of `n ≥ 1` generators. -/
theorem postOutage_scaling {n d : ℕ} (hn : 1 ≤ n) :
    2 ^ (n + d - 1) = 2 ^ (n - 1) * 2 ^ d := by
  have hexp : n + d - 1 = (n - 1) + d := by omega
  rw [hexp, pow_add]

/-- Concrete 20-generator fleet benchmark: a forced outage of unit `0` leaves `2^19` post-outage
commitment combinations. -/
theorem card_postOutageCommitments_fin20 :
    (postOutageCommitments (Fin 20) 0).card = 2 ^ 19 := by
  rw [card_postOutageCommitments, Fintype.card_fin]

/-- Concrete 50 Hz Continental Europe benchmark (`M = 8` s, `T = 2` s, `D = 3` p.u., `R_g = 22`
p.u., `F_g = 6` p.u., `ΔP = 1 / 20` p.u.) inhabiting `IsUnderdampedSys` and simultaneously
satisfying all three exact ENTSO-E frequency security constraints. -/
theorem entsoe_benchmark_underdamped_and_feasible :
    IsUnderdampedSys 8 2 3 22 6 ∧
      IsExactFreqConstrained entsoeThresholds 8 2 3 22 6 (1 / 20) := by
  have hsqrt400 : Real.sqrt (8 * 2 * (3 + 22)) = 20 := by
    have h400 : (8 : ℝ) * 2 * (3 + 22) = 20 ^ 2 := by norm_num
    rw [h400, Real.sqrt_sq (by norm_num)]
  have hsys : IsUnderdampedSys 8 2 3 22 6 := by
    rw [isUnderdampedSys_iff, dampingRatio_def, hsqrt400]
    norm_num
  refine ⟨hsys, ?_⟩
  rw [isExactFreqConstrained_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isNadirConstrained_iff_explicit, entsoeThresholds_baseFreq, entsoeThresholds_nadirLim]
    have hsqrt4 : Real.sqrt (2 * (22 - 6) / 8) = 2 := by
      have h4 : (2 : ℝ) * (22 - 6) / 8 = 2 ^ 2 := by norm_num
      rw [h4, Real.sqrt_sq (by norm_num)]
    have hexp_le : Real.exp (-dampingRatio 8 2 3 22 6 * naturalFreq 8 2 3 22 *
        nadirTime 8 2 3 22 6) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 < dampingRatio 8 2 3 22 6 * naturalFreq 8 2 3 22 * nadirTime 8 2 3 22 6 :=
        mul_pos (mul_pos hsys.dampingRatio_pos hsys.naturalFreq_pos) (nadirTime_pos hsys)
      linarith
    have hexp_nonneg : 0 ≤ Real.exp (-dampingRatio 8 2 3 22 6 * naturalFreq 8 2 3 22 *
        nadirTime 8 2 3 22 6) := (Real.exp_pos _).le
    rw [hsqrt4]
    have hval_nonneg : 0 ≤ (50 * (1 / 20 : ℝ) / (3 + 22)) *
        (1 + 2 * Real.exp (-dampingRatio 8 2 3 22 6 * naturalFreq 8 2 3 22 *
          nadirTime 8 2 3 22 6)) := by positivity
    rw [abs_of_nonneg hval_nonneg]
    linarith
  · rw [isRocofConstrained_iff, entsoeThresholds_baseFreq, entsoeThresholds_rocofLim]
    norm_num
  · rw [isQssConstrained_iff, entsoeThresholds_baseFreq, entsoeThresholds_qssLim]
    norm_num

end PostOutageAndBenchmark

end Papers.arxiv_1904_03030

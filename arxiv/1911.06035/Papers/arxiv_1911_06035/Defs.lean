module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mongkhon Tuntapthai, "A note on second
   order linear functional equations in random normed spaces", arXiv:1911.06035,
   https://arxiv.org/abs/1911.06035. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.ProbabilisticNorm.Basic
public import PaperLib.Analysis.Normed.ProbabilisticNorm.Topology
public import PaperLib.Topology.MetricSpace.ProbabilisticMetricSpace.Defs
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Definitions and Bridges for Second-Order Linear Functional Equations in RN-Spaces

This module defines the paper-specific predicates, constants, convergence/completeness notions,
Gaussian shift distribution, and algebraic helpers for Mongkhon Tuntapthai's *"A note on second
order linear functional equations in random normed spaces"* (`arXiv:1911.06035`), building directly
on canonical carriers from `PaperLib.Analysis.ProbabilisticNorm`,
`PaperLib.Order.Lattice.TriangularNorm`, `PaperLib.Topology.ProbabilisticMetricSpace`, and
`TauCeti.Probability.Distributions.Gaussian`.

## Main declarations

- `IsPosDistFun`, `epsZero`: the space $D^+$ of nonnegative distance distribution functions
  vanishing at $0$ and its maximal element $\varepsilon_0$.
- `IsSecondOrderLinearEq`: the second-order linear functional equation (1.1),
  $F(x) = p F(x - 1) - q F(x - 2)$.
- `gamma`: the stability scaling factor
  $\gamma = |\alpha - \beta|(1 - |\alpha|)(1 - |\beta|) / (|\alpha| + |\beta| - 2|\alpha||\beta|)$.
- `IsRNConvergent`, `IsRNCauchy`, `IsRNComplete`: Section 1 random-normed convergence, Cauchyness,
  and completeness, together with equivalences to `ProbabilisticNorm.pnsTopology` and
  `ProbabilisticMetric.{TauConvergesTo,IsCauchySeq,IsComplete}`.
- `normalShiftDist`: the shifted normal distribution $\varphi_x \in D^+$ from the Corollary and its
  Gaussian integral identities.

## Source correspondence

From the compiled TeX source in `arXiv:1911.06035`:

- Section 1 (`L87-91`, ): `IsSecondOrderLinearEq`
- Section 1 (`L99-115`): `IsPosDistFun`, `epsZero`
- Section 1 (`L143-151`): `IsRNConvergent`, `IsRNCauchy`, `IsRNComplete`
- Section 2 (`L196-200`): `gamma`
- Section 2 (`L423-436`): `normalShiftDist`

## Formalization Notes

See `README.md#formalization-notes` for the Corollary integration-limit discrepancy (`L451`).
-/

public section

namespace Papers.arxiv_1911_06035

open Filter MeasureTheory ProbabilityTheory Real Topology
open PaperLib.ProbabilisticNorm

/-! ### Distribution Functions $D^+$ and $\varepsilon_0$ -/

/-- A function `φ : ℝ → ℝ` belongs to the space $D^+$ of positive-parameter distance distribution
functions: a distance distribution function in the sense of `ProbabilisticNorm.IsProbDistFun`
satisfying `φ 0 = 0`. -/
def IsPosDistFun (φ : ℝ → ℝ) : Prop :=
  IsProbDistFun φ ∧ φ 0 = 0

/-- Definitional unfolding of `IsPosDistFun`. -/
theorem isPosDistFun_def (φ : ℝ → ℝ) :
    IsPosDistFun φ = (IsProbDistFun φ ∧ φ 0 = 0) :=
  (rfl)

/-- Equivalence characterization of `IsPosDistFun`. -/
@[simp, grind =]
theorem isPosDistFun_iff {φ : ℝ → ℝ} :
    IsPosDistFun φ ↔ IsProbDistFun φ ∧ φ 0 = 0 :=
  (Iff.rfl)

namespace IsPosDistFun

/-- Extract the underlying `IsProbDistFun` proof from `IsPosDistFun`. -/
theorem isProbDistFun {φ : ℝ → ℝ} (h : IsPosDistFun φ) : IsProbDistFun φ :=
  h.1

/-- Every element of $D^+$ vanishes at `0`. -/
theorem map_zero {φ : ℝ → ℝ} (h : IsPosDistFun φ) : φ 0 = 0 :=
  h.2

/-- Every element of $D^+$ is non-decreasing. -/
theorem monotone {φ : ℝ → ℝ} (h : IsPosDistFun φ) : Monotone φ :=
  h.1.monotone

/-- Every element of $D^+$ is left-continuous everywhere on `ℝ`. -/
theorem continuousWithinAt_Iic {φ : ℝ → ℝ} (h : IsPosDistFun φ) (t : ℝ) :
    ContinuousWithinAt φ (Set.Iic t) t :=
  h.1.continuousWithinAt_Iic t

/-- Every element of $D^+$ tends to `0` at `-∞`. -/
theorem tendsto_atBot {φ : ℝ → ℝ} (h : IsPosDistFun φ) : Tendsto φ atBot (𝓝 0) :=
  h.1.tendsto_atBot

/-- Every element of $D^+$ tends to `1` at `+∞`. -/
theorem tendsto_atTop {φ : ℝ → ℝ} (h : IsPosDistFun φ) : Tendsto φ atTop (𝓝 1) :=
  h.1.tendsto_atTop

/-- Every element of $D^+$ is nonnegative everywhere. -/
theorem nonneg {φ : ℝ → ℝ} (h : IsPosDistFun φ) (t : ℝ) : 0 ≤ φ t :=
  h.1.nonneg t

/-- Every element of $D^+$ is bounded above by `1`. -/
theorem le_one {φ : ℝ → ℝ} (h : IsPosDistFun φ) (t : ℝ) : φ t ≤ 1 :=
  h.1.le_one t

/-- Every element of $D^+$ vanishes on `(-∞, 0]`. -/
theorem eq_zero_of_nonpos {φ : ℝ → ℝ} (h : IsPosDistFun φ) {t : ℝ} (ht : t ≤ 0) : φ t = 0 :=
  le_antisymm ((h.monotone ht).trans_eq h.map_zero) (h.nonneg t)

end IsPosDistFun

/-- Pointwise comparison in $D^+$ reduces to positive parameters `t > 0` for any probabilistic
norm `μ`. -/
theorem isPosDistFun_le_probNorm_of_pos {φ : ℝ → ℝ} (hφ : IsPosDistFun φ)
    {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ} {T : TNorm}
    (hμ : IsProbabilisticNorm μ T) {x : X} (h : ∀ t > 0, φ t ≤ μ x t) (t : ℝ) :
    φ t ≤ μ x t := by
  by_cases ht : 0 < t
  · exact h t ht
  · have hle : t ≤ 0 := le_of_not_gt ht
    rw [hφ.eq_zero_of_nonpos hle, hμ.eq_zero_of_nonpos x hle]

/-- Every probabilistic norm induces functions in $D^+$. -/
theorem isPosDistFun_of_probNorm {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    {T : TNorm} (hμ : IsProbabilisticNorm μ T) (x : X) : IsPosDistFun (μ x) :=
  ⟨hμ.distFun x, hμ.map_zero_param x⟩

/-- The maximal distribution function $\varepsilon_0 \in D^+$, equal to $0$ on $(-\infty, 0]$ and
$1$ on $(0, \infty)$. -/
noncomputable def epsZero (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1

/-- Definitional unfolding of `epsZero`. -/
theorem epsZero_def (t : ℝ) : epsZero t = if t ≤ 0 then 0 else 1 :=
  (rfl)

/-- Evaluation formula for `epsZero`. -/
@[simp, grind =]
theorem epsZero_apply (t : ℝ) : epsZero t = if t ≤ 0 then 0 else 1 :=
  (rfl)

/-- For `t ≤ 0`, `epsZero t = 0`. -/
theorem epsZero_of_nonpos {t : ℝ} (ht : t ≤ 0) : epsZero t = 0 := by
  simp [ht]

/-- For `t > 0`, `epsZero t = 1`. -/
theorem epsZero_of_pos {t : ℝ} (ht : 0 < t) : epsZero t = 1 := by
  simp [not_le.mpr ht]

/-- The maximal element `epsZero` belongs to $D^+$. -/
theorem isPosDistFun_epsZero : IsPosDistFun epsZero := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, epsZero_of_nonpos le_rfl⟩
  · intro a b hab
    simp only [epsZero_apply]
    split_ifs <;> linarith
  · intro t
    by_cases ht : t ≤ 0
    · refine ContinuousWithinAt.congr (continuousWithinAt_const (b := (0 : ℝ))) ?_ ?_
      · intro s hs
        exact epsZero_of_nonpos (le_trans hs ht)
      · exact epsZero_of_nonpos ht
    · have ht_pos : 0 < t := lt_of_not_ge ht
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (continuousWithinAt_const (b := (1 : ℝ))) ?_ ?_
      · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht_pos] with s hs
        exact epsZero_of_pos hs
      · exact epsZero_of_pos ht_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (epsZero_of_nonpos ht).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (epsZero_of_pos ht).symm

/-- Every `φ` in $D^+$ is pointwise bounded above by `epsZero`. -/
theorem le_epsZero_of_isPosDistFun {φ : ℝ → ℝ} (hφ : IsPosDistFun φ) (t : ℝ) :
    φ t ≤ epsZero t := by
  by_cases ht : t ≤ 0
  · rw [hφ.eq_zero_of_nonpos ht, epsZero_of_nonpos ht]
  · rw [epsZero_of_pos (lt_of_not_ge ht)]
    exact hφ.le_one t

/-! ### Second-Order Linear Equation and Scaling Factor $\gamma$ -/

/-- A mapping `F : ℝ → X` solves the second-order linear functional equation
$F(x) = p \cdot F(x - 1) - q \cdot F(x - 2)$ for all $x \in \mathbb{R}$. -/
def IsSecondOrderLinearEq (p q : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    (F : ℝ → X) : Prop :=
  ∀ x : ℝ, F x = p • F (x - 1) - q • F (x - 2)

/-- Definitional unfolding of `IsSecondOrderLinearEq`. -/
theorem isSecondOrderLinearEq_def (p q : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    (F : ℝ → X) :
    IsSecondOrderLinearEq p q F = (∀ x : ℝ, F x = p • F (x - 1) - q • F (x - 2)) :=
  (rfl)

/-- Characterization of `IsSecondOrderLinearEq`. -/
@[simp, grind =]
theorem isSecondOrderLinearEq_iff (p q : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    {F : ℝ → X} :
    IsSecondOrderLinearEq p q F ↔ ∀ x : ℝ, F x = p • F (x - 1) - q • F (x - 2) :=
  (Iff.rfl)

/-- The stability scaling factor
$\gamma = \frac{|\alpha - \beta|(1 - |\alpha|)(1 - |\beta|)}{|\alpha| + |\beta| -
2|\alpha||\beta|}$. -/
noncomputable def gamma (α β : ℝ) : ℝ :=
  |α - β| * (1 - |α|) * (1 - |β|) / (|α| + |β| - 2 * |α| * |β|)

/-- Definitional unfolding of `gamma`. -/
theorem gamma_def (α β : ℝ) :
    gamma α β = |α - β| * (1 - |α|) * (1 - |β|) / (|α| + |β| - 2 * |α| * |β|) :=
  (rfl)

/-- Evaluation formula for `gamma`. -/
@[simp]
theorem gamma_apply (α β : ℝ) :
    gamma α β = |α - β| * (1 - |α|) * (1 - |β|) / (|α| + |β| - 2 * |α| * |β|) :=
  (rfl)

/-- Strict positivity of the denominator $|\alpha| + |\beta| - 2|\alpha||\beta|$ when
$0 < |\alpha| < 1$ and $0 < |\beta| < 1$. -/
theorem gamma_denom_pos {α β : ℝ} (hα0 : 0 < |α|) (hα1 : |α| < 1)
    (hβ0 : 0 < |β|) (hβ1 : |β| < 1) :
    0 < |α| + |β| - 2 * |α| * |β| := by
  have h1 : 0 < |α| * (1 - |β|) := mul_pos hα0 (sub_pos.mpr hβ1)
  have h2 : 0 < |β| * (1 - |α|) := mul_pos hβ0 (sub_pos.mpr hα1)
  linarith

/-- Strict positivity of `gamma α β` when $\alpha \neq \beta$ and $0 < |\alpha|, |\beta| < 1$. -/
theorem gamma_pos {α β : ℝ} (hαβ : α ≠ β) (hα0 : 0 < |α|) (hα1 : |α| < 1)
    (hβ0 : 0 < |β|) (hβ1 : |β| < 1) :
    0 < gamma α β := by
  rw [gamma_apply]
  have hnum : 0 < |α - β| * (1 - |α|) * (1 - |β|) :=
    mul_pos (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hαβ)) (sub_pos.mpr hα1)) (sub_pos.mpr hβ1)
  exact div_pos hnum (gamma_denom_pos hα0 hα1 hβ0 hβ1)

/-- Decomposition of the reciprocal scaling factor $(\gamma(\alpha, \beta))^{-1}$ into the sum
of the two branch radii. -/
theorem inv_gamma_eq {α β : ℝ} (hαβ : α ≠ β) (hα0 : 0 < |α|) (hα1 : |α| < 1)
    (hβ0 : 0 < |β|) (hβ1 : |β| < 1) (t : ℝ) :
    |α| * t / (|α - β| * (1 - |α|)) + |β| * t / (|α - β| * (1 - |β|)) =
      t / gamma α β := by
  have hden1 : |α - β| ≠ 0 := (abs_pos.mpr (sub_ne_zero.mpr hαβ)).ne'
  have hden2 : 1 - |α| ≠ 0 := (sub_pos.mpr hα1).ne'
  have hden3 : 1 - |β| ≠ 0 := (sub_pos.mpr hβ1).ne'
  have hden4 : |α| + |β| - 2 * |α| * |β| ≠ 0 := (gamma_denom_pos hα0 hα1 hβ0 hβ1).ne'
  rw [gamma_apply]
  field_simp [hden1, hden2, hden3, hden4]
  ring

/-- Vieta's relations for two distinct roots of $x^2 - px + q = 0$. -/
theorem vieta_of_roots {p q α β : ℝ} (hα : α ^ 2 - p * α + q = 0)
    (hβ : β ^ 2 - p * β + q = 0) (hαβ : α ≠ β) :
    α + β = p ∧ α * β = q := by
  have hsub : (α - β) * (α + β - p) = 0 := by linarith
  have hsum : α + β = p := by
    rcases mul_eq_zero.mp hsub with h | h
    · exact False.elim (hαβ (sub_eq_zero.mp h))
    · linarith
  have hprod : α * β = q := by
    subst hsum
    linarith
  exact ⟨hsum, hprod⟩

/-! ### Random-Normed Convergence, Cauchyness, and Completeness -/

/-- A sequence `u : ℕ → X` in a random normed space `(X, μ, T)` is RN-convergent to `ξ : X` if
for every `ε > 0` and `lam > 0`, eventually `1 - lam < μ (u n - ξ) ε`. -/
def IsRNConvergent {X : Type*} [Sub X] (μ : X → ℝ → ℝ) (u : ℕ → X) (ξ : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ lam : ℝ, 0 < lam → ∃ N : ℕ, ∀ n ≥ N, 1 - lam < μ (u n - ξ) ε

/-- Definitional unfolding of `IsRNConvergent`. -/
theorem isRNConvergent_def {X : Type*} [Sub X] (μ : X → ℝ → ℝ) (u : ℕ → X) (ξ : X) :
    IsRNConvergent μ u ξ =
      (∀ ε : ℝ, 0 < ε → ∀ lam : ℝ, 0 < lam → ∃ N : ℕ, ∀ n ≥ N, 1 - lam < μ (u n - ξ) ε) :=
  (rfl)

/-- Characterization of `IsRNConvergent`. -/
@[simp, grind =]
theorem isRNConvergent_iff {X : Type*} [Sub X] {μ : X → ℝ → ℝ} {u : ℕ → X} {ξ : X} :
    IsRNConvergent μ u ξ ↔
      ∀ ε : ℝ, 0 < ε → ∀ lam : ℝ, 0 < lam → ∃ N : ℕ, ∀ n ≥ N, 1 - lam < μ (u n - ξ) ε :=
  (Iff.rfl)

/-- A sequence `u : ℕ → X` is RN-Cauchy if for every `ε > 0` and `lam > 0`, there exists `N`
such that `1 - lam < μ (u n - u m) ε` whenever `N ≤ m ≤ n`. -/
def IsRNCauchy {X : Type*} [Sub X] (μ : X → ℝ → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ lam : ℝ, 0 < lam → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
    1 - lam < μ (u n - u m) ε

/-- Definitional unfolding of `IsRNCauchy`. -/
theorem isRNCauchy_def {X : Type*} [Sub X] (μ : X → ℝ → ℝ) (u : ℕ → X) :
    IsRNCauchy μ u =
      (∀ ε : ℝ, 0 < ε → ∀ lam : ℝ, 0 < lam → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
        1 - lam < μ (u n - u m) ε) :=
  (rfl)

/-- Characterization of `IsRNCauchy`. -/
@[simp, grind =]
theorem isRNCauchy_iff {X : Type*} [Sub X] {μ : X → ℝ → ℝ} {u : ℕ → X} :
    IsRNCauchy μ u ↔
      ∀ ε : ℝ, 0 < ε → ∀ lam : ℝ, 0 < lam → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
        1 - lam < μ (u n - u m) ε :=
  (Iff.rfl)

/-- An RN-space `(X, μ, T)` is complete if every RN-Cauchy sequence in `X` is RN-convergent
to some point in `X`. -/
def IsRNComplete {X : Type*} [Sub X] (μ : X → ℝ → ℝ) : Prop :=
  ∀ u : ℕ → X, IsRNCauchy μ u → ∃ ξ : X, IsRNConvergent μ u ξ

/-- Definitional unfolding of `IsRNComplete`. -/
theorem isRNComplete_def {X : Type*} [Sub X] (μ : X → ℝ → ℝ) :
    IsRNComplete μ = (∀ u : ℕ → X, IsRNCauchy μ u → ∃ ξ : X, IsRNConvergent μ u ξ) :=
  (rfl)

/-- Characterization of `IsRNComplete`. -/
@[simp, grind =]
theorem isRNComplete_iff {X : Type*} [Sub X] {μ : X → ℝ → ℝ} :
    IsRNComplete μ ↔ ∀ u : ℕ → X, IsRNCauchy μ u → ∃ ξ : X, IsRNConvergent μ u ξ :=
  (Iff.rfl)

section TopologyBridges

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ} {T : TNorm}

open PaperLib

/-- Equivalence between `IsRNConvergent` and convergence in `ProbabilisticNorm.pnsTopology`. -/
theorem isRNConvergent_iff_tendsto_pnsTopology (hμ : IsProbabilisticNorm μ T)
    {u : ℕ → X} {ξ : X} :
    IsRNConvergent μ u ξ ↔ Tendsto u atTop (@nhds X (pnsTopology μ) ξ) := by
  rw [tendsto_pnsTopology_iff hμ, isRNConvergent_iff]
  refine ⟨fun h t ht ↦ ?_, fun h ε hε lam hlam ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro lam hlam
    rcases h t ht lam hlam with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hμ.le_one (u n - ξ) t))]
    linarith [hN n hn]
  · rcases Metric.tendsto_atTop.mp (h ε hε) lam hlam with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hμ.le_one (u n - ξ) ε))]
      at hdist
    linarith

/-- Equivalence between `IsRNConvergent` and `ProbabilisticMetric.TauConvergesTo`. -/
theorem isRNConvergent_iff_tauConvergesTo (hμ : IsProbabilisticNorm μ T)
    {u : ℕ → X} {ξ : X} :
    IsRNConvergent μ u ξ ↔ ProbabilisticMetric.TauConvergesTo (fun a b t ↦ μ (a - b) t) u ξ := by
  rw [isRNConvergent_iff, ProbabilisticMetric.tauConvergesTo_iff]
  refine ⟨fun h ε hε ↦ h ε hε ε hε, fun h ε hε lam hlam ↦ ?_⟩
  rcases h (min ε lam) (lt_min hε hlam) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : 1 - lam ≤ 1 - min ε lam := by linarith [min_le_right ε lam]
  have h2 : μ (u n - ξ) (min ε lam) ≤ μ (u n - ξ) ε :=
    hμ.monotone (u n - ξ) (min_le_left ε lam)
  exact h1.trans_lt ((hN n hn).trans_le h2)

/-- Equivalence between `IsRNCauchy` and `ProbabilisticMetric.IsCauchySeq`. -/
theorem isRNCauchy_iff_isCauchySeq (hμ : IsProbabilisticNorm μ T) {u : ℕ → X} :
    IsRNCauchy μ u ↔ ProbabilisticMetric.IsCauchySeq (fun a b t ↦ μ (a - b) t) u := by
  rw [isRNCauchy_iff, ProbabilisticMetric.isCauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε lam hlam ↦ ?_⟩
  · rcases h ε hε ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [hμ.sub_comm]
      exact hN m n hm hmn
    · exact hN n m hn hnm
  · rcases h (min ε lam) (lt_min hε hlam) with ⟨N, hN⟩
    refine ⟨N, fun m n hm hmn ↦ ?_⟩
    have h1 : 1 - lam ≤ 1 - min ε lam := by linarith [min_le_right ε lam]
    have h2 : μ (u n - u m) (min ε lam) ≤ μ (u n - u m) ε :=
      hμ.monotone (u n - u m) (min_le_left ε lam)
    exact h1.trans_lt ((hN n (hm.trans hmn) m hm).trans_le h2)

/-- Equivalence between `IsRNComplete` and `ProbabilisticMetric.IsComplete`. -/
theorem isRNComplete_iff_isComplete (hμ : IsProbabilisticNorm μ T) :
    IsRNComplete μ ↔ ProbabilisticMetric.IsComplete (fun a b t ↦ μ (a - b) t) := by
  rw [isRNComplete_iff, ProbabilisticMetric.isComplete_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · rcases h u ((isRNCauchy_iff_isCauchySeq hμ).mpr hu) with ⟨ξ, hξ⟩
    exact ⟨ξ, (isRNConvergent_iff_tauConvergesTo hμ).mp hξ⟩
  · rcases h u ((isRNCauchy_iff_isCauchySeq hμ).mp hu) with ⟨ξ, hξ⟩
    exact ⟨ξ, (isRNConvergent_iff_tauConvergesTo hμ).mpr hξ⟩

/-- Uniqueness of RN-limits via the Hausdorff property of `ProbabilisticNorm.pnsTopology`. -/
theorem isRNConvergent_unique (hμ : IsProbabilisticNorm μ T) {u : ℕ → X} {ξ₁ ξ₂ : X}
    (h₁ : IsRNConvergent μ u ξ₁) (h₂ : IsRNConvergent μ u ξ₂) : ξ₁ = ξ₂ := by
  let _ : TopologicalSpace X := pnsTopology μ
  have _ : T2Space X := t2Space_pnsTopology hμ
  exact tendsto_nhds_unique ((isRNConvergent_iff_tendsto_pnsTopology hμ).mp h₁)
    ((isRNConvergent_iff_tendsto_pnsTopology hμ).mp h₂)

/-- Scalar-shift compatibility for limits: if `u n → G` and `u (n + 1) = r • v n` with `v n → H`,
then `G = r • H`. -/
theorem limit_eq_smul_of_shift (hμ : IsProbabilisticNorm μ T) {u v : ℕ → X} {G H : X}
    (r : ℝ) (hu : IsRNConvergent μ u G) (hv : IsRNConvergent μ v H)
    (hshift : ∀ n : ℕ, u (n + 1) = r • v n) : G = r • H := by
  let _ : TopologicalSpace X := pnsTopology μ
  have _ : T2Space X := t2Space_pnsTopology hμ
  have _ : ContinuousSMul ℝ X := continuousSMul_pnsTopology hμ
  have hu' : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 G) :=
    ((isRNConvergent_iff_tendsto_pnsTopology hμ).mp hu).comp (tendsto_add_atTop_nat 1)
  have hv' : Tendsto (fun n ↦ r • v n) atTop (𝓝 (r • H)) :=
    ((isRNConvergent_iff_tendsto_pnsTopology hμ).mp hv).const_smul r
  have hfun : (fun n ↦ u (n + 1)) = (fun n ↦ r • v n) := funext hshift
  rw [hfun] at hu'
  exact tendsto_nhds_unique hu' hv'

/-- Evaluation of `μ (u n - ξ) t → 1` from RN-convergence. -/
theorem isRNConvergent_tendsto_one (hμ : IsProbabilisticNorm μ T) {u : ℕ → X} {ξ : X}
    (hu : IsRNConvergent μ u ξ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n ↦ μ (u n - ξ) t) atTop (𝓝 1) :=
  (tendsto_pnsTopology_iff hμ).mp ((isRNConvergent_iff_tendsto_pnsTopology hμ).mp hu) t ht

end TopologyBridges

/-! ### Shifted Normal Distribution Family $\varphi_x$ -/

/-- The shifted standard normal distribution function $\varphi_x \in D^+$, defined as $0$ for
$t \le 0$ and $\Phi(t - x) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^{t-x} e^{-u^2/2}\,du$ for
$t > 0$. -/
noncomputable def normalShiftDist (x t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else cdf (gaussianReal 0 1) (t - x)

/-- Definitional unfolding of `normalShiftDist`. -/
theorem normalShiftDist_def (x t : ℝ) :
    normalShiftDist x t = if t ≤ 0 then 0 else cdf (gaussianReal 0 1) (t - x) :=
  (rfl)

/-- Evaluation formula for `normalShiftDist`. -/
@[simp, grind =]
theorem normalShiftDist_apply (x t : ℝ) :
    normalShiftDist x t = if t ≤ 0 then 0 else cdf (gaussianReal 0 1) (t - x) :=
  (rfl)

/-- For `t ≤ 0`, `normalShiftDist x t = 0`. -/
theorem normalShiftDist_of_nonpos (x : ℝ) {t : ℝ} (ht : t ≤ 0) : normalShiftDist x t = 0 := by
  simp [ht]

/-- For `0 < t`, `normalShiftDist x t = cdf (gaussianReal 0 1) (t - x)`. -/
theorem normalShiftDist_of_pos (x : ℝ) {t : ℝ} (ht : 0 < t) :
    normalShiftDist x t = cdf (gaussianReal 0 1) (t - x) := by
  simp [not_le.mpr ht]

/-- Explicit Gaussian integral formula for `cdf (gaussianReal 0 1) z`. -/
theorem cdf_gaussianReal_zero_one_eq_integral (z : ℝ) :
    cdf (gaussianReal 0 1) z =
      (√(2 * π))⁻¹ * ∫ u in Set.Iic z, rexp (-(u ^ 2 / 2)) := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun u ↦ gaussianPDFReal_nonneg 0 1 u)]
  have hdens : (fun u : ℝ ↦ gaussianPDFReal 0 1 u) =
      fun u : ℝ ↦ (√(2 * π))⁻¹ * rexp (-(u ^ 2 / 2)) :=
    funext TauCeti.Probability.gaussianPDFReal_zero_one
  rw [setIntegral_congr_fun measurableSet_Iic (fun u _ ↦ congrFun hdens u), integral_const_mul]

/-- Change-of-variables identity for the shifted standard normal distribution integral:
$\frac{1}{\sqrt{2\pi}} \int_{-\infty}^{t-x} e^{-u^2/2}\,du =
\frac{1}{\sqrt{2\pi}} \int_{-\infty}^t \exp\bigl(-(u - x)^2 / 2\bigr)\,du$. -/
theorem cdf_gaussianReal_sub_eq_integral_shift (x t : ℝ) :
    (√(2 * π))⁻¹ * ∫ u in Set.Iic (t - x), rexp (-(u ^ 2 / 2)) =
      (√(2 * π))⁻¹ * ∫ u in Set.Iic t, rexp (-((u - x) ^ 2 / 2)) := by
  rw [← cdf_gaussianReal_zero_one_eq_integral (t - x)]
  have h1 : cdf (gaussianReal 0 1) (t - x) = cdf (gaussianReal x 1) t := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one x one_ne_zero t]
    simp
  rw [h1, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral x one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun u ↦ gaussianPDFReal_nonneg x 1 u)]
  have hdens : ∀ u : ℝ, gaussianPDFReal x 1 u = (√(2 * π))⁻¹ * rexp (-((u - x) ^ 2 / 2)) := by
    intro u
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one]
    rw [show -(u - x) ^ 2 / 2 = -((u - x) ^ 2 / 2) by ring]
  rw [setIntegral_congr_fun measurableSet_Iic (fun u _ ↦ hdens u), integral_const_mul]

/-- For `t > 0`, `normalShiftDist x t` equals the shifted Gaussian integral
$\frac{1}{\sqrt{2\pi}} \int_{-\infty}^{t-x} e^{-u^2/2}\,du$. -/
theorem normalShiftDist_eq_integral {x t : ℝ} (ht : 0 < t) :
    normalShiftDist x t =
      (√(2 * π))⁻¹ * ∫ u in Set.Iic (t - x), rexp (-(u ^ 2 / 2)) := by
  rw [normalShiftDist_of_pos x ht, cdf_gaussianReal_zero_one_eq_integral]

/-- For every `x : ℝ`, `normalShiftDist x` lies in $D^+$. -/
theorem isPosDistFun_normalShiftDist (x : ℝ) : IsPosDistFun (normalShiftDist x) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, normalShiftDist_of_nonpos x le_rfl⟩
  · intro a b hab
    simp only [normalShiftDist_apply]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (b - x)).le
    · linarith
    · exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
        (sub_le_sub_right hab x)
  · intro t
    by_cases ht : t ≤ 0
    · refine ContinuousWithinAt.congr (continuousWithinAt_const (b := (0 : ℝ))) ?_ ?_
      · intro s hs
        exact normalShiftDist_of_nonpos x (le_trans hs ht)
      · exact normalShiftDist_of_nonpos x ht
    · have ht_pos : 0 < t := lt_of_not_ge ht
      have hderiv := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (t - x)
      have hsub : HasDerivAt (fun s : ℝ ↦ s - x) 1 t := (hasDerivAt_id t).sub_const x
      have hcont : ContinuousAt (fun s : ℝ ↦ cdf (gaussianReal 0 1) (s - x)) t :=
        (hderiv.comp t hsub).continuousAt
      refine (hcont.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht_pos] with s hs
        exact normalShiftDist_of_pos x hs
      · exact normalShiftDist_of_pos x ht_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (normalShiftDist_of_nonpos x ht).symm
  · have hlim : Tendsto (fun t : ℝ ↦ cdf (gaussianReal 0 1) (t - x)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun t : ℝ ↦ t - x) atTop atTop :=
        by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-x) tendsto_id
      exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp hsub
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (normalShiftDist_of_pos x ht).symm

/-- Asymptotic limit $\lim_{x \to -\infty} \varphi_x(t) = 1$ for every `t > 0`. -/
theorem tendsto_normalShiftDist_atBot {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ normalShiftDist x t) atBot (𝓝 1) := by
  have hsub : Tendsto (fun x : ℝ ↦ t - x) atBot atTop := by
    have hneg : Tendsto (fun x : ℝ ↦ -x) atBot atTop := tendsto_neg_atBot_atTop
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop hneg
  have hlim : Tendsto (fun x : ℝ ↦ cdf (gaussianReal 0 1) (t - x)) atBot (𝓝 1) :=
    (tendsto_cdf_atTop (gaussianReal 0 1)).comp hsub
  exact hlim.congr fun x ↦ (normalShiftDist_of_pos x ht).symm

/-- Shift monotonicity $\varphi_{x+1} \le \varphi_x$ for all `x, t : ℝ`. -/
theorem antitone_normalShiftDist (x t : ℝ) :
    normalShiftDist (x + 1) t ≤ normalShiftDist x t := by
  by_cases ht : t ≤ 0
  · rw [normalShiftDist_of_nonpos (x + 1) ht, normalShiftDist_of_nonpos x ht]
  · have ht_pos : 0 < t := lt_of_not_ge ht
    rw [normalShiftDist_of_pos (x + 1) ht_pos, normalShiftDist_of_pos x ht_pos]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone (by linarith)

end Papers.arxiv_1911_06035

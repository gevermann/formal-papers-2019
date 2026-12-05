module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, "On the Nonlinear Impulsive
Volterra-Fredholm Integrodifferential Equations", arXiv:1908.09545 (staged 2019-08-26 source),
https://arxiv.org/abs/1908.09545. Original paper copyright (c) 2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, formalized, and repaired where noted in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1908_09545.DuhamelContinuity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Mild Solutions and Picard Integral Operator for Impulsive VFIIDEs

Formalization of Definition 3.1 and the Picard operator setup from Section 3 of
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, *On the Nonlinear Impulsive
Volterra–Fredholm Integrodifferential Equations* (`main.tex`,
lines 180–220):

- `vfiideForcing` (`_def`, `_apply`, `_congr_Icc`, `isImpulsiveContOn_vfiideForcing`,
  `integrableOn_vfiideForcing`): the Volterra–Fredholm nonlinear forcing term.
- `vfiideEval` (`_def`, `_zero`, `_congr_Icc`): the mild-solution right-hand side evaluation map.
- `IsVFIIDEMildSolution` (`_def`, `_iff`, `.isImpulsiveContOn`, `.apply_zero`, `.eq_eval`,
  `.congr`, `.toImpulsivePC`, `.toImpulsivePB`): mild solution predicate on `[0, b]`.
- `vfiideOp` (`_apply`, `_apply_of_mem`, `_zero`, `_mem_impulsiveInitialSlice`,
  `_mapsTo_impulsiveInitialSlice`, `isVFIIDEMildSolution_iff_vfiideOp_eq`): the Banach-space
  Picard operator on `ImpulsivePB b τ γ X` and its restriction to `impulsiveInitialSlice b τ γ w₀`.

## Main declarations

- `Papers.arxiv_1908_09545.vfiideForcing`, `vfiideForcing_def`, `vfiideForcing_apply`,
  `vfiideForcing_congr_Icc`, `isImpulsiveContOn_vfiideForcing`, `integrableOn_vfiideForcing`
- `Papers.arxiv_1908_09545.vfiideEval`, `vfiideEval_def`, `vfiideEval_zero`,
  `vfiideEval_congr_Icc`
- `Papers.arxiv_1908_09545.IsVFIIDEMildSolution`, `isVFIIDEMildSolution_def`,
  `isVFIIDEMildSolution_iff`, `IsVFIIDEMildSolution.isImpulsiveContOn`,
  `IsVFIIDEMildSolution.apply_zero`, `IsVFIIDEMildSolution.eq_eval`,
  `IsVFIIDEMildSolution.congr`, `IsVFIIDEMildSolution.toImpulsivePC`,
  `IsVFIIDEMildSolution.toImpulsivePB`
- `Papers.arxiv_1908_09545.vfiideOp`, `vfiideOp_apply`, `vfiideOp_apply_of_mem`,
  `vfiideOp_zero`, `vfiideOp_mem_impulsiveInitialSlice`,
  `vfiideOp_mapsTo_impulsiveInitialSlice`, `isVFIIDEMildSolution_iff_vfiideOp_eq`

## Source correspondence

-  (Section 3, mild solution definition and Picard operator `\mathcal{R}`):
  `vfiideForcing`, `vfiideEval`, `IsVFIIDEMildSolution`, and `vfiideOp`.

## Formalization Notes

In `main.tex` (Section 3, lines 180–316):
- The set `\Theta` of functions with fixed initial value `w(0) = w₀` is an affine slice of
  `ImpulsivePB`, not a linear Banach space when `w₀ ≠ 0`. We define `vfiideOp` on all of
  `ImpulsivePB b τ γ X` and prove it restricts to an `IsPicardOperator` on the closed nonempty
  complete slice `impulsiveInitialSlice b τ γ w₀`.
- The hypotheses `(H1)–(H3)` require strict positivity of Lipschitz constants (`> 0`), whereas
  nonnegativity (`≥ 0`) suffices throughout.
- In the proof of  (line 252), the semigroup bound is written as global
  `‖T(τ)‖ ≤ M` for all `τ ≥ 0`, whereas Theorem  only yields exponential growth;
  all semigroup arguments in `vfiideEval` on `[0, b]` lie in `[0, b]`, so a uniform bound on
  `Set.Icc 0 b` (as supplied by `stronglyContinuousSemigroup_exists_norm_realOperator_le_on_Icc`
  or `StronglyContinuousSemigroup.HasGrowthBound`) suffices. Line 261 also writes a duplicate
  `L_{I_k}` factor that is corrected in line 263.
-/

public section

namespace Papers.arxiv_1908_09545

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

/-! ### 1. Mild solutions and the Picard integral operator -/

section MildSolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Volterra–Fredholm nonlinear forcing term
`σ ↦ G σ (w σ) (∫ ς in 0..σ, F₁ σ ς (w ς)) (∫ ς in 0..b, F₂ σ ς (w ς))`. -/
@[expose] def vfiideForcing (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (b : ℝ) (w : ℝ → X)
    (σ : ℝ) : X :=
  G σ (w σ) (∫ ς in (0 : ℝ)..σ, F₁ σ ς (w ς)) (∫ ς in (0 : ℝ)..b, F₂ σ ς (w ς))

/-- Definitional equality for `vfiideForcing`. -/
theorem vfiideForcing_def (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (b : ℝ)
    (w : ℝ → X) :
    vfiideForcing G F₁ F₂ b w =
      fun σ ↦ G σ (w σ) (∫ ς in (0 : ℝ)..σ, F₁ σ ς (w ς))
        (∫ ς in (0 : ℝ)..b, F₂ σ ς (w ς)) :=
  rfl

@[simp]
theorem vfiideForcing_apply (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (b : ℝ)
    (w : ℝ → X) (σ : ℝ) :
    vfiideForcing G F₁ F₂ b w σ =
      G σ (w σ) (∫ ς in (0 : ℝ)..σ, F₁ σ ς (w ς)) (∫ ς in (0 : ℝ)..b, F₂ σ ς (w ς)) :=
  rfl

/-- Agreement of two functions on `[0, b]` implies equality of `vfiideForcing` at every
`σ ∈ [0, b]`. -/
theorem vfiideForcing_congr_Icc (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) {b σ : ℝ}
    {w₁ w₂ : ℝ → X} (hσ : σ ∈ Set.Icc 0 b) (hw : Set.EqOn w₁ w₂ (Set.Icc 0 b)) :
    vfiideForcing G F₁ F₂ b w₁ σ = vfiideForcing G F₁ F₂ b w₂ σ := by
  have hb : 0 ≤ b := hσ.1.trans hσ.2
  have hw_σ : w₁ σ = w₂ σ := hw hσ
  have hI₁ : (∫ ς in (0 : ℝ)..σ, F₁ σ ς (w₁ ς)) = ∫ ς in (0 : ℝ)..σ, F₁ σ ς (w₂ ς) := by
    refine intervalIntegral.integral_congr fun ς hς ↦ ?_
    rw [Set.uIcc_of_le hσ.1] at hς
    rw [hw (Set.Icc_subset_Icc_right hσ.2 hς)]
  have hI₂ : (∫ ς in (0 : ℝ)..b, F₂ σ ς (w₁ ς)) = ∫ ς in (0 : ℝ)..b, F₂ σ ς (w₂ ς) := by
    refine intervalIntegral.integral_congr fun ς hς ↦ ?_
    rw [Set.uIcc_of_le hb] at hς
    rw [hw hς]
  simp only [vfiideForcing_apply, hw_σ, hI₁, hI₂]

/-- The forcing term `vfiideForcing G F₁ F₂ b w` of an `ImpulsivePC` function is impulsive
piecewise continuous on `[0, b]`. -/
theorem isImpulsiveContOn_vfiideForcing {b : ℝ} {n : ℕ} {τ : Fin n → ℝ}
    {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X}
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (w : ImpulsivePC b τ X) :
    IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) (vfiideForcing G F₁ F₂ b w) := by
  have hu₁ : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ)
      (fun σ ↦ ∫ ς in (0 : ℝ)..σ, F₁ σ ς (w ς)) :=
    IsImpulsiveContOn.of_continuousOn (continuousOn_volterra_inner_integral hF₁ w)
  have hu₂ : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ)
      (fun σ ↦ ∫ ς in (0 : ℝ)..b, F₂ σ ς (w ς)) :=
    IsImpulsiveContOn.of_continuousOn (continuousOn_fredholm_inner_integral hF₂ w)
  have hid : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) (id : ℝ → ℝ) :=
    IsImpulsiveContOn.of_continuousOn continuousOn_id
  have htuple : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ)
      (fun σ ↦ (σ, w σ, ∫ ς in (0 : ℝ)..σ, F₁ σ ς (w ς),
        ∫ ς in (0 : ℝ)..b, F₂ σ ς (w ς))) :=
    hid.prodMk (w.isImpulsiveContOn.prodMk (hu₁.prodMk hu₂))
  simpa only [vfiideForcing_def] using
    htuple.comp_continuousOn hG (isClosed_Icc.prod isClosed_univ) fun σ hσ ↦ ⟨hσ, trivial⟩

/-- The forcing term `vfiideForcing G F₁ F₂ b w` of an `ImpulsivePC` function is Bochner
integrable on `[0, b]`. -/
theorem integrableOn_vfiideForcing {b : ℝ} {n : ℕ} {τ : Fin n → ℝ}
    {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X}
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (w : ImpulsivePC b τ X) :
    IntegrableOn (vfiideForcing G F₁ F₂ b w) (Set.Icc 0 b) :=
  (isImpulsiveContOn_vfiideForcing hG hF₁ hF₂ w).integrableOn_Icc
    ((Set.countable_range τ).mono Set.inter_subset_left)

/-- The mild-solution right-hand side evaluation map for the impulsive Volterra–Fredholm
integrodifferential equation at time `t`. -/
@[expose] def vfiideEval (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀ : X)
    (w : ℝ → X) (t : ℝ) : X :=
  S.realOperator t w₀ +
    (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b w σ)) +
    ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I k (w (τ k)))

/-- Definitional unfolding of `vfiideEval`. -/
theorem vfiideEval_def (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀ : X)
    (w : ℝ → X) (t : ℝ) :
    vfiideEval S b τ G F₁ F₂ I w₀ w t =
      S.realOperator t w₀ +
        (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b w σ)) +
        ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I k (w (τ k))) :=
  rfl

/-- At `t = 0`, `vfiideEval` evaluates to the initial value `w₀` whenever all impulse times are
strictly positive. -/
theorem vfiideEval_zero (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} {τ : Fin n → ℝ}
    (hτ : ∀ k : Fin n, 0 < τ k) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X)
    (I : Fin n → X → X) (w₀ : X) (w : ℝ → X) :
    vfiideEval S b τ G F₁ F₂ I w₀ w 0 = w₀ := by
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ τ k < 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k _ ↦ not_lt.mpr (hτ k).le
  simp [vfiideEval_def, hfilt]

/-- Agreement of two functions on `[0, b]` implies equality of `vfiideEval` at every
`t ∈ [0, b]` whenever all impulse times are nonnegative. -/
theorem vfiideEval_congr_Icc (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ}
    {τ : Fin n → ℝ} (hτ : ∀ k : Fin n, 0 ≤ τ k) (G : ℝ → X → X → X → X)
    (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀ : X) {w₁ w₂ : ℝ → X} {t : ℝ}
    (ht : t ∈ Set.Icc 0 b) (hw : Set.EqOn w₁ w₂ (Set.Icc 0 b)) :
    vfiideEval S b τ G F₁ F₂ I w₀ w₁ t = vfiideEval S b τ G F₁ F₂ I w₀ w₂ t := by
  rw [vfiideEval_def, vfiideEval_def]
  have hint : (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b w₁ σ)) =
      ∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b w₂ σ) := by
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hσ
    rw [vfiideForcing_congr_Icc G F₁ F₂ (Set.Icc_subset_Icc_right ht.2 hσ) hw]
  have hsum : (∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I k (w₁ (τ k)))) =
      ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I k (w₂ (τ k))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkt : τ k < t := (Finset.mem_filter.mp hk).2
    rw [hw ⟨hτ k, hkt.le.trans ht.2⟩]
  rw [hint, hsum]

/-- A function `w : ℝ → X` is a *mild solution* of the impulsive Volterra–Fredholm
integrodifferential equation on `[0, b]` if it is impulsive piecewise continuous on `[0, b]` with
impulse set `Set.range τ`, satisfies `w 0 = w₀`, and satisfies `w t = vfiideEval ... w t` for all
`t ∈ [0, b]`. -/
def IsVFIIDEMildSolution (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀ : X)
    (w : ℝ → X) : Prop :=
  IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) w ∧ w 0 = w₀ ∧
    ∀ t ∈ Set.Icc 0 b, w t = vfiideEval S b τ G F₁ F₂ I w₀ w t

/-- Definitional unfolding of `IsVFIIDEMildSolution`. -/
theorem isVFIIDEMildSolution_def (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ}
    (τ : Fin n → ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X)
    (w₀ : X) (w : ℝ → X) :
    IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w ↔
      IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) w ∧ w 0 = w₀ ∧
        ∀ t ∈ Set.Icc 0 b, w t = vfiideEval S b τ G F₁ F₂ I w₀ w t :=
  Iff.rfl

@[simp, grind =]
theorem isVFIIDEMildSolution_iff (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ}
    (τ : Fin n → ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X)
    (w₀ : X) (w : ℝ → X) :
    IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w ↔
      IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) w ∧ w 0 = w₀ ∧
        ∀ t ∈ Set.Icc 0 b, w t = vfiideEval S b τ G F₁ F₂ I w₀ w t :=
  Iff.rfl

namespace IsVFIIDEMildSolution

/-- Impulsive piecewise continuity on `[0, b]` of a mild solution. -/
theorem isImpulsiveContOn {S : StronglyContinuousSemigroup X} {b : ℝ} {n : ℕ}
    {τ : Fin n → ℝ} {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X} {I : Fin n → X → X}
    {w₀ : X} {w : ℝ → X} (hw : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w) :
    IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) w :=
  hw.1

/-- Initial condition `w 0 = w₀` of a mild solution. -/
theorem apply_zero {S : StronglyContinuousSemigroup X} {b : ℝ} {n : ℕ} {τ : Fin n → ℝ}
    {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X} {I : Fin n → X → X} {w₀ : X}
    {w : ℝ → X} (hw : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w) : w 0 = w₀ :=
  hw.2.1

/-- Integral-equation identity `w t = vfiideEval ... w t` on `[0, b]`. -/
theorem eq_eval {S : StronglyContinuousSemigroup X} {b : ℝ} {n : ℕ} {τ : Fin n → ℝ}
    {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X} {I : Fin n → X → X} {w₀ : X}
    {w : ℝ → X} (hw : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w) {t : ℝ}
    (ht : t ∈ Set.Icc 0 b) :
    w t = vfiideEval S b τ G F₁ F₂ I w₀ w t :=
  hw.2.2 t ht

/-- Congruence on `[0, b]` preserves `IsVFIIDEMildSolution` whenever `0 ≤ b` and all impulse
times are nonnegative. -/
theorem congr {S : StronglyContinuousSemigroup X} {b : ℝ} {n : ℕ} {τ : Fin n → ℝ}
    {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X} {I : Fin n → X → X} {w₀ : X}
    {v w : ℝ → X} (hw : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w) (hb : 0 ≤ b)
    (hτ : ∀ k : Fin n, 0 ≤ τ k) (hvw : Set.EqOn v w (Set.Icc 0 b)) :
    IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ v := by
  refine ⟨hw.isImpulsiveContOn.congr hvw, ?_, fun t ht ↦ ?_⟩
  · exact (hvw ⟨le_rfl, hb⟩).trans hw.apply_zero
  · rw [hvw ht, hw.eq_eval ht, vfiideEval_congr_Icc S b hτ G F₁ F₂ I w₀ ht hvw.symm]

/-- Truncate a mild solution to `ImpulsivePC b τ X` by setting values outside `[0, b]` to `0`. -/
@[expose] def toImpulsivePC {S : StronglyContinuousSemigroup X} {b : ℝ} {n : ℕ} {τ : Fin n → ℝ}
    {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X} {I : Fin n → X → X} {w₀ : X}
    {w : ℝ → X} (hw : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w) :
    ImpulsivePC b τ X where
  toFun := fun t ↦ if t ∈ Set.Icc 0 b then w t else 0
  isImpulsiveContOn' := hw.isImpulsiveContOn.congr fun _ ht ↦ ite_eq_left ht
  eq_zero_of_notMem' := fun _ ht ↦ ite_eq_right ht

@[simp]
theorem toImpulsivePC_apply {S : StronglyContinuousSemigroup X} {b : ℝ} {n : ℕ}
    {τ : Fin n → ℝ} {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X} {I : Fin n → X → X}
    {w₀ : X} {w : ℝ → X} (hw : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w) (t : ℝ) :
    hw.toImpulsivePC t = if t ∈ Set.Icc 0 b then w t else 0 :=
  rfl

/-- Agreement of `hw.toImpulsivePC` with `w` on `[0, b]`. -/
theorem toImpulsivePC_eqOn {S : StronglyContinuousSemigroup X} {b : ℝ} {n : ℕ}
    {τ : Fin n → ℝ} {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X} {I : Fin n → X → X}
    {w₀ : X} {w : ℝ → X} (hw : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w) :
    Set.EqOn hw.toImpulsivePC w (Set.Icc 0 b) :=
  fun _ ht ↦ ite_eq_left ht

/-- Truncate a mild solution to `ImpulsivePB b τ γ X` by setting values outside `[0, b]` to `0`. -/
@[expose] def toImpulsivePB {S : StronglyContinuousSemigroup X} {b : ℝ} {n : ℕ} {τ : Fin n → ℝ}
    {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X} {I : Fin n → X → X} {w₀ : X}
    {w : ℝ → X} (γ : ℝ) (hw : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w) :
    ImpulsivePB b τ γ X :=
  ⟨hw.toImpulsivePC⟩

@[simp]
theorem toImpulsivePB_apply {S : StronglyContinuousSemigroup X} {b : ℝ} {n : ℕ}
    {τ : Fin n → ℝ} {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X} {I : Fin n → X → X}
    {w₀ : X} {w : ℝ → X} (γ : ℝ) (hw : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w)
    (t : ℝ) :
    hw.toImpulsivePB γ t = if t ∈ Set.Icc 0 b then w t else 0 :=
  rfl

/-- Agreement of `hw.toImpulsivePB γ` with `w` on `[0, b]`. -/
theorem toImpulsivePB_eqOn {S : StronglyContinuousSemigroup X} {b : ℝ} {n : ℕ}
    {τ : Fin n → ℝ} {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X} {I : Fin n → X → X}
    {w₀ : X} {w : ℝ → X} (γ : ℝ) (hw : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w) :
    Set.EqOn (hw.toImpulsivePB γ) w (Set.Icc 0 b) :=
  fun _ ht ↦ ite_eq_left ht

/-- The `ImpulsivePB` truncation of a mild solution remains a mild solution when `0 ≤ b` and
all impulse times are nonnegative. -/
theorem isVFIIDEMildSolution_toImpulsivePB {S : StronglyContinuousSemigroup X} {b : ℝ} {n : ℕ}
    {τ : Fin n → ℝ} {G : ℝ → X → X → X → X} {F₁ F₂ : ℝ → ℝ → X → X} {I : Fin n → X → X}
    {w₀ : X} {w : ℝ → X} (γ : ℝ) (hw : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w)
    (hb : 0 ≤ b) (hτ : ∀ k : Fin n, 0 ≤ τ k) :
    IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ (hw.toImpulsivePB γ) :=
  hw.congr hb hτ (hw.toImpulsivePB_eqOn γ)

end IsVFIIDEMildSolution

section PicardOperator

variable [CompleteSpace X]

/-- The Picard integral operator `vfiideOp` on `ImpulsivePB b τ γ X`, defined by evaluating
`vfiideEval` on `[0, b]` and extending by `0` outside `[0, b]`. -/
@[expose] def vfiideOp (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (γ : ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀ : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (w : ImpulsivePB b τ γ X) : ImpulsivePB b τ γ X where
  toPC :=
    { toFun := fun t ↦ if t ∈ Set.Icc 0 b then vfiideEval S b τ G F₁ F₂ I w₀ w t else 0
      isImpulsiveContOn' := by
        have h1 : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ)
            (fun t ↦ S.realOperator t w₀) :=
          IsImpulsiveContOn.of_continuousOn (S.continuous_realOperator_apply w₀).continuousOn
        have h2 : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ)
            (fun t ↦ ∫ σ in (0 : ℝ)..t,
              S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b w σ)) :=
          IsImpulsiveContOn.of_continuousOn
            (stronglyContinuousSemigroup_continuousOn_duhamelIntegral_Icc S
              (integrableOn_vfiideForcing hG hF₁ hF₂ w.toPC))
        have h3 : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ)
            (fun t ↦ ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I k (w (τ k)))) :=
          stronglyContinuousSemigroup_isImpulsiveContOn_impulsiveSum S b τ
            fun k ↦ I k (w (τ k))
        exact ((h1.add h2).add h3).congr fun _ ht ↦ ite_eq_left ht
      eq_zero_of_notMem' := fun _ ht ↦ ite_eq_right ht }

@[simp]
theorem vfiideOp_apply (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (γ : ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀ : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (w : ImpulsivePB b τ γ X) (t : ℝ) :
    vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ w t =
      if t ∈ Set.Icc 0 b then vfiideEval S b τ G F₁ F₂ I w₀ w t else 0 :=
  rfl

/-- Evaluation of `vfiideOp` at a point `t ∈ [0, b]`. -/
theorem vfiideOp_apply_of_mem (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ}
    (τ : Fin n → ℝ) (γ : ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X)
    (I : Fin n → X → X) (w₀ : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (w : ImpulsivePB b τ γ X) {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ w t =
      vfiideEval S b τ G F₁ F₂ I w₀ w t :=
  ite_eq_left ht

/-- For `0 ≤ b` and strictly positive impulse times, `vfiideOp ... w 0 = w₀`. -/
theorem vfiideOp_zero (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (γ : ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀ : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hb : 0 ≤ b) (hτ : ∀ k : Fin n, 0 < τ k) (w : ImpulsivePB b τ γ X) :
    vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ w 0 = w₀ := by
  rw [vfiideOp_apply_of_mem _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨le_rfl, hb⟩]
  exact vfiideEval_zero S b hτ G F₁ F₂ I w₀ w

/-- The image of every `w : ImpulsivePB b τ γ X` under `vfiideOp` lies in the initial-value
slice `impulsiveInitialSlice b τ γ w₀` when `0 ≤ b` and all impulse times are positive. -/
theorem vfiideOp_mem_impulsiveInitialSlice (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ}
    (τ : Fin n → ℝ) (γ : ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X)
    (I : Fin n → X → X) (w₀ : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hb : 0 ≤ b) (hτ : ∀ k : Fin n, 0 < τ k) (w : ImpulsivePB b τ γ X) :
    vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ w ∈ impulsiveInitialSlice b τ γ w₀ :=
  vfiideOp_zero S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ w

/-- Invariance of the closed initial-value slice `impulsiveInitialSlice b τ γ w₀` under
`vfiideOp`. -/
theorem vfiideOp_mapsTo_impulsiveInitialSlice (S : StronglyContinuousSemigroup X) (b : ℝ)
    {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X)
    (I : Fin n → X → X) (w₀ : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hb : 0 ≤ b) (hτ : ∀ k : Fin n, 0 < τ k) :
    Set.MapsTo (vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂)
      (impulsiveInitialSlice b τ γ w₀)
      (impulsiveInitialSlice b τ γ w₀) :=
  fun w _ ↦ vfiideOp_mem_impulsiveInitialSlice S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ w

/-- An element `w : ImpulsivePB b τ γ X` is a mild solution on `[0, b]` if and only if it is
a fixed point of `vfiideOp`. -/
theorem isVFIIDEMildSolution_iff_vfiideOp_eq (S : StronglyContinuousSemigroup X) (b : ℝ)
    {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X)
    (I : Fin n → X → X) (w₀ : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hb : 0 ≤ b) (hτ : ∀ k : Fin n, 0 < τ k) (w : ImpulsivePB b τ γ X) :
    IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w ↔
      vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ w = w := by
  constructor
  · intro hw
    refine ImpulsivePB.ext_Icc fun t ht ↦ ?_
    rw [vfiideOp_apply_of_mem _ _ _ _ _ _ _ _ _ _ _ _ _ ht]
    exact (hw.eq_eval ht).symm
  · intro hfix
    refine ⟨w.isImpulsiveContOn, ?_, fun t ht ↦ ?_⟩
    · rw [← hfix]
      exact vfiideOp_zero S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ w
    · calc w t = vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ w t := by rw [hfix]
        _ = vfiideEval S b τ G F₁ F₂ I w₀ w t :=
          vfiideOp_apply_of_mem _ _ _ _ _ _ _ _ _ _ _ _ _ ht

end PicardOperator

end MildSolution

end

end Papers.arxiv_1908_09545

end

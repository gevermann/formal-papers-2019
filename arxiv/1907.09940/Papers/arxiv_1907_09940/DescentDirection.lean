module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Roy, Geetanjali Panda, "On
   Critical Point for Functions with Bounded Parameters", arXiv:1907.09940v1,
   https://arxiv.org/abs/1907.09940. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09940.Prerequisites
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multivariate Interval Calculus and Descent Directions (`arXiv:1907.09940v1`, Section 3)

This module formalizes Section 3 ("Descent direction for interval function over `\mathbf{R}^n`") of
Priyanka Roy and Geetanjali Panda, *On Critical Point for Functions with Bounded Parameters*
(`arXiv:1907.09940v1`):

* Partial Markov derivatives (`HasIntervalPartialDerivAt`, `intervalPartialDeriv`) and the
  interval gradient (`intervalGrad`, Definition 2).
* Analysis of Definition 3: disproof of the Minkowski-additive remainder formulation
  (`erratum1b_additive_remainder_fails`) and of metric Markov--Fr\'echet differentiability on
  smooth endpoint-differentiable functions (`erratum1b_metric_fderiv_fails_endpointC1`), showing
  why endpoint differentiability (`IsEndpointDiffOn` / `IsEndpointC1On`) is the sharp smooth
  setting for Theorem 3.1 and Section 4.
* Multivariate Mean-Value Inclusion Theorem (Theorem 3.1, Eq. (3)): proved both under
  `HasMarkovFDerivAt` and repaired under `IsEndpointDiffOn`, plus a strict-inclusion witness
  against the chain-rule equality asserted in the proof of Theorem 3.1.
* Interval order difference equivalence (Proposition 1), descent directions (`IsDescentDirection`,
  Definition 4), lower/upper gradient vectors (`lowerGrad`, `upperGrad`, Notation 1), sufficient
  condition for descent (Theorem 3.2), exact box-descent characterization (`box_compLt_zero_iff`),
  and counterexample to conflating `g̲, g̅` with endpoint gradients in the descent-cone formula
  (`erratum3a_lowerUpperGrad_not_descent`).

## Main declarations

* `Papers.arxiv_1907_09940.erratum1b_additive_remainder_fails`,
  `Papers.arxiv_1907_09940.erratum1b_metric_fderiv_fails_endpointC1`,
  `Papers.arxiv_1907_09940.erratum1b_lineChainRule_strictInclusion`.
* `Papers.arxiv_1907_09940.segmentMeanValue_of_hasMarkovFDerivAt`,
  `Papers.arxiv_1907_09940.segmentMeanValue_of_isEndpointDiffOn`.
* `Papers.arxiv_1907_09940.prop1_compLt_iff_markovSub`.
* `Papers.arxiv_1907_09940.IsDescentDirection`, `Papers.arxiv_1907_09940.lowerGrad`,
  `Papers.arxiv_1907_09940.upperGrad`.
* `Papers.arxiv_1907_09940.isDescentDirection_of_isEndpointC1On`,
  `Papers.arxiv_1907_09940.isDescentDirection_of_contMarkovDiffOn`.
* `Papers.arxiv_1907_09940.box_compLt_zero_iff`,
  `Papers.arxiv_1907_09940.erratum3a_lowerUpperGrad_not_descent`.

## Source correspondence

* `arxiv-ieee.tex` (`arXiv:1907.09940v1`), Section 3:
  * Definition 2 & line 260 -> `HasIntervalPartialDerivAt`, `intervalPartialDeriv`, `intervalGrad`
  * Definition 3 -> `HasMarkovFDerivAt`, `IsEndpointDiffAt`, `IsEndpointC1On`,
    `erratum1b_additive_remainder_fails`, `erratum1b_metric_fderiv_fails_endpointC1`
  * Theorem 3.1 & Eq. (3) -> `segmentMeanValue_of_hasMarkovFDerivAt`,
    `segmentMeanValue_of_isEndpointDiffOn`, `erratum1b_lineChainRule_strictInclusion`
  * Proposition 1 -> `prop1_compLt_iff_markovSub`
  * Definition 4 -> `IsDescentDirection`
  * Notation 1 -> `lowerGrad`, `upperGrad`, `lowerGrad_eq_min`, `upperGrad_eq_max`
  * Theorem 3.2 -> `isDescentDirection_of_isEndpointC1On`, `isDescentDirection_of_contMarkovDiffOn`
  * lines 332–335 -> `box_compLt_zero_iff`, `erratum3a_lowerUpperGrad_not_descent`

## Formalization notes

* Definition 3 (lines 253–258) & proof of Theorem 3.1 (line 272): additive remainder `=` + `+`
  fails even for `n = 1` smooth functions (`erratum1b_additive_remainder_fails`), metric
  Markov--Fr\'echet differentiability fails for `IsEndpointC1On` maps in `ℝ²`
  (`erratum1b_metric_fderiv_fails_endpointC1`), and the composite chain rule along segments gives a
  strict inclusion rather than equality (`erratum1b_lineChainRule_strictInclusion`).
* Lines 332–335: the descent-cone condition `∑ i, dᵢ • gᵢ(x₀) ≺ 0` cannot be replaced by
  `⟪g̲(x₀), d⟫ < 0 ∧ ⟪g̅(x₀), d⟫ < 0` when `d` has mixed signs
  (`erratum3a_lowerUpperGrad_not_descent`). See `README.md` (`## Formalization Notes`).
-/

public section

open Filter Set Topology NonemptyInterval
open scoped NonemptyInterval

namespace Papers.arxiv_1907_09940

section Errata1b

/-- Counterexample showing that a Minkowski-additive multivariate remainder equality fails even for
smooth one-dimensional maps: on `EuclideanSpace ℝ (Fin 1)`, `F(x) = [0, x₁² + x₁ + 1]` has
`IsEndpointC1On F univ` and partial derivative `g₀ = [0, 1]` at `0`, yet no `E` with `E h → 0`
satisfies `F(0 + h) ⊖ₘ F(0) = (∑ i, hᵢ • gᵢ) + ‖h‖ • E(h)` on any ball around `0`. -/
theorem erratum1b_additive_remainder_fails :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ)
      (g : Fin 1 → NonemptyInterval ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
      (∀ i : Fin 1, HasIntervalPartialDerivAt F (g i) i x₀) ∧
      IsEndpointC1On F univ ∧
      ¬ ∃ (E : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ) (δ : ℝ),
        0 < δ ∧ Tendsto E (𝓝 0) (𝓝 0) ∧
        ∀ h : EuclideanSpace ℝ (Fin 1), ‖h‖ < δ →
          markovSub (F (x₀ + h)) (F x₀) = (∑ i : Fin 1, h i • g i) + ‖h‖ • E h := by
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦
    ⟨(0, (x 0) ^ 2 + x 0 + 1), by nlinarith [sq_nonneg (x 0 + 1 / 2)]⟩
  let g : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(0, 1), zero_le_one⟩
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let df2 : EuclideanSpace ℝ (Fin 1) → (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    fun x ↦ (2 * x 0 + 1) • p
  have hf1 : ∀ x, HasFDerivAt (fun y ↦ (F y).fst)
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
    fun x ↦ hasFDerivAt_const (0 : ℝ) x
  have hf2 : ∀ x, HasFDerivAt (fun y ↦ (F y).snd) (df2 x) x := by
    intro x
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) p x := p.hasFDerivAt
    have heq_sq : ((fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) *
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)) = fun y ↦ (y 0) ^ 2 := by
      ext y; simp [sq]
    have heq_df : (x 0 • p + x 0 • p) + p = df2 x := by
      simp [df2, add_smul, two_mul]
    have hsum := ((hp.mul hp).add hp).add_const (1 : ℝ)
    have hfun : ((fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) *
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) +
        fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) + (fun _ ↦ (1 : ℝ)) =
        fun y ↦ (F y).snd := by
      ext y; simp [F, sq, add_assoc]
    exact heq_df ▸ hfun ▸ hsum
  have hC1 : IsEndpointC1On F univ := by
    refine ⟨fun x _ ↦ ⟨(hf1 x).differentiableAt, (hf2 x).differentiableAt⟩, ?_, ?_⟩
    · have : fderiv ℝ (fun y ↦ (F y).fst) = 0 := funext fun x ↦ (hf1 x).fderiv
      rw [this]; exact continuous_zero.continuousOn
    · have heq : fderiv ℝ (fun y ↦ (F y).snd) = df2 := funext fun x ↦ (hf2 x).fderiv
      rw [heq]
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ 2 * x 0 + 1) :=
        (continuous_const.mul p.continuous).add continuous_const
      exact (hc.smul continuous_const).continuousOn
  have hp0 : ∀ i : Fin 1, HasIntervalPartialDerivAt F (g i) i x₀ := by
    intro i
    fin_cases i
    have hbase := (hC1.1 x₀ (mem_univ x₀)).hasIntervalPartialDerivAt 0
    have hp_val : p (EuclideanSpace.single (0 : Fin 1) 1) = 1 := by simp [p]
    rw [(hf1 x₀).fderiv, (hf2 x₀).fderiv] at hbase
    simpa [df2, hp_val, x₀, g] using hbase
  refine ⟨F, g, x₀, hp0, hC1, ?_⟩
  rintro ⟨E, δ, hδ, _, hrem⟩
  set t : ℝ := -(min (δ / 2) (1 / 2))
  have ht_neg : t < 0 := by
    dsimp [t]; linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]
  have ht_gt : -1 < t := by
    dsimp [t]; linarith [min_le_right (δ / 2) (1 / 2)]
  let h : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
  have hh_norm : ‖h‖ = -t := by
    rw [show h = PiLp.single 2 0 t from rfl, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_neg ht_neg]
  have hh_lt : ‖h‖ < δ := by
    rw [hh_norm]; dsimp [t]; linarith [min_le_left (δ / 2) (1 / 2)]
  have heq := hrem h hh_lt
  have hlt_quad : t ^ 2 + t < 0 := by nlinarith
  have hlhs : markovSub (F (x₀ + h)) (F x₀) = ⟨(t ^ 2 + t, 0), hlt_quad.le⟩ := by
    rw [markovSub_def]
    have hx_val : (x₀ + h) 0 = t := by simp [x₀, h]
    have h0_val : x₀ 0 = 0 := by simp [x₀]
    have hsub1 : (F (x₀ + h)).fst - (F x₀).fst = 0 := by simp [F]
    have hsub2 : (F (x₀ + h)).snd - (F x₀).snd = t ^ 2 + t := by
      simp [F, hx_val, h0_val]
    rw [hsub1, hsub2, unordered_of_ge hlt_quad.le]
  have hrhs_sum : (∑ i : Fin 1, h i • g i) = ⟨(t, 0), ht_neg.le⟩ := by
    rw [Fin.sum_univ_one]
    have hh0 : h 0 = t := by simp [h]
    rw [hh0, smul_of_nonpos ht_neg.le]
    ext <;> simp [g]
  have hwidth := congrArg (fun a : NonemptyInterval ℝ ↦ a.snd - a.fst) heq
  rw [hlhs, hrhs_sum] at hwidth
  have hE_le := (‖h‖ • E h).fst_le_snd
  have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht_neg.ne
  change 0 - (t ^ 2 + t) = (0 + (‖h‖ • E h).snd) - (t + (‖h‖ • E h).fst) at hwidth
  linarith

/-- Smooth endpoint-differentiable interval functions in `ℝ²` need not be metric
Markov--Fr\'echet differentiable (`HasMarkovFDerivAt`), even when `IsEndpointC1On` holds
globally. -/
theorem erratum1b_metric_fderiv_fails_endpointC1 :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (x₀ v : EuclideanSpace ℝ (Fin 2)),
      IsEndpointC1On F univ ∧
      HasMarkovLineDerivAt F 0 x₀ v ∧
      (0 : NonemptyInterval ℝ) < ∑ i : Fin 2, v i • intervalPartialDeriv F i x₀ ∧
      ¬ ∃ g, HasMarkovFDerivAt F g x₀ :=
  not_hasMarkovFDerivAt_quadraticGap

end Errata1b

section Section3Core

variable {n : ℕ}

/-- **Multivariate Mean-Value Inclusion** (metric Markov--Fr\'echet differentiable form):
for convex `Ω ⊆ ℝⁿ`, `u, v ∈ Ω`, and `F` metric Markov--Fr\'echet differentiable on `Ω`,
`F(v) ⊖ₘ F(u) ⊆ ⋃ c ∈ segment ℝ u v, ∑ i, (vᵢ - uᵢ) • ∂ᵢ F(c)`. -/
theorem segmentMeanValue_of_hasMarkovFDerivAt
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ Ω)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Ω) (hv : v ∈ Ω)
    (hd : ∀ c ∈ Ω, HasMarkovFDerivAt F (intervalGrad F c) c) :
    ((markovSub (F v) (F u) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ c ∈ segment ℝ u v,
        (((∑ i : Fin n, (v i - u i) • intervalPartialDeriv F i c : NonemptyInterval ℝ) :
          Set ℝ)) := by
  simpa only [intervalGrad_apply] using
    markovSub_subset_iUnion_lineSegment_of_hasMarkovFDerivAt hconv hu hv hd

/-- **Multivariate Mean-Value Inclusion** (endpoint-differentiable form):
for convex `Ω ⊆ ℝⁿ`, `u, v ∈ Ω`, and `F` endpoint differentiable on `Ω`, the segment inclusion
`F(v) ⊖ₘ F(u) ⊆ ⋃ c ∈ segment ℝ u v, ∑ i, (vᵢ - uᵢ) • ∂ᵢ F(c)` holds unconditionally. -/
theorem segmentMeanValue_of_isEndpointDiffOn
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ Ω)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Ω) (hv : v ∈ Ω)
    (hd : IsEndpointDiffOn F Ω) :
    ((markovSub (F v) (F u) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ c ∈ segment ℝ u v,
        (((∑ i : Fin n, (v i - u i) • intervalPartialDeriv F i c : NonemptyInterval ℝ) :
          Set ℝ)) :=
  markovSub_subset_iUnion_lineSegment_of_isEndpointDiffOn hconv hu hv hd

/-- Counterexample showing that smooth endpoint-differentiable maps can satisfy a strict
directional chain-rule inclusion rather than equality: for `F(x₁, x₂) = [0, (x₁ - x₂)² + 1]` at
`x₀ = (1, 0)` along `v = (1, 1)`, `t ↦ F (x₀ + t • v)` has Markov derivative `0`, strictly
smaller than `∑ i, vᵢ • ∂ᵢ F(x₀) = [-2, 2]`. -/
theorem erratum1b_lineChainRule_strictInclusion :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (x₀ v : EuclideanSpace ℝ (Fin 2)),
      IsEndpointC1On F univ ∧
      HasMarkovLineDerivAt F 0 x₀ v ∧
      (0 : NonemptyInterval ℝ) < ∑ i : Fin 2, v i • intervalPartialDeriv F i x₀ := by
  obtain ⟨F, x₀, v, hC1, hline, hlt, _⟩ := not_hasMarkovFDerivAt_quadraticGap
  exact ⟨F, x₀, v, hC1, hline, hlt⟩

/-- Componentwise strict interval comparison characterized via Markov difference:
`a ≺ᵢ b ↔ (a ⊖ₘ b) ≺ᵢ 0`. -/
theorem prop1_compLt_iff_markovSub (a b : NonemptyInterval ℝ) :
    a ≺ᵢ b ↔ (a ⊖ₘ b) ≺ᵢ 0 :=
  compLt_iff_markovSub_compLt_zero a b

/-- `d ∈ ℝⁿ` is a descent direction of `F` at `x` if there exists `δ > 0` such that
`F (x + α • d) ≺ᵢ F x` for all `α ∈ (0, δ)`. -/
@[expose] def IsDescentDirection (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ δ > 0, ∀ α ∈ Ioo (0 : ℝ) δ, F (x + α • d) ≺ᵢ F x

theorem isDescentDirection_def (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    IsDescentDirection F x d ↔ ∃ δ > 0, ∀ α ∈ Ioo (0 : ℝ) δ, F (x + α • d) ≺ᵢ F x :=
  Iff.rfl

theorem IsDescentDirection.ne_zero {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (h : IsDescentDirection F x d) : d ≠ 0 := by
  rintro rfl
  rcases h with ⟨δ, hδ, hlt⟩
  have hmem : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have hcontr := hlt (δ / 2) hmem
  rw [_root_.smul_zero, add_zero] at hcontr
  exact compLt_irrefl (F x) hcontr

/-- Lower-endpoint partial-derivative vector `g̲(x)`, with `i`-th coordinate
`(intervalPartialDeriv F i x).fst`. -/
@[expose] noncomputable def lowerGrad (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (intervalPartialDeriv F i x).fst

/-- Upper-endpoint partial-derivative vector `g̅(x)`, with `i`-th coordinate
`(intervalPartialDeriv F i x).snd`. -/
@[expose] noncomputable def upperGrad (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (intervalPartialDeriv F i x).snd

@[simp]
theorem lowerGrad_apply (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    lowerGrad F x i = (intervalPartialDeriv F i x).fst := rfl

@[simp]
theorem upperGrad_apply (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    upperGrad F x i = (intervalPartialDeriv F i x).snd := rfl

/-- Under endpoint differentiability at `x`, `lowerGrad F x i` equals
`min (∂ᵢ F̲ x) (∂ᵢ F̅ x)`. -/
theorem lowerGrad_eq_min {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : IsEndpointDiffAt F x) (i : Fin n) :
    lowerGrad F x i =
      min (fderiv ℝ (fun y ↦ (F y).fst) x (EuclideanSpace.single i 1))
        (fderiv ℝ (fun y ↦ (F y).snd) x (EuclideanSpace.single i 1)) := by
  rw [lowerGrad_apply, h.intervalPartialDeriv_eq i, fst_unordered]

/-- Under endpoint differentiability at `x`, `upperGrad F x i` equals
`max (∂ᵢ F̲ x) (∂ᵢ F̅ x)`. -/
theorem upperGrad_eq_max {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : IsEndpointDiffAt F x) (i : Fin n) :
    upperGrad F x i =
      max (fderiv ℝ (fun y ↦ (F y).fst) x (EuclideanSpace.single i 1))
        (fderiv ℝ (fun y ↦ (F y).snd) x (EuclideanSpace.single i 1)) := by
  rw [upperGrad_apply, h.intervalPartialDeriv_eq i, snd_unordered]

private lemma continuousOn_sum_smul
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (d : EuclideanSpace ℝ (Fin n))
    (hcont : ∀ i : Fin n, ContinuousOn (fun y ↦ intervalPartialDeriv F i y) Ω) :
    ContinuousOn (fun y ↦ ∑ i : Fin n, d i • intervalPartialDeriv F i y) Ω := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hterm : ContinuousOn (fun y ↦ d i • intervalPartialDeriv F i y) Ω :=
      (continuous_smul.comp (continuous_const.prodMk continuous_id)).comp_continuousOn (hcont i)
    exact NonemptyInterval.continuous_add.comp_continuousOn (hterm.prodMk ih)

private lemma add_smul_mem_ball {x d : EuclideanSpace ℝ (Fin n)} {r α : ℝ} (hr : 0 < r)
    (hα : α ∈ Ioo (0 : ℝ) (r / (‖d‖ + 1))) :
    x + α • d ∈ Metric.ball x r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, _root_.norm_smul,
    Real.norm_eq_abs, abs_of_pos hα.1]
  have h1 : α * ‖d‖ ≤ (r / (‖d‖ + 1)) * ‖d‖ :=
    mul_le_mul_of_nonneg_right hα.2.le (norm_nonneg d)
  have h2 : (r / (‖d‖ + 1)) * ‖d‖ < (r / (‖d‖ + 1)) * (‖d‖ + 1) :=
    mul_lt_mul_of_pos_left (lt_add_one ‖d‖) (div_pos hr (by positivity))
  linarith [div_mul_cancel₀ r (by positivity : ‖d‖ + 1 ≠ 0)]

private lemma exists_pos_ball_box_compLt_zero
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x d : EuclideanSpace ℝ (Fin n)}
    (hopen : IsOpen Ω) (hx : x ∈ Ω)
    (hcont : ∀ i : Fin n, ContinuousOn (fun y ↦ intervalPartialDeriv F i y) Ω)
    (hneg : ∑ i : Fin n, d i • intervalPartialDeriv F i x ≺ᵢ 0) :
    ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ c ∈ Metric.ball x r, ∑ i : Fin n, d i • intervalPartialDeriv F i c ≺ᵢ 0 := by
  let φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ :=
    fun y ↦ ∑ i : Fin n, d i • intervalPartialDeriv F i y
  have hφ_cont : ContinuousOn φ Ω := continuousOn_sum_smul d hcont
  have hφ_at : ContinuousAt φ x := (hφ_cont x hx).continuousAt (hopen.mem_nhds hx)
  have hmem_nhds : φ ⁻¹' {a : NonemptyInterval ℝ | a ≺ᵢ 0} ∩ Ω ∈ 𝓝 x :=
    Filter.inter_mem (hφ_at.preimage_mem_nhds (isOpen_compLt_zero.mem_nhds hneg))
      (hopen.mem_nhds hx)
  rcases Metric.mem_nhds_iff.mp hmem_nhds with ⟨r, hr, hball⟩
  exact ⟨r, hr, fun c hc ↦ (hball hc).2, fun c hc ↦ (hball hc).1⟩

private lemma isDescentDirection_of_segment_mvt
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hneg : ∀ c ∈ Metric.ball x r, ∑ i : Fin n, d i • intervalPartialDeriv F i c ≺ᵢ 0)
    (hmvt : ∀ α ∈ Ioo (0 : ℝ) (r / (‖d‖ + 1)),
      ((markovSub (F (x + α • d)) (F x) : NonemptyInterval ℝ) : Set ℝ) ⊆
        ⋃ c ∈ segment ℝ x (x + α • d),
          (((∑ i : Fin n, ((x + α • d) i - x i) • intervalPartialDeriv F i c :
            NonemptyInterval ℝ) : Set ℝ))) :
    IsDescentDirection F x d := by
  refine ⟨r / (‖d‖ + 1), div_pos hr (by positivity), fun α hα ↦ ?_⟩
  have hsub := hmvt α hα
  have hseg_ball : ∀ c ∈ segment ℝ x (x + α • d), c ∈ Metric.ball x r := fun c hc ↦
    (convex_ball x r).segment_subset (Metric.mem_ball_self hr) (add_smul_mem_ball hr hα) hc
  have hcomp_lt : (markovSub (F (x + α • d)) (F x)) ≺ᵢ 0 := by
    refine compLt_of_subset_iUnion hsub fun c hc ↦ ?_
    have heq : ∑ i : Fin n, ((x + α • d) i - x i) • intervalPartialDeriv F i c =
        α • ∑ i : Fin n, d i • intervalPartialDeriv F i c := by
      rw [smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : (x + α • d) i - x i = α * d i := by simp
      rw [hcoord, mul_smul_real]
    rw [heq]
    exact compLt_smul_zero_of_pos hα.1 (hneg c (hseg_ball c hc))
  exact (compLt_iff_markovSub_compLt_zero _ _).mpr hcomp_lt

/-- Sufficient box-descent condition (`IsEndpointC1On` form): if `F` is endpoint `C¹` on an open
set `Ω` containing `x` and `∑ i, dᵢ • ∂ᵢ F(x) ≺ᵢ 0`, then `d` is a descent direction of `F`
at `x`. -/
theorem isDescentDirection_of_isEndpointC1On
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω)
    {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hC1 : IsEndpointC1On F Ω)
    (hneg : ∑ i : Fin n, d i • intervalPartialDeriv F i x ≺ᵢ 0) :
    IsDescentDirection F x d := by
  obtain ⟨r, hr, hball_sub, hball_neg⟩ :=
    exists_pos_ball_box_compLt_zero hopen hx (fun i ↦ hC1.continuousOn_intervalPartialDeriv i) hneg
  refine isDescentDirection_of_segment_mvt hr hball_neg fun α hα ↦ ?_
  exact markovSub_subset_iUnion_lineSegment_of_isEndpointDiffOn (convex_ball x r)
    (Metric.mem_ball_self hr) (add_smul_mem_ball hr hα) (fun c hc ↦ hC1.1 c (hball_sub hc))

/-- Sufficient box-descent condition (`ContMarkovDiffOn` form): if `F` is continuously metric
Markov--Fr\'echet differentiable on an open set `Ω` containing `x` and
`∑ i, dᵢ • ∂ᵢ F(x) ≺ᵢ 0`, then `d` is a descent direction of `F` at `x`. -/
theorem isDescentDirection_of_contMarkovDiffOn
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω)
    {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hC1 : ContMarkovDiffOn F Ω)
    (hneg : ∑ i : Fin n, d i • intervalPartialDeriv F i x ≺ᵢ 0) :
    IsDescentDirection F x d := by
  obtain ⟨r, hr, hball_sub, hball_neg⟩ :=
    exists_pos_ball_box_compLt_zero hopen hx hC1.2 hneg
  refine isDescentDirection_of_segment_mvt hr hball_neg fun α hα ↦ ?_
  simpa only [intervalGrad_apply] using
    markovSub_subset_iUnion_lineSegment_of_hasMarkovFDerivAt (convex_ball x r)
      (Metric.mem_ball_self hr) (add_smul_mem_ball hr hα) (fun c hc ↦ hC1.1 c (hball_sub hc))

/-- Exact characterization of the box-descent inequality `∑ i, dᵢ • gᵢ ≺ᵢ 0`: it holds if and
only if `⟪p, d⟫ < 0` for every selector `p ∈ ∏ i, gᵢ`. -/
theorem box_compLt_zero_iff (g : Fin n → NonemptyInterval ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, d i • g i) ≺ᵢ 0 ↔
      ∀ p : EuclideanSpace ℝ (Fin n), (∀ i, p i ∈ g i) → inner ℝ p d < 0 := by
  rw [compLt_zero_iff]
  have hsnd : (∑ i : Fin n, d i • g i).snd =
      ∑ i : Fin n, max (d i * (g i).fst) (d i * (g i).snd) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert hi, ih]
  rw [hsnd]
  constructor
  · intro hlt p hp
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hsum_le : ∑ i : Fin n, d i * p i ≤
        ∑ i : Fin n, max (d i * (g i).fst) (d i * (g i).snd) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (smul_mem_smul (c := d i) (hp i)).2
    exact lt_of_le_of_lt hsum_le hlt
  · intro hall
    let p : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ if 0 ≤ d i then (g i).snd else (g i).fst
    have hp_mem : ∀ i, p i ∈ g i := fun i ↦ by
      dsimp [p]
      split_ifs
      · exact right_mem_Icc.mpr (g i).fst_le_snd
      · exact left_mem_Icc.mpr (g i).fst_le_snd
    have hp_lt := hall p hp_mem
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hp_lt
    have heq : ∑ i : Fin n, max (d i * (g i).fst) (d i * (g i).snd) =
        ∑ i : Fin n, d i * p i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [p]
      split_ifs with hdi
      · rw [max_eq_right (mul_le_mul_of_nonneg_left (g i).fst_le_snd hdi)]
      · have hle : d i ≤ 0 := le_of_not_ge hdi
        rw [max_eq_left (mul_le_mul_of_nonpos_left (g i).fst_le_snd hle)]
    rw [heq]
    exact hp_lt

/-- Counterexample showing that `⟪g̲(0), d⟫ < 0` and `⟪g̅(0), d⟫ < 0` do not guarantee box descent
or a descent direction when `d` has mixed component signs: on `ℝ²`, the globally smooth function
`F(x₁, x₂) = [x₁ + 3x₂, 3x₁ + x₂ + (x₁ - x₂)² + 10]` satisfies both inner-product inequalities for
`d = (-2, 1)`, yet `d` fails `∑ i, dᵢ • ∂ᵢ F(0) ≺ᵢ 0` and is not a descent direction at `0`. -/
theorem erratum3a_lowerUpperGrad_not_descent :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (x₀ d : EuclideanSpace ℝ (Fin 2)),
      IsEndpointC1On F univ ∧
      inner ℝ (lowerGrad F x₀) d < 0 ∧
      inner ℝ (upperGrad F x₀) d < 0 ∧
      ¬ (∑ i : Fin 2, d i • intervalPartialDeriv F i x₀) ≺ᵢ 0 ∧
      ¬ IsDescentDirection F x₀ d := by
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ := fun x ↦
    ⟨(x 0 + 3 * x 1, 3 * x 0 + x 1 + (x 0 - x 1) ^ 2 + 10), by
      nlinarith [sq_nonneg (x 0 - x 1 + 1)]⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let d : EuclideanSpace ℝ (Fin 2) := !₂[(-2 : ℝ), 1]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let df1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := p0 + (3 : ℝ) • p1
  let df2 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    fun x ↦ (3 : ℝ) • p0 + p1 + (2 * (x 0 - x 1)) • (p0 - p1)
  have hf1 : ∀ x, HasFDerivAt (fun y ↦ (F y).fst) df1 x := by
    intro x
    have hfun : (⇑p0 + (3 : ℝ) • ⇑p1) = fun y : EuclideanSpace ℝ (Fin 2) ↦ (F y).fst := by
      ext y; simp [F, p0, p1]
    exact hfun ▸ (p0.hasFDerivAt.add (p1.hasFDerivAt.const_smul 3))
  have hf2 : ∀ x, HasFDerivAt (fun y ↦ (F y).snd) (df2 x) x := by
    intro x
    have heq_lin : (⇑(p0 - p1) : EuclideanSpace ℝ (Fin 2) → ℝ) = fun y ↦ y 0 - y 1 := by
      ext y; simp [p0, p1]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - y 1) (p0 - p1) x :=
      heq_lin ▸ (p0 - p1).hasFDerivAt
    have heq_prod : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - y 1) *
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - y 1)) = fun y ↦ (y 0 - y 1) ^ 2 := by
      ext y; simp [sq]
    have heq_df_sq : (x 0 - x 1) • (p0 - p1) + (x 0 - x 1) • (p0 - p1) =
        (2 * (x 0 - x 1)) • (p0 - p1) := by
      simp [two_mul, add_smul]
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - y 1) ^ 2)
        ((2 * (x 0 - x 1)) • (p0 - p1)) x :=
      heq_df_sq ▸ heq_prod ▸ hd.mul hd
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 3 * y 0 + y 1)
        ((3 : ℝ) • p0 + p1) x := by
      have hfun : ((3 : ℝ) • ⇑p0 + ⇑p1) =
          fun y : EuclideanSpace ℝ (Fin 2) ↦ 3 * y 0 + y 1 := by
        ext y; simp [p0, p1]
      exact hfun ▸ ((p0.hasFDerivAt.const_smul 3).add p1.hasFDerivAt)
    have heq_F : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (3 * y 0 + y 1 + (y 0 - y 1) ^ 2) + 10) =
        fun y ↦ (F y).snd := by
      ext y; simp [F, add_assoc]
    exact heq_F ▸ ((hlin.add hsq).add_const (10 : ℝ))
  have hC1 : IsEndpointC1On F univ := by
    refine ⟨fun x _ ↦ ⟨(hf1 x).differentiableAt, (hf2 x).differentiableAt⟩, ?_, ?_⟩
    · have : fderiv ℝ (fun y ↦ (F y).fst) = fun _ ↦ df1 := funext fun x ↦ (hf1 x).fderiv
      rw [this]; exact continuousOn_const
    · have : fderiv ℝ (fun y ↦ (F y).snd) = df2 := funext fun x ↦ (hf2 x).fderiv
      rw [this]
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * (x 0 - x 1)) :=
        continuous_const.mul (p0.continuous.sub p1.continuous)
      exact (continuous_const.add (hc.smul continuous_const)).continuousOn
  have hp00 : p0 (EuclideanSpace.single (0 : Fin 2) 1) = 1 := by simp [p0]
  have hp10 : p1 (EuclideanSpace.single (0 : Fin 2) 1) = 0 := by simp [p1]
  have hp01 : p0 (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by simp [p0]
  have hp11 : p1 (EuclideanSpace.single (1 : Fin 2) 1) = 1 := by simp [p1]
  have hpart0 : intervalPartialDeriv F 0 x₀ = ⟨(1, 3), by norm_num⟩ := by
    rw [(hC1.1 x₀ (mem_univ x₀)).intervalPartialDeriv_eq 0, (hf1 x₀).fderiv, (hf2 x₀).fderiv]
    simp [df1, df2, hp00, hp10, x₀]
  have hpart1 : intervalPartialDeriv F 1 x₀ = ⟨(1, 3), by norm_num⟩ := by
    rw [(hC1.1 x₀ (mem_univ x₀)).intervalPartialDeriv_eq 1, (hf1 x₀).fderiv, (hf2 x₀).fderiv]
    simp [df1, df2, hp01, hp11, x₀]
  have hlow : inner ℝ (lowerGrad F x₀) d < 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      lowerGrad_apply, hpart0, hpart1]
    have hd0 : d 0 = -2 := by simp [d]
    have hd1 : d 1 = 1 := by simp [d]
    rw [hd0, hd1]; norm_num
  have hupp : inner ℝ (upperGrad F x₀) d < 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      upperGrad_apply, hpart0, hpart1]
    have hd0 : d 0 = -2 := by simp [d]
    have hd1 : d 1 = 1 := by simp [d]
    rw [hd0, hd1]; norm_num
  have hnot_box : ¬ (∑ i : Fin 2, d i • intervalPartialDeriv F i x₀) ≺ᵢ 0 := by
    rw [Fin.sum_univ_two, hpart0, hpart1, compLt_zero_iff]
    have hd0 : d 0 = -2 := by simp [d]
    have hd1 : d 1 = 1 := by simp [d]
    rw [hd0, hd1, smul_of_nonpos (by norm_num), smul_of_nonneg (by norm_num)]
    norm_num
  have hnot_desc : ¬ IsDescentDirection F x₀ d := by
    rintro ⟨δ, hδ, hlt⟩
    have hmem : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
    have hcomp := hlt (δ / 2) hmem
    have hfst : (F (x₀ + (δ / 2) • d)).fst < (F x₀).fst := hcomp.1
    have hx0_fst : (F x₀).fst = 0 := by simp [F, x₀]
    have hx1_fst : (F (x₀ + (δ / 2) • d)).fst = δ / 2 := by
      have h0 : (x₀ + (δ / 2) • d) 0 = -(δ) := by simp [x₀, d]
      have h1 : (x₀ + (δ / 2) • d) 1 = δ / 2 := by simp [x₀, d]
      simp [F, h0, h1]
      ring
    linarith
  exact ⟨F, x₀, d, hC1, hlow, hupp, hnot_box, hnot_desc⟩

end Section3Core

end Papers.arxiv_1907_09940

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

public import Papers.arxiv_1907_09940.DescentDirection

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Critical Points, Constructive Descent Cones, and Line Search (`arXiv:1907.09940v1`, Section 4)

This module formalizes Section 4 ("Descent direction and generating descent sequence") of
Priyanka Roy and Geetanjali Panda, *On Critical Point for Functions with Bounded Parameters*
(`arXiv:1907.09940v1`):

* Critical points (`IsCriticalPoint`, Definition 5) and their characterizations via box-descent
  infeasibility (`isCriticalPoint_iff_not_exists_box_compLt_zero`) and zero membership across all
  partial derivatives (`isCriticalPoint_iff_forall_zero_mem`).
* Weakly efficient and locally weakly efficient solutions (`IsWeakEfficientOn`,
  `IsLocalWeakEfficient`) and the necessary condition that every locally weakly efficient point
  is a critical point (`IsLocalWeakEfficient.isCriticalPoint_of_isEndpointC1On`, Remark 1).
* Refutation of Theorem 4.1 under `0 ∉ int(gᵢ(x))` and mere partial differentiability
  (`erratum2_zero_partial_not_descent`, `erratum2_boundary_zero_not_descent`,
  `erratum2_partial_only_not_descent`), together with its sharp repair (`0 ∉ gᵢ(x)` with
  `IsEndpointC1On` or `ContMarkovDiffOn`) and the constructive Remark 2 descent family
  (`remark2Dir`, `remark2Dir_isDescentDirection_of_isEndpointC1On`).
* Exact convex line-search step-length descent (`exactLineSearch_compLt_of_convexOn`, Eq. (6)),
  repaired convex first-order derivative criterion
  (`convexOn_ray_isMinOn_Ioi_iff_fderiv_eq_zero`), counterexample to substituting `g̲, g̅` in
  convex line search (`erratum3b_lowerUpperGrad_lineSearch_fails`), and strict monotonicity of
  iterative exact line-search sequences (`descentSequence_compStrictLe_of_convexOn`).

## Main declarations

* `Papers.arxiv_1907_09940.IsCriticalPoint`,
  `Papers.arxiv_1907_09940.isCriticalPoint_iff_not_exists_box_compLt_zero`,
  `Papers.arxiv_1907_09940.isCriticalPoint_iff_forall_zero_mem`.
* `Papers.arxiv_1907_09940.IsWeakEfficientOn`, `Papers.arxiv_1907_09940.IsLocalWeakEfficient`,
  `Papers.arxiv_1907_09940.IsLocalWeakEfficient.isCriticalPoint_of_isEndpointC1On`.
* `Papers.arxiv_1907_09940.erratum2_zero_partial_not_descent`,
  `Papers.arxiv_1907_09940.erratum2_boundary_zero_not_descent`,
  `Papers.arxiv_1907_09940.erratum2_partial_only_not_descent`.
* `Papers.arxiv_1907_09940.boxDescent_compLt_zero_of_zero_notMem`,
  `Papers.arxiv_1907_09940.boxDescent_isDescentDirection_of_isEndpointC1On`,
  `Papers.arxiv_1907_09940.boxDescent_isDescentDirection_of_contMarkovDiffOn`,
  `Papers.arxiv_1907_09940.remark2Dir`,
  `Papers.arxiv_1907_09940.remark2Dir_isDescentDirection_of_isEndpointC1On`.
* `Papers.arxiv_1907_09940.exactLineSearch_compLt_of_convexOn`,
  `Papers.arxiv_1907_09940.convexOn_ray_isMinOn_Ioi_iff_fderiv_eq_zero`,
  `Papers.arxiv_1907_09940.erratum3b_lowerUpperGrad_lineSearch_fails`,
  `Papers.arxiv_1907_09940.descentSequence_compStrictLe_of_convexOn`.

## Source correspondence

* `arxiv-ieee.tex` (`arXiv:1907.09940v1`), Section 4:
  * Definition 5 -> `IsCriticalPoint`, `isCriticalPoint_iff_not_exists_box_compLt_zero`,
    `isCriticalPoint_iff_forall_zero_mem`
  * Remark 1 (line 354) -> `IsWeakEfficientOn`, `IsLocalWeakEfficient`,
    `IsLocalWeakEfficient.isCriticalPoint_of_isEndpointC1On`,
    `IsLocalWeakEfficient.isCriticalPoint_of_contMarkovDiffOn`
  * Theorem 4.1 -> `erratum2_zero_partial_not_descent`, `erratum2_boundary_zero_not_descent`,
    `erratum2_partial_only_not_descent`, `boxDescent_compLt_zero_of_zero_notMem`,
    `boxDescent_isDescentDirection_of_isEndpointC1On`,
    `boxDescent_isDescentDirection_of_contMarkovDiffOn`
  * Remark 2 -> `remark2Dir`, `mem_zero_markovSub_iff_affineParam`,
    `remark2Dir_isDescentDirection_of_isEndpointC1On`,
    `remark2Dir_isDescentDirection_of_contMarkovDiffOn`
  * Eq. (6) & lines 465–483 -> `exactLineSearch_compLt_of_convexOn`,
    `convexOn_ray_isMinOn_Ioi_iff_fderiv_eq_zero`, `erratum3b_lowerUpperGrad_lineSearch_fails`,
    `descentSequence_compStrictLe_of_convexOn`

## Formalization notes

* Theorem 4.1 (lines 446–454): the hypothesis `0 ∉ int(gᵢ(x))` with bare differentiability allows
  `gᵢ = [0, 0]`, boundary `0 ∈ gᵢ` (`F(x) = [0, x² + x + 1]` at `0`), and merely partially
  differentiable discontinuous functions. Repaired using `0 ∉ gᵢ(x)` with `n ≥ 1` (`boxDescent_*`)
  or `0 ∈ gᵢ(x) → dᵢ = 0` when `¬ IsCriticalPoint F x` (`remark2Dir_*`) under `IsEndpointC1On` or
  `ContMarkovDiffOn`.
* Lines 474–475: the exact convex line-search derivative formula substitutes the coordinatewise
  min/max gradients `g̲, g̅` from Notation 1 for the actual endpoint gradients `∇F̲, ∇F̅`;
  refuted in `erratum3b_lowerUpperGrad_lineSearch_fails` and repaired in
  `convexOn_ray_isMinOn_Ioi_iff_fderiv_eq_zero`. See `README.md` (`## Formalization Notes`).
-/

public section

open Filter Set Topology NonemptyInterval
open scoped NonemptyInterval

namespace Papers.arxiv_1907_09940

section CriticalAndWeak

variable {n : ℕ}

/-- `x` is a critical point of `F` if there is no `d ∈ ℝⁿ` satisfying `⟪p, d⟫ < 0` for all `p`
with `pᵢ ∈ ∂ᵢ F(x)` for every `i`. -/
@[expose] def IsCriticalPoint (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ¬ ∃ d : EuclideanSpace ℝ (Fin n),
    ∀ p : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, p i ∈ intervalPartialDeriv F i x) → inner ℝ p d < 0

theorem isCriticalPoint_def (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsCriticalPoint F x ↔
      ¬ ∃ d : EuclideanSpace ℝ (Fin n),
        ∀ p : EuclideanSpace ℝ (Fin n),
          (∀ i : Fin n, p i ∈ intervalPartialDeriv F i x) → inner ℝ p d < 0 :=
  Iff.rfl

/-- `x` is a critical point of `F` if and only if no `d ∈ ℝⁿ` satisfies
`∑ i, dᵢ • ∂ᵢ F(x) ≺ᵢ 0`. -/
theorem isCriticalPoint_iff_not_exists_box_compLt_zero
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsCriticalPoint F x ↔
      ¬ ∃ d : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, d i • intervalPartialDeriv F i x ≺ᵢ 0 := by
  simp only [isCriticalPoint_def, box_compLt_zero_iff]

/-- `x` is a critical point of `F` if and only if `0 ∈ ∂ᵢ F(x)` for every coordinate `i`. -/
theorem isCriticalPoint_iff_forall_zero_mem
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsCriticalPoint F x ↔ ∀ i : Fin n, (0 : ℝ) ∈ intervalPartialDeriv F i x := by
  constructor
  · intro hcrit i
    by_contra hnot
    let g := intervalPartialDeriv F i x
    let c : ℝ := -(g.fst + g.snd) / 2
    let d : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i c
    apply hcrit
    refine ⟨d, fun p hp ↦ ?_⟩
    have hsum : inner ℝ p d = p i * c := by
      rw [EuclideanSpace.inner_single_right]
      simp [c, mul_comm]
    rw [hsum]
    have hp_mem := hp i
    rcases lt_or_ge 0 g.fst with hpos | hle
    · have hc_neg : c < 0 := by dsimp [c]; linarith [g.fst_le_snd]
      have hpa : 0 < p i := lt_of_lt_of_le hpos hp_mem.1
      exact mul_neg_of_pos_of_neg hpa hc_neg
    · have hgsnd : g.snd < 0 := by
        by_contra hge
        exact hnot ⟨hle, not_lt.mp hge⟩
      have hc_pos : 0 < c := by dsimp [c]; linarith [g.fst_le_snd]
      have hpb : p i < 0 := lt_of_le_of_lt hp_mem.2 hgsnd
      exact mul_neg_of_neg_of_pos hpb hc_pos
  · intro hzero ⟨d, hd⟩
    have h0 : inner ℝ (0 : EuclideanSpace ℝ (Fin n)) d < 0 :=
      hd 0 fun i ↦ by simpa using hzero i
    rw [inner_zero_left] at h0
    exact lt_irrefl 0 h0

/-- Weakly efficient solution of `min_{y ∈ Ω} F(y)`: `x ∈ Ω` and no `y ∈ Ω` satisfies
`F y ≺ᵢ F x`. -/
@[expose] def IsWeakEfficientOn (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ Ω ∧ ∀ y ∈ Ω, ¬ F y ≺ᵢ F x

/-- Locally weakly efficient point of `F`: there exists a neighborhood `U` of `x` on which no
point `y ∈ U` satisfies `F y ≺ᵢ F x`. -/
@[expose] def IsLocalWeakEfficient (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ y ∈ U, ¬ F y ≺ᵢ F x

theorem isWeakEfficientOn_def (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    IsWeakEfficientOn F Ω x ↔ x ∈ Ω ∧ ∀ y ∈ Ω, ¬ F y ≺ᵢ F x := Iff.rfl

theorem isLocalWeakEfficient_def (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLocalWeakEfficient F x ↔ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ¬ F y ≺ᵢ F x := Iff.rfl

/-- Every weakly efficient solution on an open set `Ω` is locally weakly efficient. -/
theorem IsWeakEfficientOn.isLocalWeakEfficient
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hopen : IsOpen Ω) (h : IsWeakEfficientOn F Ω x) : IsLocalWeakEfficient F x :=
  ⟨Ω, hopen.mem_nhds h.1, h.2⟩

private lemma isCriticalPoint_of_not_exists_descent
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hweak : IsLocalWeakEfficient F x)
    (hdesc_of_box : ∀ d : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, d i • intervalPartialDeriv F i x) ≺ᵢ 0 → IsDescentDirection F x d) :
    IsCriticalPoint F x := by
  rw [isCriticalPoint_iff_not_exists_box_compLt_zero]
  rintro ⟨d, hd⟩
  obtain ⟨δ, hδ, hlt⟩ := hdesc_of_box d hd
  rcases hweak with ⟨U, hU, hno⟩
  have htend : Tendsto (fun α : ℝ ↦ x + α • d) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun α : ℝ ↦ x + α • d) :=
      continuous_const.add ((continuous_id : Continuous (fun α : ℝ ↦ α)).smul continuous_const)
    simpa using hc.tendsto 0
  have hev : ∀ᶠ α in 𝓝 (0 : ℝ), x + α • d ∈ U := htend hU
  rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
  set α := min (δ / 2) (ε / 2)
  have hα_pos : 0 < α := lt_min (half_pos hδ) (half_pos hε)
  have hα_lt_δ : α < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hα_lt_ε : α < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hU_mem : x + α • d ∈ U := hball (by simpa [Real.dist_eq, abs_of_pos hα_pos] using hα_lt_ε)
  exact hno (x + α • d) hU_mem (hlt α ⟨hα_pos, hα_lt_δ⟩)

/-- Every locally weakly efficient point of an endpoint `C¹` interval function on an open set `Ω`
is a critical point of `F`. -/
theorem IsLocalWeakEfficient.isCriticalPoint_of_isEndpointC1On
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) (hC1 : IsEndpointC1On F Ω) (hweak : IsLocalWeakEfficient F x) :
    IsCriticalPoint F x :=
  isCriticalPoint_of_not_exists_descent hweak
    fun _ hd ↦ isDescentDirection_of_isEndpointC1On hopen hx hC1 hd

/-- Every locally weakly efficient point of a continuously metric Markov--Fr\'echet differentiable
function on an open set `Ω` is a critical point of `F`. -/
theorem IsLocalWeakEfficient.isCriticalPoint_of_contMarkovDiffOn
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) (hC1 : ContMarkovDiffOn F Ω) (hweak : IsLocalWeakEfficient F x) :
    IsCriticalPoint F x :=
  isCriticalPoint_of_not_exists_descent hweak
    fun _ hd ↦ isDescentDirection_of_contMarkovDiffOn hopen hx hC1 hd

/-- Every weakly efficient solution on an open set `Ω` of an endpoint `C¹` interval function is a
critical point of `F`. -/
theorem IsWeakEfficientOn.isCriticalPoint_of_isEndpointC1On
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hC1 : IsEndpointC1On F Ω) (hweak : IsWeakEfficientOn F Ω x) :
    IsCriticalPoint F x :=
  (hweak.isLocalWeakEfficient hopen).isCriticalPoint_of_isEndpointC1On hopen hweak.1 hC1

end CriticalAndWeak

section Errata2

/-- Counterexample with vanishing partial derivative `∂₀ F(x) = [0, 0]`: `0 ∉ interior [0, 0]`
holds vacuously and `0 ∈ 0 ⊖ₘ [0, 0]`, yet `d = 0` is not a descent direction. -/
theorem erratum2_zero_partial_not_descent :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ)
      (x d : EuclideanSpace ℝ (Fin 1)),
      IsEndpointC1On F univ ∧
      (∀ i : Fin 1, (0 : ℝ) ∉ interior (intervalPartialDeriv F i x : Set ℝ)) ∧
      (∀ i : Fin 1, d i ∈ markovSub 0 (intervalPartialDeriv F i x)) ∧
      ¬ IsDescentDirection F x d := by
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun _ ↦ 0
  have hC1 : IsEndpointC1On F univ := by
    refine ⟨fun x _ ↦ isEndpointDiffAt_const 0 x, ?_, ?_⟩
    · have : fderiv ℝ (fun y ↦ (F y).fst) = 0 := funext fun x ↦ by
        exact (hasFDerivAt_const (0 : ℝ) x).fderiv
      rw [this]; exact continuous_zero.continuousOn
    · have : fderiv ℝ (fun y ↦ (F y).snd) = 0 := funext fun x ↦ by
        exact (hasFDerivAt_const (0 : ℝ) x).fderiv
      rw [this]; exact continuous_zero.continuousOn
  refine ⟨F, 0, 0, hC1, fun i ↦ ?_, fun i ↦ ?_, fun h ↦ h.ne_zero rfl⟩
  · change (0 : ℝ) ∉ interior ((intervalPartialDeriv (fun _ ↦ (0 : NonemptyInterval ℝ)) i 0 :
      NonemptyInterval ℝ) : Set ℝ)
    rw [intervalPartialDeriv_const, coe_def, interior_Icc]
    simp
  · change (0 : ℝ) ∈ markovSub 0 (intervalPartialDeriv (fun _ ↦ (0 : NonemptyInterval ℝ)) i 0)
    rw [intervalPartialDeriv_const, markovSub_zero, NonemptyInterval.mem_def]
    exact ⟨le_rfl, le_rfl⟩

/-- Counterexample with boundary zero `0 ∈ ∂gᵢ(x)`: for `F(x) = [0, x² + x + 1]` on `ℝ`,
`g₀(0) = [0, 1]` satisfies `0 ∉ interior [0, 1]`, yet no `d ∈ 0 ⊖ₘ g₀(0) = [-1, 0]` is a
descent direction at `0`. -/
theorem erratum2_boundary_zero_not_descent :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ)
      (x : EuclideanSpace ℝ (Fin 1)),
      IsEndpointC1On F univ ∧
      (∀ i : Fin 1, (0 : ℝ) ∉ interior (intervalPartialDeriv F i x : Set ℝ)) ∧
      ∀ d : EuclideanSpace ℝ (Fin 1),
        (∀ i : Fin 1, d i ∈ markovSub 0 (intervalPartialDeriv F i x)) →
        ¬ IsDescentDirection F x d := by
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦
    ⟨(0, (x 0) ^ 2 + x 0 + 1), by nlinarith [sq_nonneg (x 0 + 1 / 2)]⟩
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
    have heq_df : (x 0 • p + x 0 • p) + p = df2 x := by simp [df2, add_smul, two_mul]
    have hfun : ((fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) *
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) +
        fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) + (fun _ ↦ (1 : ℝ)) =
        fun y ↦ (F y).snd := by
      ext y; simp [F, sq, add_assoc]
    exact heq_df ▸ hfun ▸ ((hp.mul hp).add hp).add_const (1 : ℝ)
  have hC1 : IsEndpointC1On F univ := by
    refine ⟨fun x _ ↦ ⟨(hf1 x).differentiableAt, (hf2 x).differentiableAt⟩, ?_, ?_⟩
    · have : fderiv ℝ (fun y ↦ (F y).fst) = 0 := funext fun x ↦ (hf1 x).fderiv
      rw [this]; exact continuous_zero.continuousOn
    · have : fderiv ℝ (fun y ↦ (F y).snd) = df2 := funext fun x ↦ (hf2 x).fderiv
      rw [this]
      exact ((continuous_const.mul p.continuous).add continuous_const |>.smul
        continuous_const).continuousOn
  have hp_val : intervalPartialDeriv F 0 0 = ⟨(0, 1), zero_le_one⟩ := by
    have hbase := (hC1.1 0 (mem_univ 0)).intervalPartialDeriv_eq 0
    have hp1 : p (EuclideanSpace.single (0 : Fin 1) 1) = 1 := by simp [p]
    rw [(hf1 0).fderiv, (hf2 0).fderiv] at hbase
    simpa [df2, hp1] using hbase
  refine ⟨F, 0, hC1, fun i ↦ ?_, fun d _ hdesc ↦ ?_⟩
  · rw [Fin.eq_zero i, hp_val, coe_def, interior_Icc]
    simp
  · rcases hdesc with ⟨δ, hδ, hlt⟩
    have hcomp := hlt (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
    have hfst : (F (0 + (δ / 2) • d)).fst < (F 0).fst := hcomp.1
    simp [F] at hfst

/-- Counterexample under partial differentiability alone: on `ℝ²`,
`F(x) = pure (x₁ + x₂ + 1_{x₁ ≠ 0 ∧ x₂ ≠ 0})` has partial derivatives `∂ᵢ F(0) = pure 1` (so
`0 ∉ ∂ᵢ F(0)` for all `i`), yet `d = (-1, -1)` with `dᵢ ∈ 0 ⊖ₘ ∂ᵢ F(0)` is not a descent
direction at `0`. -/
theorem erratum2_partial_only_not_descent :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (x d : EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, IntervalPartialDifferentiableAt F i x) ∧
      (∀ i : Fin 2, (0 : ℝ) ∉ intervalPartialDeriv F i x) ∧
      (∀ i : Fin 2, d i ∈ markovSub 0 (intervalPartialDeriv F i x)) ∧
      ¬ IsDescentDirection F x d := by
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ := fun x ↦
    NonemptyInterval.pure (x 0 + x 1 + if x 0 ≠ 0 ∧ x 1 ≠ 0 then (1 : ℝ) else 0)
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let d : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), -1]
  have hpart : ∀ i : Fin 2, HasIntervalPartialDerivAt F (NonemptyInterval.pure 1) i x := by
    intro i
    rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hline : (fun t : ℝ ↦ F (x + t • EuclideanSpace.single (0 : Fin 2) 1)) =
          fun t : ℝ ↦ NonemptyInterval.pure t := by
        ext1 t
        have h0 : (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = t := by simp [x]
        have h1 : (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp [x]
        simp [F, h0, h1]
      rw [hline]
      exact HasMarkovDerivAt.pure_of_hasDerivAt (hasDerivAt_id 0)
    · have hline : (fun t : ℝ ↦ F (x + t • EuclideanSpace.single (1 : Fin 2) 1)) =
          fun t : ℝ ↦ NonemptyInterval.pure t := by
        ext1 t
        have h0 : (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp [x]
        have h1 : (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = t := by simp [x]
        simp [F, h0, h1]
      rw [hline]
      exact HasMarkovDerivAt.pure_of_hasDerivAt (hasDerivAt_id 0)
  have hp_eq : ∀ i : Fin 2, intervalPartialDeriv F i x = NonemptyInterval.pure 1 :=
    fun i ↦ (hpart i).intervalPartialDeriv
  refine ⟨F, x, d, fun i ↦ ⟨NonemptyInterval.pure 1, hpart i⟩, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [hp_eq i, NonemptyInterval.mem_pure]; norm_num
  · rw [hp_eq i, zero_markovSub, NonemptyInterval.smul_pure, mul_one,
      NonemptyInterval.mem_pure]
    fin_cases i <;> simp [d]
  · rintro ⟨δ, hδ, hlt⟩
    set α : ℝ := min (δ / 2) (1 / 4)
    have hα_pos : 0 < α := lt_min (half_pos hδ) (by norm_num)
    have hα_lt : α < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hα_le : α ≤ 1 / 4 := min_le_right _ _
    have h0 : (x + α • d) 0 = -α := by simp [x, d]
    have h1 : (x + α • d) 1 = -α := by simp [x, d]
    have hne : -α ≠ 0 := neg_ne_zero.mpr hα_pos.ne'
    have hcomp := (hlt α ⟨hα_pos, hα_lt⟩).1
    have hFx : (F x).fst = 0 := by simp [F, x]
    have hF1 : (F (x + α • d)).fst = -α + -α + 1 := by
      simp [F, h0, h1, hne]
    linarith

end Errata2

section BoxDescentAndRemark2

variable {n : ℕ}

private lemma snd_sum_interval (s : Finset (Fin n)) (f : Fin n → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma snd_smul_neg_of_zero_notMem {a : NonemptyInterval ℝ} {y : ℝ}
    (h0 : (0 : ℝ) ∉ a) (hy : y ∈ markovSub 0 a) : (y • a).snd < 0 := by
  rw [zero_markovSub_eq_neg, mem_def, fst_neg, snd_neg] at hy
  rcases lt_or_ge 0 a.fst with hpos | hle
  · have hy_neg : y < 0 := lt_of_le_of_lt hy.2 (neg_lt_zero.mpr hpos)
    rw [smul_of_nonpos hy_neg.le]
    exact mul_neg_of_neg_of_pos hy_neg hpos
  · have hasnd : a.snd < 0 := by
      by_contra hge
      exact h0 ⟨hle, not_lt.mp hge⟩
    have hy_pos : 0 < y := lt_of_lt_of_le (neg_pos.mpr hasnd) hy.1
    rw [smul_of_nonneg hy_pos.le]
    exact mul_neg_of_pos_of_neg hy_pos hasnd

/-- Box-descent inequality for nonzero-coordinate non-zero partial intervals: if `n ≥ 1`,
`0 ∉ gᵢ` for all `i`, and `dᵢ ∈ 0 ⊖ₘ gᵢ` for all `i`, then `∑ i, dᵢ • gᵢ ≺ᵢ 0`. -/
theorem boxDescent_compLt_zero_of_zero_notMem [NeZero n] (g : Fin n → NonemptyInterval ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (h0 : ∀ i : Fin n, (0 : ℝ) ∉ g i)
    (hd : ∀ i : Fin n, d i ∈ markovSub 0 (g i)) :
    (∑ i : Fin n, d i • g i) ≺ᵢ 0 := by
  rw [compLt_zero_iff, snd_sum_interval]
  exact Finset.sum_neg (fun i _ ↦ snd_smul_neg_of_zero_notMem (h0 i) (hd i))
    ⟨0, Finset.mem_univ 0⟩

/-- Box-descent sufficient condition (`IsEndpointC1On` form): if `n ≥ 1`, `F` is endpoint `C¹` on
an open set `Ω` containing `x`, `0 ∉ ∂ᵢ F(x)` for all `i`, and `dᵢ ∈ 0 ⊖ₘ ∂ᵢ F(x)` for all `i`,
then `d` is a descent direction of `F` at `x`. -/
theorem boxDescent_isDescentDirection_of_isEndpointC1On [NeZero n]
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω)
    {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hC1 : IsEndpointC1On F Ω)
    (h0 : ∀ i : Fin n, (0 : ℝ) ∉ intervalPartialDeriv F i x)
    (hd : ∀ i : Fin n, d i ∈ markovSub 0 (intervalPartialDeriv F i x)) :
    IsDescentDirection F x d :=
  isDescentDirection_of_isEndpointC1On hopen hx hC1
    (boxDescent_compLt_zero_of_zero_notMem (intervalGrad F x) d h0 hd)

/-- Box-descent sufficient condition (`ContMarkovDiffOn` form): if `n ≥ 1`, `F` is continuously
metric Markov--Fr\'echet differentiable on an open set `Ω` containing `x`, `0 ∉ ∂ᵢ F(x)` for all
`i`, and `dᵢ ∈ 0 ⊖ₘ ∂ᵢ F(x)` for all `i`, then `d` is a descent direction of `F` at `x`. -/
theorem boxDescent_isDescentDirection_of_contMarkovDiffOn [NeZero n]
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω)
    {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hC1 : ContMarkovDiffOn F Ω)
    (h0 : ∀ i : Fin n, (0 : ℝ) ∉ intervalPartialDeriv F i x)
    (hd : ∀ i : Fin n, d i ∈ markovSub 0 (intervalPartialDeriv F i x)) :
    IsDescentDirection F x d :=
  isDescentDirection_of_contMarkovDiffOn hopen hx hC1
    (boxDescent_compLt_zero_of_zero_notMem (intervalGrad F x) d h0 hd)

/-- Constructive descent direction vector parameterized by `t : Fin n → ℝ`: sets coordinate `i`
to `0` when `0 ∈ ∂ᵢ F(x)` and to `-(∂ᵢ F(x)).snd + tᵢ ((∂ᵢ F(x)).snd - (∂ᵢ F(x)).fst)`
otherwise. -/
@[expose] noncomputable def remark2Dir (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact WithLp.toLp 2 fun i ↦
    if (0 : ℝ) ∈ intervalPartialDeriv F i x then 0
    else -(intervalPartialDeriv F i x).snd +
      t i * ((intervalPartialDeriv F i x).snd - (intervalPartialDeriv F i x).fst)

/-- When `0 ∈ ∂ᵢ F(x)`, coordinate `i` of `remark2Dir F x t` equals `0`. -/
theorem remark2Dir_eq_zero_of_mem {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : Fin n → ℝ} {i : Fin n}
    (h : (0 : ℝ) ∈ intervalPartialDeriv F i x) :
    remark2Dir F x t i = 0 := by
  classical
  change (if (0 : ℝ) ∈ intervalPartialDeriv F i x then 0
    else -(intervalPartialDeriv F i x).snd +
      t i * ((intervalPartialDeriv F i x).snd - (intervalPartialDeriv F i x).fst)) = 0
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- When `0 ∉ ∂ᵢ F(x)`, coordinate `i` of `remark2Dir F x t` equals
`-(∂ᵢ F(x)).snd + tᵢ ((∂ᵢ F(x)).snd - (∂ᵢ F(x)).fst)`. -/
theorem remark2Dir_eq_of_notMem {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : Fin n → ℝ} {i : Fin n}
    (h : (0 : ℝ) ∉ intervalPartialDeriv F i x) :
    remark2Dir F x t i = -(intervalPartialDeriv F i x).snd +
      t i * ((intervalPartialDeriv F i x).snd - (intervalPartialDeriv F i x).fst) := by
  classical
  change (if (0 : ℝ) ∈ intervalPartialDeriv F i x then 0
    else -(intervalPartialDeriv F i x).snd +
      t i * ((intervalPartialDeriv F i x).snd - (intervalPartialDeriv F i x).fst)) = _
  exact ite_eq_right_iff.mpr fun hm ↦ absurd hm h

/-- Affine parameterization of `0 ⊖ₘ a = [-a.snd, -a.fst]`: `y ∈ 0 ⊖ₘ a` if and only if
`y = -a.snd + t * (a.snd - a.fst)` for some `t ∈ [0, 1]`. -/
theorem mem_zero_markovSub_iff_affineParam {a : NonemptyInterval ℝ} {y : ℝ} :
    y ∈ markovSub 0 a ↔ ∃ t ∈ Icc (0 : ℝ) 1, y = -a.snd + t * (a.snd - a.fst) := by
  rw [zero_markovSub_eq_neg, mem_def, fst_neg, snd_neg]
  constructor
  · rintro ⟨hy1, hy2⟩
    rcases eq_or_lt_of_le a.fst_le_snd with heq | hlt
    · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
      linarith
    · have hden : 0 < a.snd - a.fst := sub_pos.mpr hlt
      refine ⟨(y + a.snd) / (a.snd - a.fst), ⟨div_nonneg (by linarith) hden.le,
        (div_le_one hden).mpr (by linarith)⟩, ?_⟩
      rw [div_mul_cancel₀ _ hden.ne']
      ring
  · rintro ⟨t, ht, rfl⟩
    have hdiff : 0 ≤ a.snd - a.fst := sub_nonneg.mpr a.fst_le_snd
    constructor <;> nlinarith [ht.1, ht.2]

/-- If `x` is not a critical point of `F` and `tᵢ ∈ [0, 1]` for all `i`, then `remark2Dir F x t`
satisfies `∑ i, (remark2Dir F x t)ᵢ • ∂ᵢ F(x) ≺ᵢ 0`. -/
theorem remark2Dir_box_compLt_zero
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {t : Fin n → ℝ} (hnc : ¬ IsCriticalPoint F x) (ht : ∀ i : Fin n, t i ∈ Icc (0 : ℝ) 1) :
    (∑ i : Fin n, remark2Dir F x t i • intervalPartialDeriv F i x) ≺ᵢ 0 := by
  classical
  rw [isCriticalPoint_iff_forall_zero_mem] at hnc
  push Not at hnc
  rcases hnc with ⟨i₀, hi₀⟩
  rw [compLt_zero_iff, snd_sum_interval]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (remark2Dir F x t i • intervalPartialDeriv F i x).snd ≤ 0 := by
    intro i _
    by_cases h0 : (0 : ℝ) ∈ intervalPartialDeriv F i x
    · rw [remark2Dir_eq_zero_of_mem h0]; simp
    · rw [remark2Dir_eq_of_notMem h0]
      have hy : -(intervalPartialDeriv F i x).snd +
          t i * ((intervalPartialDeriv F i x).snd - (intervalPartialDeriv F i x).fst) ∈
          markovSub 0 (intervalPartialDeriv F i x) :=
        mem_zero_markovSub_iff_affineParam.mpr ⟨t i, ht i, rfl⟩
      exact (snd_smul_neg_of_zero_notMem h0 hy).le
  have hlt0 : (remark2Dir F x t i₀ • intervalPartialDeriv F i₀ x).snd < 0 := by
    rw [remark2Dir_eq_of_notMem hi₀]
    exact snd_smul_neg_of_zero_notMem hi₀
      (mem_zero_markovSub_iff_affineParam.mpr ⟨t i₀, ht i₀, rfl⟩)
  have hsum : ∑ i ∈ Finset.univ, (remark2Dir F x t i • intervalPartialDeriv F i x).snd =
      (remark2Dir F x t i₀ • intervalPartialDeriv F i₀ x).snd +
        ∑ i ∈ Finset.univ.erase i₀,
          (remark2Dir F x t i • intervalPartialDeriv F i x).snd :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
  have hrest : ∑ i ∈ Finset.univ.erase i₀,
      (remark2Dir F x t i • intervalPartialDeriv F i x).snd ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ hle i (Finset.mem_univ i)
  linarith

/-- At any non-critical point `x ∈ Ω` of an endpoint `C¹` function on an open set `Ω`, every
`remark2Dir F x t` with `tᵢ ∈ [0, 1]` is a descent direction of `F` at `x`. -/
theorem remark2Dir_isDescentDirection_of_isEndpointC1On
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hC1 : IsEndpointC1On F Ω)
    (hnc : ¬ IsCriticalPoint F x) {t : Fin n → ℝ} (ht : ∀ i : Fin n, t i ∈ Icc (0 : ℝ) 1) :
    IsDescentDirection F x (remark2Dir F x t) :=
  isDescentDirection_of_isEndpointC1On hopen hx hC1 (remark2Dir_box_compLt_zero hnc ht)

/-- At any non-critical point `x ∈ Ω` of a continuously metric Markov--Fr\'echet differentiable
function on an open set `Ω`, every `remark2Dir F x t` with `tᵢ ∈ [0, 1]` is a descent direction
of `F` at `x`. -/
theorem remark2Dir_isDescentDirection_of_contMarkovDiffOn
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hC1 : ContMarkovDiffOn F Ω)
    (hnc : ¬ IsCriticalPoint F x) {t : Fin n → ℝ} (ht : ∀ i : Fin n, t i ∈ Icc (0 : ℝ) 1) :
    IsDescentDirection F x (remark2Dir F x t) :=
  isDescentDirection_of_contMarkovDiffOn hopen hx hC1 (remark2Dir_box_compLt_zero hnc ht)

end BoxDescentAndRemark2

section LineSearchAndSequence

variable {n : ℕ}

private lemma convexOn_eval_lt_zero_of_ray_descent {φ : ℝ → ℝ} {α₁ α : ℝ}
    (hconv : ConvexOn ℝ (Ici 0) φ) (hray : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, φ t < φ 0)
    (hα1 : 0 < α₁) (hmin : IsMinOn φ (Ioi 0) α₁) (hα_pos : 0 < α) (hα_le : α ≤ α₁) :
    φ α < φ 0 := by
  rcases hray with ⟨δ, hδ, hlt⟩
  set t₀ := min (δ / 2) α₁
  have ht0_pos : 0 < t₀ := lt_min (half_pos hδ) hα1
  have ht0_lt_δ : t₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hmin_lt : φ α₁ < φ 0 :=
    (hmin ht0_pos).trans_lt (hlt t₀ ⟨ht0_pos, ht0_lt_δ⟩)
  set s := α / α₁
  have hs_pos : 0 < s := div_pos hα_pos hα1
  have hs_le : s ≤ 1 := (div_le_one hα1).mpr hα_le
  have hineq := hconv.2 (le_rfl : (0 : ℝ) ∈ Ici 0) (hα1.le : α₁ ∈ Ici 0)
    (sub_nonneg.mpr hs_le) hs_pos.le (sub_add_cancel 1 s)
  have harg : (1 - s) • (0 : ℝ) + s • α₁ = α := by
    simp only [smul_eq_mul, mul_zero, zero_add, s]
    exact div_mul_cancel₀ α hα1.ne'
  rw [harg] at hineq
  simp only [smul_eq_mul] at hineq
  nlinarith

/-- Exact convex line-search step length: if `d` is a descent direction of `F` at `x`, both
endpoint functions `α ↦ (F (x + α • d)).fst` and `α ↦ (F (x + α • d)).snd` are convex on
`[0, ∞)`, and `α₁, α₂ > 0` minimize them on `(0, ∞)`, then `α = min α₁ α₂ > 0` gives strict
descent `F (x + α • d) ≺ᵢ F x` (and hence `⪯ᵢ`). -/
theorem exactLineSearch_compLt_of_convexOn
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {α₁ α₂ : ℝ}
    (hconv1 : ConvexOn ℝ (Ici 0) fun α : ℝ ↦ (F (x + α • d)).fst)
    (hconv2 : ConvexOn ℝ (Ici 0) fun α : ℝ ↦ (F (x + α • d)).snd)
    (hdesc : IsDescentDirection F x d)
    (hα1 : 0 < α₁) (hmin1 : IsMinOn (fun α : ℝ ↦ (F (x + α • d)).fst) (Ioi 0) α₁)
    (hα2 : 0 < α₂) (hmin2 : IsMinOn (fun α : ℝ ↦ (F (x + α • d)).snd) (Ioi 0) α₂) :
    0 < min α₁ α₂ ∧ F (x + (min α₁ α₂) • d) ≺ᵢ F x := by
  rcases hdesc with ⟨δ, hδ, hlt⟩
  have hmin_pos : 0 < min α₁ α₂ := lt_min hα1 hα2
  have hx0 : x + (0 : ℝ) • d = x := by simp
  have hfst : (F (x + (min α₁ α₂) • d)).fst < (F x).fst := by
    conv_rhs => rw [← hx0]
    refine convexOn_eval_lt_zero_of_ray_descent hconv1 ?_ hα1 hmin1 hmin_pos (min_le_left _ _)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [hx0]
    exact (hlt t ht).1
  have hsnd : (F (x + (min α₁ α₂) • d)).snd < (F x).snd := by
    conv_rhs => rw [← hx0]
    refine convexOn_eval_lt_zero_of_ray_descent hconv2 ?_ hα2 hmin2 hmin_pos (min_le_right _ _)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [hx0]
    exact (hlt t ht).2
  exact ⟨hmin_pos, ⟨hfst, hsnd⟩⟩

/-- Convex first-order ray optimality criterion: for a real function `f : ℝⁿ → ℝ` that is convex
along `t ↦ f (x + t • d)` on `[0, ∞)` and Fr\'echet differentiable at `x + α • d` (`α > 0`),
`α` minimizes `t ↦ f (x + t • d)` on `(0, ∞)` if and only if the directional derivative
`fderiv ℝ f (x + α • d) d = 0`. -/
theorem convexOn_ray_isMinOn_Ioi_iff_fderiv_eq_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hconv : ConvexOn ℝ (Ici 0) fun t : ℝ ↦ f (x + t • d))
    (hα : 0 < α) (hdiff : DifferentiableAt ℝ f (x + α • d)) :
    IsMinOn (fun t : ℝ ↦ f (x + t • d)) (Ioi 0) α ↔ fderiv ℝ f (x + α • d) d = 0 := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • d)
  have hline : HasFDerivAt (fun t : ℝ ↦ x + t • d)
      (ContinuousLinearMap.toSpanSingleton ℝ d) α :=
    (ContinuousLinearMap.toSpanSingleton ℝ d).hasFDerivAt.const_add x
  have hderiv : HasDerivAt φ (fderiv ℝ f (x + α • d) d) α := by
    simpa [φ, Function.comp_def] using (hdiff.hasFDerivAt.comp α hline).hasDerivAt
  constructor
  · intro hmin
    exact (hmin.isLocalMin (Ioi_mem_nhds hα)).hasDerivAt_eq_zero hderiv
  · intro hzero y hy
    have hd0 : HasDerivAt φ 0 α := hzero ▸ hderiv
    rcases lt_trichotomy y α with hlt | rfl | hgt
    · have hslope := hconv.slope_le_of_hasDerivAt hy.le hα.le hlt hd0
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hslope
      exact sub_nonpos.mp hslope
    · exact le_rfl
    · have hslope := hconv.le_slope_of_hasDerivAt hα.le hy.le hgt hd0
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt), zero_mul] at hslope
      exact sub_nonneg.mp hslope

/-- Counterexample showing that replacing endpoint gradients with `lowerGrad` and `upperGrad` in
convex line search can fail: on `ℝ²`, the globally smooth convex-endpoint function
`F(x₁, x₂) = [x₁² + (x₂ - 2)², (x₁ - 2)² + x₂² + (x₁ - x₂)² + 100]` along `x₀ = 0`,
`d = (1, 1)` has `α = 1` as the unique exact line-search minimizer of both endpoints on `(0, ∞)`,
yet `{α > 0 : ⟪g̅(α d), d⟫ = 0} = ∅` and `{α > 0 : ⟪g̲(α d), d⟫ = 0} = {2}` (yielding no
descent `F(2d) = F(0)`). -/
theorem erratum3b_lowerUpperGrad_lineSearch_fails :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (x₀ d : EuclideanSpace ℝ (Fin 2)),
      IsEndpointC1On F univ ∧
      IsDescentDirection F x₀ d ∧
      (ConvexOn ℝ univ (fun α : ℝ ↦ (F (x₀ + α • d)).fst) ∧
        IsMinOn (fun α : ℝ ↦ (F (x₀ + α • d)).fst) (Ioi 0) 1) ∧
      (ConvexOn ℝ univ (fun α : ℝ ↦ (F (x₀ + α • d)).snd) ∧
        IsMinOn (fun α : ℝ ↦ (F (x₀ + α • d)).snd) (Ioi 0) 1) ∧
      ({α : ℝ | 0 < α ∧ inner ℝ (upperGrad F (x₀ + α • d)) d = 0} = ∅) ∧
      (∀ α : ℝ, 0 < α → (inner ℝ (lowerGrad F (x₀ + α • d)) d = 0 ↔ α = 2)) ∧
      F (x₀ + (2 : ℝ) • d) = F x₀ := by
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ := fun x ↦
    ⟨((x 0) ^ 2 + (x 1 - 2) ^ 2, (x 0 - 2) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 + 100), by
      nlinarith [sq_nonneg (x 0 - x 1 - 2)]⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let d : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let df1 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    fun x ↦ (2 * x 0) • p0 + (2 * (x 1 - 2)) • p1
  let df2 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    fun x ↦ (2 * (x 0 - 2) + 2 * (x 0 - x 1)) • p0 +
      (2 * x 1 - 2 * (x 0 - x 1)) • p1
  have hf1 : ∀ x, HasFDerivAt (fun y ↦ (F y).fst) (df1 x) x := by
    intro x
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) ((2 * x 0) • p0) x := by
      have hp := p0.hasFDerivAt (x := x)
      have hprod : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) *
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)) = fun y ↦ (y 0) ^ 2 := by
        ext y; simp [sq]
      have hdf : x 0 • p0 + x 0 • p0 = (2 * x 0) • p0 := by simp [two_mul, add_smul]
      exact hdf ▸ hprod ▸ hp.mul hp
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 - 2) ^ 2)
        ((2 * (x 1 - 2)) • p1) x := by
      have heq_lin : (fun y : EuclideanSpace ℝ (Fin 2) ↦ p1 y - 2) = fun y ↦ y 1 - 2 := rfl
      have hp := (p1.hasFDerivAt (x := x)).sub_const (2 : ℝ)
      have hprod : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - 2) *
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - 2)) = fun y ↦ (y 1 - 2) ^ 2 := by
        ext y; simp [sq]
      have hdf : (x 1 - 2) • p1 + (x 1 - 2) • p1 = (2 * (x 1 - 2)) • p1 := by
        simp [two_mul, add_smul]
      exact hdf ▸ hprod ▸ (heq_lin ▸ hp).mul (heq_lin ▸ hp)
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 + (y 1 - 2) ^ 2) =
        fun y ↦ (F y).fst := rfl
    exact hfun ▸ h0.add h1
  have hf2 : ∀ x, HasFDerivAt (fun y ↦ (F y).snd) (df2 x) x := by
    intro x
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - 2) ^ 2)
        ((2 * (x 0 - 2)) • p0) x := by
      have hp := (p0.hasFDerivAt (x := x)).sub_const (2 : ℝ)
      have hprod : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - 2) *
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - 2)) = fun y ↦ (y 0 - 2) ^ 2 := by
        ext y; simp [sq]
      have hdf : (x 0 - 2) • p0 + (x 0 - 2) • p0 = (2 * (x 0 - 2)) • p0 := by
        simp [two_mul, add_smul]
      exact hdf ▸ hprod ▸ hp.mul hp
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2) ((2 * x 1) • p1) x := by
      have hp := p1.hasFDerivAt (x := x)
      have hprod : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) *
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)) = fun y ↦ (y 1) ^ 2 := by
        ext y; simp [sq]
      have hdf : x 1 • p1 + x 1 • p1 = (2 * x 1) • p1 := by simp [two_mul, add_smul]
      exact hdf ▸ hprod ▸ hp.mul hp
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - y 1) (p0 - p1) x := by
      have heq : (⇑(p0 - p1) : EuclideanSpace ℝ (Fin 2) → ℝ) = fun y ↦ y 0 - y 1 := by
        ext y; simp [p0, p1]
      exact heq ▸ (p0 - p1).hasFDerivAt
    have hdiff_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - y 1) ^ 2)
        ((2 * (x 0 - x 1)) • (p0 - p1)) x := by
      have hprod : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - y 1) *
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - y 1)) = fun y ↦ (y 0 - y 1) ^ 2 := by
        ext y; simp [sq]
      have hdf : (x 0 - x 1) • (p0 - p1) + (x 0 - x 1) • (p0 - p1) =
          (2 * (x 0 - x 1)) • (p0 - p1) := by
        simp [two_mul, add_smul]
      exact hdf ▸ hprod ▸ hd.mul hd
    have hdf2 : (2 * (x 0 - 2)) • p0 + (2 * x 1) • p1 +
        (2 * (x 0 - x 1)) • (p0 - p1) = df2 x := by
      ext v
      simp [df2, p0, p1]
      ring
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ((y 0 - 2) ^ 2 + (y 1) ^ 2 + (y 0 - y 1) ^ 2) + 100) =
        fun y ↦ (F y).snd := rfl
    exact hfun ▸ hdf2 ▸ (((h0.add h1).add hdiff_sq).add_const (100 : ℝ))
  have hC1 : IsEndpointC1On F univ := by
    refine ⟨fun x _ ↦ ⟨(hf1 x).differentiableAt, (hf2 x).differentiableAt⟩, ?_, ?_⟩
    · have : fderiv ℝ (fun y ↦ (F y).fst) = df1 := funext fun x ↦ (hf1 x).fderiv
      rw [this]
      have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0) :=
        continuous_const.mul p0.continuous
      have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * (x 1 - 2)) :=
        continuous_const.mul (p1.continuous.sub continuous_const)
      exact ((hc0.smul continuous_const).add (hc1.smul continuous_const)).continuousOn
    · have : fderiv ℝ (fun y ↦ (F y).snd) = df2 := funext fun x ↦ (hf2 x).fderiv
      rw [this]
      have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          2 * (x 0 - 2) + 2 * (x 0 - x 1)) :=
        (continuous_const.mul (p0.continuous.sub continuous_const)).add
          (continuous_const.mul (p0.continuous.sub p1.continuous))
      have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          2 * x 1 - 2 * (x 0 - x 1)) :=
        (continuous_const.mul p1.continuous).sub
          (continuous_const.mul (p0.continuous.sub p1.continuous))
      exact ((hc0.smul continuous_const).add (hc1.smul continuous_const)).continuousOn
  have hp00 : p0 (EuclideanSpace.single (0 : Fin 2) 1) = 1 := by simp [p0]
  have hp10 : p1 (EuclideanSpace.single (0 : Fin 2) 1) = 0 := by simp [p1]
  have hp01 : p0 (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by simp [p0]
  have hp11 : p1 (EuclideanSpace.single (1 : Fin 2) 1) = 1 := by simp [p1]
  have hray1 : ∀ t : ℝ, (F (x₀ + t • d)).fst = 2 * t ^ 2 - 4 * t + 4 := by
    intro t
    have h0 : (x₀ + t • d) 0 = t := by simp [x₀, d]
    have h1 : (x₀ + t • d) 1 = t := by simp [x₀, d]
    simp only [F, h0, h1]
    ring
  have hray2 : ∀ t : ℝ, (F (x₀ + t • d)).snd = 2 * t ^ 2 - 4 * t + 104 := by
    intro t
    have h0 : (x₀ + t • d) 0 = t := by simp [x₀, d]
    have h1 : (x₀ + t • d) 1 = t := by simp [x₀, d]
    simp only [F, h0, h1]
    ring
  have h0_1 : (F x₀).fst = 4 := by simpa using hray1 0
  have h0_2 : (F x₀).snd = 104 := by simpa using hray2 0
  have hdesc : IsDescentDirection F x₀ d := by
    refine ⟨2, by norm_num, fun α hα ↦ ?_⟩
    rw [compLt_def, hray1 α, hray2 α, h0_1, h0_2]
    constructor <;> nlinarith [hα.1, hα.2]
  have hconv1 : ConvexOn ℝ univ (fun α : ℝ ↦ (F (x₀ + α • d)).fst) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, hray1]
    have hlin : b = 1 - a := by linarith
    subst hlin
    nlinarith [sq_nonneg (x - y), mul_nonneg ha (sub_nonneg.mpr (by linarith : a ≤ 1))]
  have hconv2 : ConvexOn ℝ univ (fun α : ℝ ↦ (F (x₀ + α • d)).snd) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, hray2]
    have hlin : b = 1 - a := by linarith
    subst hlin
    nlinarith [sq_nonneg (x - y), mul_nonneg ha (sub_nonneg.mpr (by linarith : a ≤ 1))]
  have hmin1 : IsMinOn (fun α : ℝ ↦ (F (x₀ + α • d)).fst) (Ioi 0) 1 := by
    intro α _
    change (F (x₀ + 1 • d)).fst ≤ (F (x₀ + α • d)).fst
    rw [hray1 1, hray1 α]
    nlinarith [sq_nonneg (α - 1)]
  have hmin2 : IsMinOn (fun α : ℝ ↦ (F (x₀ + α • d)).snd) (Ioi 0) 1 := by
    intro α _
    change (F (x₀ + 1 • d)).snd ≤ (F (x₀ + α • d)).snd
    rw [hray2 1, hray2 α]
    nlinarith [sq_nonneg (α - 1)]
  have hpart_ray : ∀ α : ℝ,
      intervalPartialDeriv F 0 (x₀ + α • d) = ⟨(2 * α - 4, 2 * α), by linarith⟩ ∧
      intervalPartialDeriv F 1 (x₀ + α • d) = ⟨(2 * α - 4, 2 * α), by linarith⟩ := by
    intro α
    have hx0 : (x₀ + α • d) 0 = α := by simp [x₀, d]
    have hx1 : (x₀ + α • d) 1 = α := by simp [x₀, d]
    constructor
    · rw [(hC1.1 _ (mem_univ _)).intervalPartialDeriv_eq 0, (hf1 _).fderiv, (hf2 _).fderiv]
      simp only [df1, df2, hp00, hp10, hx0, hx1, add_apply, smul_apply, smul_eq_mul, mul_zero,
        add_zero, mul_one]
      rw [unordered_of_ge (by linarith)]
      ext <;> ring
    · rw [(hC1.1 _ (mem_univ _)).intervalPartialDeriv_eq 1, (hf1 _).fderiv, (hf2 _).fderiv]
      simp only [df1, df2, hp01, hp11, hx0, hx1, add_apply, smul_apply, smul_eq_mul, mul_zero,
        zero_add, mul_one]
      rw [unordered_of_le (by linarith)]
      ext <;> ring
  have hupp_empty : {α : ℝ | 0 < α ∧ inner ℝ (upperGrad F (x₀ + α • d)) d = 0} = ∅ := by
    ext α
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hα
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      upperGrad_apply, (hpart_ray α).1, (hpart_ray α).2]
    have hd0 : d 0 = 1 := by simp [d]
    have hd1 : d 1 = 1 := by simp [d]
    rw [hd0, hd1]
    linarith
  have hlow_eq : ∀ α : ℝ, 0 < α →
      (inner ℝ (lowerGrad F (x₀ + α • d)) d = 0 ↔ α = 2) := by
    intro α _
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      lowerGrad_apply, (hpart_ray α).1, (hpart_ray α).2]
    have hd0 : d 0 = 1 := by simp [d]
    have hd1 : d 1 = 1 := by simp [d]
    rw [hd0, hd1]
    constructor <;> intro h <;> linarith
  have hF2 : F (x₀ + (2 : ℝ) • d) = F x₀ := by
    ext
    · rw [hray1 2, h0_1]; norm_num
    · rw [hray2 2, h0_2]; norm_num
  exact ⟨F, x₀, d, hC1, hdesc, ⟨hconv1, hmin1⟩, ⟨hconv2, hmin2⟩, hupp_empty, hlow_eq, hF2⟩

/-- **Iterative Descent Sequence Theorem**: if for every `k < K` the iterate `x k ∈ Ω` is
non-critical, `d k` satisfies the box-descent condition, both endpoint functions along
`t ↦ x k + t • d k` are convex on `[0, ∞)` with positive exact minimizers `α₁ k, α₂ k > 0`, and
`x (k + 1) = x k + min (α₁ k) (α₂ k) • d k`, then `F (x (k + 1)) ≺ᵢ F (x k)` (hence `⪯ᵢ`) at
every step and `F (x j) ≺ᵢ F (x i)` (and `⪯ᵢ`) for all `i < j ≤ K`. -/
theorem descentSequence_compStrictLe_of_convexOn
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω) (hC1 : IsEndpointC1On F Ω)
    (x d : ℕ → EuclideanSpace ℝ (Fin n)) (α₁ α₂ : ℕ → ℝ) (K : ℕ)
    (hxΩ : ∀ k < K, x k ∈ Ω)
    (hdir : ∀ k < K, (∑ i : Fin n, d k i • intervalPartialDeriv F i (x k)) ≺ᵢ 0)
    (hconv1 : ∀ k < K, ConvexOn ℝ (Ici 0) fun α : ℝ ↦ (F (x k + α • d k)).fst)
    (hconv2 : ∀ k < K, ConvexOn ℝ (Ici 0) fun α : ℝ ↦ (F (x k + α • d k)).snd)
    (hα1 : ∀ k < K, 0 < α₁ k ∧ IsMinOn (fun α : ℝ ↦ (F (x k + α • d k)).fst) (Ioi 0) (α₁ k))
    (hα2 : ∀ k < K, 0 < α₂ k ∧ IsMinOn (fun α : ℝ ↦ (F (x k + α • d k)).snd) (Ioi 0) (α₂ k))
    (hstep : ∀ k < K, x (k + 1) = x k + (min (α₁ k) (α₂ k)) • d k) :
    (∀ k < K, F (x (k + 1)) ≺ᵢ F (x k) ∧ F (x (k + 1)) ⪯ᵢ F (x k)) ∧
    (∀ i j, i < j → j ≤ K → F (x j) ≺ᵢ F (x i) ∧ F (x j) ⪯ᵢ F (x i)) := by
  have hstep_lt : ∀ k < K, F (x (k + 1)) ≺ᵢ F (x k) := by
    intro k hk
    have hdesc : IsDescentDirection F (x k) (d k) :=
      isDescentDirection_of_isEndpointC1On hopen (hxΩ k hk) hC1 (hdir k hk)
    rw [hstep k hk]
    exact (exactLineSearch_compLt_of_convexOn (hconv1 k hk) (hconv2 k hk) hdesc
      (hα1 k hk).1 (hα1 k hk).2 (hα2 k hk).1 (hα2 k hk).2).2
  have hmono : ∀ i j, i < j → j ≤ K → F (x j) ≺ᵢ F (x i) := by
    intro i j hij hjK
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction m with
    | zero => exact hstep_lt i (by omega)
    | succ m ih =>
      have h1 := hstep_lt (i + m + 1) (by omega)
      have h2 := ih (by omega) (by omega)
      exact compLt_trans h1 h2
  exact ⟨fun k hk ↦ ⟨hstep_lt k hk, (hstep_lt k hk).compStrictLe⟩,
    fun i j hij hjK ↦ ⟨hmono i j hij hjK, (hmono i j hij hjK).compStrictLe⟩⟩

end LineSearchAndSequence

end Papers.arxiv_1907_09940

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernest K. Ryu, Robert Hannah, Wotao Yin,
   "Scaled Relative Graphs: Nonexpansive operators via 2D Euclidean Geometry", arXiv:1902.09788v4,
   https://arxiv.org/abs/1902.09788, DOI: https://doi.org/10.1007/s10107-021-01639-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ScaledRelativeGraph.Representations
public import PaperLib.Optimization.ScaledRelativeGraph.Subdifferential
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Forward-Step Operator Classes, Gradient Descent, and Contraction Geometry

Scaled Relative Graph (SRG) union and closure theory, homogeneous `min`-representation repair, and
tight SRG convergence analyses for gradient descent and forward-step monotone inclusion iterations,
proved under standard Lean axioms:

- **SRG union, SRG closure, and `min{h, g}` repair**: exact union formulas `classSRG_union` and
  `finiteClassSRG_union`, the SRG-full hull `srgClosure`, nonnegative homogeneity preservation
  `isNonnegHomogeneous3_min`, the sharp repaired theorem `representsClass_srgClosure_union_of_min`
  (`min{h, g}` represents `srgClosure (𝒜 ∪ ℬ)`), strict containment
  `monotoneClass_union_neg_ssubset_srgClosure`, and counterexample
  `not_representsClass_min_union_of_monotone`.
- **Forward-step operator class and gradient descent**: `forwardStepClass`,
  `isSRGFull_forwardStepClass`, `forwardStep`, `forwardStepIter`, `gradDescentStep`,
  `gradDescentIter`, smooth convex and strongly convex subdifferential bridges for `gradient f`,
  SRG averagedness `forwardStepClass_smoothConvexSubdiffClass_subset_averagedClass`,
  Krasnosel'skiĭ–Mann weak convergence
  (`exists_tendsto_toWeakSpace_gradDescentIter_of_exists_isMinOn`), tight SRG Lipschitz modulus
  `max |1 - α μ| |1 - α L|` (`forwardStepClass_stronglyConvexSmoothSubdiffClass_lipschitz_tight`),
  and global minimizer uniqueness and linear convergence
  (`existsUnique_isMinOn_and_tendsto_gradDescentIter`).
- **Forward-step monotone inclusion and step-size bound**: tight SRG Lipschitz modulus
  `√(1 - 2 α μ + α² L²)` on `ℳ_μ ∩ ℒ_L`
  (`forwardStepClass_stronglyMonotone_inter_lipschitz_tight`), unique zero and all-`α > 0` iterate
  bound, the counterexample `erratum_forwardStep_lipschitz_step_bound` at
  `α = 3 / 4 ∈ (0, 2 μ / L)`, sharp repaired convergence for `α ∈ (0, 2 μ / L²)`
  (`existsUnique_zero_and_tendsto_forwardStepIter_of_lipschitz`), and tight SRG contraction
  `√(1 - 2 α μ + α² μ / β)` and linear convergence on `ℳ_μ ∩ 𝒞_β`
  (`forwardStepClass_stronglyMonotone_inter_cocoercive_tight`,
  `existsUnique_zero_and_tendsto_forwardStepIter_of_isCocoercive`).
- **Infinite-dimensional intended-domain non-vacuity**: `l2QuadPotential` and non-self-adjoint
  `l2SkewShiftOp` on infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2` simultaneously witnessing all
  gradient-descent and forward-step hypotheses (`l2_joint_nonvacuity_gradDescent_and_forwardStep`).

## Main declarations

- `classSRG_union`, `finiteClassSRG_union`, `srgClosure`, `classSRG_srgClosure`,
  `isSRGFull_srgClosure`, `isNonnegHomogeneous3_min`, `representsClass_srgClosure_union_of_min`,
  `monotoneClass_union_neg_ssubset_srgClosure`, `not_representsClass_min_union_of_monotone`,
  `representsClass_linear_lipschitzClass_sqrt`, `not_representsClass_linear_lipschitzClass`
- `forwardStepClass`, `isSRGFull_forwardStepClass`, `forwardStep`, `forwardStepIter`,
  `gradDescentStep`, `gradDescentIter`, `subdifferential_coe_eq_ofFun_gradient`,
  `ofFun_gradient_mem_onSpace_smoothConvexSubdiffClass`,
  `ofFun_gradient_mem_onSpace_stronglyConvexSmoothSubdiffClass`
- `forwardStepClass_smoothConvexSubdiffClass_subset_averagedClass`,
  `exists_tendsto_toWeakSpace_gradDescentIter_of_exists_isMinOn`,
  `exists_tendsto_toWeakSpace_gradDescentIter_of_exists_grad_eq_zero`,
  `forwardStepClass_stronglyConvexSmoothSubdiffClass_lipschitz_tight`,
  `existsUnique_isMinOn_and_tendsto_gradDescentIter`
- `forwardStepClass_stronglyMonotone_inter_lipschitz_tight`,
  `erratum_forwardStep_lipschitz_step_bound`,
  `existsUnique_zero_and_tendsto_forwardStepIter_of_lipschitz`,
  `forwardStepClass_stronglyMonotone_inter_cocoercive_tight`,
  `existsUnique_zero_and_tendsto_forwardStepIter_of_isCocoercive`
- `not_finiteDimensional_l2Nat`, `l2QuadPotential`, `l2SkewShiftOp`,
  `l2_joint_nonvacuity_gradDescent_and_forwardStep`

## Source correspondence

Anchored to `arXiv:1902.09788v4` (`main.tex`):
- Section 3.3, Theorem 3.2 fourth bullet (line 1769):
  `representsClass_linear_lipschitzClass_sqrt`, `not_representsClass_linear_lipschitzClass`.
- Section 3.3 `min{h, g}` union claim (lines 1772–1774) and Section 4.1 union remark (line 1949):
  `classSRG_union`, `finiteClassSRG_union`, `srgClosure`, `isNonnegHomogeneous3_min`,
  `representsClass_srgClosure_union_of_min`, `representsClass_classSmul_neg_one_monotoneClass`,
  `monotoneClass_union_neg_ssubset_srgClosure`, `not_representsClass_min_union_of_monotone`.
- Section 4.2.1, Equation (GD) and Fact 1 (lines 2028–2080): `forwardStepClass`,
  `isSRGFull_forwardStepClass`, `gradDescentStep`, `gradDescentIter`,
  `forwardStepClass_smoothConvexSubdiffClass_subset_averagedClass`,
  `exists_tendsto_toWeakSpace_gradDescentIter_of_exists_isMinOn`,
  `exists_tendsto_toWeakSpace_gradDescentIter_of_exists_grad_eq_zero`.
- Section 4.2.1, Fact 2 (lines 2085–2097) and Fact 3 (lines 2100–2146):
  `forwardStepClass_stronglyConvexSmoothSubdiffClass_subset_lipschitzClass`,
  `not_forwardStepClass_stronglyConvexSmoothSubdiffClass_subset_lipschitzClass`,
  `forwardStepClass_stronglyConvexSmoothSubdiffClass_lipschitz_tight`,
  `existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad`,
  `norm_gradDescentIter_sub_le_of_strongConvexOn`,
  `existsUnique_isMinOn_and_tendsto_gradDescentIter`.
- Section 4.2.2, Equation (FS), Fact 4 (lines 2171–2183), and Fact 5 (lines 2186–2562):
  `forwardStep`, `forwardStepIter`, `one_sub_two_mul_add_sq_mul_sq_pos`,
  `forwardStepClass_stronglyMonotone_inter_lipschitz_subset`,
  `not_forwardStepClass_stronglyMonotone_inter_lipschitz_subset`,
  `forwardStepClass_stronglyMonotone_inter_lipschitz_tight`,
  `existsUnique_zero_of_isStronglyMonotoneOperator_of_lipschitz`,
  `norm_forwardStepIter_sub_le_of_stronglyMonotone_of_lipschitz`,
  `erratum_forwardStep_lipschitz_step_bound`,
  `existsUnique_zero_and_tendsto_forwardStepIter_of_lipschitz`.
- Section 4.2.2, Fact 6 (lines 2569–2581) and Fact 7 (lines 2584–2744; Appendix C,
  lines 6276–6601): `one_sub_two_mul_add_sq_mul_div_pos`,
  `sqrt_one_sub_two_mul_add_sq_mul_div_lt_one`,
  `forwardStepClass_stronglyMonotone_inter_cocoercive_subset`,
  `not_forwardStepClass_stronglyMonotone_inter_cocoercive_subset`,
  `forwardStepClass_stronglyMonotone_inter_cocoercive_tight`,
  `existsUnique_zero_and_tendsto_forwardStepIter_of_isCocoercive`.

## Formalization Notes

1. **Forward-step Lipschitz step-size bound (`arXiv:1902.09788v4`, `main.tex`, Section 4.2.2,
   Fact 4, line 2173)**: Lines 2171–2180 state exponential convergence on `ℳ_μ ∩ ℒ_L`
   (`0 < μ < L`) for `α ∈ (0, 2 μ / L)`. Because `√(1 - 2 α μ + α² L²) < 1 ↔ α ∈ (0, 2 μ / L²)`,
   at `μ = 1`, `L = 2`, `α = 3 / 4 ∈ (0, 2 μ / L)`, complex multiplication by `1 + i √3` on `ℝ²`
   satisfies all hypotheses with `A 0 = 0` while `‖(I - α A) x‖² = (7 / 4) ‖x‖²`, so nonzero
   initial points diverge (`erratum_forwardStep_lipschitz_step_bound`). Amended to
   `α ∈ (0, 2 μ / L²)` in `existsUnique_zero_and_tendsto_forwardStepIter_of_lipschitz`.
2. **Homogeneous `min{h, g}` union representation (`arXiv:1902.09788v4`, `main.tex`, Section 3.3,
   lines 1772–1774, and Section 4.1, line 1949)**: Line 1774 states that `min{h, g}` represents
   `𝒜 ∪ ℬ` when `h, g` represent SRG-full `𝒜, ℬ`. Since `min{h, g}` is nonnegative-homogeneous,
   any class it represents is SRG-full, whereas `monotoneClass ∪ classSmul (-1) monotoneClass` is
   not SRG-full (`not_representsClass_min_union_of_monotone`,
   `MonotoneOperator.not_representsClass_min_monotoneClass_union_neg`,
   `monotoneClass_union_neg_ssubset_srgClosure`). Amended to `srgClosure (𝒜 ∪ ℬ)` in
   `representsClass_srgClosure_union_of_min`.
3. **Exponent `L²` in the Lipschitz representation (`arXiv:1902.09788v4`, `main.tex`, Section 3.3,
   Theorem 3.2 fourth bullet, line 1769)**: Line 1769 writes `h = a - L b` for `ℒ_L`, which
   characterizes `ℒ_{√L}` (`representsClass_linear_lipschitzClass_sqrt`,
   `not_representsClass_linear_lipschitzClass`); the representation of `ℒ_L` is `h = a - L² b`
   (`MonotoneOperator.representsClass_lipschitzClass`).
-/

@[expose] public section

namespace Papers.arxiv_1902_09788

open ComplexConjugate Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal Real

universe u

/-! ### 1. SRG Union, `srgClosure`, and Homogeneous `min{h, g}` Representation Repair -/

/-- Scaled Relative Graph of a binary union of operator classes: `𝒢(𝒜 ∪ ℬ) = 𝒢(𝒜) ∪ 𝒢(ℬ)`. -/
theorem classSRG_union (𝒜 ℬ : Set HilbertOperator.{u}) :
    classSRG (𝒜 ∪ ℬ) = classSRG 𝒜 ∪ classSRG ℬ := by
  ext z; simp only [mem_classSRG_iff, Set.mem_union]
  exact ⟨fun ⟨A, h, hz⟩ ↦ h.elim (fun hA ↦ Or.inl ⟨A, hA, hz⟩) (fun hB ↦ Or.inr ⟨A, hB, hz⟩),
    fun h ↦ h.elim (fun ⟨A, hA, hz⟩ ↦ ⟨A, Or.inl hA, hz⟩) (fun ⟨A, hB, hz⟩ ↦ ⟨A, Or.inr hB, hz⟩)⟩

/-- Finite Scaled Relative Graph of a binary union: `𝒢_fin(𝒜 ∪ ℬ) = 𝒢_fin(𝒜) ∪ 𝒢_fin(ℬ)`. -/
theorem finiteClassSRG_union (𝒜 ℬ : Set HilbertOperator.{u}) :
    finiteClassSRG (𝒜 ∪ ℬ) = finiteClassSRG 𝒜 ∪ finiteClassSRG ℬ := by
  ext z; simp only [mem_finiteClassSRG_iff, Set.mem_union]
  exact ⟨fun ⟨A, h, hz⟩ ↦ h.elim (fun hA ↦ Or.inl ⟨A, hA, hz⟩) (fun hB ↦ Or.inr ⟨A, hB, hz⟩),
    fun h ↦ h.elim (fun ⟨A, hA, hz⟩ ↦ ⟨A, Or.inl hA, hz⟩) (fun ⟨A, hB, hz⟩ ↦ ⟨A, Or.inr hB, hz⟩)⟩

/-- The *SRG closure* (SRG-full hull) `{A | srg A.op ⊆ classSRG 𝒜}` of an operator class `𝒜`. -/
def srgClosure (𝒜 : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  {A | srg A.op ⊆ classSRG 𝒜}
theorem srgClosure_def (𝒜 : Set HilbertOperator.{u}) :
    srgClosure 𝒜 = {A | srg A.op ⊆ classSRG 𝒜} := rfl
@[simp, grind =] theorem mem_srgClosure_iff {𝒜 : Set HilbertOperator.{u}}
    {A : HilbertOperator.{u}} : A ∈ srgClosure 𝒜 ↔ srg A.op ⊆ classSRG 𝒜 := Iff.rfl

/-- Every operator class is contained in its SRG closure. -/
theorem subset_srgClosure (𝒜 : Set HilbertOperator.{u}) : 𝒜 ⊆ srgClosure 𝒜 :=
  fun _ hA ↦ srg_subset_classSRG hA

/-- Taking `srgClosure` preserves `classSRG`. -/
@[simp] theorem classSRG_srgClosure (𝒜 : Set HilbertOperator.{u}) :
    classSRG (srgClosure 𝒜) = classSRG 𝒜 :=
  Set.Subset.antisymm
    (fun _ hz ↦ let ⟨_, hA, hzA⟩ := mem_classSRG_iff.mp hz; mem_srgClosure_iff.mp hA hzA)
    (classSRG_mono (subset_srgClosure 𝒜))

/-- Taking `srgClosure` preserves `finiteClassSRG`. -/
@[simp] theorem finiteClassSRG_srgClosure (𝒜 : Set HilbertOperator.{u}) :
    finiteClassSRG (srgClosure 𝒜) = finiteClassSRG 𝒜 := by
  rw [finiteClassSRG_def, classSRG_srgClosure, finiteClassSRG_def]

/-- For every operator class `𝒜`, `srgClosure 𝒜` is SRG-full. -/
theorem isSRGFull_srgClosure (𝒜 : Set HilbertOperator.{u}) : IsSRGFull (srgClosure 𝒜) :=
  isSRGFull_iff.mpr fun A ↦ by rw [mem_srgClosure_iff, classSRG_srgClosure]

/-- An operator class coincides with its SRG closure if and only if it is SRG-full. -/
theorem srgClosure_eq_self_iff_isSRGFull {𝒜 : Set HilbertOperator.{u}} :
    srgClosure 𝒜 = 𝒜 ↔ IsSRGFull 𝒜 :=
  ⟨fun h ↦ h ▸ isSRGFull_srgClosure 𝒜,
    fun h ↦ Set.ext fun A ↦ by rw [mem_srgClosure_iff, ← isSRGFull_iff.mp h A]⟩

/-- Pointwise minimum preserves nonnegative homogeneity in three real variables. -/
theorem isNonnegHomogeneous3_min {h g : ℝ → ℝ → ℝ → ℝ}
    (hh : IsNonnegHomogeneous3 h) (hg : IsNonnegHomogeneous3 g) :
    IsNonnegHomogeneous3 (fun a b c ↦ Min.min (h a b c) (g a b c)) :=
  fun θ hθ a b c ↦ by dsimp only; rw [hh hθ, hg hθ, mul_min_of_nonneg _ _ hθ]

private lemma twoPointOp_mem_of_representsClass {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : ℝ → ℝ → ℝ → ℝ} {𝒟 : Set HilbertOperator.{u}}
    (hf0 : f 0 0 0 = 0) (hrep : RepresentsClass f 𝒟) {x y u v : H}
    (hxyuv : f (‖u - v‖ ^ 2) (‖x - y‖ ^ 2) ⟪u - v, x - y⟫_ℝ ≤ 0) :
    HilbertOperator.of (twoPointOp x y u v) ∈ 𝒟 := by
  refine (hrep.mem_iff (HilbertOperator.of (twoPointOp x y u v))).mpr ?_
  change ∀ ⦃x₁ x₂ u₁ u₂ : H⦄, u₁ ∈ twoPointOp x y u v x₁ → u₂ ∈ twoPointOp x y u v x₂ →
    f (‖u₁ - u₂‖ ^ 2) (‖x₁ - x₂‖ ^ 2) ⟪u₁ - u₂, x₁ - x₂⟫_ℝ ≤ 0
  intro x₁ x₂ u₁ u₂ hu₁ hu₂
  rcases mem_twoPointOp_iff.mp hu₁ with ⟨hx₁, hq₁⟩ | ⟨hx₁, hq₁⟩ <;>
    rcases mem_twoPointOp_iff.mp hu₂ with ⟨hx₂, hq₂⟩ | ⟨hx₂, hq₂⟩ <;> rw [hx₁, hx₂, hq₁, hq₂]
  · simpa using hf0.le
  · exact hxyuv
  · rw [norm_sub_rev v u, norm_sub_rev y x, show ⟪v - u, y - x⟫_ℝ = ⟪u - v, x - y⟫_ℝ by
      rw [show v - u = -(u - v) by abel, show y - x = -(x - y) by abel, inner_neg_left,
        inner_neg_right, neg_neg]]; exact hxyuv
  · simpa using hf0.le

/-- **Sharp repaired `min{h, g}` representation theorem**: if `h` and `g` are
nonnegative-homogeneous functions representing `𝒜` and `ℬ`, then `min h g` represents
`srgClosure (𝒜 ∪ ℬ)`. -/
theorem representsClass_srgClosure_union_of_min {h g : ℝ → ℝ → ℝ → ℝ}
    {𝒜 ℬ : Set HilbertOperator.{u}} (hh : IsNonnegHomogeneous3 h) (hg : IsNonnegHomogeneous3 g)
    (h𝒜 : RepresentsClass h 𝒜) (hℬ : RepresentsClass g ℬ) :
    RepresentsClass (fun a b c ↦ min (h a b c) (g a b c)) (srgClosure (𝒜 ∪ ℬ)) := by
  let m : ℝ → ℝ → ℝ → ℝ := fun a b c ↦ min (h a b c) (g a b c)
  let 𝒞 : Set HilbertOperator.{u} :=
    {A | ∀ ⦃x y u v : A.Space⦄, u ∈ A.op x → v ∈ A.op y →
      m (‖u - v‖ ^ 2) (‖x - y‖ ^ 2) ⟪u - v, x - y⟫_ℝ ≤ 0}
  have hrep𝒞 : RepresentsClass m 𝒞 := representsClass_iff.mpr fun _ ↦ Iff.rfl
  have hfull𝒞 : IsSRGFull 𝒞 := isSRGFull_of_representsClass (isNonnegHomogeneous3_min hh hg) hrep𝒞
  have hsrg_eq : classSRG 𝒞 = classSRG (𝒜 ∪ ℬ) := by
    refine Set.Subset.antisymm ?_ (classSRG_mono ?_)
    · rw [classSRG_union]; intro z hz
      obtain ⟨A, hA, hzA⟩ := mem_classSRG_iff.mp hz
      induction z using OnePoint.rec with
      | infty =>
        have hnot := infty_mem_srg_iff.mp hzA
        rw [isAtMostSingleValued_iff] at hnot; push Not at hnot
        obtain ⟨x, u, hu, v, hv, huv⟩ := hnot
        have hinf : OnePoint.infty ∈ srg (twoPointOp x x u v) := infty_mem_srg_iff.mpr fun hsv ↦
          huv (isAtMostSingleValued_iff.mp hsv x (mem_twoPointOp_iff.mpr (Or.inl ⟨rfl, rfl⟩))
            (mem_twoPointOp_iff.mpr (Or.inr ⟨rfl, rfl⟩)))
        exact (min_le_iff.mp (hA hu hv)).elim
          (fun hl ↦ Or.inl (srg_subset_classSRG
            (twoPointOp_mem_of_representsClass hh.apply_zero_zero_zero h𝒜 hl) hinf))
          (fun hr ↦ Or.inr (srg_subset_classSRG
            (twoPointOp_mem_of_representsClass hg.apply_zero_zero_zero hℬ hr) hinf))
      | coe w =>
        obtain ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩ := coe_mem_srg_iff.mp hzA
        have hw : ((srgPoint u v x y sgn : ℂ) : OnePoint ℂ) ∈ srg (twoPointOp x y u v) :=
          coe_mem_srg_iff.mpr ⟨x, y, u, v, sgn, mem_twoPointOp_iff.mpr (Or.inl ⟨rfl, rfl⟩),
            mem_twoPointOp_iff.mpr (Or.inr ⟨rfl, rfl⟩), hxy, rfl⟩
        exact (min_le_iff.mp (hA hu hv)).elim
          (fun hl ↦ Or.inl (srg_subset_classSRG
            (twoPointOp_mem_of_representsClass hh.apply_zero_zero_zero h𝒜 hl) hw))
          (fun hr ↦ Or.inr (srg_subset_classSRG
            (twoPointOp_mem_of_representsClass hg.apply_zero_zero_zero hℬ hr) hw))
    · rintro A (hA | hB) x y u v hu hv
      · exact min_le_of_left_le ((h𝒜.mem_iff A).mp hA hu hv)
      · exact min_le_of_right_le ((hℬ.mem_iff A).mp hB hu hv)
  have h𝒞_eq : srgClosure (𝒜 ∪ ℬ) = 𝒞 :=
    Set.ext fun A ↦ by rw [mem_srgClosure_iff, ← hsrg_eq, ← isSRGFull_iff.mp hfull𝒞 A]
  rwa [h𝒞_eq]

/-- `classSmul (-1) monotoneClass` is represented by `fun _ _ c ↦ c`. -/
theorem representsClass_classSmul_neg_one_monotoneClass :
    RepresentsClass (fun _ _ c ↦ c) (classSmul (-1) monotoneClass.{u}) := by
  refine representsClass_iff.mpr fun T ↦ ?_; cases T with | mk H B =>
  change B ∈ onSpace H (classSmul (-1) monotoneClass.{u}) ↔
    ∀ ⦃x y u v : H⦄, u ∈ B x → v ∈ B y → ⟪u - v, x - y⟫_ℝ ≤ 0
  rw [mem_onSpace_classSmul_iff]; constructor
  · rintro ⟨A, hA, rfl⟩ x y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    have hm := isSetMonotone_iff.mp (mem_monotoneClass_iff.mp (mem_onSpace_iff.mp hA)) hu hv
    dsimp only; rw [neg_one_smul, neg_one_smul, show -u - -v = -(u - v) by abel, inner_neg_left,
      real_inner_comm]; exact neg_nonpos.mpr hm
  · intro hB; refine ⟨opSmul (-1) B, ?_, by rw [opSmul_smul]; norm_num⟩
    rw [mem_onSpace_iff, mem_monotoneClass_iff, isSetMonotone_iff]
    change ∀ ⦃x y u v : H⦄, u ∈ opSmul (-1) B x → v ∈ opSmul (-1) B y → 0 ≤ ⟪x - y, u - v⟫_ℝ
    rintro x y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    dsimp only; rw [neg_one_smul, neg_one_smul, show -u - -v = -(u - v) by abel, inner_neg_right,
      real_inner_comm]; exact neg_nonneg.mpr (hB hu hv)

/-- Strict inclusion `monotoneClass ∪ classSmul (-1) monotoneClass ⊂ srgClosure (...)`. -/
theorem monotoneClass_union_neg_ssubset_srgClosure :
    monotoneClass.{u} ∪ classSmul (-1) monotoneClass.{u} ⊂
      srgClosure (monotoneClass.{u} ∪ classSmul (-1) monotoneClass.{u}) :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨subset_srgClosure _, fun heq ↦
      not_isSRGFull_monotoneClass_union_neg.{u} (srgClosure_eq_self_iff_isSRGFull.mp heq.symm)⟩

/-- Counterexample to representing a binary union of SRG-full classes by `min{h, g}`:
`h(a, b, c) = -c` and `g(a, b, c) = c` are nonnegative-homogeneous functions representing the
SRG-full classes `monotoneClass` and `classSmul (-1) monotoneClass`, yet `min h g` does not
represent their union `monotoneClass ∪ classSmul (-1) monotoneClass` (which is strictly contained
in its `srgClosure`). -/
theorem not_representsClass_min_union_of_monotone :
    IsNonnegHomogeneous3 (fun _ _ c ↦ -c) ∧
    IsNonnegHomogeneous3 (fun _ _ c ↦ c) ∧
    IsSRGFull monotoneClass.{u} ∧
    IsSRGFull (classSmul (-1) monotoneClass.{u}) ∧
    RepresentsClass (fun _ _ c ↦ -c) monotoneClass.{u} ∧
    RepresentsClass (fun _ _ c ↦ c) (classSmul (-1) monotoneClass.{u}) ∧
    ¬ RepresentsClass (fun _ _ c ↦ min (-c) c)
      (monotoneClass.{u} ∪ classSmul (-1) monotoneClass.{u}) ∧
    monotoneClass.{u} ∪ classSmul (-1) monotoneClass.{u} ⊂
      srgClosure (monotoneClass.{u} ∪ classSmul (-1) monotoneClass.{u}) :=
  ⟨fun _ _ _ _ _ ↦ by ring,
    fun _ _ _ _ _ ↦ rfl,
    isSRGFull_monotoneClass,
    isSRGFull_monotoneClass.classSmul (by norm_num),
    representsClass_monotoneClass,
    representsClass_classSmul_neg_one_monotoneClass,
    not_representsClass_min_monotoneClass_union_neg,
    monotoneClass_union_neg_ssubset_srgClosure⟩

/-- Because `RepresentsClass` evaluates `h` on squared norms `a = ‖u - v‖²` and `b = ‖x - y‖²`,
the linear function `fun a b _ ↦ a - L * b` (`0 ≤ L`) represents `lipschitzClass (Real.sqrt L)`. -/
theorem representsClass_linear_lipschitzClass_sqrt {L : ℝ} (hL : 0 ≤ L) :
    RepresentsClass (fun a b _ ↦ a - L * b) (lipschitzClass.{u} (Real.sqrt L)) := by
  simpa [Real.sq_sqrt hL] using representsClass_lipschitzClass (Real.sqrt_nonneg L)

/-- Counterexample to representing `lipschitzClass L` by `h(a, b, c) = a - L * b`: for every
`0 < L` with `L ≠ 1`, `fun a b _ ↦ a - L * b` is nonnegative-homogeneous and represents
`lipschitzClass (Real.sqrt L)`, hence does not represent `lipschitzClass L` (repaired by
`a - L ^ 2 * b` in `MonotoneOperator.representsClass_lipschitzClass`). -/
theorem not_representsClass_linear_lipschitzClass {L : ℝ} (hL : 0 < L) (hL1 : L ≠ 1) :
    ¬ RepresentsClass (fun a b _ ↦ a - L * b) (lipschitzClass.{u} L) := by
  intro hrep
  have hcls : lipschitzClass.{u} L = lipschitzClass.{u} (Real.sqrt L) := by
    ext A
    exact (hrep A).trans (representsClass_linear_lipschitzClass_sqrt hL.le A).symm
  have hsrg : classSRG (lipschitzClass.{u} L) =
      classSRG (lipschitzClass.{u} (Real.sqrt L)) := congrArg classSRG hcls
  rw [classSRG_lipschitzClass hL.le, classSRG_lipschitzClass (Real.sqrt_nonneg L)] at hsrg
  have hmemL : ((L : ℂ) : OnePoint ℂ) ∈
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 L :=
    ⟨(L : ℂ), by simp [Metric.mem_closedBall, dist_zero_right, abs_of_pos hL], rfl⟩
  rw [hsrg] at hmemL
  obtain ⟨z₁, hz₁, heq₁⟩ := hmemL
  cases OnePoint.coe_eq_coe.mp heq₁
  simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hL] at hz₁
  have hmemS : (((Real.sqrt L : ℝ) : ℂ) : OnePoint ℂ) ∈
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 (Real.sqrt L) :=
    ⟨(Real.sqrt L : ℂ), by
      simp [Metric.mem_closedBall, dist_zero_right, abs_of_nonneg (Real.sqrt_nonneg L)], rfl⟩
  rw [← hsrg] at hmemS
  obtain ⟨z₂, hz₂, heq₂⟩ := hmemS
  cases OnePoint.coe_eq_coe.mp heq₂
  simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg L)] at hz₂
  have hsq_eq : L ^ 2 = L := by
    have hle1 : L ^ 2 ≤ L := by
      calc L ^ 2 ≤ (Real.sqrt L) ^ 2 := sq_le_sq₀ hL.le (Real.sqrt_nonneg L) |>.mpr hz₁
        _ = L := Real.sq_sqrt hL.le
    have hle2 : L ≤ L ^ 2 := by
      calc L = (Real.sqrt L) ^ 2 := (Real.sq_sqrt hL.le).symm
        _ ≤ L ^ 2 := sq_le_sq₀ (Real.sqrt_nonneg L) hL.le |>.mpr hz₂
    exact le_antisymm hle1 hle2
  exact hL1 (mul_left_cancel₀ hL.ne' (by linear_combination hsq_eq : L * L = L * 1))

/-! ### 2. Forward-Step Class, Iterations, and Gradient Descent -/

/-- Forward-step operator class `I - α 𝒜 = classShiftId 1 (classSmul (-α) 𝒜)`. -/
def forwardStepClass (α : ℝ) (𝒜 : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  classShiftId 1 (classSmul (-α) 𝒜)
theorem forwardStepClass_def (α : ℝ) (𝒜 : Set HilbertOperator.{u}) :
    forwardStepClass α 𝒜 = classShiftId 1 (classSmul (-α) 𝒜) := rfl
@[simp, grind =] theorem mem_forwardStepClass_iff {α : ℝ} {𝒜 : Set HilbertOperator.{u}}
    {T : HilbertOperator.{u}} :
    T ∈ forwardStepClass α 𝒜 ↔ T ∈ classShiftId 1 (classSmul (-α) 𝒜) := Iff.rfl

/-- Fiber characterization of `onSpace H (forwardStepClass α 𝒜)`. -/
theorem mem_onSpace_forwardStepClass_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α : ℝ} {𝒜 : Set HilbertOperator.{u}}
    {B : H → Set H} :
    B ∈ onSpace H (forwardStepClass α 𝒜) ↔
      ∃ A ∈ onSpace H 𝒜, opAdd (ofFun id) (opSmul (-α) A) = B := by
  rw [forwardStepClass_def, mem_onSpace_classShiftId_iff, opSmul_one]
  simp_rw [mem_onSpace_classSmul_iff]
  exact ⟨fun ⟨_, ⟨A, hA, rfl⟩, hB⟩ ↦ ⟨A, hA, hB⟩,
    fun ⟨A, hA, hB⟩ ↦ ⟨opSmul (-α) A, ⟨A, hA, rfl⟩, hB⟩⟩

/-- Scaled Relative Graph of `forwardStepClass α 𝒜` (`α ≠ 0`): `𝒢(I - α 𝒜) = 1 + (-α) 𝒢(𝒜)`. -/
theorem classSRG_forwardStepClass {α : ℝ} (hα : α ≠ 0) (𝒜 : Set HilbertOperator.{u}) :
    classSRG (forwardStepClass α 𝒜) =
      OnePoint.addComplexSet 1 (OnePoint.smulRealSet (-α) (classSRG 𝒜)) := by
  rw [forwardStepClass_def, classSRG_classShiftId, classSRG_classSmul (neg_ne_zero.mpr hα),
    Complex.ofReal_one]

/-- Finite SRG of `forwardStepClass α 𝒜` (`α ≠ 0`): `{1 - α z | z ∈ 𝒢_fin(𝒜)}`. -/
theorem finiteClassSRG_forwardStepClass {α : ℝ} (hα : α ≠ 0) (𝒜 : Set HilbertOperator.{u}) :
    finiteClassSRG (forwardStepClass α 𝒜) = (fun z : ℂ ↦ (1 : ℂ) - α • z) '' finiteClassSRG 𝒜 := by
  rw [forwardStepClass_def, finiteClassSRG_classShiftId,
    finiteClassSRG_classSmul (neg_ne_zero.mpr hα)]
  ext w; simp only [Set.mem_image, Complex.ofReal_one]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hw⟩ ↦ ⟨z, hz, by rw [← hw, neg_smul, ← sub_eq_add_neg]⟩,
    fun ⟨z, hz, hw⟩ ↦ ⟨(-α) • z, ⟨z, hz, rfl⟩, by rw [← hw, neg_smul, sub_eq_add_neg]⟩⟩

/-- `forwardStepClass α 𝒜` preserves SRG-fullness for nonzero step size `α`. -/
theorem isSRGFull_forwardStepClass {α : ℝ} (hα : α ≠ 0) {𝒜 : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) : IsSRGFull (forwardStepClass α 𝒜) :=
  (h𝒜.classSmul (neg_ne_zero.mpr hα)).classShiftId 1

private lemma norm_le_of_mem_finiteClassSRG_of_subset_lipschitzClass
    {ℬ : Set HilbertOperator.{u}} {R : ℝ} (hsub : ℬ ⊆ lipschitzClass.{u} R)
    {z : ℂ} (hz : z ∈ finiteClassSRG ℬ) : ‖z‖ ≤ R := by
  obtain ⟨T, hT, hzT⟩ := mem_finiteClassSRG_iff.mp hz
  obtain ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩ := mem_finiteSRG_iff.mp hzT
  rw [norm_srgPoint]
  exact (div_le_iff₀ (norm_sub_pos_iff.mpr hxy)).mpr ((mem_lipschitzClass_iff.mp (hsub hT)) hu hv)

private lemma norm_one_sub_real_smul_sq (α : ℝ) (z : ℂ) :
    ‖(1 : ℂ) - α • z‖ ^ 2 = 1 - 2 * α * z.re + α ^ 2 * ‖z‖ ^ 2 := by
  have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq z
  have hw : ‖(1 : ℂ) - α • z‖ ^ 2 = ((1 : ℂ) - α • z).re ^ 2 + ((1 : ℂ) - α • z).im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq ((1 : ℂ) - α • z)).symm
  rw [hw]; simp only [Complex.sub_re, Complex.one_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im,
    Complex.mul_im, add_zero, zero_sub]
  linear_combination (α ^ 2) * hz

private lemma forwardStepClass_subset_lipschitzClass_of_finiteClassSRG
    {𝒜 : Set HilbertOperator.{u}} {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hinf : OnePoint.infty ∉ classSRG 𝒜)
    (hfin : ∀ z ∈ finiteClassSRG 𝒜, ‖(1 : ℂ) - α • z‖ ≤ R) :
    forwardStepClass α 𝒜 ⊆ lipschitzClass.{u} R := by
  intro T hT; refine (isSRGFull_lipschitzClass hR T).mpr ((srg_subset_classSRG hT).trans ?_)
  rw [classSRG_forwardStepClass hα.ne', classSRG_lipschitzClass hR]
  intro z hz; induction z using OnePoint.rec with
  | infty =>
    rw [OnePoint.infty_mem_addComplexSet_iff, OnePoint.infty_mem_smulRealSet_iff] at hz
    exact absurd hz hinf
  | coe w =>
    rw [OnePoint.coe_mem_addComplexSet_iff,
      OnePoint.coe_mem_smulRealSet_iff (neg_ne_zero.mpr hα.ne')] at hz
    set ζ : ℂ := (-α)⁻¹ • (w - 1)
    have hw_eq : w = (1 : ℂ) - α • ζ := by
      dsimp only [ζ]; rw [Complex.real_smul, Complex.real_smul]
      push_cast; field_simp [hα.ne']; ring
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
      dist_zero_right]
    rw [hw_eq]; exact hfin ζ hz

section ForwardStepDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Single forward-step map `x ↦ x - α • A x` associated with an operator `A : H → H`. -/
def forwardStep (α : ℝ) (A : H → H) (x : H) : H := x - α • A x
theorem forwardStep_def (α : ℝ) (A : H → H) : forwardStep α A = fun x ↦ x - α • A x := rfl
@[simp, grind =] theorem forwardStep_apply (α : ℝ) (A : H → H) (x : H) :
    forwardStep α A x = x - α • A x := rfl

/-- Forward-step iterate sequence `x^k = (forwardStep α A)^[k] x₀` starting from `x₀`. -/
def forwardStepIter (α : ℝ) (A : H → H) (x₀ : H) (k : ℕ) : H := (forwardStep α A)^[k] x₀
theorem forwardStepIter_def (α : ℝ) (A : H → H) (x₀ : H) (k : ℕ) :
    forwardStepIter α A x₀ k = (forwardStep α A)^[k] x₀ := rfl
@[simp, grind =] theorem forwardStepIter_zero (α : ℝ) (A : H → H) (x₀ : H) :
    forwardStepIter α A x₀ 0 = x₀ := rfl
@[simp, grind =] theorem forwardStepIter_succ (α : ℝ) (A : H → H) (x₀ : H) (k : ℕ) :
    forwardStepIter α A x₀ (k + 1) =
      forwardStepIter α A x₀ k - α • A (forwardStepIter α A x₀ k) :=
  Function.iterate_succ_apply' (forwardStep α A) k x₀

/-- One-step recursion for `forwardStepIter`. -/
theorem forwardStepIter_succ_eq_step (α : ℝ) (A : H → H) (x₀ : H) (k : ℕ) :
    forwardStepIter α A x₀ (k + 1) = forwardStep α A (forwardStepIter α A x₀ k) :=
  Function.iterate_succ_apply' (forwardStep α A) k x₀

end ForwardStepDefs

section GradientDescentDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single gradient-descent step `x ↦ x - α • gradient f x` on a real Hilbert space. -/
noncomputable def gradDescentStep (α : ℝ) (f : H → ℝ) (x : H) : H := x - α • gradient f x
theorem gradDescentStep_def (α : ℝ) (f : H → ℝ) :
    gradDescentStep α f = fun x ↦ x - α • gradient f x := rfl
@[simp, grind =] theorem gradDescentStep_apply (α : ℝ) (f : H → ℝ) (x : H) :
    gradDescentStep α f x = x - α • gradient f x := rfl

/-- Gradient-descent iterate sequence `x^k = (gradDescentStep α f)^[k] x₀` starting from `x₀`. -/
noncomputable def gradDescentIter (α : ℝ) (f : H → ℝ) (x₀ : H) (k : ℕ) : H :=
  (gradDescentStep α f)^[k] x₀
theorem gradDescentIter_def (α : ℝ) (f : H → ℝ) (x₀ : H) (k : ℕ) :
    gradDescentIter α f x₀ k = (gradDescentStep α f)^[k] x₀ := rfl
@[simp, grind =] theorem gradDescentIter_zero (α : ℝ) (f : H → ℝ) (x₀ : H) :
    gradDescentIter α f x₀ 0 = x₀ := rfl
@[simp, grind =] theorem gradDescentIter_succ (α : ℝ) (f : H → ℝ) (x₀ : H) (k : ℕ) :
    gradDescentIter α f x₀ (k + 1) =
      gradDescentIter α f x₀ k - α • gradient f (gradDescentIter α f x₀ k) :=
  Function.iterate_succ_apply' (gradDescentStep α f) k x₀

/-- One-step recursion for `gradDescentIter`. -/
theorem gradDescentIter_succ_eq_step (α : ℝ) (f : H → ℝ) (x₀ : H) (k : ℕ) :
    gradDescentIter α f x₀ (k + 1) = gradDescentStep α f (gradDescentIter α f x₀ k) :=
  Function.iterate_succ_apply' (gradDescentStep α f) k x₀

/-- For a convex real-valued potential `f : H → ℝ` with `L`-Lipschitz gradient `gradient f`, the
subdifferential of `x ↦ (f x : EReal)` equals `ofFun (gradient f)`. -/
theorem subdifferential_coe_eq_ofFun_gradient {L : ℝ} {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hsm : TauCeti.HasLipschitzGrad L f (gradient f)) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) = ofFun (gradient f) := by
  funext x; ext y; rw [mem_ofFun_iff]
  exact TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf (hsm.hasFDerivAt x)

/-- Global optimality characterization `IsMinOn f Set.univ x ↔ gradient f x = 0` for convex
`L`-smooth potentials. -/
theorem isMinOn_univ_iff_gradient_eq_zero {L : ℝ} {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hsm : TauCeti.HasLipschitzGrad L f (gradient f)) {x : H} :
    IsMinOn f Set.univ x ↔ gradient f x = 0 := by
  refine ⟨hsm.grad_eq_zero_of_isMin, fun hg y _ ↦ ?_⟩
  have hle := hf.add_inner_le_of_hasFDerivAt (hsm.hasFDerivAt x) y
  rwa [hg, inner_zero_left, add_zero] at hle

end GradientDescentDefs

section GradientSubdiffFiber

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma inGamma0_coe_of_convexOn_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hsm : TauCeti.HasLipschitzGrad L f (gradient f)) :
    VariationalAnalysis.InGamma0 (fun x ↦ (f x : EReal)) := by
  refine VariationalAnalysis.inGamma0_iff.mpr
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp hsm.continuous).lowerSemicontinuous, ?_⟩
  convert hf.convex_epigraph using 1; ext ⟨x, r⟩; simp

/-- If `f : H → ℝ` is convex with `L`-Lipschitz gradient `gradient f`, then
`ofFun (gradient f) ∈ onSpace H (smoothConvexSubdiffClass L)`. -/
theorem ofFun_gradient_mem_onSpace_smoothConvexSubdiffClass {L : ℝ} {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hsm : TauCeti.HasLipschitzGrad L f (gradient f)) :
    ofFun (gradient f) ∈ onSpace H (smoothConvexSubdiffClass.{u} L) :=
  mem_onSpace_smoothConvexSubdiffClass_iff.mpr
    ⟨fun x ↦ (f x : EReal), inGamma0_coe_of_convexOn_of_hasLipschitzGrad hf hsm,
      VariationalAnalysis.isStronglySmoothWith_of_hasLipschitzGrad
        (fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩) hsm,
      (subdifferential_coe_eq_ofFun_gradient hf hsm).symm⟩

/-- If `f : H → ℝ` is `μ`-strongly convex (`0 ≤ μ`) with `L`-Lipschitz gradient `gradient f`, then
`ofFun (gradient f) ∈ onSpace H (stronglyConvexSmoothSubdiffClass μ L)`. -/
theorem ofFun_gradient_mem_onSpace_stronglyConvexSmoothSubdiffClass {μ L : ℝ} (hμ : 0 ≤ μ)
    {f : H → ℝ} (hf : StrongConvexOn Set.univ μ f)
    (hsm : TauCeti.HasLipschitzGrad L f (gradient f)) :
    ofFun (gradient f) ∈ onSpace H (stronglyConvexSmoothSubdiffClass.{u} μ L) := by
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hf.mono hμ)
  exact mem_onSpace_stronglyConvexSmoothSubdiffClass_iff.mpr
    ⟨fun x ↦ (f x : EReal), inGamma0_coe_of_convexOn_of_hasLipschitzGrad hconv hsm,
      VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hf,
      VariationalAnalysis.isStronglySmoothWith_of_hasLipschitzGrad
        (fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩) hsm,
      (subdifferential_coe_eq_ofFun_gradient hconv hsm).symm⟩

end GradientSubdiffFiber

/-- Exact SRG identity `𝒢(I - α ∂ℱ_{0, L}) = 𝒢(𝒩_{α L / 2})` for `0 < L` and `α ∈ (0, 2 / L)`. -/
theorem classSRG_forwardStepClass_smoothConvexSubdiffClass {L α : ℝ} (hL : 0 < L)
    (hα : α ∈ Set.Ioo 0 (2 / L)) :
    classSRG (forwardStepClass α (smoothConvexSubdiffClass.{u} L)) =
      classSRG (averagedClass.{u} (α * L / 2)) := by
  have hθ : α * L / 2 ∈ Set.Ioo 0 1 :=
    ⟨div_pos (mul_pos hα.1 hL) zero_lt_two, by have := (lt_div_iff₀ hL).mp hα.2; linarith⟩
  rw [classSRG_forwardStepClass hα.1.ne', classSRG_smoothConvexSubdiffClass hL.le,
    classSRG_averagedClass hθ]
  ext z; induction z using OnePoint.rec with
  | infty => simp
  | coe w =>
    rw [OnePoint.coe_mem_addComplexSet_iff,
      OnePoint.coe_mem_smulRealSet_iff (neg_ne_zero.mpr hα.1.ne')]
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
      dist_eq_norm]
    have hmul : α * ‖(-α)⁻¹ • (w - 1) - ((L / 2 : ℝ) : ℂ)‖ =
        ‖w - ((1 - α * L / 2 : ℝ) : ℂ)‖ := by
      calc α * ‖(-α)⁻¹ • (w - 1) - ((L / 2 : ℝ) : ℂ)‖
          = ‖(-α) • ((-α)⁻¹ • (w - 1) - ((L / 2 : ℝ) : ℂ))‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα.1]
        _ = ‖w - ((1 - α * L / 2 : ℝ) : ℂ)‖ := by
            congr 1; rw [smul_sub, smul_inv_smul₀ (neg_ne_zero.mpr hα.1.ne'), Complex.real_smul]
            push_cast; ring
    have halg : α * (L / 2) = α * L / 2 := by ring
    exact ⟨fun h ↦ by have hm := mul_le_mul_of_nonneg_left h hα.1.le; linarith,
      fun h ↦ le_of_mul_le_mul_left (by linarith) hα.1⟩

/-- Via SRG geometry, for `0 < L` and `α ∈ (0, 2 / L)`, `I - α ∂ℱ_{0, L} ⊆ 𝒩_{α L / 2}`. -/
theorem forwardStepClass_smoothConvexSubdiffClass_subset_averagedClass {L α : ℝ} (hL : 0 < L)
    (hα : α ∈ Set.Ioo 0 (2 / L)) :
    forwardStepClass α (smoothConvexSubdiffClass.{u} L) ⊆ averagedClass.{u} (α * L / 2) := by
  have hθ : α * L / 2 ∈ Set.Ioo 0 1 :=
    ⟨div_pos (mul_pos hα.1 hL) zero_lt_two, by have := (lt_div_iff₀ hL).mp hα.2; linarith⟩
  intro T hT; refine (isSRGFull_averagedClass hθ T).mpr ?_
  rw [← classSRG_forwardStepClass_smoothConvexSubdiffClass hL hα]
  exact srg_subset_classSRG hT

private lemma ofFun_sub_smul_mem_onSpace_forwardStepClass {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α : ℝ} {𝒜 : Set HilbertOperator.{u}} {A : H → H}
    (hA : ofFun A ∈ onSpace H 𝒜) :
    ofFun (fun x ↦ x - α • A x) ∈ onSpace H (forwardStepClass α 𝒜) :=
  mem_onSpace_forwardStepClass_iff.mpr ⟨ofFun A, hA, by
    rw [opSmul_ofFun, opAdd_ofFun]; congr 1; funext x; simp [neg_smul, sub_eq_add_neg]⟩

private lemma krasnoselskiiMann_const_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (x₀ : E) (k : ℕ) :
    krasnoselskiiMann T (fun _ ↦ (1 : ℝ)) x₀ k = T^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih, Function.iterate_succ_apply']

/-- **Gradient-descent weak convergence** (stationary-point hypothesis form): if `f : H → ℝ` is
convex with `L`-Lipschitz gradient (`0 < L`), `∃ x, gradient f x = 0`, and `α ∈ (0, 2 / L)`, then
`gradDescentIter α f x₀` converges weakly to a global minimizer `xStar` with `gradient f xStar = 0`.
-/
theorem exists_tendsto_toWeakSpace_gradDescentIter_of_exists_grad_eq_zero {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {L α : ℝ}
    (hL : 0 < L) (hα : α ∈ Set.Ioo 0 (2 / L)) {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hsm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hzero : ∃ x : H, gradient f x = 0) (x₀ : H) :
    ∃ xStar : H, gradient f xStar = 0 ∧ IsMinOn f Set.univ xStar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (gradDescentIter α f x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  let T : H → H := gradDescentStep α f
  have hT_avg : IsAveraged (α * L / 2) T := isSetAveraged_ofFun_iff.mp (mem_averagedClass_iff.mp
    (mem_onSpace_iff.mp (forwardStepClass_smoothConvexSubdiffClass_subset_averagedClass hL hα
      (ofFun_sub_smul_mem_onSpace_forwardStepClass
        (ofFun_gradient_mem_onSpace_smoothConvexSubdiffClass hf hsm)))))
  let β : ℝ := (1 - α * L / 2) / (α * L / 2)
  have hβ : 0 < β := div_pos (sub_pos.mpr hT_avg.1.2) hT_avg.1.1
  obtain ⟨x₁, hx₁⟩ := hzero
  obtain ⟨xStar, ⟨hxStar_fix, hweak⟩, _⟩ :=
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
      hT_avg.isStronglyQuasiNonexpansive ⟨x₁, by change x₁ - α • gradient f x₁ = x₁; simp [hx₁]⟩
      hT_avg.isWeaklyDemiclosedAtZero (γ := fun _ ↦ 1)
      (fun _ ↦ ⟨zero_le_one, le_add_of_nonneg_right hβ.le⟩) ⟨β, hβ, fun _ ↦ by simp [β]⟩ x₀
  have hgrad0 : gradient f xStar = 0 :=
    (smul_eq_zero.mp (sub_eq_self.mp hxStar_fix)).resolve_left hα.1.ne'
  refine ⟨xStar, hgrad0, (isMinOn_univ_iff_gradient_eq_zero hf hsm).mpr hgrad0, ?_⟩
  simpa only [krasnoselskiiMann_const_one, gradDescentIter_def] using hweak

/-- **Gradient-descent weak convergence**: if `f : H → ℝ` is convex with `L`-Lipschitz gradient
(`0 < L`), admits a global minimizer, and `α ∈ (0, 2 / L)`, then `gradDescentIter α f x₀` converges
weakly to a global minimizer `xStar` satisfying `gradient f xStar = 0`. -/
theorem exists_tendsto_toWeakSpace_gradDescentIter_of_exists_isMinOn {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {L α : ℝ}
    (hL : 0 < L) (hα : α ∈ Set.Ioo 0 (2 / L)) {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hsm : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : ∃ x : H, IsMinOn f Set.univ x) (x₀ : H) :
    ∃ xStar : H, gradient f xStar = 0 ∧ IsMinOn f Set.univ xStar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (gradDescentIter α f x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  let ⟨x₁, hx₁⟩ := hmin
  exists_tendsto_toWeakSpace_gradDescentIter_of_exists_grad_eq_zero hL hα hf hsm
    ⟨x₁, hsm.grad_eq_zero_of_isMin hx₁⟩ x₀

/-- Forward-step Lipschitz containment on `stronglyConvexSmoothSubdiffClass μ L` (`0 < μ < L`,
`0 < α`): `I - α ∂ℱ_{μ, L} ⊆ ℒ_R` with `R = max |1 - α μ| |1 - α L|`. -/
theorem forwardStepClass_stronglyConvexSmoothSubdiffClass_subset_lipschitzClass
    {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α) :
    forwardStepClass α (stronglyConvexSmoothSubdiffClass.{u} μ L) ⊆
      lipschitzClass.{u} (max |1 - α * μ| |1 - α * L|) := by
  set R : ℝ := max |1 - α * μ| |1 - α * L|
  have hrad_eq : |1 - α * ((μ + L) / 2)| + α * ((L - μ) / 2) = R := by
    set a : ℝ := 1 - α * L; set b : ℝ := 1 - α * μ
    have hab : a < b := by dsimp only [a, b]; nlinarith
    rw [show 1 - α * ((μ + L) / 2) = (a + b) / 2 by dsimp only [a, b]; ring,
      show α * ((L - μ) / 2) = (b - a) / 2 by dsimp only [a, b]; ring]
    rcases le_or_gt 0 (a + b) with hs | hs
    · have hb0 : 0 ≤ b := by linarith
      rw [abs_of_nonneg (by linarith), show R = max |b| |a| from rfl,
        max_eq_left (abs_le.mpr ⟨by rw [abs_of_nonneg hb0]; linarith,
          by rw [abs_of_nonneg hb0]; linarith⟩), abs_of_nonneg hb0]; ring
    · have ha0 : a < 0 := by linarith
      rw [abs_of_neg (by linarith), show R = max |b| |a| from rfl,
        max_eq_right (abs_le.mpr ⟨by rw [abs_of_neg ha0]; linarith,
          by rw [abs_of_neg ha0]; linarith⟩), abs_of_neg ha0]; ring
  refine forwardStepClass_subset_lipschitzClass_of_finiteClassSRG hα
    ((abs_nonneg _).trans (le_max_left _ _)) ?_ fun z hz ↦ ?_
  · rw [classSRG_stronglyConvexSmoothSubdiffClass hμ.le hμL.le]; simp
  · rw [finiteClassSRG_stronglyConvexSmoothSubdiffClass hμ.le hμL.le, Metric.mem_closedBall,
      dist_eq_norm] at hz
    set c : ℂ := ((1 - α * ((μ + L) / 2) : ℝ) : ℂ)
    have hsub : (1 : ℂ) - α • z - c = (-α) • (z - (((μ + L) / 2 : ℝ) : ℂ)) := by
      dsimp only [c]; simp only [Complex.real_smul]; push_cast; ring
    calc ‖(1 : ℂ) - α • z‖ = ‖((1 : ℂ) - α • z - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖(1 : ℂ) - α • z - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ α * ((L - μ) / 2) + |1 - α * ((μ + L) / 2)| := by
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα]
          dsimp only [c]; rw [Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add_left (mul_le_mul_of_nonneg_left hz hα.le) _
      _ = R := by linarith [hrad_eq]

/-- Tightness of `R = max |1 - α μ| |1 - α L|` on `stronglyConvexSmoothSubdiffClass μ L`. -/
theorem not_forwardStepClass_stronglyConvexSmoothSubdiffClass_subset_lipschitzClass
    {μ L α R' : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α)
    (hR' : R' < max |1 - α * μ| |1 - α * L|) :
    ¬ (forwardStepClass α (stronglyConvexSmoothSubdiffClass.{u} μ L) ⊆ lipschitzClass.{u} R') := by
  intro hsub
  have hmem : ∀ r : ℝ, (r = μ ∨ r = L) → ((1 - α * r : ℝ) : ℂ) ∈
      finiteClassSRG (forwardStepClass α (stronglyConvexSmoothSubdiffClass.{u} μ L)) := by
    intro r hr; rw [finiteClassSRG_forwardStepClass hα.ne']
    refine ⟨(r : ℂ), ?_, by simp [Complex.real_smul]⟩
    rw [mem_finiteClassSRG_stronglyConvexSmoothSubdiffClass_iff hμ.le hμL.le, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Complex.ofReal_re]
    rcases hr with rfl | rfl <;> linarith
  have h₁ := norm_le_of_mem_finiteClassSRG_of_subset_lipschitzClass hsub (hmem μ (Or.inl rfl))
  have h₂ := norm_le_of_mem_finiteClassSRG_of_subset_lipschitzClass hsub (hmem L (Or.inr rfl))
  rw [Complex.norm_real, Real.norm_eq_abs] at h₁ h₂
  exact not_le_of_gt hR' (max_le h₁ h₂)

/-- Combined tight SRG Lipschitz characterization on `stronglyConvexSmoothSubdiffClass μ L`
(`0 < μ < L`, `0 < α`). -/
theorem forwardStepClass_stronglyConvexSmoothSubdiffClass_lipschitz_tight
    {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α) :
    forwardStepClass α (stronglyConvexSmoothSubdiffClass.{u} μ L) ⊆
        lipschitzClass.{u} (max |1 - α * μ| |1 - α * L|) ∧
      ∀ R' < max |1 - α * μ| |1 - α * L|,
        ¬ (forwardStepClass α (stronglyConvexSmoothSubdiffClass.{u} μ L) ⊆
          lipschitzClass.{u} R') :=
  ⟨forwardStepClass_stronglyConvexSmoothSubdiffClass_subset_lipschitzClass hμ hμL hα,
    fun _ hR' ↦ not_forwardStepClass_stronglyConvexSmoothSubdiffClass_subset_lipschitzClass
      hμ hμL hα hR'⟩

private lemma norm_iterate_sub_le_of_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E} {R : ℝ} (hR : 0 ≤ R) (hLip : ∀ x y : E, ‖T x - T y‖ ≤ R * ‖x - y‖)
    {xStar : E} (hfix : T xStar = xStar) (x₀ : E) (k : ℕ) :
    ‖T^[k] x₀ - xStar‖ ≤ R ^ k * ‖x₀ - xStar‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    calc ‖T (T^[k] x₀) - xStar‖ = ‖T (T^[k] x₀) - T xStar‖ := by rw [hfix]
      _ ≤ R * ‖T^[k] x₀ - xStar‖ := hLip _ _
      _ ≤ R * (R ^ k * ‖x₀ - xStar‖) := mul_le_mul_of_nonneg_left ih hR

private lemma existsUnique_zero_and_tendsto_of_setLipschitz_forwardStep {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {α R : ℝ}
    (hα : 0 < α) (hR0 : 0 ≤ R) (hR1 : R < 1) {A : H → H}
    (hSetLip : IsSetLipschitz R (ofFun (forwardStep α A))) (x₀ : H) :
    (∃! xStar : H, A xStar = 0) ∧
      ∃ xStar : H, A xStar = 0 ∧
        (∀ k : ℕ, ‖forwardStepIter α A x₀ k - xStar‖ ≤ R ^ k * ‖x₀ - xStar‖) ∧
        Tendsto (forwardStepIter α A x₀) atTop (𝓝 xStar) := by
  have hcontr : ContractingWith (Real.toNNReal R) (forwardStep α A) :=
    ⟨by rw [← NNReal.coe_lt_one, Real.coe_toNNReal R hR0]; exact hR1,
      isSetLipschitz_ofFun_iff.mp (by rwa [Real.coe_toNNReal R hR0])⟩
  have hiff : ∀ x : H, A x = 0 ↔ Function.IsFixedPt (forwardStep α A) x := fun x ↦ by
    change A x = 0 ↔ x - α • A x = x; rw [sub_eq_self, smul_eq_zero]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hα.ne'⟩
  let xStar : H := ContractingWith.fixedPoint (forwardStep α A) hcontr
  have hxStar : A xStar = 0 := (hiff xStar).mpr hcontr.fixedPoint_isFixedPt
  refine ⟨⟨xStar, hxStar, fun y hy ↦ hcontr.fixedPoint_unique ((hiff y).mp hy)⟩, xStar, hxStar,
    fun k ↦ forwardStepIter_def α A x₀ k ▸ norm_iterate_sub_le_of_lipschitz hR0
      (fun _ _ ↦ hSetLip rfl rfl) hcontr.fixedPoint_isFixedPt x₀ k, ?_⟩
  rw [funext (forwardStepIter_def α A x₀)]; exact hcontr.tendsto_iterate_fixedPoint x₀

private lemma isSetLipschitz_gradDescentStep {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α)
    {f : H → ℝ} (hf : StrongConvexOn Set.univ μ f)
    (hsm : TauCeti.HasLipschitzGrad L f (gradient f)) :
    IsSetLipschitz (max |1 - α * μ| |1 - α * L|) (ofFun (forwardStep α (gradient f))) :=
  mem_lipschitzClass_iff.mp (mem_onSpace_iff.mp
    (forwardStepClass_stronglyConvexSmoothSubdiffClass_subset_lipschitzClass hμ hμL hα
      (ofFun_sub_smul_mem_onSpace_forwardStepClass
        (ofFun_gradient_mem_onSpace_stronglyConvexSmoothSubdiffClass hμ.le hf hsm))))

private lemma max_abs_one_sub_lt_one {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hα : α ∈ Set.Ioo 0 (2 / L)) : max |1 - α * μ| |1 - α * L| < 1 := by
  have hαL : α * L < 2 := (lt_div_iff₀ (hμ.trans hμL)).mp hα.2
  exact max_lt (abs_lt.mpr ⟨by nlinarith [hα.1], by nlinarith [hα.1]⟩)
    (abs_lt.mpr ⟨by linarith, by nlinarith [hα.1]⟩)

/-- Every `μ`-strongly convex, `L`-smooth potential (`0 < μ < L`) on a real Hilbert space admits a
unique global minimizer. -/
theorem existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) {f : H → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hsm : TauCeti.HasLipschitzGrad L f (gradient f)) :
    ∃! xStar : H, IsMinOn f Set.univ xStar := by
  have hL : 0 < L := hμ.trans hμL
  have hα₀ : (1 / L : ℝ) ∈ Set.Ioo 0 (2 / L) :=
    ⟨one_div_pos.mpr hL, div_lt_div_of_pos_right one_lt_two hL⟩
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hf.mono hμ.le)
  simpa only [isMinOn_univ_iff_gradient_eq_zero hconv hsm] using
    (existsUnique_zero_and_tendsto_of_setLipschitz_forwardStep hα₀.1
      ((abs_nonneg _).trans (le_max_left _ _)) (max_abs_one_sub_lt_one hμ hμL hα₀)
      (isSetLipschitz_gradDescentStep hμ hμL hα₀.1 hf hsm) 0).1

/-- Quantitative exponential convergence bound for gradient descent on a `μ`-strongly convex,
`L`-smooth potential (`0 < μ < L`, `α ∈ (0, 2 / L)`) at a global minimizer `xStar`. -/
theorem norm_gradDescentIter_sub_le_of_strongConvexOn {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {μ L α : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hα : α ∈ Set.Ioo 0 (2 / L)) {f : H → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hsm : TauCeti.HasLipschitzGrad L f (gradient f))
    {xStar : H} (hmin : IsMinOn f Set.univ xStar) (x₀ : H) :
    (∀ k : ℕ, ‖gradDescentIter α f x₀ k - xStar‖ ≤
      (max |1 - α * μ| |1 - α * L|) ^ k * ‖x₀ - xStar‖) ∧
      Tendsto (gradDescentIter α f x₀) atTop (𝓝 xStar) := by
  obtain ⟨hexu, y, hy0, hrate, htend⟩ :=
    existsUnique_zero_and_tendsto_of_setLipschitz_forwardStep hα.1
      ((abs_nonneg _).trans (le_max_left _ _)) (max_abs_one_sub_lt_one hμ hμL hα)
      (isSetLipschitz_gradDescentStep hμ hμL hα.1 hf hsm) x₀
  obtain rfl : xStar = y := hexu.unique (hsm.grad_eq_zero_of_isMin hmin) hy0
  exact ⟨hrate, htend⟩

/-- **Gradient-descent exponential convergence**: if `0 < μ < L`, `α ∈ (0, 2 / L)`, and `f : H → ℝ`
is `μ`-strongly convex with `L`-Lipschitz gradient `gradient f`, then `f` admits a unique global
minimizer `xStar` (`gradient f xStar = 0`) and `gradDescentIter α f x₀` converges strongly to
`xStar` at rate `(max |1 - α μ| |1 - α L|)^k`. -/
theorem existsUnique_isMinOn_and_tendsto_gradDescentIter {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {μ L α : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hα : α ∈ Set.Ioo 0 (2 / L)) {f : H → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hsm : TauCeti.HasLipschitzGrad L f (gradient f)) (x₀ : H) :
    (∃! xStar : H, IsMinOn f Set.univ xStar) ∧
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧ gradient f xStar = 0 ∧
        (∀ k : ℕ, ‖gradDescentIter α f x₀ k - xStar‖ ≤
          (max |1 - α * μ| |1 - α * L|) ^ k * ‖x₀ - xStar‖) ∧
        Tendsto (gradDescentIter α f x₀) atTop (𝓝 xStar) := by
  have hexu := existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad hμ hμL hf hsm
  obtain ⟨xStar, hxStar, _⟩ := id hexu
  obtain ⟨hrate, htend⟩ := norm_gradDescentIter_sub_le_of_strongConvexOn hμ hμL hα hf hsm hxStar x₀
  exact ⟨hexu, xStar, hxStar, hsm.grad_eq_zero_of_isMin hxStar, hrate, htend⟩

/-! ### 3. Forward-Step Monotone Inclusion, Step-Size Discrepancy, and Contraction Theorems -/

private lemma sqrt_pow_eq_rpow_div_two {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    (Real.sqrt q) ^ k = q ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq]; congr 1; ring

private lemma re_and_norm_sq_add_sqrt_mul_I (μ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    let z : ℂ := (μ : ℂ) + (Real.sqrt d : ℂ) * Complex.I
    z.re = μ ∧ ‖z‖ ^ 2 = μ ^ 2 + d := by
  refine ⟨by simp, ?_⟩
  set z : ℂ := (μ : ℂ) + (Real.sqrt d : ℂ) * Complex.I
  have hid : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
  rw [hid, show z.re = μ by simp [z], show z.im = Real.sqrt d by simp [z], Real.sq_sqrt hd]

/-- Strict positivity `0 < 1 - 2 α μ + α² L²` whenever `0 < μ < L` and `0 < α`. -/
theorem one_sub_two_mul_add_sq_mul_sq_pos {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α) :
    0 < 1 - 2 * α * μ + α ^ 2 * L ^ 2 := by
  rw [show 1 - 2 * α * μ + α ^ 2 * L ^ 2 = (1 - α * μ) ^ 2 + α ^ 2 * (L ^ 2 - μ ^ 2) by ring]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos hα) (by nlinarith))

/-- Forward-step Lipschitz containment on `stronglyMonotoneClass μ ∩ lipschitzClass L`
(`0 < μ < L`, `0 < α`): `I - α (ℳ_μ ∩ ℒ_L) ⊆ ℒ_R` with `R = √(1 - 2 α μ + α² L²)`. -/
theorem forwardStepClass_stronglyMonotone_inter_lipschitz_subset
    {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α) :
    forwardStepClass α (stronglyMonotoneClass.{u} μ ∩ lipschitzClass.{u} L) ⊆
      lipschitzClass.{u} (Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2)) := by
  have hL : 0 < L := hμ.trans hμL
  have hq := one_sub_two_mul_add_sq_mul_sq_pos hμ hμL hα
  refine forwardStepClass_subset_lipschitzClass_of_finiteClassSRG hα (Real.sqrt_nonneg _) ?_
    fun z hz ↦ ?_
  · rw [classSRG_inter_of_isSRGFull (isSRGFull_stronglyMonotoneClass μ)
      (isSRGFull_lipschitzClass hL.le), Set.mem_inter_iff, classSRG_lipschitzClass hL.le]; simp
  · rw [finiteClassSRG_inter_of_isSRGFull (isSRGFull_stronglyMonotoneClass μ)
      (isSRGFull_lipschitzClass hL.le), Set.mem_inter_iff, finiteClassSRG_stronglyMonotoneClass,
      finiteClassSRG_lipschitzClass hL.le, Set.mem_ofPred_eq, Metric.mem_closedBall,
      dist_zero_right] at hz
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [norm_one_sub_real_smul_sq, Real.sq_sqrt hq.le]
    nlinarith [pow_le_pow_left₀ (norm_nonneg z) hz.2 2, sq_nonneg α]

/-- Tightness of `R = √(1 - 2 α μ + α² L²)` on `stronglyMonotoneClass μ ∩ lipschitzClass L`. -/
theorem not_forwardStepClass_stronglyMonotone_inter_lipschitz_subset
    {μ L α R' : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α)
    (hR' : R' < Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2)) :
    ¬ (forwardStepClass α (stronglyMonotoneClass.{u} μ ∩ lipschitzClass.{u} L) ⊆
      lipschitzClass.{u} R') := by
  intro hsub
  have hL : 0 < L := hμ.trans hμL
  obtain ⟨hz_re, hz_sq'⟩ := re_and_norm_sq_add_sqrt_mul_I μ (show 0 ≤ L ^ 2 - μ ^ 2 by nlinarith)
  set z : ℂ := (μ : ℂ) + (Real.sqrt (L ^ 2 - μ ^ 2) : ℂ) * Complex.I
  have hz_sq : ‖z‖ ^ 2 = L ^ 2 := by linarith
  have hw_mem : (1 : ℂ) - α • z ∈
      finiteClassSRG (forwardStepClass α (stronglyMonotoneClass.{u} μ ∩ lipschitzClass.{u} L)) := by
    rw [finiteClassSRG_forwardStepClass hα.ne']; refine ⟨z, ?_, rfl⟩
    rw [finiteClassSRG_inter_of_isSRGFull (isSRGFull_stronglyMonotoneClass μ)
      (isSRGFull_lipschitzClass hL.le), Set.mem_inter_iff, finiteClassSRG_stronglyMonotoneClass,
      finiteClassSRG_lipschitzClass hL.le, Set.mem_ofPred_eq, Metric.mem_closedBall,
      dist_zero_right, hz_re]
    exact ⟨le_rfl, (sq_le_sq₀ (norm_nonneg z) hL.le).mp hz_sq.le⟩
  have hle := norm_le_of_mem_finiteClassSRG_of_subset_lipschitzClass hsub hw_mem
  have hq := one_sub_two_mul_add_sq_mul_sq_pos hμ hμL hα
  have hnw : ‖(1 : ℂ) - α • z‖ = Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (by rw [norm_one_sub_real_smul_sq, hz_re, hz_sq, Real.sq_sqrt hq.le])
  linarith

/-- Combined tight SRG Lipschitz characterization on
`stronglyMonotoneClass μ ∩ lipschitzClass L`. -/
theorem forwardStepClass_stronglyMonotone_inter_lipschitz_tight
    {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α) :
    forwardStepClass α (stronglyMonotoneClass.{u} μ ∩ lipschitzClass.{u} L) ⊆
        lipschitzClass.{u} (Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2)) ∧
      ∀ R' < Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2),
        ¬ (forwardStepClass α (stronglyMonotoneClass.{u} μ ∩ lipschitzClass.{u} L) ⊆
          lipschitzClass.{u} R') :=
  ⟨forwardStepClass_stronglyMonotone_inter_lipschitz_subset hμ hμL hα,
    fun _ hR' ↦ not_forwardStepClass_stronglyMonotone_inter_lipschitz_subset hμ hμL hα hR'⟩

private lemma isSetLipschitz_forwardStep_of_stronglyMonotone_of_lipschitz {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {μ L α : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α) {A : H → H}
    (hmon : IsStronglyMonotoneOperator μ A) (hLip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖) :
    IsSetLipschitz (Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2)) (ofFun (forwardStep α A)) := by
  have hA_inter : ofFun A ∈ onSpace H (stronglyMonotoneClass.{u} μ ∩ lipschitzClass.{u} L) :=
    ⟨mem_stronglyMonotoneClass_iff.mpr (isSetStronglyMonotone_iff.mpr fun x₁ x₂ _ _ h₁ h₂ ↦ by
        rw [mem_ofFun_iff.mp h₁, mem_ofFun_iff.mp h₂, real_inner_comm]; exact hmon x₁ x₂),
     mem_lipschitzClass_iff.mpr (isSetLipschitz_iff.mpr fun x₁ x₂ _ _ h₁ h₂ ↦ by
        rw [mem_ofFun_iff.mp h₁, mem_ofFun_iff.mp h₂]; exact hLip x₁ x₂)⟩
  exact mem_lipschitzClass_iff.mp (mem_onSpace_iff.mp
    (forwardStepClass_stronglyMonotone_inter_lipschitz_subset hμ hμL hα
      (ofFun_sub_smul_mem_onSpace_forwardStepClass hA_inter)))

/-- Contraction bound `√(1 - 2 α μ + α² L²) < 1` for `α ∈ (0, 2 μ / L²)` (`0 < μ < L`). -/
theorem sqrt_one_sub_two_mul_add_sq_mul_sq_lt_one {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hα : α ∈ Set.Ioo 0 (2 * μ / L ^ 2)) :
    Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) < 1 := by
  have hαL2 : α * L ^ 2 < 2 * μ := (lt_div_iff₀ (sq_pos_of_pos (hμ.trans hμL))).mp hα.2
  have hmul : α * (α * L ^ 2 - 2 * μ) < 0 := mul_neg_of_pos_of_neg hα.1 (by linarith)
  exact (Real.sqrt_lt' zero_lt_one).mpr (by norm_num; linarith)

/-- Every `μ`-strongly monotone, `L`-Lipschitz operator (`0 < μ < L`) on a real Hilbert space has a
unique zero `xStar` (`A xStar = 0`). -/
theorem existsUnique_zero_of_isStronglyMonotoneOperator_of_lipschitz {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) {A : H → H}
    (hmon : IsStronglyMonotoneOperator μ A) (hLip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖) :
    ∃! xStar : H, A xStar = 0 := by
  have hL : 0 < L := hμ.trans hμL
  have hα₀ : μ / L ^ 2 ∈ Set.Ioo 0 (2 * μ / L ^ 2) :=
    ⟨by positivity, div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hL)⟩
  exact (existsUnique_zero_and_tendsto_of_setLipschitz_forwardStep hα₀.1 (Real.sqrt_nonneg _)
    (sqrt_one_sub_two_mul_add_sq_mul_sq_lt_one hμ hμL hα₀)
    (isSetLipschitz_forwardStep_of_stronglyMonotone_of_lipschitz hμ hμL hα₀.1 hmon hLip) 0).1

/-- For a `μ`-strongly monotone, `L`-Lipschitz operator `A` (`0 < μ < L`) on a real Hilbert space,
there exists a unique zero `xStar`, and for **every** `α > 0`,
`‖forwardStepIter α A x₀ k - xStar‖ ≤ (1 - 2 α μ + α² L²)^{k / 2} ‖x₀ - xStar‖`. -/
theorem norm_forwardStepIter_sub_le_of_stronglyMonotone_of_lipschitz {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {μ L α : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hα : 0 < α) {A : H → H}
    (hmon : IsStronglyMonotoneOperator μ A) (hLip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (x₀ : H) :
    (∃! xStar : H, A xStar = 0) ∧
      ∃ xStar : H, A xStar = 0 ∧ ∀ k : ℕ,
        ‖forwardStepIter α A x₀ k - xStar‖ ≤
          (1 - 2 * α * μ + α ^ 2 * L ^ 2) ^ ((k : ℝ) / 2) * ‖x₀ - xStar‖ := by
  have hexu := existsUnique_zero_of_isStronglyMonotoneOperator_of_lipschitz hμ hμL hmon hLip
  obtain ⟨xStar, hxStar, _⟩ := id hexu
  have hq := one_sub_two_mul_add_sq_mul_sq_pos hμ hμL hα
  have hSetLip := isSetLipschitz_forwardStep_of_stronglyMonotone_of_lipschitz hμ hμL hα hmon hLip
  refine ⟨hexu, xStar, hxStar, fun k ↦ ?_⟩
  rw [forwardStepIter_def, ← sqrt_pow_eq_rpow_div_two hq.le k]
  exact norm_iterate_sub_le_of_lipschitz (Real.sqrt_nonneg _) (fun _ _ ↦ hSetLip rfl rfl)
    (by simp [hxStar]) x₀ k

/-- Counterexample to forward-step convergence under the step-size bound `α ∈ (0, 2 μ / L)`: at
`μ = 1`, `L = 2`, and `α = 3 / 4 ∈ (0, 2 μ / L)`, there exist a continuous linear operator
`A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)` (complex multiplication by
`1 + i √3`) and `x₀` such that `0 < μ < L`, `A` is `μ`-strongly monotone and `L`-Lipschitz with
`A 0 = 0`, yet `forwardStepIter α A x₀` does not converge to `0`. -/
theorem erratum_forwardStep_lipschitz_step_bound :
    let μ : ℝ := 1; let L : ℝ := 2; let α : ℝ := 3 / 4
    0 < μ ∧ μ < L ∧ α ∈ Set.Ioo 0 (2 * μ / L) ∧
      ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (x₀ : EuclideanSpace ℝ (Fin 2)),
        IsStronglyMonotoneOperator μ A ∧ (∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) ∧
        A 0 = 0 ∧ ¬ Tendsto (forwardStepIter α A x₀) atTop (𝓝 0) := by
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hnsq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hinn : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let A_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then x.ofLp 0 - Real.sqrt 3 * x.ofLp 1 else Real.sqrt 3 * x.ofLp 0 + x.ofLp 1
      map_add' := fun x y ↦ by
        apply (WithLp.ofLp_injective 2); funext i; simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        apply (WithLp.ofLp_injective 2); funext i
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hA_norm : ∀ u, ‖A_lin u‖ = 2 * ‖u‖ := fun u ↦
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [mul_pow, hnsq (A_lin u), hnsq u]
      change (u.ofLp 0 - Real.sqrt 3 * u.ofLp 1) ^ 2 +
        (Real.sqrt 3 * u.ofLp 0 + u.ofLp 1) ^ 2 = 2 ^ 2 * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)
      linear_combination (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * hsq3)
  let A := A_lin.mkContinuous 2 fun u ↦ (hA_norm u).le
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
  refine ⟨A, x₀, fun x y ↦ ?_, fun x y ↦ ?_, map_zero A, fun htend ↦ ?_⟩
  · change (1 : ℝ) * ‖x - y‖ ^ 2 ≤ ⟪A_lin x - A_lin y, x - y⟫_ℝ
    rw [← map_sub, hinn, hnsq]
    change 1 * ((x - y).ofLp 0 ^ 2 + (x - y).ofLp 1 ^ 2) ≤
      ((x - y).ofLp 0 - Real.sqrt 3 * (x - y).ofLp 1) * (x - y).ofLp 0 +
        (Real.sqrt 3 * (x - y).ofLp 0 + (x - y).ofLp 1) * (x - y).ofLp 1; linarith
  · change ‖A_lin x - A_lin y‖ ≤ 2 * ‖x - y‖; rw [← map_sub, hA_norm]
  · have hstep_sq : ∀ u, ‖forwardStep (3 / 4 : ℝ) A u‖ ^ 2 = (7 / 4 : ℝ) * ‖u‖ ^ 2 := fun u ↦ by
      rw [hnsq, hnsq]
      have h0 : (forwardStep (3 / 4 : ℝ) A u).ofLp 0 =
          (1 / 4 : ℝ) * u.ofLp 0 + (3 / 4 : ℝ) * Real.sqrt 3 * u.ofLp 1 := by
        change u.ofLp 0 - (3 / 4 : ℝ) * (u.ofLp 0 - Real.sqrt 3 * u.ofLp 1) = _; ring
      have h1 : (forwardStep (3 / 4 : ℝ) A u).ofLp 1 =
          -((3 / 4 : ℝ) * Real.sqrt 3 * u.ofLp 0) + (1 / 4 : ℝ) * u.ofLp 1 := by
        change u.ofLp 1 - (3 / 4 : ℝ) * (Real.sqrt 3 * u.ofLp 0 + u.ofLp 1) = _; ring
      rw [h0, h1]; linear_combination (9 / 16 : ℝ) * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * hsq3
    have hge_one : ∀ k : ℕ, (1 : ℝ) ≤ ‖forwardStepIter (3 / 4 : ℝ) A x₀ k‖ ^ 2 := fun k ↦ by
      induction k with
      | zero => rw [forwardStepIter_zero, hnsq]; simp [x₀]
      | succ k ih => rw [forwardStepIter_succ_eq_step, hstep_sq]; linarith
    have hnorm0 : Tendsto (fun k ↦ ‖forwardStepIter (3 / 4 : ℝ) A x₀ k‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp htend).pow 2
    linarith [ge_of_tendsto hnorm0 (Filter.Eventually.of_forall hge_one)]

/-- **Sharp repaired forward-step Lipschitz convergence**: if `0 < μ < L`, `α ∈ (0, 2 μ / L²)`, and
`A : H → H` is `μ`-strongly monotone and `L`-Lipschitz, then `√(1 - 2 α μ + α² L²) < 1`, `A` has a
unique zero `xStar`, and `forwardStepIter α A x₀` converges strongly to `xStar` at rate
`(1 - 2 α μ + α² L²)^{k / 2}`. -/
theorem existsUnique_zero_and_tendsto_forwardStepIter_of_lipschitz {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {μ L α : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hα : α ∈ Set.Ioo 0 (2 * μ / L ^ 2)) {A : H → H}
    (hmon : IsStronglyMonotoneOperator μ A) (hLip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (x₀ : H) :
    Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) < 1 ∧
      (∃! xStar : H, A xStar = 0) ∧
      ∃ xStar : H, A xStar = 0 ∧
        (∀ k : ℕ, ‖forwardStepIter α A x₀ k - xStar‖ ≤
          (1 - 2 * α * μ + α ^ 2 * L ^ 2) ^ ((k : ℝ) / 2) * ‖x₀ - xStar‖) ∧
        Tendsto (forwardStepIter α A x₀) atTop (𝓝 xStar) := by
  have hlt1 := sqrt_one_sub_two_mul_add_sq_mul_sq_lt_one hμ hμL hα
  have hq := one_sub_two_mul_add_sq_mul_sq_pos hμ hμL hα.1
  obtain ⟨hexu, xStar, hxStar, hrate, htend⟩ :=
    existsUnique_zero_and_tendsto_of_setLipschitz_forwardStep hα.1 (Real.sqrt_nonneg _) hlt1
      (isSetLipschitz_forwardStep_of_stronglyMonotone_of_lipschitz hμ hμL hα.1 hmon hLip) x₀
  exact ⟨hlt1, hexu, xStar, hxStar, fun k ↦ sqrt_pow_eq_rpow_div_two hq.le k ▸ hrate k, htend⟩

/-- Strict positivity `0 < 1 - 2 α μ + α² μ / β` whenever `0 < β`, `0 < μ < 1 / β`, and `0 < α`. -/
theorem one_sub_two_mul_add_sq_mul_div_pos {β μ α : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (hμβ : μ < 1 / β) (hα : 0 < α) :
    0 < 1 - 2 * α * μ + α ^ 2 * μ / β := by
  rw [show 1 - 2 * α * μ + α ^ 2 * μ / β = (1 - α * μ) ^ 2 + α ^ 2 * μ * (1 / β - μ) by
    field_simp [hβ.ne']; ring]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (mul_pos (sq_pos_of_pos hα) hμ) (sub_pos.mpr hμβ))

/-- Strict contraction bound `√(1 - 2 α μ + α² μ / β) < 1` for `0 < β`, `0 < μ`, `α ∈ (0, 2 β)`. -/
theorem sqrt_one_sub_two_mul_add_sq_mul_div_lt_one {β μ α : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (hα : α ∈ Set.Ioo 0 (2 * β)) :
    Real.sqrt (1 - 2 * α * μ + α ^ 2 * μ / β) < 1 := by
  have hdiv : α / β < 2 := (div_lt_iff₀ hβ).mpr (by linarith [hα.2])
  have hid : 1 - 2 * α * μ + α ^ 2 * μ / β - 1 = α * μ * (α / β - 2) := by
    field_simp [hβ.ne']; ring
  have hneg : α * μ * (α / β - 2) < 0 := mul_neg_of_pos_of_neg (mul_pos hα.1 hμ) (by linarith)
  exact (Real.sqrt_lt' zero_lt_one).mpr (by norm_num; linarith)

private lemma mem_finiteClassSRG_cocoerciveClass_iff {β : ℝ} (hβ : 0 < β) {z : ℂ} :
    z ∈ finiteClassSRG (cocoerciveClass.{u} β) ↔ β * ‖z‖ ^ 2 ≤ z.re := by
  rw [finiteClassSRG_cocoerciveClass hβ, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (2 * β)⁻¹),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  have hr : (z.re - (2 * β)⁻¹) * (z.re - (2 * β)⁻¹) + z.im * z.im - ((2 * β)⁻¹) ^ 2 =
      (z.re * z.re + z.im * z.im) - β⁻¹ * z.re := by field_simp [hβ.ne']; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := mul_le_mul_of_nonneg_left
      (show z.re * z.re + z.im * z.im ≤ β⁻¹ * z.re by linarith [hr]) hβ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at h2
  · have h2 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hβ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at h2; linarith [hr]

/-- Forward-step Lipschitz containment on `stronglyMonotoneClass μ ∩ cocoerciveClass β`
(`0 < β`, `0 < μ < 1 / β`, `α ∈ (0, 2 β)`):
`I - α (ℳ_μ ∩ 𝒞_β) ⊆ ℒ_R` with `R = √(1 - 2 α μ + α² μ / β)`. -/
theorem forwardStepClass_stronglyMonotone_inter_cocoercive_subset
    {β μ α : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β) (hα : α ∈ Set.Ioo 0 (2 * β)) :
    forwardStepClass α (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β) ⊆
      lipschitzClass.{u} (Real.sqrt (1 - 2 * α * μ + α ^ 2 * μ / β)) := by
  have hq := one_sub_two_mul_add_sq_mul_div_pos hβ hμ hμβ hα.1
  refine forwardStepClass_subset_lipschitzClass_of_finiteClassSRG hα.1 (Real.sqrt_nonneg _) ?_
    fun z hz ↦ ?_
  · rw [classSRG_inter_of_isSRGFull (isSRGFull_stronglyMonotoneClass μ)
      (isSRGFull_cocoerciveClass hβ), Set.mem_inter_iff, classSRG_cocoerciveClass hβ]; simp
  · rw [finiteClassSRG_inter_of_isSRGFull (isSRGFull_stronglyMonotoneClass μ)
      (isSRGFull_cocoerciveClass hβ), Set.mem_inter_iff, finiteClassSRG_stronglyMonotoneClass,
      mem_finiteClassSRG_cocoerciveClass_iff hβ, Set.mem_ofPred_eq] at hz
    have hsq : ‖z‖ ^ 2 ≤ z.re / β := (le_div_iff₀ hβ).mpr (by linarith [hz.2])
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [norm_one_sub_real_smul_sq, Real.sq_sqrt hq.le]
    have hdiv_lt : α / β < 2 := (div_lt_iff₀ hβ).mpr (by linarith [hα.2])
    have hs1 : α ^ 2 * ‖z‖ ^ 2 ≤ α ^ 2 * (z.re / β) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg α)
    have hs2 : α * (2 - α / β) * μ ≤ α * (2 - α / β) * z.re :=
      mul_le_mul_of_nonneg_left hz.1 (mul_pos hα.1 (by linarith)).le
    have hid1 : 1 - 2 * α * z.re + α ^ 2 * (z.re / β) = 1 - α * (2 - α / β) * z.re := by
      field_simp [hβ.ne']; ring
    have hid2 : 1 - α * (2 - α / β) * μ = 1 - 2 * α * μ + α ^ 2 * μ / β := by
      field_simp [hβ.ne']; ring
    linarith

/-- Tightness of `R = √(1 - 2 α μ + α² μ / β)` on `stronglyMonotoneClass μ ∩ cocoerciveClass β`. -/
theorem not_forwardStepClass_stronglyMonotone_inter_cocoercive_subset
    {β μ α R' : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β) (hα : α ∈ Set.Ioo 0 (2 * β))
    (hR' : R' < Real.sqrt (1 - 2 * α * μ + α ^ 2 * μ / β)) :
    ¬ (forwardStepClass α (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β) ⊆
      lipschitzClass.{u} R') := by
  intro hsub
  obtain ⟨hz_re, hz_sq'⟩ :=
    re_and_norm_sq_add_sqrt_mul_I μ (mul_pos hμ (sub_pos.mpr hμβ)).le
  set z : ℂ := (μ : ℂ) + (Real.sqrt (μ * (1 / β - μ)) : ℂ) * Complex.I
  have hz_sq : ‖z‖ ^ 2 = μ / β := by rw [hz_sq']; field_simp [hβ.ne']; ring
  let 𝒞 := stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β
  have hw_mem : (1 : ℂ) - α • z ∈ finiteClassSRG (forwardStepClass α 𝒞) := by
    rw [finiteClassSRG_forwardStepClass hα.1.ne']; refine ⟨z, ?_, rfl⟩
    rw [finiteClassSRG_inter_of_isSRGFull (isSRGFull_stronglyMonotoneClass μ)
      (isSRGFull_cocoerciveClass hβ), Set.mem_inter_iff, finiteClassSRG_stronglyMonotoneClass,
      mem_finiteClassSRG_cocoerciveClass_iff hβ, Set.mem_ofPred_eq, hz_re, hz_sq]
    exact ⟨le_rfl, by rw [mul_div_cancel₀ _ hβ.ne']⟩
  have hle := norm_le_of_mem_finiteClassSRG_of_subset_lipschitzClass hsub hw_mem
  have hq := one_sub_two_mul_add_sq_mul_div_pos hβ hμ hμβ hα.1
  have hnw : ‖(1 : ℂ) - α • z‖ = Real.sqrt (1 - 2 * α * μ + α ^ 2 * μ / β) :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (by rw [norm_one_sub_real_smul_sq, hz_re, hz_sq, Real.sq_sqrt hq.le, mul_div_assoc])
  linarith

/-- Combined tight SRG Lipschitz characterization on
`stronglyMonotoneClass μ ∩ cocoerciveClass β`. -/
theorem forwardStepClass_stronglyMonotone_inter_cocoercive_tight
    {β μ α : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β) (hα : α ∈ Set.Ioo 0 (2 * β)) :
    forwardStepClass α (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β) ⊆
        lipschitzClass.{u} (Real.sqrt (1 - 2 * α * μ + α ^ 2 * μ / β)) ∧
      ∀ R' < Real.sqrt (1 - 2 * α * μ + α ^ 2 * μ / β),
        ¬ (forwardStepClass α (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β) ⊆
          lipschitzClass.{u} R') :=
  ⟨forwardStepClass_stronglyMonotone_inter_cocoercive_subset hβ hμ hμβ hα,
    fun _ hR' ↦ not_forwardStepClass_stronglyMonotone_inter_cocoercive_subset hβ hμ hμβ hα hR'⟩

/-- **Forward-step exponential convergence under strong monotonicity and cocoercivity**: if `0 < β`,
`0 < μ < 1 / β`, `α ∈ (0, 2 β)`, and `A : H → H` is `μ`-strongly monotone and `β`-cocoercive, then
`A` admits a unique zero `xStar` and `forwardStepIter α A x₀` converges strongly to `xStar` at rate
`(1 - 2 α μ + α² μ / β)^{k / 2}`. -/
theorem existsUnique_zero_and_tendsto_forwardStepIter_of_isCocoercive {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {β μ α : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ < 1 / β) (hα : α ∈ Set.Ioo 0 (2 * β)) {A : H → H}
    (hmon : IsStronglyMonotoneOperator μ A) (hcoc : IsCocoercive β A) (x₀ : H) :
    (∃! xStar : H, A xStar = 0) ∧
      ∃ xStar : H, A xStar = 0 ∧
        (∀ k : ℕ, ‖forwardStepIter α A x₀ k - xStar‖ ≤
          (1 - 2 * α * μ + α ^ 2 * μ / β) ^ ((k : ℝ) / 2) * ‖x₀ - xStar‖) ∧
        Tendsto (forwardStepIter α A x₀) atTop (𝓝 xStar) := by
  have hA_inter : ofFun A ∈ onSpace H (stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} β) :=
    ⟨mem_stronglyMonotoneClass_iff.mpr (isSetStronglyMonotone_iff.mpr fun x₁ x₂ _ _ h₁ h₂ ↦ by
        rw [mem_ofFun_iff.mp h₁, mem_ofFun_iff.mp h₂, real_inner_comm]; exact hmon x₁ x₂),
     isSetCocoercive_ofFun_iff.mpr hcoc⟩
  have hq := one_sub_two_mul_add_sq_mul_div_pos hβ hμ hμβ hα.1
  obtain ⟨hexu, xStar, hxStar, hrate, htend⟩ :=
    existsUnique_zero_and_tendsto_of_setLipschitz_forwardStep hα.1 (Real.sqrt_nonneg _)
      (sqrt_one_sub_two_mul_add_sq_mul_div_lt_one hβ hμ hα)
      (mem_lipschitzClass_iff.mp (mem_onSpace_iff.mp
        (forwardStepClass_stronglyMonotone_inter_cocoercive_subset hβ hμ hμβ hα
          (ofFun_sub_smul_mem_onSpace_forwardStepClass hA_inter)))) x₀
  exact ⟨hexu, xStar, hxStar, fun k ↦ sqrt_pow_eq_rpow_div_two hq.le k ▸ hrate k, htend⟩

/-! ### 4. Infinite-Dimensional Intended-Domain Non-Vacuity on `lp (fun _ : ℕ ↦ ℝ) 2` -/

section InfiniteDimensionalNonVacuity

private abbrev l2Nat : Type := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def l2BasisVec (n : ℕ) : l2Nat := lp.single 2 n (1 : ℝ)

private lemma inner_l2BasisVec_left (n : ℕ) (x : l2Nat) : ⟪l2BasisVec n, x⟫_ℝ = x n := by
  simpa [l2BasisVec] using lp.inner_single_left (G := fun _ : ℕ ↦ ℝ) (𝕜 := ℝ) n (1 : ℝ) x

private lemma orthonormal_l2BasisVec : Orthonormal ℝ l2BasisVec :=
  orthonormal_iff_ite.mpr fun i j ↦ by
    rw [inner_l2BasisVec_left]
    by_cases hij : i = j
    · subst hij; simp [l2BasisVec]
    · simp [hij, l2BasisVec]

private lemma inner_l2BasisVec_eq (i j : ℕ) :
    ⟪l2BasisVec i, l2BasisVec j⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal_l2BasisVec i j

/-- The sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_l2Nat : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range l2BasisVec)) :=
    @FiniteDimensional.finiteDimensional_submodule ℝ l2Nat _ _ _ hfin _
  have : Finite ℕ := Module.Finite.finite_basis
    (Module.Basis.span orthonormal_l2BasisVec.linearIndependent)
  exact _root_.not_finite ℕ

/-- Non-degenerate strongly convex smooth potential
`f(x) = (1 / 2) ‖x‖² + (1 / 2) (x 0)² - x 1` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def l2QuadPotential (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * (x 0) ^ 2 - x 1
theorem l2QuadPotential_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2QuadPotential x = (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * (x 0) ^ 2 - x 1 := rfl
@[simp, grind =] theorem l2QuadPotential_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2QuadPotential x = (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * (x 0) ^ 2 - x 1 := rfl

/-- Non-self-adjoint shifted plane-rotation operator
`A(x) = x - (x 1) e₀ + (x 0) e₁ - e₂` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def l2SkewShiftOp (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  x - (x 1) • lp.single 2 0 (1 : ℝ) + (x 0) • lp.single 2 1 (1 : ℝ) - lp.single 2 2 (1 : ℝ)
theorem l2SkewShiftOp_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2SkewShiftOp x =
      x - (x 1) • lp.single 2 0 (1 : ℝ) + (x 0) • lp.single 2 1 (1 : ℝ) -
        lp.single 2 2 (1 : ℝ) := rfl
@[simp, grind =] theorem l2SkewShiftOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2SkewShiftOp x =
      x - (x 1) • lp.single 2 0 (1 : ℝ) + (x 0) • lp.single 2 1 (1 : ℝ) -
        lp.single 2 2 (1 : ℝ) := rfl

private lemma l2QuadPotential_eq_inner (x : l2Nat) :
    l2QuadPotential x =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ⟪l2BasisVec 0, x⟫_ℝ ^ 2 - ⟪l2BasisVec 1, x⟫_ℝ := by
  rw [l2QuadPotential_def, inner_l2BasisVec_left, inner_l2BasisVec_left]

private lemma l2SkewShiftOp_eq_inner (x : l2Nat) :
    l2SkewShiftOp x =
      x - ⟪l2BasisVec 1, x⟫_ℝ • l2BasisVec 0 + ⟪l2BasisVec 0, x⟫_ℝ • l2BasisVec 1 -
        l2BasisVec 2 := by
  rw [l2SkewShiftOp_def, inner_l2BasisVec_left, inner_l2BasisVec_left]; rfl

private lemma hasFDerivAt_l2QuadPotential (x : l2Nat) :
    HasFDerivAt l2QuadPotential
      (innerSL ℝ (x + ⟪l2BasisVec 0, x⟫_ℝ • l2BasisVec 0 - l2BasisVec 1)) x := by
  rw [funext l2QuadPotential_eq_inner]
  have hd_norm : HasFDerivAt (fun y : l2Nat ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ x) x :=
    ((TauCeti.hasLipschitzGrad_half_norm_sq (E := l2Nat)).hasFDerivAt x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring)
  have hl0 : HasFDerivAt (fun y : l2Nat ↦ ⟪l2BasisVec 0, y⟫_ℝ) (innerSL ℝ (l2BasisVec 0)) x :=
    (innerSL ℝ (l2BasisVec 0)).hasFDerivAt
  have hl1 : HasFDerivAt (fun y : l2Nat ↦ ⟪l2BasisVec 1, y⟫_ℝ) (innerSL ℝ (l2BasisVec 1)) x :=
    (innerSL ℝ (l2BasisVec 1)).hasFDerivAt
  refine ((hd_norm.fun_add ((hl0.pow 2).const_mul (1 / 2 : ℝ))).fun_sub hl1).congr_fderiv ?_
  ext v; simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply, inner_sub_left,
    inner_add_left, real_inner_smul_left, smul_eq_mul]; ring

private lemma gradient_l2QuadPotential_eq (x : l2Nat) :
    gradient l2QuadPotential x = x + ⟪l2BasisVec 0, x⟫_ℝ • l2BasisVec 0 - l2BasisVec 1 :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    ((hasFDerivAt_l2QuadPotential x).congr_fderiv (by ext; rfl))).gradient

private lemma two_coord_sq_le_norm_sq (d : l2Nat) :
    ⟪l2BasisVec 0, d⟫_ℝ ^ 2 + ⟪l2BasisVec 1, d⟫_ℝ ^ 2 ≤ ‖d‖ ^ 2 := by
  have hb := orthonormal_l2BasisVec.sum_inner_products_le (s := ({0, 1} : Finset ℕ)) d
  simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Real.norm_eq_abs, sq_abs] using hb

/-- **Joint infinite-dimensional non-vacuity**: on the infinite-dimensional real Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2`, at `μ = 1`, `L = 2`, `β = 1 / 2`, and `α = 1 / 4`, `l2QuadPotential` and
`l2SkewShiftOp` simultaneously satisfy all gradient-descent and forward-step hypotheses with
nonzero solutions and non-self-adjointness (`ofFun l2SkewShiftOp ∉ convexSubdiffClass`). -/
theorem l2_joint_nonvacuity_gradDescent_and_forwardStep :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    (let μ : ℝ := 1; let L : ℝ := 2; let β : ℝ := 1 / 2; let α : ℝ := 1 / 4
     0 < μ ∧ μ < L ∧ 0 < β ∧ μ < 1 / β ∧
       α ∈ Set.Ioo 0 (2 / L) ∧ α ∈ Set.Ioo 0 (2 * μ / L ^ 2) ∧ α ∈ Set.Ioo 0 (2 * β) ∧
       ConvexOn ℝ Set.univ l2QuadPotential ∧
       StrongConvexOn Set.univ μ l2QuadPotential ∧
       TauCeti.HasLipschitzGrad L l2QuadPotential (gradient l2QuadPotential) ∧
       (∃ xStar : lp (fun _ : ℕ ↦ ℝ) 2, xStar ≠ 0 ∧ IsMinOn l2QuadPotential Set.univ xStar) ∧
       IsStronglyMonotoneOperator μ l2SkewShiftOp ∧
       IsCocoercive β l2SkewShiftOp ∧
       (∀ x y, ‖l2SkewShiftOp x - l2SkewShiftOp y‖ ≤ L * ‖x - y‖) ∧
       (∃ zStar : lp (fun _ : ℕ ↦ ℝ) 2, zStar ≠ 0 ∧ l2SkewShiftOp zStar = 0) ∧
       HilbertOperator.of (ofFun l2SkewShiftOp) ∉ convexSubdiffClass.{0}) := by
  refine ⟨not_finiteDimensional_l2Nat, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  have he0_norm : ‖l2BasisVec 0‖ = 1 := orthonormal_l2BasisVec.1 0
  have hsc : StrongConvexOn Set.univ 1 l2QuadPotential := by
    rw [strongConvexOn_iff_convex]
    have hsq : ConvexOn ℝ Set.univ (fun x : l2Nat ↦ (1 / 2 : ℝ) * ⟪l2BasisVec 0, x⟫_ℝ ^ 2) :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
        have hd : a * ⟪l2BasisVec 0, x⟫_ℝ ^ 2 + b * ⟪l2BasisVec 0, y⟫_ℝ ^ 2 -
            (a * ⟪l2BasisVec 0, x⟫_ℝ + b * ⟪l2BasisVec 0, y⟫_ℝ) ^ 2 =
            a * b * (⟪l2BasisVec 0, x⟫_ℝ - ⟪l2BasisVec 0, y⟫_ℝ) ^ 2 := by
          linear_combination (a * ⟪l2BasisVec 0, x⟫_ℝ ^ 2 + b * ⟪l2BasisVec 0, y⟫_ℝ ^ 2) * hab.symm
        nlinarith [sq_nonneg (⟪l2BasisVec 0, x⟫_ℝ - ⟪l2BasisVec 0, y⟫_ℝ), mul_nonneg ha hb]⟩
    convert hsq.add ((-innerSL ℝ (l2BasisVec 1)).toLinearMap.convexOn convex_univ) using 1
    ext x; rw [l2QuadPotential_eq_inner]
    simp only [Pi.add_apply, ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply]; ring
  have hconv : ConvexOn ℝ Set.univ l2QuadPotential :=
    strongConvexOn_zero.mp (hsc.mono zero_le_one)
  have hsm : TauCeti.HasLipschitzGrad 2 l2QuadPotential (gradient l2QuadPotential) := by
    refine ⟨by norm_num, fun x ↦ gradient_l2QuadPotential_eq x ▸ hasFDerivAt_l2QuadPotential x,
      fun x y ↦ ?_⟩
    rw [gradient_l2QuadPotential_eq, gradient_l2QuadPotential_eq]
    set d : l2Nat := x - y
    rw [show (x + ⟪l2BasisVec 0, x⟫_ℝ • l2BasisVec 0 - l2BasisVec 1) -
      (y + ⟪l2BasisVec 0, y⟫_ℝ • l2BasisVec 0 - l2BasisVec 1) =
      d + ⟪l2BasisVec 0, d⟫_ℝ • l2BasisVec 0 by dsimp only [d]; rw [inner_sub_right]; module]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, norm_add_sq_real, real_inner_smul_right, real_inner_comm (l2BasisVec 0) d,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he0_norm]
    have hc0 : ⟪l2BasisVec 0, d⟫_ℝ ^ 2 ≤ ‖d‖ ^ 2 := by
      linarith [two_coord_sq_le_norm_sq d, sq_nonneg ⟪l2BasisVec 1, d⟫_ℝ]
    nlinarith
  have hmin_e1 : IsMinOn l2QuadPotential Set.univ (l2BasisVec 1) := by
    rw [isMinOn_univ_iff_gradient_eq_zero hconv hsm, gradient_l2QuadPotential_eq,
      inner_l2BasisVec_eq]; simp
  have hA_diff : ∀ x y : l2Nat, l2SkewShiftOp x - l2SkewShiftOp y =
      (x - y) + (-⟪l2BasisVec 1, x - y⟫_ℝ • l2BasisVec 0 +
        ⟪l2BasisVec 0, x - y⟫_ℝ • l2BasisVec 1) := fun x y ↦ by
    rw [l2SkewShiftOp_eq_inner, l2SkewShiftOp_eq_inner, inner_sub_right, inner_sub_right]; module
  have hJ_orth : ∀ d : l2Nat,
      ⟪-⟪l2BasisVec 1, d⟫_ℝ • l2BasisVec 0 + ⟪l2BasisVec 0, d⟫_ℝ • l2BasisVec 1, d⟫_ℝ = 0 :=
    fun d ↦ by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hA_inner : ∀ x y : l2Nat, ⟪l2SkewShiftOp x - l2SkewShiftOp y, x - y⟫_ℝ = ‖x - y‖ ^ 2 :=
    fun x y ↦ by rw [hA_diff, inner_add_left, real_inner_self_eq_norm_sq, hJ_orth, add_zero]
  have hA_norm_sq : ∀ x y : l2Nat, ‖l2SkewShiftOp x - l2SkewShiftOp y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 :=
    fun x y ↦ by
      set d : l2Nat := x - y
      set jd : l2Nat := -⟪l2BasisVec 1, d⟫_ℝ • l2BasisVec 0 + ⟪l2BasisVec 0, d⟫_ℝ • l2BasisVec 1
      have hjd_sq : ‖jd‖ ^ 2 = ⟪l2BasisVec 0, d⟫_ℝ ^ 2 + ⟪l2BasisVec 1, d⟫_ℝ ^ 2 := by
        dsimp only [jd]; rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
          inner_l2BasisVec_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, he0_norm, orthonormal_l2BasisVec.1 1]
        norm_num; ring
      have hjd_orth : ⟪jd, d⟫_ℝ = 0 := hJ_orth d
      rw [hA_diff x y, norm_add_sq_real, real_inner_comm jd d, hjd_orth, hjd_sq]
      linarith [two_coord_sq_le_norm_sq d]
  have hA_lip : ∀ x y : l2Nat, ‖l2SkewShiftOp x - l2SkewShiftOp y‖ ≤ 2 * ‖x - y‖ := fun x y ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rw [mul_pow]; linarith [hA_norm_sq x y, sq_nonneg ‖x - y‖])
  refine ⟨hconv, hsc, hsm, ⟨l2BasisVec 1, orthonormal_l2BasisVec.ne_zero 1, hmin_e1⟩,
    fun x y ↦ by rw [hA_inner]; linarith,
    fun x y ↦ by rw [hA_inner]; linarith [hA_norm_sq x y], hA_lip,
    ⟨l2BasisVec 2, orthonormal_l2BasisVec.ne_zero 2, ?_⟩, ?_⟩
  · rw [l2SkewShiftOp_eq_inner, inner_l2BasisVec_eq, inner_l2BasisVec_eq]; simp
  · rw [← mem_onSpace_iff, mem_onSpace_convexSubdiffClass_iff]
    rintro ⟨g, hg, hAg⟩
    obtain ⟨hfin, _⟩ := VariationalAnalysis.hasLipschitzGrad_of_mem_subdifferential_lipschitz
      zero_le_two (fun y ↦ by rw [← hAg]; exact mem_ofFun_iff.mpr rfl) hA_lip
    let A₀_lin : l2Nat →ₗ[ℝ] l2Nat :=
      { toFun := fun x ↦
          x - ⟪l2BasisVec 1, x⟫_ℝ • l2BasisVec 0 + ⟪l2BasisVec 0, x⟫_ℝ • l2BasisVec 1
        map_add' := fun x y ↦ by rw [inner_add_right, inner_add_right]; module
        map_smul' := fun c x ↦ by simp only [real_inner_smul_right, RingHom.id_apply]; module }
    let A₀ : l2Nat →L[ℝ] l2Nat := A₀_lin.mkContinuous 2 fun x ↦ by
      have h0 : A₀_lin x = l2SkewShiftOp x - l2SkewShiftOp 0 := by
        change x - ⟪l2BasisVec 1, x⟫_ℝ • l2BasisVec 0 + ⟪l2BasisVec 0, x⟫_ℝ • l2BasisVec 1 = _
        rw [l2SkewShiftOp_eq_inner, l2SkewShiftOp_eq_inner, inner_zero_right, inner_zero_right]
        module
      rw [h0]; simpa using hA_lip x 0
    let ψ : l2Nat → ℝ := fun z ↦ (g z).toReal + ⟪l2BasisVec 2, z⟫_ℝ
    have hA₀_sub : ofFun A₀ = TauCeti.subdifferential (innerₗ l2Nat) (fun z ↦ (ψ z : EReal)) := by
      funext x; ext w
      rw [mem_ofFun_iff, TauCeti.mem_subdifferential_coe_iff]; simp_rw [innerₗ_apply_apply]
      have hx_mem : l2SkewShiftOp x ∈ TauCeti.subdifferential (innerₗ l2Nat) g x := by
        rw [← hAg]; exact mem_ofFun_iff.mpr rfl
      have hshift : A₀ x = l2SkewShiftOp x + l2BasisVec 2 := by
        change x - ⟪l2BasisVec 1, x⟫_ℝ • l2BasisVec 0 + ⟪l2BasisVec 0, x⟫_ℝ • l2BasisVec 1 = _
        rw [l2SkewShiftOp_eq_inner]; module
      constructor
      · rintro rfl z
        have hle := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ l2Nat)
          hg.ne_bot (hfin x).2).mp hx_mem z (hfin z).2
        rw [innerₗ_apply_apply] at hle; dsimp only [ψ]
        rw [hshift, inner_add_right, real_inner_comm (l2BasisVec 2) (z - x), inner_sub_right]
        linarith
      · intro h
        have hsub : w - l2BasisVec 2 ∈ TauCeti.subdifferential (innerₗ l2Nat) g x := by
          rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ l2Nat)
            hg.ne_bot (hfin x).2]
          intro z _; have hle := h z; dsimp only [ψ] at hle
          rw [innerₗ_apply_apply, inner_sub_right, real_inner_comm (l2BasisVec 2) (z - x),
            inner_sub_right]; linarith
        have hsv : IsAtMostSingleValued (TauCeti.subdifferential (innerₗ l2Nat) g) := by
          rw [← hAg]; exact isAtMostSingleValued_ofFun _
        rw [hshift, ← isAtMostSingleValued_iff.mp hsv x hsub hx_mem, sub_add_cancel]
    have hsym := inner_apply_eq_of_ofFun_eq_subdifferential hA₀_sub (l2BasisVec 0) (l2BasisVec 1)
    have h1 : ⟪A₀ (l2BasisVec 0), l2BasisVec 1⟫_ℝ = 1 := by
      change ⟪l2BasisVec 0 - ⟪l2BasisVec 1, l2BasisVec 0⟫_ℝ • l2BasisVec 0 +
        ⟪l2BasisVec 0, l2BasisVec 0⟫_ℝ • l2BasisVec 1, l2BasisVec 1⟫_ℝ = 1
      rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      simp_rw [inner_l2BasisVec_eq]; norm_num
    have h2 : ⟪l2BasisVec 0, A₀ (l2BasisVec 1)⟫_ℝ = -1 := by
      change ⟪l2BasisVec 0, l2BasisVec 1 - ⟪l2BasisVec 1, l2BasisVec 1⟫_ℝ • l2BasisVec 0 +
        ⟪l2BasisVec 0, l2BasisVec 1⟫_ℝ • l2BasisVec 1⟫_ℝ = -1
      rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      simp_rw [inner_l2BasisVec_eq]; norm_num
    linarith

end InfiniteDimensionalNonVacuity

end Papers.arxiv_1902_09788

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Yi-Bin Xiao, and
   Ta Quang Son, "On AKKT optimality conditions for cone-constrained vector optimization
   problems", arXiv:1902.07416 (v1), https://arxiv.org/abs/1902.07416v1. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.Conic.ReflexiveCone
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Cone-Constrained Vector Optimization and AKKT Conditions

This module formalizes the core definitions and structural preliminaries for smooth
cone-constrained vector optimization problems (CCVPs) in `EuclideanSpace ℝ (Fin n)` with
finite-dimensional objective `f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)` and Banach-valued
constraint `g : EuclideanSpace ℝ (Fin n) → Y` ordered by a proper closed convex cone
`Θ : ProperCone ℝ Y`.

## Main declarations

- **Weak-* closedness of the polar cone**:
  `ProperCone.isClosed_weakStar_strongDual`, `ProperCone.mem_strongDual_of_tendsto_weakStar`.
- **Riesz adjoint of the Fréchet derivative**: `Optimization.fderivAdj`,
  `Optimization.fderivAdj_def`, `Optimization.inner_fderivAdj_left`,
  `Optimization.inner_fderivAdj_right`, `Optimization.toDual_fderivAdj`,
  `Optimization.norm_fderivAdj`, `Optimization.norm_fderivAdj_le`,
  `Optimization.continuous_fderivAdj_of_contDiff`,
  `Optimization.fderivAdj_toDual_eq_sum_smul_gradient`.
- **Feasible set and weak efficiency characterizations**: `Optimization.ccvpFeasibleSet`,
  `Optimization.apply_nonpos_of_mem_ccvpFeasibleSet`, `Optimization.isClosed_ccvpFeasibleSet`,
  `Optimization.isWeaklyEfficient_ccvp_iff`, `Optimization.isLocallyWeaklyEfficient_ccvp_iff`,
  `Optimization.isLocallyWeaklyEfficient_ccvp_iff_exists_closedBall`.
- **KKT, AKKT, convexity, strict CQs, and BAKKT**:
  `Optimization.SatisfiesKKT`, `Optimization.satisfiesKKT_iff_fderiv`,
  `Optimization.SatisfiesAKKT`, `Optimization.IsAKKTSeq`,
  `Optimization.satisfiesAKKT_iff_exists_isAKKTSeq`, `Optimization.SatisfiesKKT.satisfiesAKKT`,
  `Optimization.IsConeConvex`, `Optimization.IsConeConvex.convex_ccvpFeasibleSet`,
  `Optimization.IsConeConvex.convexOn_comp_strongDual`, `Optimization.IsConvexCCVP`,
  `Optimization.IsStrictCQ`, `Optimization.SatisfiesBAKKT`,
  `Optimization.SatisfiesKKT.satisfiesBAKKT`, `Optimization.SatisfiesBAKKT.satisfiesAKKT`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1902.07416v1`, Section 3,
`\label{Section3}`):
- Lines 149–153: adjoint operator `∇g(x)*` (`Optimization.fderivAdj`) and weak-* closedness of the
  polar cone `Θ_+` (`ProperCone.isClosed_weakStar_strongDual`,
  `ProperCone.mem_strongDual_of_tendsto_weakStar`).
- Lines 155–160 & 194: feasible set `ℱ` (`Optimization.ccvpFeasibleSet`) and local/global weak
  efficiency characterizations (`Optimization.isWeaklyEfficient_ccvp_iff`,
  `Optimization.isLocallyWeaklyEfficient_ccvp_iff`,
  `Optimization.isLocallyWeaklyEfficient_ccvp_iff_exists_closedBall`).
- Lines 162–173 (`\label{def-KKT}`): `Optimization.SatisfiesKKT`.
- Lines 177–189 (Definition 3.2): `Optimization.SatisfiesAKKT` and `Optimization.IsAKKTSeq`.
- Lines 269–274: `Θ`-convexity (`Optimization.IsConeConvex`) and convex CCVPs
  (`Optimization.IsConvexCCVP`).
- Lines 318–329 (`\label{strict-CQ}` and Definition 3.6): `Optimization.IsStrictCQ` and
  `Optimization.SatisfiesBAKKT`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_1902_07416

namespace ProperCone

/-! ### Weak-* closedness of the strong dual cone -/

/-- The polar cone `Θ.strongDual` of a proper cone `Θ` in a real seminormed space `Y` is
weak-* closed in `WeakDual ℝ Y`. -/
theorem isClosed_weakStar_strongDual {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Θ : ProperCone ℝ Y) :
    IsClosed (WeakDual.toStrongDual ⁻¹' (Θ.strongDual : Set (StrongDual ℝ Y))) := by
  have heq :
      WeakDual.toStrongDual ⁻¹' (Θ.strongDual : Set (StrongDual ℝ Y)) =
        ⋂ y : ↥(Θ : Set Y), {φ : WeakDual ℝ Y | 0 ≤ φ y.1} := by
    ext φ
    simp [_root_.ProperCone.mem_strongDual]
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_Ici.preimage (WeakDual.eval_continuous (𝕜 := ℝ) y.1)

/-- If a family of functionals in `Θ.strongDual` converges in the weak-* topology along a
non-trivial filter `𝓕` to `μ`, then `μ ∈ Θ.strongDual`. -/
theorem mem_strongDual_of_tendsto_weakStar {ι Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {Θ : ProperCone ℝ Y} {𝓕 : Filter ι} [𝓕.NeBot]
    {μSeq : ι → StrongDual ℝ Y} {μ : StrongDual ℝ Y}
    (hmem : ∀ k, μSeq k ∈ Θ.strongDual)
    (htend : Tendsto (fun k ↦ WeakDual.toStrongDual.symm (μSeq k)) 𝓕
      (𝓝 (WeakDual.toStrongDual.symm μ))) :
    μ ∈ Θ.strongDual := by
  have hclosed := isClosed_weakStar_strongDual Θ
  have hev : ∀ᶠ k in 𝓕,
      WeakDual.toStrongDual.symm (μSeq k) ∈
        WeakDual.toStrongDual ⁻¹' (Θ.strongDual : Set (StrongDual ℝ Y)) :=
    Filter.Eventually.of_forall fun k ↦ by
      simpa [Set.mem_preimage] using hmem k
  have hlim := hclosed.mem_of_tendsto htend hev
  simpa [Set.mem_preimage] using hlim

end ProperCone

namespace Optimization

/-! ### Riesz adjoint of the Fréchet derivative -/

/-- Riesz adjoint `∇g(x)* : StrongDual ℝ Y →L[ℝ] EuclideanSpace ℝ (Fin n)` of the Fréchet
derivative `fderiv ℝ g x`, obtained by pulling back `VariationalAnalysis.adjointCLM (fderiv ℝ g x)`
along the Fréchet–Riesz isomorphism on `EuclideanSpace ℝ (Fin n)`. -/
def fderivAdj {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (x : EuclideanSpace ℝ (Fin n)) :
    StrongDual ℝ Y →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap).comp
    (VariationalAnalysis.adjointCLM (fderiv ℝ g x))

/-- Definitional unfolding of `Optimization.fderivAdj`. -/
theorem fderivAdj_def {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (x : EuclideanSpace ℝ (Fin n)) :
    fderivAdj g x =
      ((InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap).comp
        (VariationalAnalysis.adjointCLM (fderiv ℝ g x)) := rfl

/-- Pointwise evaluation of `Optimization.fderivAdj` as the Riesz dual of `μ ∘ fderiv ℝ g x`. -/
theorem fderivAdj_apply {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (x : EuclideanSpace ℝ (Fin n)) (μ : StrongDual ℝ Y) :
    fderivAdj g x μ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (μ.comp (fderiv ℝ g x)) :=
  rfl

@[simp, grind =]
theorem inner_fderivAdj_left {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (x d : EuclideanSpace ℝ (Fin n))
    (μ : StrongDual ℝ Y) :
    ⟪fderivAdj g x μ, d⟫_ℝ = μ (fderiv ℝ g x d) := by
  rw [fderivAdj_def, ContinuousLinearMap.comp_apply]
  simp [InnerProductSpace.toDual_symm_apply]

@[simp, grind =]
theorem inner_fderivAdj_right {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (x d : EuclideanSpace ℝ (Fin n))
    (μ : StrongDual ℝ Y) :
    ⟪d, fderivAdj g x μ⟫_ℝ = μ (fderiv ℝ g x d) := by
  rw [real_inner_comm, inner_fderivAdj_left]

@[simp]
theorem toDual_fderivAdj {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (x : EuclideanSpace ℝ (Fin n))
    (μ : StrongDual ℝ Y) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (fderivAdj g x μ) =
      μ.comp (fderiv ℝ g x) := by
  ext d
  simp

@[simp]
theorem norm_fderivAdj {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (x : EuclideanSpace ℝ (Fin n))
    (μ : StrongDual ℝ Y) :
    ‖fderivAdj g x μ‖ = ‖μ.comp (fderiv ℝ g x)‖ := by
  rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map, toDual_fderivAdj]

/-- Operator-norm bound for `Optimization.fderivAdj`. -/
theorem norm_fderivAdj_le {n : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (x : EuclideanSpace ℝ (Fin n))
    (μ : StrongDual ℝ Y) :
    ‖fderivAdj g x μ‖ ≤ ‖fderiv ℝ g x‖ * ‖μ‖ := by
  rw [norm_fderivAdj, mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le μ (fderiv ℝ g x)

/-- If `g : EuclideanSpace ℝ (Fin n) → Y` is continuously Fréchet differentiable (`ContDiff ℝ 1 g`),
then `x ↦ fderivAdj g x` is continuous in operator norm. -/
theorem continuous_fderivAdj_of_contDiff {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} (hg : ContDiff ℝ 1 g) :
    Continuous (fun x ↦ fderivAdj g x) := by
  let adjOp :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] Y) →L[ℝ]
        StrongDual ℝ Y →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) Y ℝ).flip
  have hEq :
      (fun x ↦ fderivAdj g x) = fun x ↦
        ((InnerProductSpace.toDual ℝ
            (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap).comp
          (adjOp (fderiv ℝ g x)) := by
    funext x
    ext μ d
    simp [fderivAdj_def, adjOp]
  rw [hEq]
  exact Continuous.clm_comp continuous_const
    (adjOp.continuous.comp (hg.continuous_fderiv one_ne_zero))

/-- Coordinate-gradient formula for `fderivAdj` when the constraint codomain is
`EuclideanSpace ℝ (Fin p)` and `g` is differentiable at `x`. -/
theorem fderivAdj_toDual_eq_sum_smul_gradient {n p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x)
    (v : EuclideanSpace ℝ (Fin p)) :
    fderivAdj g x (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v) =
      ∑ j : Fin p, v j • gradient (fun y ↦ g y j) x := by
  refine ext_inner_right ℝ fun d ↦ ?_
  rw [inner_fderivAdj_left, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj :
      fderiv ℝ (fun y ↦ g y j) x =
        (PiLp.proj 2 (fun _ : Fin p ↦ ℝ) j).comp (fderiv ℝ g x) :=
    (hasFDerivWithinAt_univ.mp
      (hasFDerivWithinAt_euclidean.mp hg.hasFDerivAt.hasFDerivWithinAt j)).fderiv
  rw [inner_smul_left, inner_gradient_left, hj, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  simp [RCLike.inner_apply, mul_comm]

/-! ### Feasible set and weak efficiency characterizations -/

/-- The feasible set `{x ∈ EuclideanSpace ℝ (Fin n) | g x ∈ -(Θ : Set Y)}` of a cone-constrained
vector optimization problem. -/
def ccvpFeasibleSet {n : ℕ} {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | g x ∈ -(Θ : Set Y)}

/-- Definitional equality for `Optimization.ccvpFeasibleSet`. -/
theorem ccvpFeasibleSet_def {n : ℕ} {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y) :
    ccvpFeasibleSet g Θ = {x | g x ∈ -(Θ : Set Y)} := rfl

@[simp, grind =]
theorem mem_ccvpFeasibleSet_iff {n : ℕ} {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [Module ℝ Y] {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ccvpFeasibleSet g Θ ↔ -g x ∈ Θ :=
  Set.mem_neg

/-- Negative-cone membership characterization of `Optimization.ccvpFeasibleSet`. -/
theorem mem_ccvpFeasibleSet_iff_neg {n : ℕ} {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [Module ℝ Y] {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ccvpFeasibleSet g Θ ↔ g x ∈ -(Θ : Set Y) := Iff.rfl

/-- Every dual-cone multiplier `μ ∈ Θ.strongDual` evaluates nonpositively on `g x` for feasible
`x ∈ ccvpFeasibleSet g Θ`. -/
theorem apply_nonpos_of_mem_ccvpFeasibleSet {n : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {x : EuclideanSpace ℝ (Fin n)} {μ : StrongDual ℝ Y}
    (hx : x ∈ ccvpFeasibleSet g Θ) (hμ : μ ∈ Θ.strongDual) : μ (g x) ≤ 0 := by
  have h0 : 0 ≤ μ (-g x) := hμ (mem_ccvpFeasibleSet_iff.mp hx)
  simpa using h0

/-- The feasible set `ccvpFeasibleSet g Θ` is closed whenever `g` is continuous. -/
theorem isClosed_ccvpFeasibleSet {n : ℕ} {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [ContinuousNeg Y] [Module ℝ Y] {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    (hg : Continuous g) :
    IsClosed (ccvpFeasibleSet g Θ) := by
  have heq : ccvpFeasibleSet g Θ = (fun x ↦ -g x) ⁻¹' (Θ : Set Y) := by
    ext x
    simp
  rw [heq]
  exact Θ.isClosed.preimage hg.neg

/-- Characterization of global weak Pareto efficiency on `ccvpFeasibleSet g Θ`. -/
theorem isWeaklyEfficient_ccvp_iff {n m : ℕ} {Y : Type*}
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)} :
    Multiobjective.IsWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar ↔
      xBar ∈ ccvpFeasibleSet g Θ ∧
        ∀ x ∈ ccvpFeasibleSet g Θ, ¬ ∀ i, f x i < f xBar i := by
  simp only [Multiobjective.isWeaklyEfficient_iff, Multiobjective.stronglyDominates_iff]

/-- Coordinatewise non-strict characterization of global weak Pareto efficiency on
`ccvpFeasibleSet g Θ`. -/
theorem isWeaklyEfficient_ccvp_iff_exists_le {n m : ℕ} {Y : Type*}
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)} :
    Multiobjective.IsWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar ↔
      xBar ∈ ccvpFeasibleSet g Θ ∧
        ∀ x ∈ ccvpFeasibleSet g Θ, ∃ i, f xBar i ≤ f x i := by
  simp only [Multiobjective.isWeaklyEfficient_iff_exists_le]

/-- Neighborhood characterization of local weak Pareto efficiency on `ccvpFeasibleSet g Θ`. -/
theorem isLocallyWeaklyEfficient_ccvp_iff {n m : ℕ} {Y : Type*}
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)} :
    Multiobjective.IsLocallyWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar ↔
      xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ U ∈ 𝓝 xBar, ∀ x ∈ ccvpFeasibleSet g Θ ∩ U, ¬ ∀ i, f x i < f xBar i := by
  simp only [Multiobjective.isLocallyWeaklyEfficient_iff, Multiobjective.isWeaklyEfficient_iff,
    Multiobjective.stronglyDominates_iff]
  refine and_congr_right fun hxBar ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hU, _, hdom⟩
    exact ⟨U, hU, hdom⟩
  · rintro ⟨U, hU, hdom⟩
    exact ⟨U, hU, ⟨hxBar, mem_of_mem_nhds hU⟩, hdom⟩

/-- Closed-ball characterization of local weak Pareto efficiency on `ccvpFeasibleSet g Θ`. -/
theorem isLocallyWeaklyEfficient_ccvp_iff_exists_closedBall {n m : ℕ} {Y : Type*}
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)} :
    Multiobjective.IsLocallyWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar ↔
      xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ δ > 0, ∀ x ∈ ccvpFeasibleSet g Θ ∩ Metric.closedBall xBar δ,
          ¬ ∀ i, f x i < f xBar i := by
  rw [Multiobjective.isLocallyWeaklyEfficient_iff_exists_ball_pos]
  refine and_congr_right fun hxBar ↦ ⟨?_, ?_⟩
  · rintro ⟨r, hr, hW⟩
    refine ⟨r / 2, half_pos hr, fun x ⟨hxF, hxB⟩ ↦ ?_⟩
    have hball : x ∈ Metric.ball xBar r := Metric.closedBall_subset_ball (half_lt_self hr) hxB
    exact (Multiobjective.isWeaklyEfficient_iff.mp hW).2 x ⟨hxF, hball⟩
  · rintro ⟨δ, hδ, hclosed⟩
    refine ⟨δ, hδ, Multiobjective.isWeaklyEfficient_iff.mpr
      ⟨⟨hxBar, Metric.mem_ball_self hδ⟩, fun x ⟨hxF, hxB⟩ ↦ ?_⟩⟩
    exact hclosed x ⟨hxF, Metric.ball_subset_closedBall hxB⟩

/-- Closed-ball coordinatewise non-strict characterization of local weak Pareto efficiency on
`ccvpFeasibleSet g Θ`. -/
theorem isLocallyWeaklyEfficient_ccvp_iff_exists_closedBall_le {n m : ℕ} {Y : Type*}
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)} :
    Multiobjective.IsLocallyWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar ↔
      xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ δ > 0, ∀ x ∈ ccvpFeasibleSet g Θ ∩ Metric.closedBall xBar δ,
          ∃ i, f xBar i ≤ f x i := by
  rw [isLocallyWeaklyEfficient_ccvp_iff_exists_closedBall]
  simp only [not_forall, not_lt]

/-! ### KKT, AKKT, convexity, strict CQs, and BAKKT -/

/-- A feasible point `xBar` satisfies the Karush–Kuhn–Tucker (KKT) condition for `(f, g, Θ)` if
there exist `lam : Fin m → ℝ` with nonnegative coordinates summing to `1` and `μ ∈ Θ.strongDual`
satisfying KKT stationarity and complementarity `μ (g xBar) = 0`. -/
def SatisfiesKKT {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ ccvpFeasibleSet g Θ ∧
    ∃ (lam : Fin m → ℝ) (μ : StrongDual ℝ Y),
      (∀ i, 0 ≤ lam i) ∧ μ ∈ Θ.strongDual ∧ (∑ i, lam i = 1) ∧
        fderivAdj g xBar μ + ∑ i, lam i • gradient (fun x ↦ f x i) xBar = 0 ∧
        μ (g xBar) = 0

/-- Definitional unfolding of `Optimization.SatisfiesKKT`. -/
theorem satisfiesKKT_def {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) (xBar : EuclideanSpace ℝ (Fin n)) :
    SatisfiesKKT f g Θ xBar =
      (xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ (lam : Fin m → ℝ) (μ : StrongDual ℝ Y),
          (∀ i, 0 ≤ lam i) ∧ μ ∈ Θ.strongDual ∧ (∑ i, lam i = 1) ∧
            fderivAdj g xBar μ + ∑ i, lam i • gradient (fun x ↦ f x i) xBar = 0 ∧
            μ (g xBar) = 0) := rfl

@[simp, grind =]
theorem satisfiesKKT_iff {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)} :
    SatisfiesKKT f g Θ xBar ↔
      xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ (lam : Fin m → ℝ) (μ : StrongDual ℝ Y),
          (∀ i, 0 ≤ lam i) ∧ μ ∈ Θ.strongDual ∧ (∑ i, lam i = 1) ∧
            fderivAdj g xBar μ + ∑ i, lam i • gradient (fun x ↦ f x i) xBar = 0 ∧
            μ (g xBar) = 0 := Iff.rfl

/-- Feasibility projection for `Optimization.SatisfiesKKT`. -/
theorem SatisfiesKKT.mem_feasible {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : SatisfiesKKT f g Θ xBar) : xBar ∈ ccvpFeasibleSet g Θ := h.1

/-- Equivalence between gradient-space and dual-functional KKT stationarity equations. -/
theorem fderivAdj_add_sum_smul_gradient_eq_zero_iff {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {μ : StrongDual ℝ Y} :
    fderivAdj g x μ + ∑ i, lam i • gradient (fun y ↦ f y i) x = 0 ↔
      μ.comp (fderiv ℝ g x) + ∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x = 0 := by
  have hinj := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [← hinj.eq_iff, map_add, map_sum, map_zero, toDual_fderivAdj]
  simp only [map_smul, toDual_gradient]

/-- Dual-functional characterization of `Optimization.SatisfiesKKT`. -/
theorem satisfiesKKT_iff_fderiv {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)} :
    SatisfiesKKT f g Θ xBar ↔
      xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ (lam : Fin m → ℝ) (μ : StrongDual ℝ Y),
          (∀ i, 0 ≤ lam i) ∧ μ ∈ Θ.strongDual ∧ (∑ i, lam i = 1) ∧
            μ.comp (fderiv ℝ g xBar) + ∑ i, lam i • fderiv ℝ (fun x ↦ f x i) xBar = 0 ∧
            μ (g xBar) = 0 := by
  simp only [satisfiesKKT_iff, fderivAdj_add_sum_smul_gradient_eq_zero_iff]

/-- A feasible point `xBar` satisfies the approximate Karush–Kuhn–Tucker (AKKT) condition for
`(f, g, Θ)` if there exist nonnegative weights `lam` summing to `1` and sequences
`xSeq : ℕ → EuclideanSpace ℝ (Fin n)` and `μSeq : ℕ → StrongDual ℝ Y` in `Θ.strongDual`
satisfying `(A0)`–`(A2)`. -/
def SatisfiesAKKT {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ ccvpFeasibleSet g Θ ∧
    ∃ (lam : Fin m → ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (μSeq : ℕ → StrongDual ℝ Y),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ k, μSeq k ∈ Θ.strongDual) ∧
        Tendsto xSeq atTop (𝓝 xBar) ∧
        Tendsto (fun k ↦ fderivAdj g (xSeq k) (μSeq k) +
          ∑ i, lam i • gradient (fun x ↦ f x i) xBar) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ μSeq k (g (xSeq k))) atTop (𝓝 0)

/-- Definitional unfolding of `Optimization.SatisfiesAKKT`. -/
theorem satisfiesAKKT_def {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) (xBar : EuclideanSpace ℝ (Fin n)) :
    SatisfiesAKKT f g Θ xBar =
      (xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ (lam : Fin m → ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (μSeq : ℕ → StrongDual ℝ Y),
          (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ k, μSeq k ∈ Θ.strongDual) ∧
            Tendsto xSeq atTop (𝓝 xBar) ∧
            Tendsto (fun k ↦ fderivAdj g (xSeq k) (μSeq k) +
              ∑ i, lam i • gradient (fun x ↦ f x i) xBar) atTop (𝓝 0) ∧
            Tendsto (fun k ↦ μSeq k (g (xSeq k))) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem satisfiesAKKT_iff {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)} :
    SatisfiesAKKT f g Θ xBar ↔
      xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ (lam : Fin m → ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (μSeq : ℕ → StrongDual ℝ Y),
          (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ k, μSeq k ∈ Θ.strongDual) ∧
            Tendsto xSeq atTop (𝓝 xBar) ∧
            Tendsto (fun k ↦ fderivAdj g (xSeq k) (μSeq k) +
              ∑ i, lam i • gradient (fun x ↦ f x i) xBar) atTop (𝓝 0) ∧
            Tendsto (fun k ↦ μSeq k (g (xSeq k))) atTop (𝓝 0) := Iff.rfl

/-- Feasibility projection for `Optimization.SatisfiesAKKT`. -/
theorem SatisfiesAKKT.mem_feasible {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : SatisfiesAKKT f g Θ xBar) : xBar ∈ ccvpFeasibleSet g Θ := h.1

/-- `xSeq` is an AKKT sequence at feasible point `xBar` for `(f, g, Θ)` if there exist
nonnegative weights `lam` summing to `1` and dual multipliers `μSeq` in `Θ.strongDual`
witnessing `(A0)`–`(A2)` for `xSeq`. -/
def IsAKKTSeq {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) (xBar : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ ccvpFeasibleSet g Θ ∧
    ∃ (lam : Fin m → ℝ) (μSeq : ℕ → StrongDual ℝ Y),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ k, μSeq k ∈ Θ.strongDual) ∧
        Tendsto xSeq atTop (𝓝 xBar) ∧
        Tendsto (fun k ↦ fderivAdj g (xSeq k) (μSeq k) +
          ∑ i, lam i • gradient (fun x ↦ f x i) xBar) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ μSeq k (g (xSeq k))) atTop (𝓝 0)

/-- Definitional unfolding of `Optimization.IsAKKTSeq`. -/
theorem isAKKTSeq_def {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) (xBar : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsAKKTSeq f g Θ xBar xSeq =
      (xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ (lam : Fin m → ℝ) (μSeq : ℕ → StrongDual ℝ Y),
          (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ k, μSeq k ∈ Θ.strongDual) ∧
            Tendsto xSeq atTop (𝓝 xBar) ∧
            Tendsto (fun k ↦ fderivAdj g (xSeq k) (μSeq k) +
              ∑ i, lam i • gradient (fun x ↦ f x i) xBar) atTop (𝓝 0) ∧
            Tendsto (fun k ↦ μSeq k (g (xSeq k))) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isAKKTSeq_iff {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsAKKTSeq f g Θ xBar xSeq ↔
      xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ (lam : Fin m → ℝ) (μSeq : ℕ → StrongDual ℝ Y),
          (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ k, μSeq k ∈ Θ.strongDual) ∧
            Tendsto xSeq atTop (𝓝 xBar) ∧
            Tendsto (fun k ↦ fderivAdj g (xSeq k) (μSeq k) +
              ∑ i, lam i • gradient (fun x ↦ f x i) xBar) atTop (𝓝 0) ∧
            Tendsto (fun k ↦ μSeq k (g (xSeq k))) atTop (𝓝 0) := Iff.rfl

/-- Feasibility projection for `Optimization.IsAKKTSeq`. -/
theorem IsAKKTSeq.mem_feasible {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (h : IsAKKTSeq f g Θ xBar xSeq) : xBar ∈ ccvpFeasibleSet g Θ := h.1

/-- `SatisfiesAKKT` holds at `xBar` if and only if there exists an AKKT sequence at `xBar`. -/
theorem satisfiesAKKT_iff_exists_isAKKTSeq {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)} :
    SatisfiesAKKT f g Θ xBar ↔ ∃ xSeq, IsAKKTSeq f g Θ xBar xSeq := by
  constructor
  · rintro ⟨hxBar, lam, xSeq, μSeq, h⟩
    exact ⟨xSeq, hxBar, lam, μSeq, h⟩
  · rintro ⟨xSeq, hxBar, lam, μSeq, h⟩
    exact ⟨hxBar, lam, xSeq, μSeq, h⟩

/-- Every AKKT sequence at `xBar` witnesses `SatisfiesAKKT f g Θ xBar`. -/
theorem IsAKKTSeq.satisfiesAKKT {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (h : IsAKKTSeq f g Θ xBar xSeq) : SatisfiesAKKT f g Θ xBar :=
  satisfiesAKKT_iff_exists_isAKKTSeq.mpr ⟨xSeq, h⟩

/-- Every KKT point satisfies the AKKT condition via constant sequences. -/
theorem SatisfiesKKT.satisfiesAKKT {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : SatisfiesKKT f g Θ xBar) : SatisfiesAKKT f g Θ xBar := by
  obtain ⟨hxBar, lam, μ, hlam, hμ, hsum, hstat, hcomp⟩ := satisfiesKKT_iff.mp h
  refine satisfiesAKKT_iff.mpr ⟨hxBar, lam, (fun _ ↦ xBar), (fun _ ↦ μ), hlam, hsum,
    (fun _ ↦ hμ), tendsto_const_nhds, ?_, ?_⟩
  · simp [hstat]
  · simp [hcomp]

/-! ### Convexity of cone-constrained problems -/

/-- A mapping `g : EuclideanSpace ℝ (Fin n) → Y` is `Θ`-convex if
`g (t • x + (1 - t) • y) - t • g x - (1 - t) • g y ∈ -(Θ : Set Y)` for all `x, y` and
`t ∈ [0, 1]`. -/
def IsConeConvex {n : ℕ} {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    (Θ : ProperCone ℝ Y) (g : EuclideanSpace ℝ (Fin n) → Y) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Icc (0 : ℝ) 1,
    g (t • x + (1 - t) • y) - t • g x - (1 - t) • g y ∈ -(Θ : Set Y)

/-- Definitional unfolding of `Optimization.IsConeConvex`. -/
theorem isConeConvex_def {n : ℕ} {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    (Θ : ProperCone ℝ Y) (g : EuclideanSpace ℝ (Fin n) → Y) :
    IsConeConvex Θ g =
      (∀ x y : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g (t • x + (1 - t) • y) - t • g x - (1 - t) • g y ∈ -(Θ : Set Y)) := rfl

@[simp, grind =]
theorem isConeConvex_iff {n : ℕ} {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {Θ : ProperCone ℝ Y} {g : EuclideanSpace ℝ (Fin n) → Y} :
    IsConeConvex Θ g ↔
      ∀ x y : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g (t • x + (1 - t) • y) - t • g x - (1 - t) • g y ∈ -(Θ : Set Y) := Iff.rfl

/-- If `g` is `Θ`-convex, then `ccvpFeasibleSet g Θ` is convex. -/
theorem IsConeConvex.convex_ccvpFeasibleSet {n : ℕ} {Y : Type*}
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {Θ : ProperCone ℝ Y} {g : EuclideanSpace ℝ (Fin n) → Y}
    (hg : IsConeConvex Θ g) : Convex ℝ (ccvpFeasibleSet g Θ) := by
  refine convex_iff_add_mem.mpr fun x hx y hy a b ha hb hab ↦ ?_
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hcone : -(g (a • x + (1 - a) • y) - a • g x - (1 - a) • g y) ∈ Θ :=
    Set.mem_neg.mp (hg x y a ha_mem)
  have hx_mem : -g x ∈ Θ := mem_ccvpFeasibleSet_iff.mp hx
  have hy_mem : -g y ∈ Θ := mem_ccvpFeasibleSet_iff.mp hy
  have hsum :
      -(g (a • x + (1 - a) • y) - a • g x - (1 - a) • g y) +
        (a • (-g x) + (1 - a) • (-g y)) ∈ Θ :=
    Θ.add_mem hcone (Θ.add_mem (Θ.smul_mem hx_mem ha) (Θ.smul_mem hy_mem hb))
  have hid :
      -(g (a • x + (1 - a) • y) - a • g x - (1 - a) • g y) +
        (a • (-g x) + (1 - a) • (-g y)) = -g (a • x + (1 - a) • y) := by
    simp only [smul_neg]
    abel
  rw [hid] at hsum
  exact mem_ccvpFeasibleSet_iff.mpr hsum

/-- If `g` is `Θ`-convex and `μ ∈ Θ.strongDual`, then `x ↦ μ (g x)` is convex on `Set.univ`. -/
theorem IsConeConvex.convexOn_comp_strongDual {n : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Θ : ProperCone ℝ Y} {g : EuclideanSpace ℝ (Fin n) → Y}
    (hg : IsConeConvex Θ g) {μ : StrongDual ℝ Y} (hμ : μ ∈ Θ.strongDual) :
    ConvexOn ℝ Set.univ (fun x ↦ μ (g x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hcone : -(g (a • x + (1 - a) • y) - a • g x - (1 - a) • g y) ∈ Θ :=
    Set.mem_neg.mp (hg x y a ha_mem)
  have hnonneg : 0 ≤ μ (-(g (a • x + (1 - a) • y) - a • g x - (1 - a) • g y)) := hμ hcone
  simp only [map_neg, map_sub, map_smul, smul_eq_mul] at hnonneg ⊢
  linarith

/-- A cone-constrained vector optimization problem `(f, g, Θ)` is convex if each objective
component `f · i` is convex on `Set.univ` and `g` is `Θ`-convex. -/
def IsConvexCCVP {n m : ℕ} {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) : Prop :=
  (∀ i, ConvexOn ℝ Set.univ (fun x ↦ f x i)) ∧ IsConeConvex Θ g

/-- Definitional unfolding of `Optimization.IsConvexCCVP`. -/
theorem isConvexCCVP_def {n m : ℕ} {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) :
    IsConvexCCVP f g Θ =
      ((∀ i, ConvexOn ℝ Set.univ (fun x ↦ f x i)) ∧ IsConeConvex Θ g) := rfl

@[simp, grind =]
theorem isConvexCCVP_iff {n m : ℕ} {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} :
    IsConvexCCVP f g Θ ↔
      (∀ i, ConvexOn ℝ Set.univ (fun x ↦ f x i)) ∧ IsConeConvex Θ g := Iff.rfl

/-- Objective-convexity projection for `Optimization.IsConvexCCVP`. -/
theorem IsConvexCCVP.convexOn_obj {n m : ℕ} {Y : Type*}
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} (h : IsConvexCCVP f g Θ) (i : Fin m) :
    ConvexOn ℝ Set.univ (fun x ↦ f x i) := h.1 i

/-- Constraint-convexity projection for `Optimization.IsConvexCCVP`. -/
theorem IsConvexCCVP.isConeConvex {n m : ℕ} {Y : Type*}
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} (h : IsConvexCCVP f g Θ) :
    IsConeConvex Θ g := h.2

/-- A convex CCVP has a convex feasible set. -/
theorem IsConvexCCVP.convex_ccvpFeasibleSet {n m : ℕ} {Y : Type*}
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} (h : IsConvexCCVP f g Θ) :
    Convex ℝ (ccvpFeasibleSet g Θ) := h.2.convex_ccvpFeasibleSet

/-! ### Strict constraint qualifications and BAKKT -/

/-- A property `P` on `EuclideanSpace ℝ (Fin n)` is a strict constraint qualification (SCQ) for
`(f, g, Θ)` if at every feasible point `xBar`, `SatisfiesAKKT f g Θ xBar` and `P xBar` imply
`SatisfiesKKT f g Θ xBar`. -/
def IsStrictCQ {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) (P : EuclideanSpace ℝ (Fin n) → Prop) : Prop :=
  ∀ ⦃xBar : EuclideanSpace ℝ (Fin n)⦄,
    xBar ∈ ccvpFeasibleSet g Θ → SatisfiesAKKT f g Θ xBar → P xBar → SatisfiesKKT f g Θ xBar

/-- Definitional unfolding of `Optimization.IsStrictCQ`. -/
theorem isStrictCQ_def {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) (P : EuclideanSpace ℝ (Fin n) → Prop) :
    IsStrictCQ f g Θ P =
      (∀ ⦃xBar : EuclideanSpace ℝ (Fin n)⦄,
        xBar ∈ ccvpFeasibleSet g Θ → SatisfiesAKKT f g Θ xBar → P xBar →
          SatisfiesKKT f g Θ xBar) := rfl

@[simp, grind =]
theorem isStrictCQ_iff {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {P : EuclideanSpace ℝ (Fin n) → Prop} :
    IsStrictCQ f g Θ P ↔
      ∀ ⦃xBar : EuclideanSpace ℝ (Fin n)⦄,
        xBar ∈ ccvpFeasibleSet g Θ → SatisfiesAKKT f g Θ xBar → P xBar →
          SatisfiesKKT f g Θ xBar := Iff.rfl

/-- A feasible point `xBar` satisfies the bounded approximate Karush–Kuhn–Tucker (BAKKT)
condition for `(f, g, Θ)` if it admits an AKKT witness `(lam, xSeq, μSeq)` whose dual multiplier
sequence `μSeq` is norm-bounded (`Bornology.IsBounded (Set.range μSeq)`). -/
def SatisfiesBAKKT {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ ccvpFeasibleSet g Θ ∧
    ∃ (lam : Fin m → ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (μSeq : ℕ → StrongDual ℝ Y),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ k, μSeq k ∈ Θ.strongDual) ∧
        Tendsto xSeq atTop (𝓝 xBar) ∧
        Tendsto (fun k ↦ fderivAdj g (xSeq k) (μSeq k) +
          ∑ i, lam i • gradient (fun x ↦ f x i) xBar) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ μSeq k (g (xSeq k))) atTop (𝓝 0) ∧
        Bornology.IsBounded (Set.range μSeq)

/-- Definitional unfolding of `Optimization.SatisfiesBAKKT`. -/
theorem satisfiesBAKKT_def {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (g : EuclideanSpace ℝ (Fin n) → Y)
    (Θ : ProperCone ℝ Y) (xBar : EuclideanSpace ℝ (Fin n)) :
    SatisfiesBAKKT f g Θ xBar =
      (xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ (lam : Fin m → ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (μSeq : ℕ → StrongDual ℝ Y),
          (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ k, μSeq k ∈ Θ.strongDual) ∧
            Tendsto xSeq atTop (𝓝 xBar) ∧
            Tendsto (fun k ↦ fderivAdj g (xSeq k) (μSeq k) +
              ∑ i, lam i • gradient (fun x ↦ f x i) xBar) atTop (𝓝 0) ∧
            Tendsto (fun k ↦ μSeq k (g (xSeq k))) atTop (𝓝 0) ∧
            Bornology.IsBounded (Set.range μSeq)) := rfl

@[simp, grind =]
theorem satisfiesBAKKT_iff {n m : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)} :
    SatisfiesBAKKT f g Θ xBar ↔
      xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ (lam : Fin m → ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (μSeq : ℕ → StrongDual ℝ Y),
          (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ k, μSeq k ∈ Θ.strongDual) ∧
            Tendsto xSeq atTop (𝓝 xBar) ∧
            Tendsto (fun k ↦ fderivAdj g (xSeq k) (μSeq k) +
              ∑ i, lam i • gradient (fun x ↦ f x i) xBar) atTop (𝓝 0) ∧
            Tendsto (fun k ↦ μSeq k (g (xSeq k))) atTop (𝓝 0) ∧
            Bornology.IsBounded (Set.range μSeq) := Iff.rfl

/-- Feasibility projection for `Optimization.SatisfiesBAKKT`. -/
theorem SatisfiesBAKKT.mem_feasible {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : SatisfiesBAKKT f g Θ xBar) : xBar ∈ ccvpFeasibleSet g Θ := h.1

/-- Every KKT point satisfies the BAKKT condition via constant sequences. -/
theorem SatisfiesKKT.satisfiesBAKKT {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : SatisfiesKKT f g Θ xBar) : SatisfiesBAKKT f g Θ xBar := by
  obtain ⟨hxBar, lam, μ, hlam, hμ, hsum, hstat, hcomp⟩ := satisfiesKKT_iff.mp h
  refine satisfiesBAKKT_iff.mpr ⟨hxBar, lam, (fun _ ↦ xBar), (fun _ ↦ μ), hlam, hsum,
    (fun _ ↦ hμ), tendsto_const_nhds, ?_, ?_, ?_⟩
  · simp [hstat]
  · simp [hcomp]
  · exact Bornology.isBounded_singleton.subset Set.range_const_subset

/-- Every BAKKT point satisfies the AKKT condition. -/
theorem SatisfiesBAKKT.satisfiesAKKT {n m : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : SatisfiesBAKKT f g Θ xBar) : SatisfiesAKKT f g Θ xBar := by
  obtain ⟨hxBar, lam, xSeq, μSeq, hlam, hsum, hμ, hx, hstat, hcomp, _⟩ :=
    satisfiesBAKKT_iff.mp h
  exact satisfiesAKKT_iff.mpr ⟨hxBar, lam, xSeq, μSeq, hlam, hsum, hμ, hx, hstat, hcomp⟩

end Optimization

end Papers.arxiv_1902_07416

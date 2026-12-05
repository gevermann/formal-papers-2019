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

public import Papers.arxiv_1902_07416.Defs

import PaperLib.Optimization.Multiobjective.ProperEfficiency
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Necessary and Sufficient AKKT Optimality Conditions for Cone-Constrained Vector Optimization

This module formalizes unconditional approximate Karush–Kuhn–Tucker (AKKT) necessary optimality
conditions for local and global weakly Pareto-efficient solutions of smooth cone-constrained vector
optimization problems (CCVPs), an explicit planar example of a weakly efficient point satisfying the
AKKT condition while failing the classical KKT condition, and the equivalence between global weak
efficiency and the AKKT condition for convex CCVPs.

## Main declarations

- **Max-scalarization and unconditional AKKT necessity**:
  `Optimization.isMinOn_sup'_sub_of_isLocallyWeaklyEfficient`,
  `Optimization.isLocalMinOn_sup'_sub_of_isLocallyWeaklyEfficient`,
  `Optimization.satisfiesAKKT_of_isLocallyWeaklyEfficient`,
  `Optimization.satisfiesAKKT_of_isWeaklyEfficient`.
- **Planar non-KKT weakly efficient witness satisfying AKKT**:
  `Optimization.example34Obj`, `Optimization.example34Con`, `Optimization.example34Point`,
  `Optimization.example34Seq`, `Optimization.example34DualSeq`,
  `Optimization.contDiff_example34Obj`, `Optimization.contDiff_example34Con`,
  `Optimization.example34Point_mem_ccvpFeasibleSet`,
  `Optimization.isWeaklyEfficient_example34Point`,
  `Optimization.isLocallyWeaklyEfficient_example34Point`,
  `Optimization.not_satisfiesKKT_example34Point`,
  `Optimization.isAKKTSeq_example34Seq`, `Optimization.satisfiesAKKT_example34Point`.
- **Convex AKKT sufficiency, equivalence, and intended-domain witness**:
  `Optimization.satisfiesAKKT_imp_isWeaklyEfficient_of_isConvexCCVP`,
  `Optimization.isWeaklyEfficient_iff_satisfiesAKKT_of_isConvexCCVP`,
  `Optimization.isLocallyWeaklyEfficient_iff_satisfiesAKKT_of_isConvexCCVP`,
  `Optimization.exists_convexCCVP_weaklyEfficient_akkt_fin2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1902.07416v1`, Section 3,
`\label{Section3}`, lines 190–316):
- Lines 194–200: Chebyshev-type max scalarization `ψ(x) = max_i (f_i(x) - f_i(x̄))` on
  `ℱ ∩ B(x̄, δ)` (`Optimization.isMinOn_sup'_sub_of_isLocallyWeaklyEfficient`,
  `Optimization.isLocalMinOn_sup'_sub_of_isLocallyWeaklyEfficient`).
- Lines 191–211 (`\label{AKKT-Theorem}`, Theorem 3.3): unconditional AKKT necessity for local and
  global weak efficient solutions without constraint qualifications
  (`Optimization.satisfiesAKKT_of_isLocallyWeaklyEfficient`,
  `Optimization.satisfiesAKKT_of_isWeaklyEfficient`).
- Lines 213–267 (`\label{A1-A2}`, Example 3.4): explicit bi-objective problem in `ℝ²` with
  constraint cone `ℝ³_+` whose globally weakly efficient point `(1, 0)` fails KKT yet admits an
  explicit AKKT sequence (`Optimization.example34Obj`, `Optimization.example34Con`,
  `Optimization.example34Point`, `Optimization.example34Seq`, `Optimization.example34DualSeq`,
  `Optimization.isWeaklyEfficient_example34Point`, `Optimization.not_satisfiesKKT_example34Point`,
  `Optimization.isAKKTSeq_example34Seq`, `Optimization.satisfiesAKKT_example34Point`).
- Lines 275–315 (`\label{Sufficient-AKKT-Theorem}`, `\label{not-efficient}`, `\label{fi-convex}`,
  `\label{mk-g-convex}`, `\label{sum-k}`, `\label{sum-ge}`, Theorem 3.5): convex sufficiency and
  equivalence between weak efficiency and the AKKT condition
  (`Optimization.satisfiesAKKT_imp_isWeaklyEfficient_of_isConvexCCVP`,
  `Optimization.isWeaklyEfficient_iff_satisfiesAKKT_of_isConvexCCVP`,
  `Optimization.isLocallyWeaklyEfficient_iff_satisfiesAKKT_of_isConvexCCVP`,
  `Optimization.exists_convexCCVP_weaklyEfficient_akkt_fin2`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_1902_07416

namespace Optimization

/-! ### Max-scalarization and unconditional AKKT necessity -/

/-- If `xBar` is a locally weakly Pareto-efficient solution of `(f, g, Θ)` with `[NeZero m]`, then
there exists `δ > 0` such that `xBar` minimizes `x ↦ max_i (f x i - f xBar i)` on
`ccvpFeasibleSet g Θ ∩ Metric.closedBall xBar δ`. -/
theorem isMinOn_sup'_sub_of_isLocallyWeaklyEfficient {n m : ℕ} [NeZero m] {Y : Type*}
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar) :
    ∃ δ > 0, IsMinOn
      (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f x i - f xBar i))
      (ccvpFeasibleSet g Θ ∩ Metric.closedBall xBar δ) xBar := by
  obtain ⟨_, δ, hδ, hle⟩ := isLocallyWeaklyEfficient_ccvp_iff_exists_closedBall_le.mp hEff
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hle x hx
  change Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f xBar j - f xBar j) ≤
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f x j - f xBar j)
  rw [show Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ f xBar j - f xBar j) = 0 by simp]
  exact (sub_nonneg.mpr hi).trans (Finset.le_sup' (fun j ↦ f x j - f xBar j) (Finset.mem_univ i))

/-- If `xBar` is a locally weakly Pareto-efficient solution of `(f, g, Θ)` with `[NeZero m]`, then
`xBar` is a local minimizer of `x ↦ max_i (f x i - f xBar i)` on `ccvpFeasibleSet g Θ`. -/
theorem isLocalMinOn_sup'_sub_of_isLocallyWeaklyEfficient {n m : ℕ} [NeZero m] {Y : Type*}
    [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar) :
    IsLocalMinOn
      (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f x i - f xBar i))
      (ccvpFeasibleSet g Θ) xBar := by
  obtain ⟨δ, hδ, hMin⟩ := isMinOn_sup'_sub_of_isLocallyWeaklyEfficient hEff
  exact Filter.Eventually.mono
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds xBar hδ)))
    fun _ hx ↦ hMin hx

private def conePenDist {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Θ : ProperCone ℝ Y) (y : Y) : ℝ :=
  Metric.infDist y (-(Θ : Set Y))

private lemma continuous_conePenDist {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Θ : ProperCone ℝ Y) : Continuous (conePenDist Θ) :=
  Metric.continuous_infDist_pt (s := -(Θ : Set Y))

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {φ : ι → X → ℝ} (hφ : ∀ i ∈ s, Continuous (φ i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ φ i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hφ a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [show (fun x ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ φ i x)) =
        fun x ↦ max (φ a x) (t.sup' hne (fun i ↦ φ i x)) from
      funext fun x ↦ Finset.sup'_cons hne (fun i ↦ φ i x)]
    exact (hφ a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi))

private lemma convexOn_conePenDist {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (Θ : ProperCone ℝ Y) :
    ConvexOn ℝ Set.univ (conePenDist Θ) := by
  let C : Set Y := -(Θ : Set Y)
  have hne : C.Nonempty := ⟨0, Set.mem_neg.mpr (by simp)⟩
  have hconvC : Convex ℝ C := fun x hx y hy a b ha hb _ ↦ by
    rw [Set.mem_neg] at hx hy ⊢
    rw [show -(a • x + b • y) = a • (-x) + b • (-y) by rw [neg_add, ← smul_neg, ← smul_neg]]
    exact Θ.add_mem (Θ.smul_mem hx ha) (Θ.smul_mem hy hb)
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp [conePenDist]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp [conePenDist]
  have hbound : ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      conePenDist Θ (a • y₁ + b • y₂) ≤ a * dist y₁ c₁ + b * dist y₂ c₂ := fun c₁ hc₁ c₂ hc₂ ↦
    calc conePenDist Θ (a • y₁ + b • y₂)
      _ ≤ dist (a • y₁ + b • y₂) (a • c₁ + b • c₂) :=
          Metric.infDist_le_dist_of_mem (hconvC hc₁ hc₂ ha hb hab)
      _ = ‖a • (y₁ - c₁) + b • (y₂ - c₂)‖ := by
          rw [dist_eq_norm]; congr 1; rw [smul_sub, smul_sub]; abel
      _ ≤ ‖a • (y₁ - c₁)‖ + ‖b • (y₂ - c₂)‖ := norm_add_le _ _
      _ = a * dist y₁ c₁ + b * dist y₂ c₂ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            dist_eq_norm, dist_eq_norm]
  have hstep1 : ∀ c₂ ∈ C,
      conePenDist Θ (a • y₁ + b • y₂) - b * dist y₂ c₂ ≤ a * conePenDist Θ y₁ := fun c₂ hc₂ ↦ by
    have hdiv : (conePenDist Θ (a • y₁ + b • y₂) - b * dist y₂ c₂) / a ≤ conePenDist Θ y₁ :=
      (Metric.le_infDist hne).mpr fun c₁ hc₁ ↦ by
        rw [div_le_iff₀ ha_pos]; linarith [hbound c₁ hc₁ c₂ hc₂]
    linarith [(div_le_iff₀ ha_pos).mp hdiv]
  have hstep2 : (conePenDist Θ (a • y₁ + b • y₂) - a * conePenDist Θ y₁) / b ≤ conePenDist Θ y₂ :=
    (Metric.le_infDist hne).mpr fun c₂ hc₂ ↦ by
      rw [div_le_iff₀ hb_pos]; linarith [hstep1 c₂ hc₂]
  have hmul := (div_le_iff₀ hb_pos).mp hstep2
  simp only [smul_eq_mul]; linarith

private lemma subgradient_conePenDist {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {Θ : ProperCone ℝ Y}
    {ν : StrongDual ℝ Y} {y : Y}
    (hsub : ∀ z : Y, ν (z - y) ≤ conePenDist Θ z - conePenDist Θ y) :
    ν ∈ Θ.strongDual ∧ ν y = conePenDist Θ y := by
  let C : Set Y := -(Θ : Set Y)
  have h0C : (0 : Y) ∈ C := Set.mem_neg.mpr (by simp)
  have hdual : ν ∈ Θ.strongDual := by
    rw [ProperCone.mem_strongDual]; intro θ hθ
    by_contra hneg; push Not at hneg
    let t : ℝ := (|conePenDist Θ y - ν y| + 1) / (-ν θ)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have hzC : -(t • θ) ∈ C := Set.mem_neg.mpr (by simpa using Θ.smul_mem hθ ht_pos.le)
    have hle := hsub (-(t • θ))
    have hdz : conePenDist Θ (-(t • θ)) = 0 := Metric.infDist_zero_of_mem hzC
    rw [hdz, zero_sub, sub_eq_add_neg, map_add, map_neg, map_smul, smul_eq_mul, map_neg,
      show -(t * ν θ) = |conePenDist Θ y - ν y| + 1 by dsimp [t]; field_simp [hneg.ne]] at hle
    linarith [neg_le_abs (conePenDist Θ y - ν y)]
  refine ⟨hdual, le_antisymm ((Metric.le_infDist ⟨0, h0C⟩).mpr fun c hc ↦ ?_) ?_⟩
  · have hνnc : 0 ≤ ν (-c) := ProperCone.mem_strongDual.mp hdual (Set.mem_neg.mp hc)
    rw [map_neg] at hνnc
    have h1 : ν y ≤ ν (y - c) := by rw [map_sub]; linarith
    have h2 : ν (y - c) ≤ conePenDist Θ (y + (y - c)) - conePenDist Θ y := by
      simpa using hsub (y + (y - c))
    have hlip := Metric.infDist_le_infDist_add_dist (x := y + (y - c)) (y := y) (s := C)
    rw [show dist (y + (y - c)) y = dist y c by
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left]] at hlip
    change conePenDist Θ (y + (y - c)) ≤ conePenDist Θ y + dist y c at hlip
    linarith
  · have h0 := hsub 0
    have hd0 : conePenDist Θ 0 = 0 := Metric.infDist_zero_of_mem h0C
    rw [hd0, zero_sub, zero_sub, map_neg] at h0; linarith

section NecessityHelpers

variable {n m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma tendsto_active_sup_slope [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {xBar z v : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) :
    ∃ (Ik : Finset (Fin m)) (hIk : Ik.Nonempty),
      (∀ i ∈ Ik, f z i - f xBar i =
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f z j - f xBar j)) ∧
      (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f (z + t • v) j - f xBar j) ≤
          Ik.sup' hIk (fun i ↦ f (z + t • v) i - f xBar i)) ∧
      Tendsto (fun t : ℝ ↦ Ik.sup' hIk (fun i ↦ (f (z + t • v) i - f z i) / t))
        (𝓝[>] (0 : ℝ)) (𝓝 (Ik.sup' hIk (fun i ↦ ⟪gradient (fun x ↦ f x i) z, v⟫_ℝ))) := by
  classical
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f x i - f xBar i)
  have hf_i := contDiff_pi.mp hf
  have hψ_cont : Continuous ψ :=
    continuous_finset_sup' Finset.univ_nonempty fun i _ ↦ ((hf_i i).continuous).sub continuous_const
  let Ik : Finset (Fin m) := Finset.univ.filter (fun i ↦ f z i - f xBar i = ψ z)
  have hIk : Ik.Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ f z i - f xBar i)
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.symm⟩⟩
  have hray_cont : Continuous (fun t : ℝ ↦ z + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_act : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ψ (z + t • v) ≤ Ik.sup' hIk (fun i ↦ f (z + t • v) i - f xBar i) := by
    have hev_not : ∀ i : Fin m, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        i ∉ Ik → f (z + t • v) i - f xBar i < ψ (z + t • v) := fun i ↦ by
      by_cases hi : i ∈ Ik
      · exact Filter.Eventually.of_forall fun _ hni ↦ (hni hi).elim
      · have hlt0 : f z i - f xBar i < ψ z :=
          lt_of_le_of_ne (Finset.le_sup' (fun j ↦ f z j - f xBar j) (Finset.mem_univ i))
            fun heq ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        have hopen : IsOpen {t : ℝ | f (z + t • v) i - f xBar i < ψ (z + t • v)} :=
          isOpen_lt ((((hf_i i).continuous).comp hray_cont).sub continuous_const)
            (hψ_cont.comp hray_cont)
        have hmem0 : (0 : ℝ) ∈ {t : ℝ | f (z + t • v) i - f xBar i < ψ (z + t • v)} := by
          change f (z + (0 : ℝ) • v) i - f xBar i < ψ (z + (0 : ℝ) • v); simpa using hlt0
        exact Filter.Eventually.mono (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem0))
          fun _ ht _ ↦ ht
    filter_upwards [Filter.eventually_all.mpr hev_not] with t ht
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ f (z + t • v) i - f xBar i)
    have hjIk : j ∈ Ik := by by_contra hnj; exact (ht j hnj).ne hj.symm
    dsimp only [ψ]; rw [hj]; exact Finset.le_sup' (fun i ↦ f (z + t • v) i - f xBar i) hjIk
  have hray_deriv : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hslope_f : ∀ i ∈ Ik, Tendsto (fun t : ℝ ↦ (f (z + t • v) i - f z i) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient (fun x ↦ f x i) z, v⟫_ℝ) := fun i _ ↦ by
    have hcomp := ((hf_i i).differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hray_deriv (by simp)
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp.tendsto_slope_zero_right.congr fun t ↦ by simp [div_eq_inv_mul]
  have hmap_cont : Continuous (fun w : Fin m → ℝ ↦ Ik.sup' hIk (fun i ↦ w i)) :=
    continuous_finset_sup' hIk fun i _ ↦ continuous_apply i
  have hpi : Tendsto (fun t : ℝ ↦ fun i : Fin m ↦
      if i ∈ Ik then (f (z + t • v) i - f z i) / t else 0) (𝓝[>] (0 : ℝ))
      (𝓝 (fun i : Fin m ↦ if i ∈ Ik then ⟪gradient (fun x ↦ f x i) z, v⟫_ℝ else 0)) :=
    tendsto_pi_nhds.mpr fun i ↦ by
      by_cases hi : i ∈ Ik
      · simpa [hi] using hslope_f i hi
      · simp [hi]
  have hcomp := (hmap_cont.tendsto _).comp hpi
  rw [Function.comp_def,
    show (fun t : ℝ ↦ Ik.sup' hIk (fun i ↦
        if i ∈ Ik then (f (z + t • v) i - f z i) / t else 0)) =
        fun t : ℝ ↦ Ik.sup' hIk (fun i ↦ (f (z + t • v) i - f z i) / t) from
      funext fun _ ↦ Finset.sup'_congr hIk rfl fun _ hi ↦ by simp [hi],
    show Ik.sup' hIk (fun i ↦
        if i ∈ Ik then ⟪gradient (fun x ↦ f x i) z, v⟫_ℝ else 0) =
        Ik.sup' hIk (fun i ↦ ⟪gradient (fun x ↦ f x i) z, v⟫_ℝ) from
      Finset.sup'_congr hIk rfl fun _ hi ↦ by simp [hi]] at hcomp
  exact ⟨Ik, hIk, fun _ hi ↦ (Finset.mem_filter.mp hi).2, hev_act, hcomp⟩

private lemma directional_bound_at_local_min [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar z : EuclideanSpace ℝ (Fin n)} {δ α : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hα : 0 < α) (hzBall : z ∈ Metric.ball xBar δ)
    (hzMin : IsMinOn (fun x ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f x i - f xBar i) +
        (1 / 2 : ℝ) * ‖x - xBar‖ ^ 2 + α * conePenDist Θ (g x))
      (Metric.closedBall xBar δ) z)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ ⟪gradient (fun x ↦ f x i) z, v⟫_ℝ) +
        ⟪z - xBar, v⟫_ℝ +
        α * (conePenDist Θ (g z + fderiv ℝ g z v) - conePenDist Θ (g z)) := by
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f x i - f xBar i)
  obtain ⟨Ik, hIk, hIk_eq, hev_act, hsup_tend⟩ :=
    tendsto_active_sup_slope (xBar := xBar) (z := z) (v := v) hf
  have hray_cont : Continuous (fun t : ℝ ↦ z + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hray_zero : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have h0 : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝 (0 : ℝ)) (𝓝 z) := by
      simpa using (hray_cont.continuousAt (x := (0 : ℝ))).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hev_ball := hray_zero.eventually (Metric.isOpen_ball.mem_nhds hzBall)
  have hray_deriv : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hg_err : Tendsto (fun t : ℝ ↦ ‖g (z + t • v) - g z - t • fderiv ℝ g z v‖ / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ g (z + t • v)) (fderiv ℝ g z v) 0 :=
      (hg.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hray_deriv (by simp)
    have hnorm0 := (hcomp.tendsto_slope_zero_right.sub_const (fderiv ℝ g z v)).norm
    simp only [zero_add, sub_self, norm_zero] at hnorm0
    refine hnorm0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsmul : t⁻¹ • (g (z + t • v) - g z) - fderiv ℝ g z v =
        t⁻¹ • (g (z + t • v) - g z - t • fderiv ℝ g z v) := by
      symm; rw [smul_sub, inv_smul_smul₀ ht.ne']
    change ‖t⁻¹ • (g (z + t • v) - g (z + (0 : ℝ) • v)) - fderiv ℝ g z v‖ =
      ‖g (z + t • v) - g z - t • fderiv ℝ g z v‖ / t
    rw [zero_smul, add_zero, hsmul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), div_eq_inv_mul]
  have hquad_tend : Tendsto (fun t : ℝ ↦ ⟪z - xBar, v⟫_ℝ + (1 / 2 : ℝ) * t * ‖v‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪z - xBar, v⟫_ℝ) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul ht0).mul tendsto_const_nhds)
  let rhs : ℝ → ℝ := fun t ↦
    Ik.sup' hIk (fun i ↦ (f (z + t • v) i - f z i) / t) +
      (⟪z - xBar, v⟫_ℝ + (1 / 2 : ℝ) * t * ‖v‖ ^ 2) +
      α * ((conePenDist Θ (g z + fderiv ℝ g z v) - conePenDist Θ (g z)) +
        ‖g (z + t • v) - g z - t • fderiv ℝ g z v‖ / t)
  have hrhs_tend : Tendsto rhs (𝓝[>] (0 : ℝ))
      (𝓝 (Ik.sup' hIk (fun i ↦ ⟪gradient (fun x ↦ f x i) z, v⟫_ℝ) +
        ⟪z - xBar, v⟫_ℝ + α * (conePenDist Θ (g z + fderiv ℝ g z v) - conePenDist Θ (g z)))) := by
    simpa [rhs] using (hsup_tend.add hquad_tend).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.add hg_err))
  have hev_nonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ rhs t := by
    filter_upwards [hev_ball, hev_act, Ioo_mem_nhdsGT zero_lt_one] with t htBall htAct ⟨ht0, ht1⟩
    have hΦ_quot := div_nonneg (sub_nonneg.mpr (hzMin (Metric.ball_subset_closedBall htBall)))
      ht0.le
    have hψ_bound : (ψ (z + t • v) - ψ z) / t ≤
        Ik.sup' hIk (fun i ↦ (f (z + t • v) i - f z i) / t) := by
      refine (div_le_div_of_nonneg_right (sub_le_sub_right htAct _) ht0.le).trans ?_
      rw [div_le_iff₀ ht0]
      have h2 : Ik.sup' hIk (fun i ↦ f (z + t • v) i - f xBar i) ≤
          Ik.sup' hIk (fun i ↦ (f (z + t • v) i - f z i) / t) * t + ψ z :=
        Finset.sup'_le hIk _ fun i hi ↦ by
          have hi_eq := hIk_eq i hi
          have hmul_i := mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun j ↦ (f (z + t • v) j - f z j) / t) hi) ht0.le
          rw [div_mul_cancel₀ _ ht0.ne'] at hmul_i; dsimp only [ψ] at hi_eq ⊢; linarith
      linarith
    have hquad_eq : ((1 / 2 : ℝ) * ‖(z + t • v) - xBar‖ ^ 2 -
        (1 / 2 : ℝ) * ‖z - xBar‖ ^ 2) / t =
        ⟪z - xBar, v⟫_ℝ + (1 / 2 : ℝ) * t * ‖v‖ ^ 2 := by
      rw [show (z + t • v) - xBar = (z - xBar) + t • v by abel, norm_add_sq_real,
        inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
      field_simp [ht0.ne']; ring
    have hd_bound : (conePenDist Θ (g (z + t • v)) - conePenDist Θ (g z)) / t ≤
        (conePenDist Θ (g z + fderiv ℝ g z v) - conePenDist Θ (g z)) +
          ‖g (z + t • v) - g z - t • fderiv ℝ g z v‖ / t := by
      have hlip1 : conePenDist Θ (g (z + t • v)) ≤
          conePenDist Θ (g z + t • fderiv ℝ g z v) +
            ‖g (z + t • v) - g z - t • fderiv ℝ g z v‖ := by
        simpa [conePenDist, dist_eq_norm, sub_sub] using Metric.infDist_le_infDist_add_dist
          (x := g (z + t • v)) (y := g z + t • fderiv ℝ g z v) (s := -(Θ : Set Y))
      have hc := (convexOn_conePenDist Θ).2 trivial trivial
        (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t) (x := g z) (y := g z + fderiv ℝ g z v)
      rw [show (1 - t) • g z + t • (g z + fderiv ℝ g z v) = g z + t • fderiv ℝ g z v by
        rw [sub_smul, one_smul, smul_add]; abel] at hc
      simp only [smul_eq_mul] at hc; rw [div_le_iff₀ ht0]
      nlinarith [div_mul_cancel₀ ‖g (z + t • v) - g z - t • fderiv ℝ g z v‖ ht0.ne']
    have hsplit : (ψ (z + t • v) + (1 / 2 : ℝ) * ‖(z + t • v) - xBar‖ ^ 2 +
          α * conePenDist Θ (g (z + t • v)) -
        (ψ z + (1 / 2 : ℝ) * ‖z - xBar‖ ^ 2 + α * conePenDist Θ (g z))) / t =
        (ψ (z + t • v) - ψ z) / t +
          ((1 / 2 : ℝ) * ‖(z + t • v) - xBar‖ ^ 2 - (1 / 2 : ℝ) * ‖z - xBar‖ ^ 2) / t +
          α * ((conePenDist Θ (g (z + t • v)) - conePenDist Θ (g z)) / t) := by ring
    dsimp only [ψ] at hΦ_quot hsplit
    have hα_mul := mul_le_mul_of_nonneg_left hd_bound hα.le
    dsimp [rhs]; linarith
  linarith [ge_of_tendsto hrhs_tend hev_nonneg,
    Finset.sup'_mono (fun i ↦ ⟪gradient (fun x ↦ f x i) z, v⟫_ℝ) (Finset.subset_univ Ik) hIk]

private lemma exists_dual_subgradient_of_sublinear_bound
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {z : EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℝ} (hϕ_zero : ϕ 0 = 0) (hϕ_conv : ConvexOn ℝ Set.univ ϕ)
    (hdir : ∀ v : EuclideanSpace ℝ (Fin n),
      0 ≤ ϕ v + α * (conePenDist Θ (g z + fderiv ℝ g z v) - conePenDist Θ (g z))) :
    ∃ μ : StrongDual ℝ Y, μ ∈ Θ.strongDual ∧ μ (g z) = α * conePenDist Θ (g z) ∧
      ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪fderivAdj g z μ, v⟫_ℝ + ϕ v := by
  let yz : Y := g z
  let Az : EuclideanSpace ℝ (Fin n) →L[ℝ] Y := fderiv ℝ g z
  let U : Set (Y × ℝ) := {p : Y × ℝ | α * (conePenDist Θ (yz + p.1) - conePenDist Θ yz) < p.2}
  let S : Set (Y × ℝ) :=
    {p : Y × ℝ | ∃ v : EuclideanSpace ℝ (Fin n), p.1 = Az v ∧ p.2 ≤ -ϕ v}
  have hU_conv : Convex ℝ U := by
    rintro p₁ hp₁ p₂ hp₂ a b ha hb hab
    change α * (conePenDist Θ (yz + (a • p₁.1 + b • p₂.1)) - conePenDist Θ yz) <
      a * p₁.2 + b * p₂.2
    have hpt : yz + (a • p₁.1 + b • p₂.1) = a • (yz + p₁.1) + b • (yz + p₂.1) := by
      rw [show yz + (a • p₁.1 + b • p₂.1) = (a + b) • yz + (a • p₁.1 + b • p₂.1) by
        rw [hab, one_smul], add_smul, smul_add, smul_add]; abel
    have hdc : conePenDist Θ (yz + (a • p₁.1 + b • p₂.1)) ≤
        a * conePenDist Θ (yz + p₁.1) + b * conePenDist Θ (yz + p₂.1) := by
      rw [hpt]; exact (convexOn_conePenDist Θ).2 trivial trivial ha hb hab
    have hd_eq : conePenDist Θ yz = (a + b) * conePenDist Θ yz := by rw [hab, one_mul]
    have hαdc := mul_le_mul_of_nonneg_left
      (show conePenDist Θ (yz + (a • p₁.1 + b • p₂.1)) - conePenDist Θ yz ≤
        a * (conePenDist Θ (yz + p₁.1) - conePenDist Θ yz) +
          b * (conePenDist Θ (yz + p₂.1) - conePenDist Θ yz) by linarith) hα.le
    have hp₁' : α * (conePenDist Θ (yz + p₁.1) - conePenDist Θ yz) < p₁.2 := hp₁
    have hp₂' : α * (conePenDist Θ (yz + p₂.1) - conePenDist Θ yz) < p₂.2 := hp₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      linarith
    · nlinarith
  have hU_open : IsOpen U := isOpen_lt (continuous_const.mul
    (((continuous_conePenDist Θ).comp (continuous_const.add continuous_fst)).sub
      continuous_const)) continuous_snd
  have hS_conv : Convex ℝ S := by
    rintro p₁ ⟨v₁, hv₁, hr₁⟩ p₂ ⟨v₂, hv₂, hr₂⟩ a b ha hb hab
    refine ⟨a • v₁ + b • v₂, by simp [Prod.fst_add, Prod.smul_fst, hv₁, hv₂], ?_⟩
    have hϕc := hϕ_conv.2 trivial trivial ha hb hab (x := v₁) (y := v₂)
    simp only [smul_eq_mul] at hϕc
    change a * p₁.2 + b * p₂.2 ≤ -ϕ (a • v₁ + b • v₂); nlinarith
  have hDisj : Disjoint U S := Set.disjoint_left.mpr fun p hpU ⟨v, hv, hr⟩ ↦ by
    have hpU' : α * (conePenDist Θ (yz + p.1) - conePenDist Θ yz) < p.2 := hpU
    rw [hv] at hpU'; linarith [hdir v]
  obtain ⟨L, u, hLU, hLS⟩ := geometric_hahn_banach_open hU_conv hU_open hS_conv hDisj
  have hu_nonpos : u ≤ 0 := by simpa using hLS 0 ⟨0, by simp, by simp [hϕ_zero]⟩
  have hL01_neg : L (0, 1) < 0 :=
    (hLU (0, 1) (by change α * (conePenDist Θ (yz + 0) - conePenDist Θ yz) < 1; simp)).trans_le
      hu_nonpos
  have hu_zero : u = 0 := by
    refine le_antisymm hu_nonpos ?_
    by_contra hu_neg; push Not at hu_neg
    let ε : ℝ := u / (2 * L (0, 1))
    have hε_pos : 0 < ε := div_pos_of_neg_of_neg hu_neg (by linarith)
    have hlt := hLU (0, ε)
      (by change α * (conePenDist Θ (yz + 0) - conePenDist Θ yz) < ε; simpa using hε_pos)
    rw [show ((0 : Y), ε) = ε • ((0 : Y), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul,
      show ε * L (0, 1) = u / 2 by dsimp [ε]; field_simp [hL01_neg.ne]] at hlt
    linarith
  let γ : ℝ := -L (0, 1)
  have hγ_pos : 0 < γ := neg_pos.mpr hL01_neg
  let μ : StrongDual ℝ Y := γ⁻¹ • (L.comp (ContinuousLinearMap.inl ℝ Y ℝ))
  have hdecomp : ∀ (w : Y) (r : ℝ), L (w, r) = γ * μ w - r * γ := fun w r ↦ by
    have hμw : γ * μ w = L (w, 0) := by simp [μ, mul_inv_cancel_left₀ hγ_pos.ne']
    rw [show (w, r) = (w, (0 : ℝ)) + r • ((0 : Y), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, hμw]; dsimp [γ]; ring
  have hμ_upper : ∀ w : Y, μ w ≤ α * (conePenDist Θ (yz + w) - conePenDist Θ yz) := fun w ↦ by
    by_contra hgt; push Not at hgt
    let r : ℝ := (μ w + α * (conePenDist Θ (yz + w) - conePenDist Θ yz)) / 2
    have hlt := hLU (w, r)
      (by change α * (conePenDist Θ (yz + w) - conePenDist Θ yz) < r; dsimp [r]; linarith)
    rw [hu_zero, hdecomp w r] at hlt; dsimp [r] at hlt; nlinarith
  let ν : StrongDual ℝ Y := α⁻¹ • μ
  obtain ⟨hν_dual, hν_eq⟩ := subgradient_conePenDist (Θ := Θ) (ν := ν) (y := yz) fun w ↦ by
    have hw := hμ_upper (w - yz); rw [add_sub_cancel] at hw; exact (inv_mul_le_iff₀ hα).mpr hw
  have hμ_eq_smul : μ = α • ν := by ext w; simp [ν, smul_inv_smul₀ hα.ne']
  refine ⟨μ, hμ_eq_smul ▸ Θ.strongDual.smul_mem hν_dual hα.le,
    by rw [hμ_eq_smul, smul_apply, smul_eq_mul, hν_eq], fun v ↦ ?_⟩
  have hle := hLS (Az v, -ϕ v) ⟨v, rfl, le_rfl⟩
  rw [hu_zero, hdecomp (Az v) (-ϕ v)] at hle
  have hsum_nonneg : 0 ≤ μ (Az v) + ϕ v := nonneg_of_mul_nonneg_right (by linarith) hγ_pos
  rwa [← inner_fderivAdj_left] at hsum_nonneg

private lemma exists_penalized_multipliers [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar z : EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α)
    (hdir : ∀ v : EuclideanSpace ℝ (Fin n),
      0 ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ ⟪gradient (fun x ↦ f x i) z, v⟫_ℝ) +
          ⟪z - xBar, v⟫_ℝ +
          α * (conePenDist Θ (g z + fderiv ℝ g z v) - conePenDist Θ (g z))) :
    ∃ (lam : Fin m → ℝ) (μ : StrongDual ℝ Y),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ μ ∈ Θ.strongDual ∧
        μ (g z) = α * conePenDist Θ (g z) ∧
        fderivAdj g z μ + ∑ i, lam i • gradient (fun x ↦ f x i) z + (z - xBar) = 0 := by
  let ϕ : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦
    Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ ⟪gradient (fun x ↦ f x i) z, v⟫_ℝ) + ⟪z - xBar, v⟫_ℝ
  have hϕ_conv : ConvexOn ℝ Set.univ ϕ := by
    refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb _ ↦ ?_⟩
    have hsup : Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ ⟪gradient (fun x ↦ f x i) z, a • v₁ + b • v₂⟫_ℝ) ≤
        a * Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ ⟪gradient (fun x ↦ f x i) z, v₁⟫_ℝ) +
        b * Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ ⟪gradient (fun x ↦ f x i) z, v₂⟫_ℝ) :=
      Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j ↦ ⟪gradient (fun x ↦ f x j) z, v₁⟫_ℝ) (Finset.mem_univ i)) ha)
          (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j ↦ ⟪gradient (fun x ↦ f x j) z, v₂⟫_ℝ) (Finset.mem_univ i)) hb)
    dsimp [ϕ]; rw [inner_add_right, inner_smul_right, inner_smul_right]; linarith
  obtain ⟨μ, hμ_dual, hμ_val, hμ_S⟩ :=
    exists_dual_subgradient_of_sublinear_bound hα (by simp [ϕ]) hϕ_conv hdir
  let bVec : EuclideanSpace ℝ (Fin n) := fderivAdj g z μ + (z - xBar)
  let hSys : Fin m → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i v ↦ ⟪gradient (fun x ↦ f x i) z + bVec, v⟫_ℝ
  have hSys_conv : ∀ i : Fin m, ConvexOn ℝ Set.univ (hSys i) := fun i ↦
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      dsimp [hSys]; rw [inner_add_right, inner_smul_right, inner_smul_right]⟩
  have hSys_infeas : ¬ ∃ v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ i : Fin m, hSys i v < 0 := by
    rintro ⟨v, -, hvlt⟩
    have hsup_lt : Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ ⟪gradient (fun x ↦ f x i) z, v⟫_ℝ) < -⟪bVec, v⟫_ℝ :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ by
        have hi := hvlt i; dsimp [hSys] at hi; rw [inner_add_left] at hi; linarith
    have h0 := hμ_S v; dsimp [ϕ, bVec] at h0 hsup_lt; rw [inner_add_left] at hsup_lt; linarith
  obtain ⟨lam, hlam_nn, hlam_sum, hlam_nonneg⟩ :=
    Multiobjective.exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt
      convex_univ hSys_conv hSys_infeas
  refine ⟨lam, μ, hlam_nn, hlam_sum, hμ_dual, hμ_val, ?_⟩
  let rVec : EuclideanSpace ℝ (Fin n) :=
    fderivAdj g z μ + ∑ i, lam i • gradient (fun x ↦ f x i) z + (z - xBar)
  have hr_inner : ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪rVec, v⟫_ℝ := fun v ↦ by
    have hv := hlam_nonneg v trivial
    have hEq : (∑ i, lam i * hSys i v) = ⟪rVec, v⟫_ℝ := by
      simp only [hSys, rVec, bVec, inner_add_left, sum_inner, inner_smul_left,
        RCLike.conj_to_real, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hlam_sum, one_mul]
      ring
    rwa [hEq] at hv
  have hr_neg := hr_inner (-rVec)
  rw [inner_neg_right, real_inner_self_eq_norm_sq] at hr_neg
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg rVec])

private lemma tendsto_penalized_minimizers
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar : EuclideanSpace ℝ (Fin n)} {δ : ℝ} {zSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hψ_cont : Continuous ψ) (hg_cont : Continuous g) (hψ_xBar : ψ xBar = 0)
    (hMin : IsMinOn ψ (ccvpFeasibleSet g Θ ∩ Metric.closedBall xBar δ) xBar)
    (hzB : ∀ k, zSeq k ∈ Metric.closedBall xBar δ)
    (hΦ_nonpos : ∀ k : ℕ,
      ψ (zSeq k) + (1 / 2 : ℝ) * ‖zSeq k - xBar‖ ^ 2 +
        ((k : ℝ) + 1) * conePenDist Θ (g (zSeq k)) ≤ 0) :
    Tendsto zSeq atTop (𝓝 xBar) ∧
      Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * conePenDist Θ (g (zSeq k))) atTop (𝓝 0) := by
  have hneC : (-(Θ : Set Y)).Nonempty := ⟨0, Set.mem_neg.mpr (by simp)⟩
  have hClosedC : IsClosed (-(Θ : Set Y)) := Θ.isClosed.neg
  have hz_tend : Tendsto zSeq atTop (𝓝 xBar) := by
    by_contra hnt
    rw [Metric.tendsto_atTop] at hnt; push Not at hnt
    obtain ⟨ε, hε, hex_far⟩ := hnt
    let τ : ℕ → ℕ := fun j ↦ Nat.recOn j (hex_far 0).choose fun _ prev ↦ (hex_far (prev + 1)).choose
    have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_succ_le (hex_far (τ j + 1)).choose_spec.1
    have hτ_far : ∀ j : ℕ, ε ≤ dist (zSeq (τ j)) xBar := fun j ↦ by
      cases j with
      | zero => exact (hex_far 0).choose_spec.2
      | succ j => exact (hex_far (τ j + 1)).choose_spec.2
    obtain ⟨xHat, hxHatB, ρ, hρ_mono, hsub_tend⟩ :=
      (isCompact_closedBall xBar δ).tendsto_subseq (fun j ↦ hzB (τ j))
    let σ : ℕ → ℕ := τ ∘ ρ
    have hxHat_far : ε ≤ dist xHat xBar :=
      ge_of_tendsto' (hsub_tend.dist tendsto_const_nhds) fun j ↦ hτ_far (ρ j)
    have hd_sub_zero : Tendsto (fun j ↦ conePenDist Θ (g (zSeq (σ j)))) atTop (𝓝 0) := by
      have hcast_top : Tendsto (fun j ↦ ((σ j : ℝ) + 1)) atTop atTop :=
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).comp
          (hτ_mono.comp hρ_mono).tendsto_atTop
      have hupper_tend : Tendsto (fun j ↦ (-ψ (zSeq (σ j))) * ((σ j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [σ] using ((hψ_cont.tendsto xHat).comp hsub_tend).neg.mul
          (tendsto_inv_atTop_zero.comp hcast_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tend
        (fun _ ↦ Metric.infDist_nonneg) fun j ↦ ?_
      have hpos_k : (0 : ℝ) < (σ j : ℝ) + 1 := by positivity
      exact (le_mul_inv_iff₀ hpos_k).mpr
        (by nlinarith [hΦ_nonpos (σ j), sq_nonneg ‖zSeq (σ j) - xBar‖])
    have hd_cont_tend := (((continuous_conePenDist Θ).comp hg_cont).tendsto xHat).comp hsub_tend
    have hxHatF : xHat ∈ ccvpFeasibleSet g Θ :=
      mem_ccvpFeasibleSet_iff_neg.mpr ((hClosedC.mem_iff_infDist_zero hneC).mpr
        (tendsto_nhds_unique hd_cont_tend hd_sub_zero))
    have hψ_xHat_nonneg : 0 ≤ ψ xHat := by
      have hm0 : ψ xBar ≤ ψ xHat := hMin ⟨hxHatF, hxHatB⟩
      rwa [hψ_xBar] at hm0
    have hsum_nonpos : ψ xHat + (1 / 2 : ℝ) * ‖xHat - xBar‖ ^ 2 ≤ 0 := by
      refine le_of_tendsto' (((hψ_cont.tendsto xHat).comp hsub_tend).add
        (tendsto_const_nhds.mul (((hsub_tend.sub_const xBar).norm).pow 2))) fun j ↦ ?_
      have h0 := hΦ_nonpos (σ j)
      have hpen_nn : 0 ≤ ((σ j : ℝ) + 1) * conePenDist Θ (g (zSeq (σ j))) :=
        mul_nonneg (by positivity) Metric.infDist_nonneg
      dsimp [σ] at h0 hpen_nn ⊢; linarith
    rw [dist_eq_norm] at hxHat_far; nlinarith [hxHat_far, hε]
  refine ⟨hz_tend, ?_⟩
  have hneg_ψ : Tendsto (fun k : ℕ ↦ -ψ (zSeq k)) atTop (𝓝 0) := by
    simpa [hψ_xBar] using ((hψ_cont.tendsto xBar).comp hz_tend).neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hneg_ψ
    (fun _ ↦ mul_nonneg (by positivity) Metric.infDist_nonneg) fun k ↦ by
      nlinarith [hΦ_nonpos k, sq_nonneg ‖zSeq k - xBar‖]

private lemma tendsto_finset_sum_zero {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {φ : ι → ℕ → E} (hφ : ∀ i ∈ s, Tendsto (φ i) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∑ i ∈ s, φ i j) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    simpa using (hφ a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

end NecessityHelpers

/-- Unconditional AKKT necessity for local weak Pareto efficiency: if `f` and `g` are continuously
Fréchet differentiable of class `C¹` and `xBar` is a locally weakly Pareto-efficient solution on
`ccvpFeasibleSet g Θ` (for arbitrary dimensions `n m : ℕ` and any real normed space `Y`), then
`xBar` satisfies `SatisfiesAKKT f g Θ xBar` without any constraint qualification. -/
theorem satisfiesAKKT_of_isLocallyWeaklyEfficient {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar) :
    SatisfiesAKKT f g Θ xBar := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain ⟨hxBar, U, hU, hndom⟩ := isLocallyWeaklyEfficient_ccvp_iff.mp hEff
    exact (hndom xBar ⟨hxBar, mem_of_mem_nhds hU⟩ fun i ↦ i.elim0).elim
  have : NeZero m := ⟨hm⟩
  have hxBar : xBar ∈ ccvpFeasibleSet g Θ := hEff.mem
  obtain ⟨δ, hδ, hMin⟩ := isMinOn_sup'_sub_of_isLocallyWeaklyEfficient hEff
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f x i - f xBar i)
  have hf_i := contDiff_pi.mp hf
  have hψ_cont : Continuous ψ :=
    continuous_finset_sup' Finset.univ_nonempty fun i _ ↦ ((hf_i i).continuous).sub continuous_const
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall xBar δ
  have hxBarB : xBar ∈ B := Metric.mem_closedBall_self hδ.le
  let Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x ↦ ψ x + (1 / 2 : ℝ) * ‖x - xBar‖ ^ 2 + ((k : ℝ) + 1) * conePenDist Θ (g x)
  have hex_min : ∀ k : ℕ, ∃ z ∈ B, IsMinOn (Φ k) B z := fun k ↦
    (isCompact_closedBall xBar δ).exists_isMinOn ⟨xBar, hxBarB⟩
      ((hψ_cont.add (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2))).add
        (continuous_const.mul ((continuous_conePenDist Θ).comp hg.continuous))).continuousOn
  let zSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (hex_min k).choose
  have hzMin : ∀ k : ℕ, IsMinOn (Φ k) B (zSeq k) := fun k ↦ (hex_min k).choose_spec.2
  have hΦ_nonpos : ∀ k : ℕ, Φ k (zSeq k) ≤ 0 := fun k ↦ by
    refine (hzMin k hxBarB).trans_eq ?_
    have hd_xBar : conePenDist Θ (g xBar) = 0 :=
      Metric.infDist_zero_of_mem (mem_ccvpFeasibleSet_iff_neg.mp hxBar)
    simp [Φ, ψ, hd_xBar]
  obtain ⟨hz_tend, hpen_tend⟩ := tendsto_penalized_minimizers hψ_cont hg.continuous (by simp [ψ])
    hMin (fun k ↦ (hex_min k).choose_spec.1) hΦ_nonpos
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hz_tend) δ hδ
  have hex_step : ∀ j : ℕ, ∃ (lam : Fin m → ℝ) (μ : StrongDual ℝ Y),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ μ ∈ Θ.strongDual ∧
        μ (g (zSeq (j + K₀))) = (((j + K₀ : ℕ) : ℝ) + 1) * conePenDist Θ (g (zSeq (j + K₀))) ∧
        fderivAdj g (zSeq (j + K₀)) μ +
          ∑ i, lam i • gradient (fun x ↦ f x i) (zSeq (j + K₀)) +
          (zSeq (j + K₀) - xBar) = 0 := fun j ↦ by
    have hα_pos : (0 : ℝ) < ((j + K₀ : ℕ) : ℝ) + 1 := by positivity
    exact exists_penalized_multipliers hα_pos fun v ↦
      directional_bound_at_local_min hf hg hα_pos
        (hK₀ (j + K₀) (Nat.le_add_left K₀ j)) (hzMin (j + K₀)) v
  let lam₀ : ℕ → Fin m → ℝ := fun j ↦ (hex_step j).choose
  let μ₀ : ℕ → StrongDual ℝ Y := fun j ↦ (hex_step j).choose_spec.choose
  have hsum_cont : Continuous (fun w : Fin m → ℝ ↦ ∑ i, w i) := by
    classical
    exact Finset.univ.induction_on (by simp [continuous_const]) fun i s his ih ↦ by
      simp_rw [Finset.sum_insert his]; exact (continuous_apply i).add ih
  let Δ : Set (Fin m → ℝ) := {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ_closed : IsClosed Δ := by
    rw [show Δ = (⋂ i : Fin m, (fun w : Fin m → ℝ ↦ w i) ⁻¹' Set.Ici 0) ∩
        {w | (∑ i, w i) = 1} by ext w; simp [Δ]]
    exact (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)).inter
      (isClosed_eq hsum_cont continuous_const)
  have hΔ_comp : IsCompact Δ := IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin m ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)) hΔ_closed
    fun w ⟨hw_nn, hw_sum⟩ i _ ↦
      ⟨hw_nn i, (Finset.single_le_sum (fun k _ ↦ hw_nn k) (Finset.mem_univ i)).trans_eq hw_sum⟩
  obtain ⟨lam, ⟨hlam_nn, hlam_sum⟩, ρ, hρ_mono, hlam_tend⟩ := hΔ_comp.tendsto_subseq
    fun j ↦ ⟨(hex_step j).choose_spec.choose_spec.1, (hex_step j).choose_spec.choose_spec.2.1⟩
  let idx : ℕ → ℕ := fun j ↦ ρ j + K₀
  have hidx_top : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat K₀).comp hρ_mono.tendsto_atTop
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ zSeq (idx j)
  let μSeq : ℕ → StrongDual ℝ Y := fun j ↦ μ₀ (ρ j)
  have hxSeq_tend : Tendsto xSeq atTop (𝓝 xBar) := hz_tend.comp hidx_top
  refine satisfiesAKKT_iff.mpr ⟨hxBar, lam, xSeq, μSeq, hlam_nn, hlam_sum,
    fun j ↦ (hex_step (ρ j)).choose_spec.choose_spec.2.2.1, hxSeq_tend, ?_,
    (hpen_tend.comp hidx_top).congr fun j ↦
      (hex_step (ρ j)).choose_spec.choose_spec.2.2.2.1.symm⟩
  have hgrad_cont : ∀ i : Fin m, Continuous (gradient (fun x ↦ f x i)) := fun i ↦ by
    rw [show gradient (fun x ↦ f x i) = fun x ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (fderiv ℝ (fun y ↦ f y i) x) from
      funext fun _ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective (by simp)]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((hf_i i).continuous_fderiv one_ne_zero)
  have hdiff_sum : Tendsto (fun j ↦
      ∑ i : Fin m, (lam i • gradient (fun x ↦ f x i) xBar -
        lam₀ (ρ j) i • gradient (fun x ↦ f x i) (xSeq j))) atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun i _ ↦ by
      have hli : Tendsto (fun j ↦ lam₀ (ρ j) i) atTop (𝓝 (lam i)) :=
        (tendsto_pi_nhds.mp hlam_tend) i
      have hgi : Tendsto (fun j ↦ gradient (fun x ↦ f x i) (xSeq j)) atTop
          (𝓝 (gradient (fun x ↦ f x i) xBar)) :=
        ((hgrad_cont i).tendsto xBar).comp hxSeq_tend
      simpa using (tendsto_const_nhds (x := lam i • gradient (fun x ↦ f x i) xBar)).sub
        (hli.smul hgi)
  have hshift_zero : Tendsto (fun j ↦ xSeq j - xBar) atTop (𝓝 0) := by
    simpa using hxSeq_tend.sub_const xBar
  have hsub0 : Tendsto (fun j ↦
      (∑ i : Fin m, (lam i • gradient (fun x ↦ f x i) xBar -
        lam₀ (ρ j) i • gradient (fun x ↦ f x i) (xSeq j))) -
        (xSeq j - xBar)) atTop (𝓝 0) := by simpa using hdiff_sum.sub hshift_zero
  refine hsub0.congr fun j ↦ ?_
  have hst := (hex_step (ρ j)).choose_spec.choose_spec.2.2.2.2
  dsimp [xSeq, μSeq, idx, lam₀, μ₀] at hst ⊢
  rw [Finset.sum_sub_distrib, ← sub_eq_zero]
  convert (neg_eq_zero.mpr hst) using 1; abel

/-- Global weak Pareto efficiency implies `SatisfiesAKKT f g Θ xBar` for continuously Fréchet
differentiable `(f, g)` without any constraint qualification. -/
theorem satisfiesAKKT_of_isWeaklyEfficient {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hEff : Multiobjective.IsWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar) :
    SatisfiesAKKT f g Θ xBar :=
  satisfiesAKKT_of_isLocallyWeaklyEfficient hf hg hEff.isLocallyWeaklyEfficient

/-! ### Planar non-KKT weakly efficient witness satisfying AKKT -/

/-- Bi-objective mapping `f(x₁, x₂) = (-3 x₁ - 2 x₂ + 3, -x₁ - 3 x₂ + 1)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def example34Obj (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![-3 * x 0 - 2 * x 1 + 3, -x 0 - 3 * x 1 + 1]

/-- Definitional unfolding of `Optimization.example34Obj`. -/
theorem example34Obj_def :
    example34Obj = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ![-3 * x 0 - 2 * x 1 + 3, -x 0 - 3 * x 1 + 1] := rfl

@[simp, grind =]
theorem example34Obj_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    example34Obj x 0 = -3 * x 0 - 2 * x 1 + 3 := rfl

@[simp, grind =]
theorem example34Obj_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    example34Obj x 1 = -x 0 - 3 * x 1 + 1 := rfl

/-- Constraint mapping `g(x₁, x₂) = (-x₁, -x₂, (x₁ - 1)³ + x₂)` from `EuclideanSpace ℝ (Fin 2)` to
`EuclideanSpace ℝ (Fin 3)`. -/
def example34Con (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-x 0, -x 1, (x 0 - 1) ^ 3 + x 1]

/-- Definitional unfolding of `Optimization.example34Con`. -/
theorem example34Con_def :
    example34Con = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![-x 0, -x 1, (x 0 - 1) ^ 3 + x 1] := rfl

@[simp, grind =]
theorem example34Con_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    example34Con x 0 = -x 0 := by simp [example34Con]

@[simp, grind =]
theorem example34Con_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    example34Con x 1 = -x 1 := by simp [example34Con]

@[simp, grind =]
theorem example34Con_apply_two (x : EuclideanSpace ℝ (Fin 2)) :
    example34Con x 2 = (x 0 - 1) ^ 3 + x 1 := by simp [example34Con]

/-- The candidate point `x̄ = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def example34Point : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Definitional unfolding of `Optimization.example34Point`. -/
theorem example34Point_def : example34Point = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =]
theorem example34Point_apply_zero : example34Point 0 = 1 := by simp [example34Point]

@[simp, grind =]
theorem example34Point_apply_one : example34Point 1 = 0 := by simp [example34Point]

/-- Primal AKKT sequence `x^k = (1 + (k + 2)⁻¹, 0)` converging to `example34Point`. -/
def example34Seq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 + ((k : ℝ) + 2)⁻¹, 0]

/-- Definitional unfolding of `Optimization.example34Seq`. -/
theorem example34Seq_def (k : ℕ) :
    example34Seq k = WithLp.toLp 2 ![1 + ((k : ℝ) + 2)⁻¹, 0] := rfl

@[simp, grind =]
theorem example34Seq_apply_zero (k : ℕ) :
    example34Seq k 0 = 1 + ((k : ℝ) + 2)⁻¹ := by simp [example34Seq]

@[simp, grind =]
theorem example34Seq_apply_one (k : ℕ) :
    example34Seq k 1 = 0 := by simp [example34Seq]

/-- Dual multiplier sequence `μ^k = (0, 2 (k + 2)² / 3 - 5 / 2, 2 (k + 2)² / 3)` in
`StrongDual ℝ (EuclideanSpace ℝ (Fin 3))` (shifted to `k + 2 ≥ 2` so every term belongs to the
nonnegative orthant dual cone). -/
def example34DualSeq (k : ℕ) : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
    (WithLp.toLp 2 ![0, 2 * ((k : ℝ) + 2) ^ 2 / 3 - 5 / 2, 2 * ((k : ℝ) + 2) ^ 2 / 3])

/-- Definitional unfolding of `Optimization.example34DualSeq`. -/
theorem example34DualSeq_def (k : ℕ) :
    example34DualSeq k =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![0, 2 * ((k : ℝ) + 2) ^ 2 / 3 - 5 / 2, 2 * ((k : ℝ) + 2) ^ 2 / 3]) := rfl

private abbrev proj₂ (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

/-- `example34Obj` is continuously Fréchet differentiable of class `C¹`. -/
theorem contDiff_example34Obj : ContDiff ℝ 1 example34Obj := by
  refine contDiff_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp_rw [example34Obj_apply_zero]
    exact ((contDiff_const.mul (proj₂ 0).contDiff).sub
      (contDiff_const.mul (proj₂ 1).contDiff)).add contDiff_const
  · simp_rw [example34Obj_apply_one]
    exact ((proj₂ 0).contDiff.neg.sub (contDiff_const.mul (proj₂ 1).contDiff)).add contDiff_const

/-- `example34Con` is continuously Fréchet differentiable of class `C¹`. -/
theorem contDiff_example34Con : ContDiff ℝ 1 example34Con := by
  refine contDiff_euclidean.mpr (Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
  · simp_rw [example34Con_apply_zero]; exact (proj₂ 0).contDiff.neg
  · simp_rw [Fin.succ_zero_eq_one, example34Con_apply_one]; exact (proj₂ 1).contDiff.neg
  · simp_rw [Fin.succ_one_eq_two, example34Con_apply_two]
    exact (((proj₂ 0).contDiff.sub contDiff_const).pow 3).add (proj₂ 1).contDiff

/-- `example34Point = (1, 0)` is feasible for `(example34Con, _root_.ProperCone.nonnegOrthant
(Fin 3))`. -/
theorem example34Point_mem_ccvpFeasibleSet :
    example34Point ∈ ccvpFeasibleSet example34Con (_root_.ProperCone.nonnegOrthant (Fin 3)) := by
  rw [mem_ccvpFeasibleSet_iff, _root_.ProperCone.mem_nonnegOrthant_iff]
  refine Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · change 0 ≤ (-example34Con example34Point) 0
    rw [PiLp.neg_apply, example34Con_apply_zero, example34Point_apply_zero]; norm_num
  · change 0 ≤ (-example34Con example34Point) 1
    rw [PiLp.neg_apply, example34Con_apply_one, example34Point_apply_one]; norm_num
  · change 0 ≤ (-example34Con example34Point) 2
    rw [PiLp.neg_apply, example34Con_apply_two, example34Point_apply_zero,
      example34Point_apply_one]; norm_num

private lemma toDual_mem_strongDual_nonnegOrthant_iff {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v ∈
      (_root_.ProperCone.nonnegOrthant (Fin p)).strongDual ↔ ∀ j : Fin p, 0 ≤ v j := by
  rw [_root_.ProperCone.mem_strongDual]
  refine ⟨fun h j ↦ ?_, fun hv y hy ↦ ?_⟩
  · have hej : EuclideanSpace.single j (1 : ℝ) ∈ _root_.ProperCone.nonnegOrthant (Fin p) := by
      rw [_root_.ProperCone.mem_nonnegOrthant_iff]; intro i
      rcases eq_or_ne i j with rfl | hne <;> simp [*]
    have h0 := h hej; rw [InnerProductSpace.toDual_apply_apply] at h0
    simpa [PiLp.inner_apply] using h0
  · rw [_root_.ProperCone.mem_nonnegOrthant_iff] at hy
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy j) (hv j)

private lemma gradient_eq_of_hasFDerivAt_fin2
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : HasFDerivAt φ L x) :
    gradient φ x = WithLp.toLp 2 ![L (WithLp.toLp 2 ![1, 0]), L (WithLp.toLp 2 ![0, 1])] := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, h.fderiv]; ext d
  have hd : d = d 0 • WithLp.toLp 2 ![1, 0] + d 1 • WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]

private lemma gradient_example34Obj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ example34Obj y 0) x = WithLp.toLp 2 ![-3, -2] := by
  let L := (-3 : ℝ) • proj₂ 0 - (2 : ℝ) • proj₂ 1
  have hEq : (fun y ↦ example34Obj y 0) = fun y ↦ L y + 3 := by funext y; simp [L]
  rw [hEq, gradient_eq_of_hasFDerivAt_fin2 ((L.hasFDerivAt (x := x)).add_const 3)]
  ext i; fin_cases i <;> norm_num [L]

private lemma gradient_example34Obj_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ example34Obj y 1) x = WithLp.toLp 2 ![-1, -3] := by
  let L := -proj₂ 0 - (3 : ℝ) • proj₂ 1
  have hEq : (fun y ↦ example34Obj y 1) = fun y ↦ L y + 1 := by funext y; simp [L]
  rw [hEq, gradient_eq_of_hasFDerivAt_fin2 ((L.hasFDerivAt (x := x)).add_const 1)]
  ext i; fin_cases i <;> norm_num [L]

private lemma gradient_example34Con_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ example34Con y 0) x = WithLp.toLp 2 ![-1, 0] := by
  have hEq : (fun y ↦ example34Con y 0) = (-proj₂ 0 : _ →L[ℝ] ℝ) := by funext y; simp
  rw [hEq, gradient_eq_of_hasFDerivAt_fin2 ((-proj₂ 0).hasFDerivAt (x := x))]
  ext i; fin_cases i <;> norm_num

private lemma gradient_example34Con_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ example34Con y 1) x = WithLp.toLp 2 ![0, -1] := by
  have hEq : (fun y ↦ example34Con y 1) = (-proj₂ 1 : _ →L[ℝ] ℝ) := by funext y; simp
  rw [hEq, gradient_eq_of_hasFDerivAt_fin2 ((-proj₂ 1).hasFDerivAt (x := x))]
  ext i; fin_cases i <;> norm_num

private lemma gradient_example34Con_two (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ example34Con y 2) x = WithLp.toLp 2 ![3 * (x 0 - 1) ^ 2, 1] := by
  have hp := (((proj₂ 0).hasFDerivAt (x := x)).sub_const 1).pow 3
  have hderiv : HasFDerivAt (fun y ↦ example34Con y 2)
      ((3 • (proj₂ 0 x - 1) ^ (3 - 1)) • proj₂ 0 + proj₂ 1) x := by
    simp_rw [example34Con_apply_two]; exact hp.fun_add ((proj₂ 1).hasFDerivAt (x := x))
  rw [gradient_eq_of_hasFDerivAt_fin2 hderiv]; ext i; fin_cases i <;> simp

/-- `example34Point = (1, 0)` is a globally weakly Pareto-efficient solution of
`(example34Obj, example34Con, ProperCone.nonnegOrthant (Fin 3))`. -/
theorem isWeaklyEfficient_example34Point :
    Multiobjective.IsWeaklyEfficient
      (ccvpFeasibleSet example34Con (_root_.ProperCone.nonnegOrthant (Fin 3)))
      example34Obj example34Point := by
  rw [isWeaklyEfficient_ccvp_iff_exists_le]
  refine ⟨example34Point_mem_ccvpFeasibleSet, fun x hx ↦ ⟨0, ?_⟩⟩
  rw [mem_ccvpFeasibleSet_iff, _root_.ProperCone.mem_nonnegOrthant_iff] at hx
  have hx0 : 0 ≤ x 0 := by simpa using hx 0
  have hx1 : 0 ≤ x 1 := by simpa using hx 1
  have hx2 : x 1 ≤ (1 - x 0) ^ 3 := by
    have h2 := hx 2; simp only [PiLp.neg_apply, example34Con_apply_two] at h2; linarith
  have h1mx0 : 0 ≤ 1 - x 0 := by
    by_contra hneg; push Not at hneg
    have hc : (1 - x 0) ^ 3 < 0 := Odd.pow_neg ⟨1, rfl⟩ hneg
    linarith [hx1.trans hx2]
  have hsq_le : (1 - x 0) ^ 2 ≤ 1 := by nlinarith
  rw [example34Obj_apply_zero, example34Obj_apply_zero,
    example34Point_apply_zero, example34Point_apply_one]
  nlinarith [mul_nonneg h1mx0 (show 0 ≤ 3 - 2 * (1 - x 0) ^ 2 by linarith)]

/-- `example34Point = (1, 0)` is a locally weakly Pareto-efficient solution of
`(example34Obj, example34Con, ProperCone.nonnegOrthant (Fin 3))`. -/
theorem isLocallyWeaklyEfficient_example34Point :
    Multiobjective.IsLocallyWeaklyEfficient
      (ccvpFeasibleSet example34Con (_root_.ProperCone.nonnegOrthant (Fin 3)))
      example34Obj example34Point :=
  isWeaklyEfficient_example34Point.isLocallyWeaklyEfficient

/-- `example34Point = (1, 0)` does not satisfy the classical KKT condition for
`(example34Obj, example34Con, _root_.ProperCone.nonnegOrthant (Fin 3))`. -/
theorem not_satisfiesKKT_example34Point :
    ¬ SatisfiesKKT example34Obj example34Con (_root_.ProperCone.nonnegOrthant (Fin 3))
        example34Point := by
  rw [satisfiesKKT_iff]
  rintro ⟨_, lam, μ, hlam, hμ, hsum, hstat, hcomp⟩
  let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm μ
  have hvμ : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) v = μ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).apply_symm_apply μ
  rw [← hvμ] at hμ hstat hcomp
  have hv0 : v 0 = 0 := by
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_three] at hcomp
    simp only [example34Con_apply_zero, example34Con_apply_one, example34Con_apply_two,
      example34Point_apply_zero, example34Point_apply_one,
      RCLike.inner_apply, conj_trivial] at hcomp
    linarith
  rw [fderivAdj_toDual_eq_sum_smul_gradient
      (contDiff_example34Con.differentiable one_ne_zero example34Point) v,
    Fin.sum_univ_three, Fin.sum_univ_two,
    gradient_example34Con_zero, gradient_example34Con_one, gradient_example34Con_two,
    gradient_example34Obj_zero, gradient_example34Obj_one] at hstat
  have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hstat
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    Matrix.cons_val_zero, example34Point_apply_zero, hv0, smul_eq_mul] at hc
  rw [Fin.sum_univ_two] at hsum; linarith [hlam 0, hlam 1]

/-- `example34Seq` (`x^k = (1 + (k + 2)⁻¹, 0)`) is an explicit AKKT sequence at
`example34Point = (1, 0)` witnessed by weights `(1/2, 1/2)` and `example34DualSeq`. -/
theorem isAKKTSeq_example34Seq :
    IsAKKTSeq example34Obj example34Con (_root_.ProperCone.nonnegOrthant (Fin 3))
      example34Point example34Seq := by
  let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hlam_nn : ∀ i : Fin 2, 0 ≤ lam i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [lam], by norm_num [lam]⟩
  have hlam_sum : ∑ i : Fin 2, lam i = 1 := by rw [Fin.sum_univ_two]; norm_num [lam]
  have hc_ge : ∀ k : ℕ, (2 : ℝ) ≤ (k : ℝ) + 2 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc_ne : ∀ k : ℕ, ((k : ℝ) + 2) ≠ 0 := fun k ↦ by linarith [hc_ge k]
  have hinv_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  refine isAKKTSeq_iff.mpr
    ⟨example34Point_mem_ccvpFeasibleSet, lam, example34DualSeq, hlam_nn, hlam_sum, ?_, ?_, ?_, ?_⟩
  · intro k; rw [example34DualSeq_def, toDual_mem_strongDual_nonnegOrthant_iff]
    refine Fin.forall_fin_succ.mpr ⟨by simp, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · change 0 ≤ 2 * ((k : ℝ) + 2) ^ 2 / 3 - 5 / 2; nlinarith [hc_ge k]
    · change 0 ≤ 2 * ((k : ℝ) + 2) ^ 2 / 3; positivity
  · exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto ![1, 0]).comp
      (tendsto_pi_nhds.mpr (Fin.forall_fin_two.mpr
        ⟨by simpa using tendsto_const_nhds.add hinv_tend, tendsto_const_nhds⟩))
  · have hzero_eq : ∀ k : ℕ,
        fderivAdj example34Con (example34Seq k) (example34DualSeq k) +
          ∑ i, lam i • gradient (fun x ↦ example34Obj x i) example34Point = 0 := fun k ↦ by
      rw [example34DualSeq_def, fderivAdj_toDual_eq_sum_smul_gradient
          (contDiff_example34Con.differentiable one_ne_zero (example34Seq k)),
        Fin.sum_univ_three, Fin.sum_univ_two,
        gradient_example34Con_zero, gradient_example34Con_one, gradient_example34Con_two,
        gradient_example34Obj_zero, gradient_example34Obj_one]
      ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp [lam, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        have hck := hc_ne k; field_simp [hck]; ring
      · simp [lam, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
    simp_rw [hzero_eq]; exact tendsto_const_nhds
  · have hcomp_eq : ∀ k : ℕ,
        example34DualSeq k (example34Con (example34Seq k)) =
          (2 / 3 : ℝ) * ((k : ℝ) + 2)⁻¹ := fun k ↦ by
      rw [example34DualSeq_def, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
        Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, example34Con_apply_zero, example34Con_apply_one,
        example34Con_apply_two, example34Seq_apply_zero, example34Seq_apply_one,
        RCLike.inner_apply, conj_trivial]
      have hck := hc_ne k; field_simp [hck]; ring
    simp_rw [hcomp_eq]; simpa using tendsto_const_nhds.mul hinv_tend

/-- `example34Point = (1, 0)` satisfies `SatisfiesAKKT` for
`(example34Obj, example34Con, ProperCone.nonnegOrthant (Fin 3))`. -/
theorem satisfiesAKKT_example34Point :
    SatisfiesAKKT example34Obj example34Con (_root_.ProperCone.nonnegOrthant (Fin 3))
      example34Point :=
  isAKKTSeq_example34Seq.satisfiesAKKT

/-! ### Convex AKKT sufficiency, equivalence, and intended-domain witness -/

private lemma convexOn_univ_add_inner_gradient_le {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ h) (hdiff : DifferentiableAt ℝ h x)
    (y : EuclideanSpace ℝ (Fin n)) :
    h x + ⟪gradient h x, y - x⟫_ℝ ≤ h y := by
  have hray : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hray (by simp)
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hcomp
  have hslope_le : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (h (x + (0 + t) • (y - x)) - h (x + (0 : ℝ) • (y - x))) ≤ h y - h x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hc := hconv.2 trivial trivial (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      (x := x) (y := y)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by
      rw [sub_smul, smul_sub, one_smul]; abel] at hc
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hc ⊢
    rw [inv_mul_le_iff₀ ht0]; linarith
  linarith [le_of_tendsto hcomp.tendsto_slope_zero_right hslope_le]

/-- Sufficiency of the AKKT condition for convex CCVPs: if `f` and `g` are continuously Fréchet
differentiable of class `C¹`, `(f, g, Θ)` satisfies `IsConvexCCVP f g Θ`, and `xBar` satisfies
`SatisfiesAKKT f g Θ xBar`, then `xBar` is a globally weakly Pareto-efficient solution on
`ccvpFeasibleSet g Θ`. -/
theorem satisfiesAKKT_imp_isWeaklyEfficient_of_isConvexCCVP {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hconv : IsConvexCCVP f g Θ)
    (hAKKT : SatisfiesAKKT f g Θ xBar) :
    Multiobjective.IsWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar := by
  obtain ⟨hxBar, lam, xSeq, μSeq, hlam, hsum, hμ, hxTend, hstatTend, hcompTend⟩ :=
    satisfiesAKKT_iff.mp hAKKT
  rw [isWeaklyEfficient_ccvp_iff]
  refine ⟨hxBar, fun xHat hxHat hdom ↦ ?_⟩
  have hf_i := contDiff_pi.mp hf
  have hfi_le : ∀ i : Fin m,
      f xBar i + ⟪gradient (fun x ↦ f x i) xBar, xHat - xBar⟫_ℝ ≤ f xHat i := fun i ↦
    convexOn_univ_add_inner_gradient_le (hconv.convexOn_obj i)
      ((hf_i i).differentiable one_ne_zero xBar) xHat
  have hmk_le : ∀ k : ℕ,
      μSeq k (g (xSeq k)) + ⟪fderivAdj g (xSeq k) (μSeq k), xHat - xSeq k⟫_ℝ ≤
        μSeq k (g xHat) := fun k ↦ by
    let hk : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ μSeq k (g x)
    have hderiv_k : HasFDerivAt hk ((μSeq k).comp (fderiv ℝ g (xSeq k))) (xSeq k) :=
      (μSeq k).hasFDerivAt.comp (xSeq k) (hg.differentiable one_ne_zero (xSeq k)).hasFDerivAt
    have hgrad_k : gradient hk (xSeq k) = fderivAdj g (xSeq k) (μSeq k) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
        (by rw [toDual_gradient, hderiv_k.fderiv, toDual_fderivAdj])
    have h0 := convexOn_univ_add_inner_gradient_le
      (hconv.isConeConvex.convexOn_comp_strongDual (hμ k)) hderiv_k.differentiableAt xHat
    rwa [hgrad_k] at h0
  let σ : ℕ → ℝ := fun k ↦
    μSeq k (g (xSeq k)) +
      ⟪fderivAdj g (xSeq k) (μSeq k) + ∑ i, lam i • gradient (fun x ↦ f x i) xBar,
        xHat - xBar⟫_ℝ -
      ⟪fderivAdj g (xSeq k) (μSeq k), xSeq k - xBar⟫_ℝ
  have hsum_k : ∀ k : ℕ, ∑ i, lam i * f xBar i + σ k ≤ ∑ i, lam i * f xHat i := fun k ↦ by
    have hobj_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hfi_le i) (hlam i)
    have hcon_k := (hmk_le k).trans (apply_nonpos_of_mem_ccvpFeasibleSet hxHat (hμ k))
    have hid_σ : (∑ i, lam i * ⟪gradient (fun x ↦ f x i) xBar, xHat - xBar⟫_ℝ) +
        (μSeq k (g (xSeq k)) + ⟪fderivAdj g (xSeq k) (μSeq k), xHat - xSeq k⟫_ℝ) = σ k := by
      dsimp [σ]
      rw [show xHat - xSeq k = (xHat - xBar) - (xSeq k - xBar) by abel,
        inner_sub_right, inner_add_left, sum_inner]
      simp_rw [inner_smul_left, RCLike.conj_to_real]; ring
    simp_rw [mul_add, Finset.sum_add_distrib] at hobj_sum; linarith
  have hσ_tend : Tendsto σ atTop (𝓝 0) := by
    let cVec : EuclideanSpace ℝ (Fin n) := ∑ i, lam i • gradient (fun x ↦ f x i) xBar
    have hadj_tend : Tendsto (fun k ↦ fderivAdj g (xSeq k) (μSeq k)) atTop (𝓝 (-cVec)) := by
      simpa [cVec, add_sub_cancel_right] using hstatTend.sub_const cVec
    have hdx_tend : Tendsto (fun k ↦ xSeq k - xBar) atTop (𝓝 0) := by
      simpa using hxTend.sub_const xBar
    have hterm2 : Tendsto (fun k ↦
        ⟪fderivAdj g (xSeq k) (μSeq k) + cVec, xHat - xBar⟫_ℝ) atTop (𝓝 0) := by
      simpa only [inner_zero_left] using hstatTend.inner tendsto_const_nhds
    have hterm3 : Tendsto (fun k ↦
        ⟪fderivAdj g (xSeq k) (μSeq k), xSeq k - xBar⟫_ℝ) atTop (𝓝 0) := by
      simpa only [inner_zero_right] using hadj_tend.inner hdx_tend
    simpa only [add_zero, sub_zero] using (hcompTend.add hterm2).sub hterm3
  have htend_lhs : Tendsto (fun k ↦ ∑ i, lam i * f xBar i + σ k) atTop
      (𝓝 (∑ i, lam i * f xBar i)) := by simpa using tendsto_const_nhds.add hσ_tend
  have hge := le_of_tendsto' htend_lhs hsum_k
  have hex_pos : ∃ i₀ : Fin m, 0 < lam i₀ := by
    by_contra hall; push Not at hall
    linarith [show ∑ i : Fin m, lam i ≤ 0 from Finset.sum_nonpos fun i _ ↦ hall i]
  obtain ⟨i₀, hi₀⟩ := hex_pos
  linarith [Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hdom i).le (hlam i))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hdom i₀) hi₀⟩]

/-- For a continuously Fréchet differentiable convex CCVP (`IsConvexCCVP f g Θ`), global weak
Pareto efficiency on `ccvpFeasibleSet g Θ` is equivalent to `SatisfiesAKKT f g Θ xBar` (note that
both predicates include feasibility `xBar ∈ ccvpFeasibleSet g Θ`). -/
theorem isWeaklyEfficient_iff_satisfiesAKKT_of_isConvexCCVP {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hconv : IsConvexCCVP f g Θ) :
    Multiobjective.IsWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar ↔
      SatisfiesAKKT f g Θ xBar :=
  ⟨satisfiesAKKT_of_isWeaklyEfficient hf hg,
    satisfiesAKKT_imp_isWeaklyEfficient_of_isConvexCCVP hf hg hconv⟩

/-- For a continuously Fréchet differentiable convex CCVP (`IsConvexCCVP f g Θ`), local weak Pareto
efficiency on `ccvpFeasibleSet g Θ` is equivalent to `SatisfiesAKKT f g Θ xBar`. -/
theorem isLocallyWeaklyEfficient_iff_satisfiesAKKT_of_isConvexCCVP {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hconv : IsConvexCCVP f g Θ) :
    Multiobjective.IsLocallyWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar ↔
      SatisfiesAKKT f g Θ xBar :=
  ⟨satisfiesAKKT_of_isLocallyWeaklyEfficient hf hg, fun h ↦
    (satisfiesAKKT_imp_isWeaklyEfficient_of_isConvexCCVP hf hg hconv h).isLocallyWeaklyEfficient⟩

/-- Non-degenerate `Fin 2` intended-domain witness for convex CCVP equivalence: there exist
continuously differentiable `f : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)` and
`g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` over `ProperCone.nonnegOrthant (Fin 2)`
and distinct feasible points `xBar ≠ xAlt` such that `(f, g, Θ)` is convex, `xBar` is globally
weakly efficient and satisfies `SatisfiesAKKT f g Θ xBar`, yet `xBar` fails `SatisfiesKKT`. -/
theorem exists_convexCCVP_weaklyEfficient_akkt_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Θ : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)))
      (xBar xAlt : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ IsConvexCCVP f g Θ ∧
        xBar ∈ ccvpFeasibleSet g Θ ∧ xAlt ∈ ccvpFeasibleSet g Θ ∧ xAlt ≠ xBar ∧
        Multiobjective.IsWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar ∧
        SatisfiesAKKT f g Θ xBar ∧ ¬ SatisfiesKKT f g Θ xBar := by
  let f : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) := fun x ↦ ![x 0 + x 1, x 0 + 2 * x 1]
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![(x 0) ^ 2, -x 1]
  let Θ : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) := _root_.ProperCone.nonnegOrthant (Fin 2)
  let xBar : EuclideanSpace ℝ (Fin 2) := 0
  let xAlt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hf : ContDiff ℝ 1 f := contDiff_pi.mpr (Fin.forall_fin_two.mpr
    ⟨(proj₂ 0).contDiff.add (proj₂ 1).contDiff,
      (proj₂ 0).contDiff.add (contDiff_const.mul (proj₂ 1).contDiff)⟩)
  have hg : ContDiff ℝ 1 g := contDiff_euclidean.mpr (Fin.forall_fin_two.mpr
    ⟨(proj₂ 0).contDiff.pow 2, (proj₂ 1).contDiff.neg⟩)
  have hsq_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (proj₂ 0 x) ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    have hdiff : a * (proj₂ 0 x) ^ 2 + b * (proj₂ 0 y) ^ 2 - (a * proj₂ 0 x + b * proj₂ 0 y) ^ 2 =
        a * b * (proj₂ 0 x - proj₂ 0 y) ^ 2 := by
      rw [show a * (proj₂ 0 x) ^ 2 + b * (proj₂ 0 y) ^ 2 =
        (a + b) * (a * (proj₂ 0 x) ^ 2 + b * (proj₂ 0 y) ^ 2) by rw [hab, one_mul]]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (proj₂ 0 x - proj₂ 0 y))]
  have hlin_conv : ∀ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      ConvexOn ℝ Set.univ (fun x ↦ L x) := fun L ↦
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [map_add, map_smul, smul_eq_mul, le_rfl]⟩
  have hconv : IsConvexCCVP f g Θ := by
    rw [isConvexCCVP_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨hlin_conv (proj₂ 0 + proj₂ 1),
        hlin_conv (proj₂ 0 + (2 : ℝ) • proj₂ 1)⟩,
      isConeConvex_iff.mpr fun x y t ht ↦ ?_⟩
    rw [Set.mem_neg, SetLike.mem_coe, _root_.ProperCone.mem_nonnegOrthant_iff]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have h0 := hsq_conv.2 trivial trivial ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
        (x := x) (y := y)
      simp only [proj₂, PiLp.proj_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, g] at h0 ⊢
      linarith
    · simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, g]; linarith
  have hxBar : xBar ∈ ccvpFeasibleSet g Θ := by
    rw [mem_ccvpFeasibleSet_iff, _root_.ProperCone.mem_nonnegOrthant_iff]
    exact Fin.forall_fin_two.mpr ⟨by simp [g, xBar], by simp [g, xBar]⟩
  have hxAlt : xAlt ∈ ccvpFeasibleSet g Θ := by
    rw [mem_ccvpFeasibleSet_iff, _root_.ProperCone.mem_nonnegOrthant_iff]
    exact Fin.forall_fin_two.mpr ⟨by simp [g, xAlt], by simp [g, xAlt]⟩
  have hne : xAlt ≠ xBar := fun hEq ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hEq
    norm_num [xAlt, xBar] at h1
  have hEff : Multiobjective.IsWeaklyEfficient (ccvpFeasibleSet g Θ) f xBar := by
    rw [isWeaklyEfficient_ccvp_iff_exists_le]
    refine ⟨hxBar, fun x hx ↦ ⟨0, ?_⟩⟩
    rw [mem_ccvpFeasibleSet_iff, _root_.ProperCone.mem_nonnegOrthant_iff] at hx
    have hx0_sq : (x 0) ^ 2 ≤ 0 := by simpa [g] using hx 0
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
    have hx1 : 0 ≤ x 1 := by simpa [g] using hx 1
    simp [f, xBar, hx0, hx1]
  have hAKKT : SatisfiesAKKT f g Θ xBar :=
    (isWeaklyEfficient_iff_satisfiesAKKT_of_isConvexCCVP hf hg hconv).mp hEff
  have hnotKKT : ¬ SatisfiesKKT f g Θ xBar := by
    rw [satisfiesKKT_iff]
    rintro ⟨_, lam, μ, _, _, hsum, hstat, _⟩
    have hf0 : gradient (fun x ↦ f x 0) xBar = WithLp.toLp 2 ![1, 1] := by
      have hEq : (fun x ↦ f x 0) = (proj₂ 0 + proj₂ 1 : _ →L[ℝ] ℝ) := by funext x; simp [f]
      rw [hEq, gradient_eq_of_hasFDerivAt_fin2 ((proj₂ 0 + proj₂ 1).hasFDerivAt (x := xBar))]
      ext i; fin_cases i <;> simp
    have hf1 : gradient (fun x ↦ f x 1) xBar = WithLp.toLp 2 ![1, 2] := by
      have hEq : (fun x ↦ f x 1) = (proj₂ 0 + (2 : ℝ) • proj₂ 1 : _ →L[ℝ] ℝ) := by
        funext x; simp [f]
      rw [hEq, gradient_eq_of_hasFDerivAt_fin2
        ((proj₂ 0 + (2 : ℝ) • proj₂ 1).hasFDerivAt (x := xBar))]
      ext i; fin_cases i <;> simp
    have hg0 : gradient (fun x ↦ g x 0) xBar = 0 := by
      have hp := ((proj₂ 0).hasFDerivAt (x := xBar)).pow 2
      rw [show ((2 • proj₂ 0 xBar ^ (2 - 1)) • proj₂ 0) = 0 by ext d; simp [xBar]] at hp
      have hg0_eq : (fun x ↦ g x 0) = fun x ↦ (proj₂ 0 x) ^ 2 := by funext x; simp [g]
      rw [hg0_eq, gradient_eq_of_hasFDerivAt_fin2 hp]; ext i; fin_cases i <;> simp
    have hg1 : gradient (fun x ↦ g x 1) xBar = WithLp.toLp 2 ![0, -1] := by
      have hg1_eq : (fun x ↦ g x 1) = (-proj₂ 1 : _ →L[ℝ] ℝ) := by funext x; simp [g]
      rw [hg1_eq, gradient_eq_of_hasFDerivAt_fin2 ((-proj₂ 1).hasFDerivAt (x := xBar))]
      ext i; fin_cases i <;> simp
    let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm μ
    have hvμ : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v = μ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).apply_symm_apply μ
    rw [← hvμ, fderivAdj_toDual_eq_sum_smul_gradient (hg.differentiable one_ne_zero xBar) v,
      Fin.sum_univ_two, Fin.sum_univ_two, hg0, hg1, hf0, hf1] at hstat
    have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hstat
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, Matrix.cons_val_zero,
      smul_eq_mul, mul_zero, mul_one, add_zero, zero_add] at hc0
    rw [Fin.sum_univ_two] at hsum; linarith
  exact ⟨f, g, Θ, xBar, xAlt, hf, hg, hconv, hxBar, hxAlt, hne, hEff, hAKKT, hnotKKT⟩

end Optimization

end Papers.arxiv_1902_07416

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

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# BAKKT Equivalence, Robinson Constraint Qualification, and Dually Compact Cones

This module formalizes strict constraint qualifications via bounded multiplier sequences, the
Robinson constraint qualification (RCQ), dually compact cones in real normed and Banach spaces,
and concrete separating witnesses for cone-constrained vector optimization problems (CCVPs):

1. **Equivalence of BAKKT and KKT**: without separability or finite dimensionality on `Y`, every
   BAKKT point for `C¹` constraint `g` satisfies KKT (`Optimization.SatisfiesBAKKT.satisfiesKKT`,
   `Optimization.satisfiesBAKKT_iff_satisfiesKKT`, `Optimization.isStrictCQ_satisfiesBAKKT`).
2. **Robinson constraint qualification (RCQ)**: `Optimization.SatisfiesRCQ`, its Robinson–Ursescu
   characterizations in Banach spaces (`Optimization.satisfiesRCQ_iff_range_add_conic_eq_univ`,
   `Optimization.satisfiesRCQ_iff_range_add_pointedCone_hull_eq_univ`,
   `Optimization.satisfiesRCQ_iff_range_add_convexCone_hull_eq_univ`), and its equivalence with the
   Mangasarian–Fromovitz condition when `interior Θ` is nonempty
   (`Optimization.satisfiesRCQ_iff_exists_fderiv_mem_neg_interior`).
3. **Dually compact cones**: `ProperCone.dualDominatedSet` and `ProperCone.IsDuallyCompact`,
   finite-set domination (`ProperCone.isDuallyCompact_iff_exists_finset`), weak-* local compactness
   in Banach spaces (`ProperCone.isDuallyCompact_iff_locallyCompactSpace_weakStar`), sufficiency of
   finite dimensionality or nonempty interior (`ProperCone.isDuallyCompact_of_finiteDimensional`,
   `ProperCone.isDuallyCompact_of_interior_nonempty`), the infinite-dimensional empty-interior
   cone `Optimization.l2HyperplaneCone` in `ℓ²(ℕ)`, and equivalence of weak-* and norm convergence
   to `0` (`ProperCone.IsDuallyCompact.tendsto_weakStar_zero_iff_tendsto_norm_zero`).
4. **RCQ implies BAKKT/KKT under dual compactness and concrete witnesses**:
   `Optimization.satisfiesBAKKT_and_satisfiesKKT_of_satisfiesRCQ`,
   `Optimization.isStrictCQ_satisfiesRCQ`, the infinite-dimensional `ℓ²(ℕ)` joint witness
   `Optimization.l2HyperplaneCone_joint_witness`, and a planar `ℝ³₊` example satisfying BAKKT/KKT
   while violating RCQ (`Optimization.not_satisfiesRCQ_example313`).

## Main declarations

- `Optimization.SatisfiesBAKKT.satisfiesKKT`, `Optimization.satisfiesBAKKT_iff_satisfiesKKT`,
  `Optimization.isStrictCQ_satisfiesBAKKT`.
- `Optimization.SatisfiesRCQ`, `Optimization.satisfiesRCQ_iff_range_add_conic_eq_univ`,
  `Optimization.satisfiesRCQ_iff_range_add_pointedCone_hull_eq_univ`,
  `Optimization.satisfiesRCQ_iff_range_add_convexCone_hull_eq_univ`,
  `Optimization.satisfiesRCQ_iff_exists_fderiv_mem_neg_interior`.
- `ProperCone.dualDominatedSet`, `ProperCone.mem_dualDominatedSet_iff_sSup`,
  `ProperCone.IsDuallyCompact`, `ProperCone.isDuallyCompact_iff_exists_finset`,
  `ProperCone.isDuallyCompact_iff_locallyCompactSpace_weakStar`,
  `ProperCone.isDuallyCompact_of_finiteDimensional`,
  `ProperCone.isDuallyCompact_of_interior_nonempty`,
  `ProperCone.IsDuallyCompact.tendsto_weakStar_zero_iff_tendsto_norm_zero`,
  `Optimization.l2HyperplaneCone`, `Optimization.not_finiteDimensional_l2`,
  `Optimization.interior_l2HyperplaneCone_eq_empty`,
  `Optimization.isDuallyCompact_l2HyperplaneCone`.
- `Optimization.satisfiesBAKKT_of_satisfiesRCQ`, `Optimization.satisfiesKKT_of_satisfiesRCQ`,
  `Optimization.satisfiesBAKKT_and_satisfiesKKT_of_satisfiesRCQ`,
  `Optimization.isStrictCQ_satisfiesRCQ`, `Optimization.l2WitnessObj`, `Optimization.l2WitnessCon`,
  `Optimization.l2HyperplaneCone_joint_witness`, `Optimization.example313Obj`,
  `Optimization.example313Con`, `Optimization.contDiff_example313Obj`,
  `Optimization.contDiff_example313Con`, `Optimization.ccvpFeasibleSet_example313Con`,
  `Optimization.isMinOn_example313`, `Optimization.isWeaklyEfficient_example313`,
  `Optimization.satisfiesKKT_example313`, `Optimization.satisfiesBAKKT_example313`,
  `Optimization.not_satisfiesRCQ_example313`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1902.07416v1`, Section 3,
`\label{Section3}`):
- Lines 331–342 (`\label{BAKKT-Theorem}`): `Optimization.SatisfiesBAKKT.satisfiesKKT`,
  `Optimization.satisfiesBAKKT_iff_satisfiesKKT`, `Optimization.isStrictCQ_satisfiesBAKKT`.
- Lines 348–352 (Definition 3.8): `Optimization.SatisfiesRCQ`, `Optimization.satisfiesRCQ_def`,
  `Optimization.satisfiesRCQ_iff`.
- Lines 353–361 (Remark 3.9, `\label{RCQ}`):
  `Optimization.satisfiesRCQ_iff_range_add_conic_eq_univ`,
  `Optimization.satisfiesRCQ_iff_range_add_pointedCone_hull_eq_univ`,
  `Optimization.satisfiesRCQ_iff_range_add_convexCone_hull_eq_univ`,
  `Optimization.satisfiesRCQ_iff_exists_fderiv_mem_neg_interior`.
- Lines 363–374 (Definition 3.10): `ProperCone.dualDominatedSet`,
  `ProperCone.mem_dualDominatedSet_iff_sSup`, `ProperCone.IsDuallyCompact`.
- Lines 376–399 (`\label{Remark-dually-compact}`):
  `ProperCone.isDuallyCompact_iff_exists_finset`,
  `ProperCone.isDuallyCompact_iff_locallyCompactSpace_weakStar`,
  `ProperCone.isDuallyCompact_of_finiteDimensional`,
  `ProperCone.isDuallyCompact_of_interior_nonempty`, `Optimization.l2HyperplaneCone`,
  `Optimization.not_finiteDimensional_l2`, `Optimization.interior_l2HyperplaneCone_eq_empty`,
  `Optimization.isDuallyCompact_l2HyperplaneCone`,
  `ProperCone.IsDuallyCompact.tendsto_weakStar_zero_iff_tendsto_norm_zero`.
- Lines 401–430 (`\label{MFCQ-AKKT}`): `Optimization.satisfiesBAKKT_of_satisfiesRCQ`,
  `Optimization.satisfiesKKT_of_satisfiesRCQ`,
  `Optimization.satisfiesBAKKT_and_satisfiesKKT_of_satisfiesRCQ`,
  `Optimization.isStrictCQ_satisfiesRCQ`, `Optimization.l2WitnessObj`, `Optimization.l2WitnessCon`,
  `Optimization.l2HyperplaneCone_joint_witness`.
- Lines 432–449 (Example 3.13): `Optimization.example313Obj`, `Optimization.example313Con`,
  `Optimization.contDiff_example313Obj`, `Optimization.contDiff_example313Con`,
  `Optimization.ccvpFeasibleSet_example313Con`, `Optimization.isMinOn_example313`,
  `Optimization.isWeaklyEfficient_example313`, `Optimization.satisfiesKKT_example313`,
  `Optimization.satisfiesBAKKT_example313`, `Optimization.not_satisfiesRCQ_example313`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_1902_07416

namespace Optimization

/-! ### Bounded AKKT implies KKT -/

private lemma exists_weakStar_cluster_of_isBounded {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {Θ : ProperCone ℝ Y}
    {μSeq : ℕ → StrongDual ℝ Y} (hμ : ∀ k, μSeq k ∈ Θ.strongDual)
    (hbdd : Bornology.IsBounded (Set.range μSeq)) :
    ∃ (M : ℝ) (𝓕 : Filter ℕ) (μ : StrongDual ℝ Y),
      0 ≤ M ∧ (∀ k, ‖μSeq k‖ ≤ M) ∧ 𝓕.NeBot ∧ 𝓕 ≤ atTop ∧ μ ∈ Θ.strongDual ∧
      Tendsto (fun k ↦ WeakDual.toStrongDual.symm (μSeq k)) 𝓕
        (𝓝 (WeakDual.toStrongDual.symm μ)) := by
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ Y)).mp hbdd
  let M : ℝ := max M₀ 0
  have hnorm : ∀ k, ‖μSeq k‖ ≤ M := fun k ↦ by
    have hk : μSeq k ∈ Metric.closedBall (0 : StrongDual ℝ Y) M₀ := hM₀ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hk; exact hk.trans (le_max_left M₀ 0)
  let φ : ℕ → WeakDual ℝ Y := fun k ↦ WeakDual.toStrongDual.symm (μSeq k)
  let K_w : Set (WeakDual ℝ Y) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) M
  have hmap_le : Filter.map φ atTop ≤ 𝓟 K_w := by
    rw [Filter.le_principal_iff, Filter.mem_map]; refine Filter.Eventually.of_forall fun k ↦ ?_
    change WeakDual.toStrongDual (φ k) ∈ Metric.closedBall (0 : StrongDual ℝ Y) M
    simp only [φ, LinearEquiv.apply_symm_apply, Metric.mem_closedBall, dist_zero_right]
    exact hnorm k
  obtain ⟨μ_w, _, hcl⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ Y) M) hmap_le
  let 𝓕 : Filter ℕ := Filter.comap φ (𝓝 μ_w) ⊓ atTop
  have h𝓕_ne : 𝓕.NeBot := by
    rw [Filter.neBot_iff]; intro hbot
    obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_inf_iff.mp (Filter.empty_mem_iff_bot.mpr hbot)
    obtain ⟨U, hU, hUS⟩ := Filter.mem_comap.mp hS
    have hTUc : φ ⁻¹' Uᶜ ∈ (atTop : Filter ℕ) := Filter.mem_of_superset hT fun k hk hkU ↦
      Set.eq_empty_iff_forall_notMem.mp hST.symm k ⟨hUS hkU, hk⟩
    have h1 : U ∩ Uᶜ ∈ 𝓝 μ_w ⊓ Filter.map φ atTop := Filter.inter_mem_inf hU hTUc
    rw [Set.inter_compl_self] at h1
    exact hcl.ne (Filter.empty_mem_iff_bot.mp h1)
  let μ : StrongDual ℝ Y := WeakDual.toStrongDual μ_w
  have htend : Tendsto φ 𝓕 (𝓝 (WeakDual.toStrongDual.symm μ)) := by
    simpa [μ] using tendsto_comap.mono_left (inf_le_left : 𝓕 ≤ Filter.comap φ (𝓝 μ_w))
  exact ⟨M, 𝓕, μ, le_max_right M₀ 0, hnorm, h𝓕_ne, inf_le_right,
    @ProperCone.mem_strongDual_of_tendsto_weakStar ℕ Y _ _ Θ 𝓕 h𝓕_ne μSeq μ hμ htend, htend⟩

private lemma tendsto_eval_fderiv_and_apply_of_norm_le {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : EuclideanSpace ℝ (Fin n) → Y}
    {xBar : EuclideanSpace ℝ (Fin n)} (hg : ContDiff ℝ 1 g)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {μSeq : ℕ → StrongDual ℝ Y} {M : ℝ}
    (hx : Tendsto xSeq atTop (𝓝 xBar)) (hM_nonneg : 0 ≤ M) (hnorm : ∀ k, ‖μSeq k‖ ≤ M) :
    Tendsto (fun k ↦ μSeq k (g xBar) - μSeq k (g (xSeq k))) atTop (𝓝 0) ∧
      ∀ d : EuclideanSpace ℝ (Fin n),
        Tendsto (fun k ↦ μSeq k (fderiv ℝ g xBar d) - μSeq k (fderiv ℝ g (xSeq k) d))
          atTop (𝓝 0) := by
  refine ⟨?_, fun d ↦ ?_⟩
  · have hg_tend : Tendsto (fun k ↦ g xBar - g (xSeq k)) atTop (𝓝 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds (x := g xBar)).sub ((hg.continuous.tendsto xBar).comp hx)
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa [mul_zero] using hg_tend.norm.const_mul M)
    rw [← map_sub]
    exact ((μSeq k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hnorm k) (norm_nonneg _))
  · have hdf_tend : Tendsto (fun k ↦ fderiv ℝ g xBar - fderiv ℝ g (xSeq k)) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := fderiv ℝ g xBar)).sub
        (((hg.continuous_fderiv one_ne_zero).tendsto xBar).comp hx)
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa [zero_mul, mul_zero] using (hdf_tend.norm.mul_const ‖d‖).const_mul M)
    rw [← map_sub, show fderiv ℝ g xBar d - fderiv ℝ g (xSeq k) d =
      (fderiv ℝ g xBar - fderiv ℝ g (xSeq k)) d by simp]
    exact ((μSeq k).le_opNorm _).trans <|
      (mul_le_mul_of_nonneg_right (hnorm k) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ((fderiv ℝ g xBar - fderiv ℝ g (xSeq k)).le_opNorm d) hM_nonneg)

/-- If `g` is continuously Fréchet differentiable (`ContDiff ℝ 1 g`), then every point `xBar`
satisfying the bounded approximate Karush–Kuhn–Tucker condition (`SatisfiesBAKKT`) satisfies the
Karush–Kuhn–Tucker condition (`SatisfiesKKT`), without any separability or finite-dimensionality
assumption on the normed space `Y`. -/
theorem SatisfiesBAKKT.satisfiesKKT {n m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 1 g) (h : SatisfiesBAKKT f g Θ xBar) : SatisfiesKKT f g Θ xBar := by
  obtain ⟨hxBar, lam, xSeq, μSeq, hlam, hsum, hμ, hx, hstat, hcomp, hbdd⟩ :=
    satisfiesBAKKT_iff.mp h
  obtain ⟨M, 𝓕, μ, hM_nonneg, hnorm, h𝓕_ne, h𝓕_le, hμ_mem, htend⟩ :=
    exists_weakStar_cluster_of_isBounded hμ hbdd
  have : 𝓕.NeBot := h𝓕_ne
  obtain ⟨hdiff_g, hdiff_df⟩ := tendsto_eval_fderiv_and_apply_of_norm_le hg hx hM_nonneg hnorm
  let v₀ : EuclideanSpace ℝ (Fin n) := ∑ i, lam i • gradient (fun x ↦ f x i) xBar
  have hcomp_bar : Tendsto (fun k ↦ μSeq k (g xBar)) atTop (𝓝 0) := by
    simpa [sub_add_cancel] using hdiff_g.add hcomp
  have hcomp_w : Tendsto (fun k ↦ μSeq k (g xBar)) 𝓕 (𝓝 (μ (g xBar))) :=
    ((WeakDual.eval_continuous (𝕜 := ℝ) (g xBar)).tendsto
      (WeakDual.toStrongDual.symm μ)).comp htend
  have hμ_gxBar : μ (g xBar) = 0 := tendsto_nhds_unique hcomp_w (hcomp_bar.mono_left h𝓕_le)
  have hstat_bar : fderivAdj g xBar μ + v₀ = 0 := by
    refine ext_inner_right ℝ fun d ↦ ?_
    rw [inner_zero_left, inner_add_left, inner_fderivAdj_left]
    have hinner_seq :
        Tendsto (fun k ↦ μSeq k (fderiv ℝ g (xSeq k) d) + ⟪v₀, d⟫_ℝ) atTop (𝓝 0) := by
      refine (show Tendsto (fun k ↦ ⟪fderivAdj g (xSeq k) (μSeq k) + v₀, d⟫_ℝ) atTop (𝓝 0) by
        simpa using hstat.inner (tendsto_const_nhds (x := d))).congr fun k ↦ ?_
      rw [inner_add_left, inner_fderivAdj_left]
    have hbar_seq : Tendsto (fun k ↦ μSeq k (fderiv ℝ g xBar d) + ⟪v₀, d⟫_ℝ) atTop (𝓝 0) := by
      have hadd := (hdiff_df d).add hinner_seq
      rw [add_zero] at hadd
      exact hadd.congr fun k ↦ by ring
    have hw_seq :
        Tendsto (fun k ↦ μSeq k (fderiv ℝ g xBar d) + ⟪v₀, d⟫_ℝ) 𝓕
          (𝓝 (μ (fderiv ℝ g xBar d) + ⟪v₀, d⟫_ℝ)) :=
      (((WeakDual.eval_continuous (𝕜 := ℝ) (fderiv ℝ g xBar d)).tendsto
        (WeakDual.toStrongDual.symm μ)).comp htend).add tendsto_const_nhds
    exact tendsto_nhds_unique hw_seq (hbar_seq.mono_left h𝓕_le)
  exact satisfiesKKT_iff.mpr ⟨hxBar, lam, μ, hlam, hμ_mem, hsum, hstat_bar, hμ_gxBar⟩

/-- When `g` is continuously Fréchet differentiable (`ContDiff ℝ 1 g`), the bounded approximate KKT
condition (`SatisfiesBAKKT`) is equivalent to the KKT condition (`SatisfiesKKT`). -/
theorem satisfiesBAKKT_iff_satisfiesKKT {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)} (hg : ContDiff ℝ 1 g) :
    SatisfiesBAKKT f g Θ xBar ↔ SatisfiesKKT f g Θ xBar :=
  ⟨fun h ↦ h.satisfiesKKT hg, SatisfiesKKT.satisfiesBAKKT⟩

/-- For continuously Fréchet differentiable `g`, `SatisfiesBAKKT f g Θ` is a strict constraint
qualification (`IsStrictCQ`) for `(f, g, Θ)`. -/
theorem isStrictCQ_satisfiesBAKKT {n m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} (hg : ContDiff ℝ 1 g) : IsStrictCQ f g Θ (SatisfiesBAKKT f g Θ) :=
  isStrictCQ_iff.mpr fun _ _ _ hbakkt ↦ hbakkt.satisfiesKKT hg

/-! ### Robinson constraint qualification (RCQ) and characterizations -/

/-- A feasible point `xBar` satisfies the Robinson constraint qualification (RCQ) for `(g, Θ)` if
`(0 : Y)` belongs to the topological interior of
`{g xBar} + Set.range (fderiv ℝ g xBar) + (Θ : Set Y)`. -/
def SatisfiesRCQ {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ ccvpFeasibleSet g Θ ∧
    (0 : Y) ∈ interior ({g xBar} + Set.range (fderiv ℝ g xBar) + (Θ : Set Y))

/-- Definitional unfolding of `Optimization.SatisfiesRCQ`. -/
theorem satisfiesRCQ_def {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin n) → Y) (Θ : ProperCone ℝ Y)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    SatisfiesRCQ g Θ xBar = (xBar ∈ ccvpFeasibleSet g Θ ∧
      (0 : Y) ∈ interior ({g xBar} + Set.range (fderiv ℝ g xBar) + (Θ : Set Y))) := rfl

@[simp, grind =]
theorem satisfiesRCQ_iff {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)} :
    SatisfiesRCQ g Θ xBar ↔ xBar ∈ ccvpFeasibleSet g Θ ∧
      (0 : Y) ∈ interior ({g xBar} + Set.range (fderiv ℝ g xBar) + (Θ : Set Y)) := Iff.rfl

/-- Feasibility projection for `Optimization.SatisfiesRCQ`. -/
theorem SatisfiesRCQ.mem_feasible {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : SatisfiesRCQ g Θ xBar) : xBar ∈ ccvpFeasibleSet g Θ := h.1

private lemma conicSet_eq_pointedCone_and_convexCone_hull {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] {S : Set Y} (hconv : Convex ℝ S) (h0 : (0 : Y) ∈ S) :
    {w : Y | ∃ (t : ℝ) (v : Y), 0 ≤ t ∧ v ∈ S ∧ w = t • v} = (PointedCone.hull ℝ S : Set Y) ∧
    {w : Y | ∃ (t : ℝ) (v : Y), 0 ≤ t ∧ v ∈ S ∧ w = t • v} = (ConvexCone.hull ℝ S : Set Y) := by
  let C₀ : Set Y := {w : Y | ∃ (t : ℝ) (v : Y), 0 ≤ t ∧ v ∈ S ∧ w = t • v}
  have hC₀_zero : (0 : Y) ∈ C₀ := ⟨0, 0, le_rfl, h0, (zero_smul ℝ 0).symm⟩
  have hC₀_comb : ∀ x ∈ C₀, ∀ y ∈ C₀, ∀ a : ℝ, 0 ≤ a → ∀ b : ℝ, 0 ≤ b → a • x + b • y ∈ C₀ := by
    rintro _ ⟨t₁, v₁, ht₁, hv₁, rfl⟩ _ ⟨t₂, v₂, ht₂, hv₂, rfl⟩ a ha b hb
    let s := a * t₁ + b * t₂
    have hs : 0 ≤ s := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
    rcases hs.eq_or_lt with hs0 | hs_pos
    · have hat₁ : a * t₁ = 0 := le_antisymm (by linarith [mul_nonneg hb ht₂]) (mul_nonneg ha ht₁)
      have hbt₂ : b * t₂ = 0 := le_antisymm (by linarith [mul_nonneg ha ht₁]) (mul_nonneg hb ht₂)
      rw [smul_smul, smul_smul, hat₁, hbt₂, zero_smul, zero_smul, add_zero]; exact hC₀_zero
    · refine ⟨s, (a * t₁ / s) • v₁ + (b * t₂ / s) • v₂, hs, ?_, ?_⟩
      · refine hconv hv₁ hv₂ (div_nonneg (mul_nonneg ha ht₁) hs_pos.le)
          (div_nonneg (mul_nonneg hb ht₂) hs_pos.le) ?_
        rw [← add_div, div_self hs_pos.ne']
      · have h1 : s * (a * t₁ / s) = a * t₁ := mul_div_cancel₀ _ hs_pos.ne'
        have h2 : s * (b * t₂ / s) = b * t₂ := mul_div_cancel₀ _ hs_pos.ne'
        simp only [smul_add, smul_smul, h1, h2]
  let P₀ : PointedCone ℝ Y := PointedCone.ofConeComb C₀ ⟨0, hC₀_zero⟩ hC₀_comb
  have hP_le : PointedCone.hull ℝ S ≤ P₀ :=
    Submodule.span_le.mpr fun v hv ↦ ⟨1, v, zero_le_one, hv, (one_smul ℝ v).symm⟩
  refine ⟨Set.Subset.antisymm (fun w ⟨t, v, ht, hv, hw⟩ ↦ hw ▸
    Submodule.smul_mem (PointedCone.hull ℝ S) (⟨t, ht⟩ : ℝ≥0) (PointedCone.subset_hull hv))
    hP_le, ?_⟩
  ext w; rw [SetLike.mem_coe, ConvexCone.mem_hull_of_convex hconv]
  refine ⟨?_, fun ⟨r, hr, v, hv, hw⟩ ↦ ⟨r, v, hr.le, hv, hw.symm⟩⟩
  rintro ⟨t, v, ht, hv, rfl⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact ⟨1, zero_lt_one, 0, h0, by simp⟩
  · exact ⟨t, ht_pos, v, hv, rfl⟩

private lemma ball_subset_rcqSet_of_ball_two_mul_subset_closure {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hx : xBar ∈ ccvpFeasibleSet g Θ) {R₀ η : ℝ} (hη : 0 < η)
    (hball : Metric.ball (0 : Y) (2 * η) ⊆
      closure {y : Y | ∃ d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∃ θ ∈ (Θ : Set Y) ∩ Metric.closedBall (0 : Y) R₀,
        ∃ t ∈ Set.Icc (0 : ℝ) 1, y = fderiv ℝ g xBar d + θ + t • g xBar}) :
    Metric.ball (0 : Y) η ⊆ {g xBar} + Set.range (fderiv ℝ g xBar) + (Θ : Set Y) := by
  let A := fderiv ℝ g xBar
  let D : Set Y := {y : Y | ∃ d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∃ θ ∈ (Θ : Set Y) ∩ Metric.closedBall (0 : Y) R₀,
    ∃ t ∈ Set.Icc (0 : ℝ) 1, y = A d + θ + t • g xBar}
  have hstep : ∀ (k : ℕ) (r : Y), ‖r‖ < (2⁻¹ : ℝ) ^ k * η →
      ∃ d : EuclideanSpace ℝ (Fin n), ∃ θ : Y, ∃ t : ℝ,
        ‖d‖ ≤ 1 ∧ θ ∈ Θ ∧ ‖θ‖ ≤ R₀ ∧ 0 ≤ t ∧ t ≤ 1 ∧
        ‖r - (2⁻¹ : ℝ) ^ (k + 1) • (A d + θ + t • g xBar)‖ < (2⁻¹ : ℝ) ^ (k + 1) * η := by
    intro k r hr
    let u : Y := (2 : ℝ) ^ (k + 1) • r
    have hu_mem : u ∈ closure D := hball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        (2 : ℝ) ^ (k + 1) * ‖r‖ < (2 : ℝ) ^ (k + 1) * ((2⁻¹ : ℝ) ^ k * η) :=
          mul_lt_mul_of_pos_left hr (by positivity)
        _ = 2 * ((2 : ℝ) * 2⁻¹) ^ k * η := by rw [pow_succ', mul_pow]; ring
        _ = 2 * η := by norm_num
    obtain ⟨_, ⟨d, hd, θ, ⟨hθ_cone, hθ_ball⟩, t, ⟨ht0, ht1⟩, rfl⟩, hwu⟩ :=
      Metric.mem_closure_iff.mp hu_mem η hη
    rw [Metric.mem_closedBall, dist_zero_right] at hd hθ_ball
    refine ⟨d, θ, t, hd, hθ_cone, hθ_ball, ht0, ht1, ?_⟩
    have hid : r - (2⁻¹ : ℝ) ^ (k + 1) • (A d + θ + t • g xBar) =
        (2⁻¹ : ℝ) ^ (k + 1) • (u - (A d + θ + t • g xBar)) := by
      rw [smul_sub, smul_smul, show (2⁻¹ : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 by
        rw [← mul_pow]; norm_num, one_smul]
    rw [hid, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    exact mul_lt_mul_of_pos_left hwu (by positivity)
  intro y₀ hy₀
  rw [Metric.mem_ball, dist_zero_right] at hy₀
  let stepChoice (k : ℕ) (r : {v : Y // ‖v‖ < (2⁻¹ : ℝ) ^ k * η}) :
      EuclideanSpace ℝ (Fin n) × Y × ℝ × {v : Y // ‖v‖ < (2⁻¹ : ℝ) ^ (k + 1) * η} :=
    let h := hstep k r.1 r.2
    let d := Classical.choose h
    let h1 := Classical.choose_spec h
    let θ := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let t := Classical.choose h2
    let h3 := Classical.choose_spec h2
    (d, θ, t, ⟨r.1 - (2⁻¹ : ℝ) ^ (k + 1) • (A d + θ + t • g xBar), h3.2.2.2.2.2⟩)
  let remSeq : ∀ k : ℕ, {v : Y // ‖v‖ < (2⁻¹ : ℝ) ^ k * η} :=
    Nat.rec ⟨y₀, by simpa using hy₀⟩ fun k rk ↦ (stepChoice k rk).2.2.2
  let dSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (stepChoice k (remSeq k)).1
  let θSeq : ℕ → Y := fun k ↦ (stepChoice k (remSeq k)).2.1
  let tSeq : ℕ → ℝ := fun k ↦ (stepChoice k (remSeq k)).2.2.1
  have hspec : ∀ k : ℕ, ‖dSeq k‖ ≤ 1 ∧ θSeq k ∈ Θ ∧ ‖θSeq k‖ ≤ R₀ ∧ 0 ≤ tSeq k ∧ tSeq k ≤ 1 ∧
      (remSeq (k + 1)).1 =
        (remSeq k).1 - (2⁻¹ : ℝ) ^ (k + 1) • (A (dSeq k) + θSeq k + tSeq k • g xBar) := fun k ↦
    let h3 := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hstep k (remSeq k).1 (remSeq k).2)))
    ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, rfl⟩
  let α : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ (k + 1)
  have hα_nonneg : ∀ k, 0 ≤ α k := fun _ ↦ by positivity
  have hα_hasSum : HasSum α 1 := (hasSum_geometric_two' (1 : ℝ)).congr_fun fun k ↦ by
    dsimp only [α]; rw [div_div, ← pow_succ', one_div, inv_pow]
  have hα_summable : Summable α := hα_hasSum.summable
  have hsum_d : Summable (fun k ↦ α k • dSeq k) := hα_summable.of_norm_bounded fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hα_nonneg k)]
    exact mul_le_of_le_one_right (hα_nonneg k) (hspec k).1
  have hsum_θ : Summable (fun k ↦ α k • θSeq k) :=
    (hα_summable.mul_right R₀).of_norm_bounded fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hα_nonneg k)]
      exact mul_le_mul_of_nonneg_left (hspec k).2.2.1 (hα_nonneg k)
  have hsum_t : Summable (fun k ↦ α k * tSeq k) := hα_summable.of_norm_bounded fun k ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (hα_nonneg k) (hspec k).2.2.2.1)]
    exact mul_le_of_le_one_right (hα_nonneg k) (hspec k).2.2.2.2.1
  let dBar : EuclideanSpace ℝ (Fin n) := ∑' k, α k • dSeq k
  let θBar : Y := ∑' k, α k • θSeq k
  let tBar : ℝ := ∑' k, α k * tSeq k
  have hθBar_mem : θBar ∈ Θ := by
    refine Θ.isClosed.mem_of_tendsto hsum_θ.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N ↦ ?_)
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]; exact Θ.add_mem ih (Θ.smul_mem (hspec N).2.1 (hα_nonneg N))
  have htBar_le : tBar ≤ 1 :=
    (hsum_t.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right (hα_nonneg k) (hspec k).2.2.2.2.1)
      hα_summable).trans_eq hα_hasSum.tsum_eq
  have hcomb_hasSum : HasSum (fun k ↦ α k • (A (dSeq k) + θSeq k + tSeq k • g xBar))
      (A dBar + θBar + tBar • g xBar) := by
    have hA : HasSum (fun k ↦ α k • A (dSeq k)) (A dBar) :=
      (A.hasSum hsum_d.hasSum).congr_fun fun k ↦ (map_smul A (α k) (dSeq k)).symm
    have ht : HasSum (fun k ↦ α k • (tSeq k • g xBar)) (tBar • g xBar) :=
      (hsum_t.hasSum.smul_const (g xBar)).congr_fun fun k ↦ (mul_smul (α k) (tSeq k) (g xBar)).symm
    exact ((hA.add hsum_θ.hasSum).add ht).congr_fun fun _ ↦ by rw [smul_add, smul_add]
  have htele : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, α k • (A (dSeq k) + θSeq k + tSeq k • g xBar) =
        y₀ - (remSeq N).1 := fun N ↦ by
    induction N with
    | zero => change 0 = y₀ - y₀; simp
    | succ N ih => rw [Finset.sum_range_succ, ih, (hspec N).2.2.2.2.2]; dsimp only [α]; abel
  have hrem_tend : Tendsto (fun N ↦ (remSeq N).1) atTop (𝓝 0) := by
    have hp : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    exact squeeze_zero_norm (fun N ↦ (remSeq N).2.le) (by simpa [zero_mul] using hp.mul_const η)
  have hpart_tend :
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k • (A (dSeq k) + θSeq k + tSeq k • g xBar))
        atTop (𝓝 y₀) :=
    (show Tendsto (fun N ↦ y₀ - (remSeq N).1) atTop (𝓝 y₀) by
      simpa [sub_zero] using (tendsto_const_nhds (x := y₀)).sub hrem_tend).congr
      fun N ↦ (htele N).symm
  have hy₀_eq : y₀ = A dBar + θBar + tBar • g xBar :=
    tendsto_nhds_unique hpart_tend hcomb_hasSum.tendsto_sum_nat
  rw [show y₀ = g xBar + A dBar + (θBar + (1 - tBar) • (-g xBar)) by
    rw [hy₀_eq, smul_neg, sub_smul, one_smul]; abel]
  exact Set.add_mem_add (Set.add_mem_add (Set.mem_singleton _) ⟨dBar, rfl⟩)
    (Θ.add_mem hθBar_mem (Θ.smul_mem (mem_ccvpFeasibleSet_iff.mp hx) (sub_nonneg.mpr htBar_le)))

/-- In a real Banach space `Y`, at any feasible point `xBar ∈ ccvpFeasibleSet g Θ`, the Robinson
constraint qualification (`SatisfiesRCQ`) is equivalent to the conic surjectivity condition
`Set.range (fderiv ℝ g xBar) + {t • v | 0 ≤ t, v ∈ Θ + {g xBar}} = Set.univ`. -/
theorem satisfiesRCQ_iff_range_add_conic_eq_univ {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : xBar ∈ ccvpFeasibleSet g Θ) :
    SatisfiesRCQ g Θ xBar ↔
      Set.range (fderiv ℝ g xBar) +
        {w : Y | ∃ (t : ℝ) (v : Y), 0 ≤ t ∧ v ∈ (Θ : Set Y) + {g xBar} ∧ w = t • v} =
        Set.univ := by
  let A := fderiv ℝ g xBar
  let C₀ : Set Y := {w : Y | ∃ (t : ℝ) (v : Y), 0 ≤ t ∧ v ∈ (Θ : Set Y) + {g xBar} ∧ w = t • v}
  refine ⟨fun hrcq ↦ ?_, fun hsurj ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (satisfiesRCQ_iff.mp hrcq).2)
    refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
    let s : ℝ := 2 * ‖y‖ / r + 1
    have hs : 0 < s := by positivity
    have hmem : s⁻¹ • y ∈ ({g xBar} + Set.range A) + (Θ : Set Y) := hball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
        inv_mul_lt_iff₀ hs]
      have hlt : 2 * ‖y‖ < r * s := by
        dsimp only [s]; rw [mul_add, mul_div_cancel₀ _ hr.ne', mul_one]; linarith
      linarith [norm_nonneg y]
    obtain ⟨_, ⟨g₀, hg₀, _, ⟨d, rfl⟩, rfl⟩, θ, hθ, hsy⟩ := Set.mem_add.mp hmem
    dsimp only at hsy
    rw [Set.mem_singleton_iff.mp hg₀] at hsy
    rw [show y = A (s • d) + s • (θ + g xBar) by
      rw [← smul_inv_smul₀ hs.ne' y, ← hsy, smul_add, smul_add, smul_add, map_smul]; abel]
    exact Set.add_mem_add ⟨s • d, rfl⟩
      ⟨s, θ + g xBar, hs.le, Set.add_mem_add hθ (Set.mem_singleton _), rfl⟩
  · refine satisfiesRCQ_iff.mpr ⟨hx, ?_⟩
    let R₀ : ℝ := ‖g xBar‖ + 1
    let D : Set Y := {y : Y | ∃ d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∃ θ ∈ (Θ : Set Y) ∩ Metric.closedBall (0 : Y) R₀,
      ∃ t ∈ Set.Icc (0 : ℝ) 1, y = A d + θ + t • g xBar}
    have h0D : (0 : Y) ∈ D := ⟨0, by simp, -g xBar, ⟨mem_ccvpFeasibleSet_iff.mp hx, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg]; dsimp [R₀]; linarith⟩,
      1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    have hconvD : Convex ℝ D := by
      rintro _ ⟨d₁, hd₁, θ₁, ⟨hθ₁_c, hθ₁_b⟩, t₁, ht₁, rfl⟩
        _ ⟨d₂, hd₂, θ₂, ⟨hθ₂_c, hθ₂_b⟩, t₂, ht₂, rfl⟩ a b ha hb hab
      refine ⟨a • d₁ + b • d₂, convex_closedBall 0 1 hd₁ hd₂ ha hb hab,
        a • θ₁ + b • θ₂, ⟨Θ.convex hθ₁_c hθ₂_c ha hb hab,
          convex_closedBall 0 R₀ hθ₁_b hθ₂_b ha hb hab⟩,
        a * t₁ + b * t₂, convex_Icc 0 1 ht₁ ht₂ ha hb hab, ?_⟩
      rw [map_add, map_smul, map_smul, add_smul, mul_smul, mul_smul, smul_add, smul_add, smul_add,
        smul_add]; abel
    have habsD : ∀ y : Y, ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → c⁻¹ • y ∈ D := by
      intro y
      obtain ⟨_, ⟨d, rfl⟩, _, ⟨s, v, hs, hv, rfl⟩, hy_eq⟩ :=
        Set.mem_add.mp (hsurj.symm ▸ Set.mem_univ y)
      obtain ⟨θ, hθ, _, hg₀, rfl⟩ := Set.mem_add.mp hv
      rw [Set.mem_singleton_iff.mp hg₀] at hy_eq
      let c₀ : ℝ := 1 + ‖d‖ + s + s * ‖θ‖
      have hc₀_ge : 1 ≤ c₀ := by
        dsimp only [c₀]; linarith [norm_nonneg d, mul_nonneg hs (norm_nonneg θ)]
      have hc₀_pos : 0 < c₀ := zero_lt_one.trans_le hc₀_ge
      have hc₀_mem : c₀⁻¹ • y ∈ D := by
        refine ⟨c₀⁻¹ • d, ?_, (s / c₀) • θ, ⟨Θ.smul_mem hθ (div_nonneg hs hc₀_pos.le), ?_⟩,
          s / c₀, ⟨div_nonneg hs hc₀_pos.le,
            div_le_one_of_le₀
              (by dsimp [c₀]; linarith [norm_nonneg d, mul_nonneg hs (norm_nonneg θ)])
              hc₀_pos.le⟩, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hc₀_pos.le), inv_mul_le_iff₀ hc₀_pos, mul_one]
          dsimp only [c₀]; linarith [mul_nonneg hs (norm_nonneg θ)]
        · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_nonneg hs hc₀_pos.le), div_mul_eq_mul_div]
          have hle1 : s * ‖θ‖ / c₀ ≤ 1 :=
            div_le_one_of_le₀ (by dsimp [c₀]; linarith [norm_nonneg d]) hc₀_pos.le
          dsimp only [R₀]; linarith [norm_nonneg (g xBar)]
        · dsimp only [A]
          rw [← hy_eq, smul_add, smul_add, map_smul, div_eq_inv_mul, mul_smul, add_assoc,
            smul_add, mul_smul]
      refine ⟨c₀, hc₀_ge, fun c hc ↦ ?_⟩
      have hc_pos : 0 < c := hc₀_pos.trans_le hc
      have hsc : c₀ / c * c₀⁻¹ = c⁻¹ := by field_simp
      rw [show c⁻¹ • y = (c₀ / c) • (c₀⁻¹ • y) + (1 - c₀ / c) • (0 : Y) by
        rw [smul_zero, add_zero, smul_smul, hsc]]
      exact hconvD hc₀_mem h0D (div_nonneg hc₀_pos.le hc_pos.le)
        (sub_nonneg.mpr (div_le_one_of_le₀ hc hc_pos.le)) (add_sub_cancel _ _)
    let E : Set Y := D ∩ -D
    have hconvE : Convex ℝ E := hconvD.inter hconvD.neg
    have hsymm_clE : ∀ z ∈ closure E, -z ∈ closure E := fun z hz ↦ by
      have hsub : E ⊆ (fun a : Y ↦ -a) ⁻¹' closure E := fun w hw ↦
        Set.mem_preimage.mpr (subset_closure ⟨Set.mem_neg.mp hw.2, by simp [hw.1]⟩)
      exact Set.mem_preimage.mp (closure_minimal hsub (isClosed_closure.preimage continuous_neg) hz)
    let fSet : ℕ → Set Y := fun k ↦ ((k : ℝ) + 1) • closure E
    have hf_closed : ∀ k, IsClosed (fSet k) := fun k ↦ by
      let e : Y ≃ₜ Y := Homeomorph.smulOfNeZero ((k : ℝ) + 1) (by positivity)
      rw [show fSet k = e '' closure E by ext w; simp [fSet, e]]
      exact e.isClosedMap _ isClosed_closure
    have hf_cover : (⋃ k, fSet k) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun y ↦ Set.mem_iUnion.mpr ?_
      obtain ⟨c₁, _, hmem₁⟩ := habsD y
      obtain ⟨c₂, _, hmem₂⟩ := habsD (-y)
      let k : ℕ := ⌈max c₁ c₂⌉₊
      have hk_ge : max c₁ c₂ ≤ (k : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
      let c : ℝ := (k : ℝ) + 1
      refine ⟨k, c⁻¹ • y, subset_closure ⟨hmem₁ c ((le_max_left c₁ c₂).trans hk_ge), ?_⟩,
        smul_inv_smul₀ (by positivity) y⟩
      rw [Set.mem_neg, ← smul_neg]
      exact hmem₂ c ((le_max_right c₁ c₂).trans hk_ge)
    obtain ⟨k₀, z₀, hz₀⟩ := nonempty_interior_of_iUnion_of_closed hf_closed hf_cover
    let e₀ : Y ≃ₜ Y := Homeomorph.smulOfNeZero ((k₀ : ℝ) + 1) (by positivity)
    have hz₀' : e₀.symm z₀ ∈ interior (closure E) := by
      rw [show fSet k₀ = e₀ '' closure E by ext w; simp [fSet, e₀], ← e₀.image_interior] at hz₀
      obtain ⟨u, hu, rfl⟩ := hz₀; simpa using hu
    have h0_intE : (0 : Y) ∈ interior (closure E) := by
      have hneg_z : -(e₀.symm z₀) ∈ interior (closure E) :=
        interior_mono (by rintro _ ⟨w, hw, rfl⟩; exact hsymm_clE w hw :
          (Homeomorph.neg Y) '' closure E ⊆ closure E)
          (by rw [← (Homeomorph.neg Y).image_interior]; exact ⟨e₀.symm z₀, hz₀', rfl⟩)
      simpa [smul_neg] using hconvE.closure.interior hz₀' hneg_z
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    obtain ⟨η₀, hη₀, hball₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp
      (interior_mono (closure_mono Set.inter_subset_left) h0_intE))
    have hball_two : Metric.ball (0 : Y) (2 * (η₀ / 2)) ⊆ closure D := by
      rw [mul_div_cancel₀ η₀ (two_ne_zero' ℝ)]; exact hball₀
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨η₀ / 2, half_pos hη₀, ?_⟩)
    exact ball_subset_rcqSet_of_ball_two_mul_subset_closure hx (half_pos hη₀) hball_two

/-- Pointed-cone-hull variant of the Robinson–Ursescu characterization of `SatisfiesRCQ` in a real
Banach space `Y`: at feasible `xBar`, `SatisfiesRCQ g Θ xBar` holds if and only if
`Set.range (fderiv ℝ g xBar) + (PointedCone.hull ℝ ((Θ : Set Y) + {g xBar}) : Set Y) = Set.univ`. -/
theorem satisfiesRCQ_iff_range_add_pointedCone_hull_eq_univ {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : xBar ∈ ccvpFeasibleSet g Θ) :
    SatisfiesRCQ g Θ xBar ↔
      Set.range (fderiv ℝ g xBar) +
        (PointedCone.hull ℝ ((Θ : Set Y) + {g xBar}) : Set Y) = Set.univ := by
  have hconv : Convex ℝ ((Θ : Set Y) + {g xBar}) := Θ.convex.add (convex_singleton (g xBar))
  have h0 : (0 : Y) ∈ (Θ : Set Y) + {g xBar} := by
    rw [show (0 : Y) = (-g xBar) + g xBar by abel]
    exact Set.add_mem_add (mem_ccvpFeasibleSet_iff.mp hx) (Set.mem_singleton _)
  rw [satisfiesRCQ_iff_range_add_conic_eq_univ hx,
    (conicSet_eq_pointedCone_and_convexCone_hull hconv h0).1]

/-- Convex-cone-hull variant of the Robinson–Ursescu characterization of `SatisfiesRCQ` in a real
Banach space `Y`: at feasible `xBar`, `SatisfiesRCQ g Θ xBar` holds if and only if
`Set.range (fderiv ℝ g xBar) + (ConvexCone.hull ℝ ((Θ : Set Y) + {g xBar}) : Set Y) = Set.univ`. -/
theorem satisfiesRCQ_iff_range_add_convexCone_hull_eq_univ {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : xBar ∈ ccvpFeasibleSet g Θ) :
    SatisfiesRCQ g Θ xBar ↔
      Set.range (fderiv ℝ g xBar) +
        (ConvexCone.hull ℝ ((Θ : Set Y) + {g xBar}) : Set Y) = Set.univ := by
  have hconv : Convex ℝ ((Θ : Set Y) + {g xBar}) := Θ.convex.add (convex_singleton (g xBar))
  have h0 : (0 : Y) ∈ (Θ : Set Y) + {g xBar} := by
    rw [show (0 : Y) = (-g xBar) + g xBar by abel]
    exact Set.add_mem_add (mem_ccvpFeasibleSet_iff.mp hx) (Set.mem_singleton _)
  rw [satisfiesRCQ_iff_range_add_conic_eq_univ hx,
    (conicSet_eq_pointedCone_and_convexCone_hull hconv h0).2]

/-- When `Θ` has nonempty topological interior, the Robinson constraint qualification
(`SatisfiesRCQ`) is equivalent to feasibility together with the Mangasarian–Fromovitz constraint
qualification `∃ d, g xBar + fderiv ℝ g xBar d ∈ -interior (Θ : Set Y)`. -/
theorem satisfiesRCQ_iff_exists_fderiv_mem_neg_interior {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y}
    {xBar : EuclideanSpace ℝ (Fin n)} (hInt : (interior (Θ : Set Y)).Nonempty) :
    SatisfiesRCQ g Θ xBar ↔
      xBar ∈ ccvpFeasibleSet g Θ ∧
        ∃ d : EuclideanSpace ℝ (Fin n), g xBar + fderiv ℝ g xBar d ∈ -interior (Θ : Set Y) := by
  rw [satisfiesRCQ_iff]
  refine and_congr_right fun _ ↦ ⟨fun h0 ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · obtain ⟨θ₀, hθ₀⟩ := hInt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    let t : ℝ := r / (2 * (‖θ₀‖ + 1))
    have ht : 0 < t := by positivity
    have hmem : -(t • θ₀) ∈ {g xBar} + Set.range (fderiv ℝ g xBar) + (Θ : Set Y) := hball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
      have hle : t * ‖θ₀‖ ≤ r / 2 := by
        dsimp only [t]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg θ₀, hr]
      linarith
    obtain ⟨_, ⟨g₀, hg₀, _, ⟨d, rfl⟩, rfl⟩, θ, hθ, heq⟩ := hmem
    dsimp only at heq
    rw [Set.mem_singleton_iff.mp hg₀] at heq
    refine ⟨d, Set.mem_neg.mpr ?_⟩
    rw [show -(g xBar + fderiv ℝ g xBar d) = t • θ₀ + θ by
      rw [eq_sub_of_add_eq heq]; abel]
    let e₁ : Y ≃ₜ Y := Homeomorph.smulOfNeZero t ht.ne'
    have htθ₀ : t • θ₀ ∈ interior (Θ : Set Y) :=
      interior_mono (by rintro _ ⟨w, hw, rfl⟩; exact Θ.smul_mem hw ht.le : e₁ '' (Θ : Set Y) ⊆ Θ)
        (by rw [← e₁.image_interior]; exact ⟨θ₀, hθ₀, rfl⟩)
    let e₂ : Y ≃ₜ Y := Homeomorph.addRight θ
    exact interior_mono (by rintro _ ⟨w, hw, rfl⟩; exact Θ.add_mem hw hθ : e₂ '' (Θ : Set Y) ⊆ Θ)
      (by rw [← e₂.image_interior]; exact ⟨t • θ₀, htθ₀, rfl⟩)
  · obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (Set.mem_neg.mp hd))
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun y hy ↦ ?_⟩)
    rw [Metric.mem_ball, dist_zero_right] at hy
    let u : Y := -(g xBar + fderiv ℝ g xBar d) + y
    have hu : u ∈ Θ := hball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hy)
    rw [show y = g xBar + fderiv ℝ g xBar d + u by dsimp [u]; abel]
    exact Set.add_mem_add (Set.add_mem_add (Set.mem_singleton _) ⟨d, rfl⟩) hu

end Optimization

namespace ProperCone

/-! ### Dually compact cones and characterizations -/

/-- For `K : Set Y`, `dualDominatedSet K` is the set `𝒲(K)` of continuous linear functionals
`yStar : StrongDual ℝ Y` satisfying `‖yStar‖ ≤ sup_{y ∈ K} yStar y`, formulated in `EReal` so that
`dualDominatedSet ∅ = ∅`. -/
def dualDominatedSet {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : Set Y) : Set (StrongDual ℝ Y) :=
  {yStar | ((‖yStar‖ : ℝ) : EReal) ≤ sSup ((fun y ↦ ((yStar y : ℝ) : EReal)) '' K)}

/-- Definitional unfolding of `ProperCone.dualDominatedSet`. -/
theorem dualDominatedSet_def {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : Set Y) : dualDominatedSet K =
      {yStar | ((‖yStar‖ : ℝ) : EReal) ≤ sSup ((fun y ↦ ((yStar y : ℝ) : EReal)) '' K)} := rfl

@[simp, grind =]
theorem mem_dualDominatedSet_iff {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set Y} {yStar : StrongDual ℝ Y} :
    yStar ∈ dualDominatedSet K ↔
      ((‖yStar‖ : ℝ) : EReal) ≤ sSup ((fun y ↦ ((yStar y : ℝ) : EReal)) '' K) := Iff.rfl

@[simp]
theorem dualDominatedSet_empty {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    dualDominatedSet (∅ : Set Y) = ∅ := by ext yStar; simp [dualDominatedSet]

/-- When `K` is nonempty and compact, membership in `ProperCone.dualDominatedSet K` is equivalent to
the real supremum inequality `‖yStar‖ ≤ sSup ((fun y ↦ yStar y) '' K)`. -/
theorem mem_dualDominatedSet_iff_sSup {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set Y} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) {yStar : StrongDual ℝ Y} :
    yStar ∈ dualDominatedSet K ↔ ‖yStar‖ ≤ sSup ((fun y ↦ yStar y) '' K) := by
  obtain ⟨y₀, hy₀, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne yStar.continuous.continuousOn
  rw [isMaxOn_iff] at hmax
  have hS_eq : sSup ((fun y ↦ yStar y) '' K) = yStar y₀ :=
    le_antisymm (csSup_le (hK_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy))
      (le_csSup ⟨yStar y₀, by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy⟩ ⟨y₀, hy₀, rfl⟩)
  have hE_eq : sSup ((fun y ↦ ((yStar y : ℝ) : EReal)) '' K) = ((yStar y₀ : ℝ) : EReal) :=
    le_antisymm (sSup_le <| by rintro _ ⟨y, hy, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hmax y hy))
      (le_sSup ⟨y₀, hy₀, rfl⟩)
  rw [mem_dualDominatedSet_iff, hE_eq, hS_eq, EReal.coe_le_coe_iff]

/-- A proper cone `Θ : ProperCone ℝ Y` is dually compact if there exists a compact set `K ⊆ Y` such
that `(Θ.strongDual : Set (StrongDual ℝ Y)) ⊆ dualDominatedSet K`. -/
def IsDuallyCompact {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Θ : ProperCone ℝ Y) : Prop :=
  ∃ K : Set Y, IsCompact K ∧ (Θ.strongDual : Set (StrongDual ℝ Y)) ⊆ dualDominatedSet K

/-- Definitional unfolding of `ProperCone.IsDuallyCompact`. -/
theorem isDuallyCompact_def {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Θ : ProperCone ℝ Y) : IsDuallyCompact Θ =
      (∃ K : Set Y, IsCompact K ∧ (Θ.strongDual : Set (StrongDual ℝ Y)) ⊆ dualDominatedSet K) :=
  rfl

@[simp, grind =]
theorem isDuallyCompact_iff {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Θ : ProperCone ℝ Y} : IsDuallyCompact Θ ↔
      ∃ K : Set Y, IsCompact K ∧ (Θ.strongDual : Set (StrongDual ℝ Y)) ⊆ dualDominatedSet K :=
  Iff.rfl

/-- Finite-set characterization of dual compactness: `Θ` is dually compact if and only if there
exists a nonempty finite set `P : Finset Y` such that `‖yStar‖ ≤ P.sup' hP (fun y ↦ yStar y)` for
every `yStar ∈ Θ.strongDual`. -/
theorem isDuallyCompact_iff_exists_finset {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Θ : ProperCone ℝ Y) :
    IsDuallyCompact Θ ↔
      ∃ P : Finset Y, ∃ hP : P.Nonempty,
        ∀ yStar ∈ Θ.strongDual, ‖yStar‖ ≤ P.sup' hP (fun y ↦ yStar y) := by
  classical
  refine ⟨?_, fun ⟨P, hP, hdom⟩ ↦ ?_⟩
  · rintro ⟨K, hK_cpt, hsub⟩
    have hK_ne : K.Nonempty := K.eq_empty_or_nonempty.resolve_left fun hEmpty ↦ by
      have h0 := hsub Θ.strongDual.zero_mem; rw [hEmpty, dualDominatedSet_empty] at h0; exact h0
    obtain ⟨t, ht_fin, hcover⟩ :=
      Metric.totallyBounded_iff.mp hK_cpt.totallyBounded (1 / 2) (by norm_num)
    let F : Finset Y := ht_fin.toFinset
    have hF_ne : F.Nonempty := by
      obtain ⟨k₀, hk₀⟩ := hK_ne
      obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (hcover hk₀)
      exact ⟨z, ht_fin.mem_toFinset.mpr hz⟩
    let P : Finset Y := F.image fun z : Y ↦ (2 : ℝ) • z
    refine ⟨P, hF_ne.image _, fun yStar hyStar ↦ ?_⟩
    obtain ⟨y₀, hy₀, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne yStar.continuous.continuousOn
    rw [isMaxOn_iff] at hmax
    have hle_y₀ : ‖yStar‖ ≤ yStar y₀ :=
      ((mem_dualDominatedSet_iff_sSup hK_ne hK_cpt).mp (hsub hyStar)).trans
        (csSup_le (hK_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy))
    obtain ⟨z, hz, hy₀_ball⟩ := Set.mem_iUnion₂.mp (hcover hy₀)
    rw [Metric.mem_ball, dist_eq_norm] at hy₀_ball
    have hdiff : yStar y₀ - yStar z ≤ ‖yStar‖ * (1 / 2) := by
      rw [← map_sub]
      exact (le_abs_self _).trans <| (yStar.le_opNorm (y₀ - z)).trans
        (mul_le_mul_of_nonneg_left hy₀_ball.le (norm_nonneg yStar))
    have hle_2z : ‖yStar‖ ≤ yStar ((2 : ℝ) • z) := by rw [map_smul, smul_eq_mul]; linarith
    exact hle_2z.trans (Finset.le_sup' (f := fun y ↦ yStar y)
      (Finset.mem_image_of_mem _ (ht_fin.mem_toFinset.mpr hz)))
  · refine ⟨(P : Set Y), P.finite_toSet.isCompact, fun yStar hyStar ↦ ?_⟩
    obtain ⟨y₀, hy₀, heq⟩ := Finset.exists_mem_eq_sup' hP (fun y ↦ yStar y)
    rw [mem_dualDominatedSet_iff]
    exact (EReal.coe_le_coe_iff.mpr (heq ▸ hdom yStar hyStar)).trans (le_sSup ⟨y₀, hy₀, rfl⟩)

/-- In a real Banach space `Y`, a proper cone `Θ` is dually compact if and only if its polar cone
`Θ.strongDual`, equipped with the weak-* subspace topology in `WeakDual ℝ Y`, is locally compact. -/
theorem isDuallyCompact_iff_locallyCompactSpace_weakStar {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (Θ : ProperCone ℝ Y) :
    IsDuallyCompact Θ ↔
      LocallyCompactSpace
        ↥(WeakDual.toStrongDual ⁻¹' (Θ.strongDual : Set (StrongDual ℝ Y))) := by
  classical
  let S_w : Set (WeakDual ℝ Y) :=
    WeakDual.toStrongDual ⁻¹' (Θ.strongDual : Set (StrongDual ℝ Y))
  have hS_closed : IsClosed S_w := isClosed_weakStar_strongDual Θ
  refine ⟨fun hΘ ↦ ?_, fun hLC ↦ ?_⟩
  · obtain ⟨P, hP, hdom⟩ := (isDuallyCompact_iff_exists_finset Θ).mp hΘ
    have hwlc : WeaklyLocallyCompactSpace ↥S_w := ⟨fun μ₀ ↦ by
      let W : Set (WeakDual ℝ Y) := S_w ∩ ⋂ y ∈ P, {μ : WeakDual ℝ Y | |μ y - μ₀.1 y| ≤ 1}
      have hW_closed : IsClosed W := hS_closed.inter <| isClosed_biInter fun y _ ↦
        isClosed_Iic.preimage (((WeakDual.eval_continuous (𝕜 := ℝ) y).sub continuous_const).abs)
      let R : ℝ := P.sup' hP (fun y ↦ μ₀.1 y + 1)
      have hW_bdd : Bornology.IsBounded W :=
        (WeakDual.isBounded_closedBall (0 : StrongDual ℝ Y) R).subset fun μ hμ ↦ by
          change WeakDual.toStrongDual μ ∈ Metric.closedBall (0 : StrongDual ℝ Y) R
          rw [Metric.mem_closedBall, dist_zero_right]
          refine (hdom (WeakDual.toStrongDual μ) hμ.1).trans (Finset.sup'_le hP _ fun y hy ↦ ?_)
          have hyW : |μ y - μ₀.1 y| ≤ 1 := (Set.mem_iInter₂.mp hμ.2) y hy
          exact (by linarith [(abs_le.mp hyW).2] : μ y ≤ μ₀.1 y + 1).trans
            (Finset.le_sup' (f := fun z ↦ μ₀.1 z + 1) hy)
      let C : Set ↥S_w := Subtype.val ⁻¹' W
      have hC_cpt : IsCompact C := by
        rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
          Set.image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact Set.inter_subset_left)]
        exact WeakDual.isCompact_of_bounded_of_closed hW_bdd hW_closed
      let U : Set (WeakDual ℝ Y) := ⋂ y ∈ P, {μ : WeakDual ℝ Y | |μ y - μ₀.1 y| < 1}
      have hU_nhds : U ∈ 𝓝 μ₀.1 := P.iInter_mem_sets.mpr fun y _ ↦ (isOpen_Iio.preimage
        (((WeakDual.eval_continuous (𝕜 := ℝ) y).sub continuous_const).abs)).mem_nhds (by simp)
      refine ⟨C, hC_cpt, ?_⟩
      rw [nhds_subtype_eq_comap]
      exact Filter.mem_of_superset (Filter.preimage_mem_comap hU_nhds) fun ν hν ↦
        ⟨ν.2, Set.mem_iInter₂.mpr fun y hy ↦
          Set.mem_ofPred_eq.mpr (le_of_lt ((Set.mem_iInter₂.mp hν) y hy))⟩⟩
    exact WeaklyLocallyCompactSpace.locallyCompactSpace
  · have : LocallyCompactSpace ↥S_w := hLC
    let z₀ : ↥S_w := ⟨0, show (0 : WeakDual ℝ Y) ∈ S_w from Θ.strongDual.zero_mem⟩
    obtain ⟨C, hC_cpt, hC_nhds⟩ := exists_compact_mem_nhds z₀
    have hptwise : ∀ y : Y, ∃ B : ℝ, ∀ μ : ↥C, ‖(WeakDual.toStrongDual μ.1.1) y‖ ≤ B := fun y ↦ by
      obtain ⟨B, hB⟩ := (hC_cpt.image
        (((WeakDual.eval_continuous (𝕜 := ℝ) y).comp continuous_subtype_val).norm)).bddAbove
      exact ⟨B, fun μ ↦ hB ⟨μ.1, μ.2, rfl⟩⟩
    obtain ⟨M₀, hM₀⟩ := banach_steinhaus (g := fun μ : ↥C ↦ WeakDual.toStrongDual μ.1.1) hptwise
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right M₀ 1)
    have hM_bound : ∀ μ ∈ C, ‖WeakDual.toStrongDual μ.1‖ ≤ M :=
      fun μ hμ ↦ (hM₀ ⟨μ, hμ⟩).trans (le_max_left M₀ 1)
    rw [nhds_subtype_eq_comap] at hC_nhds
    obtain ⟨U, hU_nhds, hUC⟩ := hC_nhds
    obtain ⟨F, r, hr, hballU⟩ := ((WeakDual.withSeminorms ℝ Y).mem_nhds_iff 0 U).mp hU_nhds
    let cScale : ℝ := 2 * M / r
    let Q : Finset Y :=
      insert (0 : Y) (F.image (fun y ↦ cScale • y) ∪ F.image (fun y ↦ -(cScale • y)))
    have hQ : Q.Nonempty := Finset.insert_nonempty _ _
    refine (isDuallyCompact_iff_exists_finset Θ).mpr ⟨Q, hQ, fun yStar hyStar ↦ ?_⟩
    rcases eq_or_ne yStar 0 with rfl | hyStar_ne
    · simp
    · have hnorm_pos : 0 < ‖yStar‖ := norm_pos_iff.mpr hyStar_ne
      let η : StrongDual ℝ Y := (2 * M / ‖yStar‖) • yStar
      have hη_mem : WeakDual.toStrongDual.symm η ∈ S_w :=
        Θ.strongDual.smul_mem hyStar (by positivity)
      have hη_norm : ‖η‖ = 2 * M := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hnorm_pos.ne']
      have hnot_ball :
          WeakDual.toStrongDual.symm η ∉ (F.sup (WeakDual.seminormFamily ℝ Y)).ball 0 r := by
        intro hmem
        have hleM : ‖η‖ ≤ M := by simpa using hM_bound ⟨_, hη_mem⟩ (hUC (hballU hmem))
        linarith
      rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hr, Set.mem_iInter₂] at hnot_ball
      push Not at hnot_ball
      obtain ⟨y, hyF, hy_ge⟩ := hnot_ball
      have habs : r ≤ |η y| := by simpa [Seminorm.mem_ball_zero, Real.norm_eq_abs] using hy_ge
      rcases le_total 0 (yStar y) with hy_nonneg | hy_nonpos
      · have hη_nonneg : 0 ≤ η y := by
          dsimp [η]; rw [smul_apply, smul_eq_mul]
          exact mul_nonneg (by positivity) hy_nonneg
        rw [abs_of_nonneg hη_nonneg] at habs; dsimp only [η] at habs
        rw [smul_apply, smul_eq_mul, div_mul_eq_mul_div, le_div_iff₀ hnorm_pos] at habs
        have hle : ‖yStar‖ ≤ yStar (cScale • y) := by
          rw [map_smul, smul_eq_mul]; dsimp only [cScale]
          rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm]; exact habs
        have hmemQ : cScale • y ∈ Q :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hyF))
        exact hle.trans (Finset.le_sup' (f := fun z ↦ yStar z) hmemQ)
      · have hη_nonpos : η y ≤ 0 := by
          dsimp [η]; rw [smul_apply, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hy_nonpos
        rw [abs_of_nonpos hη_nonpos] at habs
        have habs' : r ≤ (2 * M / ‖yStar‖) * (-yStar y) := by
          dsimp only [η] at habs; rw [smul_apply, smul_eq_mul] at habs; linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hnorm_pos] at habs'
        have hle : ‖yStar‖ ≤ yStar (-(cScale • y)) := by
          rw [map_neg, map_smul, smul_eq_mul]; dsimp only [cScale]
          rw [← mul_neg, div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm]; exact habs'
        have hmemQ : -(cScale • y) ∈ Q :=
          Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem (fun z : Y ↦ -(cScale • z)) hyF))
        exact hle.trans (Finset.le_sup' (f := fun z ↦ yStar z) hmemQ)

/-- Every proper cone in a finite-dimensional real normed space is dually compact. -/
theorem isDuallyCompact_of_finiteDimensional {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (Θ : ProperCone ℝ Y) :
    IsDuallyCompact Θ := by
  let K : Set Y := Metric.closedBall (0 : Y) 1
  have hK_cpt : IsCompact K := isCompact_closedBall (0 : Y) 1
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  refine ⟨K, hK_cpt, fun yStar _ ↦ (mem_dualDominatedSet_iff_sSup hK_ne hK_cpt).mpr ?_⟩
  let S : Set ℝ := (fun y ↦ yStar y) '' K
  have hS_bdd : BddAbove S := (hK_cpt.image yStar.continuous).bddAbove
  refine yStar.opNorm_le_bound (le_csSup hS_bdd ⟨0, by simp [K], map_zero yStar⟩) fun y ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy_ne
  · simp
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    let u : Y := if 0 ≤ yStar y then ‖y‖⁻¹ • y else -(‖y‖⁻¹ • y)
    have huK : u ∈ K := by
      dsimp only [u, K]; split_ifs <;>
        simp [Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hy_pos.ne']
    have hu_eq : yStar u = ‖yStar y‖ / ‖y‖ := by
      dsimp only [u]; split_ifs with hsign
      · rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hsign, div_eq_inv_mul]
      · push Not at hsign
        rw [map_neg, map_smul, smul_eq_mul, Real.norm_eq_abs, abs_of_neg hsign,
          div_eq_inv_mul, mul_neg]
    exact (div_le_iff₀ hy_pos).mp (hu_eq ▸ le_csSup hS_bdd ⟨u, huK, rfl⟩)

/-- Every proper cone with nonempty topological interior in a real seminormed space is dually
compact. -/
theorem isDuallyCompact_of_interior_nonempty {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {Θ : ProperCone ℝ Y}
    (hInt : (interior (Θ : Set Y)).Nonempty) : IsDuallyCompact Θ := by
  obtain ⟨θ₀, hθ₀⟩ := hInt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hθ₀)
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  let z₀ : Y := (r')⁻¹ • θ₀
  refine ⟨{z₀}, isCompact_singleton, fun yStar hyStar ↦ ?_⟩
  have hz₀_nonneg : 0 ≤ yStar z₀ :=
    hyStar (Θ.smul_mem (interior_subset hθ₀) (inv_nonneg.mpr hr'.le))
  have hnorm_le : ‖yStar‖ ≤ yStar z₀ := by
    refine yStar.opNorm_le_bound hz₀_nonneg fun y ↦ ?_
    rcases (norm_nonneg y).eq_or_lt with hy0 | hy_pos
    · rw [← hy0, mul_zero, Real.norm_eq_abs]; by_contra! habs
      let t : ℝ := (|yStar θ₀| + 1) / |yStar y|
      let w : Y := if 0 ≤ yStar y then θ₀ - t • y else θ₀ + t • y
      have hw_mem : w ∈ Θ := hball <| by
        dsimp only [w]; split_ifs
        · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, ← hy0,
            mul_zero]; exact hr
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, ← hy0, mul_zero]
          exact hr
      have hw_nonneg : 0 ≤ yStar w := hyStar hw_mem
      dsimp only [w] at hw_nonneg; split_ifs at hw_nonneg with hsign
      · rw [map_sub, map_smul, smul_eq_mul] at hw_nonneg
        have hy_ne : yStar y ≠ 0 := fun h0 ↦ by simp [h0] at habs
        have hmul : t * yStar y = |yStar θ₀| + 1 := by
          dsimp only [t]; rw [abs_of_nonneg hsign, div_mul_cancel₀ _ hy_ne]
        linarith [le_abs_self (yStar θ₀)]
      · push Not at hsign; rw [map_add, map_smul, smul_eq_mul] at hw_nonneg
        have hy_ne : yStar y ≠ 0 := hsign.ne
        have hmul : t * yStar y = -(|yStar θ₀| + 1) := by
          dsimp only [t]; rw [abs_of_neg hsign]; field_simp
        linarith [le_abs_self (yStar θ₀)]
    · let u : Y := (r' / ‖y‖) • y
      have hu_norm : ‖u‖ < r := by
        dsimp only [u, r']
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr'.le hy_pos.le),
          div_mul_cancel₀ _ hy_pos.ne']
        exact half_lt_self hr
      have h1 : 0 ≤ yStar (θ₀ - u) := hyStar <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hu_norm
      have h2 : 0 ≤ yStar (θ₀ + u) := hyStar <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hu_norm
      dsimp only [u] at h1 h2
      rw [map_sub, map_smul, smul_eq_mul] at h1; rw [map_add, map_smul, smul_eq_mul] at h2
      have habs_mul : r' / ‖y‖ * |yStar y| ≤ yStar θ₀ := by
        rcases le_total 0 (yStar y) with hs | hs
        · rw [abs_of_nonneg hs]; linarith
        · rw [abs_of_nonpos hs]; linarith
      have h1' : |yStar y| * r' ≤ yStar θ₀ * ‖y‖ := by
        rw [mul_comm]; exact (div_le_iff₀ hy_pos).mp (by rwa [div_mul_eq_mul_div] at habs_mul)
      have habs : |yStar y| ≤ (r')⁻¹ * yStar θ₀ * ‖y‖ := by
        linarith [(le_div_iff₀ hr').mpr h1',
          show yStar θ₀ * ‖y‖ / r' = (r')⁻¹ * yStar θ₀ * ‖y‖ by ring]
      simpa [z₀, Real.norm_eq_abs, map_smul, smul_eq_mul] using habs
  rw [mem_dualDominatedSet_iff, Set.image_singleton, sSup_singleton, EReal.coe_le_coe_iff]
  exact hnorm_le

/-- If `Θ` is dually compact, then for any filter `𝓕` and any family `μ` in `Θ.strongDual`,
weak-* convergence to `0` along `𝓕` is equivalent to norm convergence to `0` along `𝓕`. -/
theorem IsDuallyCompact.tendsto_weakStar_zero_iff_tendsto_norm_zero {ι Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Θ : ProperCone ℝ Y} {𝓕 : Filter ι}
    {μ : ι → StrongDual ℝ Y} (hΘ : IsDuallyCompact Θ) (hμ : ∀ i, μ i ∈ Θ.strongDual) :
    Tendsto (fun i ↦ WeakDual.toStrongDual.symm (μ i)) 𝓕 (𝓝 0) ↔ Tendsto μ 𝓕 (𝓝 0) := by
  refine ⟨fun hw ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨P, hP, hdom⟩ := (isDuallyCompact_iff_exists_finset Θ).mp hΘ
    rw [Metric.tendsto_nhds]; intro ε hε
    have hev : ∀ y ∈ P, ∀ᶠ i in 𝓕, μ i y < ε / 2 := fun y _ ↦ by
      have hcomp := ((WeakDual.eval_continuous (𝕜 := ℝ) y).tendsto (0 : WeakDual ℝ Y)).comp hw
      have h0y : (0 : WeakDual ℝ Y) y = 0 := rfl
      rw [h0y] at hcomp
      exact (hcomp.congr fun _ ↦ rfl).eventually (Iio_mem_nhds (half_pos hε))
    refine (P.eventually_all.mpr hev).mono fun i hi ↦ ?_
    rw [dist_zero_right]
    exact (hdom (μ i) (hμ i)).trans_lt (((Finset.sup'_lt_iff hP).mpr hi).trans (half_lt_self hε))
  · exact ((NormedSpace.Dual.toWeakDual_continuous.tendsto (0 : StrongDual ℝ Y)).comp hn).congr
      fun _ ↦ rfl

end ProperCone

namespace Optimization

/-! ### Infinite-dimensional `ℓ²(ℕ)` hyperplane cone -/

/-- The closed hyperplane cone `{y ∈ ℓ²(ℕ) | y 0 = 0}` in the infinite-dimensional Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2`, which has empty topological interior yet is dually compact. -/
def l2HyperplaneCone : ProperCone ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {y | y 0 = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_add, Pi.add_apply] at ha hb ⊢; rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    change ((c : ℝ) • a) 0 = 0
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Set.mem_ofPred_eq.mp ha, mul_zero]
  isClosed' := by
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    exact isClosed_singleton.preimage
      (lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ ℝ) 2 0).continuous

/-- Definitional carrier equality for `Optimization.l2HyperplaneCone`. -/
theorem l2HyperplaneCone_def :
    (l2HyperplaneCone : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = {y | y 0 = 0} := rfl

@[simp, grind =]
theorem mem_l2HyperplaneCone_iff {y : lp (fun _ : ℕ ↦ ℝ) 2} :
    y ∈ l2HyperplaneCone ↔ y 0 = 0 := Iff.rfl

/-- The real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfd
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 k (1 : ℝ)
  have hlin : LinearIndependent ℝ e := linearIndependent_iff'.mpr fun s c hsum k hk ↦ by
    have heval := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v k) hsum
    have hsum_apply : ∀ t : Finset ℕ, (∑ i ∈ t, c i • e i) k =
        ∑ i ∈ t, c i * (Pi.single i (1 : ℝ) : ℕ → ℝ) k := fun t ↦ by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul]; rfl
    rw [hsum_apply s, lp.coeFn_zero, Pi.zero_apply, Finset.sum_eq_single k
      (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik.symm])
      (fun hnot ↦ False.elim (hnot hk))] at heval
    simpa using heval
  exact Module.Finite.not_linearIndependent_of_infinite e hlin

/-- The hyperplane cone `Optimization.l2HyperplaneCone` in `lp (fun _ : ℕ ↦ ℝ) 2` has empty
topological interior. -/
theorem interior_l2HyperplaneCone_eq_empty :
    interior (l2HyperplaneCone : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = ∅ := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hy0 : y 0 = 0 := mem_l2HyperplaneCone_iff.mp (interior_subset hy)
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, lp.inner_single_right (𝕜 := ℝ)]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hz0 : (y + (r / 2) • e₀) 0 = 0 := mem_l2HyperplaneCone_iff.mp <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hr).le, he₀_norm, mul_one]; exact half_lt_self hr
  have hz_val : (y + (r / 2) • e₀) 0 = r / 2 := by
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hy0]
    simp [e₀]
  linarith

/-- Despite `lp (fun _ : ℕ ↦ ℝ) 2` being infinite-dimensional and `l2HyperplaneCone` having empty
interior, `l2HyperplaneCone` is dually compact. -/
theorem isDuallyCompact_l2HyperplaneCone : ProperCone.IsDuallyCompact l2HyperplaneCone := by
  classical
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let P : Finset (lp (fun _ : ℕ ↦ ℝ) 2) := {e₀, -e₀}
  refine (ProperCone.isDuallyCompact_iff_exists_finset l2HyperplaneCone).mpr
    ⟨P, ⟨e₀, Finset.mem_insert_self e₀ {-e₀}⟩, fun μ hμ ↦ ?_⟩
  have hvanish : ∀ y : lp (fun _ : ℕ ↦ ℝ) 2, y 0 = 0 → μ y = 0 := fun y hy0 ↦ by
    have h1 : 0 ≤ μ y := hμ (mem_l2HyperplaneCone_iff.mpr hy0)
    have h2 : 0 ≤ μ (-y) := hμ (mem_l2HyperplaneCone_iff.mpr
      (by rw [lp.coeFn_neg, Pi.neg_apply, hy0, neg_zero]))
    rw [map_neg] at h2; linarith
  have hnorm_le : ‖μ‖ ≤ |μ e₀| := μ.opNorm_le_bound (abs_nonneg (μ e₀)) fun x ↦ by
    have hx_eq : μ x = (x 0) * μ e₀ := by
      have h0 := hvanish (x - (x 0) • e₀) (by
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; simp [e₀])
      rw [map_sub, map_smul, smul_eq_mul] at h0; linarith
    have hx0_le : |x 0| ≤ ‖x‖ := by
      simpa [Real.dist_eq] using
        (lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ ℝ) 2 0).dist_le_mul x 0
    rw [hx_eq, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hx0_le (abs_nonneg (μ e₀))
  rcases le_total 0 (μ e₀) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hnorm_le
    exact hnorm_le.trans (Finset.le_sup' (f := fun y ↦ μ y) (Finset.mem_insert_self e₀ {-e₀}))
  · rw [abs_of_nonpos hneg, ← map_neg] at hnorm_le
    exact hnorm_le.trans
      (Finset.le_sup' (f := fun y ↦ μ y) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

/-! ### RCQ implies BAKKT and KKT under dual compactness -/

private lemma eq_zero_of_strongDual_of_satisfiesRCQ {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin n) → Y} {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hrcq : SatisfiesRCQ g Θ xBar) {μ : StrongDual ℝ Y}
    (hμ : μ ∈ Θ.strongDual) (hstat : fderivAdj g xBar μ = 0) (hcomp : μ (g xBar) = 0) :
    μ = 0 := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (satisfiesRCQ_iff.mp hrcq).2)
  have hnonneg_ball : ∀ z ∈ Metric.ball (0 : Y) r, 0 ≤ μ z := fun z hz ↦ by
    obtain ⟨_, ⟨g₀, hg₀, _, ⟨d, rfl⟩, rfl⟩, θ, hθ, rfl⟩ := hball hz
    rw [Set.mem_singleton_iff.mp hg₀, map_add, map_add, hcomp, zero_add, ← inner_fderivAdj_left,
      hstat, inner_zero_left, zero_add]; exact hμ hθ
  ext y; rw [zero_apply]
  let s : ℝ := 2 * ‖y‖ / r + 1
  have hs : 0 < s := by positivity
  have hmem_pos : s⁻¹ • y ∈ Metric.ball (0 : Y) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      inv_mul_lt_iff₀ hs]
    have hlt : 2 * ‖y‖ < r * s := by
      dsimp only [s]; rw [mul_add, mul_div_cancel₀ _ hr.ne', mul_one]; linarith
    linarith [norm_nonneg y]
  have hmem_neg : -(s⁻¹ • y) ∈ Metric.ball (0 : Y) r := by
    rwa [Metric.mem_ball, dist_zero_right, norm_neg, ← dist_zero_right, ← Metric.mem_ball]
  have h1 : 0 ≤ s⁻¹ * μ y := by simpa [map_smul, smul_eq_mul] using hnonneg_ball _ hmem_pos
  have h2 : 0 ≤ -(s⁻¹ * μ y) := by
    simpa [map_neg, map_smul, smul_eq_mul] using hnonneg_ball _ hmem_neg
  exact (mul_eq_zero.mp (le_antisymm (by linarith) h1)).resolve_left (inv_ne_zero hs.ne')

/-- If `Θ` is dually compact and `g` is continuously Fréchet differentiable (`ContDiff ℝ 1 g`),
then at any point `xBar` where both `SatisfiesAKKT f g Θ xBar` and `SatisfiesRCQ g Θ xBar` hold,
the bounded approximate KKT condition `SatisfiesBAKKT f g Θ xBar` holds. -/
theorem satisfiesBAKKT_of_satisfiesRCQ {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 1 g) (hΘ : ProperCone.IsDuallyCompact Θ)
    (hakkt : SatisfiesAKKT f g Θ xBar) (hrcq : SatisfiesRCQ g Θ xBar) :
    SatisfiesBAKKT f g Θ xBar := by
  obtain ⟨hxBar, lam, xSeq, μSeq, hlam, hsum, hμ, hx, hstat, hcomp⟩ :=
    satisfiesAKKT_iff.mp hakkt
  suffices hbdd : Bornology.IsBounded (Set.range μSeq) from
    satisfiesBAKKT_iff.mpr ⟨hxBar, lam, xSeq, μSeq, hlam, hsum, hμ, hx, hstat, hcomp, hbdd⟩
  by_contra hunbdd
  rw [Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ Y)] at hunbdd; push Not at hunbdd
  have hex_gt : ∀ (N : ℕ) (M : ℝ), ∃ k : ℕ, N < k ∧ M < ‖μSeq k‖ := fun N M ↦ by
    let B : ℝ := ∑ i ∈ Finset.range (N + 1), ‖μSeq i‖
    obtain ⟨_, ⟨k, rfl⟩, hk_not⟩ := Set.not_subset.mp (hunbdd (max M B))
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hk_not
    refine ⟨k, ?_, (le_max_left M B).trans_lt hk_not⟩; by_contra! hk_le
    linarith [le_max_right M B,
      Finset.single_le_sum (fun i _ ↦ norm_nonneg (μSeq i)) (Finset.mem_range.mpr (by omega) :
        k ∈ Finset.range (N + 1))]
  let σ : ℕ → ℕ :=
    Nat.rec (Classical.choose (hex_gt 0 1)) fun j sj ↦ Classical.choose (hex_gt sj ((j : ℝ) + 2))
  have hσ_mono : StrictMono σ :=
    strictMono_nat_of_lt_succ fun j ↦ (Classical.choose_spec (hex_gt (σ j) ((j : ℝ) + 2))).1
  have hσ_norm : ∀ j : ℕ, (j : ℝ) + 1 < ‖μSeq (σ j)‖ := fun j ↦ by
    cases j with
    | zero =>
      change ((0 : ℕ) : ℝ) + 1 < ‖μSeq (Classical.choose (hex_gt 0 1))‖
      push_cast; linarith [(Classical.choose_spec (hex_gt 0 1)).2]
    | succ j =>
      change ((j + 1 : ℕ) : ℝ) + 1 < ‖μSeq (Classical.choose (hex_gt (σ j) ((j : ℝ) + 2)))‖
      push_cast; linarith [(Classical.choose_spec (hex_gt (σ j) ((j : ℝ) + 2))).2]
  have hσ_pos : ∀ j : ℕ, 0 < ‖μSeq (σ j)‖ :=
    fun j ↦ (by positivity : (0 : ℝ) < j + 1).trans (hσ_norm j)
  have hinv_tend : Tendsto (fun j ↦ (‖μSeq (σ j)‖)⁻¹) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ inv_nonneg.mpr (hσ_pos j).le)
      (fun j ↦ inv_anti₀ (by positivity) (hσ_norm j).le)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  let μTilde : ℕ → StrongDual ℝ Y := fun j ↦ (‖μSeq (σ j)‖)⁻¹ • μSeq (σ j)
  have hμTilde_mem : ∀ j, μTilde j ∈ Θ.strongDual :=
    fun j ↦ Θ.strongDual.smul_mem (hμ (σ j)) (inv_nonneg.mpr (hσ_pos j).le)
  have hμTilde_norm : ∀ j, ‖μTilde j‖ = 1 := fun j ↦ by
    dsimp [μTilde]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hσ_pos j).le),
      inv_mul_cancel₀ (hσ_pos j).ne']
  have hμTilde_bdd : Bornology.IsBounded (Set.range μTilde) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ Y)]
    refine ⟨1, ?_⟩; rintro _ ⟨j, rfl⟩; simp [Metric.mem_closedBall, dist_zero_right, hμTilde_norm j]
  obtain ⟨_, 𝓕, μLim, _, _, h𝓕_ne, h𝓕_le, hμLim_mem, htend_w⟩ :=
    exists_weakStar_cluster_of_isBounded hμTilde_mem hμTilde_bdd
  have : 𝓕.NeBot := h𝓕_ne
  have hμLim_ne : μLim ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at htend_w
    have htend_1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) 𝓕 (𝓝 0) := by
      simpa [hμTilde_norm] using
        ((hΘ.tendsto_weakStar_zero_iff_tendsto_norm_zero hμTilde_mem).mp htend_w).norm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend_1)
  obtain ⟨hdiff_g, hdiff_df⟩ := tendsto_eval_fderiv_and_apply_of_norm_le hg
    (hx.comp hσ_mono.tendsto_atTop) zero_le_one (fun j ↦ (hμTilde_norm j).le)
  have hcomp_bar : Tendsto (fun j ↦ μTilde j (g xBar)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ μTilde j (g (xSeq (σ j)))) atTop (𝓝 0) := by
      simpa [μTilde, mul_zero] using hinv_tend.mul (hcomp.comp hσ_mono.tendsto_atTop)
    simpa [sub_add_cancel] using hdiff_g.add h1
  have hμLim_gxBar : μLim (g xBar) = 0 :=
    tendsto_nhds_unique
      (((WeakDual.eval_continuous (𝕜 := ℝ) (g xBar)).tendsto
        (WeakDual.toStrongDual.symm μLim)).comp htend_w)
      (hcomp_bar.mono_left h𝓕_le)
  let v₀ : EuclideanSpace ℝ (Fin n) := ∑ i, lam i • gradient (fun x ↦ f x i) xBar
  have hadj_tend : Tendsto (fun j ↦ fderivAdj g (xSeq (σ j)) (μTilde j)) atTop (𝓝 0) := by
    have hsub := (hinv_tend.smul (hstat.comp hσ_mono.tendsto_atTop)).sub (hinv_tend.smul_const v₀)
    rw [zero_smul, zero_smul, sub_self] at hsub
    refine hsub.congr fun j ↦ ?_
    dsimp only [μTilde, v₀, Function.comp_apply]
    rw [smul_add, add_sub_cancel_right, map_smul]
  have hμLim_stat : fderivAdj g xBar μLim = 0 := by
    refine ext_inner_right ℝ fun d ↦ ?_
    rw [inner_zero_left, inner_fderivAdj_left]
    have h0 := Tendsto.inner (𝕜 := ℝ) hadj_tend (tendsto_const_nhds (x := d))
    rw [inner_zero_left] at h0
    have h1 : Tendsto (fun j ↦ μTilde j (fderiv ℝ g (xSeq (σ j)) d)) atTop (𝓝 0) :=
      h0.congr fun j ↦ inner_fderivAdj_left g (xSeq (σ j)) d (μTilde j)
    have hbar : Tendsto (fun j ↦ μTilde j (fderiv ℝ g xBar d)) atTop (𝓝 0) := by
      simpa [sub_add_cancel] using (hdiff_df d).add h1
    exact tendsto_nhds_unique
      (((WeakDual.eval_continuous (𝕜 := ℝ) (fderiv ℝ g xBar d)).tendsto
        (WeakDual.toStrongDual.symm μLim)).comp htend_w)
      (hbar.mono_left h𝓕_le)
  exact hμLim_ne (eq_zero_of_strongDual_of_satisfiesRCQ hrcq hμLim_mem hμLim_stat hμLim_gxBar)

/-- If `Θ` is dually compact and `g` is continuously Fréchet differentiable (`ContDiff ℝ 1 g`),
then `SatisfiesAKKT f g Θ xBar` and `SatisfiesRCQ g Θ xBar` imply `SatisfiesKKT f g Θ xBar`. -/
theorem satisfiesKKT_of_satisfiesRCQ {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 1 g) (hΘ : ProperCone.IsDuallyCompact Θ)
    (hakkt : SatisfiesAKKT f g Θ xBar) (hrcq : SatisfiesRCQ g Θ xBar) :
    SatisfiesKKT f g Θ xBar :=
  (satisfiesBAKKT_of_satisfiesRCQ hg hΘ hakkt hrcq).satisfiesKKT hg

/-- Combined conclusion under dual compactness of `Θ` and `ContDiff ℝ 1 g`: `SatisfiesAKKT` and
`SatisfiesRCQ` at `xBar` imply both `SatisfiesBAKKT` and `SatisfiesKKT` at `xBar`. -/
theorem satisfiesBAKKT_and_satisfiesKKT_of_satisfiesRCQ {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} {xBar : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 1 g) (hΘ : ProperCone.IsDuallyCompact Θ)
    (hakkt : SatisfiesAKKT f g Θ xBar) (hrcq : SatisfiesRCQ g Θ xBar) :
    SatisfiesBAKKT f g Θ xBar ∧ SatisfiesKKT f g Θ xBar :=
  let hbakkt := satisfiesBAKKT_of_satisfiesRCQ hg hΘ hakkt hrcq
  ⟨hbakkt, hbakkt.satisfiesKKT hg⟩

/-- When `Θ` is dually compact and `g` is continuously Fréchet differentiable (`ContDiff ℝ 1 g`),
the Robinson constraint qualification `SatisfiesRCQ g Θ` is a strict constraint qualification
(`IsStrictCQ`) for `(f, g, Θ)`. -/
theorem isStrictCQ_satisfiesRCQ {n m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {Θ : ProperCone ℝ Y} (hg : ContDiff ℝ 1 g) (hΘ : ProperCone.IsDuallyCompact Θ) :
    IsStrictCQ f g Θ (SatisfiesRCQ g Θ) :=
  isStrictCQ_iff.mpr fun _ _ hakkt hrcq ↦ satisfiesKKT_of_satisfiesRCQ hg hΘ hakkt hrcq

/-! ### Infinite-dimensional intended-domain joint witness on `ℓ²(ℕ)` -/

/-- Two-objective map `x ↦ ![x 0 ^ 2 + x 1 ^ 2, (x 0 - 1) ^ 2 + x 1 ^ 2]` on `ℝ²` for the
infinite-dimensional `ℓ²(ℕ)` hyperplane-cone witness. -/
def l2WitnessObj (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![x 0 ^ 2 + x 1 ^ 2, (x 0 - 1) ^ 2 + x 1 ^ 2]

/-- Definitional unfolding of `Optimization.l2WitnessObj`. -/
theorem l2WitnessObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    l2WitnessObj x = ![x 0 ^ 2 + x 1 ^ 2, (x 0 - 1) ^ 2 + x 1 ^ 2] := rfl

@[simp, grind =]
theorem l2WitnessObj_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    l2WitnessObj x 0 = x 0 ^ 2 + x 1 ^ 2 := rfl

@[simp, grind =]
theorem l2WitnessObj_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    l2WitnessObj x 1 = (x 0 - 1) ^ 2 + x 1 ^ 2 := rfl

/-- Infinite-dimensional `ℓ²(ℕ)`-valued constraint map `x ↦ x 0 • lp.single 2 0 1` on `ℝ²`. -/
def l2WitnessCon (x : EuclideanSpace ℝ (Fin 2)) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  x 0 • lp.single 2 0 (1 : ℝ)

/-- Definitional unfolding of `Optimization.l2WitnessCon`. -/
theorem l2WitnessCon_def (x : EuclideanSpace ℝ (Fin 2)) :
    l2WitnessCon x = x 0 • lp.single 2 0 (1 : ℝ) := rfl

@[simp, grind =]
theorem l2WitnessCon_apply (x : EuclideanSpace ℝ (Fin 2)) :
    l2WitnessCon x = x 0 • lp.single 2 0 (1 : ℝ) := rfl

/-- Intended-domain infinite-dimensional joint witness on `n = 2, m = 2`,
`Y = lp (fun _ : ℕ ↦ ℝ) 2`, and `Θ = l2HyperplaneCone` (`interior Θ = ∅`, `¬ FiniteDimensional ℝ Y`)
simultaneously satisfying `C¹` smoothness, dual compactness, convexity, global weak Pareto
efficiency, `SatisfiesRCQ`, `SatisfiesAKKT`, `SatisfiesBAKKT`, and `SatisfiesKKT` at `0`. -/
theorem l2HyperplaneCone_joint_witness :
    ContDiff ℝ 1 l2WitnessObj ∧ ContDiff ℝ 1 l2WitnessCon ∧
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      interior (l2HyperplaneCone : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = ∅ ∧
      ProperCone.IsDuallyCompact l2HyperplaneCone ∧
      IsConvexCCVP l2WitnessObj l2WitnessCon l2HyperplaneCone ∧
      Multiobjective.IsWeaklyEfficient (ccvpFeasibleSet l2WitnessCon l2HyperplaneCone)
        l2WitnessObj 0 ∧
      SatisfiesRCQ l2WitnessCon l2HyperplaneCone 0 ∧
      SatisfiesAKKT l2WitnessObj l2WitnessCon l2HyperplaneCone 0 ∧
      SatisfiesBAKKT l2WitnessObj l2WitnessCon l2HyperplaneCone 0 ∧
      SatisfiesKKT l2WitnessObj l2WitnessCon l2HyperplaneCone 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let L_g : EuclideanSpace ℝ (Fin 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := p₀.smulRight e₀
  have hLg_eq : l2WitnessCon = L_g := rfl
  have hf_cd : ContDiff ℝ 1 l2WitnessObj := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact (p₀.contDiff.pow 2).add (p₁.contDiff.pow 2)
    · exact ((p₀.contDiff.sub contDiff_const).pow 2).add (p₁.contDiff.pow 2)
  have hg_cd : ContDiff ℝ 1 l2WitnessCon := hLg_eq ▸ L_g.contDiff
  have h0_feas :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ ccvpFeasibleSet l2WitnessCon l2HyperplaneCone := by
    rw [mem_ccvpFeasibleSet_iff, mem_l2HyperplaneCone_iff]; simp [l2WitnessCon]
  have hconv : IsConvexCCVP l2WitnessObj l2WitnessCon l2HyperplaneCone := by
    refine isConvexCCVP_iff.mpr ⟨fun i ↦ ?_, isConeConvex_iff.mpr fun x y t _ ↦ ?_⟩
    · fin_cases i
      · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        simp only [Fin.zero_eta, l2WitnessObj_apply_zero, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)),
          mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]
      · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        simp only [Fin.mk_one, l2WitnessObj_apply_one, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        have hlin : a * x 0 + b * y 0 - 1 = a * (x 0 - 1) + b * (y 0 - 1) := by linarith
        rw [hlin]
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x 0 - 1) - (y 0 - 1))),
          mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]
    · rw [Set.mem_neg, SetLike.mem_coe, mem_l2HyperplaneCone_iff, hLg_eq, ← map_smul, ← map_smul,
        ← map_sub, ← map_sub, show t • x + (1 - t) • y - t • x - (1 - t) • y = 0 by abel, map_zero,
        neg_zero, lp.coeFn_zero, Pi.zero_apply]
  have heff : Multiobjective.IsWeaklyEfficient (ccvpFeasibleSet l2WitnessCon l2HyperplaneCone)
      l2WitnessObj 0 := isWeaklyEfficient_ccvp_iff_exists_le.mpr ⟨h0_feas, fun x _ ↦ ⟨0, by
    rw [l2WitnessObj_apply_zero, l2WitnessObj_apply_zero, PiLp.zero_apply, PiLp.zero_apply]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩⟩
  have hrcq : SatisfiesRCQ l2WitnessCon l2HyperplaneCone 0 := by
    refine satisfiesRCQ_iff.mpr ⟨h0_feas, ?_⟩
    have huniv : {l2WitnessCon 0} + Set.range (fderiv ℝ l2WitnessCon 0) +
        (l2HyperplaneCone : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
      let d : EuclideanSpace ℝ (Fin 2) := !₂[y 0, 0]
      have hdf : fderiv ℝ l2WitnessCon 0 d = (y 0) • e₀ := by
        rw [hLg_eq, L_g.fderiv]; simp [L_g, p₀, d, e₀]
      have hy_eq : y = l2WitnessCon 0 + fderiv ℝ l2WitnessCon 0 d + (y - (y 0) • e₀) := by
        rw [hdf]; simp [l2WitnessCon]
      rw [hy_eq]
      exact Set.add_mem_add (Set.add_mem_add (Set.mem_singleton _) ⟨d, rfl⟩)
        (mem_l2HyperplaneCone_iff.mpr (by
          rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; simp [e₀]))
    rw [huniv, interior_univ]; exact Set.mem_univ _
  have hf0_fderiv : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2) 0 = 0 := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2) = fun x ↦ ‖x‖ ^ 2 by
      funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp,
      (hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin 2))).hasFDerivAt.fderiv]
    simp
  have hkkt_direct : SatisfiesKKT l2WitnessObj l2WitnessCon l2HyperplaneCone 0 := by
    refine satisfiesKKT_iff_fderiv.mpr
      ⟨h0_feas, ![1, 0], 0, ?_, l2HyperplaneCone.strongDual.zero_mem,
        by simp [Fin.sum_univ_two], ?_, by simp⟩
    · intro i; fin_cases i <;> norm_num
    · rw [Fin.sum_univ_two]; simp [hf0_fderiv]
  have hakkt : SatisfiesAKKT l2WitnessObj l2WitnessCon l2HyperplaneCone 0 :=
    hkkt_direct.satisfiesAKKT
  obtain ⟨hbakkt, hkkt⟩ := satisfiesBAKKT_and_satisfiesKKT_of_satisfiesRCQ
    hg_cd isDuallyCompact_l2HyperplaneCone hakkt hrcq
  exact ⟨hf_cd, hg_cd, not_finiteDimensional_l2, interior_l2HyperplaneCone_eq_empty,
    isDuallyCompact_l2HyperplaneCone, hconv, heff, hrcq, hakkt, hbakkt, hkkt⟩

/-! ### Planar separating example: BAKKT and KKT hold without RCQ -/

/-- Scalar-valued (`Fin 1 → ℝ`) objective map `x ↦ (fun _ ↦ x 0)` on `ℝ²` separating
`SatisfiesBAKKT` from `SatisfiesRCQ`. -/
def example313Obj (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ := fun _ ↦ x 0

/-- Definitional unfolding of `Optimization.example313Obj`. -/
theorem example313Obj_def (x : EuclideanSpace ℝ (Fin 2)) :
    example313Obj x = fun _ ↦ x 0 := rfl

@[simp, grind =]
theorem example313Obj_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    example313Obj x i = x 0 := rfl

/-- Constraint map `x ↦ !₂[-x 0, -x 1, x 1]` from `ℝ²` to `ℝ³` separating `SatisfiesBAKKT` from
`SatisfiesRCQ` with respect to `ProperCone.nonnegOrthant (Fin 3)`. -/
def example313Con (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-x 0, -x 1, x 1]

/-- Definitional unfolding of `Optimization.example313Con`. -/
theorem example313Con_def (x : EuclideanSpace ℝ (Fin 2)) :
    example313Con x = !₂[-x 0, -x 1, x 1] := rfl

@[simp, grind =]
theorem example313Con_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : example313Con x 0 = -x 0 := rfl

@[simp, grind =]
theorem example313Con_apply_one (x : EuclideanSpace ℝ (Fin 2)) : example313Con x 1 = -x 1 := rfl

@[simp, grind =]
theorem example313Con_apply_two (x : EuclideanSpace ℝ (Fin 2)) : example313Con x 2 = x 1 := rfl

private def example313ConCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  -((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight !₂[1, 0, 0]) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight !₂[0, -1, 1]

private lemma example313Con_eq_clm : example313Con = example313ConCLM := by
  funext x; ext j; fin_cases j <;> simp [example313Con, example313ConCLM]

/-- `Optimization.example313Obj` is continuously Fréchet differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_example313Obj : ContDiff ℝ 1 example313Obj :=
  contDiff_pi.mpr fun _ ↦ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff

/-- `Optimization.example313Con` is continuously Fréchet differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_example313Con : ContDiff ℝ 1 example313Con :=
  example313Con_eq_clm ▸ example313ConCLM.contDiff

/-- The feasible set of `example313Con` with respect to `_root_.ProperCone.nonnegOrthant (Fin
3)` is the
nonnegative horizontal ray `{x | 0 ≤ x 0 ∧ x 1 = 0}`. -/
theorem ccvpFeasibleSet_example313Con :
    ccvpFeasibleSet example313Con (_root_.ProperCone.nonnegOrthant (Fin 3)) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 = 0} := by
  ext x
  rw [mem_ccvpFeasibleSet_iff, _root_.ProperCone.mem_nonnegOrthant_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hx0, hx1⟩ j ↦ by fin_cases j <;> simp [hx0, hx1]⟩
  have h0 : 0 ≤ x 0 := by simpa using h 0
  have h1 : 0 ≤ x 1 := by simpa using h 1
  have h2 : 0 ≤ -x 1 := by simpa using h 2
  exact ⟨h0, by linarith⟩

/-- The origin `0` minimizes `fun x ↦ example313Obj x 0` over the feasible set
`ccvpFeasibleSet example313Con (_root_.ProperCone.nonnegOrthant (Fin 3))`. -/
theorem isMinOn_example313 :
    IsMinOn (fun x ↦ example313Obj x 0)
      (ccvpFeasibleSet example313Con (_root_.ProperCone.nonnegOrthant (Fin 3))) 0 := by
  intro x hx; rw [ccvpFeasibleSet_example313Con, Set.mem_ofPred_eq] at hx; simpa using hx.1

/-- The origin `0` is a global weak efficient solution of `(example313Obj, example313Con)` with
respect to `_root_.ProperCone.nonnegOrthant (Fin 3)`. -/
theorem isWeaklyEfficient_example313 :
    Multiobjective.IsWeaklyEfficient
      (ccvpFeasibleSet example313Con (_root_.ProperCone.nonnegOrthant (Fin 3)))
      example313Obj 0 := by
  refine isWeaklyEfficient_ccvp_iff_exists_le.mpr ⟨?_, fun x hx ↦ ⟨0, isMinOn_example313 hx⟩⟩
  rw [ccvpFeasibleSet_example313Con, Set.mem_ofPred_eq]; simp

/-- The origin `0` satisfies the KKT condition for `(example313Obj, example313Con)` with respect to
`_root_.ProperCone.nonnegOrthant (Fin 3)`. -/
theorem satisfiesKKT_example313 :
    SatisfiesKKT example313Obj example313Con (_root_.ProperCone.nonnegOrthant (Fin 3)) 0 := by
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      ccvpFeasibleSet example313Con (_root_.ProperCone.nonnegOrthant (Fin 3)) := by
    rw [ccvpFeasibleSet_example313Con, Set.mem_ofPred_eq]; simp
  let μ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0
  have hμ_mem : μ ∈ (_root_.ProperCone.nonnegOrthant (Fin 3)).strongDual :=
    _root_.ProperCone.mem_strongDual.mpr fun y hy ↦
      (_root_.ProperCone.mem_nonnegOrthant_iff.mp hy) 0
  refine satisfiesKKT_iff_fderiv.mpr ⟨h0_feas, fun _ ↦ 1, μ, fun _ ↦ zero_le_one, hμ_mem, by simp,
    ?_, ?_⟩
  · ext d
    rw [add_apply, ContinuousLinearMap.comp_apply, zero_apply, Fin.sum_univ_one,
      smul_apply, one_smul,
      show fderiv ℝ example313Con 0 = example313ConCLM from
        example313Con_eq_clm ▸ example313ConCLM.fderiv,
      show fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ example313Obj x 0) 0 =
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 from
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).fderiv]
    simp [μ, example313ConCLM]
  · rw [show example313Con 0 = 0 by ext j; fin_cases j <;> simp, map_zero]

/-- The origin `0` satisfies the bounded approximate KKT condition (`SatisfiesBAKKT`) for
`(example313Obj, example313Con)` with respect to `_root_.ProperCone.nonnegOrthant (Fin 3)`. -/
theorem satisfiesBAKKT_example313 :
    SatisfiesBAKKT example313Obj example313Con (_root_.ProperCone.nonnegOrthant (Fin 3)) 0 :=
  satisfiesKKT_example313.satisfiesBAKKT

/-- The origin `0` does not satisfy the Robinson constraint qualification (`SatisfiesRCQ`) for
`(example313Con, _root_.ProperCone.nonnegOrthant (Fin 3))`, showing that `SatisfiesBAKKT` does
not imply
`SatisfiesRCQ`. -/
theorem not_satisfiesRCQ_example313 :
    ¬ SatisfiesRCQ example313Con (_root_.ProperCone.nonnegOrthant (Fin 3)) 0 := by
  have hInt :
      (interior (_root_.ProperCone.nonnegOrthant (Fin 3) :
        Set (EuclideanSpace ℝ (Fin 3)))).Nonempty :=
    ⟨!₂[1, 1, 1], _root_.ProperCone.mem_interior_nonnegOrthant_iff.mpr fun j ↦ by
      fin_cases j <;> norm_num⟩
  rw [satisfiesRCQ_iff_exists_fderiv_mem_neg_interior hInt]
  rintro ⟨_, d, hd⟩
  have hdf : fderiv ℝ example313Con 0 d = !₂[-d 0, -d 1, d 1] := by
    rw [example313Con_eq_clm, example313ConCLM.fderiv]
    ext j; fin_cases j <;> simp [example313ConCLM]
  rw [show example313Con 0 = 0 by ext j; fin_cases j <;> simp, zero_add, hdf, Set.mem_neg,
    _root_.ProperCone.mem_interior_nonnegOrthant_iff] at hd
  have hd1 : 0 < d 1 := by simpa using hd 1
  have hd2 : 0 < -d 1 := by simpa using hd 2
  linarith

end Optimization

end Papers.arxiv_1902_07416

end

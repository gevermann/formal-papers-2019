module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nguyen Quang Huy, Bui Trong Kien, Gue Myung Lee,
and Nguyen Van Tuyen, "Second-order optimality conditions for multiobjective optimization problems
with constraints", arXiv:1909.09795 (v1), https://arxiv.org/abs/1909.09795. Original paper
copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.MinimalTime
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Module
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Second-Order Variation Sets, Convex Adjoint Sets, and Separation Lemmas

Second-order variation sets, dual normal cones, continuous affine adjoint sets, extended-real
support functions, positive cones, the second-order interior set, and separation lemmas from
`arXiv:1909.09795v1` (`main.tex`, Section 2.2), built on top of `VariationalAnalysis.supportFun`
and `VariationalAnalysis.dualNormalCone`.

## Main declarations
- `secondOrderDescentVar`, `secondOrderAdmissibleVar`, `secondOrderTangentVar`,
  `secondOrderTangentVar_eq_liminf_infDist`, `secondOrderAdmissibleVar_compl`,
  `secondOrderDescentVar_eq_secondOrderAdmissibleVar`, `zero_mem_dualNormalCone`,
  `dualNormalCone_eq_frechetNormalCone`, `adjointSet`, `mkContinuousAffine`,
  `exists_eq_mkContinuousAffine`, `supportFun_evalPairing_eq_sSup_of_bddAbove`,
  `supportFun_evalPairing_singleton`, `posCone`, `secondOrderInteriorSet`,
  `secondOrderInteriorSet_eq_secondOrderAdmissibleVar`,
  `mem_closure_posCone_sub_of_nonempty_secondOrderInteriorSet`.
- `closure_secondOrderInteriorSet_add_subset`, `secondOrderInteriorSet_subset_posCone`,
  `secondOrderInteriorSet_eq_posCone_of_mem_posCone`, `secondOrderInteriorSet_zero_right`,
  `bddBelow_mkContinuousAffine_on_posCone_iff`, `adjointSet_posCone_secondOrder`,
  `supportFun_secondOrderInteriorSet_nonpos`, `isOpen_lt_zero_of_upperSemicontinuous`,
  `convex_lt_zero_of_convexOn`, `adjointSet_lt_zero_eq`,
  `iInter_eq_empty_iff_exists_adjointSet_sum_zero`, `exists_dual_le_of_mem_adjointSet_preimage`,
  `adjointSet_preimage_eq`.

## Source correspondence
Anchored to `main.tex` (`arXiv:1909.09795v1`, Section 2.2):
- Definitions 2.8–2.10, Remark 2.11, Definition 2.14 (`lines 360–401, 483–505, 553–561`):
  `secondOrderDescentVar`, `secondOrderDescentVar_def`, `mem_secondOrderDescentVar_iff`,
  `isOpen_secondOrderDescentVar`, `secondOrderAdmissibleVar`, `secondOrderAdmissibleVar_def`,
  `mem_secondOrderAdmissibleVar_iff`, `isOpen_secondOrderAdmissibleVar`,
  `convex_secondOrderAdmissibleVar`, `secondOrderAdmissibleVar_mono`, `secondOrderTangentVar`,
  `secondOrderTangentVar_def`, `mem_secondOrderTangentVar_iff`, `secondOrderTangentVar_mono`,
  `secondOrderTangentVar_eq_liminf_infDist`, `secondOrderAdmissibleVar_compl`,
  `secondOrderDescentVar_eq_secondOrderAdmissibleVar`, `zero_mem_dualNormalCone`,
  `dualNormalCone_eq_frechetNormalCone`, `adjointSet`, `adjointSet_def`, `mem_adjointSet_iff`,
  `mkContinuousAffine`, `mkContinuousAffine_def`, `mkContinuousAffine_apply`,
  `exists_eq_mkContinuousAffine`, `supportFun_evalPairing_eq_sSup_of_bddAbove`,
  `supportFun_evalPairing_singleton`, `posCone`, `posCone_def`, `mem_posCone_iff`,
  `subset_posCone`, `smul_mem_posCone`, `isOpen_posCone`, `convex_posCone`,
  `secondOrderInteriorSet`, `secondOrderInteriorSet_def`,
  `secondOrderInteriorSet_eq_secondOrderAdmissibleVar`, `isOpen_secondOrderInteriorSet`,
  `convex_secondOrderInteriorSet`, `mem_closure_posCone_sub_of_nonempty_secondOrderInteriorSet`.
- Lemma 2.15 (`lines 510–520`): `closure_secondOrderInteriorSet_add_subset`,
  `secondOrderInteriorSet_subset_posCone`, `secondOrderInteriorSet_eq_posCone_of_mem_posCone`,
  `secondOrderInteriorSet_zero_right`, `bddBelow_mkContinuousAffine_on_posCone_iff`,
  `adjointSet_posCone_secondOrder`, `supportFun_secondOrderInteriorSet_nonpos`.
- Lemmas 2.16–2.18 (`lines 525–565`):
  `isOpen_lt_zero_of_upperSemicontinuous`, `convex_lt_zero_of_convexOn`, `adjointSet_lt_zero_eq`,
  `iInter_eq_empty_iff_exists_adjointSet_sum_zero`, `exists_dual_le_of_mem_adjointSet_preimage`,
  `adjointSet_preimage_eq`.
-/

@[expose] public section

open Filter Set VariationalAnalysis
open scoped Topology Pointwise

namespace Papers.arxiv_1909_09795

/-! ### Part 1: Second-Order Descent, Admissible, and Tangent Variation Sets -/
section SecondOrderVariationSets
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
/-- Second-order descent variations of `f : X → ℝ` on `D : Set X` at `x : X` along `d : X`. -/
def secondOrderDescentVar (D : Set X) (f : X → ℝ) (x d : X) : Set X :=
  {wBar : X | ∃ εBar > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) εBar, ∀ w : X, ‖w‖ < εBar →
    x + ε • d + ε ^ 2 • (wBar + w) ∈ D ∧ f (x + ε • d + ε ^ 2 • (wBar + w)) < f x}
theorem secondOrderDescentVar_def (D : Set X) (f : X → ℝ) (x d : X) :
    secondOrderDescentVar D f x d = {wBar : X | ∃ εBar > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) εBar,
      ∀ w : X, ‖w‖ < εBar → x + ε • d + ε ^ 2 • (wBar + w) ∈ D ∧
        f (x + ε • d + ε ^ 2 • (wBar + w)) < f x} := rfl
@[simp, grind =] theorem mem_secondOrderDescentVar_iff {D : Set X} {f : X → ℝ} {x d wBar : X} :
    wBar ∈ secondOrderDescentVar D f x d ↔ ∃ εBar > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) εBar,
      ∀ w : X, ‖w‖ < εBar → x + ε • d + ε ^ 2 • (wBar + w) ∈ D ∧
        f (x + ε • d + ε ^ 2 • (wBar + w)) < f x := Iff.rfl
/-- Second-order admissible variations of `Ω : Set X` at `x : X` along `d : X`. -/
def secondOrderAdmissibleVar (Ω : Set X) (x d : X) : Set X :=
  {wBar : X | ∃ εBar > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) εBar, ∀ w : X, ‖w‖ < εBar →
    x + ε • d + ε ^ 2 • (wBar + w) ∈ Ω}
theorem secondOrderAdmissibleVar_def (Ω : Set X) (x d : X) :
    secondOrderAdmissibleVar Ω x d = {wBar : X | ∃ εBar > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) εBar,
      ∀ w : X, ‖w‖ < εBar → x + ε • d + ε ^ 2 • (wBar + w) ∈ Ω} := rfl
@[simp, grind =] theorem mem_secondOrderAdmissibleVar_iff {Ω : Set X} {x d wBar : X} :
    wBar ∈ secondOrderAdmissibleVar Ω x d ↔ ∃ εBar > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) εBar,
      ∀ w : X, ‖w‖ < εBar → x + ε • d + ε ^ 2 • (wBar + w) ∈ Ω := Iff.rfl
/-- The second-order admissible variation set `secondOrderAdmissibleVar Ω x d` is always open. -/
theorem isOpen_secondOrderAdmissibleVar (Ω : Set X) (x d : X) :
    IsOpen (secondOrderAdmissibleVar Ω x d) := by
  rw [Metric.isOpen_iff]; rintro wBar ⟨εBar, hεBar, hmem⟩
  refine ⟨εBar / 2, half_pos hεBar, fun w' hw' ↦ ⟨εBar / 2, half_pos hεBar, fun ε hε w hw ↦ ?_⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw'
  have hnorm : ‖(w' - wBar) + w‖ < εBar :=
    (norm_add_le _ _).trans_lt ((add_lt_add hw' hw).trans_eq (add_halves εBar))
  have hsum : wBar + ((w' - wBar) + w) = w' + w := by abel
  simpa [hsum] using hmem ε ⟨hε.1, hε.2.trans (half_lt_self hεBar)⟩ ((w' - wBar) + w) hnorm
/-- Strict-sublevel identity `secondOrderDescentVar D f x d = secondOrderAdmissibleVar ...`. -/
theorem secondOrderDescentVar_eq_secondOrderAdmissibleVar (D : Set X) (f : X → ℝ) (x d : X) :
    secondOrderDescentVar D f x d = secondOrderAdmissibleVar {z ∈ D | f z < f x} x d := rfl
/-- The second-order descent variation set `secondOrderDescentVar D f x d` is always open. -/
theorem isOpen_secondOrderDescentVar (D : Set X) (f : X → ℝ) (x d : X) :
    IsOpen (secondOrderDescentVar D f x d) :=
  secondOrderDescentVar_eq_secondOrderAdmissibleVar D f x d ▸ isOpen_secondOrderAdmissibleVar _ x d
/-- If `Ω` is convex, then `secondOrderAdmissibleVar Ω x d` is convex. -/
theorem convex_secondOrderAdmissibleVar {Ω : Set X} (hΩ : Convex ℝ Ω) (x d : X) :
    Convex ℝ (secondOrderAdmissibleVar Ω x d) := by
  rintro w₁ ⟨ε₁, hε₁, hm₁⟩ w₂ ⟨ε₂, hε₂, hm₂⟩ a b ha hb hab
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε w hw ↦ ?_⟩
  have hcomb := hΩ
    (hm₁ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ w (hw.trans_le (min_le_left _ _)))
    (hm₂ ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ w (hw.trans_le (min_le_right _ _))) ha hb hab
  have heq : a • (x + ε • d + ε ^ 2 • (w₁ + w)) + b • (x + ε • d + ε ^ 2 • (w₂ + w)) =
      x + ε • d + ε ^ 2 • ((a • w₁ + b • w₂) + w) := by
    rw [show b = 1 - a by linarith]; match_scalars <;> ring
  rwa [heq] at hcomb
/-- Monotonicity of `secondOrderAdmissibleVar` with respect to the target set. -/
theorem secondOrderAdmissibleVar_mono {Ω₁ Ω₂ : Set X} (hΩ : Ω₁ ⊆ Ω₂) (x d : X) :
    secondOrderAdmissibleVar Ω₁ x d ⊆ secondOrderAdmissibleVar Ω₂ x d :=
  fun _ ⟨εBar, hεBar, hmem⟩ ↦ ⟨εBar, hεBar, fun ε hε w hw ↦ hΩ (hmem ε hε w hw)⟩
/-- Second-order tangent variations of `Ω : Set X` at `x : X` along `d : X`. -/
def secondOrderTangentVar (Ω : Set X) (x d : X) : Set X :=
  {wBar : X | ∃ (ε : ℕ → ℝ) (w : ℕ → X), (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    Tendsto w atTop (𝓝 0) ∧ ∀ n, x + ε n • d + (ε n) ^ 2 • (wBar + w n) ∈ Ω}
theorem secondOrderTangentVar_def (Ω : Set X) (x d : X) :
    secondOrderTangentVar Ω x d = {wBar : X | ∃ (ε : ℕ → ℝ) (w : ℕ → X), (∀ n, 0 < ε n) ∧
      Tendsto ε atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 0) ∧
      ∀ n, x + ε n • d + (ε n) ^ 2 • (wBar + w n) ∈ Ω} := rfl
@[simp, grind =] theorem mem_secondOrderTangentVar_iff {Ω : Set X} {x d wBar : X} :
    wBar ∈ secondOrderTangentVar Ω x d ↔ ∃ (ε : ℕ → ℝ) (w : ℕ → X), (∀ n, 0 < ε n) ∧
      Tendsto ε atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 0) ∧
      ∀ n, x + ε n • d + (ε n) ^ 2 • (wBar + w n) ∈ Ω := Iff.rfl
/-- Monotonicity of `secondOrderTangentVar` with respect to the target set. -/
theorem secondOrderTangentVar_mono {Ω₁ Ω₂ : Set X} (hΩ : Ω₁ ⊆ Ω₂) (x d : X) :
    secondOrderTangentVar Ω₁ x d ⊆ secondOrderTangentVar Ω₂ x d :=
  fun _ ⟨ε, w, hε, hε₀, hw₀, hmem⟩ ↦ ⟨ε, w, hε, hε₀, hw₀, fun n ↦ hΩ (hmem n)⟩
private lemma mem_secondOrderTangentVar_of_one_div {Ω : Set X} {x d wBar : X}
    (hex : ∀ n : ℕ, ∃ εn : ℝ, 0 < εn ∧ εn < 1 / ((n : ℝ) + 1) ∧
      ∃ wn : X, ‖wn‖ < 1 / ((n : ℝ) + 1) ∧ x + εn • d + εn ^ 2 • (wBar + wn) ∈ Ω) :
    wBar ∈ secondOrderTangentVar Ω x d := by
  choose ε hε_pos hε_lt w hw_lt hmem using hex
  refine ⟨ε, w, hε_pos, squeeze_zero (fun n ↦ (hε_pos n).le) (fun n ↦ (hε_lt n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_, hmem⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sub_zero] using squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hw_lt n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
/-- Distance-quotient lower-limit characterization of `secondOrderTangentVar` for nonempty `Ω`. -/
theorem secondOrderTangentVar_eq_liminf_infDist {Ω : Set X} (hΩ : Ω.Nonempty) (x d : X) :
    secondOrderTangentVar Ω x d = {wBar : X | Filter.liminf
      (fun ε : ℝ ↦ ((Metric.infDist (x + ε • d + ε ^ 2 • wBar) Ω / ε ^ 2 : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) = 0} := by
  ext wBar; let G : ℝ → EReal :=
    fun ε ↦ ((Metric.infDist (x + ε • d + ε ^ 2 • wBar) Ω / ε ^ 2 : ℝ) : EReal)
  have hG_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : EReal) ≤ G ε := Eventually.of_forall fun ε ↦
    EReal.coe_nonneg.mpr (div_nonneg Metric.infDist_nonneg (sq_nonneg ε))
  change wBar ∈ secondOrderTangentVar Ω x d ↔ Filter.liminf G (𝓝[>] (0 : ℝ)) = 0
  rw [Filter.liminf_eq]; constructor
  · rintro ⟨ε, w, hε_pos, hε₀, hw₀, hmem⟩
    refine le_antisymm (sSup_le fun a ha ↦ ?_) (le_sSup hG_nonneg)
    have ha_le_norm : ∀ᶠ n in atTop, a ≤ (‖w n‖ : EReal) :=
      ((tendsto_nhdsWithin_iff.mpr ⟨hε₀, Eventually.of_forall hε_pos⟩).eventually ha).mono
        fun n hn ↦ hn.trans <| by
          rw [EReal.coe_le_coe_iff, div_le_iff₀ (sq_pos_of_pos (hε_pos n))]
          have hdist : dist (x + ε n • d + (ε n) ^ 2 • wBar)
              (x + ε n • d + (ε n) ^ 2 • (wBar + w n)) = ‖w n‖ * (ε n) ^ 2 := by
            rw [dist_eq_norm', smul_add, ← add_assoc, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (sq_nonneg _), mul_comm]
          exact (Metric.infDist_le_dist_of_mem (hmem n)).trans_eq hdist
    exact ge_of_tendsto
      (continuous_coe_real_ereal.continuousAt.tendsto.comp (by simpa using hw₀.norm)) ha_le_norm
  · intro hlim; refine mem_secondOrderTangentVar_of_one_div fun n ↦ ?_
    let δ : ℝ := 1 / ((n : ℝ) + 1); have hδ : 0 < δ := by positivity
    have hnot_sub : ¬ ∀ t ∈ Set.Ioo (0 : ℝ) δ, ((δ / 2 : ℝ) : EReal) ≤ G t := fun hall ↦ by
      have hle : ((δ / 2 : ℝ) : EReal) ≤ sSup {a | ∀ᶠ t in 𝓝[>] (0 : ℝ), a ≤ G t} :=
        le_sSup (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hall)
      rw [hlim, EReal.coe_nonpos] at hle; linarith
    push Not at hnot_sub; rcases hnot_sub with ⟨εn, ⟨hεn_pos, hεn_lt⟩, hG_lt⟩
    have hεn_sq : 0 < εn ^ 2 := sq_pos_of_pos hεn_pos
    obtain ⟨y, hyΩ, hydist⟩ := (Metric.infDist_lt_iff hΩ).mp
      ((div_lt_iff₀ hεn_sq).mp ((EReal.coe_lt_coe_iff.mp hG_lt).trans (half_lt_self hδ)))
    refine ⟨εn, hεn_pos, hεn_lt, (1 / εn ^ 2) • (y - (x + εn • d + εn ^ 2 • wBar)), ?_, ?_⟩
    · rwa [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_lt_iff₀ hεn_sq,
        mul_comm, ← dist_eq_norm']
    · have heq : x + εn • d +
          εn ^ 2 • (wBar + (1 / εn ^ 2) • (y - (x + εn • d + εn ^ 2 • wBar))) = y := by
        rw [smul_add, smul_smul, mul_one_div_cancel hεn_sq.ne', one_smul]; abel
      rwa [heq]
/-- Complement duality between `secondOrderAdmissibleVar` and `secondOrderTangentVar`. -/
theorem secondOrderAdmissibleVar_compl (Ω : Set X) (x d : X) :
    secondOrderAdmissibleVar Ωᶜ x d = (secondOrderTangentVar Ω x d)ᶜ := by
  ext wBar; rw [mem_secondOrderAdmissibleVar_iff, Set.mem_compl_iff]; constructor
  · rintro ⟨εBar, hεBar, hmem⟩ ⟨ε, w, hε_pos, hε₀, hw₀, htan⟩
    have hw_ev : ∀ᶠ n in atTop, ‖w n‖ < εBar :=
      (show Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 0) by simpa using hw₀.norm).eventually
        (Iio_mem_nhds hεBar)
    obtain ⟨n, hεn, hwn⟩ := ((hε₀.eventually (Iio_mem_nhds hεBar)).and hw_ev).exists
    exact hmem (ε n) ⟨hε_pos n, hεn⟩ (w n) hwn (htan n)
  · intro hnot; by_contra hnot_adm; push Not at hnot_adm
    refine hnot (mem_secondOrderTangentVar_of_one_div fun n ↦ ?_)
    obtain ⟨εn, ⟨hεn_pos, hεn_lt⟩, wn, hwn_lt, hnc⟩ := hnot_adm (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨εn, hεn_pos, hεn_lt, wn, hwn_lt, Set.notMem_compl_iff.mp hnc⟩
end SecondOrderVariationSets

/-! ### Part 2: Dual Normal Cone, Adjoint Set, Support Function, Positive Cone, and $Q^\circ$ -/
section ConvexDualityPrimitives
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
/-- At any `x ∈ C`, the zero functional belongs to `dualNormalCone C x`. -/
theorem zero_mem_dualNormalCone {C : Set X} {x : X} (hx : x ∈ C) :
    (0 : X →L[ℝ] ℝ) ∈ dualNormalCone C x :=
  zero_mem_dualNormalCone_iff.2 hx
/-- For a convex set `C` in a real seminormed space, `dualNormalCone C x` coincides with
`frechetNormalCone C x`. -/
theorem dualNormalCone_eq_frechetNormalCone {C : Set X} {x : X} (hC : Convex ℝ C) :
    dualNormalCone C x = frechetNormalCone C x := by
  ext ξ; rw [mem_dualNormalCone_iff, mem_frechetNormalCone_iff_exists_pos]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦
    (h y hy).trans (by positivity)⟩⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  by_cases hnorm : ‖y - x‖ = 0
  · have hle := ξ.le_opNorm (y - x); rw [hnorm, mul_zero] at hle; exact (le_abs_self _).trans hle
  · have hpos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := h _ (div_pos hη hpos); let t : ℝ := min 1 (δ / (2 * ‖y - x‖))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
    have hyt_mem : (1 - t) • x + t • y ∈ C :=
      hC hx hy (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (by ring)
    have hyt_sub : (1 - t) • x + t • y - x = t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hyt_norm : ‖(1 - t) • x + t • y - x‖ < δ := by
      rw [hyt_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖y - x‖ ≤ (δ / (2 * ‖y - x‖)) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    have hineq := hball _ hyt_mem hyt_norm
    rw [hyt_sub, ξ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hineq
    have hineq' : t * ξ (y - x) ≤ t * ((η / ‖y - x‖) * ‖y - x‖) := by linarith
    rw [div_mul_cancel₀ η hpos.ne', mul_le_mul_iff_right₀ ht_pos] at hineq'; linarith
/-- Continuous affine adjoint set `C⁺ = {φ : ContinuousAffineMap ℝ X ℝ | ∀ x ∈ C, 0 ≤ φ x}`. -/
def adjointSet (C : Set X) : Set (ContinuousAffineMap ℝ X ℝ) := {φ | ∀ x ∈ C, 0 ≤ φ x}
theorem adjointSet_def (C : Set X) : adjointSet C = {φ | ∀ x ∈ C, 0 ≤ φ x} := rfl
@[simp, grind =] theorem mem_adjointSet_iff {C : Set X} {φ : ContinuousAffineMap ℝ X ℝ} :
    φ ∈ adjointSet C ↔ ∀ x ∈ C, 0 ≤ φ x := Iff.rfl
/-- Continuous affine functional `x ↦ -xStar x + t` built from `xStar : X →L[ℝ] ℝ` and `t : ℝ`. -/
def mkContinuousAffine (xStar : X →L[ℝ] ℝ) (t : ℝ) : ContinuousAffineMap ℝ X ℝ :=
  (-xStar).toContinuousAffineMap + ContinuousAffineMap.const ℝ X t
theorem mkContinuousAffine_def (xStar : X →L[ℝ] ℝ) (t : ℝ) : mkContinuousAffine xStar t =
    (-xStar).toContinuousAffineMap + ContinuousAffineMap.const ℝ X t := rfl
@[simp, grind =] theorem mkContinuousAffine_apply (xStar : X →L[ℝ] ℝ) (t : ℝ) (x : X) :
    mkContinuousAffine xStar t x = -xStar x + t := rfl
/-- Every continuous affine functional `φ` equals `mkContinuousAffine xStar t`. -/
theorem exists_eq_mkContinuousAffine (φ : ContinuousAffineMap ℝ X ℝ) :
    ∃ (xStar : X →L[ℝ] ℝ) (t : ℝ), φ = mkContinuousAffine xStar t :=
  ⟨-φ.contLinear, φ 0, ContinuousAffineMap.ext fun x ↦ by simpa using congr_fun φ.decomp x⟩
/-- Coerced real supremum formula for `supportFun (evalPairing X) C xStar` on nonempty bounded-above
sets `C`. -/
theorem supportFun_evalPairing_eq_sSup_of_bddAbove {xStar : X →L[ℝ] ℝ} {C : Set X}
    (hC : C.Nonempty) (hbdd : BddAbove ((fun c : X ↦ xStar c) '' C)) :
    supportFun (evalPairing X) C xStar = ((sSup ((fun c : X ↦ xStar c) '' C) : ℝ) : EReal) := by
  have hub : supportFun (evalPairing X) C xStar ≤
      ((sSup ((fun c : X ↦ xStar c) '' C) : ℝ) : EReal) :=
    (supportFun_le_iff (evalPairing X)).2 fun c hc ↦ EReal.coe_le_coe_iff.2
      (by rw [evalPairing_apply]; exact le_csSup hbdd ⟨c, hc, rfl⟩)
  refine le_antisymm hub ?_; obtain ⟨c₀, hc₀⟩ := hC
  have hbot : supportFun (evalPairing X) C xStar ≠ ⊥ := fun hEq ↦
    EReal.coe_ne_bot _ (le_bot_iff.1 (hEq ▸ le_supportFun (evalPairing X) hc₀ xStar))
  have htop : supportFun (evalPairing X) C xStar ≠ ⊤ := fun hEq ↦
    EReal.coe_ne_top _ (top_le_iff.1 (hEq ▸ hub))
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
  refine csSup_le (Set.Nonempty.image _ ⟨c₀, hc₀⟩) ?_; rintro _ ⟨c, hc, rfl⟩
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
  simpa using le_supportFun (evalPairing X) hc xStar
/-- The support function `supportFun (evalPairing X)` of `{c}` evaluates to `(xStar c : EReal)`. -/
@[simp] theorem supportFun_evalPairing_singleton (xStar : X →L[ℝ] ℝ) (c : X) :
    supportFun (evalPairing X) {c} xStar = (xStar c : EReal) :=
  le_antisymm ((supportFun_le_iff (evalPairing X)).2 fun z hz ↦ by
    rw [Set.mem_singleton_iff.1 hz, evalPairing_apply])
    (by simpa using le_supportFun (evalPairing X) (Set.mem_singleton c) xStar)
end ConvexDualityPrimitives
section PosCone
/-- Strict positive cone generated by `S : Set X` (`t • s` for `t > 0` and `s ∈ S`). -/
def posCone {X : Type*} [SMul ℝ X] (S : Set X) : Set X :=
  {v : X | ∃ t > (0 : ℝ), ∃ s ∈ S, v = t • s}
theorem posCone_def {X : Type*} [SMul ℝ X] (S : Set X) :
    posCone S = {v : X | ∃ t > (0 : ℝ), ∃ s ∈ S, v = t • s} := rfl
@[simp, grind =] theorem mem_posCone_iff {X : Type*} [SMul ℝ X] {S : Set X} {v : X} :
    v ∈ posCone S ↔ ∃ t > (0 : ℝ), ∃ s ∈ S, v = t • s := Iff.rfl
/-- Every subset `S` is contained in its positive cone `posCone S`. -/
theorem subset_posCone {X : Type*} [MulAction ℝ X] (S : Set X) : S ⊆ posCone S :=
  fun s hs ↦ ⟨1, zero_lt_one, s, hs, (one_smul ℝ s).symm⟩
/-- Positive scalar multiples of elements in `posCone S` remain in `posCone S`. -/
theorem smul_mem_posCone {X : Type*} [MulAction ℝ X] {S : Set X} {v : X} {t : ℝ}
    (ht : 0 < t) (hv : v ∈ posCone S) : t • v ∈ posCone S := by
  rcases hv with ⟨t', ht', s, hs, rfl⟩
  exact ⟨t * t', mul_pos ht ht', s, hs, (mul_smul t t' s).symm⟩
private lemma posCone_idem {X : Type*} [MulAction ℝ X] (S : Set X) :
    posCone (posCone S) = posCone S :=
  Subset.antisymm (fun _ ⟨_, ht, _, hu, hEq⟩ ↦ hEq ▸ smul_mem_posCone ht hu) (subset_posCone _)
/-- The positive cone generated by an open set in a real seminormed space is open. -/
theorem isOpen_posCone {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}
    (hS : IsOpen S) : IsOpen (posCone S) := by
  rw [Metric.isOpen_iff]; rintro _ ⟨t, ht, s, hs, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS s hs
  refine ⟨t * r, mul_pos ht hr, fun u hu ↦ ⟨t, ht, (1 / t) • u, hball ?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
    have hsub : (1 / t) • u - s = (1 / t) • (u - t • s) := by
      rw [smul_sub, smul_smul, one_div_mul_cancel ht.ne', one_smul]
    rwa [hsub, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_lt_iff₀ ht]
  · rw [smul_smul, mul_one_div_cancel ht.ne', one_smul]
/-- The positive cone generated by a convex set is convex. -/
theorem convex_posCone {X : Type*} [AddCommMonoid X] [Module ℝ X] {S : Set X}
    (hS : Convex ℝ S) : Convex ℝ (posCone S) := by
  rintro _ ⟨t₁, ht₁, s₁, hs₁, rfl⟩ _ ⟨t₂, ht₂, s₂, hs₂, rfl⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using ⟨t₂, ht₂, s₂, hs₂, rfl⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simpa using ⟨t₁, ht₁, s₁, hs₁, rfl⟩
  let t : ℝ := a * t₁ + b * t₂; have ht : 0 < t := by positivity
  refine ⟨t, ht, (a * t₁ / t) • s₁ + (b * t₂ / t) • s₂,
    hS hs₁ hs₂ (by positivity) (by positivity) (by rw [← add_div, div_self ht.ne']), ?_⟩
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne']
end PosCone
section SecondOrderInteriorSet
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
/-- Second-order interior set `Q°(x, d)` via scaled difference sets over `ε ∈ (0, εBar)`. -/
noncomputable def secondOrderInteriorSet (Q : Set X) (x d : X) : Set X :=
  ⋃ εBar > (0 : ℝ), ⋂ ε ∈ Set.Ioo (0 : ℝ) εBar, ⋂ (w : X) (_ : ‖w‖ < εBar),
    ((1 / ε ^ 2 : ℝ) • ((fun q ↦ q - x - ε • d) '' Q)) + {w}
theorem secondOrderInteriorSet_def (Q : Set X) (x d : X) :
    secondOrderInteriorSet Q x d = ⋃ εBar > (0 : ℝ), ⋂ ε ∈ Set.Ioo (0 : ℝ) εBar,
      ⋂ (w : X) (_ : ‖w‖ < εBar), ((1 / ε ^ 2 : ℝ) • ((fun q ↦ q - x - ε • d) '' Q)) + {w} := rfl
/-- Exact equality `secondOrderInteriorSet Q x d = secondOrderAdmissibleVar Q x d`. -/
theorem secondOrderInteriorSet_eq_secondOrderAdmissibleVar (Q : Set X) (x d : X) :
    secondOrderInteriorSet Q x d = secondOrderAdmissibleVar Q x d := by
  ext wBar
  simp only [secondOrderInteriorSet_def, Set.mem_iUnion, Set.mem_iInter, exists_prop,
    mem_secondOrderAdmissibleVar_iff]
  refine exists_congr fun εBar ↦ and_congr_right' (forall₂_congr fun ε hε ↦ ?_)
  have hε_sq : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε.1).ne'
  have hmem_eq : ∀ w : X, wBar ∈ ((1 / ε ^ 2 : ℝ) • ((fun q ↦ q - x - ε • d) '' Q)) + {w} ↔
      x + ε • d + ε ^ 2 • (wBar - w) ∈ Q := fun w ↦ by
    simp only [Set.add_singleton, Set.mem_image]; constructor
    · rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hEq⟩
      have h1 : ε ^ 2 • (wBar - w) = ε ^ 2 • ((1 / ε ^ 2 : ℝ) • (q - x - ε • d)) :=
        congrArg (ε ^ 2 • ·) (eq_sub_of_add_eq hEq).symm
      rw [smul_smul, mul_one_div_cancel hε_sq, one_smul] at h1
      have hq_eq : q = x + ε • d + ε ^ 2 • (wBar - w) := by rw [h1]; abel
      rwa [← hq_eq]
    · intro hq
      refine ⟨(1 / ε ^ 2 : ℝ) • ((x + ε • d + ε ^ 2 • (wBar - w)) - x - ε • d),
        ⟨_, ⟨_, hq, rfl⟩, rfl⟩, ?_⟩
      have hsub : x + ε • d + ε ^ 2 • (wBar - w) - x - ε • d = ε ^ 2 • (wBar - w) := by abel
      rw [hsub, smul_smul, one_div_mul_cancel hε_sq, one_smul, sub_add_cancel]
  simp_rw [hmem_eq]
  exact ⟨fun h w hw ↦ by simpa [sub_neg_eq_add] using h (-w) (by simpa using hw),
    fun h w hw ↦ by simpa [sub_eq_add_neg] using h (-w) (by simpa using hw)⟩
/-- The second-order interior set `secondOrderInteriorSet Q x d` is always open. -/
theorem isOpen_secondOrderInteriorSet (Q : Set X) (x d : X) :
    IsOpen (secondOrderInteriorSet Q x d) :=
  secondOrderInteriorSet_eq_secondOrderAdmissibleVar Q x d ▸ isOpen_secondOrderAdmissibleVar Q x d
/-- If `Q` is convex, then `secondOrderInteriorSet Q x d` is convex. -/
theorem convex_secondOrderInteriorSet {Q : Set X} (hQ : Convex ℝ Q) (x d : X) :
    Convex ℝ (secondOrderInteriorSet Q x d) :=
  secondOrderInteriorSet_eq_secondOrderAdmissibleVar Q x d ▸ convex_secondOrderAdmissibleVar hQ x d
/-- Nonemptiness of `secondOrderInteriorSet Q x d` implies `d ∈ closure (posCone (Q - {x}))`. -/
theorem mem_closure_posCone_sub_of_nonempty_secondOrderInteriorSet {Q : Set X} {x d : X}
    (hne : (secondOrderInteriorSet Q x d).Nonempty) : d ∈ closure (posCone (Q - {x})) := by
  rw [secondOrderInteriorSet_eq_secondOrderAdmissibleVar] at hne
  rcases hne with ⟨wBar, εBar, hεBar, hmem⟩
  let ε : ℕ → ℝ := fun n ↦ min (εBar / 2) (1 / ((n : ℝ) + 1))
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ lt_min (half_pos hεBar) (by positivity)
  have hε_lt : ∀ n, ε n < εBar := fun n ↦ (min_le_left _ _).trans_lt (half_lt_self hεBar)
  have hε₀ : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun n ↦ (hε_pos n).le)
    (fun n ↦ min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n ↦ d + ε n • wBar, fun n ↦ ?_,
    by simpa using tendsto_const_nhds.add (hε₀.smul_const wBar)⟩
  have hq : x + ε n • d + (ε n) ^ 2 • wBar ∈ Q := by
    simpa using hmem (ε n) ⟨hε_pos n, hε_lt n⟩ 0 (by simpa using hεBar)
  refine ⟨1 / ε n, by positivity, x + ε n • d + (ε n) ^ 2 • wBar - x,
    Set.sub_mem_sub hq (Set.mem_singleton x), ?_⟩
  have hsub : x + ε n • d + (ε n) ^ 2 • wBar - x = ε n • (d + ε n • wBar) := by
    rw [smul_add, smul_smul, ← sq]; abel
  rw [hsub, smul_smul, one_div_mul_cancel (hε_pos n).ne', one_smul]
end SecondOrderInteriorSet

/-! ### Part 3: Cone-Recession Stability, Equality, and Adjoint Characterization -/
private lemma nonpos_of_pos_mul_le {c A : ℝ} (h : ∀ s > (0 : ℝ), s * c ≤ A) : c ≤ 0 := by
  by_contra hc; push Not at hc; let s : ℝ := max 1 ((A + 1) / c)
  have hle := h s (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hm : A + 1 ≤ s * c := (div_mul_cancel₀ (A + 1) hc.ne').symm.trans_le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hc.le)
  linarith
private lemma nonneg_of_pos_mul_le {c A : ℝ} (h : ∀ s > (0 : ℝ), s * c ≤ A) : 0 ≤ A :=
  le_of_forall_pos_le_add fun η hη ↦ by
    let s : ℝ := η / (|c| + 1); have hs : 0 < s := div_pos hη (by positivity); have hle := h s hs
    have habs : -(s * |c|) ≤ s * c := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le c) hs.le
    have hs_lt : s * |c| ≤ η := by
      dsimp [s]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg c]
    linarith
section SecondOrderInteriorConeCalculus
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
private lemma mem_posCone_posCone_interior_sub_iff {Q : Set X} {x d v : X} :
    v ∈ posCone (posCone (interior Q - {x}) - {d}) ↔
      ∃ r > (0 : ℝ), ∃ τ > (0 : ℝ), x + r • d + τ • v ∈ interior Q := by
  simp only [mem_posCone_iff, Set.sub_singleton, Set.mem_image]; constructor
  · rintro ⟨t, ht, _, ⟨u, ⟨s, hs, _, ⟨q₀, hq₀, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨1 / s, by positivity, 1 / (t * s), by positivity, ?_⟩
    have heq : x + (1 / s) • d + (1 / (t * s)) • (t • (s • (q₀ - x) - d)) = q₀ := by
      match_scalars <;> field_simp [ht.ne', hs.ne'] <;> ring
    rwa [heq]
  · rintro ⟨r, hr, τ, hτ, hq₀⟩
    refine ⟨r / τ, div_pos hr hτ, (1 / r) • (x + r • d + τ • v - x) - d,
      ⟨(1 / r) • (x + r • d + τ • v - x), ⟨1 / r, by positivity, _, ⟨_, hq₀, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    symm; match_scalars <;> field_simp [hr.ne', hτ.ne'] <;> ring
private lemma nonempty_posCone_posCone_interior_sub {Q : Set X} (hQ_int : (interior Q).Nonempty)
    (x d : X) : (posCone (posCone (interior Q - {x}) - {d})).Nonempty := by
  obtain ⟨q₀, hq₀⟩ := hQ_int
  refine ⟨q₀ - x - d, mem_posCone_posCone_interior_sub_iff.mpr ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩⟩
  have heq : x + (1 : ℝ) • d + (1 : ℝ) • (q₀ - x - d) = q₀ := by simp only [one_smul]; abel
  rwa [heq]
private lemma exists_pos_lt₅ {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) (h₄ : 0 < a₄) (h₅ : 0 < a₅) :
    ∃ b > 0, b ≤ a₁ ∧ b ≤ a₂ ∧ b ≤ a₃ ∧ b ≤ a₄ ∧ b ≤ a₅ :=
  ⟨min (min a₁ a₂) (min a₃ (min a₄ a₅)), lt_min (lt_min h₁ h₂) (lt_min h₃ (lt_min h₄ h₅)),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
/-- Recession cone stability of `secondOrderInteriorSet` for any convex set `Q`. -/
theorem closure_secondOrderInteriorSet_add_subset {Q : Set X} (hQ_conv : Convex ℝ Q) (x d : X) :
    closure (secondOrderInteriorSet Q x d) + posCone (posCone (interior Q - {x}) - {d}) ⊆
      secondOrderInteriorSet Q x d := by
  rintro _ ⟨w₀, hw₀, v, hv, rfl⟩
  obtain ⟨r, hr, τ, hτ, hq₀⟩ := mem_posCone_posCone_interior_sub_iff.mp hv
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hq₀)
  have hη : 0 < δ / (3 * τ) := by positivity
  obtain ⟨w₁, hw₁, hw₀₁⟩ := Metric.mem_closure_iff.mp hw₀ (δ / (3 * τ)) hη
  rw [dist_eq_norm] at hw₀₁
  rw [secondOrderInteriorSet_eq_secondOrderAdmissibleVar, mem_secondOrderAdmissibleVar_iff] at hw₁ ⊢
  rcases hw₁ with ⟨ε₁, hε₁, hm₁⟩; let K : ℝ := 2 * (2 * r / τ + r ^ 2 / τ ^ 2 + 1 / τ) * (‖w₁‖ + 1)
  have hK : 0 < K := by positivity
  obtain ⟨b, hb, hb1, hbτ, hbr, hbε₁, hbK⟩ :=
    exists_pos_lt₅ zero_lt_one (half_pos hτ) (div_pos hτ (by positivity : 0 < 2 * r))
      (half_pos hε₁) (div_pos hδ (by positivity : 0 < 3 * τ * K))
  refine ⟨min b (δ / (3 * τ)), lt_min hb hη, fun ε hε w hw ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1; have hε_b : ε < b := hε.2.trans_le (min_le_left _ _)
  have hε_lt1 : ε < 1 := hε_b.trans_le hb1; have hε_ltτ : ε < τ / 2 := hε_b.trans_le hbτ
  have hε_ltr : ε < τ / (2 * r) := hε_b.trans_le hbr
  have hε_ltε₁ : ε < ε₁ / 2 := hε_b.trans_le hbε₁
  have hε_ltK : ε < δ / (3 * τ * K) := hε_b.trans_le hbK; have hε_sq_lt : ε ^ 2 < ε := by nlinarith
  let lam : ℝ := ε ^ 2 / τ; have hlam_pos : 0 < lam := div_pos (sq_pos_of_pos hε_pos) hτ
  have hlam_lt : lam < 1 / 2 := by dsimp [lam]; rw [div_lt_iff₀ hτ]; linarith
  have h1_lam : 1 / 2 < 1 - lam := by linarith
  have h1_lam_pos : 0 < 1 - lam := by linarith
  let eps' : ℝ := (ε - lam * r) / (1 - lam)
  have heps'_pos : 0 < eps' := by
    dsimp [eps', lam]; refine div_pos ?_ h1_lam_pos
    have hrt : ε * r / τ < 1 / 2 := by
      rw [div_lt_iff₀ hτ]; have h1 := mul_lt_mul_of_pos_right hε_ltr hr
      have h2 : τ / (2 * r) * r = τ / 2 := by field_simp [hr.ne']
      linarith
    have hrew : ε - ε ^ 2 / τ * r = ε * (1 - ε * r / τ) := by ring
    rw [hrew]; exact mul_pos hε_pos (by linarith)
  have heps'_lt : eps' < ε₁ := by
    dsimp [eps']; rw [div_lt_iff₀ h1_lam_pos]; nlinarith [mul_pos hlam_pos hr]
  have hp_mem : x + eps' • d + eps' ^ 2 • w₁ ∈ Q := by
    simpa using hm₁ eps' ⟨heps'_pos, heps'_lt⟩ 0 (by simpa using hε₁)
  let mu : ℝ := (1 - r / τ * ε) ^ 2 / (1 - lam); have hτ_sub : τ - ε ^ 2 ≠ 0 := by linarith
  have hmu_bound : |1 - mu| * ‖w₁‖ < δ / (3 * τ) := by
    have hnum_eq : 1 - mu = (2 * r / τ * ε - (r ^ 2 / τ ^ 2 + 1 / τ) * ε ^ 2) / (1 - lam) := by
      dsimp [mu, lam]; field_simp [h1_lam_pos.ne', hτ.ne', hτ_sub]; ring
    have hnum_abs : |1 - mu| ≤ 2 * (2 * r / τ + r ^ 2 / τ ^ 2 + 1 / τ) * ε := by
      rw [hnum_eq, abs_div, abs_of_pos h1_lam_pos, div_le_iff₀ h1_lam_pos]
      have ha : 0 ≤ 2 * r / τ := by positivity
      have hb' : 0 ≤ r ^ 2 / τ ^ 2 + 1 / τ := by positivity
      have habs : |2 * r / τ * ε - (r ^ 2 / τ ^ 2 + 1 / τ) * ε ^ 2| ≤
          (2 * r / τ + r ^ 2 / τ ^ 2 + 1 / τ) * ε := by rw [abs_le]; constructor <;> nlinarith
      have hpos_c : 0 ≤ (2 * r / τ + r ^ 2 / τ ^ 2 + 1 / τ) * ε := by positivity
      exact habs.trans (by nlinarith)
    calc |1 - mu| * ‖w₁‖ ≤ 2 * (2 * r / τ + r ^ 2 / τ ^ 2 + 1 / τ) * ε * (‖w₁‖ + 1) := by
          nlinarith [norm_nonneg w₁, abs_nonneg (1 - mu)]
      _ = K * ε := by dsimp [K]; ring
      _ < K * (δ / (3 * τ * K)) := mul_lt_mul_of_pos_left hε_ltK hK
      _ = δ / (3 * τ) := by field_simp [hK.ne', hτ.ne']
  let u : X := τ • ((w₀ - w₁) + (1 - mu) • w₁ + w)
  have hu_norm : ‖u‖ < δ := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg hτ.le]
    have htri : ‖(w₀ - w₁) + (1 - mu) • w₁ + w‖ ≤ ‖w₀ - w₁‖ + |1 - mu| * ‖w₁‖ + ‖w‖ := by
      calc ‖(w₀ - w₁) + (1 - mu) • w₁ + w‖ ≤ ‖(w₀ - w₁) + (1 - mu) • w₁‖ + ‖w‖ := norm_add_le _ _
        _ ≤ ‖w₀ - w₁‖ + ‖(1 - mu) • w₁‖ + ‖w‖ := add_le_add_left (norm_add_le _ _) _
        _ = ‖w₀ - w₁‖ + |1 - mu| * ‖w₁‖ + ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hw_lt : ‖w‖ < δ / (3 * τ) := hw.trans_le (min_le_right _ _)
    have h3 : δ / (3 * τ) + δ / (3 * τ) + δ / (3 * τ) = δ / τ := by field_simp [hτ.ne']; ring
    exact (mul_lt_mul_of_pos_left (by linarith) hτ).trans_eq (mul_div_cancel₀ δ hτ.ne')
  have hqu_mem : x + r • d + τ • v + u ∈ Q :=
    interior_subset (hball (by rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]))
  have hconv_mem := hQ_conv hp_mem hqu_mem h1_lam_pos.le hlam_pos.le (sub_add_cancel 1 lam)
  have hcomb_eq : (1 - lam) • (x + eps' • d + eps' ^ 2 • w₁) + lam • (x + r • d + τ • v + u) =
      x + ε • d + ε ^ 2 • (w₀ + v + w) := by
    dsimp [u]
    match_scalars <;> dsimp [eps', mu, lam] <;> field_simp [h1_lam_pos.ne', hτ.ne', hτ_sub] <;> ring
  rwa [hcomb_eq] at hconv_mem
/-- Inclusion `secondOrderInteriorSet Q x d ⊆ posCone (posCone (interior Q - {x}) - {d})`. -/
theorem secondOrderInteriorSet_subset_posCone (Q : Set X) (x d : X) :
    secondOrderInteriorSet Q x d ⊆ posCone (posCone (interior Q - {x}) - {d}) := by
  intro wBar hwBar
  rw [secondOrderInteriorSet_eq_secondOrderAdmissibleVar, mem_secondOrderAdmissibleVar_iff] at hwBar
  rcases hwBar with ⟨εBar, hεBar, hmem⟩; let ε : ℝ := εBar / 2
  have hε : 0 < ε := half_pos hεBar; have hε_sq : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine mem_posCone_posCone_interior_sub_iff.mpr ⟨ε, hε, ε ^ 2, hε_sq,
    mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε ^ 2 * εBar, mul_pos hε_sq hεBar, ?_⟩)⟩
  intro z hz; rw [Metric.mem_ball, dist_eq_norm] at hz
  let w : X := (1 / ε ^ 2) • (z - (x + ε • d + ε ^ 2 • wBar))
  have hw : ‖w‖ < εBar := by
    dsimp [w]; rwa [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_lt_iff₀ hε_sq]
  have hz_eq : x + ε • d + ε ^ 2 • (wBar + w) = z := by
    dsimp [w]; rw [smul_add, smul_smul, mul_one_div_cancel hε_sq.ne', one_smul]; abel
  exact hz_eq ▸ hmem ε ⟨hε, half_lt_self hεBar⟩ w hw
/-- Radial equality `secondOrderInteriorSet Q x d = posCone (posCone (interior Q - {x}) - {d})`
and nonemptiness when `Q` is convex with nonempty interior, `x ∈ Q`, and `d ∈ posCone (Q - {x})`. -/
theorem secondOrderInteriorSet_eq_posCone_of_mem_posCone {Q : Set X} (hQ_conv : Convex ℝ Q)
    (hQ_int : (interior Q).Nonempty) {x d : X} (hx : x ∈ Q) (hd : d ∈ posCone (Q - {x})) :
    secondOrderInteriorSet Q x d = posCone (posCone (interior Q - {x}) - {d}) ∧
      (secondOrderInteriorSet Q x d).Nonempty := by
  have hzero_cl : (0 : X) ∈ closure (secondOrderInteriorSet Q x d) := by
    obtain ⟨q₀, hq₀⟩ := hQ_int
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hq₀)
    simp only [mem_posCone_iff, Set.sub_singleton, Set.mem_image] at hd
    rcases hd with ⟨s, hs, _, ⟨q₁, hq₁, rfl⟩, hd_eq⟩
    let r₁ : ℝ := 1 / s; have hr₁ : 0 < r₁ := by positivity
    have hq₁_eq : x + r₁ • d = q₁ := by
      dsimp [r₁]; rw [hd_eq, smul_smul, one_div_mul_cancel hs.ne', one_smul, add_sub_cancel]
    have hθ_mem : ∀ θ > (0 : ℝ), θ • (q₀ - x) ∈ secondOrderInteriorSet Q x d := fun θ hθ ↦ by
      rw [secondOrderInteriorSet_eq_secondOrderAdmissibleVar, mem_secondOrderAdmissibleVar_iff]
      obtain ⟨εBar, hεBar, hb1, hbr₁, hbθ, hbδ, _⟩ :=
        exists_pos_lt₅ zero_lt_one (half_pos hr₁) (by positivity : 0 < 1 / (2 * θ))
          (mul_pos hθ hδ) zero_lt_one
      refine ⟨εBar, hεBar, fun ε hε w hw ↦ ?_⟩; have hε_pos : 0 < ε := hε.1
      have hε_lt1 : ε < 1 := hε.2.trans_le hb1; have hε_ltr₁ : ε < r₁ / 2 := hε.2.trans_le hbr₁
      have hε_ltθ : ε < 1 / (2 * θ) := hε.2.trans_le hbθ
      have hw_lt : ‖w‖ < θ * δ := hw.trans_le hbδ; let α : ℝ := ε / r₁; let β : ℝ := ε ^ 2 * θ
      have hα_pos : 0 < α := div_pos hε_pos hr₁
      have hβ_pos : 0 < β := mul_pos (sq_pos_of_pos hε_pos) hθ
      have hα_lt : α < 1 / 2 := by dsimp [α]; rw [div_lt_iff₀ hr₁]; linarith
      have hβ_lt : β < 1 / 2 := by
        dsimp [β]; have h1 : ε ^ 2 * θ < ε * θ := mul_lt_mul_of_pos_right (by nlinarith) hθ
        have hm := mul_lt_mul_of_pos_right hε_ltθ hθ
        have hc : 1 / (2 * θ) * θ = 1 / 2 := by field_simp [hθ.ne']
        linarith
      have hqu_mem : q₀ + (1 / θ) • w ∈ Q := interior_subset (hball (by
        rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), one_div, inv_mul_lt_iff₀ hθ]))
      have hp_ab : 0 < α + β := add_pos hα_pos hβ_pos
      have h12 : (α / (α + β)) • q₁ + (β / (α + β)) • (q₀ + (1 / θ) • w) ∈ Q :=
        hQ_conv hq₁ hqu_mem (by positivity) (by positivity) (by rw [← add_div, div_self hp_ab.ne'])
      have h123 := hQ_conv hx h12 (by linarith : 0 ≤ 1 - (α + β)) hp_ab.le
        (sub_add_cancel 1 (α + β))
      have hcomb_eq : (1 - (α + β)) • x + (α + β) • ((α / (α + β)) • q₁ +
          (β / (α + β)) • (q₀ + (1 / θ) • w)) = x + ε • d + ε ^ 2 • (θ • (q₀ - x) + w) := by
        rw [← hq₁_eq]
        match_scalars <;> dsimp [α, β] <;> field_simp [hp_ab.ne', hr₁.ne', hθ.ne']; ring
      rwa [hcomb_eq] at h123
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • (q₀ - x), fun n ↦ hθ_mem _ (by positivity), ?_⟩
    have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (q₀ - x)
    rwa [zero_smul] at hlim
  have hEq : secondOrderInteriorSet Q x d = posCone (posCone (interior Q - {x}) - {d}) :=
    Subset.antisymm (secondOrderInteriorSet_subset_posCone Q x d) fun v hv ↦
      closure_secondOrderInteriorSet_add_subset hQ_conv x d ⟨0, hzero_cl, v, hv, zero_add v⟩
  exact ⟨hEq, hEq ▸ nonempty_posCone_posCone_interior_sub hQ_int x d⟩
/-- At `d = 0`, `secondOrderInteriorSet Q x 0 = posCone (interior Q - {x})` and is nonempty. -/
theorem secondOrderInteriorSet_zero_right {Q : Set X} (hQ_conv : Convex ℝ Q)
    (hQ_int : (interior Q).Nonempty) {x : X} (hx : x ∈ Q) :
    secondOrderInteriorSet Q x 0 = posCone (interior Q - {x}) ∧
      (secondOrderInteriorSet Q x 0).Nonempty := by
  obtain ⟨hEq, hne⟩ := secondOrderInteriorSet_eq_posCone_of_mem_posCone hQ_conv hQ_int hx
    ⟨1, zero_lt_one, 0, ⟨x, hx, x, rfl, sub_self x⟩, (smul_zero 1).symm⟩
  have hsub_zero : posCone (interior Q - {x}) - {(0 : X)} = posCone (interior Q - {x}) := by
    ext; simp
  rw [hsub_zero, posCone_idem] at hEq; exact ⟨hEq, hne⟩
private lemma apply_nonpos_on_posCone_secondOrder {Q : Set X} {x d : X} {xStar : X →L[ℝ] ℝ}
    (hxStar : xStar ∈ dualNormalCone Q x) (hd : xStar d = 0) :
    ∀ v ∈ posCone (posCone (interior Q - {x}) - {d}), xStar v ≤ 0 := by
  intro v hv; simp only [mem_posCone_iff, Set.sub_singleton, Set.mem_image] at hv
  rcases hv with ⟨t, ht, _, ⟨u, ⟨s, hs, _, ⟨q₀, hq₀, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rw [map_smul, map_sub, map_smul, hd, sub_zero, smul_eq_mul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le
    (mul_nonpos_of_nonneg_of_nonpos hs.le ((mem_dualNormalCone_iff.1 hxStar).2 q₀
      (interior_subset hq₀)))
/-- Lower-boundedness characterization of `mkContinuousAffine xStar t` on the second-order cone. -/
theorem bddBelow_mkContinuousAffine_on_posCone_iff {Q : Set X} (hQ_conv : Convex ℝ Q)
    (hQ_int : (interior Q).Nonempty) {x d : X} (hx : x ∈ Q)
    (hd : d ∈ closure (posCone (Q - {x}))) (xStar : X →L[ℝ] ℝ) (t : ℝ) :
    BddBelow ((mkContinuousAffine xStar t) '' posCone (posCone (interior Q - {x}) - {d})) ↔
      xStar ∈ dualNormalCone Q x ∧ xStar d = 0 := by
  let C := posCone (posCone (interior Q - {x}) - {d}); constructor
  · rintro ⟨B, hB⟩
    have hv_nonpos : ∀ v ∈ C, xStar v ≤ 0 := fun v hv ↦
      nonpos_of_pos_mul_le (A := t - B) fun α hα ↦ by
        have hle := hB ⟨α • v, smul_mem_posCone hα hv, rfl⟩
        simp only [mkContinuousAffine_apply, map_smul, smul_eq_mul] at hle; linarith
    have hint_le_d : ∀ q₀ ∈ interior Q, ∀ s > (0 : ℝ), s * xStar (q₀ - x) ≤ xStar d :=
      fun q₀ hq₀ s hs ↦ by
        have hle := hv_nonpos _ (subset_posCone _ (Set.sub_mem_sub
          ⟨s, hs, q₀ - x, Set.sub_mem_sub hq₀ (Set.mem_singleton x), rfl⟩ (Set.mem_singleton d)))
        rw [map_sub, map_smul, smul_eq_mul] at hle; linarith
    have hxStar_le : ∀ y ∈ Q, xStar (y - x) ≤ 0 := fun y hy ↦
      closure_minimal (fun q₀ hq₀ ↦ nonpos_of_pos_mul_le (hint_le_d q₀ hq₀))
        (isClosed_Iic.preimage (xStar.continuous.comp (continuous_id.sub continuous_const)))
        (hQ_conv.closure_interior_eq_closure_of_nonempty_interior hQ_int ▸ subset_closure hy)
    obtain ⟨q₀, hq₀⟩ := hQ_int
    have hd_nonneg : 0 ≤ xStar d := nonneg_of_pos_mul_le (hint_le_d q₀ hq₀)
    have hd_nonpos : xStar d ≤ 0 :=
      closure_minimal (fun u hu ↦ by
        simp only [mem_posCone_iff, Set.sub_singleton, Set.mem_image] at hu
        rcases hu with ⟨α, hα, _, ⟨y, hy, rfl⟩, rfl⟩; change xStar (α • (y - x)) ≤ 0
        rw [map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hα.le (hxStar_le y hy))
        (isClosed_Iic.preimage xStar.continuous) hd
    exact ⟨mem_dualNormalCone_iff.2 ⟨hx, hxStar_le⟩, le_antisymm hd_nonpos hd_nonneg⟩
  · rintro ⟨hxStar, hd₀⟩; refine ⟨t, ?_⟩; rintro _ ⟨v, hv, rfl⟩
    simp only [mkContinuousAffine_apply]
    linarith [apply_nonpos_on_posCone_secondOrder hxStar hd₀ v hv]
/-- Explicit representation of `adjointSet (posCone (posCone (interior Q - {x}) - {d}))` when
`x ∈ Q` and `d ∈ closure (posCone (Q - {x}))`. -/
theorem adjointSet_posCone_secondOrder {Q : Set X} (hQ_conv : Convex ℝ Q)
    (hQ_int : (interior Q).Nonempty) {x d : X} (hx : x ∈ Q)
    (hd : d ∈ closure (posCone (Q - {x}))) :
    adjointSet (posCone (posCone (interior Q - {x}) - {d})) =
      {φ | ∃ xStar ∈ dualNormalCone Q x, xStar d = 0 ∧
        ∃ t ≥ (0 : ℝ), φ = mkContinuousAffine xStar t} := by
  let C := posCone (posCone (interior Q - {x}) - {d}); ext φ; constructor
  · intro hφ; obtain ⟨xStar, t, rfl⟩ := exists_eq_mkContinuousAffine φ
    have hbdd : BddBelow ((mkContinuousAffine xStar t) '' C) :=
      ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact hφ v hv⟩
    obtain ⟨hxStar, hd₀⟩ :=
      (bddBelow_mkContinuousAffine_on_posCone_iff hQ_conv hQ_int hx hd xStar t).mp hbdd
    obtain ⟨v₀, hv₀⟩ := nonempty_posCone_posCone_interior_sub hQ_int x d
    refine ⟨xStar, hxStar, hd₀, t, nonneg_of_pos_mul_le (c := xStar v₀) fun α hα ↦ ?_, rfl⟩
    have h0 := hφ (α • v₀) (smul_mem_posCone hα hv₀)
    simp only [mkContinuousAffine_apply, map_smul, smul_eq_mul] at h0; linarith
  · rintro ⟨xStar, hxStar, hd₀, t, ht, rfl⟩ v hv
    simp only [mkContinuousAffine_apply]
    linarith [apply_nonpos_on_posCone_secondOrder hxStar hd₀ v hv]
/-- For `xStar ∈ dualNormalCone Q x` with `xStar d = 0`,
`supportFun (evalPairing X) (secondOrderInteriorSet Q x d) xStar ≤ 0`. -/
theorem supportFun_secondOrderInteriorSet_nonpos {Q : Set X} {x d : X} {xStar : X →L[ℝ] ℝ}
    (hxStar : xStar ∈ dualNormalCone Q x) (hd : xStar d = 0) :
    supportFun (evalPairing X) (secondOrderInteriorSet Q x d) xStar ≤ 0 :=
  (supportFun_le_iff (evalPairing X)).2 fun v hv ↦ by
    rw [evalPairing_apply]
    exact EReal.coe_nonpos.2 (apply_nonpos_on_posCone_secondOrder hxStar hd v
      (secondOrderInteriorSet_subset_posCone Q x d hv))
end SecondOrderInteriorConeCalculus

/-! ### Part 4: Adjoint Set of a Convex Strict Sublevel Set -/
section SublevelAdjointSet
/-- If `γ : X → ℝ` is upper semicontinuous, then its strict sublevel set `{x | γ x < 0}` is open. -/
theorem isOpen_lt_zero_of_upperSemicontinuous {X : Type*} [TopologicalSpace X] {γ : X → ℝ}
    (husc : UpperSemicontinuous γ) : IsOpen {x : X | γ x < 0} := husc.isOpen_preimage 0
/-- If `γ : X → ℝ` is convex on `Set.univ`, then `{x | γ x < 0}` is convex. -/
theorem convex_lt_zero_of_convexOn {X : Type*} [AddCommMonoid X] [Module ℝ X] {γ : X → ℝ}
    (hconv : ConvexOn ℝ Set.univ γ) : Convex ℝ {x : X | γ x < 0} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hx₁' : γ x₁ < 0 := hx₁; have hx₂' : γ x₂ < 0 := hx₂; change γ (a • x₁ + b • x₂) < 0
  have hle := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab; dsimp only [smul_eq_mul] at hle
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; linarith
  · linarith [mul_lt_mul_of_pos_left hx₁' ha_pos, mul_le_mul_of_nonneg_left hx₂'.le hb]
private lemma nonneg_of_ray_pos {lam c₀ b : ℝ} (hpos : ∀ u : ℝ, c₀ < u → 0 < lam * u + b) :
    0 ≤ lam := by
  have hle : -lam ≤ 0 := nonpos_of_pos_mul_le (A := lam * c₀ + b) fun s hs ↦ by
    linarith [hpos (c₀ + s) (lt_add_of_pos_right c₀ hs)]
  linarith
/-- Ky Fan multiplier characterization of `adjointSet {x | γ x < 0}` when `{x | γ x < 0} ≠ ∅`. -/
theorem adjointSet_lt_zero_eq {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {γ : X → ℝ} (hconv : ConvexOn ℝ Set.univ γ) (hne : {x : X | γ x < 0}.Nonempty) :
    adjointSet {x : X | γ x < 0} =
      {φ : ContinuousAffineMap ℝ X ℝ | ∃ μ ≥ (0 : ℝ), ∀ x : X, 0 ≤ φ x + μ * γ x} := by
  ext φ; constructor
  · intro hφ; let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ x : X, φ x < p.1 ∧ γ x < p.2}
    have hS_open : IsOpen S := by
      have hEq : S = ⋃ x : X, Set.Ioi (φ x) ×ˢ Set.Ioi (γ x) := by ext ⟨u, v⟩; simp [S]
      exact hEq ▸ isOpen_iUnion fun _ ↦ isOpen_Ioi.prod isOpen_Ioi
    have hS_conv : Convex ℝ S := by
      rintro ⟨u₁, v₁⟩ ⟨x₁, hφ₁, hγ₁⟩ ⟨u₂, v₂⟩ ⟨x₂, hφ₂, hγ₂⟩ a b ha hb hab
      dsimp at hφ₁ hγ₁ hφ₂ hγ₂; refine ⟨a • x₁ + b • x₂, ?_, ?_⟩
      · dsimp; have hd₀ := congr_fun φ.decomp (a • x₁ + b • x₂)
        have hd₁ := congr_fun φ.decomp x₁; have hd₂ := congr_fun φ.decomp x₂
        simp only [Pi.add_apply, Function.const_apply, map_add, map_smul, smul_eq_mul] at hd₀
        simp only [Pi.add_apply, Function.const_apply] at hd₁ hd₂
        have haff : φ (a • x₁ + b • x₂) = a * φ x₁ + b * φ x₂ := by
          rw [hd₀, hd₁, hd₂]; linear_combination φ 0 * hab.symm
        rw [haff]; rcases eq_or_lt_of_le ha with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; linarith
        · linarith [mul_lt_mul_of_pos_left hφ₁ ha_pos, mul_le_mul_of_nonneg_left hφ₂.le hb]
      · dsimp; have hγ_le := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
        dsimp only [smul_eq_mul] at hγ_le; rcases eq_or_lt_of_le ha with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; linarith
        · linarith [mul_lt_mul_of_pos_left hγ₁ ha_pos, mul_le_mul_of_nonneg_left hγ₂.le hb]
    have hzero_notMem : ((0 : ℝ), (0 : ℝ)) ∉ S := fun ⟨x, hφx, hγx⟩ ↦ hφx.not_ge (hφ x hγx)
    obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hS_conv hS_open hzero_notMem
    let lam : ℝ := -L (1, 0); let mu : ℝ := -L (0, 1)
    have hS_pos : ∀ u v : ℝ, (u, v) ∈ S → 0 < lam * u + mu * v := fun u v huv ↦ by
      have hlt := hL (u, v) huv
      have hdecomp : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, hdecomp, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul] at hlt
      dsimp [lam, mu]; linarith
    have hlam_nonneg : 0 ≤ lam :=
      nonneg_of_ray_pos (c₀ := φ 0) fun u hu ↦ hS_pos u (γ 0 + 1) ⟨0, hu, lt_add_one _⟩
    have hmu_nonneg : 0 ≤ mu := nonneg_of_ray_pos (c₀ := γ 0) (b := lam * (φ 0 + 1)) fun v hv ↦ by
      linarith [hS_pos (φ 0 + 1) v ⟨0, lt_add_one _, hv⟩]
    have hineq : ∀ x : X, 0 ≤ lam * φ x + mu * γ x := fun x ↦
      le_of_forall_pos_le_add fun ε hε ↦ by
        let δ : ℝ := ε / (lam + mu + 1); have hδ : 0 < δ := div_pos hε (by positivity)
        have hpos :=
          hS_pos (φ x + δ) (γ x + δ) ⟨x, lt_add_of_pos_right _ hδ, lt_add_of_pos_right _ hδ⟩
        have hle : (lam + mu) * δ ≤ ε := by
          dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        nlinarith
    have hlam_pos : 0 < lam := by
      rcases eq_or_lt_of_le hlam_nonneg with hlam_eq | hlam_pos
      · exfalso
        have hpos₀ := hS_pos (φ 0 + 1) (γ 0 + 1) ⟨0, lt_add_one _, lt_add_one _⟩
        rw [← hlam_eq, zero_mul, zero_add] at hpos₀
        have hmu_pos : 0 < mu := lt_of_le_of_ne hmu_nonneg fun h₀ ↦
          lt_irrefl (0 : ℝ) (by rw [← h₀, zero_mul] at hpos₀; exact hpos₀)
        obtain ⟨x₀, hx₀⟩ := hne; have hx₀' : γ x₀ < 0 := hx₀; have hx₀_ineq := hineq x₀
        rw [← hlam_eq, zero_mul, zero_add] at hx₀_ineq
        linarith [mul_neg_of_pos_of_neg hmu_pos hx₀']
      · exact hlam_pos
    refine ⟨mu / lam, div_nonneg hmu_nonneg hlam_pos.le, fun x ↦ ?_⟩
    have hdiv := div_nonneg (hineq x) hlam_pos.le
    have hrew : (lam * φ x + mu * γ x) / lam = φ x + (mu / lam) * γ x := by
      field_simp [hlam_pos.ne']
    rwa [hrew] at hdiv
  · rintro ⟨μ, hμ, hle⟩ x (hx : γ x < 0)
    linarith [hle x, mul_nonpos_of_nonneg_of_nonpos hμ hx.le]
end SublevelAdjointSet

/-! ### Part 5: Dubovitskii–Milyutin Separation of Convex Sets via Adjoint Sets -/
section DubovitskiiMilyutin
private lemma continuousAffineMap_sum_apply {X ι : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (s : Finset ι) (φ : ι → ContinuousAffineMap ℝ X ℝ) (x : X) :
    (∑ i ∈ s, φ i) x = ∑ i ∈ s, φ i x :=
  map_sum (AddMonoidHom.mk' (fun f : ContinuousAffineMap ℝ X ℝ ↦ f x) fun _ _ ↦ rfl) φ s
private lemma clm_sum_apply {X ι : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset ι) (ℓ : ι → (X →L[ℝ] ℝ)) (x : X) : (∑ i ∈ s, ℓ i) x = ∑ i ∈ s, ℓ i x :=
  map_sum (ContinuousLinearMap.apply ℝ ℝ x).toLinearMap.toAddMonoidHom ℓ s
private lemma eq_zero_of_mem_adjointSet_of_isOpen {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U)
    {ψ : ContinuousAffineMap ℝ X ℝ} (hψ : ψ ∈ adjointSet U) (hψ₀ : ψ x₀ = 0) : ψ = 0 := by
  have hlin_zero : ψ.contLinear = 0 := by
    ext v; change ψ.contLinear v = 0; by_contra hv_ne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    let a : ℝ := ψ.contLinear v; have ha_eq : ψ.contLinear v = a := rfl
    have ha_sq : 0 < a ^ 2 := sq_pos_of_ne_zero hv_ne
    have hnorm_pos : 0 < ‖a • v‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun hv₀ ↦ ha_sq.ne' ?_)
      have hle := ψ.contLinear.le_opNorm (a • v)
      rw [hv₀, mul_zero, map_smul, smul_eq_mul, ha_eq, ← sq] at hle; exact abs_nonpos_iff.mp hle
    let t : ℝ := r / (2 * ‖a • v‖); have ht_pos : 0 < t := div_pos hr (by positivity)
    have hmem : x₀ + t • (-(a • v)) ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le, norm_neg]
      calc r / (2 * ‖a • v‖) * ‖a • v‖ = r / 2 := by field_simp [hnorm_pos.ne']
        _ < r := half_lt_self hr)
    have hnonneg := hψ (x₀ + t • (-(a • v))) hmem
    have h1 := congr_fun ψ.decomp (x₀ + t • (-(a • v))); have h2 := congr_fun ψ.decomp x₀
    simp only [Pi.add_apply, Function.const_apply, map_add, map_smul, map_neg, smul_eq_mul,
      ha_eq] at h1
    simp only [Pi.add_apply, Function.const_apply] at h2
    have hval : ψ (x₀ + t • (-(a • v))) = -(t * a ^ 2) := by rw [← sq] at h1; linarith
    nlinarith
  ext x; have h1 := congr_fun ψ.decomp x; have h2 := congr_fun ψ.decomp x₀
  simp only [Pi.add_apply, Function.const_apply, hlin_zero] at h1 h2
  have h1' : ψ x = ψ 0 := by simpa using h1
  have h2' : ψ x₀ = ψ 0 := by simpa using h2
  rw [ContinuousAffineMap.zero_apply, h1', ← h2', hψ₀]
private lemma exists_adjointSet_sum_zero_of_iInter_eq_empty_succ
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} (hm : 0 < m)
    {C : Fin (m + 1) → Set X} (hNe : ∀ i, (C i).Nonempty) (hConv : ∀ i, Convex ℝ (C i))
    (hOpen : ∀ j : Fin m, IsOpen (C j.castSucc)) (hEmpty : (⋂ i : Fin (m + 1), C i) = ∅) :
    ∃ φ : Fin (m + 1) → ContinuousAffineMap ℝ X ℝ,
      (∃ i, ¬ ∃ c : ℝ, ∀ x, φ i x = c) ∧ (∑ i, φ i = 0) ∧ ∀ i, φ i ∈ adjointSet (C i) := by
  let U : Set (Fin m → X) := Set.pi Set.univ fun j : Fin m ↦ C j.castSucc
  let V : Set (Fin m → X) := (fun x : X ↦ fun _ : Fin m ↦ x) '' C (Fin.last m)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun j _ ↦ hOpen j
  have hU_conv : Convex ℝ U := convex_pi fun j _ ↦ hConv j.castSucc
  have hV_conv : Convex ℝ V := (hConv (Fin.last m)).linear_image
    { toFun := fun x _ ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]; rintro u huU ⟨x, hxLast, rfl⟩
    have hx_inter : x ∈ ⋂ i : Fin (m + 1), C i := Set.mem_iInter.mpr fun i ↦
      Fin.lastCases hxLast (fun j ↦ huU j (Set.mem_univ _)) i
    rw [hEmpty] at hx_inter; exact hx_inter
  obtain ⟨L, α, hLU, hLV⟩ := geometric_hahn_banach_open hU_conv hU_open hV_conv hdisj; classical
  let u₀ : Fin m → X := fun j ↦ (hNe j.castSucc).some
  have hu₀ : u₀ ∈ U := fun j _ ↦ (hNe j.castSucc).some_mem
  obtain ⟨xLast, hxLast⟩ := hNe (Fin.last m)
  let ℓ : Fin m → (X →L[ℝ] ℝ) := fun j ↦ L.comp (ContinuousLinearMap.single ℝ (fun _ ↦ X) j)
  have hL_decomp : ∀ u : Fin m → X, L u = ∑ j : Fin m, ℓ j (u j) := fun u ↦ by
    have hu_eq : u = ∑ j : Fin m, ContinuousLinearMap.single ℝ (fun _ ↦ X) j (u j) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu_eq]
    rw [map_sum]; rfl
  have hℓ_ne_zero : ∃ j : Fin m, ℓ j ≠ 0 := by
    by_contra hall_zero; push Not at hall_zero
    have hlt : L u₀ < L (fun _ ↦ xLast) := (hLU u₀ hu₀).trans_le (hLV _ ⟨xLast, hxLast, rfl⟩)
    rw [hL_decomp, hL_decomp] at hlt; simp [hall_zero] at hlt
  have hbdd : ∀ j : Fin m, BddAbove ((fun x : X ↦ ℓ j x) '' C j.castSucc) := fun j ↦ by
    refine ⟨α - ∑ k ∈ Finset.univ.erase j, ℓ k (u₀ k), ?_⟩; rintro _ ⟨y, hy, rfl⟩
    have hupd_mem : Function.update u₀ j y ∈ U := fun k _ ↦ by
      by_cases hkj : k = j
      · subst hkj; simpa using hy
      · simp [hkj, hu₀ k (Set.mem_univ _)]
    have hlt := hLU _ hupd_mem
    rw [hL_decomp, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self] at hlt
    have herase : ∑ k ∈ Finset.univ.erase j, ℓ k (Function.update u₀ j y k) =
        ∑ k ∈ Finset.univ.erase j, ℓ k (u₀ k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    linarith
  let s : Fin m → ℝ := fun j ↦ sSup ((fun x : X ↦ ℓ j x) '' C j.castSucc)
  have hsum_s_le : ∑ j : Fin m, s j ≤ α := le_of_forall_pos_le_add fun ε hε ↦ by
    have hεm : 0 < ε / (m : ℝ) := div_pos hε (Nat.cast_pos.mpr hm)
    have hex_u : ∀ j : Fin m, ∃ y ∈ C j.castSucc, s j - ε / (m : ℝ) < ℓ j y := fun j ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hy⟩ :=
        exists_lt_of_lt_csSup ((hNe j.castSucc).image _) (sub_lt_self (s j) hεm)
      exact ⟨z, hz, hy⟩
    choose u hu_mem hu_lt using hex_u
    have hsum_lt : ∑ j : Fin m, (s j - ε / (m : ℝ)) < ∑ j : Fin m, ℓ j (u j) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j _ ↦ hu_lt j
    have hsum_sub : ∑ j : Fin m, (s j - ε / (m : ℝ)) = (∑ j : Fin m, s j) - ε := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hm.ne')]
    have hLu : ∑ j : Fin m, ℓ j (u j) < α := hL_decomp u ▸ hLU u fun j _ ↦ hu_mem j; linarith
  let φ : Fin (m + 1) → ContinuousAffineMap ℝ X ℝ :=
    Fin.lastCases (mkContinuousAffine (- ∑ j : Fin m, ℓ j) (- ∑ j : Fin m, s j))
      fun j ↦ mkContinuousAffine (ℓ j) (s j)
  refine ⟨φ, ?_, ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hℓ_ne_zero
    have hj₀_ne : ∃ v : X, ℓ j₀ v ≠ 0 := by
      by_contra hall; push Not at hall; exact hj₀ (ContinuousLinearMap.ext hall)
    obtain ⟨v, hv⟩ := hj₀_ne; refine ⟨j₀.castSucc, ?_⟩; rintro ⟨c, hc⟩
    have h0 := hc 0; have hv' := hc v
    simp only [φ, Fin.lastCases_castSucc, mkContinuousAffine_apply, map_zero] at h0 hv'
    exact hv (by linarith)
  · ext x
    rw [continuousAffineMap_sum_apply, ContinuousAffineMap.zero_apply, Fin.sum_univ_castSucc]
    simp only [φ, Fin.lastCases_castSucc, Fin.lastCases_last, mkContinuousAffine_apply,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hneg_sum : (- ∑ j : Fin m, ℓ j) x = - ∑ j : Fin m, ℓ j x := by
      change -((∑ j : Fin m, ℓ j) x) = _; rw [clm_sum_apply]
    rw [hneg_sum]; ring
  · intro i y hy
    refine Fin.lastCases (motive := fun i ↦ ∀ y ∈ C i, 0 ≤ φ i y) ?_ ?_ i y hy
    · intro z hz; simp only [φ, Fin.lastCases_last, mkContinuousAffine_apply]
      have hneg_sum : (- ∑ j : Fin m, ℓ j) z = - ∑ j : Fin m, ℓ j z := by
        change -((∑ j : Fin m, ℓ j) z) = _; rw [clm_sum_apply]
      have hLV_z : α ≤ ∑ j : Fin m, ℓ j z := hL_decomp (fun _ ↦ z) ▸ hLV (fun _ ↦ z) ⟨z, hz, rfl⟩
      linarith
    · intro j z hz; simp only [φ, Fin.lastCases_castSucc, mkContinuousAffine_apply]
      linarith [le_csSup (hbdd j) ⟨z, hz, rfl⟩]
/-- Necessary and sufficient condition for empty intersection of `N ≥ 1` nonempty convex sets
`C 0, ..., C (N - 1)` with `C 0, ..., C (N - 2)` open via continuous affine adjoints. -/
theorem iInter_eq_empty_iff_exists_adjointSet_sum_zero
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {N : ℕ} (hN : 0 < N)
    {C : Fin N → Set X} (hNe : ∀ i, (C i).Nonempty) (hConv : ∀ i, Convex ℝ (C i))
    (hOpen : ∀ i : Fin N, i.val + 1 < N → IsOpen (C i)) :
    (⋂ i : Fin N, C i) = ∅ ↔ ∃ φ : Fin N → ContinuousAffineMap ℝ X ℝ,
      (∃ i, ¬ ∃ c : ℝ, ∀ x, φ i x = c) ∧ (∑ i, φ i = 0) ∧ ∀ i, φ i ∈ adjointSet (C i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'; constructor
  · intro hEmpty; rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso; obtain ⟨x₀, hx₀⟩ := hNe 0
      have hx_mem : x₀ ∈ ⋂ i : Fin 1, C i := Set.mem_iInter.mpr fun i ↦ Subsingleton.elim 0 i ▸ hx₀
      rw [hEmpty] at hx_mem; exact hx_mem
    · exact exists_adjointSet_sum_zero_of_iInter_eq_empty_succ hm hNe hConv
        (fun j ↦ hOpen j.castSucc (by rw [Fin.val_castSucc]; exact Nat.succ_lt_succ j.isLt)) hEmpty
  · rintro ⟨φ, ⟨i₀, hi₀_nonconst⟩, hsum_zero, hφ_adj⟩; by_contra hNonempty
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hNonempty; rw [Set.mem_iInter] at hx₀
    have hsum_val_zero : ∑ i : Fin (m + 1), φ i x₀ = 0 := by
      rw [← continuousAffineMap_sum_apply, hsum_zero, ContinuousAffineMap.zero_apply]
    have hall_x₀_zero : ∀ i : Fin (m + 1), φ i x₀ = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hφ_adj j x₀ (hx₀ j)).mp hsum_val_zero
        i (Finset.mem_univ i)
    have hcast_zero : ∀ j : Fin m, φ j.castSucc = 0 := fun j ↦
      eq_zero_of_mem_adjointSet_of_isOpen
        (hOpen j.castSucc (by rw [Fin.val_castSucc]; exact Nat.succ_lt_succ j.isLt))
        (hx₀ j.castSucc) (hφ_adj j.castSucc) (hall_x₀_zero j.castSucc)
    have hlast_zero : φ (Fin.last m) = 0 := by
      have hsplit : (∑ j : Fin m, φ j.castSucc) + φ (Fin.last m) = 0 := by
        rw [← Fin.sum_univ_castSucc, hsum_zero]
      rwa [Finset.sum_eq_zero fun j _ ↦ hcast_zero j, zero_add] at hsplit
    have hall_zero : ∀ i : Fin (m + 1), φ i = 0 := Fin.lastCases hlast_zero hcast_zero
    exact hi₀_nonconst ⟨0, fun x ↦ by simp [hall_zero i₀]⟩
end DubovitskiiMilyutin

/-! ### Part 6: Adjoint Set of a Preimage Under a Surjective Banach Operator -/
section SurjectivePreimageAdjoint
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
/-- Dual multiplier representation for `φ ∈ adjointSet {x | A x ∈ K}` under surjective `A`. -/
theorem exists_dual_le_of_mem_adjointSet_preimage {A : X →L[ℝ] Y} (hA : Function.Surjective A)
    {K : Set Y} (hK : K.Nonempty) {φ : ContinuousAffineMap ℝ X ℝ}
    (hφ : φ ∈ adjointSet {x : X | A x ∈ K}) :
    ∃ yStar : Y →L[ℝ] ℝ,
      ∀ x : X, supportFun (evalPairing Y) K yStar ≤ ((φ x + yStar (A x) : ℝ) : EReal) := by
  obtain ⟨xStar, t, rfl⟩ := exists_eq_mkContinuousAffine φ
  obtain ⟨y₀, hy₀⟩ := hK; obtain ⟨x₀, hx₀⟩ := hA y₀
  have hker : ∀ v : X, A v = 0 → xStar v = 0 := fun v hv ↦ by
    by_contra hv_ne; let s : ℝ := (t - xStar x₀ + 1) / xStar v
    have hmem : A (x₀ + s • v) ∈ K := by
      rw [map_add, map_smul, hv, smul_zero, add_zero, hx₀]; exact hy₀
    have hnonneg := hφ (x₀ + s • v) hmem
    simp only [mkContinuousAffine_apply, map_add, map_smul, smul_eq_mul] at hnonneg
    have hmul : s * xStar v = t - xStar x₀ + 1 := div_mul_cancel₀ _ hv_ne; linarith
  obtain ⟨yStar, hyStar⟩ := (mem_range_adjointCLM_iff_ker_le hA).mpr hker
  have hxStar_eq : ∀ x : X, xStar x = yStar (A x) := fun x ↦ by
    rw [← hyStar, adjointCLM_apply_apply]
  refine ⟨yStar, fun x ↦ ?_⟩
  have hphi_eq : mkContinuousAffine xStar t x + yStar (A x) = t := by simp [hxStar_eq x]
  rw [hphi_eq, supportFun_le_iff (evalPairing Y)]; intro y hy; obtain ⟨z, rfl⟩ := hA y
  have hz := hφ z hy; simp only [mkContinuousAffine_apply, hxStar_eq z] at hz
  rw [evalPairing_apply]; exact EReal.coe_le_coe_iff.mpr (by linarith)
/-- Exact representation of `adjointSet {x | A x ∈ K}` for surjective `A` between Banach spaces. -/
theorem adjointSet_preimage_eq {A : X →L[ℝ] Y} (hA : Function.Surjective A)
    {K : Set Y} (hK : K.Nonempty) :
    adjointSet {x : X | A x ∈ K} = {φ : ContinuousAffineMap ℝ X ℝ | ∃ yStar : Y →L[ℝ] ℝ,
      ∀ x : X, (-((yStar (A x) : ℝ) : EReal)) + supportFun (evalPairing Y) K yStar ≤
        (φ x : EReal)} := by
  ext φ; constructor
  · intro hφ
    obtain ⟨yStar, hyStar⟩ := exists_dual_le_of_mem_adjointSet_preimage hA hK hφ
    refine ⟨yStar, fun x ↦ ?_⟩
    calc (-((yStar (A x) : ℝ) : EReal)) + supportFun (evalPairing Y) K yStar
        ≤ ((-yStar (A x) : ℝ) : EReal) + ((φ x + yStar (A x) : ℝ) : EReal) := by
          rw [EReal.coe_neg]; gcongr; exact hyStar x
      _ = (φ x : EReal) := by rw [← EReal.coe_add]; congr 1; ring
  · rintro ⟨yStar, hyStar⟩ x (hx : A x ∈ K)
    have hsup : ((yStar (A x) : ℝ) : EReal) ≤ supportFun (evalPairing Y) K yStar := by
      simpa using le_supportFun (evalPairing Y) hx yStar
    have hle : (0 : EReal) ≤ (φ x : EReal) :=
      calc (0 : EReal) = ((-yStar (A x) : ℝ) : EReal) + ((yStar (A x) : ℝ) : EReal) := by
            rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
        _ ≤ (-((yStar (A x) : ℝ) : EReal)) + supportFun (evalPairing Y) K yStar := by
            rw [EReal.coe_neg]; gcongr
        _ ≤ (φ x : EReal) := hyStar x
    exact EReal.coe_nonneg.mp hle
end SurjectivePreimageAdjoint
end Papers.arxiv_1909_09795

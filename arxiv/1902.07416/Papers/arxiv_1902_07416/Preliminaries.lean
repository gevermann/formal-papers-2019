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

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Preliminaries: Normal Cones, Limiting Subdifferentials, and the Max-Function Rule

This module formalizes the variational-analysis preliminaries of Nguyen Van Tuyen, Yi-Bin Xiao,
and Ta Quang Son, *On AKKT optimality conditions for cone-constrained vector optimization
problems* (`arXiv:1902.07416v1`, Section 2):

1. **Fréchet and limiting normal cones in real inner product spaces**: `hilbertFrechetNormal`
   (defined via the `EReal` upper limit `limsup_{u → x, u ∈ Ω \ {x}} ⟪zStar, u - x⟫ / ‖u - x‖ ≤ 0`)
   and `hilbertLimitingNormal`, with metric `ε`-`δ` characterizations, closure membership of base
   points, and exact Riesz-duality equivalences with `VariationalAnalysis.frechetNormalCone` and
   `VariationalAnalysis.limitingNormalCone`.
2. **Epigraphs and the Euclidean Mordukhovich limiting subdifferential**: `realEpigraph`,
   `epigraphLp`, and `euclideanLimitingSubdiff`, with Fermat's rule at local minimizers and, for
   continuous functions, exact Riesz-duality equivalence with
   `VariationalAnalysis.limitingSubdiff`.
3. **Max-function subdifferential rule**: `maxObj` and `activeMaxSet` for a finite family of
   real-valued functions on `EuclideanSpace ℝ (Fin n)`, continuity and active-set properties,
   the `C¹` max-function inclusion `euclideanLimitingSubdiff_maxObj_subset`, and a concrete
   two-dimensional non-vacuity benchmark.

## Main declarations

- `VariationalAnalysis.hilbertFrechetNormal`, `VariationalAnalysis.hilbertLimitingNormal`,
  `VariationalAnalysis.mem_hilbertFrechetNormal_iff_exists_pos`,
  `VariationalAnalysis.mem_closure_of_nonempty_hilbertLimitingNormal`,
  `VariationalAnalysis.mem_hilbertFrechetNormal_iff_toDual_mem_frechetNormalCone`,
  `VariationalAnalysis.mem_hilbertLimitingNormal_iff_toDual_mem_limitingNormalCone`.
- `VariationalAnalysis.realEpigraph`, `VariationalAnalysis.epigraphLp`,
  `VariationalAnalysis.euclideanLimitingSubdiff`,
  `VariationalAnalysis.zero_mem_euclideanLimitingSubdiff_of_isLocalMin`,
  `VariationalAnalysis.mem_euclideanLimitingSubdiff_iff_toDual_mem_limitingSubdiff`.
- `VariationalAnalysis.maxObj`, `VariationalAnalysis.activeMaxSet`,
  `VariationalAnalysis.activeMaxSet_nonempty`, `VariationalAnalysis.continuous_maxObj`,
  `VariationalAnalysis.euclideanLimitingSubdiff_maxObj_subset`,
  `VariationalAnalysis.absFirstCoord_maxObj_benchmark`.

## Source correspondence

Anchored to `main.tex` (`\label{Section2}`):

- Section 2, Definition 2.1 (Fréchet and Mordukhovich/limiting normal cones):
  `hilbertFrechetNormal`, `hilbertFrechetNormal_def`, `mem_hilbertFrechetNormal_iff`,
  `mem_hilbertFrechetNormal_iff_exists_pos`, `hilbertLimitingNormal`,
  `hilbertLimitingNormal_def`, `mem_hilbertLimitingNormal_iff`,
  `mem_closure_of_nonempty_hilbertLimitingNormal`,
  `mem_hilbertFrechetNormal_iff_toDual_mem_frechetNormalCone`,
  `mem_hilbertLimitingNormal_iff_toDual_mem_limitingNormalCone`.
- Section 2, Definition 2.2 (epigraph and Mordukhovich/limiting subdifferential):
  `realEpigraph`, `realEpigraph_def`, `mem_realEpigraph_iff`, `epigraphLp`, `epigraphLp_def`,
  `mem_epigraphLp_iff`, `mem_epigraphLp_iff_mem_realEpigraph`, `euclideanLimitingSubdiff`,
  `euclideanLimitingSubdiff_def`, `mem_euclideanLimitingSubdiff_iff`,
  `zero_mem_euclideanLimitingSubdiff_of_isLocalMin`,
  `mem_euclideanLimitingSubdiff_iff_toDual_mem_limitingSubdiff`.
- Section 2, Lemma 2.3 (`\label{Max-rule}`): `maxObj`, `maxObj_def`, `le_maxObj`,
  `maxObj_le_iff`, `continuous_maxObj`, `activeMaxSet`, `activeMaxSet_def`,
  `mem_activeMaxSet_iff`, `activeMaxSet_nonempty`, `euclideanLimitingSubdiff_maxObj_subset`,
  `absFirstCoord_maxObj_benchmark`.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_1902_07416

namespace VariationalAnalysis

open _root_.VariationalAnalysis

/-! ### Fréchet and Limiting Normal Cones in Real Inner Product Spaces -/

section HilbertNormalCones

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Fréchet (regular) normal cone to `Ω : Set H` at `x : H` in a real inner product space,
consisting of all `zStar : H` with `x ∈ Ω` and
`limsup_{u → x, u ∈ Ω \ {x}} (⟪zStar, u - x⟫_ℝ / ‖u - x‖) ≤ 0` in `EReal`. -/
noncomputable def hilbertFrechetNormal (Ω : Set H) (x : H) : Set H :=
  {zStar | x ∈ Ω ∧
    Filter.limsup (fun u ↦ ((⟪zStar, u - x⟫_ℝ / ‖u - x‖ : ℝ) : EReal)) (𝓝[Ω \ {x}] x) ≤ 0}

/-- Definitional unfolding of `VariationalAnalysis.hilbertFrechetNormal`. -/
theorem hilbertFrechetNormal_def (Ω : Set H) (x : H) :
    hilbertFrechetNormal Ω x =
      {zStar | x ∈ Ω ∧
        Filter.limsup (fun u ↦ ((⟪zStar, u - x⟫_ℝ / ‖u - x‖ : ℝ) : EReal))
          (𝓝[Ω \ {x}] x) ≤ 0} := rfl

/-- Membership characterization for `VariationalAnalysis.hilbertFrechetNormal`. -/
@[simp, grind =]
theorem mem_hilbertFrechetNormal_iff {Ω : Set H} {x zStar : H} :
    zStar ∈ hilbertFrechetNormal Ω x ↔
      x ∈ Ω ∧
        Filter.limsup (fun u ↦ ((⟪zStar, u - x⟫_ℝ / ‖u - x‖ : ℝ) : EReal))
          (𝓝[Ω \ {x}] x) ≤ 0 := Iff.rfl

private lemma ereal_limsup_le_zero_iff {α : Type*} {l : Filter α} {g : α → ℝ} :
    Filter.limsup (fun a ↦ (g a : EReal)) l ≤ 0 ↔
      ∀ ε > (0 : ℝ), ∀ᶠ a in l, g a ≤ ε := by
  constructor
  · intro h ε hε
    have hlt : Filter.limsup (fun a ↦ (g a : EReal)) l < (ε : EReal) :=
      h.trans_lt (EReal.coe_pos.2 hε)
    exact (eventually_lt_of_limsup_lt hlt).mono fun a ha ↦ (EReal.coe_lt_coe_iff.1 ha).le
  · intro h
    rw [Filter.limsup_eq]
    by_contra hnot
    push Not at hnot
    obtain ⟨r, hr0, hr_lt⟩ := EReal.exists_between_coe_real hnot
    have hle : sInf {a : EReal | ∀ᶠ x in l, (g x : EReal) ≤ a} ≤ (r : EReal) :=
      sInf_le ((h r (EReal.coe_pos.1 hr0)).mono fun a ha ↦ EReal.coe_le_coe_iff.2 ha)
    exact hr_lt.not_ge hle

/-- Metric `ε`-`δ` characterization of `VariationalAnalysis.hilbertFrechetNormal`. -/
theorem mem_hilbertFrechetNormal_iff_exists_pos {Ω : Set H} {x zStar : H} :
    zStar ∈ hilbertFrechetNormal Ω x ↔
      x ∈ Ω ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ u ∈ Ω, ‖u - x‖ < δ → ⟪zStar, u - x⟫_ℝ ≤ ε * ‖u - x‖ := by
  rw [mem_hilbertFrechetNormal_iff, ereal_limsup_le_zero_iff]
  refine and_congr_right' (forall₂_congr fun ε hε ↦ ?_)
  rw [Metric.nhdsWithin_basis_ball.eventually_iff]
  refine exists_congr fun δ ↦ and_congr_right' ?_
  constructor
  · intro h u hu hnorm
    by_cases hux : u = x
    · subst hux; simp
    · have hpos : 0 < ‖u - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hux)
      have hmem : u ∈ Metric.ball x δ ∩ (Ω \ {x}) :=
        ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hnorm, hu, hux⟩
      exact (div_le_iff₀ hpos).1 (h hmem)
  · intro h u hu
    have hpos : 0 < ‖u - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hu.2.2)
    have hnorm : ‖u - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hu.1
    exact (div_le_iff₀ hpos).2 (h u hu.2.1 hnorm)

/-- Zero belongs to `hilbertFrechetNormal Ω x` if and only if `x ∈ Ω`. -/
@[grind =]
theorem zero_mem_hilbertFrechetNormal_iff {Ω : Set H} {x : H} :
    (0 : H) ∈ hilbertFrechetNormal Ω x ↔ x ∈ Ω := by
  rw [mem_hilbertFrechetNormal_iff_exists_pos]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun ε hε ↦ ⟨1, zero_lt_one, fun u _ _ ↦ by
    rw [inner_zero_left]; exact mul_nonneg hε.le (norm_nonneg _)⟩⟩⟩

/-- `hilbertFrechetNormal Ω x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_hilbertFrechetNormal {Ω : Set H} {x zStar : H} {c : ℝ}
    (hc : 0 ≤ c) (hz : zStar ∈ hilbertFrechetNormal Ω x) :
    c • zStar ∈ hilbertFrechetNormal Ω x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]; exact zero_mem_hilbertFrechetNormal_iff.2 hz.1
  · rw [mem_hilbertFrechetNormal_iff_exists_pos] at hz ⊢
    refine ⟨hz.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := hz.2 (ε / c) (div_pos hε hc_pos)
    refine ⟨δ, hδ, fun u hu hnorm ↦ ?_⟩
    rw [real_inner_smul_left]
    have hmul := mul_le_mul_of_nonneg_left (hball u hu hnorm) hc_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ ε hc_pos.ne'] at hmul

/-- The Mordukhovich (limiting) normal cone to `Ω : Set H` at `xBar : H` in a real inner product
space, consisting of all limits `zSeq k → zStar` of Fréchet normals
`zSeq k ∈ hilbertFrechetNormal Ω (xSeq k)` along sequences `xSeq k ∈ Ω` with `xSeq k → xBar`. -/
noncomputable def hilbertLimitingNormal (Ω : Set H) (xBar : H) : Set H :=
  {zStar | ∃ (xSeq : ℕ → H) (zSeq : ℕ → H),
    (∀ k, xSeq k ∈ Ω) ∧ Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto zSeq atTop (𝓝 zStar) ∧
      ∀ k, zSeq k ∈ hilbertFrechetNormal Ω (xSeq k)}

/-- Definitional unfolding of `VariationalAnalysis.hilbertLimitingNormal`. -/
theorem hilbertLimitingNormal_def (Ω : Set H) (xBar : H) :
    hilbertLimitingNormal Ω xBar =
      {zStar | ∃ (xSeq : ℕ → H) (zSeq : ℕ → H),
        (∀ k, xSeq k ∈ Ω) ∧ Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto zSeq atTop (𝓝 zStar) ∧
          ∀ k, zSeq k ∈ hilbertFrechetNormal Ω (xSeq k)} := rfl

/-- Membership characterization for `VariationalAnalysis.hilbertLimitingNormal`. -/
@[simp, grind =]
theorem mem_hilbertLimitingNormal_iff {Ω : Set H} {xBar zStar : H} :
    zStar ∈ hilbertLimitingNormal Ω xBar ↔
      ∃ (xSeq : ℕ → H) (zSeq : ℕ → H),
        (∀ k, xSeq k ∈ Ω) ∧ Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto zSeq atTop (𝓝 zStar) ∧
          ∀ k, zSeq k ∈ hilbertFrechetNormal Ω (xSeq k) := Iff.rfl

/-- Every Fréchet normal belongs to `hilbertLimitingNormal Ω x`. -/
theorem hilbertFrechetNormal_subset_hilbertLimitingNormal (Ω : Set H) (x : H) :
    hilbertFrechetNormal Ω x ⊆ hilbertLimitingNormal Ω x :=
  fun zStar hz ↦ ⟨fun _ ↦ x, fun _ ↦ zStar, fun _ ↦ hz.1, tendsto_const_nhds,
    tendsto_const_nhds, fun _ ↦ hz⟩

/-- If `hilbertLimitingNormal Ω xBar` is nonempty, then `xBar ∈ closure Ω`. -/
theorem mem_closure_of_nonempty_hilbertLimitingNormal {Ω : Set H} {xBar : H}
    (hne : (hilbertLimitingNormal Ω xBar).Nonempty) :
    xBar ∈ closure Ω := by
  rcases hne with ⟨_, xSeq, _, hxΩ, hxLim, _, _⟩
  exact mem_closure_of_tendsto hxLim (Eventually.of_forall hxΩ)

/-- Riesz-duality equivalence for Fréchet normal cones in a real Hilbert space:
`zStar ∈ hilbertFrechetNormal Ω x` iff `InnerProductSpace.toDual ℝ H zStar ∈ frechetNormalCone Ω x`.
-/
theorem mem_hilbertFrechetNormal_iff_toDual_mem_frechetNormalCone [CompleteSpace H]
    {Ω : Set H} {x zStar : H} :
    zStar ∈ hilbertFrechetNormal Ω x ↔
      InnerProductSpace.toDual ℝ H zStar ∈ frechetNormalCone Ω x := by
  rw [mem_hilbertFrechetNormal_iff_exists_pos, mem_frechetNormalCone_iff_exists_pos]
  rfl

/-- Riesz-duality equivalence for limiting normal cones in a real Hilbert space:
`zStar ∈ hilbertLimitingNormal Ω xBar` iff
`InnerProductSpace.toDual ℝ H zStar ∈ limitingNormalCone Ω xBar`. -/
theorem mem_hilbertLimitingNormal_iff_toDual_mem_limitingNormalCone [CompleteSpace H]
    {Ω : Set H} {xBar zStar : H} :
    zStar ∈ hilbertLimitingNormal Ω xBar ↔
      InnerProductSpace.toDual ℝ H zStar ∈ limitingNormalCone Ω xBar := by
  let e := InnerProductSpace.toDual ℝ H
  constructor
  · rintro ⟨xSeq, zSeq, _, hxLim, hzLim, hzMem⟩
    exact ⟨xSeq, fun k ↦ e (zSeq k),
      fun k ↦ (mem_hilbertFrechetNormal_iff_toDual_mem_frechetNormalCone).1 (hzMem k),
      hxLim, (e.continuous.tendsto zStar).comp hzLim⟩
  · rintro ⟨xSeq, ηSeq, hηMem, hxLim, hηLim⟩
    refine ⟨xSeq, fun k ↦ e.symm (ηSeq k), fun k ↦ (hηMem k).1, hxLim, ?_, fun k ↦ ?_⟩
    · have hcont := (e.symm.continuous.tendsto (e zStar)).comp hηLim
      change Tendsto (fun k ↦ e.symm (ηSeq k)) atTop (𝓝 (e.symm (e zStar))) at hcont
      rwa [e.symm_apply_apply] at hcont
    · rw [mem_hilbertFrechetNormal_iff_toDual_mem_frechetNormalCone]
      change e (e.symm (ηSeq k)) ∈ frechetNormalCone Ω (xSeq k)
      rw [e.apply_symm_apply]
      exact hηMem k

end HilbertNormalCones

/-! ### Epigraphs and the Euclidean Mordukhovich Limiting Subdifferential -/

section EuclideanSubdiff

/-- The real epigraph `{(x, α) : EuclideanSpace ℝ (Fin n) × ℝ | φ x ≤ α}` of `φ`. -/
def realEpigraph {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {p | φ p.1 ≤ p.2}

/-- Definitional unfolding of `VariationalAnalysis.realEpigraph`. -/
theorem realEpigraph_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    realEpigraph φ = {p | φ p.1 ≤ p.2} := rfl

/-- Membership characterization for `VariationalAnalysis.realEpigraph`. -/
@[simp, grind =]
theorem mem_realEpigraph_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × ℝ} :
    p ∈ realEpigraph φ ↔ φ p.1 ≤ p.2 := Iff.rfl

/-- The `L²`-product epigraph `{p | φ p.ofLp.1 ≤ p.ofLp.2}` of
`φ : EuclideanSpace ℝ (Fin n) → ℝ` in `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`. -/
def epigraphLp {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :=
  {p | φ p.ofLp.1 ≤ p.ofLp.2}

/-- Definitional unfolding of `VariationalAnalysis.epigraphLp`. -/
theorem epigraphLp_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    epigraphLp φ = {p | φ p.ofLp.1 ≤ p.ofLp.2} := rfl

/-- Membership characterization for `VariationalAnalysis.epigraphLp`. -/
@[simp, grind =]
theorem mem_epigraphLp_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)} :
    p ∈ epigraphLp φ ↔ φ p.ofLp.1 ≤ p.ofLp.2 := Iff.rfl

/-- Equivalence relating `epigraphLp φ` and `realEpigraph φ` via `WithLp.equiv 2`. -/
theorem mem_epigraphLp_iff_mem_realEpigraph {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)} :
    p ∈ epigraphLp φ ↔ (WithLp.equiv 2 (EuclideanSpace ℝ (Fin n) × ℝ)) p ∈ realEpigraph φ :=
  Iff.rfl

/-- The Euclidean Mordukhovich (limiting) subdifferential of `φ : EuclideanSpace ℝ (Fin n) → ℝ`
at `xBar`, defined geometrically via the limiting normal cone to the `L²` epigraph:
`xStar ∈ euclideanLimitingSubdiff φ xBar` iff `(xStar, -1) ∈ N((xBar, φ xBar); epi φ)`. -/
noncomputable def euclideanLimitingSubdiff {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {xStar | WithLp.toLp 2 (xStar, (-1 : ℝ)) ∈
    hilbertLimitingNormal (epigraphLp φ) (WithLp.toLp 2 (xBar, φ xBar))}

/-- Definitional unfolding of `VariationalAnalysis.euclideanLimitingSubdiff`. -/
theorem euclideanLimitingSubdiff_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    euclideanLimitingSubdiff φ xBar =
      {xStar | WithLp.toLp 2 (xStar, (-1 : ℝ)) ∈
        hilbertLimitingNormal (epigraphLp φ) (WithLp.toLp 2 (xBar, φ xBar))} := rfl

/-- Membership characterization for `VariationalAnalysis.euclideanLimitingSubdiff`. -/
@[simp, grind =]
theorem mem_euclideanLimitingSubdiff_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar xStar : EuclideanSpace ℝ (Fin n)} :
    xStar ∈ euclideanLimitingSubdiff φ xBar ↔
      WithLp.toLp 2 (xStar, (-1 : ℝ)) ∈
        hilbertLimitingNormal (epigraphLp φ) (WithLp.toLp 2 (xBar, φ xBar)) := Iff.rfl

private lemma lp2_fst_norm_le {n : ℕ}
    (v : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    ‖v.ofLp.1‖ ≤ ‖v‖ := by
  have hsq : ‖v‖ ^ 2 = ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hle : ‖v.ofLp.1‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v.ofLp.2‖]
  exact le_of_sq_le_sq hle (norm_nonneg v)

private lemma lp2_snd_norm_le {n : ℕ}
    (v : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    ‖v.ofLp.2‖ ≤ ‖v‖ := by
  have hsq : ‖v‖ ^ 2 = ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hle : ‖v.ofLp.2‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v.ofLp.1‖]
  exact le_of_sq_le_sq hle (norm_nonneg v)

private lemma prod_norm_le_lp2_norm {n : ℕ}
    (v : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    ‖v.ofLp‖ ≤ ‖v‖ := by
  rw [Prod.norm_def]
  exact max_le (lp2_fst_norm_le v) (lp2_snd_norm_le v)

private lemma lp2_norm_le_two_mul_prod_norm {n : ℕ}
    (v : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    ‖v‖ ≤ 2 * ‖v.ofLp‖ := by
  have hsq : ‖v‖ ^ 2 = ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have h1 : ‖v.ofLp.1‖ ≤ ‖v.ofLp‖ := norm_fst_le v.ofLp
  have h2 : ‖v.ofLp.2‖ ≤ ‖v.ofLp‖ := norm_snd_le v.ofLp
  have hle : ‖v‖ ^ 2 ≤ (2 * ‖v.ofLp‖) ^ 2 := by
    nlinarith [norm_nonneg v.ofLp.1, norm_nonneg v.ofLp.2, norm_nonneg v.ofLp]
  exact le_of_sq_le_sq hle (by positivity)

/-- Fermat's rule for `euclideanLimitingSubdiff`: at any local minimizer `xBar` of `φ`,
`0 ∈ euclideanLimitingSubdiff φ xBar`. -/
theorem zero_mem_euclideanLimitingSubdiff_of_isLocalMin {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin φ xBar) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ euclideanLimitingSubdiff φ xBar := by
  rw [mem_euclideanLimitingSubdiff_iff]
  apply hilbertFrechetNormal_subset_hilbertLimitingNormal
  rw [mem_hilbertFrechetNormal_iff_exists_pos]
  refine ⟨mem_epigraphLp_iff.2 le_rfl, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmin
  refine ⟨δ, hδ, fun u hu hnorm ↦ ?_⟩
  have hu1_lt : dist u.ofLp.1 xBar < δ := by
    rw [dist_eq_norm]
    have hfst : ‖u.ofLp.1 - xBar‖ ≤ ‖u - WithLp.toLp 2 (xBar, φ xBar)‖ :=
      lp2_fst_norm_le (u - WithLp.toLp 2 (xBar, φ xBar))
    exact hfst.trans_lt hnorm
  have hle : φ xBar ≤ u.ofLp.2 := (hball hu1_lt).trans hu
  have hinner :
      ⟪WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), (-1 : ℝ)),
        u - WithLp.toLp 2 (xBar, φ xBar)⟫_ℝ = -(u.ofLp.2 - φ xBar) := by
    rw [WithLp.prod_inner_apply]
    simp [WithLp.ofLp_sub]
  rw [hinner]
  have hnonneg : 0 ≤ ε * ‖u - WithLp.toLp 2 (xBar, φ xBar)‖ :=
    mul_nonneg hε.le (norm_nonneg _)
  linarith

private lemma epigraph_normal_eq_graph_of_snd_neg {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hz : z ∈ hilbertFrechetNormal (epigraphLp φ) u) (hneg : z.ofLp.2 < 0) :
    u.ofLp.2 = φ u.ofLp.1 := by
  by_contra hne
  have hlt : φ u.ofLp.1 < u.ofLp.2 := lt_of_le_of_ne hz.1 (Ne.symm hne)
  rw [mem_hilbertFrechetNormal_iff_exists_pos] at hz
  obtain ⟨δ, hδ, hball⟩ := hz.2 ((-z.ofLp.2) / 2) (by linarith)
  let t : ℝ := min (δ / 2) ((u.ofLp.2 - φ u.ofLp.1) / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (by linarith)
  let v : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (u.ofLp.1, u.ofLp.2 - t)
  have hv_epi : v ∈ epigraphLp φ := by
    rw [mem_epigraphLp_iff]
    change φ u.ofLp.1 ≤ u.ofLp.2 - t
    have ht_le : t ≤ (u.ofLp.2 - φ u.ofLp.1) / 2 := min_le_right _ _
    linarith
  have hv_sub : v - u = WithLp.toLp 2 (0, -t) := by
    apply (WithLp.equiv 2 _).injective; ext <;> simp [v]
  have hv_norm : ‖v - u‖ = t := by
    rw [hv_sub]
    have hsq : ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), -t)‖ ^ 2 = t ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
    have hnonneg : 0 ≤ ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), -t)‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), -t)‖ - t)]
  have hnorm_lt : ‖v - u‖ < δ := by
    rw [hv_norm]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hineq := hball v hv_epi hnorm_lt
  rw [hv_norm, hv_sub, WithLp.prod_inner_apply] at hineq
  simp only [inner_zero_right, zero_add, RCLike.inner_apply, conj_trivial] at hineq
  nlinarith

private lemma epigraph_normal_to_frechetSubdiff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} :
    WithLp.toLp 2 (w, (-1 : ℝ)) ∈ hilbertFrechetNormal (epigraphLp φ) (WithLp.toLp 2 (x, φ x)) ↔
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w ∈
        frechetSubdiff (fun y ↦ (φ y : EReal)) x := by
  rw [mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone
      (f := fun y ↦ (φ y : EReal)) (r := φ x) rfl,
    mem_hilbertFrechetNormal_iff_exists_pos, mem_frechetNormalCone_iff_exists_pos]
  have hmem1 : WithLp.toLp 2 (x, φ x) ∈ epigraphLp φ := mem_epigraphLp_iff.2 le_rfl
  have hmem2 :
      (x, φ x) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | (φ p.1 : EReal) ≤ (p.2 : EReal)} := by
    simp
  simp only [hmem1, hmem2, true_and]
  have hlin (p : EuclideanSpace ℝ (Fin n) × ℝ) :
      ⟪WithLp.toLp 2 (w, (-1 : ℝ)), WithLp.toLp 2 p - WithLp.toLp 2 (x, φ x)⟫_ℝ =
        epigraphLinear (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w)
          (p - (x, φ x)) := by
    rw [WithLp.prod_inner_apply, epigraphLinear_apply]
    simp [InnerProductSpace.toDual_apply_apply, sub_eq_add_neg]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ / 2, half_pos hδ, fun p hp hnorm ↦ ?_⟩
    have hp_real : φ p.1 ≤ p.2 := EReal.coe_le_coe_iff.1 hp
    have hlp_le : ‖WithLp.toLp 2 p - WithLp.toLp 2 (x, φ x)‖ ≤ 2 * ‖p - (x, φ x)‖ :=
      lp2_norm_le_two_mul_prod_norm (WithLp.toLp 2 p - WithLp.toLp 2 (x, φ x))
    have hlp_lt : ‖WithLp.toLp 2 p - WithLp.toLp 2 (x, φ x)‖ < δ := by linarith
    have hineq := hball (WithLp.toLp 2 p) hp_real hlp_lt
    rw [hlin p] at hineq
    calc epigraphLinear (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w) (p - (x, φ x))
        ≤ (ε / 2) * ‖WithLp.toLp 2 p - WithLp.toLp 2 (x, φ x)‖ := hineq
      _ ≤ (ε / 2) * (2 * ‖p - (x, φ x)‖) := mul_le_mul_of_nonneg_left hlp_le (half_pos hε).le
      _ = ε * ‖p - (x, φ x)‖ := by ring
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun u hu hnorm ↦ ?_⟩
    have hprod_le : ‖u.ofLp - (x, φ x)‖ ≤ ‖u - WithLp.toLp 2 (x, φ x)‖ :=
      prod_norm_le_lp2_norm (u - WithLp.toLp 2 (x, φ x))
    have hineq := hball u.ofLp (EReal.coe_le_coe_iff.2 hu) (hprod_le.trans_lt hnorm)
    have hu_eq : WithLp.toLp 2 u.ofLp = u := rfl
    rw [← hu_eq, hlin u.ofLp]
    exact hineq.trans (mul_le_mul_of_nonneg_left hprod_le hε.le)

/-- For a continuous function `φ : EuclideanSpace ℝ (Fin n) → ℝ`, the epigraphical Euclidean
limiting subdifferential coincides under Riesz duality with
`VariationalAnalysis.limitingSubdiff (fun x ↦ (φ x : EReal)) xBar`. -/
theorem mem_euclideanLimitingSubdiff_iff_toDual_mem_limitingSubdiff {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ)
    {xBar xStar : EuclideanSpace ℝ (Fin n)} :
    xStar ∈ euclideanLimitingSubdiff φ xBar ↔
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) xStar ∈
        limitingSubdiff (fun x ↦ (φ x : EReal)) xBar := by
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  let toProd := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  rw [mem_euclideanLimitingSubdiff_iff, mem_hilbertLimitingNormal_iff, mem_limitingSubdiff_iff]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe,
    true_and]
  constructor
  · rintro ⟨pSeq, qSeq, _, hpLim, hqLim, hqMem⟩
    have hxLim : Tendsto (fun k ↦ (pSeq k).ofLp.1) atTop (𝓝 xBar) := by
      have h := ((continuous_fst.comp toProd.continuous).tendsto
        (WithLp.toLp 2 (xBar, φ xBar))).comp hpLim
      exact h
    have hz1Lim : Tendsto (fun k ↦ (qSeq k).ofLp.1) atTop (𝓝 xStar) := by
      have h := ((continuous_fst.comp toProd.continuous).tendsto
        (WithLp.toLp 2 (xStar, (-1 : ℝ)))).comp hqLim
      exact h
    have hz2Lim : Tendsto (fun k ↦ (qSeq k).ofLp.2) atTop (𝓝 (-1 : ℝ)) := by
      have h := ((continuous_snd.comp toProd.continuous).tendsto
        (WithLp.toLp 2 (xStar, (-1 : ℝ)))).comp hqLim
      exact h
    have hneg_nhds : Set.Iio (0 : ℝ) ∈ 𝓝 (-1 : ℝ) := Iio_mem_nhds (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz2Lim.eventually hneg_nhds)
    let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (pSeq (k + N)).ofLp.1
    let βSeq : ℕ → ℝ := fun k ↦ -(qSeq (k + N)).ofLp.2
    let wSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (βSeq k)⁻¹ • (qSeq (k + N)).ofLp.1
    have hβPos : ∀ k, 0 < βSeq k := fun k ↦ by
      have hlt : (qSeq (k + N)).ofLp.2 < 0 := hN (k + N) (Nat.le_add_left N k)
      change 0 < -(qSeq (k + N)).ofLp.2
      linarith
    have hβLim : Tendsto βSeq atTop (𝓝 (1 : ℝ)) := by
      have h := (hz2Lim.comp (tendsto_add_atTop_nat N)).neg
      simpa [βSeq] using h
    have hxSeqLim : Tendsto xSeq atTop (𝓝 xBar) := hxLim.comp (tendsto_add_atTop_nat N)
    have hwSeqLim : Tendsto wSeq atTop (𝓝 xStar) := by
      have h := (hβLim.inv₀ one_ne_zero).smul (hz1Lim.comp (tendsto_add_atTop_nat N))
      simpa [wSeq] using h
    have hEqGraph : ∀ k, pSeq (k + N) = WithLp.toLp 2 (xSeq k, φ (xSeq k)) := fun k ↦ by
      have h2 := epigraph_normal_eq_graph_of_snd_neg (hqMem (k + N))
        (hN (k + N) (Nat.le_add_left N k))
      apply (WithLp.equiv 2 _).injective
      ext
      · rfl
      · exact h2
    have hwMem : ∀ k, e (wSeq k) ∈ frechetSubdiff (fun x ↦ (φ x : EReal)) (xSeq k) := fun k ↦ by
      rw [← epigraph_normal_to_frechetSubdiff]
      have hsc := smul_mem_hilbertFrechetNormal (inv_pos.2 (hβPos k)).le (hqMem (k + N))
      rw [hEqGraph k] at hsc
      have hq_eq : (βSeq k)⁻¹ • qSeq (k + N) = WithLp.toLp 2 (wSeq k, (-1 : ℝ)) := by
        apply (WithLp.equiv 2 _).injective
        ext
        · rfl
        · change (βSeq k)⁻¹ * (qSeq (k + N)).ofLp.2 = -1
          have hlt : (qSeq (k + N)).ofLp.2 < 0 := hN (k + N) (Nat.le_add_left N k)
          have hne : (qSeq (k + N)).ofLp.2 ≠ 0 := hlt.ne
          change (-(qSeq (k + N)).ofLp.2)⁻¹ * (qSeq (k + N)).ofLp.2 = -1
          rw [inv_neg, neg_mul, inv_mul_cancel₀ hne]
      rwa [hq_eq] at hsc
    exact ⟨xSeq, fun k ↦ e (wSeq k), hwMem, hxSeqLim,
      (hφ.tendsto xBar).comp hxSeqLim, (e.continuous.tendsto xStar).comp hwSeqLim⟩
  · rintro ⟨xSeq, ηSeq, hηMem, hxLim, hφLim, hηLim⟩
    let wSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ e.symm (ηSeq k)
    have hwLim : Tendsto wSeq atTop (𝓝 xStar) := by
      have h := (e.symm.continuous.tendsto (e xStar)).comp hηLim
      change Tendsto wSeq atTop (𝓝 (e.symm (e xStar))) at h
      rwa [e.symm_apply_apply] at h
    refine ⟨fun k ↦ WithLp.toLp 2 (xSeq k, φ (xSeq k)),
      fun k ↦ WithLp.toLp 2 (wSeq k, (-1 : ℝ)),
      fun _ ↦ mem_epigraphLp_iff.2 le_rfl, ?_, ?_, fun k ↦ ?_⟩
    · exact (toProd.symm.continuous.tendsto (xBar, φ xBar)).comp (hxLim.prodMk_nhds hφLim)
    · exact (toProd.symm.continuous.tendsto (xStar, (-1 : ℝ))).comp
        (hwLim.prodMk_nhds tendsto_const_nhds)
    · rw [epigraph_normal_to_frechetSubdiff]
      change e (e.symm (ηSeq k)) ∈ frechetSubdiff (fun x ↦ (φ x : EReal)) (xSeq k)
      rw [e.apply_symm_apply]
      exact hηMem k

end EuclideanSubdiff

/-! ### Finite-Maximum Objective and Max-Function Subdifferential Rule -/

section MaxFunctionRule

private lemma continuous_finset_sum_fun {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a :=
      funext fun a ↦ Finset.sum_insert hi
    rw [heq]
    exact h1.add h2

private lemma tendsto_finset_sum_fun {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

/-- The pointwise maximum `max_{i : Fin m} φ i x` of a nonempty finite family of real-valued
functions on `EuclideanSpace ℝ (Fin n)`. -/
def maxObj {n m : ℕ} [NeZero m] (φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ φ i x)

/-- Definitional unfolding of `VariationalAnalysis.maxObj`. -/
theorem maxObj_def {n m : ℕ} [NeZero m] (φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maxObj φ x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ φ i x) := rfl

/-- Each component `φ i x` is bounded above by `maxObj φ x`. -/
theorem le_maxObj {n m : ℕ} [NeZero m] (φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    φ i x ≤ maxObj φ x :=
  Finset.le_sup' (f := fun j ↦ φ j x) (Finset.mem_univ i)

/-- `maxObj φ x ≤ c` if and only if `φ i x ≤ c` for all `i : Fin m`. -/
@[simp, grind =]
theorem maxObj_le_iff {n m : ℕ} [NeZero m] {φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    maxObj φ x ≤ c ↔ ∀ i : Fin m, φ i x ≤ c := by
  rw [maxObj_def, Finset.sup'_le_iff]
  simp

/-- The pointwise maximum of finitely many continuous functions is continuous. -/
theorem continuous_maxObj {n m : ℕ} [NeZero m] {φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ i, Continuous (φ i)) :
    Continuous (maxObj φ) := by
  have haux : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
      Continuous (fun x ↦ s.sup' hs (fun i ↦ φ i x)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro hs; exact False.elim (Finset.not_nonempty_empty hs)
    | insert a s ha ih =>
      intro hs_ins
      by_cases hs : s.Nonempty
      · have heq : (fun x ↦ (insert a s).sup' hs_ins (fun i ↦ φ i x)) =
            fun x ↦ max (φ a x) (s.sup' hs (fun i ↦ φ i x)) := by
          ext x; exact Finset.sup'_insert hs (fun i ↦ φ i x)
        rw [heq]
        exact (hφ a).max (ih hs)
      · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
        have heq : (fun x ↦ (insert a s).sup' hs_ins (fun i ↦ φ i x)) = φ a := by
          ext x
          have hmem : ∀ i ∈ insert a s, i = a := fun i hi ↦ by
            simpa [hsempty] using hi
          apply le_antisymm
          · exact Finset.sup'_le hs_ins _ fun i hi ↦ by rw [hmem i hi]
          · exact Finset.le_sup' (f := fun i ↦ φ i x) (Finset.mem_insert_self a s)
        rw [heq]
        exact hφ a
  exact haux Finset.univ Finset.univ_nonempty

/-- The active index set `{i : Fin m | φ i xBar = maxObj φ xBar}` achieving the maximum at `xBar`.
-/
noncomputable def activeMaxSet {n m : ℕ} [NeZero m] (φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ φ i xBar = maxObj φ xBar)

/-- Definitional unfolding of `VariationalAnalysis.activeMaxSet`. -/
theorem activeMaxSet_def {n m : ℕ} [NeZero m] (φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    activeMaxSet φ xBar = Finset.univ.filter (fun i ↦ φ i xBar = maxObj φ xBar) := rfl

/-- Membership characterization for `VariationalAnalysis.activeMaxSet`. -/
@[simp, grind =]
theorem mem_activeMaxSet_iff {n m : ℕ} [NeZero m] {φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ activeMaxSet φ xBar ↔ φ i xBar = maxObj φ xBar := by
  rw [activeMaxSet_def, Finset.mem_filter]
  simp

/-- The active index set `activeMaxSet φ xBar` is always nonempty. -/
theorem activeMaxSet_nonempty {n m : ℕ} [NeZero m] (φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    (activeMaxSet φ xBar).Nonempty := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ φ j xBar)
  exact ⟨i, mem_activeMaxSet_iff.2 hi.symm⟩

private lemma eventually_activeMaxSet_subset {n m : ℕ} [NeZero m]
    {φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ∀ i, Continuous (φ i))
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ x in 𝓝 xBar, activeMaxSet φ x ⊆ activeMaxSet φ xBar := by
  have hmax_cont : Continuous (maxObj φ) := continuous_maxObj hφ
  have hnot : ∀ i ∈ Finset.univ.filter (fun j ↦ j ∉ activeMaxSet φ xBar),
      ∀ᶠ x in 𝓝 xBar, φ i x < maxObj φ x := by
    intro i hi
    have hne : φ i xBar ≠ maxObj φ xBar := by
      simpa [mem_activeMaxSet_iff] using (Finset.mem_filter.1 hi).2
    have hlt : φ i xBar < maxObj φ xBar := lt_of_le_of_ne (le_maxObj φ xBar i) hne
    exact (isOpen_lt (hφ i) hmax_cont).mem_nhds hlt
  filter_upwards [(Filter.eventually_all_finset _).2 hnot] with x hx i hi
  by_contra hi_not
  have hlt := hx i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_not⟩)
  exact hlt.ne (mem_activeMaxSet_iff.1 hi)

private lemma inner_le_sup_gradient_of_mem_frechetSubdiff_maxObj {n m : ℕ} [NeZero m]
    {φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : ∀ i, Differentiable ℝ (φ i)) (x w : EuclideanSpace ℝ (Fin n))
    (hw : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w ∈
      frechetSubdiff (fun y ↦ (maxObj φ y : EReal)) x)
    (d : EuclideanSpace ℝ (Fin n)) :
    ⟪w, d⟫_ℝ ≤ (activeMaxSet φ x).sup' (activeMaxSet_nonempty φ x)
      (fun i ↦ ⟪gradient (φ i) x, d⟫_ℝ) := by
  have hφ_cont : ∀ i, Continuous (φ i) := fun i ↦ (hdiff i).continuous
  set M : ℝ := (activeMaxSet φ x).sup' (activeMaxSet_nonempty φ x)
    (fun i ↦ ⟪gradient (φ i) x, d⟫_ℝ)
  by_cases hd : d = 0
  · subst hd
    have hM0 : M = 0 := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun _ _ ↦ by simp
      · obtain ⟨i, hi⟩ := activeMaxSet_nonempty φ x
        exact (by simp : (0 : ℝ) ≤ ⟪gradient (φ i) x, 0⟫_ℝ).trans
          (Finset.le_sup' (f := fun j ↦ ⟪gradient (φ j) x, 0⟫_ℝ) hi)
    simp [hM0]
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' : 0 < ε / (2 * ‖d‖) := div_pos hε (by positivity)
    have hsub := (mem_frechetSubdiff_coe_iff.1 hw) (ε / (2 * ‖d‖)) hε'
    have hact := eventually_activeMaxSet_subset hφ_cont x
    have hgrad_ev : ∀ i ∈ activeMaxSet φ x,
        ∀ᶠ y in 𝓝 x,
          φ i y - φ i x - ⟪gradient (φ i) x, y - x⟫_ℝ ≤ (ε / (2 * ‖d‖)) * ‖y - x‖ := by
      intro i _
      have hg := (hdiff i x).hasGradientAt
      rw [hasGradientAt_iff_isLittleO] at hg
      filter_upwards [hg.bound hε'] with y hy
      exact (Real.le_norm_self _).trans hy
    have hall_grad := (Filter.eventually_all_finset (activeMaxSet φ x)).2 hgrad_ev
    have hcomb : ∀ᶠ y in 𝓝 x,
        maxObj φ x + ⟪w, y - x⟫_ℝ - (ε / (2 * ‖d‖)) * ‖y - x‖ ≤ maxObj φ y ∧
          activeMaxSet φ y ⊆ activeMaxSet φ x ∧
          ∀ i ∈ activeMaxSet φ x,
            φ i y - φ i x - ⟪gradient (φ i) x, y - x⟫_ℝ ≤ (ε / (2 * ‖d‖)) * ‖y - x‖ := by
      filter_upwards [hsub, hact, hall_grad] with y hy1 hy2 hy3
      exact ⟨by simpa [InnerProductSpace.toDual_apply_apply] using hy1, hy2, hy3⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hcomb
    let t : ℝ := r / (2 * ‖d‖)
    have ht_pos : 0 < t := div_pos hr (by positivity)
    let y : EuclideanSpace ℝ (Fin n) := x + t • d
    have hyx : y - x = t • d := by simp [y]
    have hdist : dist y x < r := by
      rw [dist_eq_norm, hyx, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖d‖ = r / 2 := by dsimp [t]; field_simp
        _ < r := half_lt_self hr
    obtain ⟨h1, h2, h3⟩ := hball hdist
    obtain ⟨i, hi_y⟩ := activeMaxSet_nonempty φ y
    have hi_x : i ∈ activeMaxSet φ x := h2 hi_y
    have hφiy : φ i y = maxObj φ y := mem_activeMaxSet_iff.1 hi_y
    have hφix : φ i x = maxObj φ x := mem_activeMaxSet_iff.1 hi_x
    have hgi := h3 i hi_x
    rw [hφiy, hφix, hyx, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hgi
    rw [hyx, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
    have hgi_le : ⟪gradient (φ i) x, d⟫_ℝ ≤ M :=
      Finset.le_sup' (f := fun j ↦ ⟪gradient (φ j) x, d⟫_ℝ) hi_x
    have hbound : t * ⟪w, d⟫_ℝ ≤ t * (M + ε) := by
      have hcancel : (ε / (2 * ‖d‖)) * (t * ‖d‖) = t * (ε / 2) := by
        field_simp [hd_pos.ne']
      nlinarith [h1, hgi, mul_le_mul_of_nonneg_left hgi_le ht_pos.le, hcancel]
    exact (mul_le_mul_iff_right₀ ht_pos).1 hbound

private lemma mem_convexHull_of_forall_inner_le_sup {n : ℕ} {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (v : ι → EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n))
    (hle : ∀ d : EuclideanSpace ℝ (Fin n), ⟪w, d⟫_ℝ ≤ s.sup' hs (fun i ↦ ⟪v i, d⟫_ℝ)) :
    w ∈ convexHull ℝ (v '' (s : Set ι)) := by
  by_contra hw
  have hfin : (v '' (s : Set ι)).Finite := s.finite_toSet.image v
  have hclosed : IsClosed (convexHull ℝ (v '' (s : Set ι))) := hfin.isClosed_convexHull ℝ
  obtain ⟨f, u, hf_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hclosed hw
  let d : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm f
  have hf_eq : ∀ z, f z = ⟪z, d⟫_ℝ := fun z ↦ by
    rw [real_inner_comm]
    change f z = (InnerProductSpace.toDual ℝ _ d) z
    simp [d]
  have hsup_lt : s.sup' hs (fun i ↦ ⟪v i, d⟫_ℝ) < u := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    rw [← hf_eq]
    exact hf_lt (v i) (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
  have hwd : u < ⟪w, d⟫_ℝ := by rwa [← hf_eq]
  linarith [hle d]

private lemma exists_simplex_weights_of_mem_convexHull {n m : ℕ}
    {s : Finset (Fin m)} {v : Fin m → EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ convexHull ℝ (v '' (s : Set (Fin m)))) :
    ∃ α : Fin m → ℝ, (∀ i ∈ s, 0 ≤ α i) ∧ (∀ i ∉ s, α i = 0) ∧
      (∑ i ∈ s, α i = 1) ∧ w = ∑ i ∈ s, α i • v i := by
  classical
  rw [_root_.convexHull_eq] at hw
  obtain ⟨ι, t, c, z, hc_nn, hc_sum, hz_mem, hcomb⟩ := hw
  have hi_ex : ∀ p ∈ t, ∃ i ∈ s, v i = z p := fun p hp ↦ hz_mem p hp
  let idx : ι → Fin m := fun p ↦
    if hp : p ∈ t then (hi_ex p hp).choose else ⟨0, by
      rcases Finset.eq_empty_or_nonempty s with rfl | ⟨j, _⟩
      · exfalso
        have ht_ne : t.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hc_sum
          norm_num at hc_sum
        obtain ⟨p, hp⟩ := ht_ne
        obtain ⟨j, hj, _⟩ := hi_ex p hp
        exact Finset.notMem_empty j hj
      · exact Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.2 ⟨j⟩).ne'⟩
  have hidx_mem : ∀ p ∈ t, idx p ∈ s := fun p hp ↦ by
    simp only [idx, hp, ↓reduceDIte]
    exact (hi_ex p hp).choose_spec.1
  have hidx_eq : ∀ p ∈ t, v (idx p) = z p := fun p hp ↦ by
    simp only [idx, hp, ↓reduceDIte]
    exact (hi_ex p hp).choose_spec.2
  let α : Fin m → ℝ := fun i ↦ if i ∈ s then ∑ p ∈ t with idx p = i, c p else 0
  refine ⟨α, fun i hi ↦ ?_, fun i hi ↦ by simp [α, hi], ?_, ?_⟩
  · simp only [α, hi, ↓reduceIte]
    exact Finset.sum_nonneg fun p hp ↦ hc_nn p (Finset.mem_filter.1 hp).1
  · have hpart := Finset.sum_fiberwise_of_maps_to (s := t) (t := s) (g := idx) (f := c) hidx_mem
    rw [hc_sum] at hpart
    rw [← hpart]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [α, hi]
  · rw [← hcomb, t.centerMass_eq_of_sum_1 z hc_sum]
    have hpart := Finset.sum_fiberwise_of_maps_to (s := t) (t := s) (g := idx)
      (f := fun p ↦ c p • z p) hidx_mem
    rw [← hpart]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [α, hi, ↓reduceIte, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpt, hpidx⟩ := Finset.mem_filter.1 hp
    rw [← hpidx, hidx_eq p hpt]

/-- **Max-function subdifferential rule**: for continuously differentiable functions
`φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ` (`m ≥ 1`), every Euclidean limiting subgradient of
`maxObj φ` at `xBar` is a convex combination of `{gradient (φ i) xBar | i ∈ activeMaxSet φ xBar}`.
-/
theorem euclideanLimitingSubdiff_maxObj_subset {n m : ℕ} [NeZero m]
    {φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i))
    (xBar : EuclideanSpace ℝ (Fin n)) :
    euclideanLimitingSubdiff (maxObj φ) xBar ⊆
      {xStar | ∃ α : Fin m → ℝ,
        (∀ i ∈ activeMaxSet φ xBar, 0 ≤ α i) ∧
        (∑ i ∈ activeMaxSet φ xBar, α i = 1) ∧
        xStar = ∑ i ∈ activeMaxSet φ xBar, α i • gradient (φ i) xBar} := by
  have hdiff : ∀ i, Differentiable ℝ (φ i) := fun i ↦ (hφ i).differentiable one_ne_zero
  have hφ_cont : ∀ i, Continuous (φ i) := fun i ↦ (hdiff i).continuous
  have hgrad_cont : ∀ i, Continuous (gradient (φ i)) := fun i ↦ by
    have hfcont : Continuous (fderiv ℝ (φ i)) := (hφ i).continuous_fderiv one_ne_zero
    have heq :
        gradient (φ i) = fun x ↦ (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (φ i) x) := rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp hfcont
  intro xStar hxStar
  rw [mem_euclideanLimitingSubdiff_iff_toDual_mem_limitingSubdiff (continuous_maxObj hφ_cont),
    mem_limitingSubdiff_iff] at hxStar
  rcases hxStar with ⟨_, _, xSeq, ηSeq, hηMem, hxLim, _, hηLim⟩
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  let wSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ e.symm (ηSeq k)
  have hwLim : Tendsto wSeq atTop (𝓝 xStar) := by
    have h := (e.symm.continuous.tendsto (e xStar)).comp hηLim
    change Tendsto wSeq atTop (𝓝 (e.symm (e xStar))) at h
    rwa [e.symm_apply_apply] at h
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 (hxLim.eventually (eventually_activeMaxSet_subset hφ_cont xBar))
  have hex : ∀ k : ℕ, ∃ α : Fin m → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∀ i ∉ activeMaxSet φ xBar, α i = 0) ∧
      (∑ i ∈ activeMaxSet φ xBar, α i = 1) ∧
      wSeq (k + N) = ∑ i ∈ activeMaxSet φ xBar, α i • gradient (φ i) (xSeq (k + N)) := by
    intro k
    have hsub : activeMaxSet φ (xSeq (k + N)) ⊆ activeMaxSet φ xBar :=
      hN (k + N) (Nat.le_add_left N k)
    have hw_sub :
        e (wSeq (k + N)) ∈ frechetSubdiff (fun y ↦ (maxObj φ y : EReal)) (xSeq (k + N)) := by
      change e (e.symm (ηSeq (k + N))) ∈ _
      rw [e.apply_symm_apply]
      exact hηMem (k + N)
    have hmem_hull : wSeq (k + N) ∈
        convexHull ℝ ((fun i ↦ gradient (φ i) (xSeq (k + N))) ''
          (activeMaxSet φ (xSeq (k + N)) : Set (Fin m))) :=
      mem_convexHull_of_forall_inner_le_sup (activeMaxSet φ (xSeq (k + N)))
        (activeMaxSet_nonempty φ (xSeq (k + N)))
        (fun i ↦ gradient (φ i) (xSeq (k + N))) (wSeq (k + N))
        (inner_le_sup_gradient_of_mem_frechetSubdiff_maxObj hdiff (xSeq (k + N))
          (wSeq (k + N)) hw_sub)
    obtain ⟨α, hα_nn, hα_zero, hα_sum, hα_eq⟩ :=
      exists_simplex_weights_of_mem_convexHull hmem_hull
    refine ⟨α, fun i ↦ ?_, fun i hi ↦ hα_zero i fun h ↦ hi (hsub h), ?_, ?_⟩
    · by_cases hi : i ∈ activeMaxSet φ (xSeq (k + N))
      · exact hα_nn i hi
      · rw [hα_zero i hi]
    · rw [← hα_sum]
      exact (Finset.sum_subset hsub fun i _ hi ↦ hα_zero i hi).symm
    · rw [hα_eq]
      exact Finset.sum_subset (f := fun i ↦ α i • gradient (φ i) (xSeq (k + N))) hsub
        fun i _ hi ↦ by rw [hα_zero i hi, zero_smul]
  choose αSeq hα_nn hα_zero hα_sum hα_eq using hex
  let S : Set (Fin m → ℝ) :=
    (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ∩
      {α : Fin m → ℝ | ∑ i ∈ activeMaxSet φ xBar, α i = 1}
  have hS_comp : IsCompact S := by
    have hcube : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hclosed : IsClosed {α : Fin m → ℝ | ∑ i ∈ activeMaxSet φ xBar, α i = 1} :=
      isClosed_eq (continuous_finset_sum_fun _ fun i _ ↦ continuous_apply i) continuous_const
    exact hcube.inter_right hclosed
  have hα_mem_S : ∀ k, αSeq k ∈ S := fun k ↦ by
    refine ⟨fun i _ ↦ ⟨hα_nn k i, ?_⟩, hα_sum k⟩
    by_cases hi : i ∈ activeMaxSet φ xBar
    · calc αSeq k i ≤ ∑ j ∈ activeMaxSet φ xBar, αSeq k j :=
          Finset.single_le_sum (fun j _ ↦ hα_nn k j) hi
        _ = 1 := hα_sum k
    · rw [hα_zero k i hi]; exact zero_le_one
  obtain ⟨α, hαS, φIdx, hφMono, hαLim⟩ := hS_comp.tendsto_subseq hα_mem_S
  have hxSub : Tendsto (fun k ↦ xSeq (φIdx k + N)) atTop (𝓝 xBar) :=
    hxLim.comp ((tendsto_add_atTop_nat N).comp hφMono.tendsto_atTop)
  have hwSub : Tendsto (fun k ↦ wSeq (φIdx k + N)) atTop (𝓝 xStar) :=
    hwLim.comp ((tendsto_add_atTop_nat N).comp hφMono.tendsto_atTop)
  have hsumLim : Tendsto
      (fun k ↦ ∑ i ∈ activeMaxSet φ xBar, αSeq (φIdx k) i • gradient (φ i) (xSeq (φIdx k + N)))
      atTop (𝓝 (∑ i ∈ activeMaxSet φ xBar, α i • gradient (φ i) xBar)) := by
    refine tendsto_finset_sum_fun (activeMaxSet φ xBar) fun i _ ↦ ?_
    exact (((continuous_apply i).tendsto α).comp hαLim).smul
      (((hgrad_cont i).tendsto xBar).comp hxSub)
  have hwSub' : Tendsto
      (fun k ↦ ∑ i ∈ activeMaxSet φ xBar, αSeq (φIdx k) i • gradient (φ i) (xSeq (φIdx k + N)))
      atTop (𝓝 xStar) :=
    hwSub.congr fun k ↦ hα_eq (φIdx k)
  exact ⟨α, fun i _ ↦ (hαS.1 i (Set.mem_univ i)).1, hαS.2, tendsto_nhds_unique hwSub' hsumLim⟩

/-! ### Non-Vacuity Benchmark on `EuclideanSpace ℝ (Fin 2)` -/

/-- Concrete two-dimensional benchmark for `euclideanLimitingSubdiff` and
`euclideanLimitingSubdiff_maxObj_subset`: for `φ 0 x = x 0` and `φ 1 x = -x 0` on
`EuclideanSpace ℝ (Fin 2)`, `maxObj φ x = |x 0|` has `0 ∈ euclideanLimitingSubdiff (maxObj φ) 0`
(strictly exercising a nontrivial active-set convex combination with weights `1/2, 1/2`),
while every `xStar ∈ euclideanLimitingSubdiff (maxObj φ) 0` has `xStar 0 ∈ [-1, 1]` and
`xStar 1 = 0`. -/
theorem absFirstCoord_maxObj_benchmark :
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ if i = 0 then x 0 else -x 0
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ euclideanLimitingSubdiff (maxObj φ) 0 ∧
      ∀ xStar ∈ euclideanLimitingSubdiff (maxObj φ) 0,
        -1 ≤ xStar 0 ∧ xStar 0 ≤ 1 ∧ xStar 1 = 0 := by
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i x ↦ if i = 0 then x 0 else -x 0
  have hmax_nonneg : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ maxObj φ x := fun x ↦ by
    have h0 : x 0 ≤ maxObj φ x := by simpa [φ] using le_maxObj φ x 0
    have h1 : -x 0 ≤ maxObj φ x := by simpa [φ] using le_maxObj φ x 1
    linarith
  have hmax_zero : maxObj φ (0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
    le_antisymm (maxObj_le_iff.2 fun i ↦ by fin_cases i <;> simp [φ]) (hmax_nonneg 0)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ euclideanLimitingSubdiff (maxObj φ) 0 :=
    zero_mem_euclideanLimitingSubdiff_of_isLocalMin
      (Eventually.of_forall fun x ↦ by rw [hmax_zero]; exact hmax_nonneg x)
  have hlin0 : φ 0 = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 (1 : ℝ)) := by
    ext x
    simp [φ, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hlin1 : φ 1 = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (-EuclideanSpace.single 0 (1 : ℝ)) := by
    ext x
    simp [φ, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hφ_c1 : ∀ i : Fin 2, ContDiff ℝ 1 (φ i) := fun i ↦ by
    fin_cases i
    · change ContDiff ℝ 1 (φ 0)
      rw [hlin0]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))).contDiff
    · change ContDiff ℝ 1 (φ 1)
      rw [hlin1]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (-EuclideanSpace.single 0 (1 : ℝ))).contDiff
  have hgrad0 : gradient (φ 0) (0 : EuclideanSpace ℝ (Fin 2)) =
      EuclideanSpace.single 0 (1 : ℝ) := by
    have hhas : HasGradientAt (φ 0) (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt, hlin0]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))).hasFDerivAt
    exact hhas.gradient
  have hgrad1 : gradient (φ 1) (0 : EuclideanSpace ℝ (Fin 2)) =
      -EuclideanSpace.single 0 (1 : ℝ) := by
    have hhas : HasGradientAt (φ 1) (-EuclideanSpace.single 0 (1 : ℝ)) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt, hlin1]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (-EuclideanSpace.single 0 (1 : ℝ))).hasFDerivAt
    exact hhas.gradient
  have hact : activeMaxSet φ (0 : EuclideanSpace ℝ (Fin 2)) = Finset.univ := by
    ext i
    rw [mem_activeMaxSet_iff, hmax_zero]
    fin_cases i <;> simp [φ]
  refine ⟨h0_mem, fun xStar hxStar ↦ ?_⟩
  obtain ⟨α, hα_nn, hα_sum, hx_eq⟩ := euclideanLimitingSubdiff_maxObj_subset hφ_c1 0 hxStar
  rw [hact] at hα_nn hα_sum hx_eq
  rw [Fin.sum_univ_two] at hα_sum hx_eq
  rw [hgrad0, hgrad1] at hx_eq
  have hα0 : 0 ≤ α 0 := hα_nn 0 (Finset.mem_univ 0)
  have hα1 : 0 ≤ α 1 := hα_nn 1 (Finset.mem_univ 1)
  have hx0 : xStar 0 = α 0 - α 1 := by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx_eq
    simpa [sub_eq_add_neg] using hc
  have hx1 : xStar 1 = 0 := by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx_eq
    simpa using hc
  exact ⟨by linarith, by linarith, hx1⟩

end MaxFunctionRule

end VariationalAnalysis

end Papers.arxiv_1902_07416

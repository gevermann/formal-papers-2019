module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin Aichholzer, Matias Korman, Yoshio
   Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber, "Graphs with large
   total angular resolution", arXiv:1908.06504, https://arxiv.org/abs/1908.06504. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.Path

/-!
# Total Angular Resolution of Straight-Line Graph Drawings

Core definitions and elementary geometric lemmas for straight-line graph drawings in the
Euclidean plane `ℂ`, their angular resolution `AR`, crossing resolution `CR`, and total angular
resolution `TAR`, following Aichholzer, Korman, Okamoto, Parada, Perz, van Renssen, and
Vogtenhuber, *Graphs with large total angular resolution* (`arXiv:1908.06504`).

## Main definitions

- `IsStraightLineDrawing`: injective planar vertex placement with no vertex on an edge interior.
- `IsPlaneStraightLineDrawing`: straight-line planar drawing via `SimpleGraph.IsPlanarDrawing`.
- `incidentAngle`, `crossingAngle`, `EdgesCross`: angles between incident and crossing edges.
- `angularResolution`, `crossingResolution`, `totalAngularResolution`, `graphTAR`, `HasTARGt`,
  `HasTARGe`.

## Main results

- `lt_totalAngularResolution_iff`, `le_totalAngularResolution_iff`: finite-graph characterizations.
- `lt_graphTAR_iff`: `α < graphTAR G ↔ HasTARGt G α` for `α < π` on finite graphs.
- `totalAngularResolution_comp_similarity`, `totalAngularResolution_comp_conj`: similarity and
  reflection invariance (using `angle_smul_left_of_pos` and `angle_smul_right_of_pos`).
- `cliqueFree_three_of_pi_div_three_lt_tar`: `TAR > 60°` forbids triangles.
- `equilateral_of_pi_div_three_le_tar`: `TAR ≥ 60°` forces every triangle to be equilateral.
- `exists_consecutive_angle_le_two_pi_div`: pigeonhole bound on angles around a point.
- `not_three_edges_cross_at_point`: `TAR > 60°` forbids three edges crossing at a single point.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open scoped Real InnerProductSpace unitInterval

section BasicDefinitions

variable {V W : Type*}

/-- A straight-line drawing of a simple graph `G` in `ℂ`: vertices are mapped injectively to
distinct points and no vertex lies in the open segment of any edge. -/
@[expose] def IsStraightLineDrawing (G : SimpleGraph V) (ν : V → ℂ) : Prop :=
  Injective ν ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, ν w ∉ openSegment ℝ (ν u) (ν v)

/-- A plane straight-line drawing of `G` in `ℂ`, reusing `SimpleGraph.IsPlanarDrawing` with
straight-line segments `Path.segment`. -/
abbrev IsPlaneStraightLineDrawing (G : SimpleGraph V) (ν : V → ℂ) : Prop :=
  G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))

/-- Unoriented angle in `[0, π]` between two edges `uv` and `uw` incident at `u`. -/
@[expose] noncomputable def incidentAngle (ν : V → ℂ) (u v w : V) : ℝ :=
  InnerProductGeometry.angle (ν v - ν u) (ν w - ν u)

/-- Unoriented angle formula for `incidentAngle`. -/
theorem incidentAngle_eq_angle (ν : V → ℂ) (u v w : V) :
    incidentAngle ν u v w = InnerProductGeometry.angle (ν v - ν u) (ν w - ν u) := rfl

/-- Crossing angle in `[0, π / 2]` between the supporting lines of segments `ab` and `cd`. -/
@[expose] noncomputable def crossingAngle (a b c d : ℂ) : ℝ :=
  min (InnerProductGeometry.angle (b - a) (d - c))
    (Real.pi - InnerProductGeometry.angle (b - a) (d - c))

/-- Minimum-angle formula for `crossingAngle`. -/
theorem crossingAngle_eq_min (a b c d : ℂ) :
    crossingAngle a b c d = min (InnerProductGeometry.angle (b - a) (d - c))
      (Real.pi - InnerProductGeometry.angle (b - a) (d - c)) := rfl

/-- Two edges `u₁v₁` and `u₂v₂` cross if their open straight-line segments intersect. -/
@[expose] def EdgesCross (ν : V → ℂ) (u₁ v₁ u₂ v₂ : V) : Prop :=
  (openSegment ℝ (ν u₁) (ν v₁) ∩ openSegment ℝ (ν u₂) (ν v₂)).Nonempty

/-- Characterization of crossing edges via intersection of open segments. -/
theorem edgesCross_iff {ν : V → ℂ} {u₁ v₁ u₂ v₂ : V} :
    EdgesCross ν u₁ v₁ u₂ v₂ ↔
      (openSegment ℝ (ν u₁) (ν v₁) ∩ openSegment ℝ (ν u₂) (ν v₂)).Nonempty := Iff.rfl

/-- The set of all angles formed by distinct edges incident to a common vertex. -/
def incidentAngleSet (G : SimpleGraph V) (ν : V → ℂ) : Set ℝ :=
  { θ : ℝ | ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧ θ = incidentAngle ν u v w }

/-- The set of all crossing angles formed by distinct edges whose open segments intersect. -/
def crossingAngleSet (G : SimpleGraph V) (ν : V → ℂ) : Set ℝ :=
  { θ : ℝ | ∃ u₁ v₁ u₂ v₂ : V,
      G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
      EdgesCross ν u₁ v₁ u₂ v₂ ∧ θ = crossingAngle (ν u₁) (ν v₁) (ν u₂) (ν v₂) }

/-- Angular resolution `AR(D)` of a straight-line drawing: the minimum angle between incident
edges, defaulting to `π` if no vertex has degree at least `2`. -/
noncomputable def angularResolution (G : SimpleGraph V) (ν : V → ℂ) : ℝ := by
  classical
  exact if (incidentAngleSet G ν).Nonempty then sInf (incidentAngleSet G ν) else Real.pi

/-- Crossing resolution `CR(D)` of a straight-line drawing: the minimum angle between crossing
edges, defaulting to `π` if no two edges cross. -/
noncomputable def crossingResolution (G : SimpleGraph V) (ν : V → ℂ) : ℝ := by
  classical
  exact if (crossingAngleSet G ν).Nonempty then sInf (crossingAngleSet G ν) else Real.pi

/-- Total angular resolution `TAR(D) = min(AR(D), CR(D))` of a straight-line drawing. -/
noncomputable def totalAngularResolution (G : SimpleGraph V) (ν : V → ℂ) : ℝ :=
  min (angularResolution G ν) (crossingResolution G ν)

/-- Total angular resolution `TAR(G)` of a graph `G`, defined as the supremum of `TAR(D)` over
all straight-line drawings `D` of `G`. -/
noncomputable def graphTAR (G : SimpleGraph V) : ℝ :=
  sSup { r : ℝ | ∃ ν : V → ℂ, IsStraightLineDrawing G ν ∧ totalAngularResolution G ν = r }

/-- Predicate stating that `G` admits a straight-line drawing with `TAR(D) > α`. -/
@[expose] def HasTARGt (G : SimpleGraph V) (α : ℝ) : Prop :=
  ∃ ν : V → ℂ, IsStraightLineDrawing G ν ∧ α < totalAngularResolution G ν

/-- Predicate stating that `G` admits a straight-line drawing with `TAR(D) ≥ α`. -/
@[expose] def HasTARGe (G : SimpleGraph V) (α : ℝ) : Prop :=
  ∃ ν : V → ℂ, IsStraightLineDrawing G ν ∧ α ≤ totalAngularResolution G ν

end BasicDefinitions

section StraightLineAPI

variable {V W : Type*}

/-- Vertex injectivity of a straight-line drawing. -/
theorem IsStraightLineDrawing.injective {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) : Injective ν := hD.1

/-- No vertex lies in the open segment of any edge of a straight-line drawing. -/
theorem IsStraightLineDrawing.vertex_notMem_openSegment {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) {u v : V} (h : G.Adj u v) (w : V) :
    ν w ∉ openSegment ℝ (ν u) (ν v) := hD.2 h w

/-- Monotonicity of straight-line drawings under spanning subgraphs. -/
theorem IsStraightLineDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G) {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) : IsStraightLineDrawing H ν :=
  ⟨hD.1, fun _ _ h w ↦ hD.2 (hle h) w⟩

/-- Pulling back a straight-line drawing along an injection. -/
theorem IsStraightLineDrawing.comap {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) {f : W → V} (hf : Injective f) :
    IsStraightLineDrawing (G.comap f) (ν ∘ f) :=
  ⟨hD.1.comp hf, fun _ _ h w ↦ hD.2 h (f w)⟩

/-- Restricting a straight-line drawing to an induced subgraph. -/
theorem IsStraightLineDrawing.induce {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (s : Set V) :
    IsStraightLineDrawing (G.induce s) (ν ∘ Subtype.val) :=
  hD.comap Subtype.val_injective

/-- Transporting a straight-line drawing across a graph isomorphism. -/
theorem IsStraightLineDrawing.ofIso {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G)
    {ν : V → ℂ} (hD : IsStraightLineDrawing G ν) : IsStraightLineDrawing H (ν ∘ e) :=
  ⟨hD.1.comp e.injective, fun _ _ h w ↦ hD.2 (e.map_rel_iff.mpr h) (e w)⟩

/-- The image of the open unit interval under `Path.segment a b` equals `openSegment ℝ a b`. -/
theorem path_segment_image_Ioo (a b : ℂ) :
    _root_.Path.segment a b '' Ioo (0 : I) 1 = openSegment ℝ a b := by
  ext z
  simp only [Set.mem_image, Set.mem_Ioo, openSegment_eq_image_lineMap, _root_.Path.segment]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(t : ℝ), ⟨ht0, ht1⟩, ?_⟩
    simp [AffineMap.lineMap_apply_module, Complex.real_smul]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨⟨t, ⟨ht0.le, ht1.le⟩⟩, ⟨ht0, ht1⟩, ?_⟩
    simp [AffineMap.lineMap_apply_module, Complex.real_smul]

/-- Every plane straight-line drawing is a straight-line drawing. -/
theorem IsPlaneStraightLineDrawing.isStraightLineDrawing {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsPlaneStraightLineDrawing G ν) : IsStraightLineDrawing G ν := by
  refine ⟨hD.injective_vertex, fun u v huv w hw ↦ ?_⟩
  rw [← path_segment_image_Ioo] at hw
  exact hD.vertex_notMem_image_Ioo huv w hw

/-- A plane straight-line drawing has no crossing edges. -/
theorem IsPlaneStraightLineDrawing.not_edgesCross {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsPlaneStraightLineDrawing G ν) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    ¬ EdgesCross ν u₁ v₁ u₂ v₂ := by
  intro ⟨z, hz1, hz2⟩
  rw [← path_segment_image_Ioo] at hz1 hz2
  exact Set.disjoint_left.mp (hD.disjoint_image_Ioo h₁ h₂ hne) hz1 hz2

/-- A straight-line drawing is plane iff no two distinct edges cross. -/
theorem isPlaneStraightLineDrawing_iff {G : SimpleGraph V} {ν : V → ℂ} :
    IsPlaneStraightLineDrawing G ν ↔
      IsStraightLineDrawing G ν ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
          s(u₁, v₁) ≠ s(u₂, v₂) → ¬ EdgesCross ν u₁ v₁ u₂ v₂ := by
  constructor
  · intro hD
    exact ⟨hD.isStraightLineDrawing, fun _ _ _ _ h₁ h₂ hne ↦ hD.not_edgesCross h₁ h₂ hne⟩
  · rintro ⟨hD, hnc⟩
    change G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))
    rw [SimpleGraph.isPlanarDrawing_iff]
    refine ⟨hD.1, ?_, ?_, ?_, ?_⟩
    · intro u v huv t₁ t₂ ht
      have h' : ν u = ν v ∨ (t₁ : ℝ) = (t₂ : ℝ) := by
        simpa [_root_.Path.segment] using ht
      rcases h' with heq | heq
      · exact (hD.1.ne huv.ne heq).elim
      · exact Subtype.ext heq
    · intro u v _
      ext z
      simp only [Set.mem_range, _root_.Path.segment]
      constructor <;> rintro ⟨t, rfl⟩
      · refine ⟨⟨1 - (t : ℝ), ⟨sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩⟩, ?_⟩
        simp
      · refine ⟨⟨1 - (t : ℝ), ⟨sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩⟩, ?_⟩
        simp
    · intro u v huv w hw
      rw [path_segment_image_Ioo] at hw
      exact hD.2 huv w hw
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
      rw [path_segment_image_Ioo, path_segment_image_Ioo, Set.disjoint_iff_inter_eq_empty,
        ← Set.not_nonempty_iff_eq_empty]
      exact hnc h₁ h₂ hne

end StraightLineAPI

section AngleProperties

variable {V W : Type*}

/-- `incidentAngle` is symmetric in the two neighbor vertices. -/
theorem incidentAngle_comm (ν : V → ℂ) (u v w : V) :
    incidentAngle ν u v w = incidentAngle ν u w v :=
  InnerProductGeometry.angle_comm _ _

/-- `incidentAngle` lies in `[0, π]`. -/
theorem incidentAngle_mem_Icc (ν : V → ℂ) (u v w : V) :
    incidentAngle ν u v w ∈ Icc 0 Real.pi :=
  ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩

/-- `crossingAngle` lies in `[0, π / 2]`. -/
theorem crossingAngle_mem_Icc (a b c d : ℂ) :
    crossingAngle a b c d ∈ Icc 0 (Real.pi / 2) := by
  have h0 := InnerProductGeometry.angle_nonneg (b - a) (d - c)
  have hpi := InnerProductGeometry.angle_le_pi (b - a) (d - c)
  unfold crossingAngle
  constructor
  · exact le_min h0 (sub_nonneg.mpr hpi)
  · rcases le_total (InnerProductGeometry.angle (b - a) (d - c)) (Real.pi / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)

/-- `crossingAngle` is symmetric in the endpoints of the first segment. -/
theorem crossingAngle_swap_left (a b c d : ℂ) :
    crossingAngle b a c d = crossingAngle a b c d := by
  unfold crossingAngle
  have h : a - b = -(b - a) := by ring
  rw [h, InnerProductGeometry.angle_neg_left, sub_sub_cancel, min_comm]

/-- `crossingAngle` is symmetric in the endpoints of the second segment. -/
theorem crossingAngle_swap_right (a b c d : ℂ) :
    crossingAngle a b d c = crossingAngle a b c d := by
  unfold crossingAngle
  have h : c - d = -(d - c) := by ring
  rw [h, InnerProductGeometry.angle_neg_right, sub_sub_cancel, min_comm]

/-- `crossingAngle` is symmetric between the two segments. -/
theorem crossingAngle_comm (a b c d : ℂ) :
    crossingAngle c d a b = crossingAngle a b c d := by
  unfold crossingAngle
  rw [InnerProductGeometry.angle_comm]

/-- `EdgesCross` is symmetric in the endpoints of the first edge. -/
theorem edgesCross_swap_left {ν : V → ℂ} {u₁ v₁ u₂ v₂ : V} :
    EdgesCross ν v₁ u₁ u₂ v₂ ↔ EdgesCross ν u₁ v₁ u₂ v₂ := by
  simp only [EdgesCross, openSegment_symm]

/-- `EdgesCross` is symmetric in the endpoints of the second edge. -/
theorem edgesCross_swap_right {ν : V → ℂ} {u₁ v₁ u₂ v₂ : V} :
    EdgesCross ν u₁ v₁ v₂ u₂ ↔ EdgesCross ν u₁ v₁ u₂ v₂ := by
  simp only [EdgesCross, openSegment_symm]

/-- `EdgesCross` is symmetric between the two edges. -/
theorem edgesCross_comm {ν : V → ℂ} {u₁ v₁ u₂ v₂ : V} :
    EdgesCross ν u₂ v₂ u₁ v₁ ↔ EdgesCross ν u₁ v₁ u₂ v₂ := by
  simp only [EdgesCross, Set.inter_comm]

/-- Complex multiplication by a nonzero scalar preserves unoriented angles in `ℂ`. -/
theorem angle_mul_left {a : ℂ} (ha : a ≠ 0) (z w : ℂ) :
    InnerProductGeometry.angle (a * z) (a * w) = InnerProductGeometry.angle z w := by
  have hnorm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hinner : ⟪a * z, a * w⟫_ℝ = ‖a‖ ^ 2 * ⟪z, w⟫_ℝ := by
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [InnerProductGeometry.angle, hinner, norm_mul]
  congr 1
  have hmul : ‖a‖ ^ 2 * ⟪z, w⟫_ℝ / (‖a‖ * ‖z‖ * (‖a‖ * ‖w‖)) = ⟪z, w⟫_ℝ / (‖z‖ * ‖w‖) := by
    field_simp [hnorm]
  exact hmul

/-- Complex conjugation preserves unoriented angles in `ℂ`. -/
theorem angle_conj (z w : ℂ) :
    InnerProductGeometry.angle (starRingEnd ℂ z) (starRingEnd ℂ w) =
      InnerProductGeometry.angle z w := by
  have hinner : ⟪starRingEnd ℂ z, starRingEnd ℂ w⟫_ℝ = ⟪z, w⟫_ℝ := by
    simp only [Complex.inner, Complex.conj_re, Complex.conj_im, Complex.mul_re]
    ring
  simp only [InnerProductGeometry.angle, hinner, RCLike.norm_conj]

/-- Positive real scaling on the left preserves unoriented angles. -/
theorem angle_smul_left_of_pos {t : ℝ} (ht : 0 < t) (z w : ℂ) :
    InnerProductGeometry.angle (t • z) w = InnerProductGeometry.angle z w :=
  InnerProductGeometry.angle_smul_left_of_pos z w ht

/-- Positive real scaling on the right preserves unoriented angles. -/
theorem angle_smul_right_of_pos {t : ℝ} (ht : 0 < t) (z w : ℂ) :
    InnerProductGeometry.angle z (t • w) = InnerProductGeometry.angle z w :=
  InnerProductGeometry.angle_smul_right_of_pos z w ht

/-- Cosine characterization of unoriented angle in `ℂ`. -/
private theorem cos_angle_eq_div (z w : ℂ) :
    Real.cos (InnerProductGeometry.angle z w) = ⟪z, w⟫_ℝ / (‖z‖ * ‖w‖) :=
  InnerProductGeometry.cos_angle z w

/-- If `θ ∈ [0, π]` and `cos θ = ⟪z, w⟫_ℝ / (‖z‖ * ‖w‖)`, then `angle z w = θ`. -/
private theorem angle_eq_of_cos {z w : ℂ} {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi)
    (hcos : Real.cos θ = ⟪z, w⟫_ℝ / (‖z‖ * ‖w‖)) :
    InnerProductGeometry.angle z w = θ := by
  rw [InnerProductGeometry.angle, ← hcos, Real.arccos_cos h0 hpi]

/-- Angle between two nonzero complex numbers in terms of the argument of their quotient. -/
theorem angle_eq_abs_arg_div {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    InnerProductGeometry.angle z w = |(w / z).arg| := by
  have h0 : 0 ≤ |(w / z).arg| := abs_nonneg _
  have hpi : |(w / z).arg| ≤ Real.pi :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  apply angle_eq_of_cos h0 hpi
  rw [Real.cos_abs, Complex.cos_arg (div_ne_zero hw hz)]
  have hdiv : (w / z).re = ⟪z, w⟫_ℝ / Complex.normSq z := by
    rw [Complex.div_re, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hdiv, norm_div, Complex.normSq_eq_norm_sq]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  field_simp [hnz, hnw]

/-- Angle between two unit complex exponentials `exp (α * I)` and `exp (β * I)` when
`|β - α| ≤ π`. -/
theorem angle_exp_I_of_abs_sub_le_pi {α β : ℝ} (h : |β - α| ≤ Real.pi) :
    InnerProductGeometry.angle (Complex.exp (α * Complex.I))
      (Complex.exp (β * Complex.I)) = |β - α| := by
  apply angle_eq_of_cos (abs_nonneg _) h
  rw [Real.cos_abs, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, div_one]
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub]
  ring

end AngleProperties

section TARCharacterization

variable {V W : Type*}

private theorem incidentAngleSet_finite [Finite V] (G : SimpleGraph V) (ν : V → ℂ) :
    (incidentAngleSet G ν).Finite := by
  refine Set.Finite.subset ((Set.finite_univ (α := V × V × V)).image
    (fun t : V × V × V ↦ incidentAngle ν t.1 t.2.1 t.2.2)) ?_
  rintro θ ⟨u, v, w, _, _, _, rfl⟩
  exact ⟨(u, v, w), Set.mem_univ _, rfl⟩

private theorem crossingAngleSet_finite [Finite V] (G : SimpleGraph V) (ν : V → ℂ) :
    (crossingAngleSet G ν).Finite := by
  refine Set.Finite.subset ((Set.finite_univ (α := (V × V) × (V × V))).image
    (fun t : (V × V) × (V × V) ↦ crossingAngle (ν t.1.1) (ν t.1.2) (ν t.2.1) (ν t.2.2))) ?_
  rintro θ ⟨u₁, v₁, u₂, v₂, _, _, _, _, rfl⟩
  exact ⟨((u₁, v₁), (u₂, v₂)), Set.mem_univ _, rfl⟩

private theorem incidentAngleSet_bddBelow (G : SimpleGraph V) (ν : V → ℂ) :
    BddBelow (incidentAngleSet G ν) :=
  ⟨0, by rintro θ ⟨u, v, w, _, _, _, rfl⟩; exact (incidentAngle_mem_Icc ν u v w).1⟩

private theorem crossingAngleSet_bddBelow (G : SimpleGraph V) (ν : V → ℂ) :
    BddBelow (crossingAngleSet G ν) :=
  ⟨0, by rintro θ ⟨u₁, v₁, u₂, v₂, _, _, _, _, rfl⟩; exact (crossingAngle_mem_Icc _ _ _ _).1⟩

/-- `angularResolution G ν` lies in `[0, π]`. -/
theorem angularResolution_mem_Icc (G : SimpleGraph V) (ν : V → ℂ) :
    angularResolution G ν ∈ Icc 0 Real.pi := by
  classical
  unfold angularResolution
  split_ifs with h
  · refine ⟨Real.sInf_nonneg fun θ hθ ↦ ?_, ?_⟩
    · rcases hθ with ⟨u, v, w, _, _, _, rfl⟩
      exact (incidentAngle_mem_Icc ν u v w).1
    · rcases h with ⟨θ, hθ⟩
      refine (csInf_le (incidentAngleSet_bddBelow G ν) hθ).trans ?_
      rcases hθ with ⟨u, v, w, _, _, _, rfl⟩
      exact (incidentAngle_mem_Icc ν u v w).2
  · exact ⟨Real.pi_pos.le, le_rfl⟩

/-- `crossingResolution G ν` lies in `[0, π]`. -/
theorem crossingResolution_mem_Icc (G : SimpleGraph V) (ν : V → ℂ) :
    crossingResolution G ν ∈ Icc 0 Real.pi := by
  classical
  unfold crossingResolution
  split_ifs with h
  · refine ⟨Real.sInf_nonneg fun θ hθ ↦ ?_, ?_⟩
    · rcases hθ with ⟨u₁, v₁, u₂, v₂, _, _, _, _, rfl⟩
      exact (crossingAngle_mem_Icc _ _ _ _).1
    · rcases h with ⟨θ, hθ⟩
      refine (csInf_le (crossingAngleSet_bddBelow G ν) hθ).trans ?_
      rcases hθ with ⟨u₁, v₁, u₂, v₂, _, _, _, _, rfl⟩
      linarith [(crossingAngle_mem_Icc (ν u₁) (ν v₁) (ν u₂) (ν v₂)).2, Real.pi_pos]
  · exact ⟨Real.pi_pos.le, le_rfl⟩

/-- `totalAngularResolution G ν` lies in `[0, π]`. -/
theorem totalAngularResolution_mem_Icc (G : SimpleGraph V) (ν : V → ℂ) :
    totalAngularResolution G ν ∈ Icc 0 Real.pi :=
  ⟨le_min (angularResolution_mem_Icc G ν).1 (crossingResolution_mem_Icc G ν).1,
    (min_le_left _ _).trans (angularResolution_mem_Icc G ν).2⟩

private theorem finite_csInf_mem {s : Set ℝ} (hf : s.Finite) (hne : s.Nonempty) :
    sInf s ∈ s := by
  classical
  have hne' : hf.toFinset.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, hf.mem_toFinset.mpr hx⟩
  have hmin : sInf s = hf.toFinset.min' hne' := by
    apply le_antisymm
    · exact csInf_le hf.bddBelow (hf.mem_toFinset.mp (Finset.min'_mem _ hne'))
    · exact le_csInf hne (fun x hx ↦ Finset.min'_le _ x (hf.mem_toFinset.mpr hx))
  rw [hmin]
  exact hf.mem_toFinset.mp (Finset.min'_mem _ hne')

/-- For a plane drawing, `crossingResolution` is `π` and `totalAngularResolution` equals
`angularResolution`. -/
theorem IsPlaneStraightLineDrawing.totalAngularResolution_eq_angularResolution
    {G : SimpleGraph V} {ν : V → ℂ} (hD : IsPlaneStraightLineDrawing G ν) :
    totalAngularResolution G ν = angularResolution G ν := by
  classical
  have hempty : ¬ (crossingAngleSet G ν).Nonempty := by
    rintro ⟨θ, u₁, v₁, u₂, v₂, h₁, h₂, hne, hcross, _⟩
    exact hD.not_edgesCross h₁ h₂ hne hcross
  unfold totalAngularResolution crossingResolution
  rw [ite_eq_right_iff.mpr (fun h ↦ (hempty h).elim)]
  exact min_eq_left (angularResolution_mem_Icc G ν).2

/-- Lower bound on every incident angle from `totalAngularResolution`. -/
theorem totalAngularResolution_le_incidentAngle {G : SimpleGraph V} {ν : V → ℂ}
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    totalAngularResolution G ν ≤ incidentAngle ν u v w := by
  classical
  have hmem : incidentAngle ν u v w ∈ incidentAngleSet G ν := ⟨u, v, w, huv, huw, hvw, rfl⟩
  have har : angularResolution G ν ≤ incidentAngle ν u v w := by
    unfold angularResolution
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨_, hmem⟩).elim)]
    exact csInf_le (incidentAngleSet_bddBelow G ν) hmem
  exact (min_le_left _ _).trans har

/-- Lower bound on every crossing angle from `totalAngularResolution`. -/
theorem totalAngularResolution_le_crossingAngle {G : SimpleGraph V} {ν : V → ℂ}
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hcross : EdgesCross ν u₁ v₁ u₂ v₂) :
    totalAngularResolution G ν ≤ crossingAngle (ν u₁) (ν v₁) (ν u₂) (ν v₂) := by
  classical
  have hmem : crossingAngle (ν u₁) (ν v₁) (ν u₂) (ν v₂) ∈ crossingAngleSet G ν :=
    ⟨u₁, v₁, u₂, v₂, h₁, h₂, hne, hcross, rfl⟩
  have hcr : crossingResolution G ν ≤ crossingAngle (ν u₁) (ν v₁) (ν u₂) (ν v₂) := by
    unfold crossingResolution
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨_, hmem⟩).elim)]
    exact csInf_le (crossingAngleSet_bddBelow G ν) hmem
  exact (min_le_right _ _).trans hcr

/-- Strict lower-bound characterization of `totalAngularResolution` on a finite graph for
`α < π`. -/
theorem lt_totalAngularResolution_iff [Finite V] {G : SimpleGraph V} {ν : V → ℂ} {α : ℝ}
    (hα : α < Real.pi) :
    α < totalAngularResolution G ν ↔
      (∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → v ≠ w → α < incidentAngle ν u v w) ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        EdgesCross ν u₁ v₁ u₂ v₂ → α < crossingAngle (ν u₁) (ν v₁) (ν u₂) (ν v₂)) := by
  classical
  constructor
  · intro h
    exact ⟨fun _ _ _ h1 h2 hne ↦ h.trans_le (totalAngularResolution_le_incidentAngle h1 h2 hne),
      fun _ _ _ _ h1 h2 hne hc ↦ h.trans_le (totalAngularResolution_le_crossingAngle h1 h2 hne hc)⟩
  · rintro ⟨har, hcr⟩
    refine lt_min ?_ ?_
    · unfold angularResolution
      split_ifs with hne
      · have hmem := finite_csInf_mem (incidentAngleSet_finite G ν) hne
        rcases hmem with ⟨u, v, w, h1, h2, hvw, heq⟩
        rw [heq]
        exact har h1 h2 hvw
      · exact hα
    · unfold crossingResolution
      split_ifs with hne
      · have hmem := finite_csInf_mem (crossingAngleSet_finite G ν) hne
        rcases hmem with ⟨u₁, v₁, u₂, v₂, h1, h2, hne', hc, heq⟩
        rw [heq]
        exact hcr h1 h2 hne' hc
      · exact hα

/-- Non-strict lower-bound characterization of `totalAngularResolution` for `α ≤ π`. -/
theorem le_totalAngularResolution_iff {G : SimpleGraph V} {ν : V → ℂ} {α : ℝ}
    (hα : α ≤ Real.pi) :
    α ≤ totalAngularResolution G ν ↔
      (∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → v ≠ w → α ≤ incidentAngle ν u v w) ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        EdgesCross ν u₁ v₁ u₂ v₂ → α ≤ crossingAngle (ν u₁) (ν v₁) (ν u₂) (ν v₂)) := by
  classical
  constructor
  · intro h
    exact ⟨fun _ _ _ h1 h2 hne ↦ h.trans (totalAngularResolution_le_incidentAngle h1 h2 hne),
      fun _ _ _ _ h1 h2 hne hc ↦ h.trans (totalAngularResolution_le_crossingAngle h1 h2 hne hc)⟩
  · rintro ⟨har, hcr⟩
    refine le_min ?_ ?_
    · unfold angularResolution
      split_ifs with hne
      · exact le_csInf hne (by rintro θ ⟨u, v, w, h1, h2, hvw, rfl⟩; exact har h1 h2 hvw)
      · exact hα
    · unfold crossingResolution
      split_ifs with hne
      · exact le_csInf hne (by
          rintro θ ⟨u₁, v₁, u₂, v₂, h1, h2, hne', hc, rfl⟩; exact hcr h1 h2 hne' hc)
      · exact hα

/-- Deleting edges cannot decrease `totalAngularResolution`. -/
theorem totalAngularResolution_mono {H G : SimpleGraph V} (hle : H ≤ G) (ν : V → ℂ) :
    totalAngularResolution G ν ≤ totalAngularResolution H ν := by
  rw [le_totalAngularResolution_iff (totalAngularResolution_mem_Icc G ν).2]
  exact ⟨fun _ _ _ h1 h2 hvw ↦ totalAngularResolution_le_incidentAngle (hle h1) (hle h2) hvw,
    fun _ _ _ _ h1 h2 hne hc ↦ totalAngularResolution_le_crossingAngle (hle h1) (hle h2) hne hc⟩

/-- Pulling back along an injection cannot decrease `totalAngularResolution`. -/
theorem totalAngularResolution_comap {G : SimpleGraph V} (ν : V → ℂ)
    {f : W → V} (hf : Injective f) :
    totalAngularResolution G ν ≤ totalAngularResolution (G.comap f) (ν ∘ f) := by
  rw [le_totalAngularResolution_iff (totalAngularResolution_mem_Icc G ν).2]
  refine ⟨fun u v w h1 h2 hvw ↦
      totalAngularResolution_le_incidentAngle h1 h2 (hf.ne hvw),
    fun u₁ v₁ u₂ v₂ h1 h2 hne hc ↦ ?_⟩
  have hne' : s(f u₁, f v₁) ≠ s(f u₂, f v₂) := fun heq ↦ hne <| by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hf h1, hf h2]
    · rw [hf h1, hf h2, Sym2.eq_swap]
  exact totalAngularResolution_le_crossingAngle h1 h2 hne' hc

/-- Graph isomorphisms preserve `totalAngularResolution`. -/
theorem totalAngularResolution_ofIso {H : SimpleGraph W}
    {G : SimpleGraph V} (e : H ≃g G) (ν : V → ℂ) :
    totalAngularResolution H (ν ∘ e) = totalAngularResolution G ν := by
  apply le_antisymm
  · have h1 := totalAngularResolution_comap (G := H) (ν ∘ e) e.symm.injective
    have hG : H.comap e.symm = G := by
      ext u v; simp [SimpleGraph.comap_adj, e.symm.map_rel_iff]
    have hν : (ν ∘ e) ∘ e.symm = ν := by ext x; simp
    rwa [hG, hν] at h1
  · have h1 := totalAngularResolution_comap (G := G) ν e.injective
    have hH : G.comap e = H := by
      ext u v; simp [SimpleGraph.comap_adj, e.map_rel_iff]
    rwa [hH] at h1

/-- Similarity transformations `z ↦ a * z + b` (`a ≠ 0`) preserve open segments. -/
private theorem image_openSegment_similarity (a b x y : ℂ) :
    (fun z ↦ a * z + b) '' openSegment ℝ x y = openSegment ℝ (a * x + b) (a * y + b) := by
  ext w
  simp only [Set.mem_image, openSegment_eq_image_lineMap, Set.mem_Ioo]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
    push_cast; ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨AffineMap.lineMap x y t, ⟨t, ht, rfl⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
    push_cast; ring

/-- Similarity transformations `z ↦ a * z + b` (`a ≠ 0`) preserve straight-line drawings. -/
theorem IsStraightLineDrawing.comp_similarity {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsStraightLineDrawing G (fun v ↦ a * ν v + b) := by
  have hinj : Injective (fun z : ℂ ↦ a * z + b) :=
    fun z₁ z₂ h ↦ mul_left_cancel₀ ha (add_right_cancel h)
  refine ⟨hinj.comp hD.1, fun u v huv w hw ↦ ?_⟩
  rw [← image_openSegment_similarity a b] at hw
  rcases hw with ⟨z, hz, hzw⟩
  exact hD.2 huv w (hinj hzw ▸ hz)

/-- Similarity transformations preserve `totalAngularResolution`. -/
theorem totalAngularResolution_comp_similarity {G : SimpleGraph V} (ν : V → ℂ)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    totalAngularResolution G (fun v ↦ a * ν v + b) = totalAngularResolution G ν := by
  have hinj : Injective (fun z : ℂ ↦ a * z + b) :=
    fun z₁ z₂ h ↦ mul_left_cancel₀ ha (add_right_cancel h)
  have hinc : incidentAngleSet G (fun v ↦ a * ν v + b) = incidentAngleSet G ν := by
    ext θ; simp only [incidentAngleSet, Set.mem_ofPred_eq]
    refine exists₃_congr fun u v w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
    simp only [incidentAngle]
    have h1 : (a * ν v + b) - (a * ν u + b) = a * (ν v - ν u) := by ring
    have h2 : (a * ν w + b) - (a * ν u + b) = a * (ν w - ν u) := by ring
    rw [h1, h2, angle_mul_left ha]
  have hcr : crossingAngleSet G (fun v ↦ a * ν v + b) = crossingAngleSet G ν := by
    ext θ; simp only [crossingAngleSet, Set.mem_ofPred_eq]
    refine exists₄_congr fun u₁ v₁ u₂ v₂ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
    have hcross : EdgesCross (fun v ↦ a * ν v + b) u₁ v₁ u₂ v₂ ↔ EdgesCross ν u₁ v₁ u₂ v₂ := by
      simp only [EdgesCross, ← image_openSegment_similarity a b, ← Set.image_inter hinj,
        Set.image_nonempty]
    have hang : crossingAngle (a * ν u₁ + b) (a * ν v₁ + b) (a * ν u₂ + b) (a * ν v₂ + b) =
        crossingAngle (ν u₁) (ν v₁) (ν u₂) (ν v₂) := by
      unfold crossingAngle
      have h1 : (a * ν v₁ + b) - (a * ν u₁ + b) = a * (ν v₁ - ν u₁) := by ring
      have h2 : (a * ν v₂ + b) - (a * ν u₂ + b) = a * (ν v₂ - ν u₂) := by ring
      rw [h1, h2, angle_mul_left ha]
    rw [hcross, hang]
  unfold totalAngularResolution angularResolution crossingResolution
  rw [hinc, hcr]

/-- Complex conjugation preserves open segments. -/
private theorem image_openSegment_conj (x y : ℂ) :
    (starRingEnd ℂ) '' openSegment ℝ x y = openSegment ℝ (starRingEnd ℂ x) (starRingEnd ℂ y) := by
  ext w
  simp only [Set.mem_image, openSegment_eq_image_lineMap, Set.mem_Ioo]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    simp only [AffineMap.lineMap_apply_module, Complex.real_smul, map_add, map_mul,
      Complex.conj_ofReal]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨AffineMap.lineMap x y t, ⟨t, ht, rfl⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module, Complex.real_smul, map_add, map_mul,
      Complex.conj_ofReal]

/-- Complex conjugation preserves straight-line drawings. -/
theorem IsStraightLineDrawing.comp_conj {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) : IsStraightLineDrawing G (fun v ↦ starRingEnd ℂ (ν v)) := by
  have hconj : Injective (starRingEnd ℂ) := star_injective
  refine ⟨hconj.comp hD.1, fun u v huv w hw ↦ ?_⟩
  rw [← image_openSegment_conj] at hw
  rcases hw with ⟨z, hz, hzw⟩
  exact hD.2 huv w (hconj hzw ▸ hz)

/-- Complex conjugation preserves `totalAngularResolution`. -/
theorem totalAngularResolution_comp_conj {G : SimpleGraph V} (ν : V → ℂ) :
    totalAngularResolution G (fun v ↦ starRingEnd ℂ (ν v)) = totalAngularResolution G ν := by
  have hconj : Injective (starRingEnd ℂ) := star_injective
  have hinc : incidentAngleSet G (fun v ↦ starRingEnd ℂ (ν v)) = incidentAngleSet G ν := by
    ext θ; simp only [incidentAngleSet, Set.mem_ofPred_eq]
    refine exists₃_congr fun u v w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
    simp only [incidentAngle, ← map_sub, angle_conj]
  have hcr : crossingAngleSet G (fun v ↦ starRingEnd ℂ (ν v)) = crossingAngleSet G ν := by
    ext θ; simp only [crossingAngleSet, Set.mem_ofPred_eq]
    refine exists₄_congr fun u₁ v₁ u₂ v₂ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
    have hcross : EdgesCross (fun v ↦ starRingEnd ℂ (ν v)) u₁ v₁ u₂ v₂ ↔
        EdgesCross ν u₁ v₁ u₂ v₂ := by
      simp only [EdgesCross, ← image_openSegment_conj,
        ← Set.image_inter hconj, Set.image_nonempty]
    have hang : crossingAngle (starRingEnd ℂ (ν u₁)) (starRingEnd ℂ (ν v₁))
        (starRingEnd ℂ (ν u₂)) (starRingEnd ℂ (ν v₂)) =
        crossingAngle (ν u₁) (ν v₁) (ν u₂) (ν v₂) := by
      unfold crossingAngle
      simp only [← map_sub, angle_conj]
    rw [hcross, hang]
  unfold totalAngularResolution angularResolution crossingResolution
  rw [hinc, hcr]

/-- Any injective placement on the unit circle is a straight-line drawing of every simple graph. -/
theorem isStraightLineDrawing_of_norm_eq_one (G : SimpleGraph V) {ν : V → ℂ}
    (hν : Injective ν) (hnorm : ∀ v, ‖ν v‖ = 1) : IsStraightLineDrawing G ν := by
  refine ⟨hν, fun u v huv w hw ↦ ?_⟩
  rcases hw with ⟨a, b, ha, hb, hab, hzw⟩
  have hne : ν u ≠ ν v := hν.ne huv.ne
  have hstrict : ‖a • ν u + b • ν v‖ < 1 := by
    have hsq : ‖a • ν u + b • ν v‖ ^ 2 < (a + b) ^ 2 := by
      have h1 : ‖a • ν u + b • ν v‖ ^ 2 =
          a ^ 2 * ‖ν u‖ ^ 2 + 2 * a * b * ⟪ν u, ν v⟫_ℝ + b ^ 2 * ‖ν v‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
          Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]; ring
      have hinner_lt : ⟪ν u, ν v⟫_ℝ < 1 := by
        have hle : ⟪ν u, ν v⟫_ℝ ≤ 1 := by
          have := real_inner_le_norm (ν u) (ν v)
          rwa [hnorm u, hnorm v, mul_one] at this
        refine lt_of_le_of_ne hle fun heq ↦ hne ?_
        have hdiff : ‖ν u - ν v‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hnorm u, hnorm v, heq]; norm_num
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
      have hab_pos : 0 < a * b := mul_pos ha hb
      rw [h1, hnorm u, hnorm v]
      nlinarith
    rw [hab, one_pow] at hsq
    nlinarith [norm_nonneg (a • ν u + b • ν v)]
  rw [hzw, hnorm w] at hstrict
  exact lt_irrefl 1 hstrict

/-- Every finite simple graph admits a straight-line drawing. -/
theorem exists_isStraightLineDrawing [Finite V] (G : SimpleGraph V) :
    ∃ ν : V → ℂ, IsStraightLineDrawing G ν := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  refine ⟨fun v ↦ Complex.exp
      (((2 * Real.pi * ((e v : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I),
    isStraightLineDrawing_of_norm_eq_one G ?_ (fun _ ↦ Complex.norm_exp_ofReal_mul_I _)⟩
  intro u v huv
  have hexp := Complex.exp_eq_exp_iff_exists_int.mp huv
  obtain ⟨k, hk⟩ := hexp
  have hreal : 2 * Real.pi * ((e u : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) =
      2 * Real.pi * ((e v : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) + k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at this
    linarith
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hkn : ((e u : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - ((e v : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = k := by
    have hmul : 2 * Real.pi * (((e u : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) -
        ((e v : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - k) = 0 := by
      calc 2 * Real.pi * (((e u : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) -
              ((e v : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - k)
          = 2 * Real.pi * ((e u : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) -
              (2 * Real.pi * ((e v : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) + k * (2 * Real.pi)) := by ring
        _ = 0 := sub_eq_zero.mpr hreal
    linarith [(mul_eq_zero.mp hmul).resolve_left hpi]
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlt1 : |((e u : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - ((e v : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)| < 1 := by
    rw [abs_lt]
    have hu : ((e u : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_lt (e u).2
    have hv : ((e v : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_lt (e v).2
    have hu0 : (0 : ℝ) ≤ (e u : ℕ) := Nat.cast_nonneg _
    have hv0 : (0 : ℝ) ≤ (e v : ℕ) := Nat.cast_nonneg _
    constructor <;> rw [← sub_div]
    · rw [lt_div_iff₀ hn1]; linarith
    · rw [div_lt_iff₀ hn1]; linarith
  rw [hkn] at hlt1
  have hk0 : k = 0 := by
    have h1 : (-1 : ℝ) < k ∧ (k : ℝ) < 1 := abs_lt.mp hlt1
    have h2 : (-1 : ℤ) < k := by exact_mod_cast h1.1
    have h3 : k < (1 : ℤ) := by exact_mod_cast h1.2
    omega
  rw [hk0, Int.cast_zero, sub_eq_zero, div_left_inj₀ hn1.ne'] at hkn
  exact e.injective (Fin.ext (Nat.cast_inj.mp hkn))

/-- On a finite graph, `α < graphTAR G` holds iff `G` admits a straight-line drawing with
`α < totalAngularResolution G ν` (for any `α < π`). -/
theorem lt_graphTAR_iff [Finite V] (G : SimpleGraph V) {α : ℝ} :
    α < graphTAR G ↔ HasTARGt G α := by
  have hne : { r : ℝ | ∃ ν : V → ℂ, IsStraightLineDrawing G ν ∧
      totalAngularResolution G ν = r }.Nonempty := by
    obtain ⟨ν, hν⟩ := exists_isStraightLineDrawing G
    exact ⟨_, ν, hν, rfl⟩
  have hbdd : BddAbove { r : ℝ | ∃ ν : V → ℂ, IsStraightLineDrawing G ν ∧
      totalAngularResolution G ν = r } := by
    refine ⟨Real.pi, ?_⟩
    rintro r ⟨ν, _, rfl⟩
    exact (totalAngularResolution_mem_Icc G ν).2
  rw [graphTAR, lt_csSup_iff hbdd hne]
  constructor
  · rintro ⟨r, ⟨ν, hD, rfl⟩, hr⟩; exact ⟨ν, hD, hr⟩
  · rintro ⟨ν, hD, hr⟩; exact ⟨_, ⟨ν, hD, rfl⟩, hr⟩

/-- If `G` admits a drawing with `TAR ≥ α`, then `α ≤ graphTAR G`. -/
theorem HasTARGe.le_graphTAR {G : SimpleGraph V} {α : ℝ} (h : HasTARGe G α) :
    α ≤ graphTAR G := by
  obtain ⟨ν, hD, hα⟩ := h
  have hbdd : BddAbove { r : ℝ | ∃ ν : V → ℂ, IsStraightLineDrawing G ν ∧
      totalAngularResolution G ν = r } :=
    ⟨Real.pi, by rintro r ⟨ν', _, rfl⟩; exact (totalAngularResolution_mem_Icc G ν').2⟩
  exact hα.trans (le_csSup hbdd ⟨ν, hD, rfl⟩)

/-- Graph isomorphisms preserve `HasTARGt`. -/
theorem HasTARGt.ofIso {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) {α : ℝ} (h : HasTARGt G α) : HasTARGt H α := by
  obtain ⟨ν, hD, hα⟩ := h
  exact ⟨ν ∘ e, hD.ofIso e, by rwa [totalAngularResolution_ofIso e ν]⟩

/-- Graph isomorphisms preserve `HasTARGe`. -/
theorem HasTARGe.ofIso {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) {α : ℝ} (h : HasTARGe G α) : HasTARGe H α := by
  obtain ⟨ν, hD, hα⟩ := h
  exact ⟨ν ∘ e, hD.ofIso e, by rwa [totalAngularResolution_ofIso e ν]⟩

/-- Graph isomorphisms preserve `graphTAR`. -/
theorem graphTAR_eq_ofIso {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) : graphTAR H = graphTAR G := by
  unfold graphTAR
  congr 1; ext r
  constructor
  · rintro ⟨ν, hD, rfl⟩
    exact ⟨ν ∘ e.symm, hD.ofIso e.symm, totalAngularResolution_ofIso e.symm ν⟩
  · rintro ⟨ν, hD, rfl⟩
    exact ⟨ν ∘ e, hD.ofIso e, totalAngularResolution_ofIso e ν⟩

end TARCharacterization

section GeometricLemmas

variable {V : Type*}

/-- Sum of the three interior angles of any triangle in `ℂ` with `a ≠ b` equals `π`. -/
theorem triangle_angle_sum {a b c : ℂ} (hab : a ≠ b) :
    InnerProductGeometry.angle (b - a) (c - a) +
      InnerProductGeometry.angle (c - b) (a - b) +
      InnerProductGeometry.angle (a - c) (b - c) = Real.pi := by
  have h1 : InnerProductGeometry.angle (b - a) (c - a) = EuclideanGeometry.angle b a c := rfl
  have h2 : InnerProductGeometry.angle (c - b) (a - b) = EuclideanGeometry.angle c b a := rfl
  have h3 : InnerProductGeometry.angle (a - c) (b - c) = EuclideanGeometry.angle a c b := rfl
  rw [h1, h2, h3]
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := a) (p₂ := b) c hab.symm
  linarith [EuclideanGeometry.angle_comm b a c, EuclideanGeometry.angle_comm c b a,
    EuclideanGeometry.angle_comm a c b]

/-- In any non-degenerate triangle, at least one angle is at most `π / 3`. -/
theorem exists_triangle_angle_le_pi_div_three {a b c : ℂ} (hab : a ≠ b) :
    InnerProductGeometry.angle (b - a) (c - a) ≤ Real.pi / 3 ∨
      InnerProductGeometry.angle (c - b) (a - b) ≤ Real.pi / 3 ∨
      InnerProductGeometry.angle (a - c) (b - c) ≤ Real.pi / 3 := by
  by_contra h
  push Not at h
  linarith [triangle_angle_sum hab (c := c)]

/-- Any straight-line drawing with `TAR > 60°` is triangle-free (`G.CliqueFree 3`). -/
theorem cliqueFree_three_of_pi_div_three_lt_tar {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν) :
    G.CliqueFree 3 := by
  classical
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := hs
  have h1 : Real.pi / 3 < InnerProductGeometry.angle (ν b - ν a) (ν c - ν a) :=
    ht.trans_le (totalAngularResolution_le_incidentAngle hab hac hbc.ne)
  have h2 : Real.pi / 3 < InnerProductGeometry.angle (ν c - ν b) (ν a - ν b) :=
    ht.trans_le (totalAngularResolution_le_incidentAngle hbc hab.symm hac.ne.symm)
  have h3 : Real.pi / 3 < InnerProductGeometry.angle (ν a - ν c) (ν b - ν c) :=
    ht.trans_le (totalAngularResolution_le_incidentAngle hac.symm hbc.symm hab.ne)
  have hsum := triangle_angle_sum (hD.1.ne hab.ne) (c := ν c)
  linarith

/-- In any straight-line drawing with `TAR ≥ 60°`, every triangle has all three angles equal to
`π / 3` and is equilateral (`‖ν b - ν a‖ = ‖ν c - ν a‖ = ‖ν c - ν b‖`). -/
theorem equilateral_of_pi_div_three_le_tar {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 ≤ totalAngularResolution G ν)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    InnerProductGeometry.angle (ν b - ν a) (ν c - ν a) = Real.pi / 3 ∧
      ‖ν b - ν a‖ = ‖ν c - ν a‖ ∧ ‖ν c - ν b‖ = ‖ν b - ν a‖ := by
  have h1 : Real.pi / 3 ≤ InnerProductGeometry.angle (ν b - ν a) (ν c - ν a) :=
    ht.trans (totalAngularResolution_le_incidentAngle hab hac hbc.ne)
  have h2 : Real.pi / 3 ≤ InnerProductGeometry.angle (ν c - ν b) (ν a - ν b) :=
    ht.trans (totalAngularResolution_le_incidentAngle hbc hab.symm hac.ne.symm)
  have h3 : Real.pi / 3 ≤ InnerProductGeometry.angle (ν a - ν c) (ν b - ν c) :=
    ht.trans (totalAngularResolution_le_incidentAngle hac.symm hbc.symm hab.ne)
  have hsum := triangle_angle_sum (hD.1.ne hab.ne) (c := ν c)
  have ha : InnerProductGeometry.angle (ν b - ν a) (ν c - ν a) = Real.pi / 3 := by linarith
  have hb : InnerProductGeometry.angle (ν c - ν b) (ν a - ν b) = Real.pi / 3 := by linarith
  have hc : InnerProductGeometry.angle (ν a - ν c) (ν b - ν c) = Real.pi / 3 := by linarith
  have hcos_a : ⟪ν b - ν a, ν c - ν a⟫_ℝ = (1 / 2 : ℝ) * (‖ν b - ν a‖ * ‖ν c - ν a‖) := by
    have := cos_angle_eq_div (ν b - ν a) (ν c - ν a)
    rw [ha, Real.cos_pi_div_three] at this
    have hnb : ‖ν b - ν a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hD.1.ne hab.ne.symm))
    have hnc : ‖ν c - ν a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hD.1.ne hac.ne.symm))
    field_simp [hnb, hnc] at this
    linarith
  have hcos_b : ⟪ν c - ν b, ν a - ν b⟫_ℝ = (1 / 2 : ℝ) * (‖ν c - ν b‖ * ‖ν a - ν b‖) := by
    have := cos_angle_eq_div (ν c - ν b) (ν a - ν b)
    rw [hb, Real.cos_pi_div_three] at this
    have hnc : ‖ν c - ν b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hD.1.ne hbc.ne.symm))
    have hna : ‖ν a - ν b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hD.1.ne hab.ne))
    field_simp [hnc, hna] at this
    linarith
  have hlaw_a : ‖ν c - ν b‖ ^ 2 =
      ‖ν b - ν a‖ ^ 2 + ‖ν c - ν a‖ ^ 2 - ‖ν b - ν a‖ * ‖ν c - ν a‖ := by
    have hsub : ν c - ν b = (ν c - ν a) - (ν b - ν a) := by ring
    rw [hsub, norm_sub_sq_real, real_inner_comm, hcos_a]; ring
  have hlaw_b : ‖ν c - ν a‖ ^ 2 =
      ‖ν c - ν b‖ ^ 2 + ‖ν b - ν a‖ ^ 2 - ‖ν c - ν b‖ * ‖ν b - ν a‖ := by
    have hsub : ν c - ν a = (ν c - ν b) - (ν a - ν b) := by ring
    rw [hsub, norm_sub_sq_real, hcos_b, norm_sub_rev (ν a) (ν b)]; ring
  have hnb : 0 < ‖ν b - ν a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hD.1.ne hab.ne.symm))
  have hnc : 0 < ‖ν c - ν a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hD.1.ne hac.ne.symm))
  have hnbc : 0 < ‖ν c - ν b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hD.1.ne hbc.ne.symm))
  have heq1 : ‖ν c - ν b‖ = ‖ν c - ν a‖ := by
    have hdiff : (‖ν c - ν b‖ - ‖ν c - ν a‖) *
        (2 * (‖ν c - ν b‖ + ‖ν c - ν a‖) - ‖ν b - ν a‖) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · linarith
    · exfalso
      have htri : ‖ν b - ν a‖ ≤ ‖ν c - ν b‖ + ‖ν c - ν a‖ := by
        calc ‖ν b - ν a‖ = ‖(ν c - ν a) - (ν c - ν b)‖ := by congr 1; ring
          _ ≤ ‖ν c - ν a‖ + ‖ν c - ν b‖ := norm_sub_le _ _
          _ = ‖ν c - ν b‖ + ‖ν c - ν a‖ := add_comm _ _
      linarith
  have heq2 : ‖ν b - ν a‖ = ‖ν c - ν a‖ := by
    rw [heq1] at hlaw_a
    have : ‖ν b - ν a‖ * (‖ν b - ν a‖ - ‖ν c - ν a‖) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  exact ⟨ha, heq2, by linarith⟩

/-- Auxiliary angle bound: if `x, y ∈ (-π, π]` and `0 ≤ y - x ≤ π`, then the angle between
nonzero `z, w` with `z.arg = x`, `w.arg = y` equals `y - x`. -/
theorem angle_eq_sub_arg_of_le_pi {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h0 : 0 ≤ w.arg - z.arg) (hpi : w.arg - z.arg ≤ Real.pi) :
    InnerProductGeometry.angle z w = w.arg - z.arg := by
  have hz' : z = ‖z‖ • Complex.exp (z.arg * Complex.I) := by
    rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  have hw' : w = ‖w‖ • Complex.exp (w.arg * Complex.I) := by
    rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  conv_lhs => rw [hz', hw']
  rw [angle_smul_left_of_pos (norm_pos_iff.mpr hz),
    angle_smul_right_of_pos (norm_pos_iff.mpr hw),
    angle_exp_I_of_abs_sub_le_pi (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]

/-- Auxiliary wrap-around angle bound: if `z, w ≠ 0` and `z.arg - w.arg ≥ π`, then
`angle z w = w.arg + 2 * π - z.arg`. -/
theorem angle_eq_wrap_arg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hge : Real.pi ≤ z.arg - w.arg) :
    InnerProductGeometry.angle z w = w.arg + 2 * Real.pi - z.arg := by
  have hz' : z = ‖z‖ • Complex.exp (z.arg * Complex.I) := by
    rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  have hw' : w = ‖w‖ • Complex.exp (((w.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.real_smul]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
      Complex.norm_mul_exp_arg_mul_I]
  have hnonneg : 0 ≤ (w.arg + 2 * Real.pi) - z.arg := by
    linarith [Complex.neg_pi_lt_arg w, Complex.arg_le_pi z]
  have hle : (w.arg + 2 * Real.pi) - z.arg ≤ Real.pi := by linarith
  conv_lhs => rw [hz', hw']
  rw [angle_smul_left_of_pos (norm_pos_iff.mpr hz),
    angle_smul_right_of_pos (norm_pos_iff.mpr hw),
    angle_exp_I_of_abs_sub_le_pi (by rwa [abs_of_nonneg hnonneg]), abs_of_nonneg hnonneg]

/-- General bound: for any two nonzero complex numbers `z, w`,
`angle z w ≤ y - x` whenever `x = z.arg`, `y = w.arg`, and `0 ≤ y - x`. -/
theorem angle_le_sub_arg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h0 : 0 ≤ w.arg - z.arg) :
    InnerProductGeometry.angle z w ≤ w.arg - z.arg := by
  rcases le_total (w.arg - z.arg) Real.pi with h | h
  · rw [angle_eq_sub_arg_of_le_pi hz hw h0 h]
  · exact (InnerProductGeometry.angle_le_pi z w).trans h

/-- General wrap-around bound: for any two nonzero complex numbers `z, w`,
`angle z w ≤ w.arg + 2 * π - z.arg`. -/
theorem angle_le_wrap_arg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    InnerProductGeometry.angle z w ≤ w.arg + 2 * Real.pi - z.arg := by
  rcases le_total Real.pi (z.arg - w.arg) with h | h
  · rw [angle_eq_wrap_arg hz hw h]
  · exact (InnerProductGeometry.angle_le_pi z w).trans (by linarith)

/-- Pigeonhole principle for planar rays: among `d ≥ 2` nonzero vectors `r : Fin d → ℂ`,
there exist two distinct indices `i ≠ j` with `angle (r i) (r j) ≤ 2 * π / d`. -/
theorem exists_angle_le_two_pi_div {d : ℕ} (hd : 2 ≤ d) (r : Fin d → ℂ)
    (hr : ∀ i, r i ≠ 0) :
    ∃ i j : Fin d, i ≠ j ∧ InnerProductGeometry.angle (r i) (r j) ≤ 2 * Real.pi / d := by
  classical
  let key : Fin d → ℝ ×ₗ Fin d := fun i ↦ toLex ((r i).arg, i)
  have hkey_inj : Injective key := fun i j h ↦ by
    have := congrArg (fun p : ℝ ×ₗ Fin d ↦ (ofLex p).2) h
    simpa [key] using this
  let S : Finset (ℝ ×ₗ Fin d) := Finset.univ.image key
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, Fintype.card_fin]
  let iso : Fin d ≃o S := S.orderIsoOfFin hScard
  have hiso_key : ∀ k : Fin d, key (ofLex (iso k).1).2 = (iso k).1 := fun k ↦ by
    rcases Finset.mem_image.mp (iso k).2 with ⟨i, _, hi⟩
    rw [← hi]
    rfl
  let f : Fin d → Fin d := fun k ↦ (ofLex (iso k).1).2
  have hf_inj : Injective f := fun k₁ k₂ heq ↦ iso.injective <| Subtype.ext <| by
    rw [← hiso_key k₁, ← hiso_key k₂]
    exact congrArg key heq
  have hf_mono : Monotone (fun k : Fin d ↦ (r (f k)).arg) := fun k₁ k₂ hle ↦ by
    have hlex : key (f k₁) ≤ key (f k₂) := by
      rw [hiso_key k₁, hiso_key k₂]
      exact iso.monotone hle
    rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  let val : ℕ → ℝ := fun m ↦
    if hm : m < d then (r (f ⟨m, hm⟩)).arg else 0
  let gap : Fin d → ℝ := fun k ↦
    if h : k.1 + 1 < d then
      (r (f ⟨k.1 + 1, h⟩)).arg - (r (f k)).arg
    else
      (r (f ⟨0, by omega⟩)).arg + 2 * Real.pi - (r (f k)).arg
  have hsum_gap : ∑ k : Fin d, gap k = 2 * Real.pi := by
    have hd1 : d - 1 < d := by omega
    have hsplit : ∑ k : Fin d, gap k =
        (∑ k ∈ Finset.univ.erase ⟨d - 1, hd1⟩, gap k) + gap ⟨d - 1, hd1⟩ := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    rw [hsplit]
    have hlast : gap ⟨d - 1, hd1⟩ = val 0 + 2 * Real.pi - val (d - 1) := by
      simp only [gap, val, show ¬(d - 1 + 1 < d) by omega, show 0 < d by omega, hd1,
        dite_false, dite_true]
    have htele : ∑ k ∈ Finset.univ.erase ⟨d - 1, hd1⟩, gap k = val (d - 1) - val 0 := by
      have hsub : ∑ k ∈ Finset.univ.erase ⟨d - 1, hd1⟩, gap k =
          ∑ m ∈ Finset.range (d - 1), (val (m + 1) - val m) := by
        refine Finset.sum_nbij' (fun k ↦ k.1)
          (fun m ↦ if hm : m < d then ⟨m, hm⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          have hne : k.1 ≠ d - 1 := fun h ↦ hk (Fin.ext h)
          have hlt : k.1 < d := k.2
          simp only [Finset.mem_range]; omega
        · intro m hm
          simp only [Finset.mem_range] at hm
          have hlt : m < d := by omega
          simp only [hlt, dite_true, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
            Fin.ext_iff]
          omega
        · intro k _
          simp only [k.2, dite_true, Fin.eta]
        · intro m hm
          simp only [Finset.mem_range] at hm
          have hlt : m < d := by omega
          simp only [hlt, dite_true]
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          have hne : k.1 ≠ d - 1 := fun h ↦ hk (Fin.ext h)
          have hlt : k.1 < d := k.2
          have hlt1 : k.1 + 1 < d := by omega
          simp only [gap, val, hlt, hlt1, dite_true]
      rw [hsub]
      have hgen : ∀ n, ∑ m ∈ Finset.range n, (val (m + 1) - val m) = val n - val 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      exact hgen (d - 1)
    rw [htele, hlast]; ring
  have hex : ∃ k : Fin d, gap k ≤ 2 * Real.pi / d := by
    by_contra hall
    push Not at hall
    have hgt : ∑ _k : Fin d, (2 * Real.pi / (d : ℝ)) < ∑ k : Fin d, gap k :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun k _ ↦ hall k)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0), hsum_gap] at hgt
    exact lt_irrefl _ hgt
  obtain ⟨k, hk⟩ := hex
  by_cases hlt : k.1 + 1 < d
  · refine ⟨f k, f ⟨k.1 + 1, hlt⟩, hf_inj.ne (by simp [Fin.ext_iff]), ?_⟩
    have hmono : 0 ≤ (r (f ⟨k.1 + 1, hlt⟩)).arg - (r (f k)).arg :=
      sub_nonneg.mpr (hf_mono (show k ≤ ⟨k.1 + 1, hlt⟩ by simp [Fin.le_def]))
    have hgap : gap k = (r (f ⟨k.1 + 1, hlt⟩)).arg - (r (f k)).arg := by
      simp [gap, hlt]
    exact (angle_le_sub_arg (hr _) (hr _) hmono).trans (hgap ▸ hk)
  · refine ⟨f k, f ⟨0, by omega⟩, hf_inj.ne (by simp [Fin.ext_iff]; omega), ?_⟩
    have hgap : gap k = (r (f ⟨0, by omega⟩)).arg + 2 * Real.pi - (r (f k)).arg := by
      simp [gap, hlt]
    exact (angle_le_wrap_arg (hr _) (hr _)).trans (hgap ▸ hk)

/-- Any vertex in a straight-line drawing with `TAR ≥ 60°` has degree at most `6`. -/
theorem degree_le_six_of_pi_div_three_le_tar [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ν : V → ℂ} (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 ≤ totalAngularResolution G ν)
    (u : V) : G.degree u ≤ 6 := by
  by_contra hgt
  push Not at hgt
  have h7 : 7 ≤ (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq h7
  let e : Fin 7 ≃ s := (Fintype.equivFinOfCardEq (by simp [hscard])).symm
  let r : Fin 7 → ℂ := fun i ↦ ν (e i).1 - ν u
  have hr : ∀ i, r i ≠ 0 := fun i ↦ sub_ne_zero.mpr <| hD.1.ne <|
    ((G.mem_neighborFinset u _).mp (hs (e i).2)).ne.symm
  obtain ⟨i, j, hij, hang⟩ := exists_angle_le_two_pi_div (by omega : 2 ≤ 7) r hr
  have hge : Real.pi / 3 ≤ InnerProductGeometry.angle (r i) (r j) :=
    ht.trans (totalAngularResolution_le_incidentAngle
      ((G.mem_neighborFinset u _).mp (hs (e i).2))
      ((G.mem_neighborFinset u _).mp (hs (e j).2))
      (fun h ↦ hij (e.injective (Subtype.ext h))))
  have : Real.pi / 3 ≤ 2 * Real.pi / (7 : ℕ) := hge.trans hang
  norm_num at this
  linarith [Real.pi_pos]

/-- If `TAR(D) > 0` on a straight-line drawing, any two crossing edges have linearly independent
direction vectors (nonzero 2D determinant), hence are not collinear. -/
theorem crossing_edges_not_collinear {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hcross : EdgesCross ν u₁ v₁ u₂ v₂) :
    (ν v₁ - ν u₁).re * (ν v₂ - ν u₂).im - (ν v₁ - ν u₁).im * (ν v₂ - ν u₂).re ≠ 0 := by
  have hca : 0 < crossingAngle (ν u₁) (ν v₁) (ν u₂) (ν v₂) :=
    ht.trans_le (totalAngularResolution_le_crossingAngle h₁ h₂ hne hcross)
  have ha0 : 0 < InnerProductGeometry.angle (ν v₁ - ν u₁) (ν v₂ - ν u₂) :=
    lt_of_lt_of_le hca (min_le_left _ _)
  have hapi : InnerProductGeometry.angle (ν v₁ - ν u₁) (ν v₂ - ν u₂) < Real.pi := by
    have := lt_of_lt_of_le hca (min_le_right _ _)
    linarith
  have hnz1 : ‖ν v₁ - ν u₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hD.1.ne h₁.ne.symm))
  have hnz2 : ‖ν v₂ - ν u₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hD.1.ne h₂.ne.symm))
  intro hdet
  have hsin_pos : 0 < Real.sin (InnerProductGeometry.angle (ν v₁ - ν u₁) (ν v₂ - ν u₂)) :=
    Real.sin_pos_of_pos_of_lt_pi ha0 hapi
  have hsin_sq : Real.sin (InnerProductGeometry.angle (ν v₁ - ν u₁) (ν v₂ - ν u₂)) ^ 2 = 0 := by
    rw [Real.sin_sq, cos_angle_eq_div]
    have hnorm : ‖ν v₁ - ν u₁‖ ^ 2 * ‖ν v₂ - ν u₂‖ ^ 2 =
        ⟪ν v₁ - ν u₁, ν v₂ - ν u₂⟫_ℝ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.inner, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      nlinarith
    rw [div_pow, mul_pow, ← hnorm,
      div_self (mul_ne_zero (pow_ne_zero 2 hnz1) (pow_ne_zero 2 hnz2)), sub_self]
  nlinarith

/-- Two crossing edges in a straight-line drawing with `TAR(D) > 0` intersect in a unique point. -/
theorem crossing_point_unique {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    {p q : ℂ} (hp₁ : p ∈ openSegment ℝ (ν u₁) (ν v₁)) (hp₂ : p ∈ openSegment ℝ (ν u₂) (ν v₂))
    (hq₁ : q ∈ openSegment ℝ (ν u₁) (ν v₁)) (hq₂ : q ∈ openSegment ℝ (ν u₂) (ν v₂)) :
    p = q := by
  have hdet := crossing_edges_not_collinear hD ht h₁ h₂ hne ⟨p, hp₁, hp₂⟩
  rw [openSegment_eq_image_lineMap] at hp₁ hp₂ hq₁ hq₂
  obtain ⟨s₁, _, rfl⟩ := hp₁
  obtain ⟨t₁, _, ht₁⟩ := hp₂
  obtain ⟨s₂, _, rfl⟩ := hq₁
  obtain ⟨t₂, _, ht₂⟩ := hq₂
  have hdiff : (s₂ - s₁) • (ν v₁ - ν u₁) = (t₂ - t₁) • (ν v₂ - ν u₂) := by
    have hp : AffineMap.lineMap (ν u₁) (ν v₁) s₁ = ν u₁ + s₁ • (ν v₁ - ν u₁) := by
      simp [AffineMap.lineMap_apply_module, Complex.real_smul]; ring
    have hq : AffineMap.lineMap (ν u₁) (ν v₁) s₂ = ν u₁ + s₂ • (ν v₁ - ν u₁) := by
      simp [AffineMap.lineMap_apply_module, Complex.real_smul]; ring
    have hp2 : AffineMap.lineMap (ν u₂) (ν v₂) t₁ = ν u₂ + t₁ • (ν v₂ - ν u₂) := by
      simp [AffineMap.lineMap_apply_module, Complex.real_smul]; ring
    have hq2 : AffineMap.lineMap (ν u₂) (ν v₂) t₂ = ν u₂ + t₂ • (ν v₂ - ν u₂) := by
      simp [AffineMap.lineMap_apply_module, Complex.real_smul]; ring
    have heq1 : ν u₁ + s₁ • (ν v₁ - ν u₁) = ν u₂ + t₁ • (ν v₂ - ν u₂) := by
      rw [← hp, ← hp2, ht₁]
    have heq2 : ν u₁ + s₂ • (ν v₁ - ν u₁) = ν u₂ + t₂ • (ν v₂ - ν u₂) := by
      rw [← hq, ← hq2, ht₂]
    calc (s₂ - s₁) • (ν v₁ - ν u₁)
        = (ν u₁ + s₂ • (ν v₁ - ν u₁)) - (ν u₁ + s₁ • (ν v₁ - ν u₁)) := by
            simp only [Complex.real_smul]; push_cast; ring
      _ = (ν u₂ + t₂ • (ν v₂ - ν u₂)) - (ν u₂ + t₁ • (ν v₂ - ν u₂)) := by rw [heq1, heq2]
      _ = (t₂ - t₁) • (ν v₂ - ν u₂) := by simp only [Complex.real_smul]; push_cast; ring
  have hre := congrArg Complex.re hdiff
  have him := congrArg Complex.im hdiff
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
  have hs0 : s₂ - s₁ = 0 := by
    have hmul : (s₂ - s₁) * ((ν v₁ - ν u₁).re * (ν v₂ - ν u₂).im -
        (ν v₁ - ν u₁).im * (ν v₂ - ν u₂).re) = 0 := by
      calc (s₂ - s₁) * ((ν v₁ - ν u₁).re * (ν v₂ - ν u₂).im -
              (ν v₁ - ν u₁).im * (ν v₂ - ν u₂).re)
          = ((s₂ - s₁) * (ν v₁ - ν u₁).re) * (ν v₂ - ν u₂).im -
              ((s₂ - s₁) * (ν v₁ - ν u₁).im) * (ν v₂ - ν u₂).re := by ring
        _ = ((t₂ - t₁) * (ν v₂ - ν u₂).re) * (ν v₂ - ν u₂).im -
              ((t₂ - t₁) * (ν v₂ - ν u₂).im) * (ν v₂ - ν u₂).re := by rw [hre, him]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  have hs : s₁ = s₂ := by linarith
  rw [hs]

/-- Two crossing edges in a straight-line drawing with `TAR(D) > 0` cannot share an endpoint. -/
theorem crossing_edges_disjoint_endpoints {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hcross : EdgesCross ν u₁ v₁ u₂ v₂) :
    u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
  have hnot_eq : ∀ {a b c d : V}, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      EdgesCross ν a b c d → a ≠ c := by
    intro a b c d hab hcd hne' hc hac
    subst hac
    have hdet' := crossing_edges_not_collinear hD ht hab hcd hne' hc
    rcases hc with ⟨z, hz1, hz2⟩
    rw [openSegment_eq_image_lineMap] at hz1 hz2
    obtain ⟨s, ⟨hs0, _⟩, rfl⟩ := hz1
    obtain ⟨t, ⟨ht0, _⟩, hteq⟩ := hz2
    have hlin : s • (ν b - ν a) = t • (ν d - ν a) := by
      have h1 : AffineMap.lineMap (ν a) (ν b) s = ν a + s • (ν b - ν a) := by
        simp [AffineMap.lineMap_apply_module, Complex.real_smul]; ring
      have h2 : AffineMap.lineMap (ν a) (ν d) t = ν a + t • (ν d - ν a) := by
        simp [AffineMap.lineMap_apply_module, Complex.real_smul]; ring
      rw [h1, h2] at hteq
      exact add_left_cancel hteq.symm
    have hre := congrArg Complex.re hlin
    have him := congrArg Complex.im hlin
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
    have : s * ((ν b - ν a).re * (ν d - ν a).im - (ν b - ν a).im * (ν d - ν a).re) = 0 := by
      calc s * ((ν b - ν a).re * (ν d - ν a).im - (ν b - ν a).im * (ν d - ν a).re)
          = (s * (ν b - ν a).re) * (ν d - ν a).im - (s * (ν b - ν a).im) * (ν d - ν a).re := by
              ring
        _ = (t * (ν d - ν a).re) * (ν d - ν a).im - (t * (ν d - ν a).im) * (ν d - ν a).re := by
              rw [hre, him]
        _ = 0 := by ring
    exact hdet' ((mul_eq_zero.mp this).resolve_left hs0.ne')
  refine ⟨hnot_eq h₁ h₂ hne hcross, ?_, ?_, ?_⟩
  · exact hnot_eq h₁ h₂.symm (by simpa [Sym2.eq_swap] using hne)
      (edgesCross_swap_right.mpr hcross)
  · exact hnot_eq h₁.symm h₂ (by simpa [Sym2.eq_swap] using hne)
      (edgesCross_swap_left.mpr hcross)
  · exact hnot_eq h₁.symm h₂.symm (by simpa [Sym2.eq_swap] using hne)
      (edgesCross_swap_left.mpr (edgesCross_swap_right.mpr hcross))

/-- If `TAR(D) > 60°`, no three distinct edges cross at a single point `p`. -/
theorem not_three_edges_cross_at_point {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {u₁ v₁ u₂ v₂ u₃ v₃ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃)
    (h12 : s(u₁, v₁) ≠ s(u₂, v₂)) (h13 : s(u₁, v₁) ≠ s(u₃, v₃)) (h23 : s(u₂, v₂) ≠ s(u₃, v₃))
    {p : ℂ} (hp₁ : p ∈ openSegment ℝ (ν u₁) (ν v₁)) (hp₂ : p ∈ openSegment ℝ (ν u₂) (ν v₂))
    (hp₃ : p ∈ openSegment ℝ (ν u₃) (ν v₃)) : False := by
  let d₁ : ℂ := ν v₁ - ν u₁
  let d₂ : ℂ := ν v₂ - ν u₂
  let d₃ : ℂ := ν v₃ - ν u₃
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr (hD.1.ne h₁.ne.symm)
  have hd₂ : d₂ ≠ 0 := sub_ne_zero.mpr (hD.1.ne h₂.ne.symm)
  have hd₃ : d₃ ≠ 0 := sub_ne_zero.mpr (hD.1.ne h₃.ne.symm)
  let r : Fin 6 → ℂ := fun i ↦ match i.1 with
    | 0 => d₁
    | 1 => -d₁
    | 2 => d₂
    | 3 => -d₂
    | 4 => d₃
    | _ => -d₃
  have hr : ∀ i : Fin 6, r i ≠ 0 := fun i ↦ by
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp [r, hd₁, hd₂, hd₃]
  obtain ⟨i, j, hij, hang⟩ := exists_angle_le_two_pi_div (by omega : 2 ≤ 6) r hr
  have hle_pi3 : InnerProductGeometry.angle (r i) (r j) ≤ Real.pi / 3 := by
    have : (2 * Real.pi / (6 : ℕ) : ℝ) = Real.pi / 3 := by norm_num; ring
    linarith
  have hc12 : Real.pi / 3 < crossingAngle (ν u₁) (ν v₁) (ν u₂) (ν v₂) :=
    ht.trans_le (totalAngularResolution_le_crossingAngle h₁ h₂ h12 ⟨p, hp₁, hp₂⟩)
  have hc13 : Real.pi / 3 < crossingAngle (ν u₁) (ν v₁) (ν u₃) (ν v₃) :=
    ht.trans_le (totalAngularResolution_le_crossingAngle h₁ h₃ h13 ⟨p, hp₁, hp₃⟩)
  have hc23 : Real.pi / 3 < crossingAngle (ν u₂) (ν v₂) (ν u₃) (ν v₃) :=
    ht.trans_le (totalAngularResolution_le_crossingAngle h₂ h₃ h23 ⟨p, hp₂, hp₃⟩)
  have hpi : Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
  have hneg : ∀ x : ℂ, x ≠ 0 → InnerProductGeometry.angle x (-x) = Real.pi := fun x hx ↦ by
    rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self hx, sub_zero]
  have hneg' : ∀ x : ℂ, x ≠ 0 → InnerProductGeometry.angle (-x) x = Real.pi := fun x hx ↦ by
    rw [InnerProductGeometry.angle_comm, hneg x hx]
  have hca_le : ∀ x y : ℂ,
      min (InnerProductGeometry.angle x y) (Real.pi - InnerProductGeometry.angle x y) ≤
        InnerProductGeometry.angle x y ∧
      min (InnerProductGeometry.angle x y) (Real.pi - InnerProductGeometry.angle x y) ≤
        InnerProductGeometry.angle x (-y) ∧
      min (InnerProductGeometry.angle x y) (Real.pi - InnerProductGeometry.angle x y) ≤
        InnerProductGeometry.angle (-x) y ∧
      min (InnerProductGeometry.angle x y) (Real.pi - InnerProductGeometry.angle x y) ≤
        InnerProductGeometry.angle (-x) (-y) := fun x y ↦ by
    rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_left,
      InnerProductGeometry.angle_neg_neg]
    exact ⟨min_le_left _ _, min_le_right _ _, min_le_right _ _, min_le_left _ _⟩
  unfold crossingAngle at hc12 hc13 hc23
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have hij' : i ≠ j := fun h ↦ hij (Fin.ext h)
  interval_cases i <;> interval_cases j <;> simp only [r] at hle_pi3
  all_goals
    first
    | exact absurd rfl hij'
    | linarith [hneg d₁ hd₁, hneg' d₁ hd₁, hneg d₂ hd₂, hneg' d₂ hd₂, hneg d₃ hd₃, hneg' d₃ hd₃]
    | linarith [(hca_le d₁ d₂).1, (hca_le d₁ d₂).2.1, (hca_le d₁ d₂).2.2.1, (hca_le d₁ d₂).2.2.2,
        InnerProductGeometry.angle_comm d₂ d₁, InnerProductGeometry.angle_comm (-d₂) d₁,
        InnerProductGeometry.angle_comm d₂ (-d₁), InnerProductGeometry.angle_comm (-d₂) (-d₁)]
    | linarith [(hca_le d₁ d₃).1, (hca_le d₁ d₃).2.1, (hca_le d₁ d₃).2.2.1, (hca_le d₁ d₃).2.2.2,
        InnerProductGeometry.angle_comm d₃ d₁, InnerProductGeometry.angle_comm (-d₃) d₁,
        InnerProductGeometry.angle_comm d₃ (-d₁), InnerProductGeometry.angle_comm (-d₃) (-d₁)]
    | linarith [(hca_le d₂ d₃).1, (hca_le d₂ d₃).2.1, (hca_le d₂ d₃).2.2.1, (hca_le d₂ d₃).2.2.2,
        InnerProductGeometry.angle_comm d₃ d₂, InnerProductGeometry.angle_comm (-d₃) d₂,
        InnerProductGeometry.angle_comm d₃ (-d₂), InnerProductGeometry.angle_comm (-d₃) (-d₂)]

end GeometricLemmas

end Papers.arxiv_1908_06504

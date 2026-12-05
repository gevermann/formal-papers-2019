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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Papers.arxiv_1908_06504.Defs

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Planarization of Straight-Line Drawings with `TAR > 60°`

Formalizes the planarization `P(D)` of a straight-line drawing `D = (G, ν)` with total angular
resolution `TAR(D) > 60°` (Section 2 of `arXiv:1908.06504`): replacing every crossing point by a
new vertex of degree `4` that splits each of the two crossing edges into two subsegments.

## Main definitions

- `CrossingPoints`, `crossingCount`: the set and count of crossing points of `(G, ν)`.
- `PlanarizedVert`, `planarizedPos`, `planarizedGraph`: the planarized vertex type, placement,
  and simple graph `P(D)`.
- `straightLineDrawingSet`: the trace in `ℂ` of a straight-line drawing.

## Main results

- `planarized_isPlaneStraightLineDrawing`: `P(D)` is a plane straight-line drawing.
- `planarized_card_verts`: `|V(P(D))| = |V(G)| + cr(D)`.
- `planarized_card_edges`: `|E(P(D))| = |E(G)| + 2 * cr(D)`.
- `planarized_connected`: connectedness is preserved by planarization.
- `planarized_tar_ge`: `TAR(P(D)) ≥ TAR(D)`.
- `planarized_crossing_degree_four`: every crossing vertex in `P(D)` has degree `4` with two
  collinear opposite neighbor pairs.
- `planarized_drawingSet_eq`: `P(D)` and `D` have the exact same trace in `ℂ`.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open scoped Real unitInterval

section SegmentHelpers

/-- `Path.segment x y` has range equal to `segment ℝ x y`. -/
theorem range_path_segment (x y : ℂ) :
    range (_root_.Path.segment x y) = segment ℝ x y := by
  ext z
  simp only [mem_range, segment_eq_image_lineMap, mem_image, mem_Icc, _root_.Path.segment]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(t : ℝ), t.2, by simp [AffineMap.lineMap_apply_module, Complex.real_smul]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, by simp [AffineMap.lineMap_apply_module, Complex.real_smul]⟩

/-- Closed subsegment along `AffineMap.lineMap x y` for `s ≤ t`. -/
theorem segment_lineMap_eq {x y : ℂ} {s t : ℝ} (hst : s ≤ t) :
    segment ℝ (AffineMap.lineMap x y s) (AffineMap.lineMap x y t) =
      AffineMap.lineMap x y '' Icc s t := by
  ext z
  simp only [segment_eq_image_lineMap, mem_image, mem_Icc]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨(1 - u) * s + u * t, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
    push_cast; ring
  · rintro ⟨r, ⟨hrs, hrt⟩, rfl⟩
    rcases eq_or_lt_of_le hst with rfl | hlt
    · have hr : r = s := le_antisymm hrt hrs
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [hr]
    · have hpos : 0 < t - s := sub_pos.mpr hlt
      refine ⟨(r - s) / (t - s),
        ⟨div_nonneg (sub_nonneg.mpr hrs) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_right hrt s)⟩, ?_⟩
      simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
      have hne : (t : ℂ) - (s : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne hlt.ne')
      push_cast
      field_simp [hne]
      ring

/-- Open subsegment along `AffineMap.lineMap x y` for `s < t`. -/
theorem openSegment_lineMap_eq {x y : ℂ} {s t : ℝ} (hst : s < t) :
    openSegment ℝ (AffineMap.lineMap x y s) (AffineMap.lineMap x y t) =
      AffineMap.lineMap x y '' Ioo s t := by
  ext z
  simp only [openSegment_eq_image_lineMap, mem_image, mem_Ioo]
  have hpos : 0 < t - s := sub_pos.mpr hst
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨(1 - u) * s + u * t, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
    push_cast; ring
  · rintro ⟨r, ⟨hrs, hrt⟩, rfl⟩
    refine ⟨(r - s) / (t - s),
      ⟨div_pos (sub_pos.mpr hrs) hpos,
        (div_lt_one hpos).mpr (sub_lt_sub_right hrt s)⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
    have hne : (t : ℂ) - (s : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne hst.ne')
    push_cast
    field_simp [hne]
    ring

/-- The symmetric form of `openSegment_lineMap_eq` for `s ≠ t`. -/
theorem openSegment_lineMap_eq_min_max {x y : ℂ} {s t : ℝ} (hst : s ≠ t) :
    openSegment ℝ (AffineMap.lineMap x y s) (AffineMap.lineMap x y t) =
      AffineMap.lineMap x y '' Ioo (min s t) (max s t) := by
  rcases lt_or_gt_of_ne hst with h | h
  · rw [min_eq_left h.le, max_eq_right h.le, openSegment_lineMap_eq h]
  · rw [openSegment_symm, min_eq_right h.le, max_eq_left h.le, openSegment_lineMap_eq h]

/-- If `a, b ∈ segment ℝ x y` and `a ≠ b`, then `openSegment ℝ a b ⊆ openSegment ℝ x y`. -/
theorem openSegment_subset_openSegment_of_mem_segment {x y a b : ℂ}
    (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y) (hab : a ≠ b) :
    openSegment ℝ a b ⊆ openSegment ℝ x y := by
  rw [segment_eq_image_lineMap] at ha hb
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  have hst : s ≠ t := fun h ↦ hab (by rw [h])
  rw [openSegment_lineMap_eq_min_max hst, openSegment_eq_image_lineMap]
  intro z hz
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨r, ⟨lt_of_le_of_lt (le_min hs.1 ht.1) hr.1,
    lt_of_lt_of_le hr.2 (max_le hs.2 ht.2)⟩, rfl⟩

/-- If `a, b ∈ segment ℝ x y`, then `segment ℝ a b ⊆ segment ℝ x y`. -/
theorem segment_subset_segment_of_mem {x y a b : ℂ}
    (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y) :
    segment ℝ a b ⊆ segment ℝ x y :=
  (convex_segment x y).segment_subset ha hb

/-- Injectivity of `AffineMap.lineMap x y` when `x ≠ y`. -/
theorem lineMap_injective_of_ne {x y : ℂ} (hxy : x ≠ y) :
    Injective (AffineMap.lineMap x y : ℝ → ℂ) := by
  intro s t h
  have h1 : (s - t) • (y - x) = 0 := by
    have hs : AffineMap.lineMap x y s = x + s • (y - x) := by
      simp [AffineMap.lineMap_apply_module, Complex.real_smul]; ring
    have ht : AffineMap.lineMap x y t = x + t • (y - x) := by
      simp [AffineMap.lineMap_apply_module, Complex.real_smul]; ring
    rw [hs, ht] at h
    have := add_left_cancel h
    calc (s - t) • (y - x) = s • (y - x) - t • (y - x) := by
            simp only [Complex.real_smul]; push_cast; ring
      _ = 0 := sub_eq_zero.mpr this
  rcases smul_eq_zero.mp h1 with h0 | h0
  · linarith
  · exact (sub_ne_zero.mpr hxy.symm h0).elim

/-- In a straight-line drawing with `TAR > 0`, two distinct edges intersect in at most one point
of their closed segments. -/
theorem segment_inter_subsingleton_of_ne {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    {p q : ℂ} (hp₁ : p ∈ segment ℝ (ν u₁) (ν v₁)) (hp₂ : p ∈ segment ℝ (ν u₂) (ν v₂))
    (hq₁ : q ∈ segment ℝ (ν u₁) (ν v₁)) (hq₂ : q ∈ segment ℝ (ν u₂) (ν v₂)) :
    p = q := by
  by_contra hpq
  have hsub1 := openSegment_subset_openSegment_of_mem_segment hp₁ hq₁ hpq
  have hsub2 := openSegment_subset_openSegment_of_mem_segment hp₂ hq₂ hpq
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ openSegment ℝ p q :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hcross : EdgesCross ν u₁ v₁ u₂ v₂ := ⟨_, hsub1 hmid, hsub2 hmid⟩
  have hdet := crossing_edges_not_collinear hD ht h₁ h₂ hne hcross
  rw [segment_eq_image_lineMap] at hp₁ hp₂ hq₁ hq₂
  obtain ⟨s₁, _, rfl⟩ := hp₁
  obtain ⟨t₁, _, ht₁⟩ := hp₂
  obtain ⟨s₂, _, rfl⟩ := hq₁
  obtain ⟨t₂, _, ht₂⟩ := hq₂
  have hdiff : (s₂ - s₁) • (ν v₁ - ν u₁) = (t₂ - t₁) • (ν v₂ - ν u₂) := by
    have hlm : ∀ (a b : ℂ) (r : ℝ), AffineMap.lineMap a b r = a + r • (b - a) := fun a b r ↦ by
      simp [AffineMap.lineMap_apply_module, Complex.real_smul]; ring
    have heq1 : ν u₁ + s₁ • (ν v₁ - ν u₁) = ν u₂ + t₁ • (ν v₂ - ν u₂) := by
      rw [← hlm, ← hlm, ht₁]
    have heq2 : ν u₁ + s₂ • (ν v₁ - ν u₁) = ν u₂ + t₂ • (ν v₂ - ν u₂) := by
      rw [← hlm, ← hlm, ht₂]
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
  exact hpq (by rw [show s₁ = s₂ by linarith])

end SegmentHelpers

section PlanarizationDefs

variable {V : Type*}

/-- The trace of a straight-line drawing `(G, ν)` in `ℂ`: the union of all vertex points and all
closed edge segments. -/
noncomputable def straightLineDrawingSet (G : SimpleGraph V) (ν : V → ℂ) : Set ℂ :=
  range ν ∪ ⋃ (u : V) (v : V) (_ : G.Adj u v), segment ℝ (ν u) (ν v)

/-- The set of crossing points of a straight-line drawing `(G, ν)`: points lying in the
intersection of the open segments of two distinct edges. -/
@[expose] def CrossingPoints (G : SimpleGraph V) (ν : V → ℂ) : Set ℂ :=
  { p : ℂ | ∃ u₁ v₁ u₂ v₂ : V,
      G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
      p ∈ openSegment ℝ (ν u₁) (ν v₁) ∧ p ∈ openSegment ℝ (ν u₂) (ν v₂) }

/-- Membership characterization of `CrossingPoints`. -/
theorem mem_crossingPoints_iff {G : SimpleGraph V} {ν : V → ℂ} {p : ℂ} :
    p ∈ CrossingPoints G ν ↔ ∃ u₁ v₁ u₂ v₂ : V,
      G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
      p ∈ openSegment ℝ (ν u₁) (ν v₁) ∧ p ∈ openSegment ℝ (ν u₂) (ν v₂) := Iff.rfl

/-- The number of crossing points `cr(D)` of a straight-line drawing `(G, ν)`. -/
noncomputable def crossingCount (G : SimpleGraph V) (ν : V → ℂ) : ℕ :=
  (CrossingPoints G ν).ncard

/-- The vertex type of the planarization `P(D)`: original vertices plus crossing points. -/
abbrev PlanarizedVert (G : SimpleGraph V) (ν : V → ℂ) : Type _ :=
  V ⊕ ↥(CrossingPoints G ν)

/-- Vertex coordinates in the planarization `P(D)`. -/
@[expose] def planarizedPos (G : SimpleGraph V) (ν : V → ℂ) : PlanarizedVert G ν → ℂ :=
  Sum.elim ν Subtype.val

/-- The planarized graph `P(D)`: two distinct vertices of `P(D)` are adjacent iff they both lie on
the closed segment of some edge of `G` and no vertex of `P(D)` lies strictly between them. -/
@[expose] def planarizedGraph (G : SimpleGraph V) (ν : V → ℂ) :
    SimpleGraph (PlanarizedVert G ν) where
  Adj a b :=
    a ≠ b ∧
    (∃ u v : V, G.Adj u v ∧
      planarizedPos G ν a ∈ segment ℝ (ν u) (ν v) ∧
      planarizedPos G ν b ∈ segment ℝ (ν u) (ν v)) ∧
    ∀ c : PlanarizedVert G ν,
      planarizedPos G ν c ∉ openSegment ℝ (planarizedPos G ν a) (planarizedPos G ν b)
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_, ?_⟩
    · rcases h.2.1 with ⟨u, v, huv, ha, hb⟩
      exact ⟨u, v, huv, hb, ha⟩
    · intro c hc
      rw [openSegment_symm] at hc
      exact h.2.2 c hc⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

end PlanarizationDefs

section PlanarizationProperties

variable {V : Type*}

/-- On a finite straight-line drawing with `TAR > 0`, `CrossingPoints G ν` is finite. -/
theorem crossingPoints_finite [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν) :
    (CrossingPoints G ν).Finite := by
  classical
  let P : Set ((V × V) × (V × V)) :=
    { t | G.Adj t.1.1 t.1.2 ∧ G.Adj t.2.1 t.2.2 ∧
      s(t.1.1, t.1.2) ≠ s(t.2.1, t.2.2) ∧ EdgesCross ν t.1.1 t.1.2 t.2.1 t.2.2 }
  let f : ((V × V) × (V × V)) → ℂ := fun t ↦
    if h : EdgesCross ν t.1.1 t.1.2 t.2.1 t.2.2 then h.choose else 0
  refine Set.Finite.subset ((Set.toFinite P).image f) ?_
  rintro p ⟨u₁, v₁, u₂, v₂, h₁, h₂, hne, hp₁, hp₂⟩
  have hc : EdgesCross ν u₁ v₁ u₂ v₂ := ⟨p, hp₁, hp₂⟩
  refine ⟨((u₁, v₁), (u₂, v₂)), ⟨h₁, h₂, hne, hc⟩, ?_⟩
  simp only [f, hc, dite_true]
  exact crossing_point_unique hD ht h₁ h₂ hne hc.choose_spec.1 hc.choose_spec.2 hp₁ hp₂

/-- Vertex positions in `P(D)` are injective. -/
theorem planarizedPos_injective {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) : Injective (planarizedPos G ν) := by
  intro a b hab
  cases a with
  | inl u =>
    cases b with
    | inl v => exact congrArg Sum.inl (hD.1 hab)
    | inr p =>
      exfalso
      rcases p.2 with ⟨u₁, v₁, _, _, h₁, _, _, hp₁, _⟩
      have hab' : ν u = p.1 := hab
      exact hD.2 h₁ u (hab' ▸ hp₁)
  | inr p =>
    cases b with
    | inl v =>
      exfalso
      rcases p.2 with ⟨u₁, v₁, _, _, h₁, _, _, hp₁, _⟩
      have hab' : ν v = p.1 := hab.symm
      exact hD.2 h₁ v (hab' ▸ hp₁)
    | inr q => exact congrArg Sum.inr (Subtype.ext hab)

/-- `PlanarizedVert G ν` is finite whenever `V` is finite and `TAR > 0`. -/
theorem planarizedVert_finite [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν) :
    Finite (PlanarizedVert G ν) := by
  have : Finite ↥(CrossingPoints G ν) := (crossingPoints_finite hD ht).to_subtype
  infer_instance

/-- Vertex count of `P(D)`: `|V(P(D))| = |V(G)| + cr(D)`. -/
theorem planarized_card_verts [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν) :
    Nat.card (PlanarizedVert G ν) = Nat.card V + crossingCount G ν := by
  have hfin := crossingPoints_finite hD ht
  have : Fintype V := Fintype.ofFinite V
  have : Finite ↥(CrossingPoints G ν) := hfin.to_subtype
  have : Fintype ↥(CrossingPoints G ν) := Fintype.ofFinite _
  rw [Nat.card_sum, crossingCount, Set.ncard_eq_toFinset_card _ hfin,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Set.Finite.card_toFinset]

/-- The planarization `P(D)` of any straight-line drawing is a plane straight-line drawing. -/
theorem planarized_isPlaneStraightLineDrawing {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) :
    IsPlaneStraightLineDrawing (planarizedGraph G ν) (planarizedPos G ν) := by
  rw [isPlaneStraightLineDrawing_iff]
  refine ⟨⟨planarizedPos_injective hD, fun _ _ h c ↦ h.2.2 c⟩, ?_⟩
  intro a₁ b₁ a₂ b₂ h₁ h₂ hne ⟨p, hp₁, hp₂⟩
  rcases h₁.2.1 with ⟨u₁, v₁, huv₁, ha₁, hb₁⟩
  rcases h₂.2.1 with ⟨u₂, v₂, huv₂, ha₂, hb₂⟩
  have hpos_ne₁ : planarizedPos G ν a₁ ≠ planarizedPos G ν b₁ :=
    (planarizedPos_injective hD).ne h₁.1
  have hpos_ne₂ : planarizedPos G ν a₂ ≠ planarizedPos G ν b₂ :=
    (planarizedPos_injective hD).ne h₂.1
  have hp_e₁ : p ∈ openSegment ℝ (ν u₁) (ν v₁) :=
    openSegment_subset_openSegment_of_mem_segment ha₁ hb₁ hpos_ne₁ hp₁
  have hp_e₂ : p ∈ openSegment ℝ (ν u₂) (ν v₂) :=
    openSegment_subset_openSegment_of_mem_segment ha₂ hb₂ hpos_ne₂ hp₂
  by_cases he : s(u₁, v₁) = s(u₂, v₂)
  · -- Same parent edge: two overlapping open subsegments with no vertices inside must coincide.
    have hseg_eq : segment ℝ (ν u₂) (ν v₂) = segment ℝ (ν u₁) (ν v₁) := by
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact segment_symm ℝ _ _
    rw [hseg_eq] at ha₂ hb₂
    rw [segment_eq_image_lineMap] at ha₁ hb₁ ha₂ hb₂
    obtain ⟨sa₁, _, hsa₁⟩ := ha₁
    obtain ⟨sb₁, _, hsb₁⟩ := hb₁
    obtain ⟨sa₂, _, hsa₂⟩ := ha₂
    obtain ⟨sb₂, _, hsb₂⟩ := hb₂
    have hne_uv : ν u₁ ≠ ν v₁ := hD.1.ne huv₁.ne
    have hlin_inj := lineMap_injective_of_ne hne_uv
    have hsa_ne : sa₁ ≠ sb₁ := fun h ↦ hpos_ne₁ (by rw [← hsa₁, ← hsb₁, h])
    have hsb_ne : sa₂ ≠ sb₂ := fun h ↦ hpos_ne₂ (by rw [← hsa₂, ← hsb₂, h])
    rw [← hsa₁, ← hsb₁, openSegment_lineMap_eq_min_max hsa_ne] at hp₁
    rw [← hsa₂, ← hsb₂, openSegment_lineMap_eq_min_max hsb_ne] at hp₂
    obtain ⟨r₁, hr₁, hr₁_eq⟩ := hp₁
    obtain ⟨r₂, hr₂, hr₂_eq⟩ := hp₂
    have hr_eq : r₁ = r₂ := hlin_inj (hr₁_eq.trans hr₂_eq.symm)
    subst hr_eq
    have hnot_in₁ : ∀ c, c = a₂ ∨ c = b₂ →
        planarizedPos G ν c ∉ openSegment ℝ (planarizedPos G ν a₁) (planarizedPos G ν b₁) :=
      fun c _ ↦ h₁.2.2 c
    have hnot_in₂ : ∀ c, c = a₁ ∨ c = b₁ →
        planarizedPos G ν c ∉ openSegment ℝ (planarizedPos G ν a₂) (planarizedPos G ν b₂) :=
      fun c _ ↦ h₂.2.2 c
    have hmin_ge : min sa₁ sb₁ ≤ min sa₂ sb₂ → min sa₂ sb₂ = min sa₁ sb₁ := fun hle ↦ by
      by_contra hne_m
      have hlt : min sa₁ sb₁ < min sa₂ sb₂ := lt_of_le_of_ne hle (Ne.symm hne_m)
      have hmem_Ioo : min sa₂ sb₂ ∈ Ioo (min sa₁ sb₁) (max sa₁ sb₁) :=
        ⟨hlt, lt_trans hr₂.1 hr₁.2⟩
      rcases min_choice sa₂ sb₂ with hm | hm
      · refine hnot_in₁ a₂ (Or.inl rfl) ?_
        rw [← hsa₁, ← hsb₁, openSegment_lineMap_eq_min_max hsa_ne]
        exact ⟨min sa₂ sb₂, hmem_Ioo, by rw [hm, hsa₂]⟩
      · refine hnot_in₁ b₂ (Or.inr rfl) ?_
        rw [← hsa₁, ← hsb₁, openSegment_lineMap_eq_min_max hsa_ne]
        exact ⟨min sa₂ sb₂, hmem_Ioo, by rw [hm, hsb₂]⟩
    have hmin_eq : min sa₁ sb₁ = min sa₂ sb₂ := by
      rcases le_total (min sa₁ sb₁) (min sa₂ sb₂) with hle | hle
      · exact (hmin_ge hle).symm
      · by_contra hne_m
        have hlt : min sa₂ sb₂ < min sa₁ sb₁ := lt_of_le_of_ne hle (Ne.symm hne_m)
        have hmem_Ioo : min sa₁ sb₁ ∈ Ioo (min sa₂ sb₂) (max sa₂ sb₂) :=
          ⟨hlt, lt_trans hr₁.1 hr₂.2⟩
        rcases min_choice sa₁ sb₁ with hm | hm
        · refine hnot_in₂ a₁ (Or.inl rfl) ?_
          rw [← hsa₂, ← hsb₂, openSegment_lineMap_eq_min_max hsb_ne]
          exact ⟨min sa₁ sb₁, hmem_Ioo, by rw [hm, hsa₁]⟩
        · refine hnot_in₂ b₁ (Or.inr rfl) ?_
          rw [← hsa₂, ← hsb₂, openSegment_lineMap_eq_min_max hsb_ne]
          exact ⟨min sa₁ sb₁, hmem_Ioo, by rw [hm, hsb₁]⟩
    have hmax_eq : max sa₁ sb₁ = max sa₂ sb₂ := by
      rcases le_total (max sa₁ sb₁) (max sa₂ sb₂) with hle | hle
      · by_contra hne_m
        have hlt : max sa₁ sb₁ < max sa₂ sb₂ := lt_of_le_of_ne hle hne_m
        have hmem_Ioo : max sa₁ sb₁ ∈ Ioo (min sa₂ sb₂) (max sa₂ sb₂) :=
          ⟨lt_trans hr₂.1 hr₁.2, hlt⟩
        rcases max_choice sa₁ sb₁ with hm | hm
        · refine hnot_in₂ a₁ (Or.inl rfl) ?_
          rw [← hsa₂, ← hsb₂, openSegment_lineMap_eq_min_max hsb_ne]
          exact ⟨max sa₁ sb₁, hmem_Ioo, by rw [hm, hsa₁]⟩
        · refine hnot_in₂ b₁ (Or.inr rfl) ?_
          rw [← hsa₂, ← hsb₂, openSegment_lineMap_eq_min_max hsb_ne]
          exact ⟨max sa₁ sb₁, hmem_Ioo, by rw [hm, hsb₁]⟩
      · by_contra hne_m
        have hlt : max sa₂ sb₂ < max sa₁ sb₁ := lt_of_le_of_ne hle (Ne.symm hne_m)
        have hmem_Ioo : max sa₂ sb₂ ∈ Ioo (min sa₁ sb₁) (max sa₁ sb₁) :=
          ⟨lt_trans hr₁.1 hr₂.2, hlt⟩
        rcases max_choice sa₂ sb₂ with hm | hm
        · refine hnot_in₁ a₂ (Or.inl rfl) ?_
          rw [← hsa₁, ← hsb₁, openSegment_lineMap_eq_min_max hsa_ne]
          exact ⟨max sa₂ sb₂, hmem_Ioo, by rw [hm, hsa₂]⟩
        · refine hnot_in₁ b₂ (Or.inr rfl) ?_
          rw [← hsa₁, ← hsb₁, openSegment_lineMap_eq_min_max hsa_ne]
          exact ⟨max sa₂ sb₂, hmem_Ioo, by rw [hm, hsb₂]⟩
    have hpair : (sa₁ = sa₂ ∧ sb₁ = sb₂) ∨ (sa₁ = sb₂ ∧ sb₁ = sa₂) := by
      rcases le_total sa₁ sb₁ with h1 | h1 <;> rcases le_total sa₂ sb₂ with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2] at hmin_eq
        rw [max_eq_right h1, max_eq_right h2] at hmax_eq
        exact Or.inl ⟨hmin_eq, hmax_eq⟩
      · rw [min_eq_left h1, min_eq_right h2] at hmin_eq
        rw [max_eq_right h1, max_eq_left h2] at hmax_eq
        exact Or.inr ⟨hmin_eq, hmax_eq⟩
      · rw [min_eq_right h1, min_eq_left h2] at hmin_eq
        rw [max_eq_left h1, max_eq_right h2] at hmax_eq
        exact Or.inr ⟨hmax_eq, hmin_eq⟩
      · rw [min_eq_right h1, min_eq_right h2] at hmin_eq
        rw [max_eq_left h1, max_eq_left h2] at hmax_eq
        exact Or.inl ⟨hmax_eq, hmin_eq⟩
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : a₁ = a₂ := planarizedPos_injective hD (by rw [← hsa₁, ← hsa₂, ha])
      have hb' : b₁ = b₂ := planarizedPos_injective hD (by rw [← hsb₁, ← hsb₂, hb])
      exact hne (by rw [ha', hb'])
    · have ha' : a₁ = b₂ := planarizedPos_injective hD (by rw [← hsa₁, ← hsb₂, ha])
      have hb' : b₁ = a₂ := planarizedPos_injective hD (by rw [← hsb₁, ← hsa₂, hb])
      exact hne (by rw [ha', hb', Sym2.eq_swap])
  · -- Different parent edges: `p` is a crossing point, contradicting adjacency of `a₁, b₁`.
    have hp_cross : p ∈ CrossingPoints G ν := ⟨u₁, v₁, u₂, v₂, huv₁, huv₂, he, hp_e₁, hp_e₂⟩
    exact h₁.2.2 (Sum.inr ⟨p, hp_cross⟩) hp₁

/-- Along an edge `u v` of `G`, the parameter set `edgeParams G ν u v` consists of `0`, `1`, and
all `t ∈ (0, 1)` where `lineMap (ν u) (ν v) t ∈ CrossingPoints G ν`. -/
noncomputable def edgeParams [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν)
    (u v : V) : Finset ℝ := by
  classical
  let hfin := crossingPoints_finite hD ht
  let pts : Finset ℝ := hfin.toFinset.image (fun p : ℂ ↦
    if h : ∃ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap (ν u) (ν v) t = p then h.choose else 0)
  exact insert 0 (insert 1 (pts.filter fun t ↦ t ∈ Ioo (0 : ℝ) 1 ∧
    AffineMap.lineMap (ν u) (ν v) t ∈ CrossingPoints G ν))

/-- Membership characterization of `edgeParams`. -/
theorem mem_edgeParams_iff [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν)
    {u v : V} (huv : G.Adj u v) {t : ℝ} :
    t ∈ edgeParams hD ht u v ↔
      t = 0 ∨ t = 1 ∨
        (t ∈ Ioo (0 : ℝ) 1 ∧ AffineMap.lineMap (ν u) (ν v) t ∈ CrossingPoints G ν) := by
  classical
  unfold edgeParams
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro (rfl | rfl | ⟨_, ht_ioo, ht_cr⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨ht_ioo, ht_cr⟩)
  · rintro (rfl | rfl | ⟨ht_ioo, ht_cr⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      refine ⟨⟨AffineMap.lineMap (ν u) (ν v) t, ht_cr, ?_⟩, ht_ioo, ht_cr⟩
      have hex : ∃ s ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap (ν u) (ν v) s =
          AffineMap.lineMap (ν u) (ν v) t := ⟨t, ht_ioo, rfl⟩
      rw [dite_eq_left hex]
      exact lineMap_injective_of_ne (hD.1.ne huv.ne) hex.choose_spec.2

/-- Every parameter in `edgeParams` lies in `[0, 1]` and corresponds to a vertex of `P(D)`. -/
theorem edgeParams_mem_Icc [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν)
    {u v : V} (huv : G.Adj u v) {t : ℝ} (ht_mem : t ∈ edgeParams hD ht u v) :
    t ∈ Icc (0 : ℝ) 1 ∧
      ∃ c : PlanarizedVert G ν, planarizedPos G ν c = AffineMap.lineMap (ν u) (ν v) t := by
  rcases (mem_edgeParams_iff hD ht huv).mp ht_mem with rfl | rfl | ⟨ht_ioo, ht_cr⟩
  · exact ⟨⟨le_rfl, zero_le_one⟩, Sum.inl u, by simp [planarizedPos]⟩
  · exact ⟨⟨zero_le_one, le_rfl⟩, Sum.inl v, by simp [planarizedPos]⟩
  · exact ⟨⟨ht_ioo.1.le, ht_ioo.2.le⟩, Sum.inr ⟨_, ht_cr⟩, rfl⟩

/-- Conversely, every vertex of `P(D)` lying on `segment ℝ (ν u) (ν v)` has its parameter in
`edgeParams`. -/
theorem exists_mem_edgeParams_of_mem_segment [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν)
    {u v : V} (huv : G.Adj u v) {c : PlanarizedVert G ν}
    (hc : planarizedPos G ν c ∈ segment ℝ (ν u) (ν v)) :
    ∃ t ∈ edgeParams hD ht u v, AffineMap.lineMap (ν u) (ν v) t = planarizedPos G ν c := by
  rw [segment_eq_image_lineMap] at hc
  obtain ⟨t, ht_icc, ht_eq⟩ := hc
  refine ⟨t, (mem_edgeParams_iff hD ht huv).mpr ?_, ht_eq⟩
  rcases eq_or_lt_of_le ht_icc.1 with rfl | ht0
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le ht_icc.2 with rfl | ht1
    · exact Or.inr (Or.inl rfl)
    · right; right; refine ⟨⟨ht0, ht1⟩, ?_⟩
      cases c with
      | inl w =>
        exfalso
        exact hD.2 huv w (by
          rw [openSegment_eq_image_lineMap]
          exact ⟨t, ⟨ht0, ht1⟩, ht_eq⟩)
      | inr p =>
        rw [ht_eq]; exact p.2

/-- Consecutive elements in the sorted `edgeParams` of an edge `u v` form an edge of `P(D)`,
and every edge of `P(D)` on `segment ℝ (ν u) (ν v)` arises from a unique consecutive pair. -/
theorem planarized_adj_on_edge_iff [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν)
    {u v : V} (huv : G.Adj u v) {a b : PlanarizedVert G ν}
    (ha : planarizedPos G ν a ∈ segment ℝ (ν u) (ν v))
    (hb : planarizedPos G ν b ∈ segment ℝ (ν u) (ν v)) :
    (planarizedGraph G ν).Adj a b ↔
      ∃ (sa sb : ℝ) (_ : sa ∈ edgeParams hD ht u v) (_ : sb ∈ edgeParams hD ht u v),
        AffineMap.lineMap (ν u) (ν v) sa = planarizedPos G ν a ∧
        AffineMap.lineMap (ν u) (ν v) sb = planarizedPos G ν b ∧
        sa ≠ sb ∧
        ∀ r ∈ edgeParams hD ht u v, r ∉ Ioo (min sa sb) (max sa sb) := by
  have hlin_inj := lineMap_injective_of_ne (hD.1.ne huv.ne)
  obtain ⟨sa, hsa_mem, hsa_eq⟩ := exists_mem_edgeParams_of_mem_segment hD ht huv ha
  obtain ⟨sb, hsb_mem, hsb_eq⟩ := exists_mem_edgeParams_of_mem_segment hD ht huv hb
  constructor
  · intro hadj
    have hne : sa ≠ sb := fun h ↦
      (planarizedPos_injective hD).ne hadj.1 (by rw [← hsa_eq, ← hsb_eq, h])
    refine ⟨sa, sb, hsa_mem, hsb_mem, hsa_eq, hsb_eq, hne, fun r hr hrio ↦ ?_⟩
    obtain ⟨_, c, hc⟩ := edgeParams_mem_Icc hD ht huv hr
    refine hadj.2.2 c ?_
    rw [← hsa_eq, ← hsb_eq, openSegment_lineMap_eq_min_max hne, hc]
    exact ⟨r, hrio, rfl⟩
  · rintro ⟨sa', sb', _, _, hsa', hsb', hne, hgap⟩
    have hab_ne : a ≠ b := fun h ↦ hne (hlin_inj (by rw [hsa', hsb', h]))
    refine ⟨hab_ne, ⟨u, v, huv, ha, hb⟩, fun c hc ↦ ?_⟩
    rw [← hsa', ← hsb', openSegment_lineMap_eq_min_max hne] at hc
    obtain ⟨r, hr_ioo, hr_eq⟩ := hc
    have hmem_seg : planarizedPos G ν c ∈ segment ℝ (ν u) (ν v) := by
      rw [segment_eq_image_lineMap]
      have hsa_icc := (edgeParams_mem_Icc hD ht huv (by
        have := hlin_inj (hsa'.trans hsa_eq.symm); exact this ▸ hsa_mem)).1
      have hsb_icc := (edgeParams_mem_Icc hD ht huv (by
        have := hlin_inj (hsb'.trans hsb_eq.symm); exact this ▸ hsb_mem)).1
      exact ⟨r, ⟨(le_min hsa_icc.1 hsb_icc.1).trans hr_ioo.1.le,
        hr_ioo.2.le.trans (max_le hsa_icc.2 hsb_icc.2)⟩, hr_eq⟩
    obtain ⟨r', hr'_mem, hr'_eq⟩ := exists_mem_edgeParams_of_mem_segment hD ht huv hmem_seg
    have hrr' : r' = r := hlin_inj (hr'_eq.trans hr_eq.symm)
    exact hgap r' hr'_mem (hrr' ▸ hr_ioo)

/-- Connectedness is preserved by planarization: every original edge becomes a path in `P(D)`,
and every crossing vertex is connected to the endpoints of its crossing edges. -/
theorem planarized_connected [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν)
    (hconn : G.Connected) : (planarizedGraph G ν).Connected := by
  classical
  have hreach_edge : ∀ {u v : V} (huv : G.Adj u v) {t : ℝ},
      t ∈ edgeParams hD ht u v →
      ∀ c : PlanarizedVert G ν, planarizedPos G ν c = AffineMap.lineMap (ν u) (ν v) t →
      (planarizedGraph G ν).Reachable (Sum.inl u) c := by
    intro u v huv
    let S := edgeParams hD ht u v
    let n := S.card
    let iso : Fin n ≃o S := S.orderIsoOfFin rfl
    have h0_mem : (0 : ℝ) ∈ S := (mem_edgeParams_iff hD ht huv).mpr (Or.inl rfl)
    have hn_pos : 0 < n := Finset.card_pos.mpr ⟨0, h0_mem⟩
    have hiso0 : (iso ⟨0, hn_pos⟩).1 = 0 := by
      apply le_antisymm
      · have hle : (⟨0, hn_pos⟩ : Fin n) ≤ iso.symm ⟨0, h0_mem⟩ := by
          simp [Fin.le_def]
        have hm : (iso ⟨0, hn_pos⟩).1 ≤ (iso (iso.symm ⟨0, h0_mem⟩)).1 := iso.monotone hle
        simpa using hm
      · exact (edgeParams_mem_Icc hD ht huv (iso ⟨0, hn_pos⟩).2).1.1
    have hstep : ∀ (k : ℕ) (hk : k < n) (c : PlanarizedVert G ν),
        planarizedPos G ν c = AffineMap.lineMap (ν u) (ν v) (iso ⟨k, hk⟩).1 →
        (planarizedGraph G ν).Reachable (Sum.inl u) c := by
      intro k
      induction k with
      | zero =>
        intro hk c hc
        rw [hiso0] at hc
        have : c = Sum.inl u := planarizedPos_injective hD (by simpa [planarizedPos] using hc)
        rw [this]
      | succ k ih =>
        intro hk c hc
        have hk' : k < n := by omega
        obtain ⟨hprev_icc, c_prev, hc_prev⟩ := edgeParams_mem_Icc hD ht huv (iso ⟨k, hk'⟩).2
        have hreach_prev := ih hk' c_prev hc_prev
        have hlt : (iso ⟨k, hk'⟩).1 < (iso ⟨k + 1, hk⟩).1 :=
          iso.strictMono (show (⟨k, hk'⟩ : Fin n) < ⟨k + 1, hk⟩ by simp [Fin.lt_def])
        have hadj : (planarizedGraph G ν).Adj c_prev c := by
          rw [planarized_adj_on_edge_iff hD ht huv
            (by rw [hc_prev, segment_eq_image_lineMap]; exact ⟨_, hprev_icc, rfl⟩)
            (by rw [hc, segment_eq_image_lineMap]
                exact ⟨_, (edgeParams_mem_Icc hD ht huv (iso ⟨k + 1, hk⟩).2).1, rfl⟩)]
          refine ⟨(iso ⟨k, hk'⟩).1, (iso ⟨k + 1, hk⟩).1, (iso ⟨k, hk'⟩).2, (iso ⟨k + 1, hk⟩).2,
            hc_prev.symm, hc.symm, hlt.ne, fun r hr hrio ↦ ?_⟩
          rw [min_eq_left hlt.le, max_eq_right hlt.le] at hrio
          let j : Fin n := iso.symm ⟨r, hr⟩
          have hj_eq : (iso j).1 = r := by simp [j]
          have h1 : (⟨k, hk'⟩ : Fin n) < j := by
            by_contra hle; push Not at hle
            have hm : (iso j).1 ≤ (iso ⟨k, hk'⟩).1 := iso.monotone hle
            rw [hj_eq] at hm; linarith [hrio.1]
          have h2 : j < ⟨k + 1, hk⟩ := by
            by_contra hle; push Not at hle
            have hm : (iso ⟨k + 1, hk⟩).1 ≤ (iso j).1 := iso.monotone hle
            rw [hj_eq] at hm; linarith [hrio.2]
          simp only [Fin.lt_def] at h1 h2
          omega
        exact hreach_prev.trans hadj.reachable
    intro t ht_mem c hc
    let j : Fin n := iso.symm ⟨t, ht_mem⟩
    have hj : (iso j).1 = t := by simp [j]
    exact hstep j.1 j.2 c (by rw [hj]; exact hc)
  have hreach_orig : ∀ u v : V, (planarizedGraph G ν).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v
    obtain ⟨w⟩ := hconn u v
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      have h1 : (planarizedGraph G ν).Reachable (Sum.inl a) (Sum.inl b) :=
        hreach_edge hab ((mem_edgeParams_iff hD ht hab).mpr (Or.inr (Or.inl rfl)))
          (Sum.inl b) (by simp [planarizedPos])
      exact h1.trans ih
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨fun a b ↦ ?_⟩
  have hto_v0 : ∀ x : PlanarizedVert G ν,
      (planarizedGraph G ν).Reachable (Sum.inl v₀) x := fun x ↦ by
    cases x with
    | inl u => exact hreach_orig v₀ u
    | inr p =>
      rcases p.2 with ⟨u₁, v₁, _, _, h₁, _, _, hp₁, _⟩
      have hmem : planarizedPos G ν (Sum.inr p) ∈ segment ℝ (ν u₁) (ν v₁) :=
        openSegment_subset_segment ℝ _ _ hp₁
      obtain ⟨t, ht_mem, ht_eq⟩ := exists_mem_edgeParams_of_mem_segment hD ht h₁ hmem
      exact (hreach_orig v₀ u₁).trans (hreach_edge h₁ ht_mem (Sum.inr p) ht_eq.symm)
  exact (hto_v0 a).symm.trans (hto_v0 b)

/-- Trace equality: `P(D)` and `D` have the exact same trace in `ℂ`. -/
theorem planarized_drawingSet_eq [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν) :
    straightLineDrawingSet (planarizedGraph G ν) (planarizedPos G ν) =
      straightLineDrawingSet G ν := by
  classical
  ext z
  simp only [straightLineDrawingSet, mem_union, mem_range, mem_iUnion]
  constructor
  · rintro (⟨a, rfl⟩ | ⟨a, b, hadj, hz⟩)
    · cases a with
      | inl u => exact Or.inl ⟨u, rfl⟩
      | inr p =>
        rcases p.2 with ⟨u₁, v₁, _, _, h₁, _, _, hp₁, _⟩
        exact Or.inr ⟨u₁, v₁, h₁, openSegment_subset_segment ℝ _ _ hp₁⟩
    · rcases hadj.2.1 with ⟨u, v, huv, ha, hb⟩
      exact Or.inr ⟨u, v, huv, segment_subset_segment_of_mem ha hb hz⟩
  · rintro (⟨u, rfl⟩ | ⟨u, v, huv, hz⟩)
    · exact Or.inl ⟨Sum.inl u, rfl⟩
    · right
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t, ht_icc, rfl⟩ := hz
      let S := edgeParams hD ht u v
      let n := S.card
      let iso : Fin n ≃o S := S.orderIsoOfFin rfl
      have h0_mem : (0 : ℝ) ∈ S := (mem_edgeParams_iff hD ht huv).mpr (Or.inl rfl)
      have h1_mem : (1 : ℝ) ∈ S := (mem_edgeParams_iff hD ht huv).mpr (Or.inr (Or.inl rfl))
      have h2_le : 2 ≤ n := by
        have hsub : ({0, 1} : Finset ℝ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard : ({0, 1} : Finset ℝ).card = 2 := by simp
        exact hcard ▸ Finset.card_le_card hsub
      have hiso0 : (iso ⟨0, by omega⟩).1 = 0 := by
        apply le_antisymm
        · have hle : (⟨0, by omega⟩ : Fin n) ≤ iso.symm ⟨0, h0_mem⟩ := by simp [Fin.le_def]
          have hm : (iso ⟨0, by omega⟩).1 ≤ (iso (iso.symm ⟨0, h0_mem⟩)).1 := iso.monotone hle
          simpa using hm
        · exact (edgeParams_mem_Icc hD ht huv (iso ⟨0, by omega⟩).2).1.1
      have hiso_last : (iso ⟨n - 1, by omega⟩).1 = 1 := by
        apply le_antisymm
        · exact (edgeParams_mem_Icc hD ht huv (iso ⟨n - 1, by omega⟩).2).1.2
        · have hle : iso.symm ⟨1, h1_mem⟩ ≤ ⟨n - 1, by omega⟩ := by
            simp only [Fin.le_def]; have := (iso.symm ⟨1, h1_mem⟩).2; omega
          exact (by simp : (1 : ℝ) = (iso (iso.symm ⟨1, h1_mem⟩)).1).trans_le (iso.monotone hle)
      -- Find `k < n - 1` with `iso k ≤ t ≤ iso (k + 1)`.
      let T := (Finset.univ : Finset (Fin (n - 1))).filter
        fun k ↦ (iso ⟨k.1, by omega⟩).1 ≤ t
      have hT_ne : T.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hiso0]; exact ht_icc.1⟩⟩
      let k := T.max' hT_ne
      have hk_le : (iso ⟨k.1, by omega⟩).1 ≤ t := (Finset.mem_filter.mp (Finset.max'_mem T hT_ne)).2
      have hk_hi : t ≤ (iso ⟨k.1 + 1, by omega⟩).1 := by
        by_cases hlast : k.1 + 1 = n - 1
        · have : (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hlast
          rw [this, hiso_last]; exact ht_icc.2
        · by_contra hgt; push Not at hgt
          have hmem : (⟨k.1 + 1, by omega⟩ : Fin (n - 1)) ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
          have := Finset.le_max' T _ hmem
          simp only [Fin.le_def] at this; omega
      obtain ⟨ha_icc, a, ha⟩ := edgeParams_mem_Icc hD ht huv (iso ⟨k.1, by omega⟩).2
      obtain ⟨hb_icc, b, hb⟩ := edgeParams_mem_Icc hD ht huv (iso ⟨k.1 + 1, by omega⟩).2
      have hlt : (iso ⟨k.1, by omega⟩).1 < (iso ⟨k.1 + 1, by omega⟩).1 :=
        iso.strictMono (show (⟨k.1, by omega⟩ : Fin n) < ⟨k.1 + 1, by omega⟩ by simp [Fin.lt_def])
      have hadj : (planarizedGraph G ν).Adj a b := by
        rw [planarized_adj_on_edge_iff hD ht huv
          (by rw [ha, segment_eq_image_lineMap]; exact ⟨_, ha_icc, rfl⟩)
          (by rw [hb, segment_eq_image_lineMap]; exact ⟨_, hb_icc, rfl⟩)]
        refine ⟨(iso ⟨k.1, by omega⟩).1, (iso ⟨k.1 + 1, by omega⟩).1,
          (iso ⟨k.1, by omega⟩).2, (iso ⟨k.1 + 1, by omega⟩).2,
          ha.symm, hb.symm, hlt.ne, fun r hr hrio ↦ ?_⟩
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hrio
        let j : Fin n := iso.symm ⟨r, hr⟩
        have hj_eq : (iso j).1 = r := by simp [j]
        have h1 : (⟨k.1, by omega⟩ : Fin n) < j := by
          by_contra hle; push Not at hle
          have hm : (iso j).1 ≤ (iso ⟨k.1, by omega⟩).1 := iso.monotone hle
          rw [hj_eq] at hm; linarith [hrio.1]
        have h2 : j < ⟨k.1 + 1, by omega⟩ := by
          by_contra hle; push Not at hle
          have hm : (iso ⟨k.1 + 1, by omega⟩).1 ≤ (iso j).1 := iso.monotone hle
          rw [hj_eq] at hm; linarith [hrio.2]
        simp only [Fin.lt_def] at h1 h2; omega
      refine ⟨a, b, hadj, ?_⟩
      rw [ha, hb, segment_lineMap_eq hlt.le]
      exact ⟨t, ⟨hk_le, hk_hi⟩, rfl⟩

/-- Every edge of `P(D)` determines a unique parent edge of `G`. -/
theorem planarized_parent_edge_unique {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : 0 < totalAngularResolution G ν)
    {a b : PlanarizedVert G ν} (hab : (planarizedGraph G ν).Adj a b)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (ha₁ : planarizedPos G ν a ∈ segment ℝ (ν u₁) (ν v₁))
    (hb₁ : planarizedPos G ν b ∈ segment ℝ (ν u₁) (ν v₁))
    (ha₂ : planarizedPos G ν a ∈ segment ℝ (ν u₂) (ν v₂))
    (hb₂ : planarizedPos G ν b ∈ segment ℝ (ν u₂) (ν v₂)) :
    s(u₁, v₁) = s(u₂, v₂) := by
  by_contra hne
  exact (planarizedPos_injective hD).ne hab.1
    (segment_inter_subsingleton_of_ne hD ht h₁ h₂ hne ha₁ ha₂ hb₁ hb₂)

/-- Every crossing point `p ∈ CrossingPoints G ν` lies on the open segment of at most two edges
of `G` when `TAR > 60°` (hence on exactly two edges). -/
theorem crossingPoint_unique_pair {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {p : ℂ} (hp : p ∈ CrossingPoints G ν) :
    ∃ (e₁ e₂ : Sym2 V), e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧ e₁ ≠ e₂ ∧
      (∀ u v : V, G.Adj u v → (p ∈ openSegment ℝ (ν u) (ν v) ↔ s(u, v) = e₁ ∨ s(u, v) = e₂)) := by
  rcases hp with ⟨u₁, v₁, u₂, v₂, h₁, h₂, hne, hp₁, hp₂⟩
  refine ⟨s(u₁, v₁), s(u₂, v₂), h₁, h₂, hne, fun u v huv ↦ ?_⟩
  constructor
  · intro hpv
    by_contra hnot
    push Not at hnot
    exact not_three_edges_cross_at_point hD ht h₁ h₂ huv hne hnot.1.symm hnot.2.symm hp₁ hp₂ hpv
  · rintro (heq | heq)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp₁
      · rwa [openSegment_symm]
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp₂
      · rwa [openSegment_symm]

/-- Edge count of `P(D)`: `|E(P(D))| = |E(G)| + 2 * cr(D)` when `TAR > 60°`. -/
theorem planarized_card_edges [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν) :
    (planarizedGraph G ν).edgeSet.ncard = G.edgeSet.ncard + 2 * crossingCount G ν := by
  classical
  have ht0 : 0 < totalAngularResolution G ν := lt_trans (by positivity) ht
  have : Fintype V := Fintype.ofFinite V
  have : Finite ↥(CrossingPoints G ν) := (crossingPoints_finite hD ht0).to_subtype
  have : Fintype (PlanarizedVert G ν) := Fintype.ofFinite _
  -- Map each edge of `P(D)` to its unique parent edge in `G.edgeFinset`.
  let EP : Finset (Sym2 (PlanarizedVert G ν)) := (planarizedGraph G ν).edgeFinset
  let EG : Finset (Sym2 V) := G.edgeFinset
  let parentOpt : Sym2 (PlanarizedVert G ν) → Option (Sym2 V) := fun e ↦
    if h : e ∈ EP then
      let hex : ∃ u v : V, G.Adj u v ∧
          (∀ x ∈ e, planarizedPos G ν x ∈ segment ℝ (ν u) (ν v)) := by
        induction e using Sym2.ind with | _ a b =>
        have hadj : (planarizedGraph G ν).Adj a b := SimpleGraph.mem_edgeFinset.mp h
        rcases hadj.2.1 with ⟨u, v, huv, ha, hb⟩
        refine ⟨u, v, huv, fun x hx ↦ ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      some s(hex.choose, hex.choose_spec.choose)
    else none
  have hparent_mem : ∀ e ∈ EP, ∃ eG ∈ EG, parentOpt e = some eG := fun e he ↦ by
    simp only [parentOpt, he, dite_true]
    generalize_proofs hex
    exact ⟨s(hex.choose, hex.choose_spec.choose),
      SimpleGraph.mem_edgeFinset.mpr hex.choose_spec.choose_spec.1, rfl⟩
  have hparent_eq : ∀ {a b : PlanarizedVert G ν} (hab : (planarizedGraph G ν).Adj a b)
      {u v : V} (huv : G.Adj u v),
      planarizedPos G ν a ∈ segment ℝ (ν u) (ν v) →
      planarizedPos G ν b ∈ segment ℝ (ν u) (ν v) →
      parentOpt s(a, b) = some s(u, v) := by
    intro a b hab u v huv ha hb
    have hmem : s(a, b) ∈ EP := SimpleGraph.mem_edgeFinset.mpr hab
    simp only [parentOpt, hmem, dite_true]
    generalize_proofs hex
    congr 1
    exact planarized_parent_edge_unique hD ht0 hab
      hex.choose_spec.choose_spec.1 huv
      (hex.choose_spec.choose_spec.2 a (Sym2.mem_mk_left a b))
      (hex.choose_spec.choose_spec.2 b (Sym2.mem_mk_right a b)) ha hb
  -- Partition `EP` by fibers over `EG`.
  have hcard_EP : EP.card = ∑ eG ∈ EG, (EP.filter fun e ↦ parentOpt e = some eG).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro he
        obtain ⟨eG, heG, hpe⟩ := hparent_mem e he
        exact ⟨eG, heG, he, hpe⟩
      · rintro ⟨_, _, he, _⟩; exact he
    · intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      have hp1 := (Finset.mem_filter.mp h1).2
      have hp2 := (Finset.mem_filter.mp h2).2
      exact hne (Option.some.inj (hp1.symm.trans hp2))
  -- For each edge `eG = s(u, v) ∈ EG`, the fiber has size
  -- `1 + #{p ∈ CrossingPoints | p ∈ openSeg}`.
  let CP : Finset ℂ := (crossingPoints_finite hD ht0).toFinset
  let crossOn : Sym2 V → Finset ℂ := fun eG ↦
    CP.filter fun p ↦ ∃ u v : V, s(u, v) = eG ∧ p ∈ openSegment ℝ (ν u) (ν v)
  have hfiber_card : ∀ eG ∈ EG,
      (EP.filter fun e ↦ parentOpt e = some eG).card = (crossOn eG).card + 1 := by
    intro eG heG
    induction eG using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
    let S := edgeParams hD ht0 u v
    let n := S.card
    let iso : Fin n ≃o S := S.orderIsoOfFin rfl
    have h0_mem : (0 : ℝ) ∈ S := (mem_edgeParams_iff hD ht0 huv).mpr (Or.inl rfl)
    have h1_mem : (1 : ℝ) ∈ S := (mem_edgeParams_iff hD ht0 huv).mpr (Or.inr (Or.inl rfl))
    have hS_card : n = (crossOn s(u, v)).card + 2 := by
      -- Bijection between `S \ {0, 1}` and `crossOn s(u, v)`.
      have h01_sub : ({0, 1} : Finset ℝ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsub_card : (S \ {0, 1}).card + 2 = n := by
        have := Finset.card_sdiff_add_card_eq_card h01_sub
        have h2 : ({0, 1} : Finset ℝ).card = 2 := by simp
        omega
      have hbij : (S \ {0, 1}).card = (crossOn s(u, v)).card := by
        refine Finset.card_bij (fun t _ ↦ AffineMap.lineMap (ν u) (ν v) t) ?_ ?_ ?_
        · intro t ht_mem
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ht_mem
          rcases (mem_edgeParams_iff hD ht0 huv).mp ht_mem.1 with h0 | h1 | ⟨ht_ioo, ht_cr⟩
          · exact (ht_mem.2.1 h0).elim
          · exact (ht_mem.2.2 h1).elim
          · simp only [crossOn, CP, Finset.mem_filter, Set.Finite.mem_toFinset]
            exact ⟨ht_cr, u, v, rfl, by rw [openSegment_eq_image_lineMap]; exact ⟨t, ht_ioo, rfl⟩⟩
        · intro t₁ _ t₂ _ heq
          exact lineMap_injective_of_ne (hD.1.ne huv.ne) heq
        · intro p hp
          simp only [crossOn, CP, Finset.mem_filter, Set.Finite.mem_toFinset] at hp
          rcases hp with ⟨hp_cr, u', v', heq, hp_ioo⟩
          have hp_uv : p ∈ openSegment ℝ (ν u) (ν v) := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hp_ioo
            · rwa [openSegment_symm]
          rw [openSegment_eq_image_lineMap] at hp_uv
          obtain ⟨t, ht_ioo, rfl⟩ := hp_uv
          refine ⟨t, Finset.mem_sdiff.mpr ⟨(mem_edgeParams_iff hD ht0 huv).mpr
            (Or.inr (Or.inr ⟨ht_ioo, hp_cr⟩)), ?_⟩, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ht_ioo.1.ne', ht_ioo.2.ne⟩
      omega
    -- Bijection between `Fin (n - 1)` and `EP.filter (parentOpt · = some s(u, v))`.
    have h2_le : 2 ≤ n := by omega
    let mkVert : Fin n → PlanarizedVert G ν := fun k ↦
      (edgeParams_mem_Icc hD ht0 huv (iso k).2).2.choose
    have hmkVert_pos : ∀ k : Fin n,
        planarizedPos G ν (mkVert k) = AffineMap.lineMap (ν u) (ν v) (iso k).1 := fun k ↦
      (edgeParams_mem_Icc hD ht0 huv (iso k).2).2.choose_spec
    have hmkVert_adj : ∀ k : Fin (n - 1),
        (planarizedGraph G ν).Adj (mkVert ⟨k.1, by omega⟩) (mkVert ⟨k.1 + 1, by omega⟩) := by
      intro k
      have ha_icc := (edgeParams_mem_Icc hD ht0 huv (iso ⟨k.1, by omega⟩).2).1
      have hb_icc := (edgeParams_mem_Icc hD ht0 huv (iso ⟨k.1 + 1, by omega⟩).2).1
      have hlt : (iso ⟨k.1, by omega⟩).1 < (iso ⟨k.1 + 1, by omega⟩).1 :=
        iso.strictMono (show (⟨k.1, by omega⟩ : Fin n) < ⟨k.1 + 1, by omega⟩ by simp [Fin.lt_def])
      rw [planarized_adj_on_edge_iff hD ht0 huv
        (by rw [hmkVert_pos, segment_eq_image_lineMap]; exact ⟨_, ha_icc, rfl⟩)
        (by rw [hmkVert_pos, segment_eq_image_lineMap]; exact ⟨_, hb_icc, rfl⟩)]
      refine ⟨(iso ⟨k.1, by omega⟩).1, (iso ⟨k.1 + 1, by omega⟩).1,
        (iso ⟨k.1, by omega⟩).2, (iso ⟨k.1 + 1, by omega⟩).2,
        (hmkVert_pos _).symm, (hmkVert_pos _).symm, hlt.ne, fun r hr hrio ↦ ?_⟩
      rw [min_eq_left hlt.le, max_eq_right hlt.le] at hrio
      let j : Fin n := iso.symm ⟨r, hr⟩
      have hj_eq : (iso j).1 = r := by simp [j]
      have h1 : (⟨k.1, by omega⟩ : Fin n) < j := by
        by_contra hle; push Not at hle
        have hm : (iso j).1 ≤ (iso ⟨k.1, by omega⟩).1 := iso.monotone hle
        rw [hj_eq] at hm; linarith [hrio.1]
      have h2 : j < ⟨k.1 + 1, by omega⟩ := by
        by_contra hle; push Not at hle
        have hm : (iso ⟨k.1 + 1, by omega⟩).1 ≤ (iso j).1 := iso.monotone hle
        rw [hj_eq] at hm; linarith [hrio.2]
      simp only [Fin.lt_def] at h1 h2; omega
    have hbij_e : (Finset.univ : Finset (Fin (n - 1))).card =
        (EP.filter fun e ↦ parentOpt e = some s(u, v)).card := by
      refine Finset.card_bij
        (fun k _ ↦ s(mkVert ⟨k.1, by omega⟩, mkVert ⟨k.1 + 1, by omega⟩)) ?_ ?_ ?_
      · intro k _
        have hadj := hmkVert_adj k
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
        exact hparent_eq hadj huv
          (by rw [hmkVert_pos, segment_eq_image_lineMap]
              exact ⟨_, (edgeParams_mem_Icc hD ht0 huv (iso ⟨k.1, by omega⟩).2).1, rfl⟩)
          (by rw [hmkVert_pos, segment_eq_image_lineMap]
              exact ⟨_, (edgeParams_mem_Icc hD ht0 huv (iso ⟨k.1 + 1, by omega⟩).2).1, rfl⟩)
      · intro k₁ _ k₂ _ heq
        have hmk_inj : Injective mkVert := fun i j hij ↦ iso.injective <| Subtype.ext <|
          lineMap_injective_of_ne (hD.1.ne huv.ne) <| by
            rw [← hmkVert_pos i, ← hmkVert_pos j, hij]
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have := congrArg Fin.val (hmk_inj h1)
          exact Fin.ext this
        · have h1' := congrArg Fin.val (hmk_inj h1)
          have h2' := congrArg Fin.val (hmk_inj h2)
          simp only at h1' h2'; omega
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heEP, hpe⟩
        induction e using Sym2.ind with | _ a b =>
        have hadj : (planarizedGraph G ν).Adj a b := SimpleGraph.mem_edgeFinset.mp heEP
        have hab_seg : planarizedPos G ν a ∈ segment ℝ (ν u) (ν v) ∧
            planarizedPos G ν b ∈ segment ℝ (ν u) (ν v) := by
          rcases hadj.2.1 with ⟨u', v', huv', ha', hb'⟩
          have heq_e : s(u', v') = s(u, v) :=
            Option.some.inj ((hparent_eq hadj huv' ha' hb').symm.trans hpe)
          rcases Sym2.eq_iff.mp heq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨ha', hb'⟩
          · rw [segment_symm] at ha' hb'; exact ⟨ha', hb'⟩
        obtain ⟨sa, sb, hsa_mem, hsb_mem, hsa_eq, hsb_eq, hne, hgap⟩ :=
          (planarized_adj_on_edge_iff hD ht0 huv hab_seg.1 hab_seg.2).mp hadj
        let ia : Fin n := iso.symm ⟨sa, hsa_mem⟩
        let ib : Fin n := iso.symm ⟨sb, hsb_mem⟩
        have hia : (iso ia).1 = sa := by simp [ia]
        have hib : (iso ib).1 = sb := by simp [ib]
        have hconsec : ib.1 = ia.1 + 1 ∨ ia.1 = ib.1 + 1 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · left
            have hlt_f : ia < ib := by
              by_contra hle; push Not at hle
              have hm : (iso ib).1 ≤ (iso ia).1 := iso.monotone hle
              rw [hia, hib] at hm; linarith
            by_contra hne_s
            have hmid_lt : ia.1 + 1 < ib.1 := by simp only [Fin.lt_def] at hlt_f; omega
            let im : Fin n := ⟨ia.1 + 1, by omega⟩
            have h1 : sa < (iso im).1 := by
              rw [← hia]; exact iso.strictMono (show ia < im by simp [im, Fin.lt_def])
            have h2 : (iso im).1 < sb := by
              rw [← hib]; exact iso.strictMono (show im < ib by simp [im, Fin.lt_def, hmid_lt])
            exact hgap (iso im).1 (iso im).2
              (by rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact ⟨h1, h2⟩)
          · right
            have hlt_f : ib < ia := by
              by_contra hle; push Not at hle
              have hm : (iso ia).1 ≤ (iso ib).1 := iso.monotone hle
              rw [hia, hib] at hm; linarith
            by_contra hne_s
            have hmid_lt : ib.1 + 1 < ia.1 := by simp only [Fin.lt_def] at hlt_f; omega
            let im : Fin n := ⟨ib.1 + 1, by omega⟩
            have h1 : sb < (iso im).1 := by
              rw [← hib]; exact iso.strictMono (show ib < im by simp [im, Fin.lt_def])
            have h2 : (iso im).1 < sa := by
              rw [← hia]; exact iso.strictMono (show im < ia by simp [im, Fin.lt_def, hmid_lt])
            exact hgap (iso im).1 (iso im).2
              (by rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact ⟨h1, h2⟩)
        rcases hconsec with hc | hc
        · refine ⟨⟨ia.1, by omega⟩, Finset.mem_univ _, ?_⟩
          have ha_eq : mkVert ⟨ia.1, by omega⟩ = a := planarizedPos_injective hD <| by
            rw [hmkVert_pos, show (⟨ia.1, by omega⟩ : Fin n) = ia from Fin.ext rfl, hia, hsa_eq]
          have hb_eq : mkVert ⟨ia.1 + 1, by omega⟩ = b := planarizedPos_injective hD <| by
            rw [hmkVert_pos, show (⟨ia.1 + 1, by omega⟩ : Fin n) = ib from Fin.ext hc.symm, hib,
              hsb_eq]
          rw [ha_eq, hb_eq]
        · refine ⟨⟨ib.1, by omega⟩, Finset.mem_univ _, ?_⟩
          have hb_eq : mkVert ⟨ib.1, by omega⟩ = b := planarizedPos_injective hD <| by
            rw [hmkVert_pos, show (⟨ib.1, by omega⟩ : Fin n) = ib from Fin.ext rfl, hib, hsb_eq]
          have ha_eq : mkVert ⟨ib.1 + 1, by omega⟩ = a := planarizedPos_injective hD <| by
            rw [hmkVert_pos, show (⟨ib.1 + 1, by omega⟩ : Fin n) = ia from Fin.ext hc.symm, hia,
              hsa_eq]
          rw [hb_eq, ha_eq, Sym2.eq_swap]
    rw [← hbij_e, Finset.card_univ, Fintype.card_fin]
    omega
  -- Double count `∑ eG ∈ EG, (crossOn eG).card = 2 * CP.card`.
  have hdouble : ∑ eG ∈ EG, (crossOn eG).card = 2 * CP.card := by
    let rel : Sym2 V → ℂ → Prop := fun eG p ↦
      ∃ u v : V, s(u, v) = eG ∧ p ∈ openSegment ℝ (ν u) (ν v)
    have hsum1 : ∑ eG ∈ EG, (crossOn eG).card =
        ∑ eG ∈ EG, ∑ p ∈ CP, if rel eG p then 1 else 0 := by
      refine Finset.sum_congr rfl fun eG _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsum1, Finset.sum_comm]
    have hsum2 : ∀ p ∈ CP, (∑ eG ∈ EG, if rel eG p then 1 else 0) = 2 := by
      intro p hp
      rw [← Finset.card_filter]
      have hp_cr : p ∈ CrossingPoints G ν := (Set.Finite.mem_toFinset _).mp hp
      obtain ⟨e₁, e₂, he₁, he₂, hne, hiff⟩ := crossingPoint_unique_pair hD ht hp_cr
      have hset : EG.filter (fun eG ↦ rel eG p) = {e₁, e₂} := by
        ext eG
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨heG, u, v, rfl, hpuv⟩
          exact (hiff u v (SimpleGraph.mem_edgeFinset.mp heG)).mp hpuv
        · rintro (heq | heq)
          · rw [heq]
            refine ⟨SimpleGraph.mem_edgeFinset.mpr he₁, ?_⟩
            induction e₁ using Sym2.ind with | _ u v =>
            exact ⟨u, v, rfl, (hiff u v he₁).mpr (Or.inl rfl)⟩
          · rw [heq]
            refine ⟨SimpleGraph.mem_edgeFinset.mpr he₂, ?_⟩
            induction e₂ using Sym2.ind with | _ u v =>
            exact ⟨u, v, rfl, (hiff u v he₂).mpr (Or.inr rfl)⟩
      rw [hset, Finset.card_pair hne]
    rw [Finset.sum_congr rfl hsum2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hEP_ncard : (planarizedGraph G ν).edgeSet.ncard = EP.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hEG_ncard : G.edgeSet.ncard = EG.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hCP_ncard : crossingCount G ν = CP.card := by
    rw [crossingCount, Set.ncard_eq_toFinset_card _ (crossingPoints_finite hD ht0)]
  rw [hEP_ncard, hEG_ncard, hCP_ncard, hcard_EP, Finset.sum_congr rfl hfiber_card,
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hdouble, add_comm]

/-- Planarization does not decrease total angular resolution: `TAR(D) ≤ TAR(P(D))` when
`TAR(D) > 60°`. -/
theorem planarized_tar_ge [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν) :
    totalAngularResolution G ν ≤
      totalAngularResolution (planarizedGraph G ν) (planarizedPos G ν) := by
  have ht0 : 0 < totalAngularResolution G ν := lt_trans (by positivity) ht
  have : Finite (PlanarizedVert G ν) := planarizedVert_finite hD ht0
  have hplane := planarized_isPlaneStraightLineDrawing hD
  rw [le_totalAngularResolution_iff (totalAngularResolution_mem_Icc G ν).2]
  refine ⟨fun a b c hab hac hbc ↦ ?_, fun a₁ b₁ a₂ b₂ h₁ h₂ hne hc ↦
    (hplane.not_edgesCross h₁ h₂ hne hc).elim⟩
  rcases hab.2.1 with ⟨u₁, v₁, huv₁, ha₁, hb₁⟩
  rcases hac.2.1 with ⟨u₂, v₂, huv₂, ha₂, hc₂⟩
  -- Express directions `pos b - pos a` and `pos c - pos a` as positive/negative scalings of parent
  -- edge directions.
  have hdir : ∀ {x y : PlanarizedVert G ν} {u v : V},
      G.Adj u v → x ≠ y →
      planarizedPos G ν x ∈ segment ℝ (ν u) (ν v) →
      planarizedPos G ν y ∈ segment ℝ (ν u) (ν v) →
      ∃ r : ℝ, r ≠ 0 ∧ planarizedPos G ν y - planarizedPos G ν x = r • (ν v - ν u) := by
    intro x y u v _ hxy hx hy
    rw [segment_eq_image_lineMap] at hx hy
    obtain ⟨sx, _, hsx⟩ := hx
    obtain ⟨sy, _, hsy⟩ := hy
    have hne : sy - sx ≠ 0 := fun h ↦
      (planarizedPos_injective hD).ne hxy (by rw [← hsx, ← hsy, sub_eq_zero.mp h])
    refine ⟨sy - sx, hne, ?_⟩
    rw [← hsx, ← hsy]
    simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
    push_cast; ring
  have hdir_pos_of_orig : ∀ {u v : V} {y : PlanarizedVert G ν},
      G.Adj u v → Sum.inl u ≠ y →
      planarizedPos G ν y ∈ segment ℝ (ν u) (ν v) →
      ∃ r : ℝ, 0 < r ∧ planarizedPos G ν y - ν u = r • (ν v - ν u) := by
    intro u v y _ huy hy
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨sy, hsy_icc, hsy⟩ := hy
    have hpos : 0 < sy := lt_of_le_of_ne hsy_icc.1 fun h ↦
      (planarizedPos_injective hD).ne huy (by rw [← hsy, ← h]; simp [planarizedPos])
    refine ⟨sy, hpos, ?_⟩
    rw [← hsy]
    simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
    push_cast; ring
  cases a with
  | inl w =>
    -- At an original vertex `w`, `w` must be an endpoint of both parent edges `u₁v₁` and `u₂v₂`.
    have hmem_end : ∀ {u v : V}, G.Adj u v → ν w ∈ segment ℝ (ν u) (ν v) →
        w = u ∨ w = v := by
      intro u v huv hseg
      rw [segment_eq_image_lineMap] at hseg
      obtain ⟨s, hs, hseq⟩ := hseg
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · left; exact hD.1 (by simpa using hseq.symm)
      · rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · right; exact hD.1 (by simpa using hseq.symm)
        · exfalso
          exact hD.2 huv w (by rw [openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs0, hs1⟩, hseq⟩)
    -- Reorient parent edges so both start at `w`.
    have hex1 : ∃ w₁ : V, G.Adj w w₁ ∧ planarizedPos G ν b ∈ segment ℝ (ν w) (ν w₁) := by
      rcases hmem_end huv₁ ha₁ with rfl | rfl
      · exact ⟨v₁, huv₁, hb₁⟩
      · exact ⟨u₁, huv₁.symm, by rwa [segment_symm]⟩
    have hex2 : ∃ w₂ : V, G.Adj w w₂ ∧ planarizedPos G ν c ∈ segment ℝ (ν w) (ν w₂) := by
      rcases hmem_end huv₂ ha₂ with rfl | rfl
      · exact ⟨v₂, huv₂, hc₂⟩
      · exact ⟨u₂, huv₂.symm, by rwa [segment_symm]⟩
    obtain ⟨w₁, hw₁, hb₁'⟩ := hex1
    obtain ⟨w₂, hw₂, hc₂'⟩ := hex2
    obtain ⟨r₁, hr₁, hrb⟩ := hdir_pos_of_orig hw₁ hab.1 hb₁'
    obtain ⟨r₂, hr₂, hrc⟩ := hdir_pos_of_orig hw₂ hac.1 hc₂'
    have hw_ne : w₁ ≠ w₂ := by
      rintro rfl
      -- Both `b` and `c` are adjacent to `Sum.inl w` along the same edge `w w₁`: impossible!
      rw [segment_eq_image_lineMap] at hb₁' hc₂'
      obtain ⟨sb, hsb_icc, hsb⟩ := hb₁'
      obtain ⟨sc, hsc_icc, hsc⟩ := hc₂'
      have hsb0 : 0 < sb := lt_of_le_of_ne hsb_icc.1 fun h ↦
        (planarizedPos_injective hD).ne hab.1 (by rw [← hsb, ← h]; simp [planarizedPos])
      have hsc0 : 0 < sc := lt_of_le_of_ne hsc_icc.1 fun h ↦
        (planarizedPos_injective hD).ne hac.1 (by rw [← hsc, ← h]; simp [planarizedPos])
      have hne_s : sb ≠ sc := fun h ↦
        hbc (planarizedPos_injective hD (by rw [← hsb, ← hsc, h]))
      rcases lt_or_gt_of_ne hne_s with hlt | hgt
      · refine hac.2.2 b ?_
        have hpos_w : planarizedPos G ν (Sum.inl w) = AffineMap.lineMap (ν w) (ν w₁) (0 : ℝ) := by
          simp [planarizedPos]
        rw [hpos_w, ← hsc, openSegment_lineMap_eq hsc0]
        exact ⟨sb, ⟨hsb0, hlt⟩, hsb⟩
      · refine hab.2.2 c ?_
        have hpos_w : planarizedPos G ν (Sum.inl w) = AffineMap.lineMap (ν w) (ν w₁) (0 : ℝ) := by
          simp [planarizedPos]
        rw [hpos_w, ← hsb, openSegment_lineMap_eq hsb0]
        exact ⟨sc, ⟨hsc0, hgt⟩, hsc⟩
    simp only [incidentAngle_eq_angle]
    have hpw : planarizedPos G ν (Sum.inl w) = ν w := rfl
    rw [hpw, hrb, hrc, angle_smul_left_of_pos hr₁, angle_smul_right_of_pos hr₂]
    exact totalAngularResolution_le_incidentAngle hw₁ hw₂ hw_ne
  | inr p =>
    -- At a crossing vertex `p`, either `b` and `c` share the same parent edge (opposite rays: π)
    -- or lie on the two distinct crossing edges (angle ≥ crossingAngle ≥ TAR).
    obtain ⟨r₁, hr₁, hrb⟩ := hdir huv₁ hab.1 ha₁ hb₁
    obtain ⟨r₂, hr₂, hrc⟩ := hdir huv₂ hac.1 ha₂ hc₂
    by_cases he : s(u₁, v₁) = s(u₂, v₂)
    · -- Same parent edge: `b` and `c` must lie on opposite sides of `p`, so angle is `π`.
      have hseg_eq : segment ℝ (ν u₂) (ν v₂) = segment ℝ (ν u₁) (ν v₁) := by
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact segment_symm ℝ _ _
      rw [hseg_eq] at ha₂ hc₂
      rw [segment_eq_image_lineMap] at ha₁ hb₁ hc₂
      obtain ⟨sp, _, hsp⟩ := ha₁
      obtain ⟨sb, _, hsb⟩ := hb₁
      obtain ⟨sc, _, hsc⟩ := hc₂
      have hne_uv : ν u₁ ≠ ν v₁ := hD.1.ne huv₁.ne
      have hsb_ne : sb ≠ sp := fun h ↦
        (planarizedPos_injective hD).ne hab.1.symm (by rw [← hsb, ← hsp, h])
      have hsc_ne : sc ≠ sp := fun h ↦
        (planarizedPos_injective hD).ne hac.1.symm (by rw [← hsc, ← hsp, h])
      have hbc_ne : sb ≠ sc := fun h ↦
        hbc (planarizedPos_injective hD (by rw [← hsb, ← hsc, h]))
      have hopp : (sb - sp) * (sc - sp) < 0 := by
        by_contra hnonneg; push Not at hnonneg
        rcases lt_or_gt_of_ne hsb_ne with h1 | h1 <;> rcases lt_or_gt_of_ne hsc_ne with h2 | h2
        · rcases lt_or_gt_of_ne hbc_ne with h3 | h3
          · refine hab.2.2 c ?_
            rw [← hsp, ← hsb, openSegment_lineMap_eq_min_max hsb_ne.symm,
              min_eq_right h1.le, max_eq_left h1.le]
            exact ⟨sc, ⟨h3, h2⟩, hsc⟩
          · refine hac.2.2 b ?_
            rw [← hsp, ← hsc, openSegment_lineMap_eq_min_max hsc_ne.symm,
              min_eq_right h2.le, max_eq_left h2.le]
            exact ⟨sb, ⟨h3, h1⟩, hsb⟩
        · nlinarith
        · nlinarith
        · rcases lt_or_gt_of_ne hbc_ne with h3 | h3
          · refine hac.2.2 b ?_
            rw [← hsp, ← hsc, openSegment_lineMap_eq_min_max hsc_ne.symm,
              min_eq_left h2.le, max_eq_right h2.le]
            exact ⟨sb, ⟨h1, h3⟩, hsb⟩
          · refine hab.2.2 c ?_
            rw [← hsp, ← hsb, openSegment_lineMap_eq_min_max hsb_ne.symm,
              min_eq_left h1.le, max_eq_right h1.le]
            exact ⟨sc, ⟨h2, h3⟩, hsc⟩
      have hvec_b : planarizedPos G ν b - planarizedPos G ν (Sum.inr p) =
          (sb - sp) • (ν v₁ - ν u₁) := by
        rw [← hsb, ← hsp]; simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
        push_cast; ring
      have hvec_c : planarizedPos G ν c - planarizedPos G ν (Sum.inr p) =
          (sc - sp) • (ν v₁ - ν u₁) := by
        rw [← hsc, ← hsp]; simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
        push_cast; ring
      have hang_pi : incidentAngle (planarizedPos G ν) (Sum.inr p) b c = Real.pi := by
        rw [incidentAngle_eq_angle]
        rw [hvec_b, hvec_c]
        have hdv : ν v₁ - ν u₁ ≠ 0 := sub_ne_zero.mpr hne_uv.symm
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr hsb_ne) with h1 | h1
        · have h2 : 0 < sc - sp := by nlinarith
          have hneg : (sb - sp) • (ν v₁ - ν u₁) = (-(sb - sp)) • -(ν v₁ - ν u₁) := by
            rw [smul_neg, neg_smul, neg_neg]
          rw [hneg, angle_smul_left_of_pos (neg_pos.mpr h1), angle_smul_right_of_pos h2,
            InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_self hdv, sub_zero]
        · have h2 : sc - sp < 0 := by nlinarith
          have hneg : (sc - sp) • (ν v₁ - ν u₁) = (-(sc - sp)) • -(ν v₁ - ν u₁) := by
            rw [smul_neg, neg_smul, neg_neg]
          rw [hneg, angle_smul_left_of_pos h1, angle_smul_right_of_pos (neg_pos.mpr h2),
            InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self hdv, sub_zero]
      rw [hang_pi]
      exact (totalAngularResolution_mem_Icc G ν).2
    · -- Different parent edges: both contain crossing point `p` in their open segments!
      have hp_open : ∀ {u v : V}, G.Adj u v → (p : ℂ) ∈ segment ℝ (ν u) (ν v) →
          (p : ℂ) ∈ openSegment ℝ (ν u) (ν v) := by
        intro u v huv hseg
        rw [segment_eq_image_lineMap] at hseg
        obtain ⟨s, hs, hseq⟩ := hseg
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · exfalso
          have : planarizedPos G ν (Sum.inl u) = planarizedPos G ν (Sum.inr p) := by
            simpa [planarizedPos] using hseq
          exact Sum.inl_ne_inr (planarizedPos_injective hD this)
        · rcases eq_or_lt_of_le hs.2 with rfl | hs1
          · exfalso
            have : planarizedPos G ν (Sum.inl v) = planarizedPos G ν (Sum.inr p) := by
              simpa [planarizedPos] using hseq
            exact Sum.inl_ne_inr (planarizedPos_injective hD this)
          · rw [openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs0, hs1⟩, hseq⟩
      have hcross : EdgesCross ν u₁ v₁ u₂ v₂ :=
        ⟨p.1, hp_open huv₁ ha₁, hp_open huv₂ ha₂⟩
      have htar_le := totalAngularResolution_le_crossingAngle huv₁ huv₂ he hcross
      refine htar_le.trans ?_
      rw [incidentAngle_eq_angle, crossingAngle_eq_min]
      rw [hrb, hrc]
      rcases lt_or_gt_of_ne hr₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hr₂ with h2 | h2
      · have hneg1 : r₁ • (ν v₁ - ν u₁) = (-r₁) • -(ν v₁ - ν u₁) := by
          rw [smul_neg, neg_smul, neg_neg]
        have hneg2 : r₂ • (ν v₂ - ν u₂) = (-r₂) • -(ν v₂ - ν u₂) := by
          rw [smul_neg, neg_smul, neg_neg]
        rw [hneg1, hneg2, angle_smul_left_of_pos (neg_pos.mpr h1),
          angle_smul_right_of_pos (neg_pos.mpr h2), InnerProductGeometry.angle_neg_neg]
        exact min_le_left _ _
      · have hneg1 : r₁ • (ν v₁ - ν u₁) = (-r₁) • -(ν v₁ - ν u₁) := by
          rw [smul_neg, neg_smul, neg_neg]
        rw [hneg1, angle_smul_left_of_pos (neg_pos.mpr h1), angle_smul_right_of_pos h2,
          InnerProductGeometry.angle_neg_left]
        exact min_le_right _ _
      · have hneg2 : r₂ • (ν v₂ - ν u₂) = (-r₂) • -(ν v₂ - ν u₂) := by
          rw [smul_neg, neg_smul, neg_neg]
        rw [hneg2, angle_smul_left_of_pos h1, angle_smul_right_of_pos (neg_pos.mpr h2),
          InnerProductGeometry.angle_neg_right]
        exact min_le_right _ _
      · rw [angle_smul_left_of_pos h1, angle_smul_right_of_pos h2]
        exact min_le_left _ _

/-- Every crossing vertex `Sum.inr p` in `P(D)` has degree `4` when `TAR > 60°`, with two pairs
of collinear opposite neighbors (`p ∈ openSegment a₁ b₁` and `p ∈ openSegment a₂ b₂`). -/
theorem planarized_crossing_degree_four [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    (p : ↥(CrossingPoints G ν)) :
    ∃ (a₁ b₁ a₂ b₂ : PlanarizedVert G ν),
      (a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₂ ≠ b₂) ∧
      (∀ x : PlanarizedVert G ν,
        (planarizedGraph G ν).Adj (Sum.inr p) x ↔ x = a₁ ∨ x = b₁ ∨ x = a₂ ∨ x = b₂) ∧
      p.1 ∈ openSegment ℝ (planarizedPos G ν a₁) (planarizedPos G ν b₁) ∧
      p.1 ∈ openSegment ℝ (planarizedPos G ν a₂) (planarizedPos G ν b₂) := by
  classical
  have ht0 : 0 < totalAngularResolution G ν := lt_trans (by positivity) ht
  obtain ⟨e₁, e₂, he₁, he₂, hne_e, hiff⟩ := crossingPoint_unique_pair hD ht p.2
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have h1 : G.Adj u₁ v₁ := he₁
  have h2 : G.Adj u₂ v₂ := he₂
  have hp1 : p.1 ∈ openSegment ℝ (ν u₁) (ν v₁) := (hiff u₁ v₁ h1).mpr (Or.inl rfl)
  have hp2 : p.1 ∈ openSegment ℝ (ν u₂) (ν v₂) := (hiff u₂ v₂ h2).mpr (Or.inr rfl)
  -- Helper: along an edge `u v` containing `p` in its open segment, `Sum.inr p` has exactly
  -- two neighbors on `segment ℝ (ν u) (ν v)`, lying on opposite sides of `p`.
  have htwo_on_edge : ∀ {u v : V} (huv : G.Adj u v), p.1 ∈ openSegment ℝ (ν u) (ν v) →
      ∃ a b : PlanarizedVert G ν, a ≠ b ∧
        planarizedPos G ν a ∈ segment ℝ (ν u) (ν v) ∧
        planarizedPos G ν b ∈ segment ℝ (ν u) (ν v) ∧
        p.1 ∈ openSegment ℝ (planarizedPos G ν a) (planarizedPos G ν b) ∧
        (∀ x : PlanarizedVert G ν,
          (planarizedGraph G ν).Adj (Sum.inr p) x ∧
            planarizedPos G ν x ∈ segment ℝ (ν u) (ν v) ↔ x = a ∨ x = b) := by
    intro u v huv hp_open
    let S := edgeParams hD ht0 u v
    let n := S.card
    let iso : Fin n ≃o S := S.orderIsoOfFin rfl
    have h0_mem : (0 : ℝ) ∈ S := (mem_edgeParams_iff hD ht0 huv).mpr (Or.inl rfl)
    have h1_mem : (1 : ℝ) ∈ S := (mem_edgeParams_iff hD ht0 huv).mpr (Or.inr (Or.inl rfl))
    have hp_open' := hp_open
    rw [openSegment_eq_image_lineMap] at hp_open'
    obtain ⟨tp, htp_ioo, htp_eq⟩ := hp_open'
    have htp_mem : tp ∈ S :=
      (mem_edgeParams_iff hD ht0 huv).mpr (Or.inr (Or.inr ⟨htp_ioo, htp_eq.symm ▸ p.2⟩))
    let k : Fin n := iso.symm ⟨tp, htp_mem⟩
    have hk_eq : (iso k).1 = tp := by simp [k]
    have hk_pos : 0 < k.1 := by
      have h0_lt : (iso (iso.symm ⟨0, h0_mem⟩)).1 < (iso k).1 := by
        simpa [hk_eq] using htp_ioo.1
      have hlt_f : iso.symm ⟨0, h0_mem⟩ < k := by
        by_contra hle; push Not at hle
        have hm : (iso k).1 ≤ (iso (iso.symm ⟨0, h0_mem⟩)).1 := iso.monotone hle
        linarith
      simp only [Fin.lt_def] at hlt_f; omega
    have hk_lt : k.1 + 1 < n := by
      have hlt_1 : (iso k).1 < (iso (iso.symm ⟨1, h1_mem⟩)).1 := by
        simpa [hk_eq] using htp_ioo.2
      have hlt_f : k < iso.symm ⟨1, h1_mem⟩ := by
        by_contra hle; push Not at hle
        have hm : (iso (iso.symm ⟨1, h1_mem⟩)).1 ≤ (iso k).1 := iso.monotone hle
        linarith
      have hlt2 := (iso.symm ⟨1, h1_mem⟩).2
      simp only [Fin.lt_def] at hlt_f; omega
    obtain ⟨ha_icc, a, ha⟩ := edgeParams_mem_Icc hD ht0 huv (iso ⟨k.1 - 1, by omega⟩).2
    obtain ⟨hb_icc, b, hb⟩ := edgeParams_mem_Icc hD ht0 huv (iso ⟨k.1 + 1, hk_lt⟩).2
    have hlt_ap : (iso ⟨k.1 - 1, by omega⟩).1 < tp :=
      (show (iso ⟨k.1 - 1, by omega⟩).1 < (iso k).1 from
        iso.strictMono (show (⟨k.1 - 1, by omega⟩ : Fin n) < k by
          simp only [Fin.lt_def]; omega)).trans_eq hk_eq
    have hlt_pb : tp < (iso ⟨k.1 + 1, hk_lt⟩).1 :=
      hk_eq.symm.trans_lt (show (iso k).1 < (iso ⟨k.1 + 1, hk_lt⟩).1 from
        iso.strictMono (show k < ⟨k.1 + 1, hk_lt⟩ by
          simp only [Fin.lt_def]; omega))
    have hne_ab : a ≠ b := fun h ↦ (lt_trans hlt_ap hlt_pb).ne <|
      lineMap_injective_of_ne (hD.1.ne huv.ne) <| by rw [← ha, ← hb, h]
    have hseg_a : planarizedPos G ν a ∈ segment ℝ (ν u) (ν v) := by
      rw [ha, segment_eq_image_lineMap]; exact ⟨_, ha_icc, rfl⟩
    have hseg_b : planarizedPos G ν b ∈ segment ℝ (ν u) (ν v) := by
      rw [hb, segment_eq_image_lineMap]; exact ⟨_, hb_icc, rfl⟩
    have hseg_p : planarizedPos G ν (Sum.inr p) ∈ segment ℝ (ν u) (ν v) :=
      openSegment_subset_segment ℝ _ _ hp_open
    have hadj_a : (planarizedGraph G ν).Adj (Sum.inr p) a := by
      rw [planarized_adj_on_edge_iff hD ht0 huv hseg_p hseg_a]
      refine ⟨tp, (iso ⟨k.1 - 1, by omega⟩).1, htp_mem, (iso ⟨k.1 - 1, by omega⟩).2,
        htp_eq, ha.symm, hlt_ap.ne', fun r hr hrio ↦ ?_⟩
      rw [min_eq_right hlt_ap.le, max_eq_left hlt_ap.le] at hrio
      let j : Fin n := iso.symm ⟨r, hr⟩
      have hj : (iso j).1 = r := by simp [j]
      have h1' : (⟨k.1 - 1, by omega⟩ : Fin n) < j := by
        by_contra hle; push Not at hle
        have hm : (iso j).1 ≤ (iso ⟨k.1 - 1, by omega⟩).1 := iso.monotone hle
        linarith [hrio.1, hj]
      have h2' : j < k := by
        by_contra hle; push Not at hle
        have hm : (iso k).1 ≤ (iso j).1 := iso.monotone hle
        linarith [hrio.2, hj, hk_eq]
      simp only [Fin.lt_def] at h1' h2'; omega
    have hadj_b : (planarizedGraph G ν).Adj (Sum.inr p) b := by
      rw [planarized_adj_on_edge_iff hD ht0 huv hseg_p hseg_b]
      refine ⟨tp, (iso ⟨k.1 + 1, hk_lt⟩).1, htp_mem, (iso ⟨k.1 + 1, hk_lt⟩).2,
        htp_eq, hb.symm, hlt_pb.ne, fun r hr hrio ↦ ?_⟩
      rw [min_eq_left hlt_pb.le, max_eq_right hlt_pb.le] at hrio
      let j : Fin n := iso.symm ⟨r, hr⟩
      have hj : (iso j).1 = r := by simp [j]
      have h1' : k < j := by
        by_contra hle; push Not at hle
        have hm : (iso j).1 ≤ (iso k).1 := iso.monotone hle
        linarith [hrio.1, hj, hk_eq]
      have h2' : j < ⟨k.1 + 1, hk_lt⟩ := by
        by_contra hle; push Not at hle
        have hm : (iso ⟨k.1 + 1, hk_lt⟩).1 ≤ (iso j).1 := iso.monotone hle
        linarith [hrio.2, hj]
      simp only [Fin.lt_def] at h1' h2'; omega
    refine ⟨a, b, hne_ab, hseg_a, hseg_b, ?_, fun x ↦ ?_⟩
    · rw [ha, hb, openSegment_lineMap_eq (lt_trans hlt_ap hlt_pb)]
      exact ⟨tp, ⟨hlt_ap, hlt_pb⟩, htp_eq⟩
    · constructor
      · rintro ⟨hadj_x, hseg_x⟩
        obtain ⟨sp', sx, hsp'_mem, hsx_mem, hsp'_eq, hsx_eq, hne_s, hgap⟩ :=
          (planarized_adj_on_edge_iff hD ht0 huv hseg_p hseg_x).mp hadj_x
        have hsp_eq : sp' = tp :=
          lineMap_injective_of_ne (hD.1.ne huv.ne) (hsp'_eq.trans htp_eq.symm)
        rw [hsp_eq] at hne_s hgap
        let ix : Fin n := iso.symm ⟨sx, hsx_mem⟩
        have hix : (iso ix).1 = sx := by simp [ix]
        rcases lt_or_gt_of_ne hne_s with hlt | hgt
        · right
          have hkx : k < ix := by
            by_contra hle; push Not at hle
            have hm : (iso ix).1 ≤ (iso k).1 := iso.monotone hle
            linarith [hlt, hk_eq, hix]
          have hix_eq : ix = ⟨k.1 + 1, hk_lt⟩ := by
            apply Fin.ext; simp only [Fin.lt_def] at hkx
            by_contra hne_i
            have hlt2 : k.1 + 1 < ix.1 := by simp only at hne_i; omega
            have hmid1 : tp < (iso ⟨k.1 + 1, hk_lt⟩).1 := hlt_pb
            have hmid2 : (iso ⟨k.1 + 1, hk_lt⟩).1 < sx :=
              (show (iso ⟨k.1 + 1, hk_lt⟩).1 < (iso ix).1 from
                iso.strictMono (show (⟨k.1 + 1, hk_lt⟩ : Fin n) < ix by
                  simp only [Fin.lt_def]; exact hlt2)).trans_eq hix
            exact hgap _ (iso ⟨k.1 + 1, hk_lt⟩).2
              (by rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact ⟨hmid1, hmid2⟩)
          exact planarizedPos_injective hD (by rw [← hsx_eq, ← hix, hix_eq, ← hb])
        · left
          have hxk : ix < k := by
            by_contra hle; push Not at hle
            have hm : (iso k).1 ≤ (iso ix).1 := iso.monotone hle
            linarith [hgt, hk_eq, hix]
          have hix_eq : ix = ⟨k.1 - 1, by omega⟩ := by
            apply Fin.ext; simp only [Fin.lt_def] at hxk
            by_contra hne_i
            have hlt2 : ix.1 < k.1 - 1 := by simp only at hne_i; omega
            have hmid1 : sx < (iso ⟨k.1 - 1, by omega⟩).1 :=
              hix.symm.trans_lt (show (iso ix).1 < (iso ⟨k.1 - 1, by omega⟩).1 from
                iso.strictMono (show ix < ⟨k.1 - 1, by omega⟩ by
                  simp only [Fin.lt_def]; exact hlt2))
            have hmid2 : (iso ⟨k.1 - 1, by omega⟩).1 < tp := hlt_ap
            exact hgap _ (iso ⟨k.1 - 1, by omega⟩).2
              (by rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact ⟨hmid1, hmid2⟩)
          exact planarizedPos_injective hD (by rw [← hsx_eq, ← hix, hix_eq, ← ha])
      · rintro (rfl | rfl)
        · exact ⟨hadj_a, hseg_a⟩
        · exact ⟨hadj_b, hseg_b⟩
  obtain ⟨a₁, b₁, hab₁, ha₁_seg, hb₁_seg, hp_ab₁, hiff₁⟩ := htwo_on_edge h1 hp1
  obtain ⟨a₂, b₂, hab₂, ha₂_seg, hb₂_seg, hp_ab₂, hiff₂⟩ := htwo_on_edge h2 hp2
  have hdisj : ∀ x ∈ ({a₁, b₁} : Finset (PlanarizedVert G ν)),
      ∀ y ∈ ({a₂, b₂} : Finset (PlanarizedVert G ν)), x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    have hx1 : planarizedPos G ν x ∈ segment ℝ (ν u₁) (ν v₁) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hx2 : planarizedPos G ν x ∈ segment ℝ (ν u₂) (ν v₂) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hxp : planarizedPos G ν x = p.1 :=
      segment_inter_subsingleton_of_ne hD ht0 h1 h2 hne_e hx1 hx2
        (openSegment_subset_segment ℝ _ _ hp1) (openSegment_subset_segment ℝ _ _ hp2)
    have hxeq : x = Sum.inr p := planarizedPos_injective hD hxp
    have hadj_x : (planarizedGraph G ν).Adj (Sum.inr p) x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact ((hiff₁ x).mpr hx).1
    exact hadj_x.1 hxeq.symm
  have hdist : a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₂ ≠ b₂ :=
    ⟨hab₁, hdisj a₁ (by simp) a₂ (by simp), hdisj a₁ (by simp) b₂ (by simp),
      hdisj b₁ (by simp) a₂ (by simp), hdisj b₁ (by simp) b₂ (by simp), hab₂⟩
  refine ⟨a₁, b₁, a₂, b₂, hdist, fun x ↦ ?_, hp_ab₁, hp_ab₂⟩
  constructor
  · intro hadj
    rcases hadj.2.1 with ⟨u, v, huv, hp_seg, hx_seg⟩
    have hp_open : p.1 ∈ openSegment ℝ (ν u) (ν v) := by
      rw [segment_eq_image_lineMap] at hp_seg
      obtain ⟨s, hs, hseq⟩ := hp_seg
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · exfalso
        exact Sum.inl_ne_inr (planarizedPos_injective hD (by simpa [planarizedPos] using hseq))
      · rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · exfalso
          exact Sum.inl_ne_inr (planarizedPos_injective hD (by simpa [planarizedPos] using hseq))
        · rw [openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs0, hs1⟩, hseq⟩
    rcases (hiff u v huv).mp hp_open with heq | heq
    · have hx1 : planarizedPos G ν x ∈ segment ℝ (ν u₁) (ν v₁) := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx_seg
        · rwa [segment_symm]
      rcases (hiff₁ x).mp ⟨hadj, hx1⟩ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hx2 : planarizedPos G ν x ∈ segment ℝ (ν u₂) (ν v₂) := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx_seg
        · rwa [segment_symm]
      rcases (hiff₂ x).mp ⟨hadj, hx2⟩ with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (h | h | h | h)
    · rw [h]; exact ((hiff₁ a₁).mpr (Or.inl rfl)).1
    · rw [h]; exact ((hiff₁ b₁).mpr (Or.inr rfl)).1
    · rw [h]; exact ((hiff₂ a₂).mpr (Or.inl rfl)).1
    · rw [h]; exact ((hiff₂ b₂).mpr (Or.inr rfl)).1

end PlanarizationProperties

end Papers.arxiv_1908_06504

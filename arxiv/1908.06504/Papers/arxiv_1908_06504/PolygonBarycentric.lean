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

public import Papers.arxiv_1908_06504.SimplePolygon

import CslibFrontier.Foundations.Geometry.Polygonal.AngleOrder
import CslibFrontier.Foundations.Geometry.Polygonal.RayParity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin

/-!
# Barycentric Coordinates and Diagonal Escape Lemmas for Simple Polygons

Provides affine barycentric coordinates relative to an oriented corner triangle `△(v, w, u)`, the
universal algebraic escape lemma `exists_hit_side_of_bary`, ear-clipping and diagonal-splitting
disjointness lemmas, and local ray-parity transport along open diagonals, used in
`PolygonAngles.lean` to prove the interior angle sum formula.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Polygonal
open scoped Real

section BarycentricEarClipping

/-- Barycentric weight of vertex `w` for point `z` in triangle `(v, w, u)`. -/
@[expose] noncomputable def baryW (v w u z : ℂ) : ℝ :=
  cross2D (z - v) (u - v) / cross2D (w - v) (u - v)

/-- Barycentric weight of vertex `u` for point `z` in triangle `(v, w, u)`. -/
@[expose] noncomputable def baryU (v w u z : ℂ) : ℝ :=
  cross2D (w - v) (z - v) / cross2D (w - v) (u - v)

/-- Barycentric weight of vertex `v` for point `z` in triangle `(v, w, u)`. -/
@[expose] noncomputable def baryV (v w u z : ℂ) : ℝ :=
  1 - baryW v w u z - baryU v w u z

/-- Expansion of the barycentric weight `baryV`. -/
theorem baryV_eq_one_sub (v w u z : ℂ) :
    baryV v w u z = 1 - baryW v w u z - baryU v w u z := rfl

/-- Closed triangle spanned by `(v, w, u)` in terms of nonnegative barycentric weights. -/
@[expose] def closedTri (v w u : ℂ) : Set ℂ :=
  {z | 0 ≤ baryV v w u z ∧ 0 ≤ baryW v w u z ∧ 0 ≤ baryU v w u z}

theorem bary_reconstruct {v w u : ℂ} (hD : cross2D (w - v) (u - v) ≠ 0) (z : ℂ) :
    v + baryW v w u z • (w - v) + baryU v w u z • (u - v) = z := by
  apply Complex.ext
  · simp only [baryW, baryU, Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hD]
    simp only [cross2D_eq_re_im, Complex.sub_re, Complex.sub_im]
    ring
  · simp only [baryW, baryU, Complex.add_im, Complex.sub_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp [hD]
    simp only [cross2D_eq_re_im, Complex.sub_re, Complex.sub_im]
    ring

theorem baryW_lineMap (v w u a b : ℂ) (t : ℝ) :
    baryW v w u (AffineMap.lineMap a b t) = (1 - t) * baryW v w u a + t * baryW v w u b := by
  simp only [baryW, cross2D_eq_re_im, AffineMap.lineMap_apply_module', Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

theorem baryU_lineMap (v w u a b : ℂ) (t : ℝ) :
    baryU v w u (AffineMap.lineMap a b t) = (1 - t) * baryU v w u a + t * baryU v w u b := by
  simp only [baryU, cross2D_eq_re_im, AffineMap.lineMap_apply_module', Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

theorem baryV_lineMap (v w u a b : ℂ) (t : ℝ) :
    baryV v w u (AffineMap.lineMap a b t) = (1 - t) * baryV v w u a + t * baryV v w u b := by
  simp only [baryV, baryW_lineMap, baryU_lineMap]
  ring

theorem bary_at_v {v w u : ℂ} :
    baryV v w u v = 1 ∧ baryW v w u v = 0 ∧ baryU v w u v = 0 := by
  simp [baryV, baryW, baryU, cross2D_eq_re_im]

theorem bary_at_w {v w u : ℂ} (hD : cross2D (w - v) (u - v) ≠ 0) :
    baryV v w u w = 0 ∧ baryW v w u w = 1 ∧ baryU v w u w = 0 := by
  have h1 : baryW v w u w = 1 := div_self hD
  have h2 : baryU v w u w = 0 := by simp [baryU, cross2D_self]
  exact ⟨by simp [baryV, h1, h2], h1, h2⟩

theorem bary_at_u {v w u : ℂ} (hD : cross2D (w - v) (u - v) ≠ 0) :
    baryV v w u u = 0 ∧ baryW v w u u = 0 ∧ baryU v w u u = 1 := by
  have h1 : baryW v w u u = 0 := by simp [baryW, cross2D_self]
  have h2 : baryU v w u u = 1 := div_self hD
  exact ⟨by simp [baryV, h1, h2], h1, h2⟩

theorem mem_segment_vw_of_bary {v w u z : ℂ} (hD : cross2D (w - v) (u - v) ≠ 0)
    (hV : 0 ≤ baryV v w u z) (hW : 0 ≤ baryW v w u z) (hU : baryU v w u z = 0) :
    z ∈ segment ℝ v w := by
  rw [segment_eq_image_lineMap]
  refine ⟨baryW v w u z, ⟨hW, by unfold baryV at hV; linarith⟩, ?_⟩
  have hr := bary_reconstruct hD z
  rw [hU, zero_smul, add_zero] at hr
  rw [AffineMap.lineMap_apply_module', add_comm, hr]

theorem mem_segment_vu_of_bary {v w u z : ℂ} (hD : cross2D (w - v) (u - v) ≠ 0)
    (hV : 0 ≤ baryV v w u z) (hW : baryW v w u z = 0) (hU : 0 ≤ baryU v w u z) :
    z ∈ segment ℝ v u := by
  rw [segment_eq_image_lineMap]
  refine ⟨baryU v w u z, ⟨hU, by unfold baryV at hV; linarith⟩, ?_⟩
  have hr := bary_reconstruct hD z
  rw [hW, zero_smul, add_zero] at hr
  rw [AffineMap.lineMap_apply_module', add_comm, hr]

theorem bary_of_mem_segment_vw {v w u z : ℂ} (hD : cross2D (w - v) (u - v) ≠ 0)
    (hz : z ∈ segment ℝ v w) :
    0 ≤ baryV v w u z ∧ 0 ≤ baryW v w u z ∧ baryU v w u z = 0 := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  rw [baryV_lineMap, baryW_lineMap, baryU_lineMap]
  obtain ⟨hv1, hv2, hv3⟩ := bary_at_v (v := v) (w := w) (u := u)
  obtain ⟨hw1, hw2, hw3⟩ := bary_at_w hD
  rw [hv1, hv2, hv3, hw1, hw2, hw3]
  exact ⟨by linarith [ht.2], by linarith [ht.1], by ring⟩

theorem bary_of_mem_segment_vu {v w u z : ℂ} (hD : cross2D (w - v) (u - v) ≠ 0)
    (hz : z ∈ segment ℝ v u) :
    0 ≤ baryV v w u z ∧ baryW v w u z = 0 ∧ 0 ≤ baryU v w u z := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  rw [baryV_lineMap, baryW_lineMap, baryU_lineMap]
  obtain ⟨hv1, hv2, hv3⟩ := bary_at_v (v := v) (w := w) (u := u)
  obtain ⟨hu1, hu2, hu3⟩ := bary_at_u hD
  rw [hv1, hv2, hv3, hu1, hu2, hu3]
  exact ⟨by linarith [ht.2], by ring, by linarith [ht.1]⟩

theorem bary_of_mem_openSegment_wu {v w u z : ℂ} (hD : cross2D (w - v) (u - v) ≠ 0)
    (hz : z ∈ openSegment ℝ w u) :
    baryV v w u z = 0 ∧ 0 < baryW v w u z ∧ 0 < baryU v w u z := by
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  rw [baryV_lineMap, baryW_lineMap, baryU_lineMap]
  obtain ⟨hw1, hw2, hw3⟩ := bary_at_w hD
  obtain ⟨hu1, hu2, hu3⟩ := bary_at_u hD
  rw [hw1, hw2, hw3, hu1, hu2, hu3]
  exact ⟨by ring, by linarith [ht.2], by linarith [ht.1]⟩

/-- Universal algebraic escape lemma: if `x` lies in `closedTri v w u` with strictly positive
`baryW` and `baryU`, and `a` has `baryV a > 0` while lying outside `closedTri v w u`, then the open
segment `(x, a)` hits either `segment ℝ v w` or `segment ℝ v u`. -/
theorem exists_hit_side_of_bary {v w u x a : ℂ} (hD : cross2D (w - v) (u - v) ≠ 0)
    (hxV : 0 ≤ baryV v w u x) (hxW : 0 < baryW v w u x) (hxU : 0 < baryU v w u x)
    (haV : 0 < baryV v w u a) (haOut : baryW v w u a < 0 ∨ baryU v w u a < 0) :
    ∃ y ∈ openSegment ℝ x a, y ∈ segment ℝ v w ∨ y ∈ segment ℝ v u := by
  let sW : ℝ := if baryW v w u a < 0 then baryW v w u x / (baryW v w u x - baryW v w u a) else 2
  let sU : ℝ := if baryU v w u a < 0 then baryU v w u x / (baryU v w u x - baryU v w u a) else 2
  let s : ℝ := min sW sU
  have hsW_pos : 0 < sW := by
    dsimp only [sW]; split_ifs with h
    · exact div_pos hxW (by linarith)
    · norm_num
  have hsU_pos : 0 < sU := by
    dsimp only [sU]; split_ifs with h
    · exact div_pos hxU (by linarith)
    · norm_num
  have hs_pos : 0 < s := lt_min hsW_pos hsU_pos
  have hs_lt1 : s < 1 := by
    rcases haOut with hW | hU
    · refine (min_le_left sW sU).trans_lt ?_
      simp only [sW, hW, ↓reduceIte, div_lt_one (by linarith : 0 < baryW v w u x - baryW v w u a)]
      linarith
    · refine (min_le_right sW sU).trans_lt ?_
      simp only [sU, hU, ↓reduceIte, div_lt_one (by linarith : 0 < baryU v w u x - baryU v w u a)]
      linarith
  let y := AffineMap.lineMap x a s
  have hy_open : y ∈ openSegment ℝ x a := lineMap_mem_openSegment ℝ x a ⟨hs_pos, hs_lt1⟩
  have hyV : 0 ≤ baryV v w u y := by
    rw [baryV_lineMap]; nlinarith
  have hyW_nonneg : 0 ≤ baryW v w u y := by
    rw [baryW_lineMap]
    by_cases hW : baryW v w u a < 0
    · have hsle : s ≤ baryW v w u x / (baryW v w u x - baryW v w u a) :=
        (min_le_left sW sU).trans_eq (by simp only [sW, hW, ↓reduceIte])
      have hden : 0 < baryW v w u x - baryW v w u a := by linarith
      have hmul := (le_div_iff₀ hden).mp hsle
      linarith
    · push Not at hW; nlinarith
  have hyU_nonneg : 0 ≤ baryU v w u y := by
    rw [baryU_lineMap]
    by_cases hU : baryU v w u a < 0
    · have hsle : s ≤ baryU v w u x / (baryU v w u x - baryU v w u a) :=
        (min_le_right sW sU).trans_eq (by simp only [sU, hU, ↓reduceIte])
      have hden : 0 < baryU v w u x - baryU v w u a := by linarith
      have hmul := (le_div_iff₀ hden).mp hsle
      linarith
    · push Not at hU; nlinarith
  refine ⟨y, hy_open, ?_⟩
  rcases min_cases sW sU with ⟨hs_eq, _⟩ | ⟨hs_eq, _⟩
  · right
    have hW : baryW v w u a < 0 := by
      by_contra h
      have : sW = 2 := by simp only [sW, h, ↓reduceIte]
      linarith
    have hyW0 : baryW v w u y = 0 := by
      rw [baryW_lineMap]
      have hs' : s = baryW v w u x / (baryW v w u x - baryW v w u a) :=
        hs_eq.trans (by simp only [sW, hW, ↓reduceIte])
      rw [hs']
      have hden : baryW v w u x - baryW v w u a ≠ 0 := by linarith
      field_simp [hden]; ring
    exact mem_segment_vu_of_bary hD hyV hyW0 hyU_nonneg
  · left
    have hU : baryU v w u a < 0 := by
      by_contra h
      have : sU = 2 := by simp only [sU, h, ↓reduceIte]
      linarith
    have hyU0 : baryU v w u y = 0 := by
      rw [baryU_lineMap]
      have hs' : s = baryU v w u x / (baryU v w u x - baryU v w u a) :=
        hs_eq.trans (by simp only [sU, hU, ↓reduceIte])
      rw [hs']
      have hden : baryU v w u x - baryU v w u a ≠ 0 := by linarith
      field_simp [hden]; ring
    exact mem_segment_vw_of_bary hD hyV hyW_nonneg hyU0

theorem openSegment_subset_openSegment_of_mem {a b x y : ℂ}
    (hx : x ∈ openSegment ℝ a b) (hy : y ∈ openSegment ℝ x a ∨ y ∈ openSegment ℝ x b) :
    y ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image_lineMap] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  rcases hy with hy | hy
  · rw [openSegment_eq_image_lineMap] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    refine ⟨(1 - s) * t, ⟨by nlinarith [ht.1, ht.2, hs.1, hs.2],
      by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module', smul_add, smul_sub, smul_smul]
    module
  · rw [openSegment_eq_image_lineMap] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    refine ⟨(1 - s) * t + s, ⟨by nlinarith [ht.1, ht.2, hs.1, hs.2],
      by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module', smul_add, smul_sub, smul_smul]
    module

/-- Helper: if `x ∈ segment ℝ a b` has `x ≠ a` and `x ≠ b`, then `x ∈ openSegment ℝ a b`. -/
theorem mem_openSegment_of_mem_segment_ne {a b x : ℂ} (hx : x ∈ segment ℝ a b)
    (ha : x ≠ a) (hb : x ≠ b) : x ∈ openSegment ℝ a b := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ ha (by simp [← h])
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h ↦ hb (by simp [h])
  exact lineMap_mem_openSegment ℝ a b ⟨ht0, ht1⟩

theorem fin_zero_next {p : ℕ} (hp : 3 ≤ p) :
    finRotate p ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  apply Fin.ext
  rw [val_finRotate (by omega)]
  simp [Nat.mod_eq_of_lt (by omega : 1 < p)]

theorem fin_last_next {p : ℕ} (hp : 3 ≤ p) :
    finRotate p ⟨p - 1, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [val_finRotate (by omega)]
  rw [show p - 1 + 1 = p by omega, Nat.mod_self]

theorem fin_zero_prev {p : ℕ} (hp : 3 ≤ p) :
    (finRotate p).symm ⟨0, by omega⟩ = ⟨p - 1, by omega⟩ :=
  ((finRotate p).symm_apply_eq).mpr (fin_last_next hp).symm

/-- Case A diagonal-disjointness: if no vertex `Q k` (`2 ≤ k ≤ p - 2`) lies in `closedTri v w u`,
then every interior point `x` with `baryV x ≥ 0`, `baryW x > 0`, `baryU x > 0` misses every
closed edge of `Q`. -/
theorem notMem_edge_of_no_vert_in_closedTri {p : ℕ} {Q : Fin p → ℂ}
    (hQ : IsSimplePolygon Q) (hp4 : 4 ≤ p)
    (hD : 0 < cross2D (Q ⟨1, by omega⟩ - Q ⟨0, by omega⟩)
      (Q ⟨p - 1, by omega⟩ - Q ⟨0, by omega⟩))
    (hempty : ∀ j : Fin p, j.1 ≠ 0 → j.1 ≠ 1 → j.1 ≠ p - 1 →
      Q j ∉ closedTri (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q ⟨p - 1, by omega⟩))
    {x : ℂ} (hxV : 0 ≤ baryV (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q ⟨p - 1, by omega⟩) x)
    (hxW : 0 < baryW (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q ⟨p - 1, by omega⟩) x)
    (hxU : 0 < baryU (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q ⟨p - 1, by omega⟩) x)
    (j : Fin p) : x ∉ segment ℝ (Q j) (Q (finRotate p j)) := by
  set i0 : Fin p := ⟨0, by omega⟩
  set i1 : Fin p := ⟨1, by omega⟩
  set il : Fin p := ⟨p - 1, by omega⟩
  set v := Q i0; set w := Q i1; set u := Q il
  have hDne : cross2D (w - v) (u - v) ≠ 0 := hD.ne'
  intro hx_seg
  have hj0 : j ≠ i0 := by
    intro h; subst h
    rw [fin_zero_next (by omega)] at hx_seg
    exact hxU.ne' (bary_of_mem_segment_vw hDne hx_seg).2.2
  have hjl : j ≠ il := by
    intro h; subst h
    rw [fin_last_next (by omega), segment_symm] at hx_seg
    exact hxW.ne' (bary_of_mem_segment_vu hDne hx_seg).2.1
  have hrot_ne0 : finRotate p j ≠ i0 :=
    fun h ↦ hjl ((finRotate p).injective (h.trans (fin_last_next (by omega)).symm))
  have hx_ne_v : x ≠ v := by
    intro h; subst h; exact hxW.ne' bary_at_v.2.1
  have hx_ne_w : x ≠ w := by
    intro h; subst h; exact hxU.ne' (bary_at_w hDne).2.2
  have hx_ne_u : x ≠ u := by
    intro h; subst h; exact hxW.ne' (bary_at_u hDne).2.1
  have hx_tri : x ∈ closedTri v w u := ⟨hxV, hxW.le, hxU.le⟩
  have hx_ne_a : x ≠ Q j := by
    intro heq
    have hj1 : j.1 ≠ 1 := fun h ↦ hx_ne_w (heq.trans (congrArg Q (Fin.ext h)))
    exact hempty j (fun h ↦ hj0 (Fin.ext h)) hj1 (fun h ↦ hjl (Fin.ext h)) (heq ▸ hx_tri)
  have hx_ne_b : x ≠ Q (finRotate p j) := by
    intro heq
    have h1 : (finRotate p j).1 ≠ 1 := fun h ↦ hx_ne_w (heq.trans (congrArg Q (Fin.ext h)))
    have hl : (finRotate p j).1 ≠ p - 1 := fun h ↦ hx_ne_u (heq.trans (congrArg Q (Fin.ext h)))
    exact hempty (finRotate p j) (fun h ↦ hrot_ne0 (Fin.ext h)) h1 hl (heq ▸ hx_tri)
  have hx_open : x ∈ openSegment ℝ (Q j) (Q (finRotate p j)) :=
    mem_openSegment_of_mem_segment_ne hx_seg hx_ne_a hx_ne_b
  -- Check whether either endpoint of edge `j` has `baryV > 0`.
  have hnot_both_le0 : 0 < baryV v w u (Q j) ∨ 0 < baryV v w u (Q (finRotate p j)) := by
    by_contra hno
    push Not at hno
    have hx_open' := hx_open
    rw [openSegment_eq_image_lineMap] at hx_open'
    obtain ⟨t, ht, htx⟩ := hx_open'
    have hbV : baryV v w u x =
      (1 - t) * baryV v w u (Q j) + t * baryV v w u (Q (finRotate p j)) := by
      rw [← htx, baryV_lineMap]
    have ha0 : baryV v w u (Q j) = 0 := by nlinarith [ht.1, ht.2, hno.1, hno.2, hxV]
    have hb0 : baryV v w u (Q (finRotate p j)) = 0 := by nlinarith [ht.1, ht.2, hno.1, hno.2, hxV]
    -- Both endpoints lie on the line `w u` (`baryV = 0`), so `baryW + baryU = 1`.
    -- Since `x ∈ openSegment (Q j) (Q (j+1))` has `baryW x ∈ (0, 1)`, one of `w, u` lies in the
    -- closed segment `[Q j, Q (j+1)]`, or one endpoint lies in `[w, u] ⊆ closedTri`.
    have hsum_a : baryW v w u (Q j) + baryU v w u (Q j) = 1 := by unfold baryV at ha0; linarith
    have hsum_b : baryW v w u (Q (finRotate p j)) + baryU v w u (Q (finRotate p j)) = 1 := by
      unfold baryV at hb0; linarith
    have hnot_in_01 : ∀ k : Fin p, k ≠ i0 → k ≠ i1 → k ≠ il → baryV v w u (Q k) = 0 →
        baryW v w u (Q k) < 0 ∨ 1 < baryW v w u (Q k) := by
      intro k hk0 hk1 hkl hkV
      by_contra h
      push Not at h
      have hU : 0 ≤ baryU v w u (Q k) := by unfold baryV at hkV; linarith
      exact hempty k (fun h0 ↦ hk0 (Fin.ext h0)) (fun h1 ↦ hk1 (Fin.ext h1))
        (fun hl ↦ hkl (Fin.ext hl)) ⟨hkV.ge, h.1, hU⟩
    -- At `w`: `baryW = 1`; at `u`: `baryW = 0`.
    have hmem_of_bw {z : ℂ} (hzV : baryV v w u z = 0)
        (hbetween : (baryW v w u (Q j) ≤ baryW v w u z ∧
          baryW v w u z ≤ baryW v w u (Q (finRotate p j))) ∨
          (baryW v w u (Q (finRotate p j)) ≤ baryW v w u z ∧ baryW v w u z ≤ baryW v w u (Q j)))
        (hne_bw : baryW v w u (Q j) ≠ baryW v w u (Q (finRotate p j))) :
        z ∈ segment ℝ (Q j) (Q (finRotate p j)) := by
      let s := (baryW v w u z - baryW v w u (Q j)) /
        (baryW v w u (Q (finRotate p j)) - baryW v w u (Q j))
      have hs0 : 0 ≤ s := by
        dsimp only [s]
        rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_nonneg (by linarith) (by linarith)
        · exact div_nonneg_of_nonpos (by linarith) (by linarith)
      have hs1 : s ≤ 1 := by
        dsimp only [s]
        rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hpos : 0 < baryW v w u (Q (finRotate p j)) - baryW v w u (Q j) :=
            sub_pos.mpr (lt_of_le_of_ne (h1.trans h2) hne_bw)
          exact (div_le_one hpos).mpr (by linarith)
        · have hneg : baryW v w u (Q (finRotate p j)) - baryW v w u (Q j) < 0 :=
            sub_neg.mpr (lt_of_le_of_ne (h1.trans h2) hne_bw.symm)
          rw [div_le_iff_of_neg hneg]; linarith
      rw [segment_eq_image_lineMap]
      refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
      have hbw_eq : baryW v w u (AffineMap.lineMap (Q j) (Q (finRotate p j)) s) =
        baryW v w u z := by
        rw [baryW_lineMap]; dsimp only [s]
        have hd : baryW v w u (Q (finRotate p j)) - baryW v w u (Q j) ≠ 0 :=
          sub_ne_zero.mpr hne_bw.symm
        field_simp [hd]; ring
      have hbv_eq : baryV v w u (AffineMap.lineMap (Q j) (Q (finRotate p j)) s) = 0 := by
        rw [baryV_lineMap, ha0, hb0]; ring
      have hbu_eq : baryU v w u (AffineMap.lineMap (Q j) (Q (finRotate p j)) s) =
        baryU v w u z := by
        unfold baryV at hbv_eq hzV; linarith
      rw [← bary_reconstruct hDne (AffineMap.lineMap (Q j) (Q (finRotate p j)) s),
        ← bary_reconstruct hDne z, hbw_eq, hbu_eq]
    have hxW1 : baryW v w u x < 1 := by unfold baryV at hxV; linarith
    have hbw_x : baryW v w u x =
      (1 - t) * baryW v w u (Q j) + t * baryW v w u (Q (finRotate p j)) := by
      rw [← htx, baryW_lineMap]
    have hne_bw : baryW v w u (Q j) ≠ baryW v w u (Q (finRotate p j)) := by
      intro heq
      have hbu_eq : baryU v w u (Q j) = baryU v w u (Q (finRotate p j)) := by linarith
      have hQeq : Q j = Q (finRotate p j) := by
        rw [← bary_reconstruct hDne (Q j), ← bary_reconstruct hDne (Q (finRotate p j)), heq, hbu_eq]
      exact finRotate_ne_self (by omega) j (hQ.2.1 hQeq).symm
    -- Case split on whether `j = i1` (`Q j = w`) or `finRotate p j = il` (`Q (j+1) = u`).
    by_cases hj1 : j = i1
    · subst hj1
      have hrot_ne1 : finRotate p i1 ≠ i1 := finRotate_ne_self (by omega) i1
      have hrot_nel : finRotate p i1 ≠ il := by
        intro h
        have hv := (val_finRotate (by omega) i1).symm.trans (congrArg Fin.val h)
        simp only [i1, il] at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hbW_a : baryW v w u (Q i1) = 1 := (bary_at_w hDne).2.1
      rcases hnot_in_01 (finRotate p i1) hrot_ne0 hrot_ne1 hrot_nel hb0 with hlt0 | hgt1
      · exact hQ.vert_notMem_segment (i := i1) (k := il) hjl.symm hrot_nel.symm
          (hmem_of_bw (bary_at_u hDne).1 (Or.inr ⟨hlt0.le.trans (bary_at_u hDne).2.1.ge,
            (bary_at_u hDne).2.1.le.trans (by linarith)⟩) hne_bw)
      · nlinarith [ht.1, ht.2, hxW1]
    · by_cases hrot_l : finRotate p j = il
      · have hja_nel : j ≠ il := hjl
        have hbW_b : baryW v w u (Q (finRotate p j)) = 0 := by
          rw [hrot_l]; exact (bary_at_u hDne).2.1
        rcases hnot_in_01 j hj0 hj1 hja_nel ha0 with hlt0 | hgt1
        · nlinarith [ht.1, ht.2, hxW]
        · have hrot_ne1 : finRotate p j ≠ i1 := by
            rw [hrot_l]; intro h; have := congrArg Fin.val h; simp only [i1, il] at this; omega
          exact hQ.vert_notMem_segment (i := j) (k := i1) (Ne.symm hj1) hrot_ne1.symm
            (hmem_of_bw (bary_at_w hDne).1 (Or.inr ⟨by rw [hbW_b, (bary_at_w hDne).2.1]; norm_num,
              by rw [(bary_at_w hDne).2.1]; linarith⟩) hne_bw)
      · have hrot_ne1 : finRotate p j ≠ i1 :=
        fun h ↦ hj0 ((finRotate p).injective (h.trans (fin_zero_next (by omega)).symm))
        rcases hnot_in_01 j hj0 hj1 hjl ha0 with ha_lt | ha_gt <;>
          rcases hnot_in_01 (finRotate p j) hrot_ne0 hrot_ne1 hrot_l hb0 with hb_lt | hb_gt
        · nlinarith [ht.1, ht.2, hxW]
        · exact hQ.vert_notMem_segment (i := j) (k := i1) (Ne.symm hj1) hrot_ne1.symm
            (hmem_of_bw (bary_at_w hDne).1 (Or.inl ⟨by rw [(bary_at_w hDne).2.1]; linarith,
              by rw [(bary_at_w hDne).2.1]; linarith⟩) hne_bw)
        · exact hQ.vert_notMem_segment (i := j) (k := i1) (Ne.symm hj1) hrot_ne1.symm
            (hmem_of_bw (bary_at_w hDne).1 (Or.inr ⟨by rw [(bary_at_w hDne).2.1]; linarith,
              by rw [(bary_at_w hDne).2.1]; linarith⟩) hne_bw)
        · nlinarith [ht.1, ht.2, hxW1]
  -- Now some endpoint `a ∈ {Q j, Q (finRotate p j)}` has `baryV a > 0`.
  have hcontra : ∀ (k : Fin p), k ≠ i0 → 0 < baryV v w u (Q k) →
      (Q k = Q j ∨ Q k = Q (finRotate p j)) → False := by
    intro k hk0 hkV hkeq
    have hk1 : k.1 ≠ 1 := fun h ↦ by
      have : Q k = w := congrArg Q (Fin.ext h)
      rw [this, (bary_at_w hDne).1] at hkV; exact lt_irrefl 0 hkV
    have hkl : k.1 ≠ p - 1 := fun h ↦ by
      have : Q k = u := congrArg Q (Fin.ext h)
      rw [this, (bary_at_u hDne).1] at hkV; exact lt_irrefl 0 hkV
    have hkOut : baryW v w u (Q k) < 0 ∨ baryU v w u (Q k) < 0 := by
      by_contra h; push Not at h
      exact hempty k (fun h0 ↦ hk0 (Fin.ext h0)) hk1 hkl ⟨hkV.le, h.1, h.2⟩
    obtain ⟨y, hy_open, hy_side⟩ := exists_hit_side_of_bary hDne hxV hxW hxU hkV hkOut
    have hy_in_edge : y ∈ openSegment ℝ (Q j) (Q (finRotate p j)) :=
      openSegment_subset_openSegment_of_mem hx_open
        (by rcases hkeq with h | h <;> rw [← h] <;> simp [hy_open])
    rcases hy_side with hy_vw | hy_vu
    · have hdisj := hQ.2.2 j i0 hj0
      rw [fin_zero_next (by omega)] at hdisj
      have : y ∈ openSegment ℝ (Q j) (Q (finRotate p j)) ∩ segment ℝ v w := ⟨hy_in_edge, hy_vw⟩
      rw [hdisj] at this; exact this
    · have hdisj := hQ.2.2 j il hjl
      rw [fin_last_next (by omega), segment_symm] at hdisj
      have : y ∈ openSegment ℝ (Q j) (Q (finRotate p j)) ∩ segment ℝ v u := ⟨hy_in_edge, hy_vu⟩
      rw [hdisj] at this; exact this
  rcases hnot_both_le0 with haV | hbV
  · exact hcontra j hj0 haV (Or.inl rfl)
  · exact hcontra (finRotate p j) hrot_ne0 hbV (Or.inr rfl)

/-- Case B diagonal-disjointness: if `jStar` (`2 ≤ jStar ≤ p - 2`) maximizes `baryV` among vertices
in `closedTri v w u`, then `openSegment ℝ (Q 0) (Q jStar)` misses every closed edge of `Q`. -/
theorem openSegment_vz_disjoint_of_max_baryV {p : ℕ} {Q : Fin p → ℂ}
    (hQ : IsSimplePolygon Q) (hp4 : 4 ≤ p)
    (hD : 0 < cross2D (Q ⟨1, by omega⟩ - Q ⟨0, by omega⟩)
      (Q ⟨p - 1, by omega⟩ - Q ⟨0, by omega⟩))
    {jStar : Fin p} (hj0 : jStar.1 ≠ 0) (hj1 : jStar.1 ≠ 1) (hjl : jStar.1 ≠ p - 1)
    (hjTri : Q jStar ∈ closedTri (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q ⟨p - 1, by omega⟩))
    (hjMax : ∀ k : Fin p, k.1 ≠ 0 → k.1 ≠ 1 → k.1 ≠ p - 1 →
      Q k ∈ closedTri (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q ⟨p - 1, by omega⟩) →
      baryV (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q ⟨p - 1, by omega⟩) (Q k) ≤
        baryV (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q ⟨p - 1, by omega⟩) (Q jStar)) :
    (0 < baryW (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q ⟨p - 1, by omega⟩) (Q jStar) ∧
      0 < baryU (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) (Q ⟨p - 1, by omega⟩) (Q jStar)) ∧
    ∀ j : Fin p, Disjoint (openSegment ℝ (Q ⟨0, by omega⟩) (Q jStar))
      (segment ℝ (Q j) (Q (finRotate p j))) := by
  set i0 : Fin p := ⟨0, by omega⟩
  set i1 : Fin p := ⟨1, by omega⟩
  set il : Fin p := ⟨p - 1, by omega⟩
  set v := Q i0; set w := Q i1; set u := Q il; set z := Q jStar
  have hDne : cross2D (w - v) (u - v) ≠ 0 := hD.ne'
  have hzW : 0 < baryW v w u z := by
    refine lt_of_le_of_ne hjTri.2.1 fun h0 ↦ ?_
    have hmem : z ∈ segment ℝ v u := mem_segment_vu_of_bary hDne hjTri.1 h0.symm hjTri.2.2
    rw [segment_symm] at hmem
    have hns := hQ.vert_notMem_segment (i := il) (k := jStar)
      (fun h ↦ hjl (congrArg Fin.val h))
      (by rw [fin_last_next (by omega)]; exact fun h ↦ hj0 (congrArg Fin.val h))
    rw [fin_last_next (by omega)] at hns
    exact hns hmem
  have hzU : 0 < baryU v w u z := by
    refine lt_of_le_of_ne hjTri.2.2 fun h0 ↦ ?_
    have hmem : z ∈ segment ℝ v w := mem_segment_vw_of_bary hDne hjTri.1 hjTri.2.1 h0.symm
    have hns := hQ.vert_notMem_segment (i := i0) (k := jStar)
      (fun h ↦ hj0 (congrArg Fin.val h))
      (by rw [fin_zero_next (by omega)]; exact fun h ↦ hj1 (congrArg Fin.val h))
    rw [fin_zero_next (by omega)] at hns
    exact hns hmem
  refine ⟨⟨hzW, hzU⟩, fun j ↦ Set.disjoint_left.mpr fun x hx_vz hx_seg ↦ ?_⟩
  rw [openSegment_eq_image_lineMap] at hx_vz
  obtain ⟨s, hs, rfl⟩ := hx_vz
  have hxV_gt : baryV v w u z < baryV v w u (AffineMap.lineMap v z s) := by
    rw [baryV_lineMap, bary_at_v.1]
    have hzV_lt1 : baryV v w u z < 1 := by unfold baryV; linarith
    nlinarith [hs.1, hs.2]
  have hxV : 0 < baryV v w u (AffineMap.lineMap v z s) := lt_of_le_of_lt hjTri.1 hxV_gt
  have hxW : 0 < baryW v w u (AffineMap.lineMap v z s) := by
    rw [baryW_lineMap, bary_at_v.2.1]; nlinarith [hs.1, hzW]
  have hxU : 0 < baryU v w u (AffineMap.lineMap v z s) := by
    rw [baryU_lineMap, bary_at_v.2.2]; nlinarith [hs.1, hzU]
  set x := AffineMap.lineMap v z s
  have hj_ne0 : j ≠ i0 := by
    intro h; subst h; rw [fin_zero_next (by omega)] at hx_seg
    exact hxU.ne' (bary_of_mem_segment_vw hDne hx_seg).2.2
  have hj_nel : j ≠ il := by
    intro h; subst h; rw [fin_last_next (by omega), segment_symm] at hx_seg
    exact hxW.ne' (bary_of_mem_segment_vu hDne hx_seg).2.1
  have hrot_ne0 : finRotate p j ≠ i0 := fun h ↦
    hj_nel ((finRotate p).injective (h.trans (fin_last_next (by omega)).symm))
  have hx_ne_vert : ∀ k : Fin p, k ≠ i0 → x ≠ Q k := by
    intro k hk0 heq
    have hk1 : k.1 ≠ 1 := fun h ↦ by
      have : x = w := heq.trans (congrArg Q (Fin.ext h))
      rw [this, (bary_at_w hDne).1] at hxV; exact lt_irrefl 0 hxV
    have hkl : k.1 ≠ p - 1 := fun h ↦ by
      have : x = u := heq.trans (congrArg Q (Fin.ext h))
      rw [this, (bary_at_u hDne).1] at hxV; exact lt_irrefl 0 hxV
    have hle := hjMax k (fun h ↦ hk0 (Fin.ext h)) hk1 hkl (heq ▸ ⟨hxV.le, hxW.le, hxU.le⟩)
    rw [← heq] at hle; linarith
  have hx_open : x ∈ openSegment ℝ (Q j) (Q (finRotate p j)) :=
    mem_openSegment_of_mem_segment_ne hx_seg (hx_ne_vert j hj_ne0)
      (hx_ne_vert (finRotate p j) hrot_ne0)
  have hx_open' := hx_open
  rw [openSegment_eq_image_lineMap] at hx_open'
  obtain ⟨t, ht, htx⟩ := hx_open'
  have hbV_eq : baryV v w u x =
    (1 - t) * baryV v w u (Q j) + t * baryV v w u (Q (finRotate p j)) := by
    rw [← htx, baryV_lineMap]
  have hge_one : baryV v w u x ≤ baryV v w u (Q j) ∨
      baryV v w u x ≤ baryV v w u (Q (finRotate p j)) := by
    by_contra h; push Not at h; nlinarith [ht.1, ht.2]
  have hcontra : ∀ (k : Fin p), k ≠ i0 → baryV v w u x ≤ baryV v w u (Q k) →
      (Q k = Q j ∨ Q k = Q (finRotate p j)) → False := by
    intro k hk0 hkV_ge hkeq
    have hkV : 0 < baryV v w u (Q k) := lt_of_lt_of_le hxV hkV_ge
    have hk1 : k.1 ≠ 1 := fun h ↦ by
      have : Q k = w := congrArg Q (Fin.ext h)
      rw [this, (bary_at_w hDne).1] at hkV; exact lt_irrefl 0 hkV
    have hkl : k.1 ≠ p - 1 := fun h ↦ by
      have : Q k = u := congrArg Q (Fin.ext h)
      rw [this, (bary_at_u hDne).1] at hkV; exact lt_irrefl 0 hkV
    have hkOut : baryW v w u (Q k) < 0 ∨ baryU v w u (Q k) < 0 := by
      by_contra h; push Not at h
      have hle := hjMax k (fun h0 ↦ hk0 (Fin.ext h0)) hk1 hkl ⟨hkV.le, h.1, h.2⟩
      linarith
    obtain ⟨y, hy_open, hy_side⟩ := exists_hit_side_of_bary hDne hxV.le hxW hxU hkV hkOut
    have hy_in_edge : y ∈ openSegment ℝ (Q j) (Q (finRotate p j)) :=
      openSegment_subset_openSegment_of_mem hx_open
        (by rcases hkeq with h | h <;> rw [← h] <;> simp [hy_open])
    rcases hy_side with hy_vw | hy_vu
    · have hdisj := hQ.2.2 j i0 hj_ne0
      rw [fin_zero_next (by omega)] at hdisj
      have : y ∈ openSegment ℝ (Q j) (Q (finRotate p j)) ∩ segment ℝ v w := ⟨hy_in_edge, hy_vw⟩
      rw [hdisj] at this; exact this
    · have hdisj := hQ.2.2 j il hj_nel
      rw [fin_last_next (by omega), segment_symm] at hdisj
      have : y ∈ openSegment ℝ (Q j) (Q (finRotate p j)) ∩ segment ℝ v u := ⟨hy_in_edge, hy_vu⟩
      rw [hdisj] at this; exact this
  rcases hge_one with ha | hb
  · exact hcontra j hj_ne0 ha (Or.inl rfl)
  · exact hcontra (finRotate p j) hrot_ne0 hb (Or.inr rfl)

end BarycentricEarClipping

section PolygonAngleSum

theorem isHeightDistinctCCW_shift {p : ℕ} {Q : Fin p → ℂ} (hQ : IsHeightDistinctCCW Q)
    (k : ℕ) : IsHeightDistinctCCW (fun i ↦ Q ((finRotate p ^ k) i)) := by
  let σ : Equiv.Perm (Fin p) := finRotate p ^ k
  have hcomm : ∀ i : Fin p,
      (finRotate p ^ k) (finRotate p i) = finRotate p ((finRotate p ^ k) i) := by
    intro i; change ((finRotate p ^ k) * finRotate p) i = (finRotate p * (finRotate p ^ k)) i
    rw [pow_mul_comm']
  have hcomm_symm : ∀ i : Fin p,
      (finRotate p ^ k) ((finRotate p).symm i) = (finRotate p).symm ((finRotate p ^ k) i) := by
    intro i; apply (finRotate p).injective
    rw [← hcomm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨⟨hQ.1.1, hQ.1.2.1.comp σ.injective, fun i j hij ↦ ?_⟩,
    hQ.2.1.comp σ.injective, fun i₀ hi₀ ↦ ?_⟩
  · simpa only [hcomm] using hQ.1.2.2 (σ i) (σ j) (σ.injective.ne hij)
  · dsimp only
    rw [hcomm, hcomm_symm]
    exact hQ.2.2 (σ i₀) fun j ↦ by simpa [σ] using hi₀ (σ.symm j)

theorem interiorAngle_sum_shift {p : ℕ} (Q : Fin p → ℂ) (k : ℕ) :
    ∑ i : Fin p, ccwAngle (Q ((finRotate p ^ k) (finRotate p i)) - Q ((finRotate p ^ k) i))
        (Q ((finRotate p ^ k) ((finRotate p).symm i)) - Q ((finRotate p ^ k) i)) =
      ∑ i : Fin p, ccwAngle (Q (finRotate p i) - Q i) (Q ((finRotate p).symm i) - Q i) := by
  let σ : Equiv.Perm (Fin p) := finRotate p ^ k
  have hcomm : ∀ i : Fin p, σ (finRotate p i) = finRotate p (σ i) := by
    intro i; change ((finRotate p ^ k) * finRotate p) i = (finRotate p * (finRotate p ^ k)) i
    rw [pow_mul_comm']
  have hcomm_symm : ∀ i : Fin p, σ ((finRotate p).symm i) = (finRotate p).symm (σ i) := by
    intro i; apply (finRotate p).injective
    rw [← hcomm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  simp only [σ, hcomm, hcomm_symm]

theorem triangle_ccw_angle_sum {v w u : ℂ} (hD : 0 < cross2D (w - v) (u - v)) :
    ccwAngle (w - v) (u - v) + ccwAngle (u - w) (v - w) + ccwAngle (v - u) (w - u) = Real.pi := by
  have hD2 : 0 < cross2D (u - w) (v - w) := by
    have : cross2D (u - w) (v - w) = cross2D (w - v) (u - v) := by
      simp only [cross2D_eq_re_im, Complex.sub_re, Complex.sub_im]; ring
    linarith
  have hD3 : 0 < cross2D (v - u) (w - u) := by
    have : cross2D (v - u) (w - u) = cross2D (w - v) (u - v) := by
      simp only [cross2D_eq_re_im, Complex.sub_re, Complex.sub_im]; ring
    linarith
  have hvw : w - v ≠ 0 := fun h ↦ by simp [h, cross2D_eq_re_im] at hD
  have huv : u - v ≠ 0 := fun h ↦ by simp [h, cross2D_eq_re_im] at hD
  have huw : u - w ≠ 0 := fun h ↦ by simp [h, cross2D_eq_re_im] at hD2
  have hwu : w - u ≠ 0 := neg_ne_zero.mp (by rwa [neg_sub])
  have hvu : v - u ≠ 0 := neg_ne_zero.mp (by rwa [neg_sub])
  have hvw' : v - w ≠ 0 := neg_ne_zero.mp (by rwa [neg_sub])
  rw [ccwAngle_eq_angle_of_cross2D_pos hvw huv hD,
    ccwAngle_eq_angle_of_cross2D_pos huw hvw' hD2,
    ccwAngle_eq_angle_of_cross2D_pos hvu hwu hD3]
  have hne : v ≠ w := fun h ↦ hvw (sub_eq_zero.mpr h.symm)
  exact triangle_angle_sum (c := u) hne

/-- Helper: if `a, b, c` are nonzero with `cross2D a b > 0`, `cross2D b c > 0`, and
`cross2D a c > 0`, then `sbtw a.arg b.arg c.arg`. -/
theorem sbtw_of_cross2D_pos {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : 0 < cross2D a b) (hbc : 0 < cross2D b c) (hac : 0 < cross2D a c) :
    sbtw (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle) := by
  have hrot : ∀ ξ : ℂ, ξ ≠ 0 →
      (0 < (ξ * a).im ∧ 0 < (ξ * b).im ∧ 0 < (ξ * c).im) →
      sbtw (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle) := by
    intro ξ hξ ⟨ha', hb', hc'⟩
    rw [← sbtw_mul_left hξ ha hb hc]
    have hns : 0 < Complex.normSq ξ := Complex.normSq_pos.mpr hξ
    have h1 : (ξ * a).arg < (ξ * b).arg :=
      (cross2D_pos_iff_arg_lt_of_im_pos ha' hb').mp (by rw [cross2D_mul_left]; nlinarith)
    have h2 : (ξ * b).arg < (ξ * c).arg :=
      (cross2D_pos_iff_arg_lt_of_im_pos hb' hc').mp (by rw [cross2D_mul_left]; nlinarith)
    have hma := arg_mem_half_turn ha'.ne'; simp only [not_lt_of_ge ha'.le, ↓reduceIte] at hma
    have hmb := arg_mem_half_turn hb'.ne'; simp only [not_lt_of_ge hb'.le, ↓reduceIte] at hmb
    have hmc := arg_mem_half_turn hc'.ne'; simp only [not_lt_of_ge hc'.le, ↓reduceIte] at hmc
    rw [sbtw_angle_iff_cyclic_lt (cut := -(Real.pi / 2))
      ⟨by linarith [hma.1, Real.pi_pos], by linarith [hma.2, Real.pi_pos]⟩
      ⟨by linarith [hmb.1, Real.pi_pos], by linarith [hmb.2, Real.pi_pos]⟩
      ⟨by linarith [hmc.1, Real.pi_pos], by linarith [hmc.2, Real.pi_pos]⟩
      h1.ne h2.ne (h1.trans h2).ne]
    exact Or.inl ⟨h1, h2⟩
  -- Take `ξ = (1 / a) * (1 + ε * I)`? Even simpler: rotate `a` to `(1, ε)` via `ξ = (1 + I) / a`?
  -- Wait: `(I / a) * a = I` (`im = 1 > 0`); `((I + t) / a) * a = I + t`, wait:
  -- For `ξ = (I * b⁻¹)`? No! Look at `ξ = Complex.I * (starRingEnd ℂ) (a + c)`? No!
  -- `(a / a) = 1`, `((b / a).im > 0)`, `((c / a).im > 0)`!
  -- Multiply by `ξ = (1 + ε * I) / a` with `ε > 0` small enough!
  have hb_im : 0 < (b / a).im := (cross2D_pos_iff_div_im_pos ha).mp hab
  have hc_im : 0 < (c / a).im := (cross2D_pos_iff_div_im_pos ha).mp hac
  let M : ℝ := |(b / a).re| + |(c / a).re| + 1
  let ε : ℝ := min (b / a).im (c / a).im / (2 * M)
  have hM : 0 < M := by dsimp only [M]; positivity
  have hε : 0 < ε := div_pos (lt_min hb_im hc_im) (by linarith)
  let ξ : ℂ := ((1 : ℂ) + (ε : ℂ) * Complex.I) / a
  have h1ε : (1 : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hξ : ξ ≠ 0 := div_ne_zero h1ε ha
  refine hrot ξ hξ ⟨?_, ?_, ?_⟩
  · have : ξ * a = (1 : ℂ) + (ε : ℂ) * Complex.I := div_mul_cancel₀ _ ha
    rw [this]; simp [hε]
  · have : ξ * b = ((1 : ℂ) + (ε : ℂ) * Complex.I) * (b / a) := by dsimp only [ξ]; ring
    rw [this]
    simp only [Complex.mul_im, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
      Complex.add_im, Complex.one_im, mul_one, zero_add, one_mul]
    have hbd : ε * |(b / a).re| ≤ min (b / a).im (c / a).im / 2 := by
      dsimp only [ε]
      have h1 : |(b / a).re| ≤ M := by dsimp only [M]; linarith [abs_nonneg (c / a).re]
      calc min (b / a).im (c / a).im / (2 * M) * |(b / a).re|
          ≤ min (b / a).im (c / a).im / (2 * M) * M := by gcongr
        _ = min (b / a).im (c / a).im / 2 := by field_simp [hM.ne']
    have hneg : -(ε * |(b / a).re|) ≤ ε * (b / a).re := by
      have := neg_abs_le (b / a).re; nlinarith
    linarith [min_le_left (b / a).im (c / a).im]
  · have : ξ * c = ((1 : ℂ) + (ε : ℂ) * Complex.I) * (c / a) := by dsimp only [ξ]; ring
    rw [this]
    simp only [Complex.mul_im, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
      Complex.add_im, Complex.one_im, mul_one, zero_add, one_mul]
    have hbd : ε * |(c / a).re| ≤ min (b / a).im (c / a).im / 2 := by
      dsimp only [ε]
      have h1 : |(c / a).re| ≤ M := by dsimp only [M]; linarith [abs_nonneg (b / a).re]
      calc min (b / a).im (c / a).im / (2 * M) * |(c / a).re|
          ≤ min (b / a).im (c / a).im / (2 * M) * M := by gcongr
        _ = min (b / a).im (c / a).im / 2 := by field_simp [hM.ne']
    have hneg : -(ε * |(c / a).re|) ≤ ε * (c / a).re := by
      have := neg_abs_le (c / a).re; nlinarith
    linarith [min_le_right (b / a).im (c / a).im]

/-- Helper: if `z - a` and `b - a` have the same ray direction, then either `z ∈ segment ℝ a b` or
`b ∈ segment ℝ a z`. -/
theorem mem_segment_or_of_arg_eq {a b z : ℂ} (hb : b - a ≠ 0) (hz : z - a ≠ 0)
    (harg : ((z - a).arg : Real.Angle) = ((b - a).arg : Real.Angle)) :
    z ∈ segment ℝ a b ∨ b ∈ segment ℝ a z := by
  have hdiv : ((z - a) / (b - a)).arg = 0 := by
    have hd := Complex.arg_div_coe_angle hz hb
    rw [harg, sub_self] at hd
    simpa [Complex.arg_coe_angle_toReal_eq_arg] using congrArg Real.Angle.toReal hd
  have h0 := Complex.arg_eq_zero_iff.mp hdiv
  let r := ((z - a) / (b - a)).re
  have hr_pos : 0 < r :=
    lt_of_le_of_ne h0.1 fun hre0 ↦ div_ne_zero hz hb (Complex.ext hre0.symm h0.2)
  have hrat : (z - a) / (b - a) = (r : ℂ) := Complex.ext rfl (by simpa using h0.2)
  have hmul : z - a = r • (b - a) := by
    rw [div_eq_iff hb] at hrat; simpa [Complex.real_smul] using hrat
  rcases le_total r 1 with hr1 | hr1
  · left
    rw [segment_eq_image_lineMap]
    refine ⟨r, ⟨hr_pos.le, hr1⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', ← hmul]; ring
  · right
    rw [segment_eq_image_lineMap]
    refine ⟨r⁻¹, ⟨inv_nonneg.mpr hr_pos.le, inv_le_one_of_one_le₀ hr1⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', hmul, inv_smul_smul₀ hr_pos.ne']; ring

/-- Helper: `polyParity` is constant on `openSegment ℝ a b` when `a.im ≠ b.im` and every edge of
`Q` is disjoint from `openSegment ℝ a b`, and if `a = Q i` with non-boundary direction `b - a`,
the constant value equals `decide (sbtw out (b - a) in)`. -/
theorem polyParity_openSegment_eq_decide_sbtw {p : ℕ} {Q : Fin p → ℂ}
    (hQ : IsHeightDistinctCCW Q) (i : Fin p) {b : ℂ} (hb : (b - Q i).im ≠ 0)
    (hb_out : ((b - Q i).arg : Real.Angle) ≠ ((Q (finRotate p i) - Q i).arg : Real.Angle))
    (hb_in : ((b - Q i).arg : Real.Angle) ≠ ((Q ((finRotate p).symm i) - Q i).arg : Real.Angle))
    (hdisj : ∀ j : Fin p, Disjoint (openSegment ℝ (Q i) b) (segment ℝ (Q j) (Q (finRotate p j))))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    polyParity Q (AffineMap.lineMap (Q i) b t₀) =
      @decide (sbtw ((Q (finRotate p i) - Q i).arg : Real.Angle)
        ((b - Q i).arg : Real.Angle) ((Q ((finRotate p).symm i) - Q i).arg : Real.Angle))
        (Classical.propDecidable _) := by
  have hev := eventually_polyParity_eq_decide_sbtw hQ i (v := b - Q i) hb hb_out hb_in
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let t₁ := min (ε / 2) (t₀ / 2)
  have ht₁_pos : 0 < t₁ := lt_min (half_pos hε) (half_pos ht₀.1)
  have ht₁_lt_t₀ : t₁ < t₀ := (min_le_right _ _).trans_lt (by linarith [ht₀.1])
  have ht₁_lt_ε : t₁ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hval := hball (y := t₁) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]; exact ht₁_lt_ε)
    ht₁_pos
  have hpt_eq : Q i + t₁ • (b - Q i) = AffineMap.lineMap (Q i) b t₁ := by
    rw [AffineMap.lineMap_apply_module', add_comm]
  rw [hpt_eq] at hval
  have hseg_sub : segment ℝ (AffineMap.lineMap (Q i) b t₁) (AffineMap.lineMap (Q i) b t₀) ⊆
      openSegment ℝ (Q i) b := by
    intro x hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    rw [openSegment_eq_image_lineMap]
    refine ⟨(1 - s) * t₁ + s * t₀, ?_, ?_⟩
    · exact ⟨by nlinarith [hs.1, hs.2, ht₁_pos, ht₀.1],
        by nlinarith [hs.1, hs.2, ht₁_lt_t₀, ht₀.2]⟩
    · simp only [AffineMap.lineMap_apply_module', smul_add, smul_sub, smul_smul]; module
  have hconst : polyParity Q (AffineMap.lineMap (Q i) b t₀) =
      polyParity Q (AffineMap.lineMap (Q i) b t₁) :=
    polyParity_eq_of_disjoint_segment
      (fun j ↦ hQ.2.1.ne (finRotate_ne_self (by have := hQ.1.1; omega) j).symm)
      (by
        rw [lineMap_im, lineMap_im]
        intro h
        have : (t₀ - t₁) * (b - Q i).im = 0 := by simp only [Complex.sub_im]; linarith
        exact hb ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ht₁_lt_t₀.ne')))
      (fun j ↦ (hdisj j).symm.mono_right hseg_sub)
  exact hconst.trans hval

end PolygonAngleSum

end Papers.arxiv_1908_06504

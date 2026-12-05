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

public import Papers.arxiv_1908_06504.PolygonBarycentric

import CslibFrontier.Foundations.Geometry.Polygonal.AngleOrder
import CslibFrontier.Foundations.Geometry.Polygonal.RayParity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin

/-!
# Simple Polygon Interior Angle Sum Theorem

Proves the interior angle sum formula for simple counterclockwise polygons in `ℂ` by elementary
barycentric ear-clipping and diagonal-splitting strong induction on `p ≥ 3`.

## Main results

- `heightDistinctCCW_interiorAngle_sum`: interior angle sum `(p - 2) * π` for height-distinct CCW
  simple polygons.
- `exists_order_preserving_height_rotation`: rotates any `IsCCWSimplePolygon` by `ε + I` to obtain
  an `IsHeightDistinctCCW` polygon with identical interior angles.
- `simplePolygon_interiorAngle_sum`: for any `IsCCWSimplePolygon P` on `p ≥ 3` vertices,
  `∑ i : Fin p, ccwAngle (P (finRotate p i) - P i) (P ((finRotate p).symm i) - P i) = (p - 2) * π`.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Polygonal
open scoped Real

section PolygonAngleSum

private theorem heightDistinctCCW_lowest_cross2D_pos {p : ℕ} {Qs : Fin p → ℂ}
    (hQs : IsHeightDistinctCCW Qs) (hp3 : 3 ≤ p)
    (h0_min : ∀ j : Fin p, (Qs ⟨0, by omega⟩).im ≤ (Qs j).im) :
    0 < cross2D (Qs ⟨1, by omega⟩ - Qs ⟨0, by omega⟩)
      (Qs ⟨p - 1, by omega⟩ - Qs ⟨0, by omega⟩) := by
  have h := hQs.2.2 ⟨0, by omega⟩ h0_min
  rwa [fin_zero_next hp3, fin_zero_prev hp3] at h

private theorem heightDistinctCCW_diagSplit {p : ℕ} {Qs : Fin p → ℂ}
    (hQs : IsHeightDistinctCCW Qs) (hp4 : 4 ≤ p)
    (ih : ∀ m < p, ∀ Q : Fin m → ℂ, IsHeightDistinctCCW Q →
      ∑ i : Fin m, ccwAngle (Q (finRotate m i) - Q i) (Q ((finRotate m).symm i) - Q i) =
        ((m : ℝ) - 2) * Real.pi)
    (h0_min : ∀ j : Fin p, (Qs ⟨0, by omega⟩).im ≤ (Qs j).im)
    (hSne : ∃ j : Fin p, j.1 ≠ 0 ∧ j.1 ≠ 1 ∧ j.1 ≠ p - 1 ∧
      Qs j ∈ closedTri (Qs ⟨0, by omega⟩) (Qs ⟨1, by omega⟩) (Qs ⟨p - 1, by omega⟩)) :
    ∑ i : Fin p, ccwAngle (Qs (finRotate p i) - Qs i) (Qs ((finRotate p).symm i) - Qs i) =
      ((p : ℝ) - 2) * Real.pi := by
  classical
  have hp3 : 3 ≤ p := by omega
  set i0 : Fin p := ⟨0, by omega⟩
  set i1 : Fin p := ⟨1, by omega⟩
  set il : Fin p := ⟨p - 1, by omega⟩
  set v := Qs i0; set w := Qs i1; set u := Qs il
  have hD : 0 < cross2D (w - v) (u - v) := heightDistinctCCW_lowest_cross2D_pos hQs hp3 h0_min
  let S_tri : Finset (Fin p) :=
    Finset.univ.filter fun j ↦ j.1 ≠ 0 ∧ j.1 ≠ 1 ∧ j.1 ≠ p - 1 ∧ Qs j ∈ closedTri v w u
  have hSne' : S_tri.Nonempty := by
    obtain ⟨j, h0, h1, hl, ht⟩ := hSne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0, h1, hl, ht⟩⟩
  obtain ⟨jStar, hjS, hjMax⟩ := Finset.exists_max_image S_tri (fun j ↦ baryV v w u (Qs j)) hSne'
  obtain ⟨hj0, hj1, hjl, hjTri⟩ := (Finset.mem_filter.mp hjS).2
  have ⟨⟨hzW, hzU⟩, hdisj_vz⟩ := openSegment_vz_disjoint_of_max_baryV hQs.1 hp4 hD
    hj0 hj1 hjl hjTri (fun k h0 h1 hl ht ↦
      hjMax k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h0, h1, hl, ht⟩))
  set z := Qs jStar
  have hcross_wz : 0 < cross2D (w - v) (z - v) := by
    have : baryU v w u z = cross2D (w - v) (z - v) / cross2D (w - v) (u - v) := rfl
    have := (div_pos_iff_of_pos_right hD).mp (this ▸ hzU); exact this
  have hcross_zu : 0 < cross2D (z - v) (u - v) := by
    have : baryW v w u z = cross2D (z - v) (u - v) / cross2D (w - v) (u - v) := rfl
    have := (div_pos_iff_of_pos_right hD).mp (this ▸ hzW); exact this
  have hv_ne_w : w - v ≠ 0 :=
    hQs.1.edge_vec_ne_zero i0 |> fun h ↦ by rwa [fin_zero_next hp3] at h
  have hv_ne_u : u - v ≠ 0 :=
    hQs.1.prev_vec_ne_zero i0 |> fun h ↦ by rwa [fin_zero_prev hp3] at h
  have hv_ne_z : z - v ≠ 0 := sub_ne_zero.mpr (hQs.1.2.1.ne (fun h ↦ hj0 (congrArg Fin.val h)))
  have hsbtw_v : sbtw ((w - v).arg : Real.Angle) ((z - v).arg : Real.Angle)
      ((u - v).arg : Real.Angle) :=
    sbtw_of_cross2D_pos hv_ne_w hv_ne_z hv_ne_u hcross_wz hcross_zu hD
  have hzv_im : (z - v).im ≠ 0 :=
    sub_ne_zero.mpr (hQs.2.1.ne fun h ↦ hj0 (congrArg Fin.val h))
  have hmid_true : polyParity Qs (AffineMap.lineMap v z (1 / 2 : ℝ)) = true := by
    have h := polyParity_openSegment_eq_decide_sbtw hQs i0 (b := z) hzv_im
      (by
        rw [fin_zero_next hp3]; intro heq
        have := (cross2D_pos_iff_div_im_pos hv_ne_w).mp hcross_wz
        have hd := Complex.arg_div_coe_angle hv_ne_z hv_ne_w
        rw [heq, sub_self] at hd
        have h0 := (Complex.arg_eq_zero_iff.mp (by
          simpa [Complex.arg_coe_angle_toReal_eq_arg] using congrArg Real.Angle.toReal hd)).2
        linarith)
      (by
        rw [fin_zero_prev hp3]; intro heq
        have := (cross2D_pos_iff_div_im_pos hv_ne_z).mp hcross_zu
        have hd := Complex.arg_div_coe_angle hv_ne_u hv_ne_z
        rw [← heq, sub_self] at hd
        have h0 := (Complex.arg_eq_zero_iff.mp (by
          simpa [Complex.arg_coe_angle_toReal_eq_arg] using congrArg Real.Angle.toReal hd)).2
        linarith)
      hdisj_vz (t₀ := 1 / 2) (by norm_num)
    rw [fin_zero_next hp3, fin_zero_prev hp3] at h
    rw [h]; exact @decide_eq_true _ (Classical.propDecidable _) hsbtw_v
  -- Deduce `sbtw (Q (jStar+1) - z) (v - z) (Q (jStar-1) - z)` using the same midpoint `lineMap
  -- z v (1/2)`.
  have hvz_im : (v - z).im ≠ 0 := by
    intro h; exact hzv_im (by simp only [Complex.sub_im] at h ⊢; linarith)
  have hvz_ne_out : ((v - z).arg : Real.Angle) ≠
      ((Qs (finRotate p jStar) - z).arg : Real.Angle) := by
    intro heq
    rcases mem_segment_or_of_arg_eq (hQs.1.edge_vec_ne_zero jStar)
      (sub_ne_zero.mpr (hQs.1.2.1.ne (fun h ↦ hj0 (congrArg Fin.val h.symm)))) heq with h1 | h2
    · exact hQs.1.vert_notMem_segment (i := jStar) (k := i0)
        (fun h ↦ hj0 (congrArg Fin.val h.symm))
        (fun h ↦ hjl ((finRotate p).injective
          (h.symm.trans (fin_last_next hp3).symm) |> congrArg Fin.val)) h1
    · have hne_j : finRotate p jStar ≠ i0 := fun h ↦
        hjl ((finRotate p).injective (h.trans (fin_last_next hp3).symm) |> congrArg Fin.val)
      have hmem : Qs (finRotate p jStar) ∈ openSegment ℝ v z := by
        rw [openSegment_symm]
        exact mem_openSegment_of_mem_segment_ne h2
          (hQs.1.2.1.ne (finRotate_ne_self (by omega) jStar))
          (hQs.1.2.1.ne hne_j)
      exact Set.disjoint_left.mp (hdisj_vz jStar) hmem (right_mem_segment ℝ _ _)
  have hvz_ne_in : ((v - z).arg : Real.Angle) ≠
      ((Qs ((finRotate p).symm jStar) - z).arg : Real.Angle) := by
    intro heq
    rcases mem_segment_or_of_arg_eq (hQs.1.prev_vec_ne_zero jStar)
      (sub_ne_zero.mpr (hQs.1.2.1.ne (fun h ↦ hj0 (congrArg Fin.val h.symm)))) heq with h1 | h2
    · rw [segment_symm] at h1
      have hns := hQs.1.vert_notMem_segment (i := (finRotate p).symm jStar) (k := i0)
        (fun h ↦ hj1 (by
          have := congrArg (finRotate p) h.symm
          rw [Equiv.apply_symm_apply, fin_zero_next hp3] at this
          exact congrArg Fin.val this))
        (by rw [Equiv.apply_symm_apply]; exact fun h ↦ hj0 (congrArg Fin.val h.symm))
      rw [Equiv.apply_symm_apply] at hns
      exact hns h1
    · have hne_p : (finRotate p).symm jStar ≠ i0 := fun h ↦ hj1 (by
        have := congrArg (finRotate p) h
        rw [Equiv.apply_symm_apply, fin_zero_next hp3] at this
        exact congrArg Fin.val this)
      have hmem : Qs ((finRotate p).symm jStar) ∈ openSegment ℝ v z := by
        rw [openSegment_symm]
        exact mem_openSegment_of_mem_segment_ne h2
          (hQs.1.2.1.ne (finRotate_symm_ne_self (by omega) jStar))
          (hQs.1.2.1.ne hne_p)
      exact Set.disjoint_left.mp (hdisj_vz ((finRotate p).symm jStar)) hmem
        (left_mem_segment ℝ _ _)
  have hsbtw_z : sbtw ((Qs (finRotate p jStar) - z).arg : Real.Angle)
      ((v - z).arg : Real.Angle) ((Qs ((finRotate p).symm jStar) - z).arg : Real.Angle) := by
    have h := polyParity_openSegment_eq_decide_sbtw hQs jStar (b := v) hvz_im
      hvz_ne_out hvz_ne_in (fun j ↦ by rw [openSegment_symm]; exact hdisj_vz j)
      (t₀ := 1 / 2) (by norm_num)
    have hmid_eq : AffineMap.lineMap z v (1 / 2 : ℝ) = AffineMap.lineMap v z (1 / 2 : ℝ) := by
      simp only [AffineMap.lineMap_apply_module']; ring_nf; module
    rw [hmid_eq, hmid_true] at h
    by_contra hnot
    rw [@decide_eq_false _ (Classical.propDecidable _) hnot] at h
    exact Bool.noConfusion h
  -- Construct `Q₁ : Fin (jStar.1 + 1) → ℂ` and `Q₂ : Fin (p - jStar.1 + 1) → ℂ`.
  let p₁ : ℕ := jStar.1 + 1
  let p₂ : ℕ := p - jStar.1 + 1
  have hp₁_ge3 : 3 ≤ p₁ := by omega
  have hp₁_lt : p₁ < p := by have := jStar.2; omega
  have hp₂_ge3 : 3 ≤ p₂ := by have := jStar.2; omega
  have hp₂_lt : p₂ < p := by omega
  let emb₁ : Fin p₁ → Fin p := fun k ↦ ⟨k.1, by omega⟩
  let emb₂ : Fin p₂ → Fin p :=
    fun k ↦ if hk : k.1 = 0 then i0 else ⟨jStar.1 + k.1 - 1, by omega⟩
  have hemb₁_inj : Injective emb₁ := fun a b h ↦ Fin.ext (by simpa [emb₁] using congrArg Fin.val h)
  have hemb₂_inj : Injective emb₂ := by
    intro a b h
    dsimp only [emb₂] at h
    split_ifs at h with ha hb hb
    · exact Fin.ext (ha.trans hb.symm)
    · exfalso; have := congrArg Fin.val h; simp only [i0] at this; omega
    · exfalso; have := congrArg Fin.val h; simp only [i0] at this; omega
    · have := congrArg Fin.val h; dsimp only at this; apply Fin.ext; omega
  let Q₁ : Fin p₁ → ℂ := fun k ↦ Qs (emb₁ k)
  let Q₂ : Fin p₂ → ℂ := fun k ↦ Qs (emb₂ k)
  have hemb₁_next : ∀ k : Fin p₁, k.1 ≠ jStar.1 →
      emb₁ (finRotate p₁ k) = finRotate p (emb₁ k) := by
    intro k hk; apply Fin.ext
    rw [val_finRotate (by omega), val_finRotate (by omega)]
    simp only [emb₁]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hemb₁_last : emb₁ (finRotate p₁ ⟨jStar.1, by omega⟩) = i0 := by
    apply Fin.ext; rw [val_finRotate (by omega)]; simp only [i0, p₁]; simp
  have hemb₂_zero : emb₂ ⟨0, by omega⟩ = i0 := by simp [emb₂]
  have hemb₂_one : emb₂ ⟨1, by omega⟩ = jStar := by
    apply Fin.ext; simp [emb₂]
  have hemb₂_next : ∀ k : Fin p₂, k.1 ≠ 0 →
      emb₂ (finRotate p₂ k) = finRotate p (emb₂ k) := by
    intro k hk; apply Fin.ext
    rw [val_finRotate (by omega)]
    by_cases hkl : k.1 + 1 = p₂
    · have hrot0 : (finRotate p₂ k).1 = 0 := by
        rw [val_finRotate (by omega), hkl, Nat.mod_self]
      simp only [emb₂, hrot0, ↓reduceDIte, hk, i0]
      rw [show jStar.1 + k.1 - 1 + 1 = p by omega, Nat.mod_self]
    · have hlt : k.1 + 1 < p₂ := by have := k.2; omega
      have hrot : (finRotate p₂ k).1 = k.1 + 1 := by
        rw [val_finRotate (by omega), Nat.mod_eq_of_lt hlt]
      have hne0' : k.1 + 1 ≠ 0 := by omega
      simp only [emb₂, hrot, hne0', ↓reduceDIte, hk, Fin.val_mk]
      have := jStar.2
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  -- Verify `IsHeightDistinctCCW Q₁`.
  have hQ₁ : IsHeightDistinctCCW Q₁ := by
    refine ⟨⟨hp₁_ge3, hQs.1.2.1.comp hemb₁_inj, fun a b hab ↦ ?_⟩,
      hQs.2.1.comp hemb₁_inj, fun a₀ ha₀ ↦ ?_⟩
    · by_cases ha : a.1 = jStar.1
      · have ha_eq : a = ⟨jStar.1, by omega⟩ := Fin.ext ha
        have hb : b.1 ≠ jStar.1 := fun h ↦ hab (ha_eq.trans (Fin.ext h).symm)
        rw [ha_eq]; dsimp only [Q₁]; rw [hemb₁_last, hemb₁_next b hb]
        have heq : emb₁ ⟨jStar.1, by omega⟩ = jStar := Fin.ext rfl
        rw [heq, openSegment_symm]
        exact Set.disjoint_iff_inter_eq_empty.mp (hdisj_vz (emb₁ b))
      · by_cases hb : b.1 = jStar.1
        · have hb_eq : b = ⟨jStar.1, by omega⟩ := Fin.ext hb
          rw [hb_eq]; dsimp only [Q₁]; rw [hemb₁_last, hemb₁_next a ha]
          have heq : emb₁ ⟨jStar.1, by omega⟩ = jStar := Fin.ext rfl
          rw [heq]
          ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hx_open hx_seg
          rcases eq_or_ne x z with rfl | hxz
          · exact hQs.1.vert_notMem_segment (i := emb₁ a) (k := jStar)
              (fun h ↦ ha (by simpa [emb₁] using congrArg Fin.val h.symm))
              (by intro h
                  have hmem := hx_open
                  rw [h.symm] at hmem
                  have heq_p := right_mem_openSegment_iff.mp hmem
                  exact finRotate_ne_self (by omega) (emb₁ a)
                    (hQs.1.2.1 (heq_p.trans (congrArg Qs h))).symm)
              (openSegment_subset_segment ℝ _ _ hx_open)
          · rcases eq_or_ne x v with rfl | hxv
            · exact hQs.1.vert_notMem_segment (i := emb₁ a) (k := i0)
                (by intro h
                    have hmem := hx_open
                    rw [h.symm] at hmem
                    exact finRotate_ne_self (by omega) i0
                      (hQs.1.2.1 (left_mem_openSegment_iff.mp hmem)).symm)
                (by intro h; have hv := congrArg Fin.val h
                    rw [val_finRotate (by omega)] at hv
                    have hltp : (emb₁ a).1 + 1 < p := by
                      simp only [emb₁]; have := a.2; omega
                    rw [Nat.mod_eq_of_lt hltp] at hv; simp [i0] at hv)
                (openSegment_subset_segment ℝ _ _ hx_open)
            · have hopen_vz : x ∈ openSegment ℝ v z := by
                rw [openSegment_symm]
                exact mem_openSegment_of_mem_segment_ne hx_seg hxz hxv
              exact Set.disjoint_left.mp (hdisj_vz (emb₁ a)) hopen_vz
                (openSegment_subset_segment ℝ _ _ hx_open)
        · dsimp only [Q₁]; rw [hemb₁_next a ha, hemb₁_next b hb]
          exact hQs.1.2.2 (emb₁ a) (emb₁ b) (hemb₁_inj.ne hab)
    · have ha₀_eq : a₀ = ⟨0, by omega⟩ := by
        by_contra hne
        have hle1 := ha₀ ⟨0, by omega⟩
        have hle2 := h0_min (emb₁ a₀)
        have heq_im : (Qs (emb₁ a₀)).im = (Qs i0).im := le_antisymm hle1 hle2
        exact hne (Fin.ext (by simpa [emb₁, i0] using congrArg Fin.val (hQs.2.1 heq_im)))
      subst ha₀_eq
      dsimp only [Q₁]
      rw [fin_zero_next hp₁_ge3, fin_zero_prev hp₁_ge3]
      exact hcross_wz
  -- Verify `IsHeightDistinctCCW Q₂`.
  have hQ₂ : IsHeightDistinctCCW Q₂ := by
    refine ⟨⟨hp₂_ge3, hQs.1.2.1.comp hemb₂_inj, fun a b hab ↦ ?_⟩,
      hQs.2.1.comp hemb₂_inj, fun a₀ ha₀ ↦ ?_⟩
    · by_cases ha : a.1 = 0
      · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha
        have hb : b.1 ≠ 0 := fun h ↦ hab (ha_eq.trans (Fin.ext h).symm)
        rw [ha_eq]; dsimp only [Q₂]; rw [fin_zero_next hp₂_ge3, hemb₂_zero, hemb₂_one,
          hemb₂_next b hb]
        exact Set.disjoint_iff_inter_eq_empty.mp (hdisj_vz (emb₂ b))
      · by_cases hb : b.1 = 0
        · have hb_eq : b = ⟨0, by omega⟩ := Fin.ext hb
          rw [hb_eq]; dsimp only [Q₂]; rw [fin_zero_next hp₂_ge3, hemb₂_zero, hemb₂_one,
            hemb₂_next a ha]
          ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hx_open hx_seg
          rcases eq_or_ne x v with rfl | hxv
          · exact hQs.1.vert_notMem_segment (i := emb₂ a) (k := i0)
              (by intro h; have := congrArg Fin.val h
                  simp only [emb₂, ha, ↓reduceDIte, i0] at this; omega)
              (by intro h
                  have hmem := hx_open
                  rw [h.symm] at hmem
                  have heq_p := right_mem_openSegment_iff.mp hmem
                  exact finRotate_ne_self (by omega) (emb₂ a)
                    (hQs.1.2.1 (heq_p.trans (congrArg Qs h))).symm)
              (openSegment_subset_segment ℝ _ _ hx_open)
          · rcases eq_or_ne x z with rfl | hxz
            · exact hQs.1.vert_notMem_segment (i := emb₂ a) (k := jStar)
                (by intro h
                    have hmem := hx_open
                    rw [h.symm] at hmem
                    exact finRotate_ne_self (by omega) jStar
                      (hQs.1.2.1 (left_mem_openSegment_iff.mp hmem)).symm)
                (by intro h; have hv := congrArg Fin.val h
                    rw [val_finRotate (by omega)] at hv
                    simp only [emb₂, ha, ↓reduceDIte, Fin.val_mk] at hv
                    by_cases hlt : jStar.1 + a.1 - 1 + 1 < p
                    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
                    · have : jStar.1 + a.1 - 1 + 1 = p := by have := a.2; omega
                      rw [this, Nat.mod_self] at hv; omega)
                (openSegment_subset_segment ℝ _ _ hx_open)
            · exact Set.disjoint_left.mp (hdisj_vz (emb₂ a))
                (mem_openSegment_of_mem_segment_ne hx_seg hxv hxz)
                (openSegment_subset_segment ℝ _ _ hx_open)
        · dsimp only [Q₂]; rw [hemb₂_next a ha, hemb₂_next b hb]
          exact hQs.1.2.2 (emb₂ a) (emb₂ b) (hemb₂_inj.ne hab)
    · have ha₀_eq : a₀ = ⟨0, by omega⟩ := by
        by_contra hne
        have hle1 := ha₀ ⟨0, by omega⟩
        have hle2 := h0_min (emb₂ a₀)
        have heq_im : (Qs (emb₂ a₀)).im = (Qs i0).im := le_antisymm hle1 hle2
        have heq_e := hQs.2.1 heq_im
        exact hne (hemb₂_inj (heq_e.trans hemb₂_zero.symm))
      subst ha₀_eq
      dsimp only [Q₂]
      rw [fin_zero_next hp₂_ge3, fin_zero_prev hp₂_ge3, hemb₂_zero, hemb₂_one]
      have hlast2 : emb₂ ⟨p₂ - 1, by omega⟩ = il := by
        have hne : p₂ - 1 ≠ 0 := by omega
        apply Fin.ext; simp only [emb₂, hne, ↓reduceDIte, il, p₂]; have := jStar.2; omega
      rw [hlast2]
      exact hcross_zu
  -- Apply IH to `Q₁` and `Q₂` and match angle sums!
  have hsum₁ := ih p₁ hp₁_lt Q₁ hQ₁
  have hsum₂ := ih p₂ hp₂_lt Q₂ hQ₂
  have hsplit_v : ccwAngle (w - v) (u - v) =
      ccwAngle (w - v) (z - v) + ccwAngle (z - v) (u - v) :=
    (ccwAngle_add_of_sbtw hv_ne_w hv_ne_z hv_ne_u hsbtw_v).symm
  have hsplit_z : ccwAngle (Qs (finRotate p jStar) - z) (Qs ((finRotate p).symm jStar) - z) =
      ccwAngle (Qs (finRotate p jStar) - z) (v - z) +
      ccwAngle (v - z) (Qs ((finRotate p).symm jStar) - z) :=
    (ccwAngle_add_of_sbtw (hQs.1.edge_vec_ne_zero jStar)
      (sub_ne_zero.mpr (hQs.1.2.1.ne fun h ↦ hj0 (congrArg Fin.val h.symm)))
      (hQs.1.prev_vec_ne_zero jStar) hsbtw_z).symm
  -- Rewrite all three sums as `Finset.sum` over `Finset.range` for effortless index matching!
  let θ : Fin p → ℝ := fun i ↦
    ccwAngle (Qs (finRotate p i) - Qs i) (Qs ((finRotate p).symm i) - Qs i)
  let θ₁ : Fin p₁ → ℝ := fun i ↦
    ccwAngle (Q₁ (finRotate p₁ i) - Q₁ i) (Q₁ ((finRotate p₁).symm i) - Q₁ i)
  let θ₂ : Fin p₂ → ℝ := fun i ↦
    ccwAngle (Q₂ (finRotate p₂ i) - Q₂ i) (Q₂ ((finRotate p₂).symm i) - Q₂ i)
  have hθ₁_0 : θ₁ ⟨0, by omega⟩ = ccwAngle (w - v) (z - v) := by
    dsimp only [θ₁, Q₁]; rw [fin_zero_next hp₁_ge3, fin_zero_prev hp₁_ge3]; rfl
  have hθ₁_last : θ₁ ⟨jStar.1, by omega⟩ =
      ccwAngle (v - z) (Qs ((finRotate p).symm jStar) - z) := by
    dsimp only [θ₁, Q₁]; rw [hemb₁_last]
    have hp_prev : emb₁ ((finRotate p₁).symm ⟨jStar.1, by omega⟩) =
        (finRotate p).symm jStar := by
      apply (finRotate p).injective
      rw [Equiv.apply_symm_apply]
      have hne_l : ((finRotate p₁).symm ⟨jStar.1, by omega⟩).1 ≠ jStar.1 := by
        intro h
        exact finRotate_symm_ne_self (by omega) ⟨jStar.1, by omega⟩ (Fin.ext h)
      rw [← hemb₁_next _ hne_l, Equiv.apply_symm_apply]
    rw [hp_prev]
  have hθ₁_mid : ∀ k : Fin p₁, k.1 ≠ 0 → k.1 ≠ jStar.1 → θ₁ k = θ (emb₁ k) := by
    intro k hk0 hkl
    dsimp only [θ₁, θ, Q₁]; rw [hemb₁_next k hkl]
    have hp_prev : emb₁ ((finRotate p₁).symm k) = (finRotate p).symm (emb₁ k) := by
      apply (finRotate p).injective
      rw [Equiv.apply_symm_apply]
      have hne_l : ((finRotate p₁).symm k).1 ≠ jStar.1 := by
        intro h
        have h1 : (finRotate p₁).symm k = ⟨p₁ - 1, by omega⟩ :=
          Fin.ext (h.trans (by dsimp only [p₁]; omega))
        have h2 := congrArg (finRotate p₁) h1
        rw [Equiv.apply_symm_apply, fin_last_next hp₁_ge3] at h2
        exact hk0 (congrArg Fin.val h2)
      rw [← hemb₁_next _ hne_l, Equiv.apply_symm_apply]
    rw [hp_prev]
  have hθ₂_0 : θ₂ ⟨0, by omega⟩ = ccwAngle (z - v) (u - v) := by
    dsimp only [θ₂, Q₂]; rw [fin_zero_next hp₂_ge3, fin_zero_prev hp₂_ge3, hemb₂_zero,
      hemb₂_one]
    have hlast2 : emb₂ ⟨p₂ - 1, by omega⟩ = il := by
      have hne : p₂ - 1 ≠ 0 := by omega
      apply Fin.ext; simp only [emb₂, hne, ↓reduceDIte, il, p₂]; have := jStar.2; omega
    rw [hlast2]
  have hθ₂_1 : θ₂ ⟨1, by omega⟩ = ccwAngle (Qs (finRotate p jStar) - z) (v - z) := by
    dsimp only [θ₂, Q₂]
    rw [hemb₂_next ⟨1, by omega⟩ (by simp), hemb₂_one]
    have hprev1 : (finRotate p₂).symm ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
      ((finRotate p₂).symm_apply_eq).mpr (fin_zero_next hp₂_ge3).symm
    rw [hprev1, hemb₂_zero]
  have hθ₂_mid : ∀ k : Fin p₂, k.1 ≠ 0 → k.1 ≠ 1 → θ₂ k = θ (emb₂ k) := by
    intro k hk0 hk1
    dsimp only [θ₂, θ, Q₂]; rw [hemb₂_next k hk0]
    have hp_prev : emb₂ ((finRotate p₂).symm k) = (finRotate p).symm (emb₂ k) := by
      apply (finRotate p).injective
      rw [Equiv.apply_symm_apply]
      have hne_0 : ((finRotate p₂).symm k).1 ≠ 0 := by
        intro h
        have h1 : (finRotate p₂).symm k = ⟨0, by omega⟩ := Fin.ext h
        have h2 := congrArg (finRotate p₂) h1
        rw [Equiv.apply_symm_apply, fin_zero_next hp₂_ge3] at h2
        exact hk1 (congrArg Fin.val h2)
      rw [← hemb₂_next _ hne_0, Equiv.apply_symm_apply]
    rw [hp_prev]
  -- Sum accounting: `∑ θ = ∑ θ₁ + ∑ θ₂`.
  have hsum_eq : ∑ i : Fin p, θ i = (∑ i : Fin p₁, θ₁ i) + ∑ i : Fin p₂, θ₂ i := by
    have hS₁ : ∑ i : Fin p₁, θ₁ i =
        θ₁ ⟨0, by omega⟩ + θ₁ ⟨jStar.1, by omega⟩ +
          ∑ i ∈ ((Finset.univ : Finset (Fin p₁)).erase ⟨0, by omega⟩).erase ⟨jStar.1, by omega⟩,
            θ₁ i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩)]
      have hmem : (⟨jStar.1, by omega⟩ : Fin p₁) ∈
          (Finset.univ : Finset (Fin p₁)).erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨fun h ↦ hj0 (congrArg Fin.val h), Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]; ring
    have hS₂ : ∑ i : Fin p₂, θ₂ i =
        θ₂ ⟨0, by omega⟩ + θ₂ ⟨1, by omega⟩ +
          ∑ i ∈ ((Finset.univ : Finset (Fin p₂)).erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
            θ₂ i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩)]
      have hmem : (⟨1, by omega⟩ : Fin p₂) ∈
          (Finset.univ : Finset (Fin p₂)).erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this,
          Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]; ring
    have hS : ∑ i : Fin p, θ i =
        θ i0 + θ jStar +
          ∑ i ∈ ((Finset.univ : Finset (Fin p)).erase i0).erase jStar, θ i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hmem : jStar ∈ (Finset.univ : Finset (Fin p)).erase i0 :=
        Finset.mem_erase.mpr ⟨fun h ↦ hj0 (congrArg Fin.val h), Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]; ring
    let A₁ := ((Finset.univ : Finset (Fin p₁)).erase ⟨0, by omega⟩).erase ⟨jStar.1, by omega⟩
    let A₂ := ((Finset.univ : Finset (Fin p₂)).erase ⟨0, by omega⟩).erase ⟨1, by omega⟩
    have hA₁ : ∑ i ∈ A₁, θ₁ i = ∑ i ∈ A₁.image emb₁, θ i := by
      rw [Finset.sum_image (fun x _ y _ h ↦ hemb₁_inj h)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have h1 : k.1 ≠ jStar.1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have h0 : k.1 ≠ 0 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
      exact hθ₁_mid k h0 h1
    have hA₂ : ∑ i ∈ A₂, θ₂ i = ∑ i ∈ A₂.image emb₂, θ i := by
      rw [Finset.sum_image (fun x _ y _ h ↦ hemb₂_inj h)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have h1 : k.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have h0 : k.1 ≠ 0 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
      exact hθ₂_mid k h0 h1
    have hdisjA : Disjoint (A₁.image emb₁) (A₂.image emb₂) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hx2
      have hb1 : b.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
      have hb0 : b.1 ≠ 0 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
      have ha1 : a.1 ≠ jStar.1 := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
      have hv := congrArg Fin.val hba
      simp only [emb₁, emb₂, hb0, ↓reduceDIte] at hv
      have := a.2; omega
    have hunionA : A₁.image emb₁ ∪ A₂.image emb₂ =
        ((Finset.univ : Finset (Fin p)).erase i0).erase jStar := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true, A₁, A₂]
      constructor
      · rintro (⟨a, ⟨ha1, ha0⟩, rfl⟩ | ⟨b, ⟨hb1, hb0⟩, rfl⟩)
        · exact ⟨fun h ↦ ha1 (Fin.ext (by simpa [emb₁] using congrArg Fin.val h)),
            fun h ↦ ha0 (Fin.ext (by simpa [emb₁, i0] using congrArg Fin.val h))⟩
        · have hb0' : b.1 ≠ 0 := fun h ↦ hb0 (Fin.ext h)
          have hb1' : b.1 ≠ 1 := fun h ↦ hb1 (Fin.ext h)
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
            (have hv := congrArg Fin.val h; simp only [emb₂, hb0', ↓reduceDIte,
              i0] at hv; omega)
      · rintro ⟨hxj, hx0⟩
        have hx0' : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
        have hxj' : x.1 ≠ jStar.1 := fun h ↦ hxj (Fin.ext h)
        by_cases hlt : x.1 < jStar.1
        · left
          refine ⟨⟨x.1, by omega⟩, ⟨by
              intro h; have := congrArg Fin.val h; simp at this; omega,
            by intro h; have := congrArg Fin.val h; simp at this; omega⟩, Fin.ext rfl⟩
        · right
          refine ⟨⟨x.1 - jStar.1 + 1, by have := x.2; omega⟩,
            ⟨by intro h; have := congrArg Fin.val h; simp at this; omega,
             by intro h; have := congrArg Fin.val h; simp at this⟩, ?_⟩
          apply Fin.ext
          have hne : x.1 - jStar.1 + 1 ≠ 0 := by omega
          simp only [emb₂, hne, ↓reduceDIte]; omega
    rw [hS, hS₁, hS₂, hA₁, hA₂, ← hunionA, Finset.sum_union hdisjA]
    have hθ0 : θ i0 = ccwAngle (w - v) (u - v) := by
      dsimp only [θ]; rw [fin_zero_next hp3, fin_zero_prev hp3]
    rw [hθ0, hθ₁_0, hθ₁_last, hθ₂_0, hθ₂_1, hsplit_v]
    dsimp only [θ]
    rw [hsplit_z]
    ring
  change ∑ i : Fin p, θ i = _
  rw [hsum_eq]
  have h1 : ∑ i : Fin p₁, θ₁ i = ((p₁ : ℝ) - 2) * Real.pi := hsum₁
  have h2 : ∑ i : Fin p₂, θ₂ i = ((p₂ : ℝ) - 2) * Real.pi := hsum₂
  rw [h1, h2]
  have hcast : (p₁ : ℝ) + (p₂ : ℝ) = (p : ℝ) + 2 := by
    have : p₁ + p₂ = p + 2 := by dsimp only [p₁, p₂]; have := jStar.2; omega
    exact_mod_cast this
  have hmul : ((p₁ : ℝ) + (p₂ : ℝ)) * Real.pi = ((p : ℝ) + 2) * Real.pi :=
    congrArg (· * Real.pi) hcast
  linarith

private theorem heightDistinctCCW_earClip {p : ℕ} {Qs : Fin p → ℂ}
    (hQs : IsHeightDistinctCCW Qs) (hp4 : 4 ≤ p)
    (ih : ∀ m < p, ∀ Q : Fin m → ℂ, IsHeightDistinctCCW Q →
      ∑ i : Fin m, ccwAngle (Q (finRotate m i) - Q i) (Q ((finRotate m).symm i) - Q i) =
        ((m : ℝ) - 2) * Real.pi)
    (h0_min : ∀ j : Fin p, (Qs ⟨0, by omega⟩).im ≤ (Qs j).im)
    (hSne : ¬ ∃ j : Fin p, j.1 ≠ 0 ∧ j.1 ≠ 1 ∧ j.1 ≠ p - 1 ∧
      Qs j ∈ closedTri (Qs ⟨0, by omega⟩) (Qs ⟨1, by omega⟩) (Qs ⟨p - 1, by omega⟩)) :
    ∑ i : Fin p, ccwAngle (Qs (finRotate p i) - Qs i) (Qs ((finRotate p).symm i) - Qs i) =
      ((p : ℝ) - 2) * Real.pi := by
  classical
  have hp3 : 3 ≤ p := by omega
  set i0 : Fin p := ⟨0, by omega⟩
  set i1 : Fin p := ⟨1, by omega⟩
  set il : Fin p := ⟨p - 1, by omega⟩
  set v := Qs i0; set w := Qs i1; set u := Qs il
  have hD : 0 < cross2D (w - v) (u - v) := heightDistinctCCW_lowest_cross2D_pos hQs hp3 h0_min
  have hDne : cross2D (w - v) (u - v) ≠ 0 := hD.ne'
  have hvw_im : 0 < (w - v).im :=
    sub_pos.mpr (lt_of_le_of_ne (h0_min i1) (hQs.2.1.ne (by
      intro h; have := congrArg Fin.val h; simp [i0, i1] at this)))
  have huv_im : 0 < (u - v).im :=
    sub_pos.mpr (lt_of_le_of_ne (h0_min il) (hQs.2.1.ne (by
      intro h; have := congrArg Fin.val h; simp [i0, il] at this; omega)))
  have hempty : ∀ j : Fin p, j.1 ≠ 0 → j.1 ≠ 1 → j.1 ≠ p - 1 → Qs j ∉ closedTri v w u := by
    intro j h0 h1 hl ht
    exact hSne ⟨j, h0, h1, hl, ht⟩
  have hdisj_wu : ∀ j : Fin p, Disjoint (openSegment ℝ w u)
      (segment ℝ (Qs j) (Qs (finRotate p j))) := by
    intro j
    refine Set.disjoint_left.mpr fun x hx ↦ ?_
    obtain ⟨hV, hW, hU⟩ := bary_of_mem_openSegment_wu hDne hx
    exact notMem_edge_of_no_vert_in_closedTri hQs.1 hp4 hD hempty hV.ge hW hU j
  let m : ℂ := AffineMap.lineMap w u (1 / 2 : ℝ)
  have hm_bary : baryV v w u m = 0 ∧ baryW v w u m = 1 / 2 ∧ baryU v w u m = 1 / 2 := by
    dsimp only [m]
    rw [baryV_lineMap, baryW_lineMap, baryU_lineMap]
    obtain ⟨hw1, hw2, hw3⟩ := bary_at_w hDne
    obtain ⟨hu1, hu2, hu3⟩ := bary_at_u hDne
    rw [hw1, hw2, hw3, hu1, hu2, hu3]; norm_num
  have hdisj_vm : ∀ j : Fin p, Disjoint (openSegment ℝ v m)
      (segment ℝ (Qs j) (Qs (finRotate p j))) := by
    intro j
    refine Set.disjoint_left.mpr fun x hx ↦ ?_
    rw [openSegment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have hV : 0 ≤ baryV v w u (AffineMap.lineMap v m t) := by
      rw [baryV_lineMap, bary_at_v.1, hm_bary.1]; nlinarith [ht.2]
    have hW : 0 < baryW v w u (AffineMap.lineMap v m t) := by
      rw [baryW_lineMap, bary_at_v.2.1, hm_bary.2.1]; nlinarith [ht.1]
    have hU : 0 < baryU v w u (AffineMap.lineMap v m t) := by
      rw [baryU_lineMap, bary_at_v.2.2, hm_bary.2.2]; nlinarith [ht.1]
    exact notMem_edge_of_no_vert_in_closedTri hQs.1 hp4 hD hempty hV hW hU j
  have hm_notMem : ∀ j : Fin p, m ∉ segment ℝ (Qs j) (Qs (finRotate p j)) := fun j ↦
    notMem_edge_of_no_vert_in_closedTri hQs.1 hp4 hD hempty hm_bary.1.ge
      (by linarith [hm_bary.2.1]) (by linarith [hm_bary.2.2]) j
  -- Compute `polyParity Qs (lineMap v m t) = true` for all `t ∈ (0, 1]`, in particular at `m`!
  have hm_sub : m - v = (1 / 2 : ℝ) • (w - v) + (1 / 2 : ℝ) • (u - v) := by
    dsimp only [m]; rw [AffineMap.lineMap_apply_module']
    simp only [Complex.real_smul]; push_cast; ring
  have hmv_im : 0 < (m - v).im := by
    rw [hm_sub]; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]; linarith
  have hcross_wm : 0 < cross2D (w - v) (m - v) := by
    have : cross2D (w - v) (m - v) = (1 / 2) * cross2D (w - v) (u - v) := by
      rw [hm_sub]; simp only [cross2D_eq_re_im, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero]; ring
    linarith
  have hcross_mu : 0 < cross2D (m - v) (u - v) := by
    have : cross2D (m - v) (u - v) = (1 / 2) * cross2D (w - v) (u - v) := by
      rw [hm_sub]; simp only [cross2D_eq_re_im, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero]; ring
    linarith
  have hv_ne_w : w - v ≠ 0 :=
    hQs.1.edge_vec_ne_zero i0 |> fun h ↦ by rwa [fin_zero_next hp3] at h
  have hv_ne_u : u - v ≠ 0 :=
    hQs.1.prev_vec_ne_zero i0 |> fun h ↦ by rwa [fin_zero_prev hp3] at h
  have hv_ne_m : m - v ≠ 0 := fun h ↦ hmv_im.ne' (by simp [h])
  have hsbtw_vm : sbtw ((w - v).arg : Real.Angle) ((m - v).arg : Real.Angle)
      ((u - v).arg : Real.Angle) :=
    sbtw_of_cross2D_pos hv_ne_w hv_ne_m hv_ne_u hcross_wm hcross_mu hD
  have hpar_vm : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
    polyParity Qs (AffineMap.lineMap v m t) = true := by
    intro t ht
    have h := polyParity_openSegment_eq_decide_sbtw hQs i0 (b := m) hmv_im.ne'
      (by
        rw [fin_zero_next hp3]; intro heq
        have := (cross2D_pos_iff_div_im_pos hv_ne_w).mp hcross_wm
        have hd := Complex.arg_div_coe_angle hv_ne_m hv_ne_w
        rw [heq, sub_self] at hd
        have h0 := (Complex.arg_eq_zero_iff.mp (by
          simpa [Complex.arg_coe_angle_toReal_eq_arg] using congrArg Real.Angle.toReal hd)).2
        linarith)
      (by
        rw [fin_zero_prev hp3]; intro heq
        have := (cross2D_pos_iff_div_im_pos hv_ne_m).mp hcross_mu
        have hd := Complex.arg_div_coe_angle hv_ne_u hv_ne_m
        rw [← heq, sub_self] at hd
        have h0 := (Complex.arg_eq_zero_iff.mp (by
          simpa [Complex.arg_coe_angle_toReal_eq_arg] using congrArg Real.Angle.toReal hd)).2
        linarith)
      hdisj_vm ht
    rw [fin_zero_next hp3, fin_zero_prev hp3] at h
    rw [h]; exact @decide_eq_true _ (Classical.propDecidable _) hsbtw_vm
  have hpar_m : polyParity Qs m = true := by
    have h12 : polyParity Qs (AffineMap.lineMap v m (1 / 2 : ℝ)) = true :=
      hpar_vm (1 / 2) (by norm_num)
    have hseg_sub : ∀ j : Fin p, Disjoint (segment ℝ (Qs j) (Qs (finRotate p j)))
        (segment ℝ (AffineMap.lineMap v m (1 / 2 : ℝ)) m) := by
      intro j
      refine Set.disjoint_right.mpr fun x hx ↦ ?_
      rcases eq_or_ne x m with rfl | hxm
      · exact hm_notMem j
      · have hopen : x ∈ openSegment ℝ v m := by
          rw [segment_eq_image_lineMap] at hx
          obtain ⟨s, hs, rfl⟩ := hx
          have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h ↦ hxm (by simp [h])
          rw [openSegment_eq_image_lineMap]
          refine ⟨1 / 2 + s / 2, ⟨by linarith [hs.1], by linarith⟩, ?_⟩
          simp only [AffineMap.lineMap_apply_module', smul_add, smul_sub, smul_smul]; module
        exact Set.disjoint_left.mp (hdisj_vm j) hopen
    have hconst := polyParity_eq_of_disjoint_segment
      (fun j ↦ hQs.2.1.ne (finRotate_ne_self (by omega) j).symm)
      (by rw [lineMap_im]; intro h; simp only [Complex.sub_im] at hmv_im; linarith)
      hseg_sub
    exact hconst.trans h12
  -- Deduce `sbtw (Qs (finRotate p i1) - w) (u - w) (v - w)` and
  -- `sbtw (v - u) (w - u) (Qs ((finRotate p).symm il) - u)`.
  have huw_im : (u - w).im ≠ 0 := sub_ne_zero.mpr (hQs.2.1.ne (by
    intro h; have := congrArg Fin.val h; simp [i1, il] at this; omega))
  have hwu_im : (w - u).im ≠ 0 :=
    fun h ↦ huw_im (by simp only [Complex.sub_im] at h ⊢; linarith)
  have hcross_uwv : 0 < cross2D (u - w) (v - w) := by
    have : cross2D (u - w) (v - w) = cross2D (w - v) (u - v) := by
      simp only [cross2D_eq_re_im, Complex.sub_re, Complex.sub_im]; ring
    linarith
  have hcross_vuw : 0 < cross2D (v - u) (w - u) := by
    have : cross2D (v - u) (w - u) = cross2D (w - v) (u - v) := by
      simp only [cross2D_eq_re_im, Complex.sub_re, Complex.sub_im]; ring
    linarith
  have huw_ne0 : u - w ≠ 0 := fun h ↦ huw_im (by simp [h])
  have hwu_ne0 : w - u ≠ 0 := fun h ↦ hwu_im (by simp [h])
  have hvw'_ne0 : v - w ≠ 0 := neg_ne_zero.mp (by rwa [neg_sub])
  have hvu_ne0 : v - u ≠ 0 := neg_ne_zero.mp (by rwa [neg_sub])
  have huw_ne_out : ((u - w).arg : Real.Angle) ≠
      ((Qs (finRotate p i1) - w).arg : Real.Angle) := by
    intro heq
    rcases mem_segment_or_of_arg_eq (hQs.1.edge_vec_ne_zero i1) huw_ne0 heq with h1 | h2
    · have hne2 : finRotate p i1 ≠ il := by
        intro h; have hv := (val_finRotate (by omega) i1).symm.trans (congrArg Fin.val h)
        simp only [i1, il] at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      exact hQs.1.vert_notMem_segment (i := i1) (k := il)
        (fun h ↦ by have := congrArg Fin.val h; simp [i1, il] at this; omega) hne2.symm h1
    · have hne2 : finRotate p i1 ≠ il := by
        intro h; have hv := (val_finRotate (by omega) i1).symm.trans (congrArg Fin.val h)
        simp only [i1, il] at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hmem : Qs (finRotate p i1) ∈ openSegment ℝ w u :=
        mem_openSegment_of_mem_segment_ne h2 (hQs.1.2.1.ne (finRotate_ne_self (by omega) i1))
          (hQs.1.2.1.ne hne2)
      exact Set.disjoint_left.mp (hdisj_wu i1) hmem (right_mem_segment ℝ _ _)
  have huw_ne_in : ((u - w).arg : Real.Angle) ≠
      ((Qs ((finRotate p).symm i1) - w).arg : Real.Angle) := by
    have hprev1 : (finRotate p).symm i1 = i0 :=
      ((finRotate p).symm_apply_eq).mpr (fin_zero_next hp3).symm
    rw [hprev1]; intro heq
    have := (cross2D_pos_iff_div_im_pos huw_ne0).mp hcross_uwv
    have hd := Complex.arg_div_coe_angle hvw'_ne0 huw_ne0
    rw [← heq, sub_self] at hd
    have h0 := (Complex.arg_eq_zero_iff.mp (by
      simpa [Complex.arg_coe_angle_toReal_eq_arg] using congrArg Real.Angle.toReal hd)).2
    linarith
  have hsbtw_w : sbtw ((Qs (finRotate p i1) - w).arg : Real.Angle)
      ((u - w).arg : Real.Angle) ((v - w).arg : Real.Angle) := by
    have h := polyParity_openSegment_eq_decide_sbtw hQs i1 (b := u) huw_im
      huw_ne_out huw_ne_in hdisj_wu (t₀ := 1 / 2) (by norm_num)
    have hprev1 : (finRotate p).symm i1 = i0 :=
      ((finRotate p).symm_apply_eq).mpr (fin_zero_next hp3).symm
    rw [hprev1] at h
    change polyParity Qs m = _ at h
    rw [hpar_m] at h
    by_contra hnot
    rw [@decide_eq_false _ (Classical.propDecidable _) hnot] at h
    exact Bool.noConfusion h
  have hwu_ne_out : ((w - u).arg : Real.Angle) ≠
      ((Qs (finRotate p il) - u).arg : Real.Angle) := by
    rw [fin_last_next hp3]; intro heq
    have := (cross2D_pos_iff_div_im_pos hvu_ne0).mp hcross_vuw
    have hd := Complex.arg_div_coe_angle hwu_ne0 hvu_ne0
    rw [heq, sub_self] at hd
    have h0 := (Complex.arg_eq_zero_iff.mp (by
      simpa [Complex.arg_coe_angle_toReal_eq_arg] using congrArg Real.Angle.toReal hd)).2
    linarith
  have hwu_ne_in : ((w - u).arg : Real.Angle) ≠
      ((Qs ((finRotate p).symm il) - u).arg : Real.Angle) := by
    intro heq
    have hne_pl : (finRotate p).symm il ≠ i1 := by
      intro h; have h1 := congrArg (finRotate p) h
      rw [Equiv.apply_symm_apply] at h1
      have hv := (val_finRotate (by omega) i1).symm.trans (congrArg Fin.val h1.symm)
      simp only [i1, il] at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    rcases mem_segment_or_of_arg_eq (hQs.1.prev_vec_ne_zero il) hwu_ne0 heq with h1 | h2
    · rw [segment_symm] at h1
      have hns := hQs.1.vert_notMem_segment (i := (finRotate p).symm il) (k := i1)
        hne_pl.symm (by
          rw [Equiv.apply_symm_apply]; intro h
          have := congrArg Fin.val h; simp [i1, il] at this; omega)
      rw [Equiv.apply_symm_apply] at hns
      exact hns h1
    · have hmem : Qs ((finRotate p).symm il) ∈ openSegment ℝ w u := by
        rw [openSegment_symm]
        exact mem_openSegment_of_mem_segment_ne h2
          (hQs.1.2.1.ne (finRotate_symm_ne_self (by omega) il))
          (hQs.1.2.1.ne hne_pl)
      exact Set.disjoint_left.mp (hdisj_wu ((finRotate p).symm il)) hmem
        (left_mem_segment ℝ _ _)
  have hsbtw_u : sbtw ((v - u).arg : Real.Angle) ((w - u).arg : Real.Angle)
      ((Qs ((finRotate p).symm il) - u).arg : Real.Angle) := by
    have h := polyParity_openSegment_eq_decide_sbtw hQs il (b := w) hwu_im
      hwu_ne_out hwu_ne_in (fun j ↦ by rw [openSegment_symm]; exact hdisj_wu j)
      (t₀ := 1 / 2) (by norm_num)
    rw [fin_last_next hp3] at h
    have hm_eq : AffineMap.lineMap u w (1 / 2 : ℝ) = m := by
      dsimp only [m]; simp only [AffineMap.lineMap_apply_module']; ring_nf; module
    rw [hm_eq, hpar_m] at h
    by_contra hnot
    rw [@decide_eq_false _ (Classical.propDecidable _) hnot] at h
    exact Bool.noConfusion h
  -- Construct the `(p - 1)`-gon `Q' : Fin (p - 1) → ℂ` deleting `v = Qs 0`.
  let p' : ℕ := p - 1
  have hp'_ge3 : 3 ≤ p' := by omega
  have hp'_lt : p' < p := by omega
  let emb' : Fin p' → Fin p := fun k ↦ ⟨k.1 + 1, by omega⟩
  have hemb'_inj : Injective emb' := fun a b h ↦ Fin.ext (by
    have := congrArg Fin.val h; simp [emb'] at this; omega)
  let Q' : Fin p' → ℂ := fun k ↦ Qs (emb' k)
  have hemb'_next : ∀ k : Fin p', k.1 ≠ p' - 1 →
      emb' (finRotate p' k) = finRotate p (emb' k) := by
    intro k hk; apply Fin.ext
    simp only [emb']
    rw [val_finRotate (by omega), val_finRotate (by omega)]
    have hk2 := k.2
    rw [Nat.mod_eq_of_lt (by dsimp only [p'] at hk hk2 ⊢; omega),
      Nat.mod_eq_of_lt (by dsimp only [p'] at hk hk2 ⊢; omega)]
  have hemb'_last : emb' ⟨p' - 1, by omega⟩ = il := Fin.ext (by simp [emb', il, p']; omega)
  have hemb'_zero : emb' ⟨0, by omega⟩ = i1 := Fin.ext rfl
  have hQ'_simple : IsSimplePolygon Q' := by
    refine ⟨hp'_ge3, hQs.1.2.1.comp hemb'_inj, fun a b hab ↦ ?_⟩
    by_cases ha : a.1 = p' - 1
    · have ha_eq : a = ⟨p' - 1, by omega⟩ := Fin.ext ha
      have hb : b.1 ≠ p' - 1 := fun h ↦ hab (ha_eq.trans (Fin.ext h).symm)
      rw [ha_eq]; dsimp only [Q']; rw [fin_last_next hp'_ge3, hemb'_last, hemb'_zero,
        hemb'_next b hb, openSegment_symm]
      exact Set.disjoint_iff_inter_eq_empty.mp (hdisj_wu (emb' b))
    · by_cases hb : b.1 = p' - 1
      · have hb_eq : b = ⟨p' - 1, by omega⟩ := Fin.ext hb
        rw [hb_eq]; dsimp only [Q']; rw [fin_last_next hp'_ge3, hemb'_last, hemb'_zero,
          hemb'_next a ha]
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx_open hx_seg
        rcases eq_or_ne x u with rfl | hxu
        · exact hQs.1.vert_notMem_segment (i := emb' a) (k := il)
            (by intro h; have := congrArg Fin.val h; simp [emb', il, p'] at this; omega)
            (by intro h
                have hmem := hx_open
                rw [h.symm] at hmem
                have heq_p := right_mem_openSegment_iff.mp hmem
                exact finRotate_ne_self (by omega) (emb' a)
                  (hQs.1.2.1 (heq_p.trans (congrArg Qs h))).symm)
            (openSegment_subset_segment ℝ _ _ hx_open)
        · rcases eq_or_ne x w with rfl | hxw
          · exact hQs.1.vert_notMem_segment (i := emb' a) (k := i1)
              (by intro h
                  have hmem := hx_open
                  rw [h.symm] at hmem
                  exact finRotate_ne_self (by omega) i1
                    (hQs.1.2.1 (left_mem_openSegment_iff.mp hmem)).symm)
              (by intro h; have hv := congrArg Fin.val h
                  rw [val_finRotate (by omega)] at hv; simp only [emb', i1] at hv
                  rw [Nat.mod_eq_of_lt (by have := a.2; omega)] at hv; omega)
              (openSegment_subset_segment ℝ _ _ hx_open)
          · exact Set.disjoint_left.mp (hdisj_wu (emb' a))
              (by rw [openSegment_symm]; exact mem_openSegment_of_mem_segment_ne hx_seg hxu hxw)
              (openSegment_subset_segment ℝ _ _ hx_open)
      · dsimp only [Q']; rw [hemb'_next a ha, hemb'_next b hb]
        exact hQs.1.2.2 (emb' a) (emb' b) (hemb'_inj.ne hab)
  -- Prove `IsHeightDistinctCCW Q'` via `polyParity Q' z = polyParity Qs z + polyParity T z`!
  let T : Fin 3 → ℂ := ![v, w, u]
  have hT_ccw : IsHeightDistinctCCW T := by
    have hT_inj : Injective T := by
      intro a b hab; fin_cases a <;> fin_cases b <;> try rfl
      all_goals exfalso; simp only [T] at hab
      all_goals
        have hval := congrArg Fin.val (hQs.1.2.1 hab)
        simp only [i0, i1, il] at hval; omega
    have hT_im : Injective (fun k : Fin 3 ↦ (T k).im) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> try rfl
      all_goals exfalso; simp only [T] at hab
      all_goals
        have hval := congrArg Fin.val (hQs.2.1 hab)
        simp only [i0, i1, il] at hval; omega
    refine ⟨⟨le_rfl, hT_inj, fun a b hab ↦ ?_⟩, hT_im, fun a₀ ha₀ ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
      · -- (0, 1): `openSegment v w` vs `segment w u`
        change openSegment ℝ v w ∩ segment ℝ w u = ∅
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx1 hx2
        rw [openSegment_eq_image_lineMap] at hx1; rw [segment_eq_image_lineMap] at hx2
        obtain ⟨t, ht, rfl⟩ := hx1; obtain ⟨s, _, hs⟩ := hx2
        have h1 := congrArg (baryV v w u) hs
        rw [baryV_lineMap, baryV_lineMap, (bary_at_w hDne).1, (bary_at_u hDne).1,
          bary_at_v.1] at h1
        linarith [ht.2]
      · -- (0, 2): `openSegment v w` vs `segment u v`
        change openSegment ℝ v w ∩ segment ℝ u v = ∅
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx1 hx2
        rw [segment_symm] at hx2
        have h := (bary_of_mem_segment_vu hDne hx2).2.1
        rw [openSegment_eq_image_lineMap] at hx1; obtain ⟨t, ht, rfl⟩ := hx1
        rw [baryW_lineMap, bary_at_v.2.1, (bary_at_w hDne).2.1] at h; linarith [ht.1]
      · -- (1, 0): `openSegment w u` vs `segment v w`
        change openSegment ℝ w u ∩ segment ℝ v w = ∅
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx1 hx2
        exact (bary_of_mem_openSegment_wu hDne hx1).2.2.ne'
          (bary_of_mem_segment_vw hDne hx2).2.2
      · -- (1, 2): `openSegment w u` vs `segment u v`
        change openSegment ℝ w u ∩ segment ℝ u v = ∅
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx1 hx2
        rw [segment_symm] at hx2
        exact (bary_of_mem_openSegment_wu hDne hx1).2.1.ne'
          (bary_of_mem_segment_vu hDne hx2).2.1
      · -- (2, 0): `openSegment u v` vs `segment v w`
        change openSegment ℝ u v ∩ segment ℝ v w = ∅
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx1 hx2
        have h := (bary_of_mem_segment_vw hDne hx2).2.2
        rw [openSegment_eq_image_lineMap] at hx1; obtain ⟨t, ht, rfl⟩ := hx1
        rw [baryU_lineMap, (bary_at_u hDne).2.2, bary_at_v.2.2] at h; linarith [ht.2]
      · -- (2, 1): `openSegment u v` vs `segment w u`
        change openSegment ℝ u v ∩ segment ℝ w u = ∅
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx1 hx2
        rw [openSegment_eq_image_lineMap] at hx1; rw [segment_eq_image_lineMap] at hx2
        obtain ⟨t, ht, rfl⟩ := hx1; obtain ⟨s, _, hs⟩ := hx2
        have h1 := congrArg (baryV v w u) hs
        rw [baryV_lineMap, baryV_lineMap, (bary_at_w hDne).1, (bary_at_u hDne).1,
          bary_at_v.1] at h1
        linarith [ht.1]
    · fin_cases a₀
      · exact hD
      · exfalso
        have hle : w.im ≤ v.im := ha₀ 0
        simp only [Complex.sub_im] at hvw_im; linarith
      · exfalso
        have hle : u.im ≤ v.im := ha₀ 0
        simp only [Complex.sub_im] at huv_im; linarith
  have hpar_xor : ∀ z : ℂ, polyParity Q' z = polyParity Qs z + polyParity T z := by
    intro z
    rw [polyParity_eq_rayParity, polyParity_eq_rayParity, polyParity_eq_rayParity]; unfold rayParity
    have hite : ∀ P : Prop, (if P then (true : Bool) else 0) = decide P := fun P ↦ by
      by_cases h : P <;> simp [h, Bool.zero_eq_false]
    simp only [hite]
    have hT_sum : ∑ i : Fin 3, decide (RayCrosses (polyStart T i) (polyEnd T i) z) =
        decide (RayCrosses v w z) + decide (RayCrosses w u z) + decide (RayCrosses u v z) := by
      rw [Fin.sum_univ_three]
      change decide (RayCrosses v w z) + decide (RayCrosses w u z) +
          decide (RayCrosses u v z) = _
      rfl
    have hQ_split : ∑ i : Fin p, decide (RayCrosses (polyStart Qs i) (polyEnd Qs i) z) =
        decide (RayCrosses v w z) + decide (RayCrosses u v z) +
          ∑ k ∈ (Finset.univ : Finset (Fin p')).erase ⟨p' - 1, by omega⟩,
            decide (RayCrosses (Qs (emb' k)) (Qs (finRotate p (emb' k))) z) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hmem_l : il ∈ (Finset.univ : Finset (Fin p)).erase i0 :=
        Finset.mem_erase.mpr ⟨by
          intro h; have := congrArg Fin.val h; simp [i0, il] at this; omega,
          Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem_l]
      have h0 : decide (RayCrosses (polyStart Qs i0) (polyEnd Qs i0) z) =
          decide (RayCrosses v w z) := by
        have hn : finRotate p i0 = i1 := fin_zero_next hp3
        simp only [polyStart_eq, polyEnd_eq, hn]; rfl
      have hl : decide (RayCrosses (polyStart Qs il) (polyEnd Qs il) z) =
          decide (RayCrosses u v z) := by
        have hn : finRotate p il = i0 := fin_last_next hp3
        simp only [polyStart_eq, polyEnd_eq, hn]; rfl
      have hmid : ∑ i ∈ ((Finset.univ : Finset (Fin p)).erase i0).erase il,
            decide (RayCrosses (polyStart Qs i) (polyEnd Qs i) z) =
          ∑ k ∈ (Finset.univ : Finset (Fin p')).erase ⟨p' - 1, by omega⟩,
            decide (RayCrosses (Qs (emb' k)) (Qs (finRotate p (emb' k))) z) := by
        refine (Finset.sum_nbij (i := emb') ?_ ?_ ?_ ?_).symm
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
          refine ⟨fun h ↦ hk (Fin.ext (by
            have hv := congrArg Fin.val h; simp [emb', il] at hv; dsimp only [p']; omega)),
            fun h ↦ by have := congrArg Fin.val h; simp [emb', i0] at this⟩
        · intro a _ b _ h; exact hemb'_inj h
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hx
          have hx0 : x.1 ≠ 0 := fun h ↦ hx.2 (Fin.ext h)
          have hxl : x.1 ≠ p - 1 := fun h ↦ hx.1 (Fin.ext h)
          exact ⟨⟨x.1 - 1, by have := x.2; omega⟩,
            Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by
              intro h; have := congrArg Fin.val h; simp [p'] at this; omega,
              Finset.mem_univ _⟩),
            Fin.ext (by simp [emb']; omega)⟩
        · intro k _; rfl
      rw [h0, hl, hmid]; ring
    have hQ'_split : ∑ k : Fin p', decide (RayCrosses (polyStart Q' k) (polyEnd Q' k) z) =
        decide (RayCrosses w u z) +
          ∑ k ∈ (Finset.univ : Finset (Fin p')).erase ⟨p' - 1, by omega⟩,
            decide (RayCrosses (Qs (emb' k)) (Qs (finRotate p (emb' k))) z) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨p' - 1, by omega⟩)]
      congr 1
      · simp only [polyStart_eq, polyEnd_eq, Q', fin_last_next hp'_ge3, hemb'_last, hemb'_zero]
        exact decide_eq_decide.mpr (rayCrosses_reverse w u z)
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkl : k.1 ≠ p' - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        simp only [polyStart_eq, polyEnd_eq, Q', hemb'_next k hkl]
    rw [hQ'_split, hQ_split, hT_sum]
    have hcancel : ∀ a b c s : Bool, (a + b + s) + (a + c + b) = c + s := by
      intro a b c s; cases a <;> cases b <;> cases c <;> cases s <;> decide
    exact (hcancel _ _ _ _).symm
  -- Pick a test point `p_test = lineMap v m t₀` (`t₀ ∈ {1/2, 1/3}`) with `p_test.im ≠ w.im`.
  let t₀ : ℝ := if (AffineMap.lineMap v m (1 / 2 : ℝ)).im = w.im then 1 / 3 else 1 / 2
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := by dsimp only [t₀]; split_ifs <;> norm_num
  let p_test : ℂ := AffineMap.lineMap v m t₀
  have hptest_im : (p_test - w).im ≠ 0 := by
    dsimp only [p_test, t₀]
    split_ifs with h
    · intro h2
      rw [Complex.sub_im, lineMap_im] at h2
      rw [lineMap_im] at h
      simp only [Complex.sub_im] at hmv_im; linarith
    · exact sub_ne_zero.mpr h
  have hptest_bary : 0 < baryV v w u p_test ∧ 0 < baryW v w u p_test ∧
      0 < baryU v w u p_test := by
    dsimp only [p_test]
    rw [baryV_lineMap, baryW_lineMap, baryU_lineMap, bary_at_v.1, bary_at_v.2.1,
      bary_at_v.2.2, hm_bary.1, hm_bary.2.1, hm_bary.2.2]
    exact ⟨by linarith [ht₀.2], by linarith [ht₀.1], by linarith [ht₀.1]⟩
  have hpar_T_ptest : polyParity T p_test = true := by
    have hdisj_T : ∀ j : Fin 3, Disjoint (openSegment ℝ (T 0) m)
        (segment ℝ (T j) (T (finRotate 3 j))) := by
      intro j
      refine Set.disjoint_left.mpr fun x hx hseg ↦ ?_
      have hx' : x ∈ openSegment ℝ v m := hx
      rw [openSegment_eq_image_lineMap] at hx'
      obtain ⟨t, ht, rfl⟩ := hx'
      have hV : 0 < baryV v w u (AffineMap.lineMap v m t) := by
        rw [baryV_lineMap, bary_at_v.1, hm_bary.1]; linarith [ht.2]
      have hW : 0 < baryW v w u (AffineMap.lineMap v m t) := by
        rw [baryW_lineMap, bary_at_v.2.1, hm_bary.2.1]; linarith [ht.1]
      have hU : 0 < baryU v w u (AffineMap.lineMap v m t) := by
        rw [baryU_lineMap, bary_at_v.2.2, hm_bary.2.2]; linarith [ht.1]
      fin_cases j
      · change AffineMap.lineMap v m t ∈ segment ℝ v w at hseg
        exact hU.ne' (bary_of_mem_segment_vw hDne hseg).2.2
      · change AffineMap.lineMap v m t ∈ segment ℝ w u at hseg
        rw [segment_eq_image_lineMap] at hseg
        obtain ⟨s, _, hs⟩ := hseg
        have h1 := congrArg (baryV v w u) hs
        rw [baryV_lineMap, (bary_at_w hDne).1, (bary_at_u hDne).1] at h1; linarith
      · change AffineMap.lineMap v m t ∈ segment ℝ u v at hseg
        rw [segment_symm] at hseg
        exact hW.ne' (bary_of_mem_segment_vu hDne hseg).2.1
    have h := polyParity_openSegment_eq_decide_sbtw hT_ccw 0 (b := m) hmv_im.ne'
      (by change ((m - v).arg : Real.Angle) ≠ ((w - v).arg : Real.Angle)
          intro heq; have := (cross2D_pos_iff_div_im_pos hv_ne_w).mp hcross_wm
          have hd := Complex.arg_div_coe_angle hv_ne_m hv_ne_w; rw [heq, sub_self] at hd
          have h0 := (Complex.arg_eq_zero_iff.mp (by
            simpa [Complex.arg_coe_angle_toReal_eq_arg] using congrArg Real.Angle.toReal hd)).2
          linarith)
      (by change ((m - v).arg : Real.Angle) ≠ ((u - v).arg : Real.Angle)
          intro heq; have := (cross2D_pos_iff_div_im_pos hv_ne_m).mp hcross_mu
          have hd := Complex.arg_div_coe_angle hv_ne_u hv_ne_m; rw [← heq, sub_self] at hd
          have h0 := (Complex.arg_eq_zero_iff.mp (by
            simpa [Complex.arg_coe_angle_toReal_eq_arg] using congrArg Real.Angle.toReal hd)).2
          linarith)
      hdisj_T ht₀
    change polyParity T p_test = _ at h
    rw [h]
    exact @decide_eq_true _ (Classical.propDecidable _) (by
      change sbtw ((w - v).arg : Real.Angle) ((m - v).arg : Real.Angle)
        ((u - v).arg : Real.Angle)
      exact hsbtw_vm)
  have hpar_Q'_ptest : polyParity Q' p_test = false := by
    rw [hpar_xor, hpar_vm t₀ ht₀, hpar_T_ptest]; rfl
  -- `openSegment ℝ w p_test` lies strictly in the interior of `△(v, w, u)`, so it misses `Q'`.
  have hdisj_wp : ∀ k : Fin p', Disjoint (openSegment ℝ w p_test)
      (segment ℝ (Q' k) (Q' (finRotate p' k))) := by
    intro k
    refine Set.disjoint_left.mpr fun x hx hseg ↦ ?_
    rw [openSegment_eq_image_lineMap] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have hV : 0 < baryV v w u (AffineMap.lineMap w p_test s) := by
      rw [baryV_lineMap, (bary_at_w hDne).1]; nlinarith [hs.1, hptest_bary.1]
    have hW : 0 < baryW v w u (AffineMap.lineMap w p_test s) := by
      rw [baryW_lineMap, (bary_at_w hDne).2.1]; nlinarith [hs.1, hs.2, hptest_bary.2.1]
    have hU : 0 < baryU v w u (AffineMap.lineMap w p_test s) := by
      rw [baryU_lineMap, (bary_at_w hDne).2.2]; nlinarith [hs.1, hptest_bary.2.2]
    by_cases hkl : k.1 = p' - 1
    · have hk_eq : k = ⟨p' - 1, by omega⟩ := Fin.ext hkl
      rw [hk_eq] at hseg; dsimp only [Q'] at hseg
      rw [fin_last_next hp'_ge3, hemb'_last, hemb'_zero, segment_symm] at hseg
      rw [segment_eq_image_lineMap] at hseg
      obtain ⟨r, _, hr⟩ := hseg
      have := congrArg (baryV v w u) hr
      rw [baryV_lineMap, (bary_at_w hDne).1, (bary_at_u hDne).1] at this; linarith
    · dsimp only [Q'] at hseg; rw [hemb'_next k hkl] at hseg
      exact notMem_edge_of_no_vert_in_closedTri hQs.1 hp4 hD hempty hV.le hW hU (emb' k) hseg
  have hptest_notMem_Q' : ∀ k : Fin p', p_test ∉ segment ℝ (Q' k) (Q' (finRotate p' k)) := by
    intro k hseg
    by_cases hkl : k.1 = p' - 1
    · have hk_eq : k = ⟨p' - 1, by omega⟩ := Fin.ext hkl
      rw [hk_eq] at hseg; dsimp only [Q'] at hseg
      rw [fin_last_next hp'_ge3, hemb'_last, hemb'_zero, segment_symm] at hseg
      rw [segment_eq_image_lineMap] at hseg
      obtain ⟨r, _, hr⟩ := hseg
      have := congrArg (baryV v w u) hr
      rw [baryV_lineMap, (bary_at_w hDne).1,
        (bary_at_u hDne).1] at this; linarith [hptest_bary.1]
    · dsimp only [Q'] at hseg; rw [hemb'_next k hkl] at hseg
      exact notMem_edge_of_no_vert_in_closedTri hQs.1 hp4 hD hempty hptest_bary.1.le
        hptest_bary.2.1 hptest_bary.2.2 (emb' k) hseg
  -- Check direction `d = p_test - w`: lies strictly between `u - w` and `v - w`, hence NOT
  -- in `(Qs (finRotate p i1) - w, u - w)`.
  have hpw_ne0 : p_test - w ≠ 0 := fun h ↦ hptest_im (by simp [h])
  have hcross_up : 0 < cross2D (u - w) (p_test - w) := by
    have : cross2D (u - w) (p_test - w) = baryV v w u p_test * cross2D (w - v) (u - v) := by
      have hr := bary_reconstruct hDne p_test
      have hpw : p_test - w = -(baryV v w u p_test) • (w - v) +
          baryU v w u p_test • (u - w) := by
        calc p_test - w
            = (v + baryW v w u p_test • (w - v) + baryU v w u p_test • (u - v)) - w := by
              rw [hr]
          _ = -(baryV v w u p_test) • (w - v) + baryU v w u p_test • (u - w) := by
              rw [baryV_eq_one_sub]; module
      rw [hpw]
      simp only [cross2D_eq_re_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [this]; exact mul_pos hptest_bary.1 hD
  have hcross_pv : 0 < cross2D (p_test - w) (v - w) := by
    have : cross2D (p_test - w) (v - w) = baryU v w u p_test * cross2D (w - v) (u - v) := by
      have hr := bary_reconstruct hDne p_test
      have hpw : p_test - w = -(1 - baryW v w u p_test) • (w - v) +
          baryU v w u p_test • (u - v) := by
        calc p_test - w
            = (v + baryW v w u p_test • (w - v) + baryU v w u p_test • (u - v)) - w := by
              rw [hr]
          _ = -(1 - baryW v w u p_test) • (w - v) + baryU v w u p_test • (u - v) := by
              module
      rw [hpw]
      simp only [cross2D_eq_re_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [this]; exact mul_pos hptest_bary.2.2 hD
  have hsbtw_upv : sbtw ((u - w).arg : Real.Angle) ((p_test - w).arg : Real.Angle)
      ((v - w).arg : Real.Angle) :=
    sbtw_of_cross2D_pos huw_ne0 hpw_ne0 hvw'_ne0 hcross_up hcross_pv hcross_uwv
  have hnot_sbtw_Q' : ¬ sbtw ((Qs (finRotate p i1) - w).arg : Real.Angle)
      ((p_test - w).arg : Real.Angle) ((u - w).arg : Real.Angle) := by
    intro hbad
    -- `ccwAngle a u < ccwAngle a v` (from `hsbtw_w`), `ccwAngle u p < ccwAngle u v` (from
    -- `hsbtw_upv`),
    -- and `ccwAngle a p < ccwAngle a u` (from `hbad`) contradict `ccwAngle_add_of_sbtw`!
    have ha_ne0 := hQs.1.edge_vec_ne_zero i1
    have h1 := ccwAngle_add_of_sbtw ha_ne0 huw_ne0 hvw'_ne0 hsbtw_w
    have h2 := ccwAngle_add_of_sbtw huw_ne0 hpw_ne0 hvw'_ne0 hsbtw_upv
    have h3 := ccwAngle_add_of_sbtw ha_ne0 hpw_ne0 huw_ne0 hbad
    have h4 : ccwAngle (p_test - w) (u - w) + ccwAngle (u - w) (p_test - w) = 2 * Real.pi :=
      ccwAngle_add_reverse hpw_ne0 huw_ne0 (by
        intro heq; exact (cross2D_pos_iff_div_im_pos huw_ne0).mp hcross_up |>.ne' <|
          (Complex.arg_eq_zero_iff.mp (by
            have hd := Complex.arg_div_coe_angle hpw_ne0 huw_ne0
            rw [heq, sub_self] at hd
            simpa [Complex.arg_coe_angle_toReal_eq_arg] using congrArg Real.Angle.toReal hd)).2)
    have hlt := ccwAngle_lt_two_pi_of_dir_ne ha_ne0 hvw'_ne0 (by
      have := hQs.1.corner_dir_ne i1
      have hprev1 : (finRotate p).symm i1 = i0 :=
        ((finRotate p).symm_apply_eq).mpr (fin_zero_next hp3).symm
      rwa [hprev1] at this)
    linarith [ccwAngle_pos (Qs (finRotate p i1) - w) (p_test - w),
      ccwAngle_pos (p_test - w) (v - w)]
  have hpw_ne_out : ((p_test - w).arg : Real.Angle) ≠
      ((Q' (finRotate p' ⟨0, by omega⟩) - Q' ⟨0, by omega⟩).arg : Real.Angle) := by
    dsimp only [Q']; rw [hemb'_next ⟨0, by omega⟩ (by dsimp only [p']; omega), hemb'_zero]
    intro heq
    have ha_ne0 := hQs.1.edge_vec_ne_zero i1
    have h1 := ccwAngle_add_of_sbtw ha_ne0 huw_ne0 hvw'_ne0 hsbtw_w
    have h2 := ccwAngle_add_of_sbtw huw_ne0 hpw_ne0 hvw'_ne0 hsbtw_upv
    have heq_ccw : ccwAngle (u - w) (p_test - w) + ccwAngle (Qs (finRotate p i1) - w) (u - w) =
        2 * Real.pi := by
      have : ccwAngle (u - w) (p_test - w) = ccwAngle (u - w) (Qs (finRotate p i1) - w) := by
        have hdiv : ((p_test - w) / (u - w)).arg =
          ((Qs (finRotate p i1) - w) / (u - w)).arg := by
          have h1' := Complex.arg_div_coe_angle hpw_ne0 huw_ne0
          have h2' := Complex.arg_div_coe_angle ha_ne0 huw_ne0
          rw [heq, ← h2'] at h1'
          simpa [Complex.arg_coe_angle_toReal_eq_arg] using congrArg Real.Angle.toReal h1'
        exact ccwAngle_eq_of_arg_div_eq hdiv
      rw [this, add_comm]
      exact ccwAngle_add_reverse ha_ne0 huw_ne0 huw_ne_out.symm
    have hlt := ccwAngle_lt_two_pi_of_dir_ne ha_ne0 hvw'_ne0 (by
      have := hQs.1.corner_dir_ne i1
      have hprev1 : (finRotate p).symm i1 = i0 :=
        ((finRotate p).symm_apply_eq).mpr (fin_zero_next hp3).symm
      rwa [hprev1] at this)
    linarith [ccwAngle_pos (p_test - w) (v - w)]
  have hpw_ne_in : ((p_test - w).arg : Real.Angle) ≠
      ((Q' ((finRotate p').symm ⟨0, by omega⟩) - Q' ⟨0, by omega⟩).arg : Real.Angle) := by
    dsimp only [Q']; rw [fin_zero_prev hp'_ge3, hemb'_last, hemb'_zero]
    intro heq
    have := (cross2D_pos_iff_div_im_pos huw_ne0).mp hcross_up
    have hd := Complex.arg_div_coe_angle hpw_ne0 huw_ne0
    rw [heq, sub_self] at hd
    have h0 := (Complex.arg_eq_zero_iff.mp (by
      simpa [Complex.arg_coe_angle_toReal_eq_arg] using congrArg Real.Angle.toReal hd)).2
    linarith
  have hrgc_Q' : rayGermColor (polyStart Q') (polyEnd Q') (fun _ ↦ true) (Q' ⟨0, by omega⟩)
      (Q' (finRotate p' ⟨0, by omega⟩) - Q' ⟨0, by omega⟩) = false := by
    have hev := eventually_polyParity_sector hQ'_simple (hQs.2.1.comp hemb'_inj)
      ⟨0, by omega⟩ (v := p_test - w) hptest_im hpw_ne_out hpw_ne_in
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let s := min (ε / 2) (1 / 2)
    have hs_pos : 0 < s := lt_min (half_pos hε) (by norm_num)
    have hs_lt1 : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hs_ltε : s < ε := (min_le_left _ _).trans_lt (by linarith)
    have hval := hball (y :=
      s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_ltε)
      hs_pos
    have hseg_disj : ∀ k : Fin p', Disjoint (segment ℝ (Q' k) (Q' (finRotate p' k)))
        (segment ℝ (w + s • (p_test - w)) p_test) := by
      intro k
      refine Set.disjoint_right.mpr fun x hx ↦ ?_
      rcases eq_or_ne x p_test with rfl | hxp
      · exact hptest_notMem_Q' k
      · have hopen : x ∈ openSegment ℝ w p_test := by
          rw [segment_eq_image_lineMap] at hx
          obtain ⟨r, hr, rfl⟩ := hx
          have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h ↦ hxp (by simp [h])
          rw [openSegment_eq_image_lineMap]
          refine ⟨s + r * (1 - s), ⟨by nlinarith [hr.1, hs_pos, hs_lt1],
            by nlinarith [hr1, hs_lt1]⟩, ?_⟩
          simp only [AffineMap.lineMap_apply_module', smul_add, smul_sub, smul_smul]; module
        exact Set.disjoint_left.mp (hdisj_wp k) hopen
    have hconst : polyParity Q' (w + s • (p_test - w)) = polyParity Q' p_test :=
      (polyParity_eq_of_disjoint_segment
        (fun k ↦ (hQs.2.1.comp hemb'_inj).ne (finRotate_ne_self (by omega) k).symm)
        (by
          intro h; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im] at h
          exact hptest_im (by simp only [Complex.sub_im]; nlinarith [hs_lt1]))
        hseg_disj).symm
    rw [show polyParity Q' (Q' ⟨0, by omega⟩ + s • (p_test - w)) =
      polyParity Q' (w + s • (p_test - w)) from rfl] at hval
    rw [hconst, hpar_Q'_ptest] at hval
    have hdec : @decide (sbtw ((Q' (finRotate p' ⟨0, by omega⟩) -
      Q' ⟨0, by omega⟩).arg : Real.Angle)
        ((p_test - w).arg : Real.Angle)
        ((Q' ((finRotate p').symm ⟨0, by omega⟩) - Q' ⟨0, by omega⟩).arg : Real.Angle))
        (Classical.propDecidable _) = false := by
      refine @decide_eq_false _ (Classical.propDecidable _) ?_
      dsimp only [Q']
      rw [hemb'_next ⟨0, by omega⟩ (by dsimp only [p']; omega), fin_zero_prev hp'_ge3,
        hemb'_last, hemb'_zero]
      exact hnot_sbtw_Q'
    rw [hdec] at hval
    simpa [Bool.zero_eq_false] using hval.symm
  have hQ'_ccw : IsHeightDistinctCCW Q' :=
    isHeightDistinctCCW_of_germColor_false hQ'_simple (hQs.2.1.comp hemb'_inj) hrgc_Q'
  -- Apply IH to `Q'` and add the clipped triangle!
  have hsum' := ih p' hp'_lt Q' hQ'_ccw
  have hsplit_w : ccwAngle (Qs (finRotate p i1) - w) (v - w) =
      ccwAngle (Qs (finRotate p i1) - w) (u - w) + ccwAngle (u - w) (v - w) :=
    (ccwAngle_add_of_sbtw (hQs.1.edge_vec_ne_zero i1) huw_ne0 hvw'_ne0 hsbtw_w).symm
  have hsplit_u : ccwAngle (v - u) (Qs ((finRotate p).symm il) - u) =
      ccwAngle (v - u) (w - u) + ccwAngle (w - u) (Qs ((finRotate p).symm il) - u) :=
    (ccwAngle_add_of_sbtw hvu_ne0 hwu_ne0 (hQs.1.prev_vec_ne_zero il) hsbtw_u).symm
  let θ : Fin p → ℝ := fun i ↦
    ccwAngle (Qs (finRotate p i) - Qs i) (Qs ((finRotate p).symm i) - Qs i)
  let θ' : Fin p' → ℝ := fun i ↦
    ccwAngle (Q' (finRotate p' i) - Q' i) (Q' ((finRotate p').symm i) - Q' i)
  have hθ'_0 : θ' ⟨0, by omega⟩ = ccwAngle (Qs (finRotate p i1) - w) (u - w) := by
    dsimp only [θ', Q']
    rw [hemb'_next ⟨0, by omega⟩ (by dsimp only [p']; omega), fin_zero_prev hp'_ge3,
      hemb'_last, hemb'_zero]
  have hθ'_last : θ' ⟨p' - 1, by omega⟩ =
      ccwAngle (w - u) (Qs ((finRotate p).symm il) - u) := by
    dsimp only [θ', Q']; rw [fin_last_next hp'_ge3, hemb'_last, hemb'_zero]
    have hp_prev : emb' ((finRotate p').symm ⟨p' - 1, by omega⟩) = (finRotate p).symm il := by
      apply (finRotate p).injective; rw [Equiv.apply_symm_apply]
      have hne_l : ((finRotate p').symm ⟨p' - 1, by omega⟩).1 ≠ p' - 1 := fun h ↦
        finRotate_symm_ne_self (by omega) ⟨p' - 1, by omega⟩ (Fin.ext h)
      rw [← hemb'_next _ hne_l, Equiv.apply_symm_apply, hemb'_last]
    rw [hp_prev]
  have hθ'_mid : ∀ k : Fin p', k.1 ≠ 0 → k.1 ≠ p' - 1 → θ' k = θ (emb' k) := by
    intro k hk0 hkl
    dsimp only [θ', θ, Q']; rw [hemb'_next k hkl]
    have hp_prev : emb' ((finRotate p').symm k) = (finRotate p).symm (emb' k) := by
      apply (finRotate p).injective; rw [Equiv.apply_symm_apply]
      have hne_l : ((finRotate p').symm k).1 ≠ p' - 1 := by
        intro h
        have h1 : (finRotate p').symm k = ⟨p' - 1, by omega⟩ := Fin.ext h
        have h2 := congrArg (finRotate p') h1
        rw [Equiv.apply_symm_apply, fin_last_next hp'_ge3] at h2
        exact hk0 (congrArg Fin.val h2)
      rw [← hemb'_next _ hne_l, Equiv.apply_symm_apply]
    rw [hp_prev]
  have hsum_eq : ∑ i : Fin p, θ i = (∑ i : Fin p', θ' i) +
      (ccwAngle (w - v) (u - v) + ccwAngle (u - w) (v - w) + ccwAngle (v - u) (w - u)) := by
    have hS : ∑ i : Fin p, θ i =
        θ i0 + θ i1 + θ il +
          ∑ i ∈ (((Finset.univ : Finset (Fin p)).erase i0).erase i1).erase il, θ i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hm1 : i1 ∈ (Finset.univ : Finset (Fin p)).erase i0 :=
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0, i1] at this,
          Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hm1]
      have hml : il ∈ ((Finset.univ : Finset (Fin p)).erase i0).erase i1 :=
        Finset.mem_erase.mpr ⟨by
          intro h; have := congrArg Fin.val h; simp [i1, il] at this; omega,
          Finset.mem_erase.mpr ⟨by
            intro h; have := congrArg Fin.val h; simp [i0, il] at this; omega,
            Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hml]; ring
    have hS' : ∑ i : Fin p', θ' i =
        θ' ⟨0, by omega⟩ + θ' ⟨p' - 1, by omega⟩ +
          ∑ i ∈ ((Finset.univ : Finset (Fin p')).erase ⟨0, by omega⟩).erase ⟨p' - 1, by omega⟩,
            θ' i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩)]
      have hml : (⟨p' - 1, by omega⟩ : Fin p') ∈
          (Finset.univ : Finset (Fin p')).erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [p'] at this; omega,
          Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hml]; ring
    have hmid_eq : ∑ i ∈ (((Finset.univ : Finset (Fin p)).erase i0).erase i1).erase il, θ i =
        ∑ i ∈ ((Finset.univ : Finset (Fin p')).erase ⟨0, by omega⟩).erase ⟨p' - 1, by omega⟩,
          θ' i := by
      refine (Finset.sum_nbij (i := emb') ?_ ?_ ?_ ?_).symm
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
        refine ⟨fun h ↦ hk.1 (Fin.ext (by
          have hv := congrArg Fin.val h; simp [emb', il] at hv; dsimp only [p']; omega)),
          fun h ↦ hk.2 (Fin.ext (by
            have hv := congrArg Fin.val h
            simp only [emb', i1] at hv
            exact Nat.add_right_cancel hv)),
          fun h ↦ by have := congrArg Fin.val h; simp [emb', i0] at this⟩
      · intro a _ b _ h; exact hemb'_inj h
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hx
        have hx0 : x.1 ≠ 0 := fun h ↦ hx.2.2 (Fin.ext h)
        have hx1 : x.1 ≠ 1 := fun h ↦ hx.2.1 (Fin.ext h)
        have hxl : x.1 ≠ p - 1 := fun h ↦ hx.1 (Fin.ext h)
        exact ⟨⟨x.1 - 1, by have := x.2; omega⟩,
          Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by
            intro h; have := congrArg Fin.val h; simp [p'] at this; omega,
            Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this; omega,
              Finset.mem_univ _⟩⟩),
          Fin.ext (by simp [emb']; omega)⟩
      · intro k hk
        have hkl : k.1 ≠ p' - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        have hk0 : k.1 ≠ 0 := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
        exact hθ'_mid k hk0 hkl
    rw [hS, hS', hmid_eq]
    have hθ0 : θ i0 = ccwAngle (w - v) (u - v) := by
      dsimp only [θ]; rw [fin_zero_next hp3, fin_zero_prev hp3]
    have hθ1 : θ i1 = ccwAngle (Qs (finRotate p i1) - w) (v - w) := by
      dsimp only [θ]
      have hprev1 : (finRotate p).symm i1 = i0 :=
        ((finRotate p).symm_apply_eq).mpr (fin_zero_next hp3).symm
      rw [hprev1]
    have hθl : θ il = ccwAngle (v - u) (Qs ((finRotate p).symm il) - u) := by
      dsimp only [θ]; rw [fin_last_next hp3]
    rw [hθ0, hθ1, hθl, hθ'_0, hθ'_last, hsplit_w, hsplit_u]
    ring
  change ∑ i : Fin p, θ i = _
  rw [hsum_eq, triangle_ccw_angle_sum hD]
  have h1 : ∑ i : Fin p', θ' i = ((p' : ℝ) - 2) * Real.pi := hsum'
  rw [h1]
  have hcast : (p' : ℝ) + 1 = (p : ℝ) := by
    have : p' + 1 = p := by dsimp only [p']; omega
    exact_mod_cast this
  have hmul : ((p' : ℝ) + 1) * Real.pi = (p : ℝ) * Real.pi := congrArg (· * Real.pi) hcast
  linarith


theorem heightDistinctCCW_interiorAngle_sum :
    ∀ (p : ℕ) (Q : Fin p → ℂ), IsHeightDistinctCCW Q →
      ∑ i : Fin p, ccwAngle (Q (finRotate p i) - Q i) (Q ((finRotate p).symm i) - Q i) =
        ((p : ℝ) - 2) * Real.pi := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro Q hQ
    have hp3 : 3 ≤ p := hQ.1.1
    -- Shift cyclically so that `Q 0` is the unique lowest vertex.
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin p))
      (fun j ↦ (Q j).im) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hshift : (finRotate p ^ i₀.1) ⟨0, by omega⟩ = i₀ := by
      have hval : ∀ m : ℕ, ((finRotate p ^ m) ⟨0, by omega⟩).1 = m % p := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate (by omega), ihm, Nat.mod_add_mod]
      apply Fin.ext; rw [hval, Nat.mod_eq_of_lt i₀.2]
    let Qs : Fin p → ℂ := fun i ↦ Q ((finRotate p ^ i₀.1) i)
    have hQs : IsHeightDistinctCCW Qs := isHeightDistinctCCW_shift hQ i₀.1
    rw [← interiorAngle_sum_shift Q i₀.1]
    change ∑ i : Fin p, ccwAngle (Qs (finRotate p i) - Qs i) (Qs ((finRotate p).symm i) - Qs i) = _
    have h0_min : ∀ j : Fin p, (Qs ⟨0, by omega⟩).im ≤ (Qs j).im := fun j ↦ by
      dsimp only [Qs]; rw [hshift]; exact hi₀ _ (Finset.mem_univ _)
    have hD : 0 < cross2D (Qs ⟨1, by omega⟩ - Qs ⟨0, by omega⟩)
        (Qs ⟨p - 1, by omega⟩ - Qs ⟨0, by omega⟩) :=
      heightDistinctCCW_lowest_cross2D_pos hQs hp3 h0_min
    -- Base case `p = 3`.
    by_cases hp3_eq : p = 3
    · subst hp3_eq
      rw [Fin.sum_univ_three]
      have hf0 : finRotate 3 0 = 1 := rfl
      have hf1 : finRotate 3 1 = 2 := rfl
      have hf2 : finRotate 3 2 = 0 := rfl
      have hs0 : (finRotate 3).symm 0 = 2 := by decide
      have hs1 : (finRotate 3).symm 1 = 0 := by decide
      have hs2 : (finRotate 3).symm 2 = 1 := by decide
      simp only [hf0, hf1, hf2, hs0, hs1, hs2]
      have htri := triangle_ccw_angle_sum hD
      norm_num
      exact htri
    -- Inductive step `p ≥ 4`.
    have hp4 : 4 ≤ p := by omega
    by_cases hSne : ∃ j : Fin p, j.1 ≠ 0 ∧ j.1 ≠ 1 ∧ j.1 ≠ p - 1 ∧
        Qs j ∈ closedTri (Qs ⟨0, by omega⟩) (Qs ⟨1, by omega⟩) (Qs ⟨p - 1, by omega⟩)
    · exact heightDistinctCCW_diagSplit hQs hp4 ih h0_min hSne
    · exact heightDistinctCCW_earClip hQs hp4 ih h0_min hSne

/-- Any `IsCCWSimplePolygon P` can be rotated by `ξ = ε + I` (`ε > 0` small) so that
`i ↦ (ξ * P i).im` strictly preserves `lexCoord`, yielding an `IsHeightDistinctCCW` polygon with
the exact same interior angles. -/
theorem exists_order_preserving_height_rotation {p : ℕ} {P : Fin p → ℂ}
    (hP : IsCCWSimplePolygon P) :
    ∃ ξ : ℂ, ξ ≠ 0 ∧ IsHeightDistinctCCW (fun i ↦ ξ * P i) := by
  classical
  let reGaps : Finset ℝ :=
    ((Finset.univ : Finset (Fin p × Fin p)).filter fun q ↦ (P q.1).re < (P q.2).re).image
      fun q ↦ (P q.2).re - (P q.1).re
  let d : ℝ := if h : reGaps.Nonempty then reGaps.min' h else 1
  have hd_pos : 0 < d := by
    dsimp only [d]; split_ifs with h
    · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp (Finset.min'_mem reGaps h)
      have hlt := (Finset.mem_filter.mp hq).2; linarith
    · norm_num
  let M : ℝ := (∑ q : Fin p × Fin p, |(P q.2).im - (P q.1).im|) + 1
  have hM_pos : 0 < M := by
    dsimp only [M]
    have : 0 ≤ ∑ q : Fin p × Fin p, |(P q.2).im - (P q.1).im| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let ε : ℝ := d / (2 * M)
  have hε_pos : 0 < ε := div_pos hd_pos (by linarith)
  let ξ : ℂ := (ε : ℂ) + Complex.I
  have hξ : ξ ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [ξ] at this
  have hξ_im : ∀ z : ℂ, (ξ * z).im = z.re + ε * z.im := by
    intro z; simp only [ξ, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re,
      add_zero, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, one_mul]; ring
  have hmono : ∀ i j : Fin p, lexCoord (P i) < lexCoord (P j) → (ξ * P i).im < (ξ * P j).im := by
    intro i j hij
    rw [hξ_im, hξ_im]
    rcases Prod.Lex.lt_iff.mp hij with hre | ⟨hre, him⟩
    · simp only [ofLex_lexCoord] at hre
      have hgap : d ≤ (P j).re - (P i).re := by
        have hmem : (P j).re - (P i).re ∈ reGaps :=
          Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre⟩, rfl⟩
        have hne_rg : reGaps.Nonempty := ⟨_, hmem⟩
        simp only [d, hne_rg, ↓reduceDIte]
        exact Finset.min'_le reGaps _ hmem
      have habs : |(P j).im - (P i).im| ≤ M := by
        dsimp only [M]
        have hle := Finset.single_le_sum (f := fun q : Fin p × Fin p ↦ |(P q.2).im - (P q.1).im|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, j))
        linarith
      have hbd : ε * |(P j).im - (P i).im| ≤ d / 2 := by
        dsimp only [ε]
        calc d / (2 * M) * |(P j).im - (P i).im| ≤ d / (2 * M) * M := by gcongr
          _ = d / 2 := by field_simp [hM_pos.ne']
      have hneg : -(ε * |(P j).im - (P i).im|) ≤ ε * ((P j).im - (P i).im) := by
        have := neg_abs_le ((P j).im - (P i).im); nlinarith
      linarith
    · simp only [ofLex_lexCoord] at hre him
      rw [hre]; nlinarith
  refine ⟨ξ, hξ, hP.1.mul_left hξ, fun i j hij ↦ ?_, fun i₀ hi₀ ↦ ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne (lexCoord_injective.ne (hP.1.2.1.ne hne)) with h | h
    · exact (hmono i j h).ne hij
    · exact (hmono j i h).ne hij.symm
  · have hlex_min : ∀ j : Fin p, lexCoord (P i₀) ≤ lexCoord (P j) := fun j ↦ by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (hi₀ j) (hmono j i₀ hlt)
    have hcr := hP.2 i₀ hlex_min
    have hns : 0 < Complex.normSq ξ := Complex.normSq_pos.mpr hξ
    rw [show ξ * P (finRotate p i₀) - ξ * P i₀ = ξ * (P (finRotate p i₀) - P i₀) by ring,
      show ξ * P ((finRotate p).symm i₀) - ξ * P i₀ =
        ξ * (P ((finRotate p).symm i₀) - P i₀) by ring,
      cross2D_mul_left]
    exact mul_pos hns hcr

/-- **Interior Angle Sum of a Simple Polygon**: for any counterclockwise simple `p`-gon `P` in `ℂ`,
the sum of its interior angles equals `(p - 2) * π`. -/
theorem simplePolygon_interiorAngle_sum {p : ℕ} {P : Fin p → ℂ} (hP : IsCCWSimplePolygon P) :
    ∑ i : Fin p, ccwAngle (P (finRotate p i) - P i) (P ((finRotate p).symm i) - P i) =
      ((p : ℝ) - 2) * Real.pi := by
  obtain ⟨ξ, hξ, hQ⟩ := exists_order_preserving_height_rotation hP
  have hsum := heightDistinctCCW_interiorAngle_sum p (fun i ↦ ξ * P i) hQ
  convert hsum using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, ← mul_sub, ccwAngle_mul_left hξ]

end PolygonAngleSum

end Papers.arxiv_1908_06504

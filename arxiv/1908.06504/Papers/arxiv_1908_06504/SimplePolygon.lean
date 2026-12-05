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

public import CslibFrontier.Foundations.Geometry.Polygonal.RayParityColors
public import Papers.arxiv_1908_06504.RotationBridge

import CslibFrontier.Foundations.Geometry.Polygonal.AngleOrder
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Simple Polygons, Directed CCW Angles, and Local Ray-Parity Sectors

Develops directed counterclockwise sector angles `ccwAngle`, simple polygons `IsSimplePolygon`,
`IsCCWSimplePolygon`, and `IsHeightDistinctCCW` in `ℂ`, and local ray-parity sector
characterization via `Cslib.Polygonal`, laying the groundwork for the interior angle sum formula
in `PolygonAngles.lean`.

## Main definitions

- `cross2D`: planar 2D determinant `u.re * v.im - u.im * v.re`.
- `ccwAngle`: directed counterclockwise angle from ray `a` to ray `b` in `(0, 2π]`.
- `IsSimplePolygon`, `IsCCWSimplePolygon`, `IsHeightDistinctCCW`: simple and
  counterclockwise-oriented `p`-gons in `ℂ`.
- `polyParity`: Jordan ray-parity indicator of a simple polygon.

## Main results

- `angle_le_ccwAngle`: `InnerProductGeometry.angle a b ≤ ccwAngle a b`.
- `ccwAngle_add_of_sbtw`: additivity of `ccwAngle` across an intermediate CCW ray.
- `ccwAngle_gt_mul_of_interior_rays`: `k` interior rays with pairwise angle `> α` force
  `(k + 1) * α < ccwAngle a c`.
- `eventually_polyParity_eq_decide_sbtw`: for a height-distinct CCW simple polygon `Q`, a ray `v`
  from `Q i` enters the interior (`polyParity = true`) iff `sbtw v_out v v_in`.
- `isHeightDistinctCCW_of_germColor_false`: converse orientation characterization via right-side
  germ color.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Polygonal
open scoped Real

section CrossAndCCWAngle

/-- Planar 2D determinant `u.re * v.im - u.im * v.re` (twice the signed triangle area). -/
@[expose] def cross2D (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- Coordinate expansion of the planar determinant `cross2D`. -/
theorem cross2D_eq_re_im (u v : ℂ) : cross2D u v = u.re * v.im - u.im * v.re := rfl

theorem cross2D_antisymm (u v : ℂ) : cross2D u v = -cross2D v u := by
  simp only [cross2D]; ring

theorem cross2D_self (u : ℂ) : cross2D u u = 0 := by
  simp only [cross2D]; ring

theorem cross2D_mul_left (ξ u v : ℂ) :
    cross2D (ξ * u) (ξ * v) = Complex.normSq ξ * cross2D u v := by
  simp only [cross2D, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem cross2D_pos_iff_div_im_pos {a b : ℂ} (ha : a ≠ 0) :
    0 < cross2D a b ↔ 0 < (b / a).im := by
  rw [Complex.div_im]
  have hns : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
  rw [show b.im * a.re / Complex.normSq a - b.re * a.im / Complex.normSq a =
      cross2D a b / Complex.normSq a by simp only [cross2D]; ring]
  exact (div_pos_iff_of_pos_right hns).symm

theorem cross2D_neg_iff_div_im_neg {a b : ℂ} (ha : a ≠ 0) :
    cross2D a b < 0 ↔ (b / a).im < 0 := by
  rw [Complex.div_im]
  have hns : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
  rw [show b.im * a.re / Complex.normSq a - b.re * a.im / Complex.normSq a =
      cross2D a b / Complex.normSq a by simp only [cross2D]; ring]
  exact (div_neg_iff.trans (by simp [hns, not_lt_of_ge hns.le])).symm

theorem cross2D_eq_zero_iff_div_im_eq_zero {a b : ℂ} (ha : a ≠ 0) :
    cross2D a b = 0 ↔ (b / a).im = 0 := by
  rw [Complex.div_im]
  have hns : Complex.normSq a ≠ 0 := (Complex.normSq_pos.mpr ha).ne'
  rw [show b.im * a.re / Complex.normSq a - b.re * a.im / Complex.normSq a =
      cross2D a b / Complex.normSq a by simp only [cross2D]; ring]
  exact (div_eq_zero_iff.trans (by simp [hns])).symm

/-- Directed counterclockwise angle from ray `a` to ray `b`, lying in `(0, 2π]`. -/
@[expose] noncomputable def ccwAngle (a b : ℂ) : ℝ :=
  if 0 < (b / a).arg then (b / a).arg else (b / a).arg + 2 * Real.pi

/-- `ccwAngle a b` depends only on the argument of the quotient `b / a`. -/
theorem ccwAngle_eq_of_arg_div_eq {a b c : ℂ} (h : (b / a).arg = (c / a).arg) :
    ccwAngle a b = ccwAngle a c := by simp only [ccwAngle, h]

theorem ccwAngle_pos (a b : ℂ) : 0 < ccwAngle a b := by
  unfold ccwAngle
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg (b / a), Real.pi_pos]

theorem ccwAngle_le_two_pi (a b : ℂ) : ccwAngle a b ≤ 2 * Real.pi := by
  unfold ccwAngle
  split_ifs with h
  · linarith [Complex.arg_le_pi (b / a), Real.pi_pos]
  · linarith [not_lt.mp h]

theorem ccwAngle_mul_left {ξ : ℂ} (hξ : ξ ≠ 0) (a b : ℂ) :
    ccwAngle (ξ * a) (ξ * b) = ccwAngle a b := by
  simp only [ccwAngle, mul_div_mul_left _ _ hξ]

theorem ccwAngle_coe_angle {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (ccwAngle a b : Real.Angle) = (b.arg : Real.Angle) - (a.arg : Real.Angle) := by
  unfold ccwAngle
  split_ifs <;> simp [Real.Angle.coe_add, Complex.arg_div_coe_angle hb ha]

/-- Unoriented angle never exceeds the directed counterclockwise angle (even at reflex corners). -/
theorem angle_le_ccwAngle {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    InnerProductGeometry.angle a b ≤ ccwAngle a b := by
  rw [angle_eq_abs_arg_div ha hb]
  unfold ccwAngle
  split_ifs with h
  · rw [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]
    linarith [Complex.neg_pi_lt_arg (b / a)]

/-- When `cross2D a b > 0`, the CCW angle equals the unoriented angle (and lies in `(0, π)`). -/
theorem ccwAngle_eq_angle_of_cross2D_pos {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hpos : 0 < cross2D a b) :
    ccwAngle a b = InnerProductGeometry.angle a b := by
  have him : 0 < (b / a).im := (cross2D_pos_iff_div_im_pos ha).mp hpos
  have harg_pos : 0 < (b / a).arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦ ?_
    exact him.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
  rw [angle_eq_abs_arg_div ha hb, ccwAngle, ite_eq_left_iff.mpr (fun h ↦ (h harg_pos).elim),
    abs_of_pos harg_pos]

theorem ccwAngle_lt_two_pi_of_dir_ne {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : (a.arg : Real.Angle) ≠ (b.arg : Real.Angle)) :
    ccwAngle a b < 2 * Real.pi := by
  unfold ccwAngle
  split_ifs with h
  · linarith [Complex.arg_le_pi (b / a), Real.pi_pos]
  · have harg_ne0 : (b / a).arg ≠ 0 := by
      intro h0
      apply hne
      have hd := Complex.arg_div_coe_angle hb ha
      rw [h0] at hd
      exact (sub_eq_zero.mp hd.symm).symm
    have hlt : (b / a).arg < 0 := lt_of_le_of_ne (not_lt.mp h) harg_ne0
    linarith

theorem ccwAngle_add_reverse {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : (a.arg : Real.Angle) ≠ (b.arg : Real.Angle)) :
    ccwAngle a b + ccwAngle b a = 2 * Real.pi := by
  have h1 := ccwAngle_pos a b
  have h2 := ccwAngle_pos b a
  have h3 := ccwAngle_lt_two_pi_of_dir_ne ha hb hne
  have h4 := ccwAngle_lt_two_pi_of_dir_ne hb ha hne.symm
  have hcoe : ((ccwAngle a b + ccwAngle b a : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_add, ccwAngle_coe_angle ha hb, ccwAngle_coe_angle hb ha]
    abel
  rw [Real.Angle.coe_eq_zero_iff] at hcoe
  obtain ⟨k, hk⟩ := hcoe
  rw [zsmul_eq_mul] at hk
  have hk0 : 0 < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
  have hk1 : k = 1 := by
    have h1' : (0 : ℤ) < k := by exact_mod_cast hk0
    have h2' : k < (2 : ℤ) := by exact_mod_cast hk2
    omega
  rw [hk1] at hk
  push_cast at hk
  linarith

private theorem btw_angle_add_right (a b c θ : Real.Angle) :
    btw (a + θ) (b + θ) (c + θ) ↔ btw a b c := by
  induction a using Real.Angle.induction_on with | _ a =>
  induction b using Real.Angle.induction_on with | _ b =>
  induction c using Real.Angle.induction_on with | _ c =>
  induction θ using Real.Angle.induction_on with | _ t =>
  have hp := Real.two_pi_pos
  let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨hp⟩
  change btw ((a + t : ℝ) : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    ((b + t : ℝ) : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    ((c + t : ℝ) : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi)) ↔
    btw (a : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    (b : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    (c : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
  rw [QuotientAddGroup.btw_coe_iff, QuotientAddGroup.btw_coe_iff]
  have hico (x y : ℝ) : toIcoMod hp (x + t) (y + t) = toIcoMod hp x y + t := by
    apply (toIcoMod_eq_iff hp).mpr
    have hmem := toIcoMod_mem_Ico hp x y
    obtain ⟨k, hk⟩ := (toIcoMod_eq_iff hp).mp (rfl : toIcoMod hp x y = toIcoMod hp x y) |>.2
    refine ⟨⟨by linarith [hmem.1], by linarith [hmem.2]⟩, k, ?_⟩
    rw [zsmul_eq_mul] at hk ⊢; linarith
  have hioc (x y : ℝ) : toIocMod hp (x + t) (y + t) = toIocMod hp x y + t := by
    apply (toIocMod_eq_iff hp).mpr
    have hmem := toIocMod_mem_Ioc hp x y
    obtain ⟨k, hk⟩ := (toIocMod_eq_iff hp).mp (rfl : toIocMod hp x y = toIocMod hp x y) |>.2
    refine ⟨⟨by linarith [hmem.1], by linarith [hmem.2]⟩, k, ?_⟩
    rw [zsmul_eq_mul] at hk ⊢; linarith
  rw [hico, hioc]
  constructor <;> intro h <;> linarith

private theorem sbtw_angle_add_right (a b c θ : Real.Angle) :
    sbtw (a + θ) (b + θ) (c + θ) ↔ sbtw a b c := by
  change (btw (a + θ) (b + θ) (c + θ) ∧ ¬ btw (c + θ) (b + θ) (a + θ)) ↔
    (btw a b c ∧ ¬ btw c b a)
  rw [btw_angle_add_right, btw_angle_add_right]

private theorem sbtw_angle_ne_left {a b c : Real.Angle} (h : sbtw a b c) : b ≠ a := by
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rintro rfl; exact h.2 btw_rfl_right

private theorem sbtw_angle_ne_right {a b c : Real.Angle} (h : sbtw a b c) : b ≠ c := by
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rintro rfl; exact h.2 btw_rfl_left

private theorem sbtw_angle_left_ne_right {a b c : Real.Angle} (h : sbtw a b c) : a ≠ c := by
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rintro rfl; exact h.2 btw_rfl_left_right

/-- Characterization of `sbtw` via `ccwAngle`: `b` lies strictly CCW between `a` and `c` iff
`ccwAngle a b < ccwAngle a c` (for distinct ray directions). -/
theorem sbtw_iff_ccwAngle_lt {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : (a.arg : Real.Angle) ≠ (b.arg : Real.Angle))
    (hbc : (b.arg : Real.Angle) ≠ (c.arg : Real.Angle))
    (hac : (a.arg : Real.Angle) ≠ (c.arg : Real.Angle)) :
    sbtw (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle) ↔
      ccwAngle a b < ccwAngle a c := by
  have hrot : ∀ θ : Real.Angle,
      sbtw (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle) ↔
        sbtw ((a.arg : Real.Angle) - θ) ((b.arg : Real.Angle) - θ) ((c.arg : Real.Angle) - θ) := by
    intro θ
    simpa only [sub_eq_add_neg] using
      (sbtw_angle_add_right (a.arg : Real.Angle) (b.arg : Real.Angle)
        (c.arg : Real.Angle) (-θ)).symm
  rw [hrot (a.arg : Real.Angle), sub_self, ← ccwAngle_coe_angle ha hb, ← ccwAngle_coe_angle ha hc]
  have h0b := ccwAngle_pos a b
  have hb2 := ccwAngle_lt_two_pi_of_dir_ne ha hb hab
  have h0c := ccwAngle_pos a c
  have hc2 := ccwAngle_lt_two_pi_of_dir_ne ha hc hac
  have hbc_ne : ccwAngle a b ≠ ccwAngle a c := by
    intro heq
    apply hbc
    have := congrArg (fun x : ℝ ↦ (x : Real.Angle)) heq
    rw [ccwAngle_coe_angle ha hb, ccwAngle_coe_angle ha hc] at this
    exact sub_left_inj.mp this
  let δ := (2 * Real.pi - max (ccwAngle a b) (ccwAngle a c)) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    have hmax : max (ccwAngle a b) (ccwAngle a c) < 2 * Real.pi := max_lt hb2 hc2
    linarith
  have h0' : (0 : ℝ) ∈ Ioo (-δ) (-δ + 2 * Real.pi) :=
    ⟨by linarith, by dsimp [δ]; linarith [le_max_left (ccwAngle a b) (ccwAngle a c), h0b]⟩
  have hb' : ccwAngle a b ∈ Ioo (-δ) (-δ + 2 * Real.pi) :=
    ⟨by linarith, by dsimp [δ]; linarith [le_max_left (ccwAngle a b) (ccwAngle a c), hb2]⟩
  have hc' : ccwAngle a c ∈ Ioo (-δ) (-δ + 2 * Real.pi) :=
    ⟨by linarith, by dsimp [δ]; linarith [le_max_right (ccwAngle a b) (ccwAngle a c), hc2]⟩
  have h := sbtw_angle_iff_cyclic_lt h0' hb' hc' h0b.ne hbc_ne h0c.ne
  simp only [Real.Angle.coe_zero] at h
  rw [h]
  constructor
  · rintro (⟨_, hlt⟩ | ⟨_, hlt⟩ | ⟨hlt, _⟩)
    · exact hlt
    · linarith
    · linarith
  · intro hlt
    exact Or.inl ⟨h0b, hlt⟩

/-- Additivity of `ccwAngle` across a strictly intermediate CCW ray. -/
theorem ccwAngle_add_of_sbtw {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hs : sbtw (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle)) :
    ccwAngle a b + ccwAngle b c = ccwAngle a c := by
  have hab : (a.arg : Real.Angle) ≠ (b.arg : Real.Angle) := (sbtw_angle_ne_left hs).symm
  have hbc : (b.arg : Real.Angle) ≠ (c.arg : Real.Angle) := sbtw_angle_ne_right hs
  have hac : (a.arg : Real.Angle) ≠ (c.arg : Real.Angle) := sbtw_angle_left_ne_right hs
  have hlt : ccwAngle a b < ccwAngle a c := (sbtw_iff_ccwAngle_lt ha hb hc hab hbc hac).mp hs
  have hcoe : ((ccwAngle a b + ccwAngle b c - ccwAngle a c : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_add, ccwAngle_coe_angle ha hb,
      ccwAngle_coe_angle hb hc, ccwAngle_coe_angle ha hc]
    abel
  rw [Real.Angle.coe_eq_zero_iff] at hcoe
  obtain ⟨k, hk⟩ := hcoe
  rw [zsmul_eq_mul] at hk
  have h0b := ccwAngle_pos a b
  have h0bc := ccwAngle_pos b c
  have hbc2 := ccwAngle_lt_two_pi_of_dir_ne hb hc hbc
  have hac2 := ccwAngle_lt_two_pi_of_dir_ne ha hc hac
  have hk_gt : -1 < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  rw [hk0] at hk
  push_cast at hk
  linarith

/-- If `k` rays with pairwise distinct directions lie strictly inside the CCW sector from `a` to
`c`, and every distinct pair among `{a, c} ∪ S` forms unoriented angle `> α`, then
`(k + 1) * α < ccwAngle a c`. -/
theorem ccwAngle_gt_mul_of_interior_rays {a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hac : (a.arg : Real.Angle) ≠ (c.arg : Real.Angle)) {α : ℝ}
    (S : Finset ℂ)
    (hS_ne0 : ∀ w ∈ S, w ≠ 0)
    (hS_dir : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → (w₁.arg : Real.Angle) ≠ (w₂.arg : Real.Angle))
    (hS_in : ∀ w ∈ S, sbtw (a.arg : Real.Angle) (w.arg : Real.Angle) (c.arg : Real.Angle))
    (hang_ac : α < InnerProductGeometry.angle a c)
    (hang_a : ∀ w ∈ S, α < InnerProductGeometry.angle a w)
    (hang_c : ∀ w ∈ S, α < InnerProductGeometry.angle w c)
    (hang_S : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → α < InnerProductGeometry.angle w₁ w₂) :
    ((S.card : ℝ) + 1) * α < ccwAngle a c := by
  classical
  induction hcard : S.card generalizing a S with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul]
    exact lt_of_lt_of_le hang_ac (angle_le_ccwAngle ha hc)
  | succ k ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := Finset.exists_min_image S (fun w ↦ ccwAngle a w) hSne
    have hw₀_ne0 : w₀ ≠ 0 := hS_ne0 w₀ hw₀_mem
    have hs₀ : sbtw (a.arg : Real.Angle) (w₀.arg : Real.Angle) (c.arg : Real.Angle) :=
      hS_in w₀ hw₀_mem
    have hsplit : ccwAngle a w₀ + ccwAngle w₀ c = ccwAngle a c :=
      ccwAngle_add_of_sbtw ha hw₀_ne0 hc hs₀
    let S' := S.erase w₀
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hw₀_mem, hcard]; omega
    have hS'_in : ∀ w ∈ S',
        sbtw (w₀.arg : Real.Angle) (w.arg : Real.Angle) (c.arg : Real.Angle) := by
      intro w hw
      have hne : w ≠ w₀ := Finset.ne_of_mem_erase hw
      have hw_mem : w ∈ S := Finset.mem_of_mem_erase hw
      have hw_ne0 : w ≠ 0 := hS_ne0 w hw_mem
      have hsw := hS_in w hw_mem
      have hle : ccwAngle a w₀ ≤ ccwAngle a w := hw₀_min w hw_mem
      have hdir_ne : (w₀.arg : Real.Angle) ≠ (w.arg : Real.Angle) :=
        hS_dir w₀ hw₀_mem w hw_mem hne.symm
      have hlt_aw : ccwAngle a w₀ < ccwAngle a w := by
        refine lt_of_le_of_ne hle fun heq ↦ hdir_ne ?_
        have := congrArg (fun x : ℝ ↦ (x : Real.Angle)) heq
        rw [ccwAngle_coe_angle ha hw₀_ne0, ccwAngle_coe_angle ha hw_ne0] at this
        exact sub_left_inj.mp this
      have hlt_wc : ccwAngle a w < ccwAngle a c :=
        (sbtw_iff_ccwAngle_lt ha hw_ne0 hc (sbtw_angle_ne_left hsw).symm
          (sbtw_angle_ne_right hsw) hac).mp hsw
      have hsw0 : sbtw (a.arg : Real.Angle) (w₀.arg : Real.Angle) (w.arg : Real.Angle) :=
        (sbtw_iff_ccwAngle_lt ha hw₀_ne0 hw_ne0 (sbtw_angle_ne_left hs₀).symm hdir_ne
          (sbtw_angle_ne_left hsw).symm).mpr hlt_aw
      have hadd1 := ccwAngle_add_of_sbtw ha hw₀_ne0 hw_ne0 hsw0
      exact (sbtw_iff_ccwAngle_lt hw₀_ne0 hw_ne0 hc hdir_ne
        (sbtw_angle_ne_right hsw) (sbtw_angle_ne_right hs₀)).mpr (by linarith)
    have hih := ih hw₀_ne0 (sbtw_angle_ne_right hs₀) S'
      (fun w hw ↦ hS_ne0 w (Finset.mem_of_mem_erase hw))
      (fun w₁ h1 w₂ h2 hne ↦
        hS_dir w₁ (Finset.mem_of_mem_erase h1) w₂ (Finset.mem_of_mem_erase h2) hne)
      hS'_in
      (hang_c w₀ hw₀_mem)
      (fun w hw ↦
        hang_S w₀ hw₀_mem w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm)
      (fun w hw ↦ hang_c w (Finset.mem_of_mem_erase hw))
      (fun w₁ h1 w₂ h2 hne ↦
        hang_S w₁ (Finset.mem_of_mem_erase h1) w₂ (Finset.mem_of_mem_erase h2) hne)
      hS'_card
    have hfirst : α < ccwAngle a w₀ :=
      lt_of_lt_of_le (hang_a w₀ hw₀_mem) (angle_le_ccwAngle ha hw₀_ne0)
    push_cast
    linarith

/-- Multiplying by a nonzero complex number preserves `sbtw` on `Real.Angle`. -/
theorem sbtw_mul_left {ξ : ℂ} (hξ : ξ ≠ 0) {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    sbtw ((ξ * a).arg : Real.Angle) ((ξ * b).arg : Real.Angle) ((ξ * c).arg : Real.Angle) ↔
      sbtw (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle) := by
  rw [Complex.arg_mul_coe_angle hξ ha, Complex.arg_mul_coe_angle hξ hb,
    Complex.arg_mul_coe_angle hξ hc]
  simpa only [add_comm] using sbtw_angle_add_right (a.arg : Real.Angle)
    (b.arg : Real.Angle) (c.arg : Real.Angle) (ξ.arg : Real.Angle)

/-- For nonzero vectors with `im > 0`, `cross2D u v > 0` iff `u.arg < v.arg`. -/
theorem cross2D_pos_iff_arg_lt_of_im_pos {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im) :
    0 < cross2D u v ↔ u.arg < v.arg :=
  (arg_lt_arg_iff_det_pos hu.ne' hv.ne' (by simp [not_lt_of_ge hu.le, not_lt_of_ge hv.le])).symm

end CrossAndCCWAngle

section SimplePolygonDefs

/-- A simple closed polygon on `p ≥ 3` vertices in `ℂ`: vertices are injective and every open edge
segment is disjoint from every other closed edge segment. -/
@[expose] def IsSimplePolygon {p : ℕ} (P : Fin p → ℂ) : Prop :=
  3 ≤ p ∧ Injective P ∧
    ∀ i j : Fin p, i ≠ j →
      openSegment ℝ (P i) (P (finRotate p i)) ∩ segment ℝ (P j) (P (finRotate p j)) = ∅

/-- A simple polygon is oriented counterclockwise if at its lexicographically leftmost vertex `i₀`,
the outgoing edge `P(i₀+1) - P i₀` and incoming edge `P(i₀-1) - P i₀` satisfy `cross2D > 0`. -/
@[expose] def IsCCWSimplePolygon {p : ℕ} (P : Fin p → ℂ) : Prop :=
  IsSimplePolygon P ∧
    ∀ i₀ : Fin p, (∀ j : Fin p, lexCoord (P i₀) ≤ lexCoord (P j)) →
      0 < cross2D (P (finRotate p i₀) - P i₀) (P ((finRotate p).symm i₀) - P i₀)

/-- A height-distinct counterclockwise simple polygon: `IsSimplePolygon`, injective imaginary parts,
and `cross2D > 0` at the unique lowest vertex. -/
@[expose] def IsHeightDistinctCCW {p : ℕ} (Q : Fin p → ℂ) : Prop :=
  IsSimplePolygon Q ∧ Injective (fun i : Fin p ↦ (Q i).im) ∧
    ∀ i₀ : Fin p, (∀ j : Fin p, (Q i₀).im ≤ (Q j).im) →
      0 < cross2D (Q (finRotate p i₀) - Q i₀) (Q ((finRotate p).symm i₀) - Q i₀)

theorem val_finRotate {p : ℕ} (hp : 2 ≤ p) (i : Fin p) :
    (finRotate p i).1 = (i.1 + 1) % p := by
  cases p with
  | zero => omega
  | succ n =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [Nat.mod_eq_of_lt]
      have hi := i.2
      have hne : i.1 ≠ n := fun h1 ↦ h (Fin.ext h1)
      omega

theorem finRotate_ne_self {p : ℕ} (hp : 2 ≤ p) (i : Fin p) : finRotate p i ≠ i := by
  intro h
  have h1 := (val_finRotate hp i).symm.trans (congrArg Fin.val h)
  have hi := i.2
  by_cases hlt : i.1 + 1 < p
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · have : i.1 + 1 = p := by omega
    rw [this, Nat.mod_self] at h1; omega

theorem finRotate_symm_ne_self {p : ℕ} (hp : 2 ≤ p) (i : Fin p) :
    (finRotate p).symm i ≠ i := fun h ↦
  finRotate_ne_self hp ((finRotate p).symm i) (by rw [Equiv.apply_symm_apply, h])

theorem finRotate_ne_symm {p : ℕ} (hp : 3 ≤ p) (i : Fin p) :
    finRotate p i ≠ (finRotate p).symm i := by
  intro h
  have h2 := congrArg (finRotate p) h
  rw [Equiv.apply_symm_apply] at h2
  have hv1 := val_finRotate (by omega) i
  have hv2 := val_finRotate (by omega) (finRotate p i)
  have heq : ((i.1 + 1) % p + 1) % p = i.1 := by
    rw [← hv1, ← hv2, h2]
  rw [Nat.mod_add_mod] at heq
  have hi := i.2
  by_cases hlt : i.1 + 2 < p
  · rw [Nat.mod_eq_of_lt hlt] at heq; omega
  · have hlt2 : i.1 + 2 - p < p := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at heq
    omega

theorem IsSimplePolygon.vert_notMem_segment {p : ℕ} {P : Fin p → ℂ} (hP : IsSimplePolygon P)
    {i k : Fin p} (hki : k ≠ i) (hkn : k ≠ finRotate p i) :
    P k ∉ segment ℝ (P i) (P (finRotate p i)) := by
  intro hmem
  rcases segment_eq_openSegment_union_endpoints hmem with hopen | (heq | heq)
  · have hdisj := hP.2.2 i k hki.symm
    have : P k ∈ openSegment ℝ (P i) (P (finRotate p i)) ∩
        segment ℝ (P k) (P (finRotate p k)) :=
      ⟨hopen, left_mem_segment ℝ _ _⟩
    rw [hdisj] at this; exact this
  · exact hki (hP.2.1 heq)
  · exact hkn (hP.2.1 heq)
where
  segment_eq_openSegment_union_endpoints {a b z : ℂ} :
      z ∈ segment ℝ a b → z ∈ openSegment ℝ a b ∨ z = a ∨ z = b := by
    rw [segment_eq_image_lineMap]
    rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact Or.inr (Or.inl (by simp))
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact Or.inr (Or.inr (by simp))
      · exact Or.inl (by rw [openSegment_eq_image_lineMap]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩)

theorem IsSimplePolygon.edge_vec_ne_zero {p : ℕ} {P : Fin p → ℂ} (hP : IsSimplePolygon P)
    (i : Fin p) : P (finRotate p i) - P i ≠ 0 :=
  sub_ne_zero.mpr (hP.2.1.ne (finRotate_ne_self (by have := hP.1; omega) i))

theorem IsSimplePolygon.prev_vec_ne_zero {p : ℕ} {P : Fin p → ℂ} (hP : IsSimplePolygon P)
    (i : Fin p) : P ((finRotate p).symm i) - P i ≠ 0 :=
  sub_ne_zero.mpr (hP.2.1.ne (finRotate_symm_ne_self (by have := hP.1; omega) i))

/-- At every vertex of a simple polygon, the outgoing and incoming edge rays have distinct
directions (no zero-angle backtracking). -/
theorem IsSimplePolygon.corner_dir_ne {p : ℕ} {P : Fin p → ℂ} (hP : IsSimplePolygon P)
    (i : Fin p) :
    ((P (finRotate p i) - P i).arg : Real.Angle) ≠
      ((P ((finRotate p).symm i) - P i).arg : Real.Angle) := by
  intro heq
  have h1 := hP.edge_vec_ne_zero i
  have h2 := hP.prev_vec_ne_zero i
  have hdiv : ((P ((finRotate p).symm i) - P i) / (P (finRotate p i) - P i)).arg = 0 := by
    have hd := Complex.arg_div_coe_angle h2 h1
    rw [heq, sub_self] at hd
    have := congrArg Real.Angle.toReal hd
    simpa [Complex.arg_coe_angle_toReal_eq_arg] using this
  have hpos_r : ∃ r : ℝ, 0 < r ∧
      P ((finRotate p).symm i) - P i = r • (P (finRotate p i) - P i) := by
    have hre_pos : 0 < ((P ((finRotate p).symm i) - P i) / (P (finRotate p i) - P i)).re := by
      have h0 := Complex.arg_eq_zero_iff.mp hdiv
      refine lt_of_le_of_ne h0.1 fun hre0 ↦ div_ne_zero h2 h1 (Complex.ext hre0.symm h0.2)
    have him0 : ((P ((finRotate p).symm i) - P i) / (P (finRotate p i) - P i)).im = 0 :=
      (Complex.arg_eq_zero_iff.mp hdiv).2
    let r := ((P ((finRotate p).symm i) - P i) / (P (finRotate p i) - P i)).re
    refine ⟨r, hre_pos, ?_⟩
    have hrat : (P ((finRotate p).symm i) - P i) / (P (finRotate p i) - P i) = (r : ℂ) :=
      Complex.ext rfl (by simpa using him0)
    rw [div_eq_iff h1] at hrat
    simpa [Complex.real_smul] using hrat
  obtain ⟨r, hr_pos, hr_eq⟩ := hpos_r
  have hne_prev : (finRotate p).symm i ≠ i := finRotate_symm_ne_self (by have := hP.1; omega) i
  have hne_pn : (finRotate p).symm i ≠ finRotate p i := (finRotate_ne_symm hP.1 i).symm
  rcases le_total r 1 with hr1 | hr1
  · refine hP.vert_notMem_segment hne_prev hne_pn ?_
    rw [segment_eq_image_lineMap]
    refine ⟨r, ⟨hr_pos.le, hr1⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', ← hr_eq]; ring
  · have hne_next_prev : finRotate p i ≠ (finRotate p).symm i := finRotate_ne_symm hP.1 i
    have hne_next_i : finRotate p i ≠ i := finRotate_ne_self (by have := hP.1; omega) i
    refine hP.vert_notMem_segment (i := (finRotate p).symm i) (k := finRotate p i)
      hne_next_prev (by rwa [Equiv.apply_symm_apply]) ?_
    rw [segment_symm, segment_eq_image_lineMap]
    refine ⟨r⁻¹, ⟨inv_nonneg.mpr hr_pos.le, inv_le_one_of_one_le₀ hr1⟩, ?_⟩
    have hrne : r ≠ 0 := hr_pos.ne'
    rw [Equiv.apply_symm_apply, AffineMap.lineMap_apply_module', hr_eq, inv_smul_smul₀ hrne]
    ring

theorem IsSimplePolygon.mul_left {p : ℕ} {P : Fin p → ℂ} (hP : IsSimplePolygon P)
    {ξ : ℂ} (hξ : ξ ≠ 0) : IsSimplePolygon (fun i ↦ ξ * P i) := by
  refine ⟨hP.1, fun i j h ↦ hP.2.1 (mul_left_cancel₀ hξ h), fun i j hij ↦ ?_⟩
  let f : ℂ →ᵃ[ℝ] ℂ := ((LinearMap.mulLeft ℂ ξ).restrictScalars ℝ).toAffineMap
  have hfinj : Injective f := fun _ _ h ↦ mul_left_cancel₀ hξ h
  have h1 : openSegment ℝ (ξ * P i) (ξ * P (finRotate p i)) =
      f '' openSegment ℝ (P i) (P (finRotate p i)) := (image_openSegment ℝ f _ _).symm
  have h2 : segment ℝ (ξ * P j) (ξ * P (finRotate p j)) =
      f '' segment ℝ (P j) (P (finRotate p j)) := (image_segment ℝ f _ _).symm
  rw [h1, h2, ← Set.image_inter hfinj, hP.2.2 i j hij, Set.image_empty]

/-- For any finite injective family of points `P`, there exists a nonzero `ξ` with `ξ.im ≠ 0`
such that `i ↦ (ξ * P i).im` is injective. -/
theorem exists_height_distinct_rotation {p : ℕ} {P : Fin p → ℂ} (hinj : Injective P) :
    ∃ ξ : ℂ, ξ ≠ 0 ∧ ξ.im ≠ 0 ∧ Injective (fun i : Fin p ↦ (ξ * P i).im) := by
  classical
  -- Take `ξ = 1 + t * I` for `t ∈ ℝ`; `(ξ * (P i - P j)).im = (P i - P j).im + t * (P i - P j).re`.
  let bad : Finset ℝ :=
    ({0} : Finset ℝ) ∪ ((Finset.univ : Finset (Fin p × Fin p)).filter
      fun q ↦ q.1 ≠ q.2 ∧ (P q.1 - P q.2).re ≠ 0).image
        fun q ↦ -((P q.1 - P q.2).im / (P q.1 - P q.2).re)
  obtain ⟨t, ht⟩ := Set.infinite_univ.exists_notMem_finset bad
  have ht0 : t ≠ 0 := fun h ↦ ht.2 (Finset.mem_union_left _ (by simp [h]))
  refine ⟨⟨1, t⟩, fun h ↦ one_ne_zero (congrArg Complex.re h), ht0, fun i j hij ↦ ?_⟩
  by_contra hne
  have hd : P i - P j ≠ 0 := sub_ne_zero.mpr (hinj.ne hne)
  have hij' : (⟨1, t⟩ * P i).im = (⟨1, t⟩ * P j).im := hij
  have him0 : (⟨1, t⟩ * (P i - P j)).im = 0 := by
    have : (⟨1, t⟩ * P i - ⟨1, t⟩ * P j).im = 0 := by rw [Complex.sub_im, hij', sub_self]
    rwa [← mul_sub] at this
  simp only [Complex.mul_im, one_mul] at him0
  by_cases hre : (P i - P j).re = 0
  · rw [hre, mul_zero, add_zero] at him0
    exact hd (Complex.ext hre him0)
  · apply ht.2
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hre⟩, ?_⟩)
    field_simp [hre]
    linarith

end SimplePolygonDefs

section RayParityForPolygons

/-- Start vertex of edge `i` of a `p`-gon `Q`. -/
@[expose] def polyStart {p : ℕ} (Q : Fin p → ℂ) (i : Fin p) : ℂ := Q i

/-- End vertex of edge `i` of a `p`-gon `Q`. -/
@[expose] def polyEnd {p : ℕ} (Q : Fin p → ℂ) (i : Fin p) : ℂ := Q (finRotate p i)

/-- Evaluation of `polyStart` at index `i`. -/
theorem polyStart_eq {p : ℕ} (Q : Fin p → ℂ) (i : Fin p) : polyStart Q i = Q i := rfl

/-- Evaluation of `polyEnd` at index `i`. -/
theorem polyEnd_eq {p : ℕ} (Q : Fin p → ℂ) (i : Fin p) :
    polyEnd Q i = Q (finRotate p i) := rfl

/-- Horizontal-ray parity of a `p`-gon `Q` at point `z`. -/
@[expose] noncomputable def polyParity {p : ℕ} (Q : Fin p → ℂ) (z : ℂ) : Bool :=
  rayParity (polyStart Q) (polyEnd Q) (fun _ ↦ true) z

/-- Express `polyParity` via `rayParity`. -/
theorem polyParity_eq_rayParity {p : ℕ} (Q : Fin p → ℂ) (z : ℂ) :
    polyParity Q z = rayParity (polyStart Q) (polyEnd Q) (fun _ ↦ true) z := rfl

theorem polyParity_heven {p : ℕ} (Q : Fin p → ℂ) (z : ℂ) :
    (∑ i : Fin p, ((if polyStart Q i = z then true else false) +
      (if polyEnd Q i = z then true else false))) = false := by
  rw [Finset.sum_add_distrib]
  have hbij : (∑ i : Fin p, if polyEnd Q i = z then (true : Bool) else false) =
      ∑ i : Fin p, if polyStart Q i = z then (true : Bool) else false :=
    Fintype.sum_equiv (finRotate p) _ _ (fun _ ↦ rfl)
  rw [hbij]
  exact BooleanRing.add_self _

theorem polyParity_eq_false_of_im_lt {p : ℕ} {Q : Fin p → ℂ} {z : ℂ}
    (hlt : ∀ i : Fin p, z.im < (Q i).im) : polyParity Q z = false := by
  unfold polyParity rayParity
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnc : ¬ RayCrosses (polyStart Q i) (polyEnd Q i) z := fun h ↦
    not_lt_of_ge h.1 (lt_min (hlt i) (hlt (finRotate p i)))
  simp [hnc]

theorem polyParity_eq_false_of_im_gt {p : ℕ} {Q : Fin p → ℂ} {z : ℂ}
    (hgt : ∀ i : Fin p, (Q i).im < z.im) : polyParity Q z = false := by
  unfold polyParity rayParity
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnc : ¬ RayCrosses (polyStart Q i) (polyEnd Q i) z := fun h ↦
    not_lt_of_ge (max_le (hgt i).le (hgt (finRotate p i)).le) h.2.1
  simp [hnc]

/-- Ray parity is constant along any nonhorizontal segment disjoint from the closed polygon. -/
theorem polyParity_eq_of_disjoint_segment {p : ℕ} {Q : Fin p → ℂ}
    (hheight : ∀ i : Fin p, (Q i).im ≠ (Q (finRotate p i)).im)
    {c d : ℂ} (hcd : c.im ≠ d.im)
    (hdisj : ∀ i : Fin p, Disjoint (segment ℝ (Q i) (Q (finRotate p i))) (segment ℝ c d)) :
    polyParity Q d = polyParity Q c := by
  classical
  have hsum := rayParity_endpoints_add_eq_sum_intersections_of_endpoint_jumps_eq_zero
    (polyStart Q) (polyEnd Q) (fun _ ↦ true) c d hheight hcd
    (fun i _ hc ↦ Set.disjoint_left.mp (hdisj i) hc (left_mem_segment ℝ c d))
    (fun i _ hd ↦ Set.disjoint_left.mp (hdisj i) hd (right_mem_segment ℝ c d))
    (fun i _ ha ↦ Set.disjoint_left.mp (hdisj i) (left_mem_segment ℝ _ _) ha)
    (fun i _ hb ↦ Set.disjoint_left.mp (hdisj i) (right_mem_segment ℝ _ _) hb)
    (fun z _ ↦ sum_rayParity_endpoint_jumps_eq_zero _ _ _ (polyParity_heven Q) z)
  have hzero : (∑ i : Fin p, (true : Bool) *
      decide ((openSegment ℝ (polyStart Q i) (polyEnd Q i) ∩ openSegment ℝ c d).Nonempty)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hno : ¬ (openSegment ℝ (polyStart Q i) (polyEnd Q i) ∩ openSegment ℝ c d).Nonempty := by
      rintro ⟨x, hx1, hx2⟩
      exact Set.disjoint_left.mp (hdisj i) (openSegment_subset_segment ℝ _ _ hx1)
        (openSegment_subset_segment ℝ _ _ hx2)
    simp [hno, Bool.zero_eq_false, Bool.mul_eq_and]
  rw [hzero] at hsum
  exact (BooleanRing.add_eq_zero' _ _).mp hsum

/-- On any height-distinct simple polygon, the right-side germ color `rayGermColor` is constant
across all vertices `i : Fin p`. -/
theorem polyGermColor_const {p : ℕ} {Q : Fin p → ℂ}
    (hQ : IsSimplePolygon Q) (him : Injective (fun i : Fin p ↦ (Q i).im)) :
    ∀ i j : Fin p,
      rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q i) (Q (finRotate p i) - Q i) =
      rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q j) (Q (finRotate p j) - Q j) := by
  have hp2 : 2 ≤ p := by have := hQ.1; omega
  have hheight : ∀ i : Fin p, (polyStart Q i).im ≠ (polyEnd Q i).im := fun i ↦
    him.ne (finRotate_ne_self hp2 i).symm
  have hremote : ∀ (k : Fin p × Bool) (j : Fin p),
      polyStart Q j ≠ rayEndpoint (polyStart Q) (polyEnd Q) k →
      polyEnd Q j ≠ rayEndpoint (polyStart Q) (polyEnd Q) k →
      (rayEndpoint (polyStart Q) (polyEnd Q) k).im ≠ (polyStart Q j).im ∧
      (rayEndpoint (polyStart Q) (polyEnd Q) k).im ≠ (polyEnd Q j).im ∧
      rayEndpoint (polyStart Q) (polyEnd Q) k ∉ segment ℝ (polyStart Q j) (polyEnd Q j) := by
    rintro ⟨i, side⟩ j hs he
    let v : Fin p := if side then finRotate p i else i
    have hv_eq : rayEndpoint (polyStart Q) (polyEnd Q) (i, side) = Q v := by
      cases side <;> rfl
    rw [hv_eq] at hs he ⊢
    have hne1 : v ≠ j := fun h ↦ hs (by rw [h]; rfl)
    have hne2 : v ≠ finRotate p j := fun h ↦ he (by rw [h]; rfl)
    exact ⟨him.ne hne1, him.ne hne2, hQ.vert_notMem_segment hne1 hne2⟩
  have hdistinct : ∀ (k e : Fin p × Bool),
      rayEndpoint (polyStart Q) (polyEnd Q) e = rayEndpoint (polyStart Q) (polyEnd Q) k →
      turnArg (rayEndVector (polyStart Q) (polyEnd Q) e) =
        turnArg (rayEndVector (polyStart Q) (polyEnd Q) k) → e = k := by
    rintro ⟨ki, kb⟩ e hep hta
    have hinc : ∀ (u : Fin p × Bool) (v : Fin p),
        rayEndpoint (polyStart Q) (polyEnd Q) u = Q v →
        u = (v, false) ∨ u = ((finRotate p).symm v, true) := by
      rintro ⟨j, side⟩ v hu
      cases side
      · left; exact Prod.ext (hQ.2.1 hu) rfl
      · right
        have hj : finRotate p j = v := hQ.2.1 hu
        exact Prod.ext (by rw [← hj, Equiv.symm_apply_apply]) rfl
    let v : Fin p := if kb then finRotate p ki else ki
    have hkv : rayEndpoint (polyStart Q) (polyEnd Q) (ki, kb) = Q v := by cases kb <;> rfl
    have hev : rayEndpoint (polyStart Q) (polyEnd Q) e = Q v := hep.trans hkv
    have hdir : ((rayEndVector (polyStart Q) (polyEnd Q) e).arg : Real.Angle) =
        ((rayEndVector (polyStart Q) (polyEnd Q) (ki, kb)).arg : Real.Angle) := by
      rw [← turnArg_coe_angle, ← turnArg_coe_angle, hta]
    rcases hinc e v hev with he_eq | he_eq <;> rcases hinc (ki, kb) v hkv with hk_eq | hk_eq
    · exact he_eq.trans hk_eq.symm
    · exfalso
      rw [he_eq, hk_eq] at hdir
      simp only [rayEndVector, Bool.false_eq_true, ↓reduceIte, polyStart, polyEnd,
        Equiv.apply_symm_apply] at hdir
      exact hQ.corner_dir_ne v hdir
    · exfalso
      rw [he_eq, hk_eq] at hdir
      simp only [rayEndVector, Bool.false_eq_true, ↓reduceIte, polyStart, polyEnd,
        Equiv.apply_symm_apply] at hdir
      exact hQ.corner_dir_ne v hdir.symm
    · exact he_eq.trans hk_eq.symm
  have hstep : ∀ i : Fin p,
      rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q (finRotate p i))
        (Q (finRotate p (finRotate p i)) - Q (finRotate p i)) =
      rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q i) (Q (finRotate p i) - Q i) := by
    intro i
    have hends := rayGermColor_ends (polyStart Q) (polyEnd Q) (fun _ ↦ true) hheight
      (polyParity_heven Q) i
      (fun j hj t ht hmem ↦ by
        have hdisj := hQ.2.2 i j hj.symm
        have : AffineMap.lineMap (Q i) (Q (finRotate p i)) t ∈
            openSegment ℝ (Q i) (Q (finRotate p i)) ∩ segment ℝ (Q j) (Q (finRotate p j)) :=
          ⟨lineMap_mem_openSegment ℝ _ _ ht, hmem⟩
        rw [hdisj] at this; exact this)
      hremote hdistinct
    have hadj := rayGermColor_adjacent (polyStart Q) (polyEnd Q) (fun _ ↦ true) hheight
      (Q (finRotate p i)) (polyParity_heven Q (Q (finRotate p i)))
      (i, true) (finRotate p i, false) rfl rfl (by simp)
      (fun e f he hf hta ↦ hdistinct f e (he.trans hf.symm) hta)
      (fun e he h1 h2 ↦ by
        exfalso
        rcases e with ⟨j, side⟩
        cases side
        · exact h2 (Prod.ext (hQ.2.1 he) rfl)
        · exact h1 (Prod.ext ((finRotate p).injective (hQ.2.1 he)) rfl))
    simp only [rayEndVector, ↓reduceIte, Bool.false_eq_true, polyStart, polyEnd] at hadj hends
    -- `cR i + cL i = true` and `cL i + cR (i+1) = true` ⇒ `cR (i+1) = cR i`!
    have hsum : rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q i)
          (Q (finRotate p i) - Q i) +
        rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q (finRotate p i))
          (Q (finRotate p (finRotate p i)) - Q (finRotate p i)) = false := by
      have hcomb := congrArg₂ (· + ·) hends hadj
      simp only [BooleanRing.add_self] at hcomb
      have : (rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q i)
            (Q (finRotate p i) - Q i) +
          rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q (finRotate p i))
            (Q i - Q (finRotate p i))) +
          (rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q (finRotate p i))
            (Q i - Q (finRotate p i)) +
          rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q (finRotate p i))
            (Q (finRotate p (finRotate p i)) - Q (finRotate p i))) =
        rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q i)
          (Q (finRotate p i) - Q i) +
        rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q (finRotate p i))
          (Q (finRotate p (finRotate p i)) - Q (finRotate p i)) := by
        rw [add_assoc, ← add_assoc (rayGermColor _ _ _ (Q (finRotate p i)) _),
          BooleanRing.add_self, zero_add]
      rw [← this, hcomb]; rfl
    exact ((BooleanRing.add_eq_zero' _ _).mp hsum).symm
  intro i j
  have hpow : ∀ k : ℕ,
      rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q ((finRotate p ^ k) i))
        (Q (finRotate p ((finRotate p ^ k) i)) - Q ((finRotate p ^ k) i)) =
      rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q i) (Q (finRotate p i) - Q i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  -- `finRotate p` is transitive on `Fin p`!
  let d : ℕ := (j.1 + p - i.1) % p
  have hrot : (finRotate p ^ d) i = j := by
    have hp2 : 2 ≤ p := by have := hQ.1; omega
    have hval : ∀ m : ℕ, ((finRotate p ^ m) i).1 = (i.1 + m) % p := by
      intro m
      induction m with
      | zero => simp [Nat.mod_eq_of_lt i.2]
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate hp2, ih, Nat.mod_add_mod, Nat.add_assoc]
    apply Fin.ext
    rw [hval]
    have hi := i.2
    have hj := j.2
    dsimp only [d]
    rw [Nat.add_mod_mod, show i.1 + (j.1 + p - i.1) = j.1 + p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [← hrot]
  exact (hpow d).symm

/-- Local sector ray-parity formula at any vertex `Q i` of a height-distinct simple polygon:
for any nonhorizontal direction `v` distinct from the two edge directions,
`polyParity Q (Q i + t • v)` eventually equals `cR ⊕ decide (sbtw v_out.arg v.arg v_in.arg)`. -/
theorem eventually_polyParity_sector {p : ℕ} {Q : Fin p → ℂ}
    (hQ : IsSimplePolygon Q) (him : Injective (fun i : Fin p ↦ (Q i).im))
    (i : Fin p) {v : ℂ} (hv : v.im ≠ 0)
    (hv_out : (v.arg : Real.Angle) ≠ ((Q (finRotate p i) - Q i).arg : Real.Angle))
    (hv_in : (v.arg : Real.Angle) ≠ ((Q ((finRotate p).symm i) - Q i).arg : Real.Angle)) :
    ∀ᶠ t : ℝ in nhds 0, 0 < t →
      polyParity Q (Q i + t • v) =
        rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q i) (Q (finRotate p i) - Q i) +
          @decide (sbtw ((Q (finRotate p i) - Q i).arg : Real.Angle) (v.arg : Real.Angle)
            ((Q ((finRotate p).symm i) - Q i).arg : Real.Angle)) (Classical.propDecidable _) := by
  classical
  have hp2 : 2 ≤ p := by have := hQ.1; omega
  have hheight : ∀ j : Fin p, (polyStart Q j).im ≠ (polyEnd Q j).im := fun j ↦
    him.ne (finRotate_ne_self hp2 j).symm
  have hremote : ∀ j : Fin p, polyStart Q j ≠ Q i → polyEnd Q j ≠ Q i →
      (Q i).im ≠ (polyStart Q j).im ∧ (Q i).im ≠ (polyEnd Q j).im ∧
      Q i ∉ segment ℝ (polyStart Q j) (polyEnd Q j) := by
    intro j hs he
    have h1 : i ≠ j := fun h ↦ hs (by rw [h]; rfl)
    have h2 : i ≠ finRotate p j := fun h ↦ he (by rw [h]; rfl)
    exact ⟨him.ne h1, him.ne h2, hQ.vert_notMem_segment h1 h2⟩
  let u_out := Q (finRotate p i) - Q i
  let u_in := Q ((finRotate p).symm i) - Q i
  have hu_out_im : u_out.im ≠ 0 := sub_ne_zero.mpr (him.ne (finRotate_ne_self hp2 i))
  have hu_in_im : u_in.im ≠ 0 := sub_ne_zero.mpr (him.ne (finRotate_symm_ne_self hp2 i))
  -- Sum of incident germ crossings at `Q i` (`j = i` for `polyStart`, `j = prev i` for `polyEnd`).
  have hsum_germ : (∑ j : Fin p,
      ((if polyStart Q j = Q i then if GermCrosses (polyEnd Q j - Q i) v then (true : Bool) else 0
        else 0) +
       (if polyEnd Q j = Q i then if GermCrosses (polyStart Q j - Q i) v then (true : Bool) else 0
        else 0))) =
      decide (GermCrosses u_out v) + decide (GermCrosses u_in v) := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ j : Fin p, if polyStart Q j = Q i then
        if GermCrosses (polyEnd Q j - Q i) v then (true : Bool) else 0 else 0) =
        decide (GermCrosses u_out v) := by
      rw [Finset.sum_eq_single i]
      · simp [polyStart, polyEnd, u_out, Bool.zero_eq_false]
      · intro j _ hji; simp [polyStart, hQ.2.1.ne hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : (∑ j : Fin p, if polyEnd Q j = Q i then
        if GermCrosses (polyStart Q j - Q i) v then (true : Bool) else 0 else 0) =
        decide (GermCrosses u_in v) := by
      rw [Finset.sum_eq_single ((finRotate p).symm i)]
      · simp only [polyStart, polyEnd, Equiv.apply_symm_apply, ↓reduceIte, u_in,
          Bool.zero_eq_false]
        by_cases h : GermCrosses (Q ((finRotate p).symm i) - Q i) v
        · simp only [h, ↓reduceIte, decide_true]
        · simp only [h, ↓reduceIte, decide_false]
      · intro j _ hj
        have hne : finRotate p j ≠ i := fun h ↦ hj (by rw [← h, Equiv.symm_apply_apply])
        have hne' : Q (finRotate p j) ≠ Q i := hQ.2.1.ne hne
        simp only [polyEnd, hne', ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, h2]
  -- Compute `rayGermColor` at `Q i` for `u_out`: only `((finRotate p).symm i, true)` contributes.
  have hrgc : rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q i) u_out =
      polyParity Q (Q i) + decide (turnArg u_in < turnArg u_out) := by
    unfold rayGermColor polyParity
    congr 1
    rw [Fintype.sum_prod_type]
    have hsplit : (∑ x : Fin p, ∑ b : Bool,
        if rayEndpoint (polyStart Q) (polyEnd Q) (x, b) = Q i then
          (true : Bool) *
            decide (turnArg (rayEndVector (polyStart Q) (polyEnd Q) (x, b)) < turnArg u_out)
        else 0) =
      (∑ x : Fin p, if polyStart Q x = Q i then
          decide (turnArg (polyEnd Q x - polyStart Q x) < turnArg u_out) else 0) +
      (∑ x : Fin p, if polyEnd Q x = Q i then
          decide (turnArg (polyStart Q x - polyEnd Q x) < turnArg u_out) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_bool, add_comm]
      simp [rayEndpoint, rayEndVector, Bool.mul_eq_and]
    rw [hsplit]
    have h1 : (∑ x : Fin p, if polyStart Q x = Q i then
        decide (turnArg (polyEnd Q x - polyStart Q x) < turnArg u_out) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x = i
      · subst hx; simp [polyStart, polyEnd, u_out, Bool.zero_eq_false]
      · simp [polyStart, hQ.2.1.ne hx]
    have h2 : (∑ x : Fin p, if polyEnd Q x = Q i then
        decide (turnArg (polyStart Q x - polyEnd Q x) < turnArg u_out) else 0) =
        decide (turnArg u_in < turnArg u_out) := by
      rw [Finset.sum_eq_single ((finRotate p).symm i)]
      · simp only [polyStart, polyEnd, Equiv.apply_symm_apply, ↓reduceIte, u_in]
      · intro x _ hx
        have hne : finRotate p x ≠ i := fun h ↦ hx (by rw [← h, Equiv.symm_apply_apply])
        have hne' : Q (finRotate p x) ≠ Q i := hQ.2.1.ne hne
        simp only [polyEnd, hne', ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, h2, zero_add]
  -- Algebraic identity connecting `GermCrosses` and `sbtw`!
  have hta_v_out : turnArg u_out ≠ turnArg v := fun h ↦
    hv_out (by rw [← turnArg_coe_angle, ← turnArg_coe_angle, h])
  have hta_v_in : turnArg u_in ≠ turnArg v := fun h ↦
    hv_in (by rw [← turnArg_coe_angle, ← turnArg_coe_angle, h])
  have hta_out_in : turnArg u_out ≠ turnArg u_in := fun h ↦
    hQ.corner_dir_ne i (by rw [← turnArg_coe_angle, ← turnArg_coe_angle, h])
  have halg : decide (GermCrosses u_out v) + decide (GermCrosses u_in v) =
      decide (turnArg u_in < turnArg u_out) +
        decide (sbtw (u_out.arg : Real.Angle) (v.arg : Real.Angle) (u_in.arg : Real.Angle)) := by
    have hg1 := germCrosses_prefix_identity hu_out_im hv
    have hg2 := germCrosses_prefix_identity hu_in_im hv
    simp only [hta_v_out, hta_v_in, false_and, decide_false,
      ← Bool.zero_eq_false, add_zero] at hg1 hg2
    rw [hg1, hg2]
    have hcancel : (decide (turnArg u_out < turnArg v) + decide (v.im < 0)) +
        (decide (turnArg u_in < turnArg v) + decide (v.im < 0)) =
        decide (turnArg u_out < turnArg v) + decide (turnArg u_in < turnArg v) := by
      rw [add_add_add_comm, BooleanRing.add_self, add_zero]
    rw [hcancel]
    have hsbtw_iff : sbtw (u_out.arg : Real.Angle) (v.arg : Real.Angle) (u_in.arg : Real.Angle) ↔
        (turnArg u_out < turnArg v ∧ turnArg v < turnArg u_in) ∨
        (turnArg v < turnArg u_in ∧ turnArg u_in < turnArg u_out) ∨
        (turnArg u_in < turnArg u_out ∧ turnArg u_out < turnArg v) := by
      rw [← turnArg_coe_angle u_out, ← turnArg_coe_angle v, ← turnArg_coe_angle u_in]
      exact sbtw_angle_iff_cyclic_lt (cut := 0)
        (by simpa [zero_add] using turnArg_mem hu_out_im)
        (by simpa [zero_add] using turnArg_mem hv)
        (by simpa [zero_add] using turnArg_mem hu_in_im)
        hta_v_out hta_v_in.symm hta_out_in
    simp only [hsbtw_iff]
    rcases lt_or_gt_of_ne hta_v_out with h1 | h1 <;>
      rcases lt_or_gt_of_ne hta_v_in with h2 | h2 <;>
      rcases lt_or_gt_of_ne hta_out_in with h3 | h3
    all_goals first
      | linarith
      | simp [h1, h2, h3, not_lt_of_ge h1.le, not_lt_of_ge h2.le, not_lt_of_ge h3.le,
          Bool.add_eq_xor]
  filter_upwards [eventually_rayParity_germ (polyStart Q) (polyEnd Q) (fun _ ↦ true) hheight
    (Q i) v hv hremote] with t ht htpos
  change rayParity (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q i + t • v) = _
  rw [ht htpos, hsum_germ, halg, hrgc, add_assoc]
  rfl

/-- For a height-distinct CCW simple polygon `Q`, the constant right-side germ color is `false`,
and at every vertex `i` a ray `v` enters the interior (`polyParity = true`) iff
`sbtw v_out v v_in`. -/
theorem eventually_polyParity_eq_decide_sbtw {p : ℕ} {Q : Fin p → ℂ}
    (hQ : IsHeightDistinctCCW Q) (i : Fin p) {v : ℂ} (hv : v.im ≠ 0)
    (hv_out : (v.arg : Real.Angle) ≠ ((Q (finRotate p i) - Q i).arg : Real.Angle))
    (hv_in : (v.arg : Real.Angle) ≠ ((Q ((finRotate p).symm i) - Q i).arg : Real.Angle)) :
    ∀ᶠ t : ℝ in nhds 0, 0 < t →
      polyParity Q (Q i + t • v) =
        @decide (sbtw ((Q (finRotate p i) - Q i).arg : Real.Angle) (v.arg : Real.Angle)
          ((Q ((finRotate p).symm i) - Q i).arg : Real.Angle)) (Classical.propDecidable _) := by
  classical
  have hp_pos : 0 < p := by have := hQ.1.1; omega
  have hp2 : 2 ≤ p := by have := hQ.1.1; omega
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin p))
    (fun j ↦ (Q j).im) ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩
  have hi₀_min : ∀ j : Fin p, (Q i₀).im ≤ (Q j).im := fun j ↦ hi₀ j (Finset.mem_univ j)
  have hcross : 0 < cross2D (Q (finRotate p i₀) - Q i₀) (Q ((finRotate p).symm i₀) - Q i₀) :=
    hQ.2.2 i₀ hi₀_min
  have hout_im : 0 < (Q (finRotate p i₀) - Q i₀).im := by
    have hle := hi₀_min (finRotate p i₀)
    have hne := hQ.2.1.ne (finRotate_ne_self hp2 i₀)
    exact sub_pos.mpr (lt_of_le_of_ne hle hne.symm)
  have hin_im : 0 < (Q ((finRotate p).symm i₀) - Q i₀).im := by
    have hle := hi₀_min ((finRotate p).symm i₀)
    have hne := hQ.2.1.ne (finRotate_symm_ne_self hp2 i₀)
    exact sub_pos.mpr (lt_of_le_of_ne hle hne.symm)
  -- Check `v = -Complex.I` at the lowest vertex `i₀`.
  have harg_negI : (-Complex.I).arg = -(Real.pi / 2) := Complex.arg_neg_I
  have harg_out := arg_mem_half_turn hout_im.ne'
  have harg_in := arg_mem_half_turn hin_im.ne'
  simp only [not_lt_of_ge hout_im.le, not_lt_of_ge hin_im.le, ↓reduceIte] at harg_out harg_in
  have hlt_oi : (Q (finRotate p i₀) - Q i₀).arg < (Q ((finRotate p).symm i₀) - Q i₀).arg :=
    (cross2D_pos_iff_arg_lt_of_im_pos hout_im hin_im).mp hcross
  have hne_Io : ((-Complex.I).arg : Real.Angle) ≠
      ((Q (finRotate p i₀) - Q i₀).arg : Real.Angle) := by
    intro h
    have := congrArg Real.Angle.toReal h
    rw [Complex.arg_coe_angle_toReal_eq_arg,
      Complex.arg_coe_angle_toReal_eq_arg, harg_negI] at this
    linarith [harg_out.1, Real.pi_pos]
  have hne_Ii : ((-Complex.I).arg : Real.Angle) ≠
      ((Q ((finRotate p).symm i₀) - Q i₀).arg : Real.Angle) := by
    intro h
    have := congrArg Real.Angle.toReal h
    rw [Complex.arg_coe_angle_toReal_eq_arg,
      Complex.arg_coe_angle_toReal_eq_arg, harg_negI] at this
    linarith [harg_in.1, Real.pi_pos]
  have hnot_sbtw : ¬ sbtw ((Q (finRotate p i₀) - Q i₀).arg : Real.Angle)
      ((-Complex.I).arg : Real.Angle) ((Q ((finRotate p).symm i₀) - Q i₀).arg : Real.Angle) := by
    rw [harg_negI]
    have hmem_o : (Q (finRotate p i₀) - Q i₀).arg ∈
        Ioo (-3 * Real.pi / 4) (-3 * Real.pi / 4 + 2 * Real.pi) :=
      ⟨by linarith [harg_out.1, Real.pi_pos], by linarith [harg_out.2, Real.pi_pos]⟩
    have hmem_i : (Q ((finRotate p).symm i₀) - Q i₀).arg ∈
        Ioo (-3 * Real.pi / 4) (-3 * Real.pi / 4 + 2 * Real.pi) :=
      ⟨by linarith [harg_in.1, Real.pi_pos], by linarith [harg_in.2, Real.pi_pos]⟩
    have hmem_I : -(Real.pi / 2) ∈ Ioo (-3 * Real.pi / 4) (-3 * Real.pi / 4 + 2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [sbtw_angle_iff_cyclic_lt hmem_o hmem_I hmem_i
      (by linarith [harg_out.1, Real.pi_pos]) (by linarith [harg_in.1, Real.pi_pos]) hlt_oi.ne]
    push Not
    exact ⟨fun _ ↦ by linarith [harg_out.1, Real.pi_pos],
      fun _ ↦ by linarith [hlt_oi], fun _ ↦ by linarith [harg_out.1, Real.pi_pos]⟩
  have hrgc_false : rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q i₀)
      (Q (finRotate p i₀) - Q i₀) = false := by
    have hev := eventually_polyParity_sector hQ.1 hQ.2.1 i₀ (v := -Complex.I) (by simp)
      hne_Io hne_Ii
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have ht := hball (y := ε / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith) (half_pos hε)
    have hlow : polyParity Q (Q i₀ + (ε / 2) • (-Complex.I)) = false :=
      polyParity_eq_false_of_im_lt fun j ↦ by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.neg_im, Complex.I_im, Complex.ofReal_im, Complex.I_re,
          mul_zero, add_zero, mul_neg, mul_one]
        linarith [hi₀_min j, half_pos hε]
    rw [hlow, decide_eq_false hnot_sbtw] at ht
    simpa [Bool.zero_eq_false] using ht.symm
  have hrgc_i : rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q i)
      (Q (finRotate p i) - Q i) = false :=
    (polyGermColor_const hQ.1 hQ.2.1 i i₀).trans hrgc_false
  filter_upwards [eventually_polyParity_sector hQ.1 hQ.2.1 i hv hv_out hv_in] with t ht htpos
  rw [ht htpos, hrgc_i]
  simp [Bool.zero_eq_false]

/-- Converse direction: if a height-distinct simple polygon has right-side germ color `false` at
some vertex, then it is `IsHeightDistinctCCW`. -/
theorem isHeightDistinctCCW_of_germColor_false {p : ℕ} {Q : Fin p → ℂ}
    (hQ : IsSimplePolygon Q) (him : Injective (fun i : Fin p ↦ (Q i).im))
    {k : Fin p} (hc : rayGermColor (polyStart Q) (polyEnd Q) (fun _ ↦ true) (Q k)
      (Q (finRotate p k) - Q k) = false) :
    IsHeightDistinctCCW Q := by
  classical
  have hp2 : 2 ≤ p := by have := hQ.1; omega
  refine ⟨hQ, him, fun i₀ hi₀_min ↦ ?_⟩
  have hout_im : 0 < (Q (finRotate p i₀) - Q i₀).im :=
    sub_pos.mpr (lt_of_le_of_ne (hi₀_min _) (him.ne (finRotate_ne_self hp2 i₀)).symm)
  have hin_im : 0 < (Q ((finRotate p).symm i₀) - Q i₀).im :=
    sub_pos.mpr (lt_of_le_of_ne (hi₀_min _) (him.ne (finRotate_symm_ne_self hp2 i₀)).symm)
  have harg_negI : (-Complex.I).arg = -(Real.pi / 2) := Complex.arg_neg_I
  have harg_out := arg_mem_half_turn hout_im.ne'
  have harg_in := arg_mem_half_turn hin_im.ne'
  simp only [not_lt_of_ge hout_im.le, not_lt_of_ge hin_im.le, ↓reduceIte] at harg_out harg_in
  have hne_Io : ((-Complex.I).arg : Real.Angle) ≠
      ((Q (finRotate p i₀) - Q i₀).arg : Real.Angle) := by
    intro h; have := congrArg Real.Angle.toReal h
    rw [Complex.arg_coe_angle_toReal_eq_arg,
      Complex.arg_coe_angle_toReal_eq_arg, harg_negI] at this
    linarith [harg_out.1, Real.pi_pos]
  have hne_Ii : ((-Complex.I).arg : Real.Angle) ≠
      ((Q ((finRotate p).symm i₀) - Q i₀).arg : Real.Angle) := by
    intro h; have := congrArg Real.Angle.toReal h
    rw [Complex.arg_coe_angle_toReal_eq_arg,
      Complex.arg_coe_angle_toReal_eq_arg, harg_negI] at this
    linarith [harg_in.1, Real.pi_pos]
  have hev := eventually_polyParity_sector hQ him i₀ (v := -Complex.I) (by simp) hne_Io hne_Ii
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have ht := hball (y := ε / 2)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith) (half_pos hε)
  have hlow : polyParity Q (Q i₀ + (ε / 2) • (-Complex.I)) = false :=
    polyParity_eq_false_of_im_lt fun j ↦ by
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.neg_im, Complex.I_im, Complex.ofReal_im, Complex.I_re,
        mul_zero, add_zero, mul_neg, mul_one]
      linarith [hi₀_min j, half_pos hε]
  rw [hlow, polyGermColor_const hQ him i₀ k, hc] at ht
  simp only [← Bool.zero_eq_false, zero_add] at ht
  have hnot_sbtw : ¬ sbtw ((Q (finRotate p i₀) - Q i₀).arg : Real.Angle)
      ((-Complex.I).arg : Real.Angle) ((Q ((finRotate p).symm i₀) - Q i₀).arg : Real.Angle) := by
    intro hs; rw [decide_eq_true hs] at ht; exact Bool.false_ne_true ht
  have hne_arg : (Q (finRotate p i₀) - Q i₀).arg ≠ (Q ((finRotate p).symm i₀) - Q i₀).arg :=
    fun h ↦ hQ.corner_dir_ne i₀ (congrArg (fun x : ℝ ↦ (x : Real.Angle)) h)
  rw [cross2D_pos_iff_arg_lt_of_im_pos hout_im hin_im]
  rcases lt_or_gt_of_ne hne_arg with hlt | hgt
  · exact hlt
  · exfalso; apply hnot_sbtw
    rw [harg_negI]
    have hmem_o : (Q (finRotate p i₀) - Q i₀).arg ∈
        Ioo (-3 * Real.pi / 4) (-3 * Real.pi / 4 + 2 * Real.pi) :=
      ⟨by linarith [harg_out.1, Real.pi_pos], by linarith [harg_out.2, Real.pi_pos]⟩
    have hmem_i : (Q ((finRotate p).symm i₀) - Q i₀).arg ∈
        Ioo (-3 * Real.pi / 4) (-3 * Real.pi / 4 + 2 * Real.pi) :=
      ⟨by linarith [harg_in.1, Real.pi_pos], by linarith [harg_in.2, Real.pi_pos]⟩
    have hmem_I : -(Real.pi / 2) ∈ Ioo (-3 * Real.pi / 4) (-3 * Real.pi / 4 + 2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [sbtw_angle_iff_cyclic_lt hmem_o hmem_I hmem_i
      (by linarith [harg_out.1, Real.pi_pos]) (by linarith [harg_in.1, Real.pi_pos]) hgt.ne']
    exact Or.inr (Or.inl ⟨by linarith [harg_in.1, Real.pi_pos], hgt⟩)

end RayParityForPolygons

end Papers.arxiv_1908_06504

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

public import Papers.arxiv_1908_06504.HardnessRigidity

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Three-Direction Triangular Grid Criterion for `TAR ≥ 60°`

Provides the linear isomorphism `ptOfL (l1 l2 : ℝ) : ℂ` recovering a point in `ℂ` from its
`(L₁, L₂)` triangular-grid coordinates (`y = (l2 - l1) / 2`), together with the master criterion
`tar_ge_pi_div_three_of_grid3`: any finite graph embedded via `ptOfL ∘ coord` whose edges lie on
`{0°, +60°, -60°}` lines with no vertex on an open edge and no overlapping parallel edges is a
straight-line drawing with `totalAngularResolution ≥ π / 3`.

## Main definitions

- `ptOfL`: inverse of `(lineCoord1, lineCoord2) : ℂ → ℝ × ℝ`.
- `yCoord`: normalized vertical coordinate `z.im / √3 = (L₂(z) - L₁(z)) / 2`.
- `dir6`: the six unit ray directions `{1, ω, ω - 1, -1, -ω, 1 - ω}` on `Fin 6`.

## Main results

- `tar_ge_pi_div_three_of_grid3`: 3-direction grid criterion yielding `IsStraightLineDrawing` and
  `π / 3 ≤ totalAngularResolution`.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open scoped Real

section TriangularGridCriterion

/-- Normalized vertical coordinate `y(z) = z.im / √3 = (L₂(z) - L₁(z)) / 2`, constant along
horizontal (`0°`) lines. -/
@[expose] noncomputable def yCoord (z : ℂ) : ℝ := z.im / Real.sqrt 3

/-- Point in `ℂ` with `lineCoord1 = l1` and `lineCoord2 = l2` (hence `yCoord = (l2 - l1) / 2`). -/
@[expose] noncomputable def ptOfL (l1 l2 : ℝ) : ℂ :=
  ⟨(l1 + l2) / 2, (l2 - l1) / 2 * Real.sqrt 3⟩

theorem lineCoord1_ptOfL (l1 l2 : ℝ) : lineCoord1 (ptOfL l1 l2) = l1 := by
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [lineCoord1_eq_re_im, ptOfL]; field_simp [hs]; ring

theorem lineCoord2_ptOfL (l1 l2 : ℝ) : lineCoord2 (ptOfL l1 l2) = l2 := by
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [lineCoord2_eq_re_im, ptOfL]; field_simp [hs]; ring

theorem yCoord_ptOfL (l1 l2 : ℝ) : yCoord (ptOfL l1 l2) = (l2 - l1) / 2 := by
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [yCoord, ptOfL]; field_simp [hs]

theorem ptOfL_injective : Injective (fun p : ℝ × ℝ ↦ ptOfL p.1 p.2) := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  have h1 := congrArg lineCoord1 h
  have h2 := congrArg lineCoord2 h
  rw [lineCoord1_ptOfL, lineCoord1_ptOfL] at h1
  rw [lineCoord2_ptOfL, lineCoord2_ptOfL] at h2
  exact Prod.ext h1 h2

theorem ptOfL_sub (a1 a2 b1 b2 : ℝ) :
    ptOfL a1 a2 - ptOfL b1 b2 = ptOfL (a1 - b1) (a2 - b2) := by
  apply Complex.ext <;> simp [ptOfL] <;> ring

theorem ptOfL_add (a1 a2 b1 b2 : ℝ) :
    ptOfL a1 a2 + ptOfL b1 b2 = ptOfL (a1 + b1) (a2 + b2) := by
  apply Complex.ext <;> simp [ptOfL] <;> ring

theorem ptOfL_smul (r l1 l2 : ℝ) :
    r • ptOfL l1 l2 = ptOfL (r * l1) (r * l2) := by
  apply Complex.ext <;> simp [ptOfL, Complex.real_smul] <;> ring

theorem ptOfL_diag (r : ℝ) : ptOfL r r = (r : ℂ) := by
  apply Complex.ext <;> simp [ptOfL]

theorem ptOfL_zero_right (r : ℝ) : ptOfL 0 r = (r : ℂ) * omega6 := by
  apply Complex.ext <;> simp [ptOfL] <;> ring

theorem ptOfL_right_zero (r : ℝ) : ptOfL r 0 = (r : ℂ) * (1 - omega6) := by
  apply Complex.ext <;> simp [ptOfL] <;> ring

/-- The six unit ray directions `{1, ω, ω - 1, -1, -ω, 1 - ω}` of the triangular lattice. -/
@[expose] noncomputable def dir6 : Fin 6 → ℂ :=
  ![1, omega6, omega6 - 1, -1, -omega6, 1 - omega6]

private theorem dir6_norm (d : Fin 6) : ‖dir6 d‖ = 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.norm_def, Complex.normSq_apply]
  suffices h : (dir6 d).re * (dir6 d).re + (dir6 d).im * (dir6 d).im = 1 by
    rw [h, Real.sqrt_one]
  fin_cases d <;>
    simp only [dir6, omega6_re, omega6_im, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im] <;>
    nlinarith

private theorem dir6_ne_zero (d : Fin 6) : dir6 d ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [dir6_norm]; norm_num)

private theorem pi_div_three_le_angle_of_two_mul_inner_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 2 * inner ℝ a b ≤ ‖a‖ * ‖b‖) :
    Real.pi / 3 ≤ InnerProductGeometry.angle a b := by
  have hcos : Real.cos (InnerProductGeometry.angle a b) = inner ℝ a b / (‖a‖ * ‖b‖) :=
    InnerProductGeometry.cos_angle a b
  have hpos : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  have hle_cos : Real.cos (InnerProductGeometry.angle a b) ≤ Real.cos (Real.pi / 3) := by
    rw [hcos, Real.cos_pi_div_three, div_le_iff₀ hpos]; linarith
  by_contra hlt; push Not at hlt
  have hgt := Real.strictAntiOn_cos
    ⟨InnerProductGeometry.angle_nonneg a b, InnerProductGeometry.angle_le_pi a b⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
  linarith

private theorem angle_dir6_ge_pi_div_three {d₁ d₂ : Fin 6} (hne : d₁ ≠ d₂) :
    Real.pi / 3 ≤ InnerProductGeometry.angle (dir6 d₁) (dir6 d₂) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine pi_div_three_le_angle_of_two_mul_inner_le (dir6_ne_zero d₁) (dir6_ne_zero d₂) ?_
  rw [dir6_norm, dir6_norm, mul_one]
  fin_cases d₁ <;> fin_cases d₂
  all_goals try exact (hne rfl).elim
  all_goals
    simp only [dir6, omega6_re, omega6_im, Complex.inner, Complex.mul_re, Complex.conj_re,
      Complex.conj_im,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Complex.one_re, Complex.one_im, Complex.neg_re,
      Complex.neg_im, Complex.sub_re, Complex.sub_im]
    nlinarith

private theorem dir6_neg (d : Fin 6) : -dir6 d = dir6 (d + 3) := by
  have hadd : ∀ x : Fin 6, x + 3 = ![3, 4, 5, 0, 1, 2] x := by decide
  rw [hadd]
  fin_cases d <;> apply Complex.ext <;>
    simp only [dir6, omega6_re, omega6_im, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im] <;>
    ring

private theorem crossingAngle_dir6_ge_pi_div_three {d₁ d₂ : Fin 6}
    (hne1 : d₁ ≠ d₂) (hne2 : d₁ ≠ d₂ + 3) :
    Real.pi / 3 ≤ min (InnerProductGeometry.angle (dir6 d₁) (dir6 d₂))
      (Real.pi - InnerProductGeometry.angle (dir6 d₁) (dir6 d₂)) := by
  refine le_min (angle_dir6_ge_pi_div_three hne1) ?_
  rw [← InnerProductGeometry.angle_neg_right, dir6_neg]
  exact angle_dir6_ge_pi_div_three hne2

/-- Helper: express `ptOfL l1v l2v - ptOfL l1u l2u` as a positive multiple of `dir6 d` when
`(l1u, l2u) ≠ (l1v, l2v)` lies on a `{0°, +60°, -60°}` line. -/
private theorem sub_ptOfL_eq_smul_dir6 {l1u l2u l1v l2v : ℝ}
    (hne : (l1u, l2u) ≠ (l1v, l2v))
    (hline : (l2u - l1u) / 2 = (l2v - l1v) / 2 ∨ l1u = l1v ∨ l2u = l2v) :
    ∃ (d : Fin 6) (r : ℝ), 0 < r ∧
      ptOfL l1v l2v - ptOfL l1u l2u = r • dir6 d ∧
      ((d = 0 ∨ d = 3) → (l2u - l1u) / 2 = (l2v - l1v) / 2) ∧
      ((d = 1 ∨ d = 4) → l1u = l1v) ∧
      ((d = 2 ∨ d = 5) → l2u = l2v) := by
  rw [ptOfL_sub]
  rcases hline with hy | hl1 | hl2
  · have hdiff : l2v - l2u = l1v - l1u := by linarith
    have hne1 : l1v - l1u ≠ 0 := fun h ↦ hne (Prod.ext (by linarith) (by linarith))
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · refine ⟨3, l1u - l1v, by linarith, ?_, fun _ ↦ hy, fun h ↦ by cases h <;> contradiction,
        fun h ↦ by cases h <;> contradiction⟩
      rw [hdiff, ptOfL_diag, dir6]; simp [Complex.real_smul]
    · refine ⟨0, l1v - l1u, hgt, ?_, fun _ ↦ hy, fun h ↦ by cases h <;> contradiction,
        fun h ↦ by cases h <;> contradiction⟩
      rw [hdiff, ptOfL_diag, dir6]; simp [Complex.real_smul]
  · have hne2 : l2v - l2u ≠ 0 := fun h ↦ hne (Prod.ext hl1 (by linarith))
    rcases lt_or_gt_of_ne hne2 with hlt | hgt
    · refine ⟨4, l2u - l2v, by linarith, ?_, fun h ↦ by cases h <;> contradiction, fun _ ↦ hl1,
        fun h ↦ by cases h <;> contradiction⟩
      rw [hl1, sub_self, ptOfL_zero_right, dir6]
      simp only [Fin.isValue, Matrix.cons_val, Complex.real_smul, Complex.ofReal_sub]
      ring
    · refine ⟨1, l2v - l2u, hgt, ?_, fun h ↦ by cases h <;> contradiction, fun _ ↦ hl1,
        fun h ↦ by cases h <;> contradiction⟩
      rw [hl1, sub_self, ptOfL_zero_right, dir6]
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.real_smul]
  · have hne1 : l1v - l1u ≠ 0 := fun h ↦ hne (Prod.ext (by linarith) hl2)
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · refine ⟨2, l1u - l1v, by linarith, ?_, fun h ↦ by cases h <;> contradiction,
        fun h ↦ by cases h <;> contradiction, fun _ ↦ hl2⟩
      rw [hl2, sub_self, ptOfL_right_zero, dir6]
      simp only [Fin.isValue, Matrix.cons_val, Complex.real_smul, Complex.ofReal_sub]
      ring
    · refine ⟨5, l1v - l1u, hgt, ?_, fun h ↦ by cases h <;> contradiction,
        fun h ↦ by cases h <;> contradiction, fun _ ↦ hl2⟩
      rw [hl2, sub_self, ptOfL_right_zero, dir6]
      simp only [Fin.isValue, Matrix.cons_val, Complex.real_smul]

/-- Helper: coordinates of a point on `openSegment ℝ (ptOfL a1 a2) (ptOfL b1 b2)`. -/
private theorem openSegment_ptOfL_coords {a1 a2 b1 b2 : ℝ} {p : ℂ}
    (hp : p ∈ openSegment ℝ (ptOfL a1 a2) (ptOfL b1 b2)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      lineCoord1 p = (1 - t) * a1 + t * b1 ∧
      lineCoord2 p = (1 - t) * a2 + t * b2 ∧
      yCoord p = (1 - t) * ((a2 - a1) / 2) + t * ((b2 - b1) / 2) := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
  rw [AffineMap.lineMap_apply_module]
  refine ⟨t, ht0, ht1, ?_, ?_, ?_⟩
  · rw [ptOfL_smul, ptOfL_smul, ptOfL_add, lineCoord1_ptOfL]
  · rw [ptOfL_smul, ptOfL_smul, ptOfL_add, lineCoord2_ptOfL]
  · rw [ptOfL_smul, ptOfL_smul, ptOfL_add, yCoord_ptOfL]; ring

/-- Helper: crossing-angle bound for the 3-direction grid criterion. -/
private theorem grid3_crossingAngle_ge {V : Type*} {G : SimpleGraph V}
    (coord : V → ℝ × ℝ) (hinj : Injective coord)
    (hline : ∀ ⦃u v : V⦄, G.Adj u v →
      ((coord u).2 - (coord u).1) / 2 = ((coord v).2 - (coord v).1) / 2 ∨
      (coord u).1 = (coord v).1 ∨ (coord u).2 = (coord v).2)
    (hno_par : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      (((coord u₁).2 - (coord u₁).1) / 2 = ((coord v₁).2 - (coord v₁).1) / 2 →
        ((coord u₂).2 - (coord u₂).1) / 2 = ((coord v₂).2 - (coord v₂).1) / 2 →
        ((coord u₁).2 - (coord u₁).1) / 2 = ((coord u₂).2 - (coord u₂).1) / 2 →
        max (coord u₁).1 (coord v₁).1 ≤ min (coord u₂).1 (coord v₂).1 ∨
        max (coord u₂).1 (coord v₂).1 ≤ min (coord u₁).1 (coord v₁).1) ∧
      ((coord u₁).1 = (coord v₁).1 → (coord u₂).1 = (coord v₂).1 →
        (coord u₁).1 = (coord u₂).1 →
        max (((coord u₁).2 - (coord u₁).1) / 2) (((coord v₁).2 - (coord v₁).1) / 2) ≤
          min (((coord u₂).2 - (coord u₂).1) / 2) (((coord v₂).2 - (coord v₂).1) / 2) ∨
        max (((coord u₂).2 - (coord u₂).1) / 2) (((coord v₂).2 - (coord v₂).1) / 2) ≤
          min (((coord u₁).2 - (coord u₁).1) / 2) (((coord v₁).2 - (coord v₁).1) / 2)) ∧
      ((coord u₁).2 = (coord v₁).2 → (coord u₂).2 = (coord v₂).2 →
        (coord u₁).2 = (coord u₂).2 →
        max (((coord u₁).2 - (coord u₁).1) / 2) (((coord v₁).2 - (coord v₁).1) / 2) ≤
          min (((coord u₂).2 - (coord u₂).1) / 2) (((coord v₂).2 - (coord v₂).1) / 2) ∨
        max (((coord u₂).2 - (coord u₂).1) / 2) (((coord v₂).2 - (coord v₂).1) / 2) ≤
          min (((coord u₁).2 - (coord u₁).1) / 2) (((coord v₁).2 - (coord v₁).1) / 2)))
    ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hcr : EdgesCross (fun v ↦ ptOfL (coord v).1 (coord v).2) u₁ v₁ u₂ v₂) :
    Real.pi / 3 ≤ crossingAngle (ptOfL (coord u₁).1 (coord u₁).2)
      (ptOfL (coord v₁).1 (coord v₁).2) (ptOfL (coord u₂).1 (coord u₂).2)
      (ptOfL (coord v₂).1 (coord v₂).2) := by
  obtain ⟨p, hp1, hp2⟩ := hcr
  obtain ⟨d₁, r₁, hr1, he1, hd1_0, hd1_1, hd1_2⟩ :=
    sub_ptOfL_eq_smul_dir6 (hinj.ne h₁.ne) (hline h₁)
  obtain ⟨d₂, r₂, hr2, he2, hd2_0, hd2_1, hd2_2⟩ :=
    sub_ptOfL_eq_smul_dir6 (hinj.ne h₂.ne) (hline h₂)
  obtain ⟨t₁, ht10, ht11, hl1_p1, hl2_p1, hy_p1⟩ := openSegment_ptOfL_coords hp1
  obtain ⟨t₂, ht20, ht21, hl1_p2, hl2_p2, hy_p2⟩ := openSegment_ptOfL_coords hp2
  have hbetween : ∀ {a b t : ℝ}, 0 < t → t < 1 → a ≠ b →
      min a b < (1 - t) * a + t * b ∧ (1 - t) * a + t * b < max a b := by
    intro a b t ht0 ht1 hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]; constructor <;> nlinarith
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]; constructor <;> nlinarith
  have hsame_slope :
      (((d₁ = 0 ∨ d₁ = 3) ∧ (d₂ = 0 ∨ d₂ = 3)) ∨
       ((d₁ = 1 ∨ d₁ = 4) ∧ (d₂ = 1 ∨ d₂ = 4)) ∨
       ((d₁ = 2 ∨ d₁ = 5) ∧ (d₂ = 2 ∨ d₂ = 5))) → False := by
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · have hy1 := hd1_0 ha; have hy2 := hd2_0 hb
      have hy_eq : ((coord u₁).2 - (coord u₁).1) / 2 = ((coord u₂).2 - (coord u₂).1) / 2 := by
        have h1' : yCoord p = ((coord u₁).2 - (coord u₁).1) / 2 := by rw [hy_p1, ← hy1]; ring
        have h2' : yCoord p = ((coord u₂).2 - (coord u₂).1) / 2 := by rw [hy_p2, ← hy2]; ring
        linarith
      have hne_x1 : (coord u₁).1 ≠ (coord v₁).1 := fun h ↦ hinj.ne h₁.ne (Prod.ext h (by linarith))
      have hne_x2 : (coord u₂).1 ≠ (coord v₂).1 := fun h ↦ hinj.ne h₂.ne (Prod.ext h (by linarith))
      have h1_lt := hl1_p1 ▸ hbetween ht10 ht11 hne_x1
      have h2_lt := hl1_p2 ▸ hbetween ht20 ht21 hne_x2
      rcases (hno_par h₁ h₂ hne).1 hy1 hy2 hy_eq with hle | hle <;> linarith
    · have hl1 := hd1_1 ha; have hl2 := hd2_1 hb
      have hl_eq : (coord u₁).1 = (coord u₂).1 := by
        have h1' : lineCoord1 p = (coord u₁).1 := by rw [hl1_p1, ← hl1]; ring
        have h2' : lineCoord1 p = (coord u₂).1 := by rw [hl1_p2, ← hl2]; ring
        linarith
      have hne_y1 : ((coord u₁).2 - (coord u₁).1) / 2 ≠ ((coord v₁).2 - (coord v₁).1) / 2 :=
        fun h ↦ hinj.ne h₁.ne (Prod.ext hl1 (by linarith))
      have hne_y2 : ((coord u₂).2 - (coord u₂).1) / 2 ≠ ((coord v₂).2 - (coord v₂).1) / 2 :=
        fun h ↦ hinj.ne h₂.ne (Prod.ext hl2 (by linarith))
      have h1_lt := hy_p1 ▸ hbetween ht10 ht11 hne_y1
      have h2_lt := hy_p2 ▸ hbetween ht20 ht21 hne_y2
      rcases (hno_par h₁ h₂ hne).2.1 hl1 hl2 hl_eq with hle | hle <;> linarith
    · have hl1 := hd1_2 ha; have hl2 := hd2_2 hb
      have hl_eq : (coord u₁).2 = (coord u₂).2 := by
        have h1' : lineCoord2 p = (coord u₁).2 := by rw [hl2_p1, ← hl1]; ring
        have h2' : lineCoord2 p = (coord u₂).2 := by rw [hl2_p2, ← hl2]; ring
        linarith
      have hne_y1 : ((coord u₁).2 - (coord u₁).1) / 2 ≠ ((coord v₁).2 - (coord v₁).1) / 2 :=
        fun h ↦ hinj.ne h₁.ne (Prod.ext (by linarith) hl1)
      have hne_y2 : ((coord u₂).2 - (coord u₂).1) / 2 ≠ ((coord v₂).2 - (coord v₂).1) / 2 :=
        fun h ↦ hinj.ne h₂.ne (Prod.ext (by linarith) hl2)
      have h1_lt := hy_p1 ▸ hbetween ht10 ht11 hne_y1
      have h2_lt := hy_p2 ▸ hbetween ht20 ht21 hne_y2
      rcases (hno_par h₁ h₂ hne).2.2 hl1 hl2 hl_eq with hle | hle <;> linarith
  have hnot_par : d₁ ≠ d₂ ∧ d₁ ≠ d₂ + 3 := by
    constructor
    · rintro rfl; apply hsame_slope; fin_cases d₁ <;> decide
    · rintro rfl; apply hsame_slope; fin_cases d₂ <;> decide
  rw [crossingAngle_eq_min]
  rw [he1, he2, InnerProductGeometry.angle_smul_left_of_pos _ _ hr1,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hr2]
  exact crossingAngle_dir6_ge_pi_div_three hnot_par.1 hnot_par.2

/-- **Master 3-Direction Grid Criterion**: if a graph `G` is embedded by
`ν v = ptOfL (coord v).1 (coord v).2` such that:
1. `coord` is injective;
2. every edge lies on a `{0°, +60°, -60°}` line (`y`, `L₁`, or `L₂` constant);
3. no vertex lies strictly between an edge's endpoints along that line;
4. no two distinct edges on the same `{0°, +60°, -60°}` line have overlapping open intervals;

then `(G, ν)` is a straight-line drawing with `totalAngularResolution G ν ≥ π / 3`. -/
theorem tar_ge_pi_div_three_of_grid3 {V : Type*} {G : SimpleGraph V}
    (coord : V → ℝ × ℝ)
    (hinj : Injective coord)
    (hline : ∀ ⦃u v : V⦄, G.Adj u v →
      ((coord u).2 - (coord u).1) / 2 = ((coord v).2 - (coord v).1) / 2 ∨
      (coord u).1 = (coord v).1 ∨ (coord u).2 = (coord v).2)
    (hno_vert : ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V,
      (((coord u).2 - (coord u).1) / 2 = ((coord v).2 - (coord v).1) / 2 →
        ((coord w).2 - (coord w).1) / 2 = ((coord u).2 - (coord u).1) / 2 →
        ¬ (min (coord u).1 (coord v).1 < (coord w).1 ∧
          (coord w).1 < max (coord u).1 (coord v).1)) ∧
      ((coord u).1 = (coord v).1 → (coord w).1 = (coord u).1 →
        ¬ (min (((coord u).2 - (coord u).1) / 2) (((coord v).2 - (coord v).1) / 2) <
            ((coord w).2 - (coord w).1) / 2 ∧
          ((coord w).2 - (coord w).1) / 2 <
            max (((coord u).2 - (coord u).1) / 2) (((coord v).2 - (coord v).1) / 2))) ∧
      ((coord u).2 = (coord v).2 → (coord w).2 = (coord u).2 →
        ¬ (min (((coord u).2 - (coord u).1) / 2) (((coord v).2 - (coord v).1) / 2) <
            ((coord w).2 - (coord w).1) / 2 ∧
          ((coord w).2 - (coord w).1) / 2 <
            max (((coord u).2 - (coord u).1) / 2) (((coord v).2 - (coord v).1) / 2))))
    (hno_par : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      (((coord u₁).2 - (coord u₁).1) / 2 = ((coord v₁).2 - (coord v₁).1) / 2 →
        ((coord u₂).2 - (coord u₂).1) / 2 = ((coord v₂).2 - (coord v₂).1) / 2 →
        ((coord u₁).2 - (coord u₁).1) / 2 = ((coord u₂).2 - (coord u₂).1) / 2 →
        max (coord u₁).1 (coord v₁).1 ≤ min (coord u₂).1 (coord v₂).1 ∨
        max (coord u₂).1 (coord v₂).1 ≤ min (coord u₁).1 (coord v₁).1) ∧
      ((coord u₁).1 = (coord v₁).1 → (coord u₂).1 = (coord v₂).1 →
        (coord u₁).1 = (coord u₂).1 →
        max (((coord u₁).2 - (coord u₁).1) / 2) (((coord v₁).2 - (coord v₁).1) / 2) ≤
          min (((coord u₂).2 - (coord u₂).1) / 2) (((coord v₂).2 - (coord v₂).1) / 2) ∨
        max (((coord u₂).2 - (coord u₂).1) / 2) (((coord v₂).2 - (coord v₂).1) / 2) ≤
          min (((coord u₁).2 - (coord u₁).1) / 2) (((coord v₁).2 - (coord v₁).1) / 2)) ∧
      ((coord u₁).2 = (coord v₁).2 → (coord u₂).2 = (coord v₂).2 →
        (coord u₁).2 = (coord u₂).2 →
        max (((coord u₁).2 - (coord u₁).1) / 2) (((coord v₁).2 - (coord v₁).1) / 2) ≤
          min (((coord u₂).2 - (coord u₂).1) / 2) (((coord v₂).2 - (coord v₂).1) / 2) ∨
        max (((coord u₂).2 - (coord u₂).1) / 2) (((coord v₂).2 - (coord v₂).1) / 2) ≤
          min (((coord u₁).2 - (coord u₁).1) / 2) (((coord v₁).2 - (coord v₁).1) / 2))) :
    let ν : V → ℂ := fun v ↦ ptOfL (coord v).1 (coord v).2
    IsStraightLineDrawing G ν ∧ Real.pi / 3 ≤ totalAngularResolution G ν := by
  intro ν
  have hν_inj : Injective ν := ptOfL_injective.comp hinj
  have hD : IsStraightLineDrawing G ν := by
    refine ⟨hν_inj, fun u v huv w hw ↦ ?_⟩
    obtain ⟨t, ht0, ht1, hl1, hl2, hy⟩ := openSegment_ptOfL_coords hw
    rw [lineCoord1_ptOfL] at hl1; rw [lineCoord2_ptOfL] at hl2; rw [yCoord_ptOfL] at hy
    have hne_c : coord u ≠ coord v := hinj.ne huv.ne
    rcases hline huv with hcy | hcl1 | hcl2
    · have hne1 : (coord u).1 ≠ (coord v).1 := fun h ↦ hne_c (Prod.ext h (by linarith))
      have hyw : ((coord w).2 - (coord w).1) / 2 = ((coord u).2 - (coord u).1) / 2 := by
        rw [hy, ← hcy]; ring
      refine (hno_vert huv w).1 hcy hyw ⟨?_, ?_⟩
      · rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · rw [min_eq_left hlt.le]; nlinarith
        · rw [min_eq_right hgt.le]; nlinarith
      · rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · rw [max_eq_right hlt.le]; nlinarith
        · rw [max_eq_left hgt.le]; nlinarith
    · have hne2 : (coord u).2 ≠ (coord v).2 := fun h ↦ hne_c (Prod.ext hcl1 h)
      have hl1w : (coord w).1 = (coord u).1 := by rw [hl1, ← hcl1]; ring
      have hney : ((coord u).2 - (coord u).1) / 2 ≠ ((coord v).2 - (coord v).1) / 2 := by
        intro h; exact hne2 (by linarith)
      refine (hno_vert huv w).2.1 hcl1 hl1w ⟨?_, ?_⟩
      · rcases lt_or_gt_of_ne hney with hlt | hgt
        · rw [min_eq_left hlt.le]; nlinarith
        · rw [min_eq_right hgt.le]; nlinarith
      · rcases lt_or_gt_of_ne hney with hlt | hgt
        · rw [max_eq_right hlt.le]; nlinarith
        · rw [max_eq_left hgt.le]; nlinarith
    · have hne1 : (coord u).1 ≠ (coord v).1 := fun h ↦ hne_c (Prod.ext h hcl2)
      have hl2w : (coord w).2 = (coord u).2 := by rw [hl2, ← hcl2]; ring
      have hney : ((coord u).2 - (coord u).1) / 2 ≠ ((coord v).2 - (coord v).1) / 2 := by
        intro h; exact hne1 (by linarith)
      refine (hno_vert huv w).2.2 hcl2 hl2w ⟨?_, ?_⟩
      · rcases lt_or_gt_of_ne hney with hlt | hgt
        · rw [min_eq_left hlt.le]; nlinarith
        · rw [min_eq_right hgt.le]; nlinarith
      · rcases lt_or_gt_of_ne hney with hlt | hgt
        · rw [max_eq_right hlt.le]; nlinarith
        · rw [max_eq_left hgt.le]; nlinarith
  refine ⟨hD, (le_totalAngularResolution_iff (by linarith [Real.pi_pos])).mpr
    ⟨?_, grid3_crossingAngle_ge coord hinj hline hno_par⟩⟩
  intro u v w huv huw hvw
  obtain ⟨d₁, r₁, hr1, hv_eq, _⟩ := sub_ptOfL_eq_smul_dir6 (hinj.ne huv.ne) (hline huv)
  obtain ⟨d₂, r₂, hr2, hw_eq, _⟩ := sub_ptOfL_eq_smul_dir6 (hinj.ne huw.ne) (hline huw)
  have hd_ne : d₁ ≠ d₂ := by
    rintro rfl
    have hrel : ν v - ν u = (r₁ / r₂) • (ν w - ν u) := by
      change ptOfL (coord v).1 (coord v).2 - ptOfL (coord u).1 (coord u).2 =
        (r₁ / r₂) • (ptOfL (coord w).1 (coord w).2 - ptOfL (coord u).1 (coord u).2)
      rw [hv_eq, hw_eq, smul_smul, div_mul_cancel₀ _ hr2.ne']
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · apply hD.2 huw v
      rw [openSegment_eq_image_lineMap]
      refine ⟨r₁ / r₂, ⟨div_pos hr1 hr2, (div_lt_one hr2).mpr hlt⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module, sub_smul, one_smul]
      rw [smul_sub] at hrel; linear_combination -hrel
    · exact hvw (hν_inj (by rw [div_self hr1.ne', one_smul] at hrel; linear_combination hrel))
    · apply hD.2 huv w
      rw [openSegment_eq_image_lineMap]
      refine ⟨r₂ / r₁, ⟨div_pos hr2 hr1, (div_lt_one hr1).mpr hgt⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module, sub_smul, one_smul]
      have hrel' : ν w - ν u = (r₂ / r₁) • (ν v - ν u) := by
        rw [hrel, smul_smul, div_mul_div_cancel₀ hr1.ne', div_self hr2.ne', one_smul]
      rw [smul_sub] at hrel'; linear_combination -hrel'
  rw [incidentAngle_eq_angle]
  change Real.pi / 3 ≤ InnerProductGeometry.angle
    (ptOfL (coord v).1 (coord v).2 - ptOfL (coord u).1 (coord u).2)
    (ptOfL (coord w).1 (coord w).2 - ptOfL (coord u).1 (coord u).2)
  rw [hv_eq, hw_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ hr1,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hr2]
  exact angle_dir6_ge_pi_div_three hd_ne

end TriangularGridCriterion

end Papers.arxiv_1908_06504

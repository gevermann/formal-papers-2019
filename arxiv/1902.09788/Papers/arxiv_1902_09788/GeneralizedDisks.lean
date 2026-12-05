module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernest K. Ryu, Robert Hannah, Wotao Yin,
   "Scaled Relative Graphs: Nonexpansive operators via 2D Euclidean Geometry", arXiv:1902.09788v4,
   https://arxiv.org/abs/1902.09788, DOI: https://doi.org/10.1007/s10107-021-01639-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ScaledRelativeGraph.Classes

/-!
# Generalized Closed Disks on the Extended Complex Plane

Extended-complex quadratic regions and generalized closed disks on the Riemann sphere `OnePoint ℂ`,
established under standard Lean axioms as the inversive-geometric foundation for Scaled Relative
Graph (SRG) inversion and Möbius-invariant circle numbers:

- Extended-complex quadratic regions `quadRegion` on `OnePoint ℂ`, their finite part
  `finitePart_quadRegion`, and exact transformation formulas under extended complex inversion
  (`invSet_quadRegion`), nonzero real scaling (`smulRealSet_quadRegion`), and complex translation
  (`addComplexSet_quadRegion`).
- Generalized closed disks `IsGeneralizedClosedDisk` on `OnePoint ℂ`, defined as quadratic regions
  `quadRegion a u c` with positive discriminant `a * c < ‖u‖ ^ 2`.
- Three-way Euclidean classification `isGeneralizedClosedDisk_iff_cases` into Euclidean closed
  disks of positive radius (`isGeneralizedClosedDisk_closedBall`), extended closed half-planes
  containing `OnePoint.infty` (`isGeneralizedClosedDisk_halfPlane`), and extended closed exteriors
  of open Euclidean disks of positive radius (`isGeneralizedClosedDisk_exteriorDisk`).
- Nonemptiness (`IsGeneralizedClosedDisk.nonempty`), properness (`IsGeneralizedClosedDisk.ne_univ`),
  and closure under extended complex inversion (`IsGeneralizedClosedDisk.invSet`), nonzero real
  scaling (`IsGeneralizedClosedDisk.smulRealSet`), and complex translation
  (`IsGeneralizedClosedDisk.addComplexSet`).

## Main declarations

- `quadRegion`, `finitePart_quadRegion`, `invSet_quadRegion`, `smulRealSet_quadRegion`,
  `addComplexSet_quadRegion`
- `IsGeneralizedClosedDisk`, `isGeneralizedClosedDisk_closedBall`,
  `isGeneralizedClosedDisk_halfPlane`, `isGeneralizedClosedDisk_exteriorDisk`,
  `isGeneralizedClosedDisk_iff_cases`
- `IsGeneralizedClosedDisk.nonempty`, `IsGeneralizedClosedDisk.ne_univ`,
  `IsGeneralizedClosedDisk.invSet`, `IsGeneralizedClosedDisk.smulRealSet`,
  `IsGeneralizedClosedDisk.addComplexSet`

## Source correspondence

Anchored to `arXiv:1902.09788v4` (`main.tex`):
- Section 2 inversive geometry on the extended complex plane, Figures 2–3 (lines 710–933):
  `quadRegion`, `invSet_quadRegion`, `smulRealSet_quadRegion`, `addComplexSet_quadRegion`,
  `IsGeneralizedClosedDisk`, `isGeneralizedClosedDisk_closedBall`,
  `isGeneralizedClosedDisk_halfPlane`, `isGeneralizedClosedDisk_exteriorDisk`,
  `isGeneralizedClosedDisk_iff_cases`, `IsGeneralizedClosedDisk.invSet`.
- Appendix B generating regions on `OnePoint ℂ` (lines 6126–6197):
  `IsGeneralizedClosedDisk.nonempty`, `IsGeneralizedClosedDisk.ne_univ`,
  `IsGeneralizedClosedDisk.smulRealSet`, `IsGeneralizedClosedDisk.addComplexSet`.

## Formalization Notes

None in Section 2 or Figures 2–3; in Appendix B (lines 6128–6134), interpreting disks on
`OnePoint ℂ` via `IsGeneralizedClosedDisk` (which includes closed exteriors of open Euclidean disks
alongside Euclidean closed disks and extended closed half-planes, consistent with Section 2)
restores invariance of the circle number under relational inversion (see `CircleNumber.lean`).
-/

@[expose] public section

namespace Papers.arxiv_1902_09788

open ComplexConjugate MonotoneOperator Set
open scoped InnerProductSpace Real

private lemma conj_mul_re (u w : ℂ) : (conj u * w).re = u.re * w.re + u.im * w.im := by
  simp [Complex.mul_re]

private lemma norm_sq_eq_coords (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq w).symm

/-- Extended-complex quadratic region `{z ∈ OnePoint ℂ | Q_{a, u, c}(z) ≤ 0}`, defined at finite
points `w : ℂ` by `a * ‖w‖ ^ 2 + 2 * (conj u * w).re + c ≤ 0` and containing `∞` iff `a ≤ 0`. -/
def quadRegion (a : ℝ) (u : ℂ) (c : ℝ) : Set (OnePoint ℂ) :=
  {z | OnePoint.rec (a ≤ 0) (fun w : ℂ ↦ a * ‖w‖ ^ 2 + 2 * (conj u * w).re + c ≤ 0) z}

theorem quadRegion_def (a : ℝ) (u : ℂ) (c : ℝ) :
    quadRegion a u c =
      {z | OnePoint.rec (a ≤ 0) (fun w : ℂ ↦ a * ‖w‖ ^ 2 + 2 * (conj u * w).re + c ≤ 0) z} := rfl

@[simp, grind =] theorem infty_mem_quadRegion_iff {a : ℝ} {u : ℂ} {c : ℝ} :
    OnePoint.infty ∈ quadRegion a u c ↔ a ≤ 0 := Iff.rfl

@[simp, grind =] theorem coe_mem_quadRegion_iff {a : ℝ} {u : ℂ} {c : ℝ} {w : ℂ} :
    (w : OnePoint ℂ) ∈ quadRegion a u c ↔ a * ‖w‖ ^ 2 + 2 * (conj u * w).re + c ≤ 0 := Iff.rfl

/-- Finite part of `quadRegion a u c`. -/
theorem finitePart_quadRegion (a : ℝ) (u : ℂ) (c : ℝ) :
    OnePoint.finitePart (quadRegion a u c) =
      {w : ℂ | a * ‖w‖ ^ 2 + 2 * (conj u * w).re + c ≤ 0} := rfl

/-- Extended complex inversion transforms `quadRegion a u c` into `quadRegion c (conj u) a`. -/
theorem invSet_quadRegion (a : ℝ) (u : ℂ) (c : ℝ) :
    OnePoint.invSet (quadRegion a u c) = quadRegion c (conj u) a := by
  ext z; induction z using OnePoint.rec with
  | infty => simp
  | coe w =>
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · rw [OnePoint.mem_invSet_iff, OnePoint.extInv_coe_of_ne_zero hw, coe_mem_quadRegion_iff,
        coe_mem_quadRegion_iff]
      have hns : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      have hre : (conj u * w⁻¹).re = (conj (conj u) * w).re / ‖w‖ ^ 2 := by
        rw [starRingEnd_self_apply, conj_mul_re, Complex.mul_re, Complex.inv_re, Complex.inv_im,
          Complex.normSq_eq_norm_sq]
        ring
      rw [norm_inv, inv_pow, hre]
      have hmul : (a * (‖w‖ ^ 2)⁻¹ + 2 * ((conj (conj u) * w).re / ‖w‖ ^ 2) + c) * ‖w‖ ^ 2 =
          c * ‖w‖ ^ 2 + 2 * (conj (conj u) * w).re + a := by
        field_simp [hns.ne']; ring
      exact ⟨fun h ↦ by nlinarith [mul_nonpos_of_nonpos_of_nonneg h hns.le, hmul],
        fun h ↦ nonpos_of_mul_nonpos_left (by linarith [hmul]) hns⟩

/-- Nonzero real scaling transforms `quadRegion a u c` into `quadRegion a (α • u) (α ^ 2 * c)`. -/
theorem smulRealSet_quadRegion {α : ℝ} (hα : α ≠ 0) (a : ℝ) (u : ℂ) (c : ℝ) :
    OnePoint.smulRealSet α (quadRegion a u c) = quadRegion a (α • u) (α ^ 2 * c) := by
  ext z; induction z using OnePoint.rec with
  | infty => simp
  | coe w =>
    rw [OnePoint.coe_mem_smulRealSet_iff hα, coe_mem_quadRegion_iff, coe_mem_quadRegion_iff]
    have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    have hident : (a * ‖α⁻¹ • w‖ ^ 2 + 2 * (conj u * (α⁻¹ • w)).re + c) * α ^ 2 =
        a * ‖w‖ ^ 2 + 2 * (conj (α • u) * w).re + α ^ 2 * c := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, conj_mul_re, conj_mul_re]
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, zero_mul, sub_zero, add_zero]
      field_simp [hα]
    exact ⟨fun h ↦ by nlinarith [mul_nonpos_of_nonpos_of_nonneg h hα2.le, hident],
      fun h ↦ nonpos_of_mul_nonpos_left (by linarith [hident]) hα2⟩

/-- Complex translation by `d` transforms `quadRegion a u c` into
`quadRegion a (u - a • d) (a * ‖d‖ ^ 2 - 2 * (conj u * d).re + c)`. -/
theorem addComplexSet_quadRegion (d : ℂ) (a : ℝ) (u : ℂ) (c : ℝ) :
    OnePoint.addComplexSet d (quadRegion a u c) =
      quadRegion a (u - a • d) (a * ‖d‖ ^ 2 - 2 * (conj u * d).re + c) := by
  ext z; induction z using OnePoint.rec with
  | infty => simp
  | coe w =>
    rw [OnePoint.coe_mem_addComplexSet_iff, coe_mem_quadRegion_iff, coe_mem_quadRegion_iff]
    have hident : a * ‖w - d‖ ^ 2 + 2 * (conj u * (w - d)).re + c =
        a * ‖w‖ ^ 2 + 2 * (conj (u - a • d) * w).re +
          (a * ‖d‖ ^ 2 - 2 * (conj u * d).re + c) := by
      rw [norm_sq_eq_coords (w - d), norm_sq_eq_coords w, norm_sq_eq_coords d,
        conj_mul_re u (w - d), conj_mul_re (u - a • d) w, conj_mul_re u d]
      simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
      ring
    rw [hident]

/-- A subset `B ⊆ OnePoint ℂ` is a *generalized closed disk* on the Riemann sphere if it equals a
non-degenerate quadratic region `quadRegion a u c` with positive discriminant `a * c < ‖u‖ ^ 2`. -/
def IsGeneralizedClosedDisk (B : Set (OnePoint ℂ)) : Prop :=
  ∃ (a : ℝ) (u : ℂ) (c : ℝ), a * c < ‖u‖ ^ 2 ∧ B = quadRegion a u c

theorem isGeneralizedClosedDisk_def (B : Set (OnePoint ℂ)) :
    IsGeneralizedClosedDisk B =
      ∃ (a : ℝ) (u : ℂ) (c : ℝ), a * c < ‖u‖ ^ 2 ∧ B = quadRegion a u c := rfl

@[simp, grind =] theorem isGeneralizedClosedDisk_iff {B : Set (OnePoint ℂ)} :
    IsGeneralizedClosedDisk B ↔
      ∃ (a : ℝ) (u : ℂ) (c : ℝ), a * c < ‖u‖ ^ 2 ∧ B = quadRegion a u c := Iff.rfl

/-- Every Euclidean closed disk of positive radius in `ℂ` embeds as a generalized closed disk in
`OnePoint ℂ`. -/
theorem isGeneralizedClosedDisk_closedBall {z₀ : ℂ} {r : ℝ} (hr : 0 < r) :
    IsGeneralizedClosedDisk (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ r) := by
  refine ⟨1, -z₀, ‖z₀‖ ^ 2 - r ^ 2, ?_, ?_⟩
  · rw [norm_neg]; linarith [sq_pos_of_pos hr]
  · ext z; induction z using OnePoint.rec with
    | infty => simp
    | coe w =>
      simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
        dist_eq_norm, coe_mem_quadRegion_iff, one_mul, map_neg, neg_mul, Complex.neg_re]
      rw [← sq_le_sq₀ (norm_nonneg _) hr.le, norm_sq_eq_coords (w - z₀), norm_sq_eq_coords w,
        norm_sq_eq_coords z₀, conj_mul_re]
      simp only [Complex.sub_re, Complex.sub_im]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every extended closed half-plane `{w ∈ ℂ | Re(conj v * w) + d ≤ 0} ∪ {∞}` with `v ≠ 0` is a
generalized closed disk in `OnePoint ℂ`. -/
theorem isGeneralizedClosedDisk_halfPlane {v : ℂ} (hv : v ≠ 0) (d : ℝ) :
    IsGeneralizedClosedDisk
      ((((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | (conj v * w).re + d ≤ 0}) ∪ {OnePoint.infty}) := by
  refine ⟨0, v, 2 * d, ?_, ?_⟩
  · rw [zero_mul]; exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  · ext z; induction z using OnePoint.rec with
    | infty => simp
    | coe w =>
      simp only [Set.mem_union, Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, OnePoint.coe_ne_infty, or_false,
        coe_mem_quadRegion_iff, zero_mul, zero_add]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every closed exterior `{w ∈ ℂ | r ≤ ‖w - z₀‖} ∪ {∞}` of an open Euclidean disk (`0 < r`) is a
generalized closed disk in `OnePoint ℂ`. -/
theorem isGeneralizedClosedDisk_exteriorDisk {z₀ : ℂ} {r : ℝ} (hr : 0 < r) :
    IsGeneralizedClosedDisk
      ((((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | r ≤ ‖w - z₀‖}) ∪ {OnePoint.infty}) := by
  refine ⟨-1, z₀, r ^ 2 - ‖z₀‖ ^ 2, ?_, ?_⟩
  · linarith [sq_pos_of_pos hr]
  · ext z; induction z using OnePoint.rec with
    | infty => simp
    | coe w =>
      simp only [Set.mem_union, Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, OnePoint.coe_ne_infty, or_false,
        coe_mem_quadRegion_iff]
      rw [← sq_le_sq₀ hr.le (norm_nonneg _), norm_sq_eq_coords (w - z₀), norm_sq_eq_coords w,
        norm_sq_eq_coords z₀, conj_mul_re]
      simp only [Complex.sub_re, Complex.sub_im]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma quadRegion_complete_square {a : ℝ} (ha : a ≠ 0) (u w : ℂ) (c : ℝ) :
    a * ‖w‖ ^ 2 + 2 * (conj u * w).re + c =
      a * ‖w - (-(a⁻¹ • u))‖ ^ 2 - (‖u‖ ^ 2 - a * c) / a := by
  rw [sub_neg_eq_add, norm_sq_eq_coords (w + a⁻¹ • u), norm_sq_eq_coords w, norm_sq_eq_coords u,
    conj_mul_re]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
  field_simp [ha]; ring

/-- Three-way geometric classification of generalized closed disks on `OnePoint ℂ`: Euclidean
closed disks of positive radius, extended closed half-planes, and extended closed exteriors of open
Euclidean disks of positive radius. -/
theorem isGeneralizedClosedDisk_iff_cases {B : Set (OnePoint ℂ)} :
    IsGeneralizedClosedDisk B ↔
      (∃ (z₀ : ℂ) (r : ℝ), 0 < r ∧ B = ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ r) ∨
      (∃ (v : ℂ) (d : ℝ), v ≠ 0 ∧
        B = (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | (conj v * w).re + d ≤ 0}) ∪ {OnePoint.infty}) ∨
      (∃ (z₀ : ℂ) (r : ℝ), 0 < r ∧
        B = (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | r ≤ ‖w - z₀‖}) ∪ {OnePoint.infty}) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, u, c, hdisc, rfl⟩
    have hΔ : 0 < ‖u‖ ^ 2 - a * c := sub_pos.mpr hdisc
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · right; right
      let z₀ : ℂ := -(a⁻¹ • u)
      let r : ℝ := √(‖u‖ ^ 2 - a * c) / (-a)
      have hr : 0 < r := div_pos (Real.sqrt_pos.mpr hΔ) (neg_pos.mpr ha)
      have har2 : (-a) * r ^ 2 = -(‖u‖ ^ 2 - a * c) / a := by
        dsimp only [r]; rw [div_pow, Real.sq_sqrt hΔ.le]; field_simp [ha.ne']
      refine ⟨z₀, r, hr, ?_⟩
      ext z; induction z using OnePoint.rec with
      | infty => simp [ha.le]
      | coe w =>
        simp only [coe_mem_quadRegion_iff, Set.mem_union, Set.mem_image, OnePoint.coe_eq_coe,
          exists_eq_right, Set.mem_ofPred_eq, Set.mem_singleton_iff, OnePoint.coe_ne_infty,
          or_false, quadRegion_complete_square (ne_of_lt ha) u w c,
          ← sq_le_sq₀ hr.le (norm_nonneg _)]
        have hneg : 0 < -a := neg_pos.mpr ha
        have har2' : -(‖u‖ ^ 2 - a * c) / a = (-a) * r ^ 2 := har2.symm
        have hz₀_eq : -(a⁻¹ • u) = z₀ := rfl
        rw [hz₀_eq]
        constructor
        · intro h
          have h1 : -a * ‖w - z₀‖ ^ 2 ≥ -a * r ^ 2 := by
            have h' : -a * ‖w - z₀‖ ^ 2 = -(a * ‖w - z₀‖ ^ 2) := by ring
            have h'' : -(‖u‖ ^ 2 - a * c) / a = -((‖u‖ ^ 2 - a * c) / a) := by ring
            linarith
          exact le_of_mul_le_mul_left h1 hneg
        · intro h
          have hm := mul_le_mul_of_nonneg_left h hneg.le
          have h' : -a * ‖w - z₀‖ ^ 2 = -(a * ‖w - z₀‖ ^ 2) := by ring
          have h'' : -(‖u‖ ^ 2 - a * c) / a = -((‖u‖ ^ 2 - a * c) / a) := by ring
          linarith
    · right; left
      have hu : u ≠ 0 := by
        intro h0; subst h0; simp at hdisc
      refine ⟨u, c / 2, hu, ?_⟩
      ext z; induction z using OnePoint.rec with
      | infty => simp
      | coe w =>
        simp only [coe_mem_quadRegion_iff, zero_mul, zero_add, Set.mem_union, Set.mem_image,
          OnePoint.coe_eq_coe, exists_eq_right, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          OnePoint.coe_ne_infty, or_false]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · left
      let z₀ : ℂ := -(a⁻¹ • u)
      let r : ℝ := √(‖u‖ ^ 2 - a * c) / a
      have hr : 0 < r := div_pos (Real.sqrt_pos.mpr hΔ) ha
      have har2 : a * r ^ 2 = (‖u‖ ^ 2 - a * c) / a := by
        dsimp only [r]; rw [div_pow, Real.sq_sqrt hΔ.le]; field_simp [ha.ne']
      refine ⟨z₀, r, hr, ?_⟩
      ext z; induction z using OnePoint.rec with
      | infty => simp [ha.not_ge]
      | coe w =>
        simp only [coe_mem_quadRegion_iff, Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
          Metric.mem_closedBall, dist_eq_norm, quadRegion_complete_square ha.ne' u w c,
          ← sq_le_sq₀ (norm_nonneg _) hr.le]
        exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith [har2]) ha,
          fun h ↦ by nlinarith [mul_le_mul_of_nonneg_left h ha.le, har2]⟩
  · rintro (⟨z₀, r, hr, rfl⟩ | ⟨v, d, hv, rfl⟩ | ⟨z₀, r, hr, rfl⟩)
    · exact isGeneralizedClosedDisk_closedBall hr
    · exact isGeneralizedClosedDisk_halfPlane hv d
    · exact isGeneralizedClosedDisk_exteriorDisk hr

/-- Every generalized closed disk on `OnePoint ℂ` is nonempty. -/
theorem IsGeneralizedClosedDisk.nonempty {B : Set (OnePoint ℂ)}
    (hB : IsGeneralizedClosedDisk B) : B.Nonempty := by
  rcases isGeneralizedClosedDisk_iff_cases.mp hB with
    ⟨z₀, r, hr, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact ⟨(z₀ : OnePoint ℂ), z₀, Metric.mem_closedBall_self hr.le, rfl⟩
  · exact ⟨OnePoint.infty, Or.inr rfl⟩
  · exact ⟨OnePoint.infty, Or.inr rfl⟩

/-- Every generalized closed disk on `OnePoint ℂ` is a proper subset (`B ≠ Set.univ`). -/
theorem IsGeneralizedClosedDisk.ne_univ {B : Set (OnePoint ℂ)}
    (hB : IsGeneralizedClosedDisk B) : B ≠ Set.univ := by
  rcases isGeneralizedClosedDisk_iff_cases.mp hB with
    ⟨z₀, r, _, rfl⟩ | ⟨v, d, hv, rfl⟩ | ⟨z₀, r, hr, rfl⟩
  · intro huniv
    have hmem : OnePoint.infty ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ r :=
      huniv ▸ Set.mem_univ _
    simp at hmem
  · intro huniv
    let t : ℝ := (|d| + 1) / ‖v‖ ^ 2
    let w : ℂ := t • v
    have hmem : (w : OnePoint ℂ) ∈
        (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | (conj v * z).re + d ≤ 0}) ∪ {OnePoint.infty} :=
      huniv ▸ Set.mem_univ _
    simp only [Set.mem_union, Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, OnePoint.coe_ne_infty, or_false] at hmem
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hre : (conj v * w).re = |d| + 1 := by
      dsimp only [w, t]
      rw [conj_mul_re]
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, zero_mul, sub_zero, add_zero]
      have hcoords := norm_sq_eq_coords v
      field_simp [hv_sq.ne']; linarith [hcoords]
    linarith [hmem, hre, neg_abs_le d]
  · intro huniv
    have hmem : (z₀ : OnePoint ℂ) ∈
        (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | r ≤ ‖w - z₀‖}) ∪ {OnePoint.infty} :=
      huniv ▸ Set.mem_univ _
    simp only [Set.mem_union, Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, OnePoint.coe_ne_infty, or_false, sub_self,
      norm_zero] at hmem
    linarith

/-- Generalized closed disks are preserved under extended complex inversion. -/
theorem IsGeneralizedClosedDisk.invSet {B : Set (OnePoint ℂ)}
    (hB : IsGeneralizedClosedDisk B) : IsGeneralizedClosedDisk (OnePoint.invSet B) := by
  obtain ⟨a, u, c, hdisc, rfl⟩ := hB
  refine ⟨c, conj u, a, ?_, invSet_quadRegion a u c⟩
  rw [Complex.norm_conj, mul_comm]; exact hdisc

/-- Generalized closed disks are preserved under nonzero real scaling. -/
theorem IsGeneralizedClosedDisk.smulRealSet {α : ℝ} (hα : α ≠ 0) {B : Set (OnePoint ℂ)}
    (hB : IsGeneralizedClosedDisk B) : IsGeneralizedClosedDisk (OnePoint.smulRealSet α B) := by
  obtain ⟨a, u, c, hdisc, rfl⟩ := hB
  refine ⟨a, α • u, α ^ 2 * c, ?_, smulRealSet_quadRegion hα a u c⟩
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith [sq_pos_of_ne_zero hα, hdisc]

/-- Generalized closed disks are preserved under complex translation. -/
theorem IsGeneralizedClosedDisk.addComplexSet (d : ℂ) {B : Set (OnePoint ℂ)}
    (hB : IsGeneralizedClosedDisk B) : IsGeneralizedClosedDisk (OnePoint.addComplexSet d B) := by
  obtain ⟨a, u, c, hdisc, rfl⟩ := hB
  refine ⟨a, u - a • d, a * ‖d‖ ^ 2 - 2 * (conj u * d).re + c, ?_,
    addComplexSet_quadRegion d a u c⟩
  have hdisc_eq : ‖u - a • d‖ ^ 2 - a * (a * ‖d‖ ^ 2 - 2 * (conj u * d).re + c) =
      ‖u‖ ^ 2 - a * c := by
    rw [norm_sq_eq_coords (u - a • d), norm_sq_eq_coords u, norm_sq_eq_coords d, conj_mul_re]
    simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
    ring
  linarith [hdisc, hdisc_eq]

end Papers.arxiv_1902_09788

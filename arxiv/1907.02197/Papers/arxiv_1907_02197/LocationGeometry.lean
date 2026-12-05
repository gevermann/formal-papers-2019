module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orikumhi Igbafe, Jeongwan Kang, Henk
   Wymeersch, Sunwoo Kim, "Location-aware Beam Alignment for mmWave Communications",
   arXiv:1907.02197 (v1), https://arxiv.org/abs/1907.02197. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Real.Sqrt

/-!
# Location Geometry, Disk Uncertainty Cone, and Appendix A Margin Discrepancy

This module formalizes the geometric location definitions of Section III.A and analyzes the
angular uncertainty boundary derivation of Appendix A in Igbafe, Kang, Wymeersch, and Kim,
"Location-aware Beam Alignment for mmWave Communications" (`arXiv:1907.02197v1`).

## Main declarations

- `Papers.arxiv_1907_02197.estDist`: Euclidean distance `‖l - obs‖` between observer `obs` and
  target node `l` in `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_1907_02197.estAngle`: estimated departure/arrival angle
  `π / 2 - arctan ((l 0 - obs 0) / (l 1 - obs 1))`.
- `Papers.arxiv_1907_02197.paperAngleMargin`: the angular margin
  `arctan ((d * sin φ + r) / (d * cos φ)) - φ` derived in Appendix A.
- `Papers.arxiv_1907_02197.trueAngleMargin`: exact tangent-cone half-angle `arcsin (r / d)` of
  a closed disk of radius `r` at distance `d`.
- `Papers.arxiv_1907_02197.abs_estAngle_sub_le_trueAngleMargin`: exact angular deviation bound
  for any target point inside `Metric.closedBall l_hat r`.
- `Papers.arxiv_1907_02197.paperAngleMargin_lt_trueAngleMargin`: strict underestimation proof
  showing `paperAngleMargin d r φ < trueAngleMargin d r` for all `0 < r < d` and
  `φ ∈ Set.Ico 0 (π / 2)`.
- `Papers.arxiv_1907_02197.exists_mem_closedBall_outside_paperAngleMargin`: explicit
  first-quadrant witness inside the open disk whose angle exceeds
  `estAngle 0 l_hat + paperAngleMargin ...`.

## Source correspondence

- `mainSingleColumn.tex` (`arXiv:1907.02197v1`), Section III.A & Appendix A:
  - Eqs. `(11)`–`(14)` (`S(r_m)`, `mainSingleColumn.tex:801-844`): represented via
    `Metric.closedBall l_hat r`.
  - Eqs. `(15)`–`(16)` (`eq:AOD`, `eq:AOA`, `mainSingleColumn.tex:894-906`): `estAngle`,
    `estAngle_eq_arctan_of_pos`.
  - Eqs. `(17)`–`(18)` (`eq:BSdistance`, `eq:UEdistance`, `mainSingleColumn.tex:912-916`):
    `estDist`, `estDist_eq_sqrt`.
  - Eqs. `(24)`–`(25)` (`transmitter subset`, `δ_m`, `mainSingleColumn.tex:998-1001`) and
    Appendix A `proof proposition 1` (Eqs. `(61)`–`(66)`, `eq:x and y`, `eq:phiang`,
    `eq:epsilon`, `mainSingleColumn.tex:1775-1802`, `FIG2up.eps.png`): `paperAngleMargin`,
    `paperAngleMargin_eq_estAngle_sub`.

## Formalization notes

Appendix A (Eqs. `(64)`–`(66)`, `eq:phiang`, `eq:epsilon`, `mainSingleColumn.tex:1788-1799`)
equates the upper tangent angle `γ_m` of the uncertainty disk `Metric.closedBall l_hat r` with the
angle to the vertically shifted point `(x_m, y_m + r_m)` rather than the tangent point on the
circle. Under standard Lean axioms, `paperAngleMargin_lt_trueAngleMargin` proves that this
expression is strictly smaller than the true tangent half-angle `arcsin (r_m / d_m)` for every
`0 < r_m < d_m` and `φ ∈ Set.Ico 0 (π / 2)`, and `exists_mem_closedBall_outside_paperAngleMargin`
exhibits a point in the open uncertainty disk outside the paper's angular interval.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_1907_02197

noncomputable section

/-- Estimated Euclidean distance between observer `obs` and target location `l`. -/
def estDist (obs l : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖l - obs‖

/-- Definitional formula for `estDist`. -/
lemma estDist_def (obs l : EuclideanSpace ℝ (Fin 2)) : estDist obs l = ‖l - obs‖ := by rfl

/-- Estimated distance is nonnegative. -/
theorem estDist_nonneg (obs l : EuclideanSpace ℝ (Fin 2)) : 0 ≤ estDist obs l := norm_nonneg _

/-- Estimated distance is symmetric in observer and target. -/
theorem estDist_symm (obs l : EuclideanSpace ℝ (Fin 2)) : estDist obs l = estDist l obs :=
  norm_sub_rev l obs

/-- Estimated distance from a point to itself is zero. -/
@[simp]
theorem estDist_self (l : EuclideanSpace ℝ (Fin 2)) : estDist l l = 0 := by simp [estDist_def]

/-- Estimated distance from the origin equals the Euclidean norm. -/
@[simp]
theorem estDist_zero_left (l : EuclideanSpace ℝ (Fin 2)) : estDist 0 l = ‖l‖ := by
  simp [estDist_def]

/-- Estimated distance is zero if and only if the target equals the observer. -/
theorem estDist_eq_zero_iff (obs l : EuclideanSpace ℝ (Fin 2)) :
    estDist obs l = 0 ↔ l = obs := by
  rw [estDist_def, norm_eq_zero, sub_eq_zero]

/-- Estimated distance is positive for distinct observer and target. -/
theorem estDist_pos_of_ne {obs l : EuclideanSpace ℝ (Fin 2)} (hne : l ≠ obs) :
    0 < estDist obs l :=
  norm_pos_iff.mpr (sub_ne_zero.mpr hne)

/-- Squared estimated distance expands as the sum of squared coordinate differences. -/
theorem estDist_sq (obs l : EuclideanSpace ℝ (Fin 2)) :
    estDist obs l ^ 2 = (l 0 - obs 0) ^ 2 + (l 1 - obs 1) ^ 2 := by
  rw [estDist_def, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Coordinate square-root formula for `estDist`. -/
theorem estDist_eq_sqrt (obs l : EuclideanSpace ℝ (Fin 2)) :
    estDist obs l = Real.sqrt ((obs 0 - l 0) ^ 2 + (obs 1 - l 1) ^ 2) := by
  have hsq : (obs 0 - l 0) ^ 2 + (obs 1 - l 1) ^ 2 = estDist obs l ^ 2 := by
    rw [estDist_sq]; ring
  rw [hsq, Real.sqrt_sq (estDist_nonneg obs l)]

/-- Membership in `Metric.closedBall l_hat r` is equivalent to `estDist l_hat l ≤ r`. -/
theorem mem_closedBall_iff_estDist (l_hat l : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    l ∈ Metric.closedBall l_hat r ↔ estDist l_hat l ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm, estDist_def]

/-- Additive error vectors of norm at most `r` place the true node inside `closedBall l_hat r`. -/
theorem mem_closedBall_of_eq_add {l l_hat e : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (h : l_hat = l + e) (he : ‖e‖ ≤ r) :
    l ∈ Metric.closedBall l_hat r := by
  rw [Metric.mem_closedBall, dist_eq_norm, h]
  simpa [sub_add_cancel_left, norm_neg] using he

/-- A closed disk around `l_hat` stays in the open right half-plane `obs 0 < l 0` when
`r < l_hat 0 - obs 0`. -/
theorem coord_zero_sub_pos_of_mem_closedBall {obs l l_hat : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hx : r < l_hat 0 - obs 0) (hball : l ∈ Metric.closedBall l_hat r) :
    obs 0 < l 0 := by
  have hnorm : |l 0 - l_hat 0| ≤ ‖l - l_hat‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (l - l_hat) 0
  have hdist : ‖l - l_hat‖ ≤ r := by
    simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hball)
  linarith [(abs_le.mp (hnorm.trans hdist)).1]

/-- A closed disk around `l_hat` stays in the open upper half-plane `obs 1 < l 1` when
`r < l_hat 1 - obs 1`. -/
theorem coord_one_sub_pos_of_mem_closedBall {obs l l_hat : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hy : r < l_hat 1 - obs 1) (hball : l ∈ Metric.closedBall l_hat r) :
    obs 1 < l 1 := by
  have hnorm : |l 1 - l_hat 1| ≤ ‖l - l_hat‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (l - l_hat) 1
  have hdist : ‖l - l_hat‖ ≤ r := by
    simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hball)
  linarith [(abs_le.mp (hnorm.trans hdist)).1]

/-- Coordinate difference `l_hat 0 - obs 0` is bounded above by `estDist obs l_hat`. -/
theorem coord_zero_sub_le_estDist (obs l : EuclideanSpace ℝ (Fin 2)) :
    l 0 - obs 0 ≤ estDist obs l := by
  have h : |l 0 - obs 0| ≤ estDist obs l := by
    rw [estDist_def]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (l - obs) 0
  exact (le_abs_self _).trans h

/-- Coordinate difference `l_hat 1 - obs 1` is bounded above by `estDist obs l_hat`. -/
theorem coord_one_sub_le_estDist (obs l : EuclideanSpace ℝ (Fin 2)) :
    l 1 - obs 1 ≤ estDist obs l := by
  have h : |l 1 - obs 1| ≤ estDist obs l := by
    rw [estDist_def]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (l - obs) 1
  exact (le_abs_self _).trans h

/-- Estimated departure/arrival angle `π / 2 - arctan ((l 0 - obs 0) / (l 1 - obs 1))`. -/
def estAngle (obs l : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.pi / 2 - Real.arctan ((l 0 - obs 0) / (l 1 - obs 1))

/-- Definitional formula for `estAngle`. -/
lemma estAngle_def (obs l : EuclideanSpace ℝ (Fin 2)) :
    estAngle obs l = Real.pi / 2 - Real.arctan ((l 0 - obs 0) / (l 1 - obs 1)) := by rfl

/-- `estAngle obs l` always lies in the open interval `(0, π)`. -/
theorem estAngle_mem_Ioo (obs l : EuclideanSpace ℝ (Fin 2)) :
    estAngle obs l ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨hlo, hhi⟩ := Real.arctan_mem_Ioo ((l 0 - obs 0) / (l 1 - obs 1))
  rw [estAngle_def]
  exact ⟨by linarith, by linarith⟩

/-- In the open first quadrant relative to `obs`, `estAngle obs l = arctan (Δy / Δx)`. -/
theorem estAngle_eq_arctan_of_pos {obs l : EuclideanSpace ℝ (Fin 2)}
    (hx : obs 0 < l 0) (hy : obs 1 < l 1) :
    estAngle obs l = Real.arctan ((l 1 - obs 1) / (l 0 - obs 0)) := by
  have hpos : 0 < (l 1 - obs 1) / (l 0 - obs 0) :=
    div_pos (sub_pos.mpr hy) (sub_pos.mpr hx)
  have hinv : (l 0 - obs 0) / (l 1 - obs 1) = ((l 1 - obs 1) / (l 0 - obs 0))⁻¹ :=
    (inv_div _ _).symm
  rw [estAngle_def, hinv, Real.arctan_inv_of_pos hpos]
  ring

/-- In the open first quadrant relative to `obs`, `estAngle obs l` lies in `(0, π / 2)`. -/
theorem estAngle_mem_Ioo_of_pos {obs l : EuclideanSpace ℝ (Fin 2)}
    (hx : obs 0 < l 0) (hy : obs 1 < l 1) :
    estAngle obs l ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [estAngle_eq_arctan_of_pos hx hy]
  have hpos : 0 < (l 1 - obs 1) / (l 0 - obs 0) :=
    div_pos (sub_pos.mpr hy) (sub_pos.mpr hx)
  exact ⟨Real.arctan_pos.mpr hpos, Real.arctan_lt_pi_div_two _⟩

private lemma sqrt_one_add_div_sq {a b : ℝ} (hb : 0 < b) :
    Real.sqrt (1 + (a / b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / b := by
  have h : 1 + (a / b) ^ 2 = (a ^ 2 + b ^ 2) / b ^ 2 := by
    field_simp [hb.ne']
    ring
  rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]

private lemma estDist_eq_sqrt_coords (obs l : EuclideanSpace ℝ (Fin 2)) :
    estDist obs l = Real.sqrt ((l 0 - obs 0) ^ 2 + (l 1 - obs 1) ^ 2) := by
  rw [← estDist_sq, Real.sqrt_sq (estDist_nonneg obs l)]

/-- Cosine of `estAngle` in the open upper half-plane relative to `obs`. -/
theorem cos_estAngle_of_pos {obs l : EuclideanSpace ℝ (Fin 2)} (hy : obs 1 < l 1) :
    Real.cos (estAngle obs l) = (l 0 - obs 0) / estDist obs l := by
  have hdy : 0 < l 1 - obs 1 := sub_pos.mpr hy
  rw [estAngle_def, Real.cos_pi_div_two_sub, Real.sin_arctan, sqrt_one_add_div_sq hdy,
    estDist_eq_sqrt_coords, div_div_div_cancel_right₀ hdy.ne']

/-- Sine of `estAngle` in the open upper half-plane relative to `obs`. -/
theorem sin_estAngle_of_pos {obs l : EuclideanSpace ℝ (Fin 2)} (hy : obs 1 < l 1) :
    Real.sin (estAngle obs l) = (l 1 - obs 1) / estDist obs l := by
  have hdy : 0 < l 1 - obs 1 := sub_pos.mpr hy
  rw [estAngle_def, Real.sin_pi_div_two_sub, Real.cos_arctan, sqrt_one_add_div_sq hdy,
    estDist_eq_sqrt_coords, one_div_div]

/-- Horizontal polar coordinate reconstruction `l 0 - obs 0 = d * cos φ` for `obs 1 < l 1`. -/
theorem sub_coord_zero_eq_estDist_mul_cos {obs l : EuclideanSpace ℝ (Fin 2)} (hy : obs 1 < l 1) :
    l 0 - obs 0 = estDist obs l * Real.cos (estAngle obs l) := by
  have hd : 0 < estDist obs l := by
    have hle := coord_one_sub_le_estDist obs l
    linarith [sub_pos.mpr hy]
  rw [cos_estAngle_of_pos hy, mul_div_cancel₀ _ hd.ne']

/-- Vertical polar coordinate reconstruction `l 1 - obs 1 = d * sin φ` for `obs 1 < l 1`. -/
theorem sub_coord_one_eq_estDist_mul_sin {obs l : EuclideanSpace ℝ (Fin 2)} (hy : obs 1 < l 1) :
    l 1 - obs 1 = estDist obs l * Real.sin (estAngle obs l) := by
  have hd : 0 < estDist obs l := by
    have hle := coord_one_sub_le_estDist obs l
    linarith [sub_pos.mpr hy]
  rw [sin_estAngle_of_pos hy, mul_div_cancel₀ _ hd.ne']

/-- Angular half-margin `arctan ((d * sin φ + r) / (d * cos φ)) - φ` used by the paper. -/
def paperAngleMargin (d r φ : ℝ) : ℝ :=
  Real.arctan ((d * Real.sin φ + r) / (d * Real.cos φ)) - φ

/-- Definitional formula for `paperAngleMargin`. -/
lemma paperAngleMargin_def (d r φ : ℝ) :
    paperAngleMargin d r φ = Real.arctan ((d * Real.sin φ + r) / (d * Real.cos φ)) - φ := by rfl

/-- True tangent-cone half-angle `arcsin (r / d)` of a disk of radius `r` at distance `d`. -/
def trueAngleMargin (d r : ℝ) : ℝ :=
  Real.arcsin (r / d)

/-- Definitional formula for `trueAngleMargin`. -/
lemma trueAngleMargin_def (d r : ℝ) :
    trueAngleMargin d r = Real.arcsin (r / d) := by rfl

/-- At zero radius, `trueAngleMargin` vanishes. -/
@[simp]
theorem trueAngleMargin_zero (d : ℝ) :
    trueAngleMargin d 0 = 0 := by
  simp [trueAngleMargin_def]

/-- `trueAngleMargin d r` is nonnegative when `0 < d` and `0 ≤ r`. -/
theorem trueAngleMargin_nonneg {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) :
    0 ≤ trueAngleMargin d r := by
  rw [trueAngleMargin_def, Real.arcsin_nonneg]
  exact div_nonneg hr hd.le

/-- `trueAngleMargin d r` is strictly positive when `0 < d` and `0 < r`. -/
theorem trueAngleMargin_pos {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    0 < trueAngleMargin d r := by
  rw [trueAngleMargin_def, Real.arcsin_pos]
  exact div_pos hr hd

/-- `trueAngleMargin d r` is strictly less than `π / 2` when `0 < d` and `r < d`. -/
theorem trueAngleMargin_lt_pi_div_two {d r : ℝ} (hd : 0 < d) (hrd : r < d) :
    trueAngleMargin d r < Real.pi / 2 := by
  rw [trueAngleMargin_def, Real.arcsin_lt_pi_div_two]
  exact (div_lt_one hd).mpr hrd

/-- `trueAngleMargin` is monotone in the radius `r` for `0 < d`. -/
theorem trueAngleMargin_mono_radius {d r₁ r₂ : ℝ} (hd : 0 < d) (hr : r₁ ≤ r₂) :
    trueAngleMargin d r₁ ≤ trueAngleMargin d r₂ := by
  rw [trueAngleMargin_def, trueAngleMargin_def]
  exact Real.arcsin_le_arcsin (div_le_div_of_nonneg_right hr hd.le)

/-- `paperAngleMargin` vanishes at `r = 0` for `0 < d` and `φ ∈ (-π / 2, π / 2)`. -/
theorem paperAngleMargin_zero_radius {d φ : ℝ} (hd : 0 < d)
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    paperAngleMargin d 0 φ = 0 := by
  rw [paperAngleMargin_def, add_zero]
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo hφ).ne'
  have htan : d * Real.sin φ / (d * Real.cos φ) = Real.tan φ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hd.ne', hcos]
  rw [htan, Real.arctan_tan hφ.1 hφ.2, sub_self]

/-- `paperAngleMargin` is monotone in the radius `r` for `0 < d` and `φ ∈ (-π / 2, π / 2)`. -/
theorem paperAngleMargin_mono_radius {d r₁ r₂ φ : ℝ} (hd : 0 < d)
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hr : r₁ ≤ r₂) :
    paperAngleMargin d r₁ φ ≤ paperAngleMargin d r₂ φ := by
  rw [paperAngleMargin_def, paperAngleMargin_def]
  have hden : 0 < d * Real.cos φ := mul_pos hd (Real.cos_pos_of_mem_Ioo hφ)
  have hdiv : (d * Real.sin φ + r₁) / (d * Real.cos φ) ≤
      (d * Real.sin φ + r₂) / (d * Real.cos φ) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  linarith [Real.arctan_le_arctan_iff.mpr hdiv]

/-- `paperAngleMargin` is nonnegative for `0 < d`, `0 ≤ r`, and `φ ∈ (-π / 2, π / 2)`. -/
theorem paperAngleMargin_nonneg {d r φ : ℝ} (hd : 0 < d) (hr : 0 ≤ r)
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 ≤ paperAngleMargin d r φ := by
  calc
    0 = paperAngleMargin d 0 φ := (paperAngleMargin_zero_radius hd hφ).symm
    _ ≤ paperAngleMargin d r φ := paperAngleMargin_mono_radius hd hφ hr

/-- `paperAngleMargin` equals the angular shift obtained by adding `r` only to the vertical
coordinate `l_hat 1`. -/
theorem paperAngleMargin_eq_estAngle_sub {obs l_hat l_top : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hx : obs 0 < l_hat 0) (hy : obs 1 < l_hat 1)
    (hl0 : l_top 0 = l_hat 0) (hl1 : l_top 1 = l_hat 1 + r) (hr : 0 ≤ r) :
    paperAngleMargin (estDist obs l_hat) r (estAngle obs l_hat) =
      estAngle obs l_top - estAngle obs l_hat := by
  have hx_top : obs 0 < l_top 0 := by linarith
  have hy_top : obs 1 < l_top 1 := by linarith
  rw [paperAngleMargin_def, ← sub_coord_zero_eq_estDist_mul_cos hy,
    ← sub_coord_one_eq_estDist_mul_sin hy, estAngle_eq_arctan_of_pos hx_top hy_top,
    estAngle_eq_arctan_of_pos hx hy, hl0, hl1]
  ring_nf

private lemma cos_trueAngleMargin_le_inner_div {u v : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < ‖u‖) (hvu : ‖v - u‖ ≤ r) :
    0 < ‖v‖ ∧
      Real.cos (trueAngleMargin ‖u‖ r) ≤ ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := by
  have hu : 0 < ‖u‖ := hr0.trans_lt hr
  have hv_le : ‖u‖ - r ≤ ‖v‖ := by
    have htri : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by simpa using norm_add_le v (u - v)
    have hrev : ‖u - v‖ = ‖v - u‖ := norm_sub_rev u v
    linarith
  have hv : 0 < ‖v‖ := by linarith
  have hsq_sub : ‖v - u‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (v - u)]
  have hnorm_sq : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖u‖ ^ 2 := by
    simpa [real_inner_comm] using norm_sub_sq_real v u
  have hdiff_pos : 0 < ‖u‖ ^ 2 - r ^ 2 := by nlinarith
  have hrad : (Real.sqrt (‖u‖ ^ 2 - r ^ 2)) ^ 2 = ‖u‖ ^ 2 - r ^ 2 :=
    Real.sq_sqrt hdiff_pos.le
  have hamgm : 2 * ‖v‖ * Real.sqrt (‖u‖ ^ 2 - r ^ 2) ≤ ‖v‖ ^ 2 + (‖u‖ ^ 2 - r ^ 2) := by
    nlinarith [sq_nonneg (‖v‖ - Real.sqrt (‖u‖ ^ 2 - r ^ 2))]
  have hinner_ge : ‖v‖ * Real.sqrt (‖u‖ ^ 2 - r ^ 2) ≤ ⟪u, v⟫_ℝ := by linarith
  have hcos : Real.cos (trueAngleMargin ‖u‖ r) = Real.sqrt (‖u‖ ^ 2 - r ^ 2) / ‖u‖ := by
    rw [trueAngleMargin_def, Real.cos_arcsin]
    have hrew : 1 - (r / ‖u‖) ^ 2 = (‖u‖ ^ 2 - r ^ 2) / ‖u‖ ^ 2 := by
      field_simp [hu.ne']
    rw [hrew, Real.sqrt_div hdiff_pos.le, Real.sqrt_sq hu.le]
  refine ⟨hv, ?_⟩
  rw [hcos, div_le_div_iff₀ hu (mul_pos hu hv)]
  calc
    Real.sqrt (‖u‖ ^ 2 - r ^ 2) * (‖u‖ * ‖v‖) =
        (‖v‖ * Real.sqrt (‖u‖ ^ 2 - r ^ 2)) * ‖u‖ := by ring
    _ ≤ ⟪u, v⟫_ℝ * ‖u‖ := mul_le_mul_of_nonneg_right hinner_ge hu.le

private lemma inner_euclidean_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma cos_trueAngleMargin_le_estDist_inner_div
    {obs l l_hat : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < estDist obs l_hat) (hball : l ∈ Metric.closedBall l_hat r) :
    Real.cos (trueAngleMargin (estDist obs l_hat) r) ≤
      ⟪l_hat - obs, l - obs⟫_ℝ / (estDist obs l_hat * estDist obs l) := by
  have hvu : ‖(l - obs) - (l_hat - obs)‖ ≤ r := by
    simpa [sub_sub_sub_cancel_right, dist_eq_norm] using Metric.mem_closedBall.mp hball
  simpa [estDist_def] using
    (cos_trueAngleMargin_le_inner_div (u := l_hat - obs) (v := l - obs)
      hr0 (by simpa [estDist_def] using hr) (by simpa [estDist_def] using hvu)).2

private lemma abs_le_trueAngleMargin_of_cos_eq {obs l l_hat : EuclideanSpace ℝ (Fin 2)}
    {r θ₁ θ₂ : ℝ} (hr0 : 0 ≤ r) (hr : r < estDist obs l_hat)
    (hball : l ∈ Metric.closedBall l_hat r) (hdiff : |θ₁ - θ₂| ≤ Real.pi)
    (hcos : Real.cos |θ₁ - θ₂| =
      ⟪l_hat - obs, l - obs⟫_ℝ / (estDist obs l_hat * estDist obs l)) :
    |θ₁ - θ₂| ≤ trueAngleMargin (estDist obs l_hat) r := by
  have hd_hat : 0 < estDist obs l_hat := hr0.trans_lt hr
  have hmem_δ : trueAngleMargin (estDist obs l_hat) r ∈ Set.Icc 0 Real.pi :=
    ⟨trueAngleMargin_nonneg hd_hat hr0,
      (trueAngleMargin_lt_pi_div_two hd_hat hr).le.trans (by linarith [Real.pi_pos])⟩
  have hcos_le :
      Real.cos (trueAngleMargin (estDist obs l_hat) r) ≤ Real.cos |θ₁ - θ₂| := by
    rw [hcos]
    exact cos_trueAngleMargin_le_estDist_inner_div hr0 hr hball
  calc
    |θ₁ - θ₂| = Real.arccos (Real.cos |θ₁ - θ₂|) :=
      (Real.arccos_cos (abs_nonneg _) hdiff).symm
    _ ≤ Real.arccos (Real.cos (trueAngleMargin (estDist obs l_hat) r)) :=
      Real.arccos_le_arccos hcos_le
    _ = trueAngleMargin (estDist obs l_hat) r := Real.arccos_cos hmem_δ.1 hmem_δ.2

/-- True disk tangent-cone theorem: for any point `l ∈ Metric.closedBall l_hat r` in the open
upper half-plane relative to `obs`, the angle `estAngle obs l` differs from `estAngle obs l_hat`
by at most `trueAngleMargin (estDist obs l_hat) r = arcsin (r / ‖l_hat - obs‖)`. -/
theorem abs_estAngle_sub_le_trueAngleMargin {obs l l_hat : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hy_hat : obs 1 < l_hat 1) (hy : obs 1 < l 1)
    (hr0 : 0 ≤ r) (hr : r < estDist obs l_hat)
    (hball : l ∈ Metric.closedBall l_hat r) :
    |estAngle obs l - estAngle obs l_hat| ≤ trueAngleMargin (estDist obs l_hat) r := by
  refine abs_le_trueAngleMargin_of_cos_eq hr0 hr hball ?_ ?_
  · obtain ⟨h1a, h1b⟩ := estAngle_mem_Ioo obs l
    obtain ⟨h2a, h2b⟩ := estAngle_mem_Ioo obs l_hat
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Real.cos_abs, Real.cos_sub, cos_estAngle_of_pos hy, cos_estAngle_of_pos hy_hat,
      sin_estAngle_of_pos hy, sin_estAngle_of_pos hy_hat, inner_euclidean_fin2]
    simp only [PiLp.sub_apply]
    ring

/-- Variant of `abs_estAngle_sub_le_trueAngleMargin` deducing `obs 1 < l 1` and
`r < estDist obs l_hat` from `r < l_hat 1 - obs 1`. -/
theorem abs_estAngle_sub_le_trueAngleMargin_of_lt {obs l l_hat : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hy_hat : obs 1 < l_hat 1) (hr0 : 0 ≤ r) (hry : r < l_hat 1 - obs 1)
    (hball : l ∈ Metric.closedBall l_hat r) :
    |estAngle obs l - estAngle obs l_hat| ≤ trueAngleMargin (estDist obs l_hat) r := by
  have hy : obs 1 < l 1 := coord_one_sub_pos_of_mem_closedBall hry hball
  have hr : r < estDist obs l_hat := hry.trans_le (coord_one_sub_le_estDist obs l_hat)
  exact abs_estAngle_sub_le_trueAngleMargin hy_hat hy hr0 hr hball

private lemma cos_arctan_div_eq {dx dy : ℝ} (hdx : 0 < dx) :
    Real.cos (Real.arctan (dy / dx)) = dx / Real.sqrt (dx ^ 2 + dy ^ 2) := by
  have h : 1 + (dy / dx) ^ 2 = (dx ^ 2 + dy ^ 2) / dx ^ 2 := by
    field_simp [hdx.ne']
  rw [Real.cos_arctan, h, Real.sqrt_div (by positivity), Real.sqrt_sq hdx.le, one_div_div]

private lemma sin_arctan_div_eq {dx dy : ℝ} (hdx : 0 < dx) :
    Real.sin (Real.arctan (dy / dx)) = dy / Real.sqrt (dx ^ 2 + dy ^ 2) := by
  have h : 1 + (dy / dx) ^ 2 = (dx ^ 2 + dy ^ 2) / dx ^ 2 := by
    field_simp [hdx.ne']
  rw [Real.sin_arctan, h, Real.sqrt_div (by positivity), Real.sqrt_sq hdx.le,
    div_div_div_cancel_right₀ hdx.ne']

/-- Right-half-plane `arctan` disk-cone bound for `obs 0 < l_hat 0` and `obs 0 < l 0`. -/
theorem abs_arctan_sub_le_trueAngleMargin {obs l l_hat : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hx_hat : obs 0 < l_hat 0) (hx : obs 0 < l 0)
    (hr0 : 0 ≤ r) (hr : r < estDist obs l_hat)
    (hball : l ∈ Metric.closedBall l_hat r) :
    |Real.arctan ((l 1 - obs 1) / (l 0 - obs 0)) -
        Real.arctan ((l_hat 1 - obs 1) / (l_hat 0 - obs 0))| ≤
      trueAngleMargin (estDist obs l_hat) r := by
  have hdx_hat : 0 < l_hat 0 - obs 0 := sub_pos.mpr hx_hat
  have hdx : 0 < l 0 - obs 0 := sub_pos.mpr hx
  refine abs_le_trueAngleMargin_of_cos_eq hr0 hr hball ?_ ?_
  · obtain ⟨h1a, h1b⟩ := Real.arctan_mem_Ioo ((l 1 - obs 1) / (l 0 - obs 0))
    obtain ⟨h2a, h2b⟩ := Real.arctan_mem_Ioo ((l_hat 1 - obs 1) / (l_hat 0 - obs 0))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Real.cos_abs, Real.cos_sub, cos_arctan_div_eq hdx, cos_arctan_div_eq hdx_hat,
      sin_arctan_div_eq hdx, sin_arctan_div_eq hdx_hat,
      ← estDist_eq_sqrt_coords obs l, ← estDist_eq_sqrt_coords obs l_hat, inner_euclidean_fin2]
    simp only [PiLp.sub_apply]
    ring

/-- Coordinate-free angular bound: for any `l ∈ Metric.closedBall l_hat r` with `0 ≤ r < d`,
the arccosine of the normalized inner product is at most
`trueAngleMargin (estDist obs l_hat) r`. -/
theorem arccos_inner_div_le_trueAngleMargin {obs l l_hat : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < estDist obs l_hat) (hball : l ∈ Metric.closedBall l_hat r) :
    Real.arccos (⟪l_hat - obs, l - obs⟫_ℝ / (estDist obs l_hat * estDist obs l)) ≤
      trueAngleMargin (estDist obs l_hat) r := by
  have hd_hat : 0 < estDist obs l_hat := hr0.trans_lt hr
  have hmem_δ : trueAngleMargin (estDist obs l_hat) r ∈ Set.Icc 0 Real.pi :=
    ⟨trueAngleMargin_nonneg hd_hat hr0,
      (trueAngleMargin_lt_pi_div_two hd_hat hr).le.trans (by linarith [Real.pi_pos])⟩
  calc
    Real.arccos (⟪l_hat - obs, l - obs⟫_ℝ / (estDist obs l_hat * estDist obs l))
        ≤ Real.arccos (Real.cos (trueAngleMargin (estDist obs l_hat) r)) :=
      Real.arccos_le_arccos (cos_trueAngleMargin_le_estDist_inner_div hr0 hr hball)
    _ = trueAngleMargin (estDist obs l_hat) r := Real.arccos_cos hmem_δ.1 hmem_δ.2

/-- Strict underestimation theorem: for all `0 < r < d` and `φ ∈ [0, π / 2)`, the paper's
margin `paperAngleMargin d r φ` is strictly smaller than the true tangent-cone half-angle
`trueAngleMargin d r`. -/
theorem paperAngleMargin_lt_trueAngleMargin {d r φ : ℝ}
    (hr : 0 < r) (hrd : r < d) (hφ : φ ∈ Set.Ico 0 (Real.pi / 2)) :
    paperAngleMargin d r φ < trueAngleMargin d r := by
  rw [paperAngleMargin_def, trueAngleMargin_def, sub_lt_iff_lt_add']
  rcases le_or_gt (Real.pi / 2) (φ + Real.arcsin (r / d)) with hpi | hlt
  · exact (Real.arctan_lt_pi_div_two _).trans_le hpi
  · have hd : 0 < d := hr.trans hrd
    have hδ_pos : 0 < Real.arcsin (r / d) := Real.arcsin_pos.mpr (div_pos hr hd)
    have hα_lo : -(Real.pi / 2) < φ + Real.arcsin (r / d) := by linarith [hφ.1, Real.pi_pos]
    rw [← Real.arctan_tan hα_lo hlt, Real.arctan_lt_arctan_iff, Real.tan_eq_sin_div_cos]
    have hcos_φ : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hcos_α : 0 < Real.cos (φ + Real.arcsin (r / d)) := Real.cos_pos_of_mem_Ioo ⟨hα_lo, hlt⟩
    rw [div_lt_div_iff₀ (mul_pos hd hcos_φ) hcos_α]
    have hsin_δ : Real.sin (Real.arcsin (r / d)) = r / d :=
      Real.sin_arcsin (by linarith [div_pos hr hd]) ((div_le_one hd).mpr hrd.le)
    have hcos_δ : Real.cos (Real.arcsin (r / d)) = Real.sqrt (1 - (r / d) ^ 2) :=
      Real.cos_arcsin _
    set c : ℝ := Real.sqrt (1 - (r / d) ^ 2)
    have hc_lt : c < 1 := by
      have hsq_pos : 0 < (r / d) ^ 2 := sq_pos_of_pos (div_pos hr hd)
      have hrad_nn : 0 ≤ 1 - (r / d) ^ 2 := by
        nlinarith [div_pos hr hd, (div_le_one hd).mpr hrd.le]
      simpa [c] using Real.sqrt_lt_sqrt hrad_nn (by linarith : 1 - (r / d) ^ 2 < 1)
    have hprod_lt : Real.cos φ * c < 1 := by
      have h1 : 0 ≤ c := Real.sqrt_nonneg _
      have h2 : 0 ≤ Real.cos φ := hcos_φ.le
      have h3 : Real.cos φ ≤ 1 := Real.cos_le_one φ
      nlinarith
    have hsin_φ_nonneg : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.le.trans (by linarith [Real.pi_pos]))
    have hdiff_id :
        d * Real.cos φ * Real.sin (φ + Real.arcsin (r / d)) -
            (d * Real.sin φ + r) * Real.cos (φ + Real.arcsin (r / d)) =
          r * (1 - Real.cos φ * c) + r ^ 2 / d * Real.sin φ := by
      rw [Real.sin_add, Real.cos_add, hsin_δ, hcos_δ]
      calc
        d * Real.cos φ * (Real.sin φ * c + Real.cos φ * (r / d)) -
            (d * Real.sin φ + r) * (Real.cos φ * c - Real.sin φ * (r / d))
            = d * (r / d) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
                r * (r / d) * Real.sin φ - r * Real.cos φ * c := by ring
        _ = r * 1 + r ^ 2 / d * Real.sin φ - r * Real.cos φ * c := by
              rw [mul_div_cancel₀ r hd.ne', Real.cos_sq_add_sin_sq]; ring
        _ = r * (1 - Real.cos φ * c) + r ^ 2 / d * Real.sin φ := by ring
    have h1 : 0 < r * (1 - Real.cos φ * c) := mul_pos hr (sub_pos.mpr hprod_lt)
    have h2 : 0 ≤ r ^ 2 / d * Real.sin φ := by positivity
    linarith

/-- Concrete witness inside the open first-quadrant uncertainty disk whose angle strictly exceeds
the upper boundary of the paper's angular interval. -/
theorem exists_mem_closedBall_outside_paperAngleMargin :
    ∃ (l l_hat : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      0 < l_hat 0 ∧ 0 < l_hat 1 ∧ 0 < l 0 ∧ 0 < l 1 ∧
      0 < r ∧ r < estDist 0 l_hat ∧ dist l l_hat < r ∧
      l ∈ Metric.closedBall l_hat r ∧
      estAngle 0 l_hat + paperAngleMargin (estDist 0 l_hat) r (estAngle 0 l_hat) <
        estAngle 0 l := by
  let l_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  let l : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6 / 5, 11 / 2]
  let r : ℝ := 5 / 2
  have hl_hat0 : (0 : ℝ) < l_hat 0 := by norm_num [l_hat]
  have hl_hat1 : (0 : ℝ) < l_hat 1 := by norm_num [l_hat]
  have hl0 : (0 : ℝ) < l 0 := by norm_num [l]
  have hl1 : (0 : ℝ) < l 1 := by norm_num [l]
  have hd : estDist 0 l_hat = 5 := by
    rw [estDist_eq_sqrt]
    have h : ((0 : EuclideanSpace ℝ (Fin 2)) 0 - l_hat 0) ^ 2 +
        ((0 : EuclideanSpace ℝ (Fin 2)) 1 - l_hat 1) ^ 2 = (25 : ℝ) := by
      simp [l_hat]; norm_num
    rw [h, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr0 : 0 < r := by norm_num [r]
  have hrd : r < estDist 0 l_hat := by rw [hd]; norm_num [r]
  have hdist_sq : dist l l_hat ^ 2 < r ^ 2 := by
    rw [dist_eq_norm, ← estDist_def, estDist_sq]; norm_num [l, l_hat, r]
  have hdist_lt : dist l l_hat < r := by nlinarith [dist_nonneg (x := l) (y := l_hat)]
  have hl_hat1' : (0 : EuclideanSpace ℝ (Fin 2)) 1 < l_hat 1 := by simpa using hl_hat1
  have hl_hat_sub0 : estDist 0 l_hat * Real.cos (estAngle 0 l_hat) = 3 := by
    simpa [l_hat] using (sub_coord_zero_eq_estDist_mul_cos (obs := 0) hl_hat1').symm
  have hl_hat_sub1 : estDist 0 l_hat * Real.sin (estAngle 0 l_hat) = 4 := by
    simpa [l_hat] using (sub_coord_one_eq_estDist_mul_sin (obs := 0) hl_hat1').symm
  have hpaper :
      estAngle 0 l_hat + paperAngleMargin (estDist 0 l_hat) r (estAngle 0 l_hat) =
        Real.arctan (13 / 6) := by
    rw [paperAngleMargin_def, hl_hat_sub0, hl_hat_sub1]
    rw [show (4 + r) / 3 = (13 / 6 : ℝ) by norm_num [r]]
    ring
  have htrue : estAngle 0 l = Real.arctan (55 / 12) := by
    rw [estAngle_eq_arctan_of_pos (by simpa using hl0) (by simpa using hl1)]
    congr 1; simp [l]; norm_num
  refine ⟨l, l_hat, r, hl_hat0, hl_hat1, hl0, hl1, hr0, hrd, hdist_lt,
    Metric.mem_closedBall.mpr hdist_lt.le, ?_⟩
  rw [hpaper, htrue]
  exact Real.arctan_lt_arctan_iff.mpr (by norm_num)

end

end Papers.arxiv_1907_02197

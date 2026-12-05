module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Talaeizadeh, Duarte Antunes, Hossein Nejat Pishkenari, and Aria Alasty, "Optimal-time
Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States", arXiv:1909.09069
(v1), https://arxiv.org/abs/1909.09069v1. Original paper copyright (c) 2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
models, definitions, theorems, and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_1909_09069.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Vortex Ring State, Momentum Theory, and Simplified Velocity Constraint Models

This module formalizes Sections II and III of Talaeizadeh, Antunes, Nejat Pishkenari, and Alasty,
*Optimal-time Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States*
(`arXiv:1909.09069v1`):

- Momentum-theory hover induced velocity `v_h` (`\label{eq:InducedVelHover}`) and the
  Glauert/Peters induced velocity equation `v_i √(v_H² + (v_i + v_z)²) = v_h²`
  (`\label{eq:InducedVel}`), including universal existence via the intermediate value theorem,
  uniqueness for `v_z ≥ 0`, and non-uniqueness (`2` additional windmill-brake roots) when
  `v_z < -2 v_h`.
- Asymmetric Onera tip-vortex velocity criterion (`\label{eq:OneraCriteria}`,
  `\label{eq:OneraCriteria2}`, `\label{eq:OneraEq}`, `\label{eq:OneraEqk1}`, `\label{eq:epsilon}`),
  necessary component bounds, TWS-in-VRS inclusion, and exit from the critical region at high
  horizontal speed.
- Experimental `10%` thrust-fluctuation criterion and the simplified VRS/WBS velocity constraint
  (`\label{eq:Constraint}`), including normalization scaling invariance, impossibility of pure
  vertical upright descent, non-convexity of the safe region as the union of two convex cones, and
  documentation of the `∀ v_z ≤ 0` sign-convention discrepancy in Definition 1.

## Main declarations

* `Papers.arxiv_1909_09069.hoverInducedVelocity`,
  `Papers.arxiv_1909_09069.hoverInducedVelocity_pos`,
  `Papers.arxiv_1909_09069.mambo_hoverInducedVelocity_gt_four`: hover induced velocity and
  numerical check for the Parrot Mambo parameters.
* `Papers.arxiv_1909_09069.IsMomentumInducedVelocity`,
  `Papers.arxiv_1909_09069.exists_isMomentumInducedVelocity`,
  `Papers.arxiv_1909_09069.eq_of_isMomentumInducedVelocity_nonneg_vz`,
  `Papers.arxiv_1909_09069.isMomentumInducedVelocity_vertical_windmill_two_roots`: momentum-theory
  induced velocity existence, climb uniqueness, and windmill-brake multiplicity.
* `Papers.arxiv_1909_09069.asymmetricTipVortexVec`, `Papers.arxiv_1909_09069.oneraTipVortexSpeed`,
  `Papers.arxiv_1909_09069.InOneraCriticalRegion`, `Papers.arxiv_1909_09069.InOneraVRS`,
  `Papers.arxiv_1909_09069.InOneraTWS`, `Papers.arxiv_1909_09069.inOneraTWS_imp_inOneraVRS`,
  `Papers.arxiv_1909_09069.inOneraCriticalRegion_necessary_bounds`: Onera tip-vortex criterion and
  bounds.
* `Papers.arxiv_1909_09069.IsHighThrustFluctuation`, `Papers.arxiv_1909_09069.IsBodyFrameVRSSafe`,
  `Papers.arxiv_1909_09069.paperLiteralDef1Constraint`,
  `Papers.arxiv_1909_09069.paperLiteralDef1Constraint_always_true`,
  `Papers.arxiv_1909_09069.not_isBodyFrameVRSSafe_pure_vertical_descent`,
  `Papers.arxiv_1909_09069.not_convex_isBodyFrameVRSSafe`: experimental fluctuation criterion and
  body-frame simplified VRS constraint.

## Source correspondence

* Section II-1 (`\label{subsec:VRS}`), Eqs. `\label{eq:OneraCriteria}`, `\label{eq:OneraCriteria2}`,
  `\label{eq:OneraEq}`, `\label{eq:OneraEqk1}`, `\label{eq:InducedVel}`,
  `\label{eq:InducedVelHover}`, `\label{eq:epsilon}`: `hoverInducedVelocity`,
  `IsMomentumInducedVelocity`, `asymmetricTipVortexVec`, `oneraTipVortexSpeed`,
  `InOneraCriticalRegion`, `InOneraVRS`, `InOneraTWS`.
* Section III (`\label{sec:Identification}`), `10%` fluctuation threshold (line 216) and
  Definition 1 (`\label{eq:Constraint}`, lines 254–262), Remark 2 (lines 270–272):
  `IsHighThrustFluctuation`, `IsBodyFrameVRSSafe`, `paperLiteralDef1Constraint`,
  `isBodyFrameVRSSafe_smul`.
* Section V (`\label{sec:Experiments}`), Mambo induced velocity check (line 804):
  `mambo_hoverInducedVelocity_gt_four`.
-/

@[expose] public section

namespace Papers.arxiv_1909_09069

noncomputable section

/-! ### Hover induced velocity and momentum theory -/

/-- Momentum-theory induced velocity at hover `v_h = √(T_Hover / (2 ρ A))`. -/
def hoverInducedVelocity (p : QuadcopterParams) : ℝ :=
  √(p.hoverThrust / (2 * p.airDensity * p.diskArea))

theorem hoverInducedVelocity_def (p : QuadcopterParams) :
    hoverInducedVelocity p = √(p.hoverThrust / (2 * p.airDensity * p.diskArea)) := rfl

/-- Strict positivity of `hoverInducedVelocity p` for physical quadcopter parameters. -/
theorem hoverInducedVelocity_pos {p : QuadcopterParams} (hp : p.IsPhysical) :
    0 < hoverInducedVelocity p := by
  rw [hoverInducedVelocity_def]
  exact Real.sqrt_pos.mpr (div_pos (QuadcopterParams.hoverThrust_pos hp)
    (mul_pos (mul_pos (by norm_num) (QuadcopterParams.airDensity_pos hp))
      (QuadcopterParams.diskArea_pos hp)))

/-- Squared hover induced velocity identity `v_h² = T_Hover / (2 ρ A)` for physical parameters. -/
theorem hoverInducedVelocity_sq {p : QuadcopterParams} (hp : p.IsPhysical) :
    hoverInducedVelocity p ^ 2 = p.hoverThrust / (2 * p.airDensity * p.diskArea) := by
  rw [hoverInducedVelocity_def]
  exact Real.sq_sqrt (div_nonneg (QuadcopterParams.hoverThrust_pos hp).le
    (mul_pos (mul_pos (by norm_num) (QuadcopterParams.airDensity_pos hp))
      (QuadcopterParams.diskArea_pos hp)).le)

/-- Larger hover thrust yields larger hover induced velocity when density and disk area match. -/
theorem hoverInducedVelocity_mono_hoverThrust {p q : QuadcopterParams}
    (hq : q.IsPhysical) (hρ : p.airDensity = q.airDensity)
    (hA : p.diskArea = q.diskArea) (hT : p.hoverThrust ≤ q.hoverThrust) :
    hoverInducedVelocity p ≤ hoverInducedVelocity q := by
  rw [hoverInducedVelocity_def, hoverInducedVelocity_def, hρ, hA]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hT
    (mul_pos (mul_pos (by norm_num) (QuadcopterParams.airDensity_pos hq))
      (QuadcopterParams.diskArea_pos hq)).le)

/-- Larger rotor disk area yields smaller hover induced velocity when thrust and density match. -/
theorem hoverInducedVelocity_anti_diskArea {p q : QuadcopterParams}
    (hp : p.IsPhysical) (hq : q.IsPhysical) (hT : p.hoverThrust = q.hoverThrust)
    (hρ : p.airDensity = q.airDensity) (hA : p.diskArea ≤ q.diskArea) :
    hoverInducedVelocity q ≤ hoverInducedVelocity p := by
  rw [hoverInducedVelocity_def, hoverInducedVelocity_def, hT, hρ]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
    (QuadcopterParams.hoverThrust_pos hq).le ?_ ?_)
  · exact mul_pos (mul_pos (by norm_num) (QuadcopterParams.airDensity_pos hq))
      (QuadcopterParams.diskArea_pos hp)
  · exact mul_le_mul_of_nonneg_left hA
      (mul_pos (by norm_num) (QuadcopterParams.airDensity_pos hq)).le

/-- Lower bound `8 < hoverInducedVelocity section2RotorParams` for the Section II rotor parameters
(`T_Hover = 0.5 kgf`, `ρ = 1.2 kg/m³`, disk diameter `0.2 m`, giving `v_h ≈ 8.06 m/s`). -/
theorem section2_hoverInducedVelocity_gt_eight :
    8 < hoverInducedVelocity section2RotorParams := by
  have hp := isPhysical_section2RotorParams
  have hsq : (8 : ℝ) ^ 2 < hoverInducedVelocity section2RotorParams ^ 2 := by
    rw [hoverInducedVelocity_sq hp, section2RotorParams_def, standardGravity_def]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hden_pos : 0 < 2 * (1.2 : ℝ) * (Real.pi * 0.1 ^ 2) := by positivity
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  nlinarith [hoverInducedVelocity_pos hp]

/-- Lower bound `4 < hoverInducedVelocity mamboQuadcopterParams` (`≈ 4.40 m/s`) under the
momentum-theory hover equation (`\label{eq:InducedVelHover}`) for the Parrot Mambo (`63 g`, disk
diameter `6.5 cm`), refuting the value `1.54 m/s` stated in Section V. -/
theorem mambo_hoverInducedVelocity_gt_four :
    4 < hoverInducedVelocity mamboQuadcopterParams := by
  have hp := isPhysical_mamboQuadcopterParams
  have hsq : (4 : ℝ) ^ 2 < hoverInducedVelocity mamboQuadcopterParams ^ 2 := by
    rw [hoverInducedVelocity_sq hp, mamboQuadcopterParams_def, standardGravity_def,
      standardAirDensity_def]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hden_pos : 0 < 2 * (1.2 : ℝ) * (Real.pi * 0.0325 ^ 2) := by positivity
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  nlinarith [hoverInducedVelocity_pos hp]

/-- Induced-velocity momentum-theory relation `v_i √(v_H² + (v_i + v_z)²) = v_h²` with
`0 ≤ v_i`. -/
def IsMomentumInducedVelocity (vH vz vi vh : ℝ) : Prop :=
  0 ≤ vi ∧ vi * √(vH ^ 2 + (vi + vz) ^ 2) = vh ^ 2

theorem isMomentumInducedVelocity_def (vH vz vi vh : ℝ) :
    IsMomentumInducedVelocity vH vz vi vh =
      (0 ≤ vi ∧ vi * √(vH ^ 2 + (vi + vz) ^ 2) = vh ^ 2) := rfl

@[simp, grind =]
theorem isMomentumInducedVelocity_iff (vH vz vi vh : ℝ) :
    IsMomentumInducedVelocity vH vz vi vh ↔
      0 ≤ vi ∧ vi * √(vH ^ 2 + (vi + vz) ^ 2) = vh ^ 2 := Iff.rfl

/-- Any induced velocity satisfying momentum theory for `vh > 0` is strictly positive. -/
theorem isMomentumInducedVelocity_pos_of_vh_pos {vH vz vi vh : ℝ} (hvh : 0 < vh)
    (h : IsMomentumInducedVelocity vH vz vi vh) : 0 < vi := by
  rw [isMomentumInducedVelocity_iff] at h
  rcases eq_or_lt_of_le h.1 with rfl | hpos
  · exfalso
    have heq := h.2
    rw [zero_mul] at heq
    have : (0 : ℝ) < vh ^ 2 := sq_pos_of_pos hvh
    linarith
  · exact hpos

/-- At hover (`v_H = 0, v_z = 0`), the unique momentum-theory induced velocity equals `v_h`. -/
theorem isMomentumInducedVelocity_hover_iff {vi vh : ℝ} (hvh : 0 ≤ vh) :
    IsMomentumInducedVelocity 0 0 vi vh ↔ vi = vh := by
  rw [isMomentumInducedVelocity_iff]
  constructor
  · rintro ⟨hvi, heq⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero,
      Real.sqrt_sq hvi] at heq
    nlinarith
  · rintro rfl
    refine ⟨hvh, ?_⟩
    rw [zero_pow (by norm_num), zero_add, add_zero, Real.sqrt_sq hvh, sq]

private lemma momentumMap_strictMonoOn_nonneg {vH vz : ℝ} (hvz : 0 ≤ vz) :
    StrictMonoOn (fun x : ℝ ↦ x * √(vH ^ 2 + (x + vz) ^ 2)) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have hrad_x : 0 ≤ vH ^ 2 + (x + vz) ^ 2 := by positivity
  have hrad_lt : vH ^ 2 + (x + vz) ^ 2 < vH ^ 2 + (y + vz) ^ 2 := by
    have h1 : x + vz < y + vz := by linarith
    have h2 : 0 ≤ x + vz := add_nonneg hx hvz
    nlinarith
  have hsqrt_lt : √(vH ^ 2 + (x + vz) ^ 2) < √(vH ^ 2 + (y + vz) ^ 2) :=
    Real.sqrt_lt_sqrt hrad_x hrad_lt
  have hsqrt_x_nonneg : 0 ≤ √(vH ^ 2 + (x + vz) ^ 2) := Real.sqrt_nonneg _
  have hsqrt_y_pos : 0 < √(vH ^ 2 + (y + vz) ^ 2) :=
    (Real.sqrt_nonneg _).trans_lt hsqrt_lt
  calc
    x * √(vH ^ 2 + (x + vz) ^ 2)
      ≤ y * √(vH ^ 2 + (x + vz) ^ 2) := mul_le_mul_of_nonneg_right hxy.le hsqrt_x_nonneg
    _ < y * √(vH ^ 2 + (y + vz) ^ 2) :=
        mul_lt_mul_of_pos_left hsqrt_lt (hx.trans_lt hxy)

/-- Uniqueness of the momentum-theory induced velocity in the climb/hover regime `v_z ≥ 0`. -/
theorem eq_of_isMomentumInducedVelocity_nonneg_vz {vH vz vi₁ vi₂ vh : ℝ} (hvz : 0 ≤ vz)
    (h₁ : IsMomentumInducedVelocity vH vz vi₁ vh)
    (h₂ : IsMomentumInducedVelocity vH vz vi₂ vh) : vi₁ = vi₂ := by
  rw [isMomentumInducedVelocity_iff] at h₁ h₂
  have hinj := (momentumMap_strictMonoOn_nonneg (vH := vH) hvz).injOn
  exact hinj h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)

/-- Universal existence of a strictly positive momentum-theory induced velocity for every
horizontal/vertical speed pair `(v_H, v_z)` and `v_h > 0`. -/
theorem exists_isMomentumInducedVelocity (vH vz : ℝ) {vh : ℝ} (hvh : 0 < vh) :
    ∃ vi > 0, IsMomentumInducedVelocity vH vz vi vh := by
  let g : ℝ → ℝ := fun x ↦ x * √(vH ^ 2 + (x + vz) ^ 2)
  let M : ℝ := vh + |vz| + 1
  have hM_pos : 0 < M := by positivity
  have hcont : ContinuousOn g (Set.Icc 0 M) := by
    refine continuousOn_id.mul ?_
    refine ContinuousOn.sqrt (continuousOn_const.add ?_)
    exact (continuousOn_id.add continuousOn_const).pow 2
  have hg0 : g 0 = 0 := by simp [g]
  have hM_sub : vh ≤ M + vz := by
    have := neg_abs_le vz
    dsimp [M]
    linarith
  have hvh_le_sqrt : vh ≤ √(vH ^ 2 + (M + vz) ^ 2) := by
    have hsq : vh ^ 2 ≤ vH ^ 2 + (M + vz) ^ 2 := by
      have : vh ^ 2 ≤ (M + vz) ^ 2 := by nlinarith [hvh.le, hM_sub]
      linarith [sq_nonneg vH]
    exact Real.le_sqrt_of_sq_le hsq
  have hgM : vh ^ 2 ≤ g M := by
    have h1 : vh * vh ≤ M * √(vH ^ 2 + (M + vz) ^ 2) := by
      have hM_ge_vh : vh ≤ M := by
        dsimp [M]
        linarith [abs_nonneg vz]
      exact mul_le_mul hM_ge_vh hvh_le_sqrt hvh.le hM_pos.le
    simpa [g, sq] using h1
  have hmem : vh ^ 2 ∈ Set.Icc (g 0) (g M) := ⟨by rw [hg0]; positivity, hgM⟩
  obtain ⟨vi, hvi_mem, hvi_eq⟩ := intermediate_value_Icc hM_pos.le hcont hmem
  have hmom : IsMomentumInducedVelocity vH vz vi vh := ⟨hvi_mem.1, hvi_eq⟩
  exact ⟨vi, isMomentumInducedVelocity_pos_of_vh_pos hvh hmom, hmom⟩

/-- Explicit closed-form solution for pure vertical climb/hover (`v_H = 0, v_z ≥ 0`). -/
theorem isMomentumInducedVelocity_vertical_nonneg_iff {vz vi vh : ℝ}
    (hvz : 0 ≤ vz) (hvh : 0 < vh) :
    IsMomentumInducedVelocity 0 vz vi vh ↔ vi = (-vz + √(vz ^ 2 + 4 * vh ^ 2)) / 2 := by
  have hroot_nonneg : 0 ≤ (-vz + √(vz ^ 2 + 4 * vh ^ 2)) / 2 := by
    have hlt : vz < √(vz ^ 2 + 4 * vh ^ 2) := by
      have hsq : vz ^ 2 < vz ^ 2 + 4 * vh ^ 2 := by nlinarith [sq_pos_of_pos hvh]
      exact Real.lt_sqrt_of_sq_lt hsq
    linarith
  have hroot_sat :
      IsMomentumInducedVelocity 0 vz ((-vz + √(vz ^ 2 + 4 * vh ^ 2)) / 2) vh := by
    refine ⟨hroot_nonneg, ?_⟩
    have hsum_nonneg : 0 ≤ (-vz + √(vz ^ 2 + 4 * vh ^ 2)) / 2 + vz := by linarith
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.sqrt_sq hsum_nonneg]
    have hsq : √(vz ^ 2 + 4 * vh ^ 2) ^ 2 = vz ^ 2 + 4 * vh ^ 2 :=
      Real.sq_sqrt (by positivity)
    linarith [hsq]
  constructor
  · intro h
    exact eq_of_isMomentumInducedVelocity_nonneg_vz hvz h hroot_sat
  · rintro rfl
    exact hroot_sat

/-- In pure vertical fast descent (`v_H = 0, v_z < -2 v_h`, windmill-brake regime), momentum theory
exhibits at least three distinct positive roots: the two windmill-brake roots
`(-v_z ± √(v_z² - 4 v_h²)) / 2` and the forward root `(-v_z + √(v_z² + 4 v_h²)) / 2`. -/
theorem isMomentumInducedVelocity_vertical_windmill_two_roots {vz vh : ℝ}
    (hvh : 0 < vh) (hvz : vz < -2 * vh) :
    let vi₁ := (-vz - √(vz ^ 2 - 4 * vh ^ 2)) / 2
    let vi₂ := (-vz + √(vz ^ 2 - 4 * vh ^ 2)) / 2
    let vi₃ := (-vz + √(vz ^ 2 + 4 * vh ^ 2)) / 2
    0 < vi₁ ∧ vi₁ < vi₂ ∧ vi₂ < vi₃ ∧
      IsMomentumInducedVelocity 0 vz vi₁ vh ∧
      IsMomentumInducedVelocity 0 vz vi₂ vh ∧
      IsMomentumInducedVelocity 0 vz vi₃ vh := by
  intro vi₁ vi₂ vi₃
  have hdisc_pos : 0 < vz ^ 2 - 4 * vh ^ 2 := by nlinarith
  have hdisc_lt : √(vz ^ 2 - 4 * vh ^ 2) < -vz := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith [sq_pos_of_pos hvh]
  have hdisc_lt2 : √(vz ^ 2 - 4 * vh ^ 2) < √(vz ^ 2 + 4 * vh ^ 2) :=
    Real.sqrt_lt_sqrt hdisc_pos.le (by nlinarith [sq_pos_of_pos hvh])
  have hsqrt_pos : 0 < √(vz ^ 2 - 4 * vh ^ 2) := Real.sqrt_pos.mpr hdisc_pos
  have hvi₁_pos : 0 < vi₁ := by dsimp [vi₁]; linarith
  have hvi₁_lt_vi₂ : vi₁ < vi₂ := by dsimp [vi₁, vi₂]; linarith
  have hvi₂_lt_vi₃ : vi₂ < vi₃ := by dsimp [vi₂, vi₃]; linarith
  have hsq_sub : √(vz ^ 2 - 4 * vh ^ 2) ^ 2 = vz ^ 2 - 4 * vh ^ 2 :=
    Real.sq_sqrt hdisc_pos.le
  have hsq_add : √(vz ^ 2 + 4 * vh ^ 2) ^ 2 = vz ^ 2 + 4 * vh ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h1_neg : vi₁ + vz ≤ 0 := by dsimp [vi₁]; linarith
  have h2_neg : vi₂ + vz ≤ 0 := by dsimp [vi₂]; linarith
  have h3_nonneg : 0 ≤ vi₃ + vz := by
    have hlt : -vz < √(vz ^ 2 + 4 * vh ^ 2) := by
      rw [Real.lt_sqrt (by linarith)]
      nlinarith [sq_pos_of_pos hvh]
    dsimp [vi₃]
    linarith
  refine ⟨hvi₁_pos, hvi₁_lt_vi₂, hvi₂_lt_vi₃, ?_, ?_, ?_⟩
  · refine ⟨hvi₁_pos.le, ?_⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.sqrt_sq_eq_abs, abs_of_nonpos h1_neg]
    dsimp [vi₁]
    linarith [hsq_sub]
  · refine ⟨(hvi₁_pos.trans hvi₁_lt_vi₂).le, ?_⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.sqrt_sq_eq_abs, abs_of_nonpos h2_neg]
    dsimp [vi₂]
    linarith [hsq_sub]
  · refine ⟨(hvi₁_pos.trans (hvi₁_lt_vi₂.trans hvi₂_lt_vi₃)).le, ?_⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.sqrt_sq h3_nonneg]
    dsimp [vi₃]
    linarith [hsq_add]

/-- In climb/hover (`v_z ≥ 0`), momentum-theory induced velocity is bounded above by `v_h`. -/
theorem isMomentumInducedVelocity_le_hover {vH vz vi vh : ℝ} (hvz : 0 ≤ vz) (hvh : 0 ≤ vh)
    (h : IsMomentumInducedVelocity vH vz vi vh) : vi ≤ vh := by
  rw [isMomentumInducedVelocity_iff] at h
  have hsq_le : vi ^ 2 ≤ √(vH ^ 2 + (vi + vz) ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [h.1, hvz, sq_nonneg vH]
  have hle_sqrt : vi ≤ √(vH ^ 2 + (vi + vz) ^ 2) := by
    nlinarith [Real.sqrt_nonneg (vH ^ 2 + (vi + vz) ^ 2)]
  have hmul : vi ^ 2 ≤ vh ^ 2 := by
    calc
      vi ^ 2 = vi * vi := sq vi
      _ ≤ vi * √(vH ^ 2 + (vi + vz) ^ 2) := mul_le_mul_of_nonneg_left hle_sqrt h.1
      _ = vh ^ 2 := h.2
  nlinarith

/-- Whenever `v_H ≠ 0`, any momentum-theory induced velocity satisfies `v_i ≤ v_h² / |v_H|`. -/
theorem isMomentumInducedVelocity_le_div_abs {vH vz vi vh : ℝ} (hvH : vH ≠ 0)
    (h : IsMomentumInducedVelocity vH vz vi vh) : vi ≤ vh ^ 2 / |vH| := by
  rw [isMomentumInducedVelocity_iff] at h
  have habs_pos : 0 < |vH| := abs_pos.mpr hvH
  have habs_le : |vH| ≤ √(vH ^ 2 + (vi + vz) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs vH]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (vi + vz)])
  have hmul : vi * |vH| ≤ vh ^ 2 := by
    calc
      vi * |vH| ≤ vi * √(vH ^ 2 + (vi + vz) ^ 2) := mul_le_mul_of_nonneg_left habs_le h.1
      _ = vh ^ 2 := h.2
  exact (le_div_iff₀ habs_pos).mpr hmul

/-! ### Onera tip-vortex velocity criterion -/

/-- Two-component tip-vortex velocity vector `(v_H / k, v_i / 2 + v_z)` in the blade-disk
`(j_bd, k_bd)` plane (specializing to `(v_H, v_i / 2 + v_z)` at `k = 1`). -/
def asymmetricTipVortexVec (k vH vz vi : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![vH / k, vi / 2 + vz]

theorem asymmetricTipVortexVec_def (k vH vz vi : ℝ) :
    asymmetricTipVortexVec k vH vz vi = WithLp.toLp 2 ![vH / k, vi / 2 + vz] := rfl

@[simp, grind =]
theorem asymmetricTipVortexVec_apply_zero (k vH vz vi : ℝ) :
    asymmetricTipVortexVec k vH vz vi 0 = vH / k := rfl

@[simp, grind =]
theorem asymmetricTipVortexVec_apply_one (k vH vz vi : ℝ) :
    asymmetricTipVortexVec k vH vz vi 1 = vi / 2 + vz := rfl

/-- Euclidean norm `ε = √((v_H / k)² + (v_i / 2 + v_z)²)` of the asymmetric Onera tip-vortex
velocity vector. -/
def oneraTipVortexSpeed (k vH vz vi : ℝ) : ℝ :=
  ‖asymmetricTipVortexVec k vH vz vi‖

theorem oneraTipVortexSpeed_def (k vH vz vi : ℝ) :
    oneraTipVortexSpeed k vH vz vi = ‖asymmetricTipVortexVec k vH vz vi‖ := rfl

/-- Closed-form radical expression `√((v_H / k)² + (v_i / 2 + v_z)²)` for
`oneraTipVortexSpeed`. -/
theorem oneraTipVortexSpeed_eq_sqrt (k vH vz vi : ℝ) :
    oneraTipVortexSpeed k vH vz vi = √((vH / k) ^ 2 + (vi / 2 + vz) ^ 2) := by
  rw [oneraTipVortexSpeed_def, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    asymmetricTipVortexVec_apply_zero, asymmetricTipVortexVec_apply_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]

/-- Asymmetric Onera critical-region membership `√((v_H / k)² + (v_i / 2 + v_z)²) ≤ ε_cr`. -/
def InOneraCriticalRegion (k epsCr vH vz vi : ℝ) : Prop :=
  oneraTipVortexSpeed k vH vz vi ≤ epsCr

theorem inOneraCriticalRegion_def (k epsCr vH vz vi : ℝ) :
    InOneraCriticalRegion k epsCr vH vz vi = (oneraTipVortexSpeed k vH vz vi ≤ epsCr) := rfl

@[simp, grind =]
theorem inOneraCriticalRegion_iff (k epsCr vH vz vi : ℝ) :
    InOneraCriticalRegion k epsCr vH vz vi ↔ oneraTipVortexSpeed k vH vz vi ≤ epsCr := Iff.rfl

/-- Onera VRS critical region with threshold `ε_cr = 0.4`. -/
def InOneraVRS (k vH vz vi : ℝ) : Prop :=
  InOneraCriticalRegion k 0.4 vH vz vi

theorem inOneraVRS_def (k vH vz vi : ℝ) :
    InOneraVRS k vH vz vi = InOneraCriticalRegion k 0.4 vH vz vi := rfl

/-- Onera TWS critical region with threshold `ε_cr = 0.2`. -/
def InOneraTWS (k vH vz vi : ℝ) : Prop :=
  InOneraCriticalRegion k 0.2 vH vz vi

theorem inOneraTWS_def (k vH vz vi : ℝ) :
    InOneraTWS k vH vz vi = InOneraCriticalRegion k 0.2 vH vz vi := rfl

@[simp, grind =]
theorem inOneraVRS_iff (k vH vz vi : ℝ) :
    InOneraVRS k vH vz vi ↔ InOneraCriticalRegion k 0.4 vH vz vi := Iff.rfl

@[simp, grind =]
theorem inOneraTWS_iff (k vH vz vi : ℝ) :
    InOneraTWS k vH vz vi ↔ InOneraCriticalRegion k 0.2 vH vz vi := Iff.rfl

/-- The Turbulent Wake State (`ε_cr = 0.2`) is contained inside the Vortex Ring State
(`ε_cr = 0.4`). -/
theorem inOneraTWS_imp_inOneraVRS {k vH vz vi : ℝ} (h : InOneraTWS k vH vz vi) :
    InOneraVRS k vH vz vi :=
  le_trans h (by norm_num)

/-- Necessary componentwise bounds for Onera critical-region membership (`\label{eq:OneraEqk1}`):
`|v_H / k| ≤ ε_cr`, `|v_H| ≤ k * ε_cr` (so `v_H / k ≤ ε_H = k * ε_cr`), and
`|v_i / 2 + v_z| ≤ ε_cr`. -/
theorem inOneraCriticalRegion_necessary_bounds {k epsCr vH vz vi : ℝ} (hk : 1 ≤ k)
    (heps : 0 ≤ epsCr) (h : InOneraCriticalRegion k epsCr vH vz vi) :
    |vH / k| ≤ epsCr ∧ vH / k ≤ k * epsCr ∧ |vH| ≤ k * epsCr ∧ |vi / 2 + vz| ≤ epsCr := by
  rw [inOneraCriticalRegion_iff, oneraTipVortexSpeed_eq_sqrt] at h
  have hsq : (vH / k) ^ 2 + (vi / 2 + vz) ^ 2 ≤ epsCr ^ 2 := by
    have hsqrt_le := Real.sq_sqrt (add_nonneg (sq_nonneg (vH / k)) (sq_nonneg (vi / 2 + vz)))
    nlinarith [Real.sqrt_nonneg ((vH / k) ^ 2 + (vi / 2 + vz) ^ 2)]
  have h1 : |vH / k| ≤ epsCr := by
    have : (vH / k) ^ 2 ≤ epsCr ^ 2 := by linarith [sq_nonneg (vi / 2 + vz)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' this heps)
  have h2 : |vi / 2 + vz| ≤ epsCr := by
    have : (vi / 2 + vz) ^ 2 ≤ epsCr ^ 2 := by linarith [sq_nonneg (vH / k)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' this heps)
  have hk_pos : 0 < k := by linarith
  have h3 : |vH| ≤ k * epsCr := by
    rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos] at h1
    linarith
  have h4 : vH / k ≤ k * epsCr := by
    calc
      vH / k ≤ |vH / k| := le_abs_self _
      _ ≤ epsCr := h1
      _ = 1 * epsCr := (one_mul epsCr).symm
      _ ≤ k * epsCr := mul_le_mul_of_nonneg_right hk heps
  exact ⟨h1, h4, h3, h2⟩

/-- Increasing horizontal speed `|v_H|` increases `oneraTipVortexSpeed` for fixed `k ≠ 0`, `v_z`,
and `v_i`. -/
theorem oneraTipVortexSpeed_mono_abs_vH {k vH₁ vH₂ vz vi : ℝ} (hk : k ≠ 0)
    (hvH : |vH₁| ≤ |vH₂|) :
    oneraTipVortexSpeed k vH₁ vz vi ≤ oneraTipVortexSpeed k vH₂ vz vi := by
  rw [oneraTipVortexSpeed_eq_sqrt, oneraTipVortexSpeed_eq_sqrt]
  refine Real.sqrt_le_sqrt ?_
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hdiv : |vH₁ / k| ≤ |vH₂ / k| := by
    rw [abs_div, abs_div]
    exact div_le_div_of_nonneg_right hvH hk_pos.le
  nlinarith [abs_nonneg (vH₁ / k), sq_abs (vH₁ / k), sq_abs (vH₂ / k)]

/-- Sufficiently high horizontal speed `|v_H| > k * ε_cr` keeps the vehicle outside the Onera
critical region. -/
theorem not_inOneraCriticalRegion_of_large_vH {k epsCr vH vz vi : ℝ} (hk : 1 ≤ k)
    (heps : 0 ≤ epsCr) (hvH : k * epsCr < |vH|) :
    ¬ InOneraCriticalRegion k epsCr vH vz vi := by
  intro hmem
  have hbounds := inOneraCriticalRegion_necessary_bounds hk heps hmem
  linarith [hbounds.2.2.1]

/-! ### Experimental fluctuation threshold and simplified VRS constraint -/

/-- Experimental high-fluctuation threshold `ΔT / T ≥ 10%` (`0.1`) with positive thrust `T > 0`. -/
def IsHighThrustFluctuation (deltaT T : ℝ) : Prop :=
  0 < T ∧ 0.1 ≤ |deltaT| / T

theorem isHighThrustFluctuation_def (deltaT T : ℝ) :
    IsHighThrustFluctuation deltaT T = (0 < T ∧ 0.1 ≤ |deltaT| / T) := rfl

@[simp, grind =]
theorem isHighThrustFluctuation_iff (deltaT T : ℝ) :
    IsHighThrustFluctuation deltaT T ↔ 0 < T ∧ 0.1 ≤ |deltaT| / T := Iff.rfl

/-- Equivalent multiplicative form `0.1 * T ≤ |ΔT|` of the `10%` fluctuation threshold. -/
theorem isHighThrustFluctuation_iff_mul (deltaT T : ℝ) :
    IsHighThrustFluctuation deltaT T ↔ 0 < T ∧ 0.1 * T ≤ |deltaT| := by
  rw [isHighThrustFluctuation_iff]
  exact and_congr_right fun hT ↦ le_div_iff₀ hT

/-- Body-frame simplified VRS/WBS velocity safety constraint `v_z ≤ |v_H| * tan 20°` in the
NED body-fixed convention (`v_z > 0` downward along body `z`-axis, `v_z ≤ 0` upward/climbing or
inverted). -/
def IsBodyFrameVRSSafe (vH vz : ℝ) : Prop :=
  vz ≤ |vH| * vrsSlope

theorem isBodyFrameVRSSafe_def (vH vz : ℝ) :
    IsBodyFrameVRSSafe vH vz = (vz ≤ |vH| * vrsSlope) := rfl

@[simp, grind =]
theorem isBodyFrameVRSSafe_iff (vH vz : ℝ) :
    IsBodyFrameVRSSafe vH vz ↔ vz ≤ |vH| * vrsSlope := Iff.rfl

/-- Literal reading of Definition 1 (`\label{eq:Constraint}`, lines 257–258):
`|v_H| tan 20° ≥ v_z` quantified over `v_z ≤ 0`. -/
def paperLiteralDef1Constraint (vH vz : ℝ) : Prop :=
  ∀ (_ : vz ≤ 0), vz ≤ |vH| * vrsSlope

theorem paperLiteralDef1Constraint_def (vH vz : ℝ) :
    paperLiteralDef1Constraint vH vz = (∀ (_ : vz ≤ 0), vz ≤ |vH| * vrsSlope) := rfl

/-- Because `0 ≤ |v_H| * tan 20°`, the literal `∀ v_z ≤ 0` clause in Definition 1 holds
unconditionally for every `(v_H, v_z)` (sign-convention discrepancy between Section II–III `z`-up
and Section IV `z`-down). -/
theorem paperLiteralDef1Constraint_always_true (vH vz : ℝ) :
    paperLiteralDef1Constraint vH vz := by
  intro hvz
  have hrhs : 0 ≤ |vH| * vrsSlope := mul_nonneg (abs_nonneg vH) vrsSlope_pos.le
  exact hvz.trans hrhs

/-- Any non-positive body-frame vertical velocity (`v_z ≤ 0`, i.e., climb or inverted descent)
automatically satisfies `IsBodyFrameVRSSafe`. -/
theorem isBodyFrameVRSSafe_of_nonpos {vH vz : ℝ} (hvz : vz ≤ 0) :
    IsBodyFrameVRSSafe vH vz := by
  rw [isBodyFrameVRSSafe_iff]
  exact hvz.trans (mul_nonneg (abs_nonneg vH) vrsSlope_pos.le)

/-- For downward body-frame velocity `0 ≤ v_z`, `IsBodyFrameVRSSafe v_H v_z` is equivalent to the
minimum horizontal-speed bound `v_z / tan 20° ≤ |v_H|`. -/
theorem isBodyFrameVRSSafe_iff_div_le_abs {vH vz : ℝ} :
    IsBodyFrameVRSSafe vH vz ↔ vz / vrsSlope ≤ |vH| := by
  rw [isBodyFrameVRSSafe_iff, div_le_iff₀ vrsSlope_pos]

/-- Purely vertical upright descent (`v_H = 0, v_z > 0`) violates `IsBodyFrameVRSSafe`. -/
theorem not_isBodyFrameVRSSafe_pure_vertical_descent {vz : ℝ} (hvz : 0 < vz) :
    ¬ IsBodyFrameVRSSafe 0 vz := by
  rw [isBodyFrameVRSSafe_iff, abs_zero, zero_mul]
  linarith

/-- Remark 2 normalization invariance: `IsBodyFrameVRSSafe` is positively homogeneous of degree `1`
(invariant under dividing by hover induced velocity `v_h > 0`). -/
theorem isBodyFrameVRSSafe_smul {c vH vz : ℝ} (hc : 0 ≤ c) (h : IsBodyFrameVRSSafe vH vz) :
    IsBodyFrameVRSSafe (c * vH) (c * vz) := by
  rw [isBodyFrameVRSSafe_iff, abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hc

/-- Each one-sided directional cone `{p : ℝ × ℝ | p.2 ≤ ±p.1 * vrsSlope}` is convex. -/
theorem convex_isBodyFrameVRSSafe_rightHalfCone :
    Convex ℝ {p : ℝ × ℝ | p.2 ≤ p.1 * vrsSlope} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb _
  dsimp at hx hy ⊢
  nlinarith

/-- Left-hand one-sided VRS cone `{p : ℝ × ℝ | p.2 ≤ -p.1 * vrsSlope}` is convex. -/
theorem convex_isBodyFrameVRSSafe_leftHalfCone :
    Convex ℝ {p : ℝ × ℝ | p.2 ≤ -p.1 * vrsSlope} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb _
  dsimp at hx hy ⊢
  nlinarith

/-- The full simplified VRS-safe region `{p : ℝ × ℝ | IsBodyFrameVRSSafe p.1 p.2}` is **not**
convex: `(1, vrsSlope)` and `(-1, vrsSlope)` are both safe, while their midpoint `(0, vrsSlope)`
lies strictly inside the prohibited vertical descent cone. -/
theorem not_convex_isBodyFrameVRSSafe :
    ¬ Convex ℝ {p : ℝ × ℝ | IsBodyFrameVRSSafe p.1 p.2} := by
  intro hconv
  have h1 : (1, vrsSlope) ∈ {p : ℝ × ℝ | IsBodyFrameVRSSafe p.1 p.2} := by
    simp [IsBodyFrameVRSSafe]
  have h2 : (-1, vrsSlope) ∈ {p : ℝ × ℝ | IsBodyFrameVRSSafe p.1 p.2} := by
    simp [IsBodyFrameVRSSafe]
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • ((1 : ℝ), vrsSlope) + (1 / 2 : ℝ) • ((-1 : ℝ), vrsSlope) =
      (0, vrsSlope) := by
    ext <;> simp
    ring
  rw [hmid_eq] at hmid
  exact not_isBodyFrameVRSSafe_pure_vertical_descent vrsSlope_pos hmid

end

end Papers.arxiv_1909_09069

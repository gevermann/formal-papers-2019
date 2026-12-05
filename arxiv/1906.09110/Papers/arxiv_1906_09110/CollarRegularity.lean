module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Cañulef-Aguilar, Duvan Henao,
   "Hölder estimates for the Neumann problem in a domain with holes and a relation formula
   between the Dirichlet and Neumann problems", arXiv:1906.09110 (v1),
   https://arxiv.org/abs/1906.09110. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_09110.Defs
public import Papers.arxiv_1906_09110.InteriorHarmonicCutoff
public import Papers.arxiv_1906_09110.AnnulusGreenRepresentation
public import Papers.arxiv_1906_09110.AnnulusGreenOuter
public import Papers.arxiv_1906_09110.CircularBoundaryGreen
public import Papers.arxiv_1906_09110.InteriorCollarGreen
public import Papers.arxiv_1906_09110.NewtonianAndGreenVolume
public import Papers.arxiv_1906_09110.AnnularTraceAndPoincare
public import Papers.arxiv_1906_09110.NeumannEnergyAndL1
import Mathlib.Analysis.SpecialFunctions.SmoothTransition


/-!
# Squared-Norm Collar Cutoffs, Boundary Separation, and Centered Collar `C^{2,α}` Bounds

This module establishes the scale-invariant squared-norm radial cutoffs at separation scale
`0 < d ≤ R`, boundary `C^{1,α}(∂E)` separation and restriction monotonicity across the circular
components of a `HoledDomain`, and centered inner/outer collar `L¹`-to-`C^{2,α}` estimates
combining the Green's representations of `AnnulusGreenRepresentation` and `AnnulusGreenOuter` with
the boundary and volume potential bounds of `CircularBoundaryGreen`, `InteriorCollarGreen`,
`InteriorHarmonicCutoff`, and `NewtonianAndGreenVolume`.

## Main declarations

* `Papers.arxiv_1906_09110.centered_inner_collar_c2_l1`: centered exterior-hole collar `C^{2,α}`
  bounds in terms of boundary `C^{1,α}(∂B_R)` data and `‖v‖_{L¹(B_{R+d} \ \overline{B_R})}`.
* `Papers.arxiv_1906_09110.centered_outer_collar_c2_l1`: centered outer-boundary collar `C^{2,α}`
  bounds in terms of boundary `C^{1,α}(∂B_{r₀})` data and `‖v‖_{L¹(B_{r₀} \ \overline{B_{r₀-d}})}`.
* `Papers.arxiv_1906_09110.boundary_c1Holder_props`: global `C^{0,α}(∂E)` regularity and
  boundedness of `g` and `E.boundaryTangentialDeriv g` from `E.IsBoundaryC1Holder α g`.

## Source correspondence

* Sections 5.3–5.4, collar ingredients for Proposition 5.8 (`prop13`, lines 1023–1034) and
  Proposition 5.12 (`prop17`, lines 1088–1101 of `holder1906.tex`).

## Formalization notes

* Outer collar estimates use the repaired representation `annulus_neumann_green_repr_outer` on
  `∂B_{r₀}` (see `README.md`).
-/


public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped ContDiff Gradient Interval NNReal RealInnerProductSpace Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-! ### Smooth Squared-Norm Radial Cutoffs at Scale `d ≤ R` -/

/-- Every planar circle `Metric.sphere z R` with `0 ≤ R` is nonempty. -/
theorem sphere_nonempty_of_nonneg (z : R2) {R : ℝ} (hR : 0 ≤ R) :
    (Metric.sphere z R).Nonempty :=
  ⟨circleParam z R 0, circleParam_mem_sphere z hR 0⟩

private noncomputable def innerCLM : R2 →L[ℝ] (R2 →L[ℝ] ℝ) :=
  innerSL ℝ

@[simp]
private lemma innerCLM_apply (x y : R2) : innerCLM x y = ⟪x, y⟫_ℝ := rfl

private noncomputable def innerQuadCLM (x : R2) : R2 →L[ℝ] (R2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.smulRightL ℝ R2 (R2 →L[ℝ] ℝ) (innerCLM x) (innerCLM x)

private lemma norm_innerCLM_le_one : ‖innerCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact (innerSL_apply_norm ℝ x).le

private lemma norm_innerQuadCLM_le (x : R2) : ‖innerQuadCLM x‖ ≤ ‖x‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) (norm_nonneg v)) fun w ↦ by
      have happ : innerQuadCLM x v w = ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ := by
        simp [innerQuadCLM, ContinuousLinearMap.smulRight_apply]
      rw [happ, Real.norm_eq_abs, abs_mul]
      calc |⟪x, v⟫_ℝ| * |⟪x, w⟫_ℝ|
          ≤ (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) :=
            mul_le_mul (abs_real_inner_le_norm x v) (abs_real_inner_le_norm x w)
              (abs_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg v))
        _ = ‖x‖ ^ 2 * ‖v‖ * ‖w‖ := by ring

private lemma hasFDerivAt_innerQuadCLM (x : R2) :
    ∃ Q' : R2 →L[ℝ] (R2 →L[ℝ] (R2 →L[ℝ] ℝ)),
      HasFDerivAt innerQuadCLM Q' x ∧ ‖Q'‖ ≤ 2 * ‖x‖ := by
  let B := ContinuousLinearMap.smulRightL ℝ R2 (R2 →L[ℝ] ℝ)
  have hd := ((B.hasFDerivAt.comp x innerCLM.hasFDerivAt).clm_apply innerCLM.hasFDerivAt)
  refine ⟨_, hd, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hB : ∀ p q r s : R2, (((B (innerCLM p)) (innerCLM q)) r) s = ⟪p, r⟫_ℝ * ⟪q, s⟫_ℝ :=
    fun p q r s ↦ by simp [B, ContinuousLinearMap.smulRight_apply]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.flip_apply, hB, Real.norm_eq_abs]
  calc |⟪x, v⟫_ℝ * ⟪u, w⟫_ℝ + ⟪u, v⟫_ℝ * ⟪x, w⟫_ℝ|
      ≤ |⟪x, v⟫_ℝ| * |⟪u, w⟫_ℝ| + |⟪u, v⟫_ℝ| * |⟪x, w⟫_ℝ| := by
        simpa [abs_mul] using abs_add_le (⟪x, v⟫_ℝ * ⟪u, w⟫_ℝ) (⟪u, v⟫_ℝ * ⟪x, w⟫_ℝ)
    _ ≤ (‖x‖ * ‖v‖) * (‖u‖ * ‖w‖) + (‖u‖ * ‖v‖) * (‖x‖ * ‖w‖) :=
        add_le_add
          (mul_le_mul (abs_real_inner_le_norm x v) (abs_real_inner_le_norm u w)
            (abs_nonneg _) (by positivity))
          (mul_le_mul (abs_real_inner_le_norm u v) (abs_real_inner_le_norm x w)
            (abs_nonneg _) (by positivity))
    _ = 2 * ‖x‖ * ‖u‖ * ‖v‖ * ‖w‖ := by ring

private lemma exists_smoothTransition_deriv3_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ,
      |deriv Real.smoothTransition t| ≤ M ∧
      |deriv (deriv Real.smoothTransition) t| ≤ M ∧
      |deriv (deriv (deriv Real.smoothTransition)) t| ≤ M := by
  let ρ := Real.smoothTransition
  have hcd : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  let ρ₁ := deriv ρ; let ρ₂ := deriv ρ₁; let ρ₃ := deriv ρ₂
  have h1 : ContDiff ℝ ∞ ρ₁ := hcd.deriv'
  have h2 : ContDiff ℝ ∞ ρ₂ := h1.deriv'
  have h3 : ContDiff ℝ ∞ ρ₃ := h2.deriv'
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 2) h1.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 2) h2.continuous.continuousOn
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 2) h3.continuous.continuousOn
  let M : ℝ := max (max M₁ M₂) (max M₃ 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨M, hM_pos, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 2
  · refine ⟨?_, ?_, ?_⟩
    · exact (Real.norm_eq_abs _ ▸ hM₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (Real.norm_eq_abs _ ▸ hM₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (Real.norm_eq_abs _ ▸ hM₃ t ht).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hzero : ρ₁ t = 0 ∧ ρ₂ t = 0 ∧ ρ₃ t = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · have hev0 : ρ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (hlt.trans (by norm_num : (-1 : ℝ) < 0))] with s hs
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
        have hd1 : ρ₁ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          simpa [ρ₁] using hev0.deriv
        have hd2 : ρ₂ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          simpa [ρ₂] using hd1.deriv
        have hd3 : ρ₃ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          simpa [ρ₃] using hd2.deriv
        exact ⟨hd1.self_of_nhds, hd2.self_of_nhds, hd3.self_of_nhds⟩
      · have hev1 : ρ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ((by norm_num : (1 : ℝ) < 2).trans hgt)] with s hs
          exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
        have hd1 : ρ₁ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          simpa [ρ₁] using hev1.deriv
        have hd2 : ρ₂ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          simpa [ρ₂] using hd1.deriv
        have hd3 : ρ₃ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          simpa [ρ₃] using hd2.deriv
        exact ⟨hd1.self_of_nhds, hd2.self_of_nhds, hd3.self_of_nhds⟩
    dsimp only [ρ₁, ρ₂, ρ₃, ρ] at hzero
    rw [hzero.1, hzero.2.1, hzero.2.2, abs_zero]
    exact ⟨hM_pos.le, hM_pos.le, hM_pos.le⟩

private noncomputable def outerSqCutoff (R d : ℝ) (x : R2) : ℝ :=
  Real.smoothTransition
    (((R + 5 * d / 8) ^ 2 - (R + 3 * d / 8) ^ 2)⁻¹ * (⟪x, x⟫_ℝ - (R + 3 * d / 8) ^ 2))

private noncomputable def innerSqCutoff (R d : ℝ) (x : R2) : ℝ :=
  1 - outerSqCutoff R d x

private lemma exists_sqCutoff_deriv_bound :
    ∃ Cζ : ℝ, 0 < Cζ ∧ ∀ {R d : ℝ}, 0 < d → d ≤ R →
      let ζ_out := outerSqCutoff R d
      let ζ_in := innerSqCutoff R d
      ContDiff ℝ ∞ ζ_out ∧ ContDiff ℝ ∞ ζ_in ∧
      (∀ x, ‖x‖ ≤ R + 3 * d / 8 → ζ_out x = 0 ∧ ζ_in x = 1) ∧
      (∀ x, R + 5 * d / 8 ≤ ‖x‖ → ζ_out x = 1 ∧ ζ_in x = 0) ∧
      (∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k ζ_out x‖ ≤ Cζ * d ^ (-(k : ℝ))) ∧
      (∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k ζ_in x‖ ≤ Cζ * d ^ (-(k : ℝ))) := by
  obtain ⟨Mρ, hMρ_pos, hMρ⟩ := exists_smoothTransition_deriv3_bound
  let Cζ : ℝ := 1000 * Mρ + 1
  refine ⟨Cζ, by positivity, fun {R d} hd hdR ↦ ?_⟩
  dsimp only
  have hR : 0 < R := hd.trans_le hdR
  let a : ℝ := (R + 3 * d / 8) ^ 2
  let b : ℝ := (R + 5 * d / 8) ^ 2
  let L : ℝ := b - a
  have hL_eq : L = (d / 4) * (2 * R + d) := by dsimp only [L, a, b]; ring
  have hL_ge : R * d / 2 ≤ L := by rw [hL_eq]; nlinarith
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hLinv_le : L⁻¹ ≤ 2 * R⁻¹ * d⁻¹ := by
    have h1 := inv_anti₀ (by positivity : 0 < R * d / 2) hL_ge
    have hrew : (R * d / 2)⁻¹ = 2 * R⁻¹ * d⁻¹ := by field_simp [hR.ne', hd.ne']
    rwa [hrew] at h1
  let ρ := Real.smoothTransition
  let ρ₁ := deriv ρ; let ρ₂ := deriv ρ₁; let ρ₃ := deriv ρ₂
  have hρ_cd : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  have hρ1_cd : ContDiff ℝ ∞ ρ₁ := hρ_cd.deriv'
  have hρ2_cd : ContDiff ℝ ∞ ρ₂ := hρ1_cd.deriv'
  let s : R2 → ℝ := fun x ↦ L⁻¹ * (⟪x, x⟫_ℝ - a)
  have hs_cd : ContDiff ℝ ∞ s :=
    contDiff_const.mul ((ContDiff.inner ℝ contDiff_id contDiff_id).sub contDiff_const)
  have hζ_out_cd : ContDiff ℝ ∞ (outerSqCutoff R d) := hρ_cd.comp hs_cd
  have hζ_in_cd : ContDiff ℝ ∞ (innerSqCutoff R d) := contDiff_const.sub hζ_out_cd
  have hval_lo : ∀ x, ‖x‖ ≤ R + 3 * d / 8 → outerSqCutoff R d x = 0 ∧ innerSqCutoff R d x = 1 :=
    fun x hx ↦ by
      have hsq : ⟪x, x⟫_ℝ ≤ a := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg x) hx 2
      have h0 : outerSqCutoff R d x = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hL_pos.le) (sub_nonpos.mpr hsq))
      exact ⟨h0, by simp [innerSqCutoff, h0]⟩
  have hval_hi : ∀ x, R + 5 * d / 8 ≤ ‖x‖ → outerSqCutoff R d x = 1 ∧ innerSqCutoff R d x = 0 :=
    fun x hx ↦ by
      have hsq : b ≤ ⟪x, x⟫_ℝ := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_le_pow_left₀ (by positivity) hx 2
      have h1 : outerSqCutoff R d x = 1 :=
        Real.smoothTransition.one_of_one_le (by
          change 1 ≤ L⁻¹ * (⟪x, x⟫_ℝ - a)
          rw [← inv_mul_cancel₀ hL_pos.ne']
          exact mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (inv_nonneg.mpr hL_pos.le))
      exact ⟨h1, by simp [innerSqCutoff, h1]⟩
  have hs_hd : ∀ x : R2, HasFDerivAt s ((2 * L⁻¹) • innerCLM x) x := fun x ↦ by
    have hq : HasFDerivAt (fun y : R2 ↦ ⟪y, y⟫_ℝ) ((2 : ℝ) • innerCLM x) x :=
      ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv (by
        ext v; simp [real_inner_comm]; ring)
    exact ((hq.sub_const a).const_mul L⁻¹).congr_fderiv (by
      ext v; simp only [smul_apply, smul_eq_mul]; ring)
  let φ₁ : R2 → ℝ := fun x ↦ 2 * L⁻¹ * ρ₁ (s x)
  let φ₂ : R2 → ℝ := fun x ↦ 4 * L⁻¹ ^ 2 * ρ₂ (s x)
  let φ₃ : R2 → ℝ := fun x ↦ 8 * L⁻¹ ^ 3 * ρ₃ (s x)
  have hζ1_hd : ∀ x : R2, HasFDerivAt (outerSqCutoff R d) (φ₁ x • innerCLM x) x := fun x ↦ by
    have hd := (((hρ_cd.differentiable (by simp)) (s x)).hasDerivAt.comp_hasFDerivAt x (hs_hd x))
    exact hd.congr_fderiv (by
      ext v; dsimp only [φ₁, ρ₁]; simp only [smul_apply, smul_eq_mul]; ring)
  have hφ1_hd : ∀ x : R2, HasFDerivAt φ₁ (φ₂ x • innerCLM x) x := fun x ↦ by
    have hd := ((((hρ1_cd.differentiable (by simp)) (s x)).hasDerivAt.comp_hasFDerivAt x
      (hs_hd x)).const_mul (2 * L⁻¹))
    exact hd.congr_fderiv (by
      ext v; dsimp only [φ₂, ρ₂]; simp only [smul_apply, smul_eq_mul]; ring)
  have hφ2_hd : ∀ x : R2, HasFDerivAt φ₂ (φ₃ x • innerCLM x) x := fun x ↦ by
    have hd := ((((hρ2_cd.differentiable (by simp)) (s x)).hasDerivAt.comp_hasFDerivAt x
      (hs_hd x)).const_mul (4 * L⁻¹ ^ 2))
    exact hd.congr_fderiv (by
      ext v; dsimp only [φ₃, ρ₃]; simp only [smul_apply, smul_eq_mul]; ring)
  have hζ2_hd : ∀ x : R2, HasFDerivAt (fderiv ℝ (outerSqCutoff R d))
      (φ₁ x • innerCLM + φ₂ x • innerQuadCLM x) x := fun x ↦ by
    have hev : fderiv ℝ (outerSqCutoff R d) = fun y ↦ φ₁ y • innerCLM y :=
      funext fun y ↦ (hζ1_hd y).fderiv
    rw [hev]
    refine ((hφ1_hd x).smul innerCLM.hasFDerivAt).congr_fderiv ?_
    ext v w
    dsimp only [innerQuadCLM]
    simp [ContinuousLinearMap.smulRight_apply]
    ring
  have hζ_der_out : ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k (outerSqCutoff R d) x‖ ≤
      Cζ * d ^ (-(k : ℝ)) := by
    intro k hk x
    by_cases h0 : k = 0
    · subst h0
      rw [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one,
        Real.norm_eq_abs, outerSqCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (Real.smoothTransition.le_one _).trans (by dsimp [Cζ]; linarith)
    by_cases hx_far : 2 * R < ‖x‖
    · have hev1 : outerSqCutoff R d =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx_far] with y hy
        exact (hval_hi y (by change 2 * R < ‖y‖ at hy; linarith)).1
      rw [(hev1.iteratedFDeriv ℝ k).self_of_nhds,
        iteratedFDeriv_const_of_ne (c := (1 : ℝ)) h0, Pi.zero_apply, norm_zero]
      positivity
    push Not at hx_far
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero h0
    have hnorm_in : ∀ y : R2, ‖innerCLM y‖ ≤ ‖y‖ := fun y ↦
      (innerCLM.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) norm_innerCLM_le_one)
    have hd_le_R : d * R⁻¹ ≤ 1 := (div_le_one hR).mpr hdR
    have hφ1_le : |φ₁ x| ≤ 4 * Mρ * R⁻¹ * d⁻¹ := by
      dsimp only [φ₁]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * L⁻¹)]
      calc 2 * L⁻¹ * |ρ₁ (s x)|
          ≤ 2 * (2 * R⁻¹ * d⁻¹) * Mρ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hLinv_le zero_le_two) (hMρ (s x)).1
              (abs_nonneg _) (by positivity)
        _ = 4 * Mρ * R⁻¹ * d⁻¹ := by ring
    have hφ2_le : |φ₂ x| ≤ 16 * Mρ * R⁻¹ ^ 2 * d⁻¹ ^ 2 := by
      dsimp only [φ₂]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * L⁻¹ ^ 2)]
      have hL2 : L⁻¹ ^ 2 ≤ 4 * R⁻¹ ^ 2 * d⁻¹ ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hLinv_le 2).trans_eq (by ring)
      calc 4 * L⁻¹ ^ 2 * |ρ₂ (s x)|
          ≤ 4 * (4 * R⁻¹ ^ 2 * d⁻¹ ^ 2) * Mρ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num)) (hMρ (s x)).2.1
              (abs_nonneg _) (by positivity)
        _ = 16 * Mρ * R⁻¹ ^ 2 * d⁻¹ ^ 2 := by ring
    have hφ3_le : |φ₃ x| ≤ 64 * Mρ * R⁻¹ ^ 3 * d⁻¹ ^ 3 := by
      dsimp only [φ₃]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 8 * L⁻¹ ^ 3)]
      have hL3 : L⁻¹ ^ 3 ≤ 8 * R⁻¹ ^ 3 * d⁻¹ ^ 3 :=
        (pow_le_pow_left₀ (by positivity) hLinv_le 3).trans_eq (by ring)
      calc 8 * L⁻¹ ^ 3 * |ρ₃ (s x)|
          ≤ 8 * (8 * R⁻¹ ^ 3 * d⁻¹ ^ 3) * Mρ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL3 (by norm_num)) (hMρ (s x)).2.2
              (abs_nonneg _) (by positivity)
        _ = 64 * Mρ * R⁻¹ ^ 3 * d⁻¹ ^ 3 := by ring
    interval_cases k
    · -- `k = 1`
      rw [norm_iteratedFDeriv_one, (hζ1_hd x).fderiv, norm_smul, Real.norm_eq_abs, Nat.cast_one,
        Real.rpow_neg_one]
      calc |φ₁ x| * ‖innerCLM x‖
          ≤ (4 * Mρ * R⁻¹ * d⁻¹) * (2 * R) :=
            mul_le_mul hφ1_le ((hnorm_in x).trans hx_far) (norm_nonneg _) (by positivity)
        _ = 8 * Mρ * d⁻¹ := by field_simp [hR.ne']; ring
        _ ≤ Cζ * d⁻¹ := by dsimp [Cζ]; gcongr; linarith
    · -- `k = 2`
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, (hζ2_hd x).fderiv,
        Nat.cast_ofNat]
      have hx2 : ‖x‖ ^ 2 ≤ 4 * R ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg x) hx_far 2).trans_eq (by ring)
      have ht1 : ‖φ₁ x • innerCLM‖ ≤ 4 * Mρ * d ^ (-2 : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hR_inv : R⁻¹ ≤ d⁻¹ := inv_anti₀ hd hdR
        calc |φ₁ x| * ‖innerCLM‖
            ≤ (4 * Mρ * R⁻¹ * d⁻¹) * 1 :=
              mul_le_mul hφ1_le norm_innerCLM_le_one (norm_nonneg _) (by positivity)
          _ = 4 * Mρ * R⁻¹ * d⁻¹ := mul_one _
          _ ≤ 4 * Mρ * d⁻¹ * d⁻¹ := by gcongr
          _ = 4 * Mρ * d ^ (-2 : ℝ) := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd.le,
                Real.rpow_natCast]; ring
      have ht2 : ‖φ₂ x • innerQuadCLM x‖ ≤ 64 * Mρ * d ^ (-2 : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |φ₂ x| * ‖innerQuadCLM x‖
            ≤ (16 * Mρ * R⁻¹ ^ 2 * d⁻¹ ^ 2) * (4 * R ^ 2) :=
              mul_le_mul hφ2_le ((norm_innerQuadCLM_le x).trans hx2) (norm_nonneg _)
                (by positivity)
          _ = 64 * Mρ * d ^ (-2 : ℝ) := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd.le,
                Real.rpow_natCast]
              field_simp [hR.ne']; ring
      exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans
        (by dsimp [Cζ]; nlinarith [Real.rpow_nonneg hd.le (-2 : ℝ)]))
    · -- `k = 3`
      have h3_norm : ‖iteratedFDeriv ℝ 3 (outerSqCutoff R d) x‖ =
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (outerSqCutoff R d))) x‖ := by
        rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1),
          norm_iteratedFDeriv_one]
      rw [h3_norm, Nat.cast_ofNat]
      have hev2 : fderiv ℝ (fderiv ℝ (outerSqCutoff R d)) =
          fun y ↦ φ₁ y • innerCLM + φ₂ y • innerQuadCLM y :=
        funext fun y ↦ (hζ2_hd y).fderiv
      obtain ⟨Q', hQ'_hd, hQ'_norm⟩ := hasFDerivAt_innerQuadCLM x
      have hζ3_hd : HasFDerivAt (fderiv ℝ (fderiv ℝ (outerSqCutoff R d)))
          ((φ₁ x • (0 : R2 →L[ℝ] R2 →L[ℝ] R2 →L[ℝ] ℝ) +
              (φ₂ x • innerCLM x).smulRight innerCLM) +
            (φ₂ x • Q' + (φ₃ x • innerCLM x).smulRight (innerQuadCLM x))) x := by
        rw [hev2]
        exact ((hφ1_hd x).smul (hasFDerivAt_const (𝕜 := ℝ) innerCLM x)).add
          ((hφ2_hd x).smul hQ'_hd)
      have hzero : φ₁ x • (0 : R2 →L[ℝ] R2 →L[ℝ] R2 →L[ℝ] ℝ) = 0 := by ext; simp
      rw [hζ3_hd.fderiv, hzero, zero_add]
      have hsr_norm : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
          (L₁ : R2 →L[ℝ] ℝ) (v₀ : F), ‖L₁.smulRight v₀‖ ≤ ‖L₁‖ * ‖v₀‖ := fun L₁ v₀ ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
          rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, mul_right_comm]
          exact mul_le_mul_of_nonneg_right (L₁.le_opNorm w) (norm_nonneg v₀)
      have hR_inv : R⁻¹ ≤ d⁻¹ := inv_anti₀ hd hdR
      have hd3_eq : d⁻¹ ^ 3 = d ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd.le, Real.rpow_natCast,
          inv_pow]
      have hx2 : ‖x‖ ^ 2 ≤ 4 * R ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg x) hx_far 2).trans_eq (by ring)
      have ha1 : ‖(φ₂ x • innerCLM x).smulRight innerCLM‖ ≤ 32 * Mρ * d ^ (-3 : ℝ) := by
        calc ‖(φ₂ x • innerCLM x).smulRight innerCLM‖
            ≤ ‖φ₂ x • innerCLM x‖ * ‖innerCLM‖ := hsr_norm _ _
          _ ≤ (|φ₂ x| * ‖x‖) * 1 := by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hnorm_in x) (abs_nonneg _))
                norm_innerCLM_le_one (norm_nonneg _) (by positivity)
          _ ≤ (16 * Mρ * R⁻¹ ^ 2 * d⁻¹ ^ 2) * (2 * R) * 1 := by gcongr
          _ = 32 * Mρ * R⁻¹ * d⁻¹ ^ 2 := by field_simp [hR.ne']; ring
          _ ≤ 32 * Mρ * d⁻¹ * d⁻¹ ^ 2 := by gcongr
          _ = 32 * Mρ * d ^ (-3 : ℝ) := by rw [← hd3_eq]; ring
      have ha2 : ‖φ₂ x • Q'‖ ≤ 64 * Mρ * d ^ (-3 : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |φ₂ x| * ‖Q'‖
            ≤ (16 * Mρ * R⁻¹ ^ 2 * d⁻¹ ^ 2) * (2 * (2 * R)) :=
              mul_le_mul hφ2_le (hQ'_norm.trans (by linarith)) (norm_nonneg _) (by positivity)
          _ = 64 * Mρ * R⁻¹ * d⁻¹ ^ 2 := by field_simp [hR.ne']; ring
          _ ≤ 64 * Mρ * d⁻¹ * d⁻¹ ^ 2 := by gcongr
          _ = 64 * Mρ * d ^ (-3 : ℝ) := by rw [← hd3_eq]; ring
      have ha3 : ‖(φ₃ x • innerCLM x).smulRight (innerQuadCLM x)‖ ≤ 512 * Mρ * d ^ (-3 : ℝ) := by
        calc ‖(φ₃ x • innerCLM x).smulRight (innerQuadCLM x)‖
            ≤ ‖φ₃ x • innerCLM x‖ * ‖innerQuadCLM x‖ := hsr_norm _ _
          _ ≤ (|φ₃ x| * ‖x‖) * (4 * R ^ 2) := by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hnorm_in x) (abs_nonneg _))
                ((norm_innerQuadCLM_le x).trans hx2) (norm_nonneg _) (by positivity)
          _ ≤ ((64 * Mρ * R⁻¹ ^ 3 * d⁻¹ ^ 3) * (2 * R)) * (4 * R ^ 2) := by gcongr
          _ = 512 * Mρ * d⁻¹ ^ 3 := by field_simp [hR.ne']; ring
          _ = 512 * Mρ * d ^ (-3 : ℝ) := by rw [hd3_eq]
      have hsum_le : 32 * Mρ * d ^ (-3 : ℝ) + (64 * Mρ * d ^ (-3 : ℝ) + 512 * Mρ * d ^ (-3 : ℝ)) ≤
          Cζ * d ^ (-3 : ℝ) := by
        change _ ≤ (1000 * Mρ + 1) * d ^ (-3 : ℝ)
        nlinarith [Real.rpow_nonneg hd.le (-3 : ℝ), hMρ_pos]
      exact (norm_add_le _ _).trans ((add_le_add ha1 ((norm_add_le _ _).trans
        (add_le_add ha2 ha3))).trans hsum_le)
  have hζ_der_in : ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k (innerSqCutoff R d) x‖ ≤
      Cζ * d ^ (-(k : ℝ)) := by
    intro k hk x
    by_cases h0 : k = 0
    · subst h0
      rw [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one,
        Real.norm_eq_abs, innerSqCutoff, outerSqCutoff,
        abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
      exact (sub_le_self 1 (Real.smoothTransition.nonneg _)).trans (by dsimp [Cζ]; linarith)
    · have heq : innerSqCutoff R d = (fun _ : R2 ↦ (1 : ℝ)) - outerSqCutoff R d := rfl
      rw [heq, iteratedFDeriv_sub_apply (contDiff_const.contDiffAt (n := k))
          (hζ_out_cd.contDiffAt.of_le (by simp)),
        iteratedFDeriv_const_of_ne (c := (1 : ℝ)) h0, Pi.zero_apply, zero_sub, norm_neg]
      exact hζ_der_out k hk x
  exact ⟨hζ_out_cd, hζ_in_cd, hval_lo, hval_hi, hζ_der_out, hζ_der_in⟩

/-! ### Compactly Supported `C¹` Functions Are Globally `α`-Hölder -/

private lemma memHolder_of_contDiff_one_compactSupport {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {f : R2 → ℝ} (hf : ContDiff ℝ 1 f) (hcpt : HasCompactSupport f) :
    MemHolder α f := by
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuous hf.continuous
  obtain ⟨M₁, hM₁⟩ := (hcpt.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  let B₀ := max M₀ 0; let B₁ := max M₁ 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hB₁_nn : 0 ≤ B₁ := le_max_right _ _
  have hf_le : ∀ x, ‖f x‖ ≤ B₀ := fun x ↦ (hM₀ x).trans (le_max_left _ _)
  have hfd_le : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁ := fun x ↦ (hM₁ x).trans (le_max_left _ _)
  refine ⟨_, holderWith_of_dist_bound (M := max B₁ (2 * B₀)) (by positivity) fun x y ↦ ?_⟩
  by_cases hxy : dist x y ≤ 1
  · have hlip : dist (f x) (f y) ≤ B₁ * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hf.differentiable one_ne_zero z) (fun z _ ↦ hfd_le z) (mem_univ y) (mem_univ x)
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hd_pos
    · rw [dist_eq_zero.mp hd0.symm, dist_self, dist_self, Real.zero_rpow hα0.ne', mul_zero]
    · have hrp : dist x y ≤ dist x y ^ (α : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hd_pos hxy hα1.le
      calc dist (f x) (f y) ≤ B₁ * dist x y := hlip
        _ ≤ B₁ * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hrp hB₁_nn
        _ ≤ max B₁ (2 * B₀) * dist x y ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
  · push Not at hxy
    have hrp : 1 ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow hxy.le hα0.le
    calc dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * B₀ := by linarith [hf_le x, hf_le y]
      _ ≤ (2 * B₀) * dist x y ^ (α : ℝ) := le_mul_of_one_le_right (by positivity) hrp
      _ ≤ max B₁ (2 * B₀) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

/-! ### Translation Invariance and Boundary `C^{1,α}(∂E)` Monotonicity -/

/-- Translation preimage of `annulusSet z r₁ r₂` is `annulusSet 0 r₁ r₂`. -/
theorem annulusSet_preimage_add (z : R2) (r₁ r₂ : ℝ) :
    (fun w ↦ z + w) ⁻¹' annulusSet z r₁ r₂ = annulusSet 0 r₁ r₂ := by
  ext w; simp [mem_annulusSet_iff, dist_eq_norm]

/-- Translation preimage of `Metric.sphere z R` is `Metric.sphere 0 R`. -/
theorem sphere_preimage_add (z : R2) (R : ℝ) :
    (fun w ↦ z + w) ⁻¹' Metric.sphere z R = Metric.sphere 0 R := by
  ext w; simp

/-- Center-shift identity for `circleParam`. -/
theorem circleParam_add_center (z : R2) (R τ : ℝ) :
    circleParam z R τ = z + circleParam 0 R τ := by
  simp [circleParam_def]

/-- Translation invariance of `circleArcDeriv`. -/
theorem circleArcDeriv_translate (z : R2) (R : ℝ) (g : R2 → ℝ) (y : R2) :
    circleArcDeriv 0 R (fun w ↦ g (z + w)) y = circleArcDeriv z R g (z + y) := by
  simp [circleArcDeriv_def]

/-- Translation invariance of `IsCircleC1Holder`. -/
theorem isCircleC1Holder_translate {α : ℝ≥0} {z : R2} {R : ℝ} {g : R2 → ℝ}
    (hg : IsCircleC1Holder α z R g) :
    IsCircleC1Holder α 0 R (fun w ↦ g (z + w)) := by
  rw [isCircleC1Holder_iff] at hg ⊢
  refine ⟨?_, ?_⟩
  · have heq : (fun τ ↦ g (z + circleParam 0 R τ)) = fun τ ↦ g (circleParam z R τ) :=
      funext fun τ ↦ by rw [← circleParam_add_center]
    exact heq.symm ▸ hg.1
  · obtain ⟨C, hC⟩ := hg.2
    refine ⟨C, fun x y ↦ ?_⟩
    have hx : z + x.1 ∈ Metric.sphere z R := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
      exact mem_sphere_zero_iff_norm.mp x.2
    have hy : z + y.1 ∈ Metric.sphere z R := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
      exact mem_sphere_zero_iff_norm.mp y.2
    have h := hC ⟨z + x.1, hx⟩ ⟨z + y.1, hy⟩
    have hd : edist (⟨z + x.1, hx⟩ : Metric.sphere z R) ⟨z + y.1, hy⟩ = edist x y := by
      rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, dist_add_left]
    simpa [Set.domRestrict, circleArcDeriv_translate, hd] using h

/-- Translation invariance of `supNormOn`. -/
theorem supNormOn_translate {F : Type} [Norm F] (z : R2) (f : R2 → F) (S : Set R2) :
    supNormOn (fun w ↦ f (z + w)) ((fun w ↦ z + w) ⁻¹' S) = supNormOn f S := by
  rw [supNormOn_def, supNormOn_def]
  congr 1; ext r; simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨w, hw, hr⟩ ↦ ⟨z + w, hw, hr⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨x - z, by simpa using hx, by simpa using hr⟩⟩

/-- One-sided translation preservation of `MemHolder` and `holderSeminormOn`. -/
theorem holderSeminormOn_translate_le {F : Type} [MetricSpace F] {α : ℝ≥0} (z : R2)
    {f : R2 → F} {S : Set R2} (hm : MemHolder α (S.domRestrict f)) :
    MemHolder α (((fun w ↦ z + w) ⁻¹' S).domRestrict (fun w ↦ f (z + w))) ∧
      holderSeminormOn α (fun w ↦ f (z + w)) ((fun w ↦ z + w) ⁻¹' S) ≤
        holderSeminormOn α f S := by
  let B := holderSeminormOn α f S
  have hB : 0 ≤ B := holderSeminormOn_nonneg α f S
  have hhol : HolderOnWith B.toNNReal α (fun w ↦ f (z + w)) ((fun w ↦ z + w) ⁻¹' S) :=
    fun x hx y hy ↦ by
      rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (by positivity), Real.coe_toNNReal _ hB]
      have hd : dist (z + x) (z + y) = dist x y := dist_add_left z x y
      exact hd ▸ dist_le_holderSeminormOn hm hx hy
  exact ⟨⟨B.toNNReal, fun x y ↦ hhol x.1 x.2 y.1 y.2⟩, holderSeminormOn_le_of_holderOnWith hB hhol⟩

/-- Exact translation invariance of `holderSeminormOn` for `α`-Hölder maps. -/
theorem holderSeminormOn_translate {F : Type} [MetricSpace F] {α : ℝ≥0} (z : R2)
    {f : R2 → F} {S : Set R2} (hm : MemHolder α (S.domRestrict f)) :
    holderSeminormOn α (fun w ↦ f (z + w)) ((fun w ↦ z + w) ⁻¹' S) =
      holderSeminormOn α f S := by
  obtain ⟨hm', hle1⟩ := holderSeminormOn_translate_le z hm
  obtain ⟨_, hle2⟩ := holderSeminormOn_translate_le (-z) hm'
  have hpre : (fun w ↦ -z + w) ⁻¹' ((fun w ↦ z + w) ⁻¹' S) = S := by ext w; simp
  have hfun : (fun w ↦ f (z + (-z + w))) = f := funext fun w ↦ by simp
  rw [hpre, hfun] at hle2
  exact le_antisymm hle1 hle2

/-- Subset monotonicity of `supNormOn`. -/
theorem supNormOn_mono {F : Type} [Norm F] {f : R2 → F} {S₁ S₂ : Set R2}
    (hne : S₁.Nonempty) (hsub : S₁ ⊆ S₂) (hbdd : BddAbove ((fun x ↦ ‖f x‖) '' S₂)) :
    supNormOn f S₁ ≤ supNormOn f S₂ :=
  supNormOn_le hne fun _ hx ↦ norm_le_supNormOn hbdd (hsub hx)

/-- Subset monotonicity of `MemHolder` and `holderSeminormOn`. -/
theorem holderSeminormOn_mono {F : Type} [MetricSpace F] {α : ℝ≥0} {f : R2 → F}
    {S₁ S₂ : Set R2} (hsub : S₁ ⊆ S₂) (hm : MemHolder α (S₂.domRestrict f)) :
    MemHolder α (S₁.domRestrict f) ∧ holderSeminormOn α f S₁ ≤ holderSeminormOn α f S₂ := by
  let B := holderSeminormOn α f S₂
  have hB : 0 ≤ B := holderSeminormOn_nonneg α f S₂
  have hhol : HolderOnWith B.toNNReal α f S₁ := fun x hx y hy ↦ by
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity), Real.coe_toNNReal _ hB]
    exact dist_le_holderSeminormOn hm (hsub hx) (hsub hy)
  exact ⟨⟨B.toNNReal, fun x y ↦ hhol x.1 x.2 y.1 y.2⟩, holderSeminormOn_le_of_holderOnWith hB hhol⟩

/-- Translation invariance of Lebesgue set integrals under `w ↦ z + w`. -/
theorem setIntegral_preimage_add_left (z : R2) {S : Set R2} (hS : MeasurableSet S)
    (f : R2 → ℝ) :
    (∫ w in (fun w ↦ z + w) ⁻¹' S, f (z + w)) = ∫ x in S, f x := by
  have hm_pre : MeasurableSet ((fun w ↦ z + w) ⁻¹' S) :=
    hS.preimage (by fun_prop)
  rw [← integral_indicator hm_pre, ← integral_indicator hS]
  have hind : ((fun w ↦ z + w) ⁻¹' S).indicator (fun w ↦ f (z + w)) =
      fun w ↦ S.indicator f (z + w) := by
    ext w; by_cases hw : z + w ∈ S <;> simp [hw]
  rw [hind, integral_add_left_eq_self (fun x ↦ S.indicator f x) z]

/-- First Fréchet derivative of a translated map `q ↦ u (z + q)`. -/
theorem fderiv_translate_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z : R2) {u : R2 → F} {w : R2} (hd : DifferentiableAt ℝ u (z + w)) :
    fderiv ℝ (fun q ↦ u (z + q)) w = fderiv ℝ u (z + w) := by
  have hc : HasFDerivAt (fun q ↦ u (z + q))
      ((fderiv ℝ u (z + w)).comp (ContinuousLinearMap.id ℝ R2)) w :=
    hd.hasFDerivAt.comp w ((hasFDerivAt_id w).const_add z)
  rw [hc.fderiv]; ext v; simp

/-- Second iterated Fréchet derivative of a translated map `q ↦ u (z + q)` on an open set. -/
theorem iteratedFDeriv_two_translate_eq (z : R2) {u : R2 → ℝ} {Ω : Set R2}
    (hΩ : IsOpen Ω) (hd1 : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (hd2 : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x)
    {w : R2} (hw : z + w ∈ Ω) :
    iteratedFDeriv ℝ 2 (fun q ↦ u (z + q)) w = iteratedFDeriv ℝ 2 u (z + w) := by
  have hpre : IsOpen ((fun q ↦ z + q) ⁻¹' Ω) := hΩ.preimage (continuous_const.add continuous_id)
  have hev : fderiv ℝ (fun q ↦ u (z + q)) =ᶠ[𝓝 w] fun q ↦ fderiv ℝ u (z + q) :=
    Filter.eventuallyEq_of_mem (hpre.mem_nhds hw) fun q hq ↦ fderiv_translate_eq z (hd1 _ hq)
  ext m
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hev.fderiv_eq,
    fderiv_translate_eq z (hd2 _ hw)]

/-- Translation invariance of `HarmonicOnNhd` on an open subset of `ℝ²`. -/
theorem harmonicOnNhd_translate (z : R2) {Ω : Set R2} (hΩ : IsOpen Ω)
    {u : R2 → ℝ} (hu : HarmonicOnNhd u Ω) :
    HarmonicOnNhd (fun w ↦ u (z + w)) ((fun w ↦ z + w) ⁻¹' Ω) := by
  have hd1 : ∀ x ∈ Ω, DifferentiableAt ℝ u x :=
    fun x hx ↦ (hu x hx).1.differentiableAt (by simp)
  have hu_cd2 := harmonicOnNhd_contDiffOn_nat 2 hΩ hu
  have hd2 : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x := fun x hx ↦
    ((hu_cd2.fderiv_of_isOpen hΩ (m := 1) (by norm_num)).differentiableOn
      one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
  intro w hw
  refine ⟨((hu (z + w) hw).1).comp w ((contDiff_const.add contDiff_id).contDiffAt), ?_⟩
  have hnhds1 : (fun q ↦ z + q) ⁻¹' Ω ∈ 𝓝 w :=
    (hΩ.preimage (continuous_const.add continuous_id)).mem_nhds hw
  have hnhds2 : (fun q ↦ z + q) ⁻¹' {x | Δ u x = 0} ∈ 𝓝 w :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (hu (z + w) hw).2
  filter_upwards [hnhds1, hnhds2] with q hqΩ hqΔ
  change Δ (fun r ↦ u (z + r)) q = 0
  have hlap : Δ (fun r ↦ u (z + r)) q = Δ u (z + q) := by
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_two_translate_eq z hΩ hd1 hd2 hqΩ]
  rw [hlap]; exact hqΔ

private lemma boundary_outer_inner_sep (E : HoledDomain) (k : Fin E.n)
    {x y : R2} (hx : x ∈ Metric.sphere E.z₀ E.r₀) (hy : y ∈ Metric.sphere (E.z k) (E.r k)) :
    E.d ≤ dist x y := by
  rw [Metric.mem_sphere] at hx hy
  have htri1 := dist_triangle x y (E.z k)
  have htri2 := dist_triangle x (E.z k) E.z₀
  linarith [holedDomain_center_dist_le E k]

private lemma boundary_inner_inner_sep (E : HoledDomain) {i j : Fin E.n} (hij : i ≠ j)
    {x y : R2} (hx : x ∈ Metric.sphere (E.z i) (E.r i)) (hy : y ∈ Metric.sphere (E.z j) (E.r j)) :
    E.d ≤ dist x y := by
  have h := E.hsep i j hij x (Metric.sphere_subset_closedBall hx) y
    (Metric.sphere_subset_closedBall hy)
  linarith [E.hd_pos]

/-- On `∂B(z₀, r₀)`, `E.boundaryTangentialDeriv g` coincides with `circleArcDeriv E.z₀ E.r₀ g`. -/
theorem boundaryTangentialDeriv_eq_outer (E : HoledDomain) (g : R2 → ℝ)
    {y : R2} (hy : y ∈ Metric.sphere E.z₀ E.r₀) :
    E.boundaryTangentialDeriv g y = circleArcDeriv E.z₀ E.r₀ g y := by
  rw [E.boundaryTangentialDeriv_def, Set.indicator_of_mem hy]
  have hsum : (∑ k : Fin E.n,
      (Metric.sphere (E.z k) (E.r k)).indicator (circleArcDeriv (E.z k) (E.r k) g) y) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun hk ↦ by
      have := boundary_outer_inner_sep E k hy hk; rw [dist_self] at this; linarith [E.hd_pos]) _
  rw [hsum, add_zero]

/-- On `∂B(z_k, r_k)`, `E.boundaryTangentialDeriv g` coincides with
`circleArcDeriv (E.z k) (E.r k) g`. -/
theorem boundaryTangentialDeriv_eq_inner (E : HoledDomain) (g : R2 → ℝ) (k : Fin E.n)
    {y : R2} (hy : y ∈ Metric.sphere (E.z k) (E.r k)) :
    E.boundaryTangentialDeriv g y = circleArcDeriv (E.z k) (E.r k) g y := by
  have hnot0 : y ∉ Metric.sphere E.z₀ E.r₀ := fun h0 ↦ by
    have := boundary_outer_inner_sep E k h0 hy; rw [dist_self] at this; linarith [E.hd_pos]
  rw [E.boundaryTangentialDeriv_def, Set.indicator_of_notMem hnot0, zero_add,
    Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hy _
  · intro j _ hjk
    exact Set.indicator_of_notMem (fun hj ↦ by
      have := boundary_inner_inner_sep E hjk hj hy; rw [dist_self] at this; linarith [E.hd_pos]) _
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma memHolder_boundary_of_circles {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (E : HoledDomain)
    {h : R2 → ℝ} (hm0 : MemHolder α ((Metric.sphere E.z₀ E.r₀).domRestrict h))
    (hmk : ∀ k : Fin E.n, MemHolder α ((Metric.sphere (E.z k) (E.r k)).domRestrict h)) :
    MemHolder α (E.boundary.domRestrict h) ∧ BddAbove ((fun y ↦ ‖h y‖) '' E.boundary) := by
  obtain ⟨B₀, hB₀⟩ := bddAbove_norm_image_of_memHolder Metric.isBounded_sphere hm0
  have hb_k : ∀ k : Fin E.n, ∃ B : ℝ, ∀ y ∈ Metric.sphere (E.z k) (E.r k), ‖h y‖ ≤ B := fun k ↦ by
    obtain ⟨B, hB⟩ := bddAbove_norm_image_of_memHolder Metric.isBounded_sphere (hmk k)
    exact ⟨B, fun y hy ↦ hB ⟨y, hy, rfl⟩⟩
  choose Bk hBk using hb_k
  have hfin_ne : (Finset.univ : Finset (Fin E.n)).Nonempty :=
    ⟨⟨0, E.hn_pos⟩, Finset.mem_univ _⟩
  let B_all : ℝ := max (max B₀ 0) (Finset.univ.sup' hfin_ne Bk)
  have hB_nn : 0 ≤ B_all := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnorm_le : ∀ y ∈ E.boundary, ‖h y‖ ≤ B_all := fun y hy ↦ by
    rw [E.boundary_def] at hy
    rcases hy with hy0 | hyk
    · exact (hB₀ ⟨y, hy0, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · obtain ⟨k, hyk⟩ := mem_iUnion.mp hyk
      exact (hBk k y hyk).trans
        ((Finset.le_sup' Bk (Finset.mem_univ k)).trans (le_max_right _ _))
  let H_all : ℝ := max (holderSeminormOn α h (Metric.sphere E.z₀ E.r₀))
    (Finset.univ.sup' hfin_ne fun k ↦ holderSeminormOn α h (Metric.sphere (E.z k) (E.r k)))
  have hH_nn : 0 ≤ H_all :=
    (holderSeminormOn_nonneg α h _).trans (le_max_left _ _)
  let M : ℝ := max H_all (2 * B_all * E.d ^ (-(α : ℝ)))
  have hM_nn : 0 ≤ M := hH_nn.trans (le_max_left _ _)
  have hfar : ∀ {x y : R2}, x ∈ E.boundary → y ∈ E.boundary → E.d ≤ dist x y →
      dist (h x) (h y) ≤ M * dist x y ^ (α : ℝ) := fun {x y} hx hy hd_le ↦ by
    have hrp : 1 ≤ E.d ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
      have h1 : E.d ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
        Real.rpow_le_rpow E.hd_pos.le hd_le hα0.le
      calc (1 : ℝ) = E.d ^ (-(α : ℝ)) * E.d ^ (α : ℝ) := by
            rw [← Real.rpow_add E.hd_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ E.d ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg E.hd_pos.le _)
    calc dist (h x) (h y) ≤ ‖h x‖ + ‖h y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * B_all := by linarith [hnorm_le x hx, hnorm_le y hy]
      _ ≤ (2 * B_all) * (E.d ^ (-(α : ℝ)) * dist x y ^ (α : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hrp
      _ = (2 * B_all * E.d ^ (-(α : ℝ))) * dist x y ^ (α : ℝ) := by ring
      _ ≤ M * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
  refine ⟨⟨_, holderWith_of_dist_bound hM_nn fun x y ↦ ?_⟩,
    ⟨B_all, by rintro _ ⟨y, hy, rfl⟩; exact hnorm_le y hy⟩⟩
  have hx : x.1 ∈ Metric.sphere E.z₀ E.r₀ ∪ ⋃ k : Fin E.n, Metric.sphere (E.z k) (E.r k) :=
    E.boundary_def ▸ x.2
  have hy : y.1 ∈ Metric.sphere E.z₀ E.r₀ ∪ ⋃ k : Fin E.n, Metric.sphere (E.z k) (E.r k) :=
    E.boundary_def ▸ y.2
  rcases hx with hx0 | hxk <;> rcases hy with hy0 | hyk
  · exact (dist_le_holderSeminormOn hm0 hx0 hy0).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
        (Real.rpow_nonneg dist_nonneg _))
  · obtain ⟨k, hyk⟩ := mem_iUnion.mp hyk
    exact hfar x.2 y.2 (boundary_outer_inner_sep E k hx0 hyk)
  · obtain ⟨k, hxk⟩ := mem_iUnion.mp hxk
    exact hfar x.2 y.2 (dist_comm y.1 x.1 ▸ boundary_outer_inner_sep E k hy0 hxk)
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxk
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyk
    by_cases hij : i = j
    · subst hij
      exact (dist_le_holderSeminormOn (hmk i) hxi hyj).trans
        (mul_le_mul_of_nonneg_right
          ((Finset.le_sup' (fun k ↦ holderSeminormOn α h (Metric.sphere (E.z k) (E.r k)))
            (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_left _ _)))
          (Real.rpow_nonneg dist_nonneg _))
    · exact hfar x.2 y.2 (boundary_inner_inner_sep E hij hxi hyj)

/-- Global `C^{0,α}(∂E)` regularity and boundedness of `g` and `E.boundaryTangentialDeriv g`
on `∂E` deduced from `E.IsBoundaryC1Holder α g`. -/
theorem boundary_c1Holder_props {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {E : HoledDomain} {g : R2 → ℝ} (hg : E.IsBoundaryC1Holder α g) :
    let g' := E.boundaryTangentialDeriv g
    ContinuousOn g E.boundary ∧
    MemHolder α (E.boundary.domRestrict g) ∧
    BddAbove ((fun y ↦ ‖g y‖) '' E.boundary) ∧
    MemHolder α (E.boundary.domRestrict g') ∧
    BddAbove ((fun y ↦ ‖g' y‖) '' E.boundary) := by
  dsimp only
  rw [E.isBoundaryC1Holder_iff] at hg
  have hm_g0 : MemHolder α ((Metric.sphere E.z₀ E.r₀).domRestrict g) :=
    hg.1.memHolder_domRestrict hα1.le E.r₀_pos
  have hm_gk : ∀ k : Fin E.n, MemHolder α ((Metric.sphere (E.z k) (E.r k)).domRestrict g) :=
    fun k ↦ (hg.2 k).memHolder_domRestrict hα1.le (E.r_pos k)
  obtain ⟨hm_g, hbdd_g⟩ := memHolder_boundary_of_circles hα0 E hm_g0 hm_gk
  have hcont_g : ContinuousOn g E.boundary :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hm_g.holderWith.continuous (NNReal.coe_pos.mp hα0))
  have hm_g'0 : MemHolder α
      ((Metric.sphere E.z₀ E.r₀).domRestrict (E.boundaryTangentialDeriv g)) := by
    have heq : (Metric.sphere E.z₀ E.r₀).domRestrict (E.boundaryTangentialDeriv g) =
        (Metric.sphere E.z₀ E.r₀).domRestrict (circleArcDeriv E.z₀ E.r₀ g) :=
      funext fun y ↦ boundaryTangentialDeriv_eq_outer E g y.2
    rw [heq]; exact (isCircleC1Holder_iff _ _ _ _).mp hg.1 |>.2
  have hm_g'k : ∀ k : Fin E.n, MemHolder α
      ((Metric.sphere (E.z k) (E.r k)).domRestrict (E.boundaryTangentialDeriv g)) := fun k ↦ by
    have heq : (Metric.sphere (E.z k) (E.r k)).domRestrict (E.boundaryTangentialDeriv g) =
        (Metric.sphere (E.z k) (E.r k)).domRestrict (circleArcDeriv (E.z k) (E.r k) g) :=
      funext fun y ↦ boundaryTangentialDeriv_eq_inner E g k y.2
    rw [heq]; exact (isCircleC1Holder_iff _ _ _ _).mp (hg.2 k) |>.2
  obtain ⟨hm_g', hbdd_g'⟩ := memHolder_boundary_of_circles hα0 E hm_g'0 hm_g'k
  exact ⟨hcont_g, hm_g, hbdd_g, hm_g', hbdd_g'⟩

/-! ### Hoisted Centered Collar Potentials and `L¹`-to-`C^{2,α}` Collar Estimates -/

private noncomputable def centeredBoundaryGreenPot (R_ker : ℝ) (g₀ : R2 → ℝ) (x : R2) : ℝ :=
  R_ker * ∫ τ in (-Real.pi)..Real.pi,
    g₀ (circleParam 0 R_ker τ) * neumannGreenKernel R_ker x (circleParam 0 R_ker τ)

private noncomputable def centeredVolumeGreenPot (R_ker : ℝ) (f : R2 → ℝ) (x : R2) : ℝ :=
  ∫ y, f y * neumannGreenKernel R_ker x y

private noncomputable def cutoffLaplacianExt (R d : ℝ) (v : R2 → ℝ) : R2 → ℝ :=
  Set.indicator (annulusSet 0 R (R + d)) (Δ (fun x ↦ v x * outerSqCutoff R d x))

private lemma memHolder_cutoffLaplacianExt {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {R d : ℝ} (hd : 0 < d) (hdR : d ≤ R) {v : R2 → ℝ}
    (hv : HarmonicOnNhd v (annulusSet 0 R (R + d))) :
    MemHolder α (cutoffLaplacianExt R d v) := by
  obtain ⟨_, _, hCζ⟩ := exists_sqCutoff_deriv_bound
  obtain ⟨hζ_out_cd, _, hval_lo, hval_hi, _, _⟩ := hCζ hd hdR
  have hzero_lo : ∀ y, ‖y‖ < R + 3 * d / 8 → cutoffLaplacianExt R d v y = 0 := fun y hy ↦ by
    dsimp only [cutoffLaplacianExt]
    by_cases hyΩ : y ∈ annulusSet (0 : R2) R (R + d)
    · rw [Set.indicator_of_mem hyΩ]
      have hev : (fun z ↦ v z * outerSqCutoff R d z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
        rw [(hval_lo z (le_of_lt hz)).1, mul_zero]
      rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds,
          iteratedFDeriv_const_of_ne (c := (0 : ℝ)) (by norm_num : 2 ≠ 0), Pi.zero_apply,
          zero_apply]
    · exact Set.indicator_of_notMem hyΩ _
  have hzero_hi : ∀ y, R + 5 * d / 8 < ‖y‖ → cutoffLaplacianExt R d v y = 0 := fun y hy ↦ by
    dsimp only [cutoffLaplacianExt]
    by_cases hyΩ : y ∈ annulusSet (0 : R2) R (R + d)
    · rw [Set.indicator_of_mem hyΩ]
      have hev : (fun z ↦ v z * outerSqCutoff R d z) =ᶠ[𝓝 y] v := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
        rw [(hval_hi z (le_of_lt hz)).1, mul_one]
      have hlap_eq : Δ (fun z ↦ v z * outerSqCutoff R d z) y = Δ v y := by
        simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds]
      rw [hlap_eq, (hv y hyΩ).2.self_of_nhds, Pi.zero_apply]
    · exact Set.indicator_of_notMem hyΩ _
  have hcpt : HasCompactSupport (cutoffLaplacianExt R d v) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + d))
      fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hy (hzero_hi y (by linarith))
  refine memHolder_of_contDiff_one_compactSupport hα0 hα1
    (contDiff_iff_contDiffAt.mpr fun x ↦ ?_) hcpt
  by_cases hx1 : ‖x‖ < R + 3 * d / 8
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hx1)
        fun y hy ↦ hzero_lo y hy)
  by_cases hx2 : R + 5 * d / 8 < ‖x‖
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx2)
        fun y hy ↦ hzero_hi y hy)
  push Not at hx1 hx2
  have hxΩ : x ∈ annulusSet (0 : R2) R (R + d) :=
    mem_annulusSet_iff.mpr ⟨by rw [dist_zero_right]; linarith, by rw [dist_zero_right]; linarith⟩
  have hv_cd3 := harmonicOnNhd_contDiffOn_nat 3 (isOpen_annulusSet 0 R (R + d)) hv
  have hζ_cd3 : ContDiff ℝ 3 (outerSqCutoff R d) := hζ_out_cd.of_le (by simp)
  have hΔζ_cd1 : ContDiff ℝ 1 (Δ (outerSqCutoff R d)) := hζ_cd3.laplacian (m := 1) (by norm_num)
  have hgradζ_cd1 : ContDiff ℝ 1 (gradient (outerSqCutoff R d)) :=
    (InnerProductSpace.toDual ℝ R2).symm.contDiff.comp (hζ_cd3.fderiv_right (m := 1) (by norm_num))
  have hfv_cd2 : ContDiffOn ℝ 2 (fderiv ℝ v) (annulusSet 0 R (R + d)) :=
    hv_cd3.fderiv_of_isOpen (isOpen_annulusSet 0 R (R + d)) (m := 2) (by norm_num)
  have hform_cd1 : ContDiffOn ℝ 1
      (fun z ↦ v z * Δ (outerSqCutoff R d) z + 2 * fderiv ℝ v z (gradient (outerSqCutoff R d) z))
      (annulusSet 0 R (R + d)) :=
    (hv_cd3.of_le (by norm_num)).mul hΔζ_cd1.contDiffOn |>.add
      (contDiffOn_const.mul ((hfv_cd2.of_le (by norm_num)).clm_apply hgradζ_cd1.contDiffOn))
  have hev_form : cutoffLaplacianExt R d v =ᶠ[𝓝 x]
      fun z ↦ v z * Δ (outerSqCutoff R d) z +
        2 * fderiv ℝ v z (gradient (outerSqCutoff R d) z) := by
    filter_upwards [(isOpen_annulusSet 0 R (R + d)).mem_nhds hxΩ] with z hz
    dsimp only [cutoffLaplacianExt]
    rw [Set.indicator_of_mem hz]
    have hfv_at : ContDiffAt ℝ 2 v z := ((hv z hz).1).of_le (by simp)
    rw [hfv_at.laplacian_fun_mul (hζ_cd3.of_le (by norm_num)).contDiffAt,
      (hv z hz).2.self_of_nhds, Pi.zero_apply, mul_zero, add_zero, inner_gradient_left]
  exact (hform_cd1.contDiffAt ((isOpen_annulusSet 0 R (R + d)).mem_nhds hxΩ)).congr_of_eventuallyEq
    hev_form

/-- Boundary `fderivWithin` transfer from `closure S` to a translated centered collar closure. -/
theorem fderivWithin_collar_translate {z : R2} {R d : ℝ} (hR : 0 < R) (hd : 0 < d)
    {S : Set R2} (hsub : annulusSet z R (R + d) ⊆ S)
    {u : R2 → ℝ} (hu_c1 : ContDiffOn ℝ 1 u (closure S))
    {p₀ : R2} (hp₀ : p₀ ∈ closure (annulusSet 0 R (R + d))) :
    fderivWithin ℝ (fun w ↦ u (z + w)) (closure (annulusSet 0 R (R + d))) p₀ =
      fderivWithin ℝ u (closure S) (z + p₀) := by
  have hmaps : MapsTo (fun w ↦ z + w) (closure (annulusSet 0 R (R + d))) (closure S) := by
    have hsub0 : annulusSet 0 R (R + d) ⊆ (fun w ↦ z + w) ⁻¹' closure S := fun q hq ↦
      subset_closure (hsub (by simpa [annulusSet_preimage_add] using hq))
    intro w hw
    exact closure_minimal hsub0 (isClosed_closure.preimage (by fun_prop)) hw
  have hdiff_u : DifferentiableWithinAt ℝ u (closure S) (z + p₀) :=
    hu_c1.differentiableOn one_ne_zero (z + p₀) (hmaps hp₀)
  have hcomp : HasFDerivWithinAt (fun w ↦ u (z + w))
      ((fderivWithin ℝ u (closure S) (z + p₀)).comp (ContinuousLinearMap.id ℝ R2))
      (closure (annulusSet 0 R (R + d))) p₀ :=
    hdiff_u.hasFDerivWithinAt.comp p₀
      (((hasFDerivAt_id p₀).const_add z).hasFDerivWithinAt) hmaps
  rw [hcomp.fderivWithin (uniqueDiffOn_closure_annulusSet hR (by linarith) p₀ hp₀)]
  ext v; simp

/-- Centered inner-circle collar `C^{2,α}` bounds in terms of boundary `C^{1,α}(∂B_R)` data and
`‖v‖_{L¹(B_{R+d} \ \overline{B_R})}` for `0 < d ≤ R`. -/
theorem centered_inner_collar_c2_l1 {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d : ℝ}, 0 < d → d ≤ R →
      ∀ {g₀ v : R2 → ℝ}, IsCircleC1Holder α 0 R g₀ →
        HarmonicOnNhd v (annulusSet 0 R (R + d)) →
        ContDiffOn ℝ 1 v (closure (annulusSet 0 R (R + d))) →
        (∀ y ∈ Metric.sphere 0 R,
          fderivWithin ℝ v (closure (annulusSet 0 R (R + d))) y (R⁻¹ • y) = g₀ y) →
        let Ω_sub := annulusSet (0 : R2) R (R + d / 3)
        let S_R := Metric.sphere (0 : R2) R
        let I_v := ∫ y in annulusSet (0 : R2) R (R + d), ‖v y‖
        MemHolder α (Ω_sub.domRestrict (fderiv ℝ v)) ∧
        MemHolder α (Ω_sub.domRestrict (iteratedFDeriv ℝ 2 v)) ∧
        supNormOn (fderiv ℝ v) Ω_sub ≤
          C * (supNormOn g₀ S_R + R * d ^ (-4 : ℝ) * I_v +
            R ^ (α : ℝ) * holderSeminormOn α g₀ S_R) ∧
        c1HolderSeminormOn α v Ω_sub ≤
          C * (R ^ (-(α : ℝ)) * supNormOn g₀ S_R + R ^ (2 - (α : ℝ)) * d ^ (-5 : ℝ) * I_v +
            holderSeminormOn α g₀ S_R) ∧
        supNormOn (iteratedFDeriv ℝ 2 v) Ω_sub ≤
          C * (R⁻¹ * supNormOn g₀ S_R + R * d ^ (-5 : ℝ) * I_v +
            R ^ ((α : ℝ) - 1) * holderSeminormOn α g₀ S_R +
            supNormOn (circleArcDeriv 0 R g₀) S_R +
            R ^ (α : ℝ) * holderSeminormOn α (circleArcDeriv 0 R g₀) S_R) ∧
        c2HolderSeminormOn α v Ω_sub ≤
          C * (R ^ (-1 - (α : ℝ)) * supNormOn g₀ S_R + R ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) * I_v +
            R⁻¹ * holderSeminormOn α g₀ S_R +
            R ^ (-(α : ℝ)) * supNormOn (circleArcDeriv 0 R g₀) S_R +
            holderSeminormOn α (circleArcDeriv 0 R g₀) S_R) := by
  obtain ⟨Cζ, hCζ_pos, hCζ⟩ := exists_sqCutoff_deriv_bound
  obtain ⟨C_lap, hC_lap, hlap⟩ := cutoff_laplacian_holder_exterior hα0 hα1 zero_lt_one hCζ_pos
  obtain ⟨C_vol, hC_vol, hvol⟩ := neumann_green_volume_potential_bounds hα0 hα1 zero_lt_one
  obtain ⟨C_bd, hC_bd, hbd⟩ := circle_neumann_green_bounds hα0 hα1
  let C : ℝ := C_bd + 2 * C_vol * C_lap + 1
  have hC_ge_bd : C_bd ≤ C := by dsimp [C]; linarith [mul_pos hC_vol hC_lap]
  have hC_ge_vol1 : C_vol * C_lap ≤ C := by dsimp [C]; linarith [mul_pos hC_vol hC_lap, hC_bd]
  have hC_ge_vol2 : 2 * C_vol * C_lap ≤ C := by dsimp [C]; linarith [hC_bd]
  refine ⟨C, by positivity, fun {R d} hd hdR {g₀ v} hg₀ hv_harm hv_c1 hv_bc ↦ ?_⟩
  dsimp only
  have hR : 0 < R := hd.trans_le hdR
  let Ω := annulusSet (0 : R2) R (R + d)
  let Ω_sub := annulusSet (0 : R2) R (R + d / 3)
  have hΩ_sub : Ω_sub ⊆ Ω := fun x hx ↦ by
    rw [mem_annulusSet_iff] at hx ⊢; exact ⟨hx.1, by linarith [hx.2]⟩
  have hΩ_bdd : Bornology.IsBounded Ω :=
    Metric.isBounded_ball.subset (by dsimp [Ω]; rw [annulusSet_def]; exact sdiff_subset)
  have hΩ_sub_bdd : Bornology.IsBounded Ω_sub := hΩ_bdd.subset hΩ_sub
  have hΩ_sub_ne : Ω_sub.Nonempty := nonempty_annulusSet_plane hR.le (by linarith)
  have hv_int : IntegrableOn v Ω := by
    have hcl_cpt : IsCompact (closure Ω) := by
      rw [closure_annulusSet_eq hR.le (by linarith)]
      exact (isCompact_closedBall 0 (R + d)).diff isOpen_ball
    exact (hv_c1.continuousOn.integrableOn_compact hcl_cpt).mono_set subset_closure
  obtain ⟨hζ_out_cd, hζ_in_cd, hval_lo, hval_hi, hζ_der_out, _⟩ := hCζ hd hdR
  have hf_bnds := hlap hd (by simpa using hdR) hv_harm hv_int (hζ_out_cd.of_le (by simp))
    (fun x hx ↦ (hval_lo x (by rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith)).1)
    (fun x hx ↦ (hval_hi x (by linarith)).1) hζ_der_out
  change Function.support (cutoffLaplacianExt R d v) ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3) ∧
    _ ∧ _ at hf_bnds
  have hf_hol : MemHolder α (cutoffLaplacianExt R d v) :=
    memHolder_cutoffLaplacianExt hα0 hα1 hd hdR hv_harm
  have hreg_bd := regular_circle_neumann_green hα0 hα1 hd hdR hg₀
  have hbnd_bd := hbd hd hdR hg₀
  have hreg_vol := regular_neumann_green_volume_potential hα0 hα1 zero_lt_one hd
    (by simpa using hdR) hf_hol hf_bnds.1
  have hbnd_vol := hvol hd (by simpa using hdR) hf_hol hf_bnds.1
  let c_mean : ℝ := (Real.pi * R ^ 2)⁻¹ * ∫ y in Ω, innerSqCutoff R d y * v y
  have hrepr : ∀ x ∈ Ω_sub, v x = c_mean + (-1) * centeredBoundaryGreenPot R g₀ x +
      1 * centeredVolumeGreenPot R (cutoffLaplacianExt R d v) x := fun x hx ↦ by
    have hxΩ : x ∈ Ω := hΩ_sub hx
    have hrep0 := annulus_neumann_green_repr_inner hR hd hv_harm hv_c1
      (hζ_in_cd.of_le (by simp))
      (fun y hy ↦ (hval_lo y (by linarith)).2)
      (fun y hy ↦ (hval_hi y (by linarith)).2) x hxΩ
    have hx_lo : ‖x‖ ≤ R + 3 * d / 8 := by
      rw [mem_annulusSet_iff, dist_zero_right] at hx; linarith [hx.2]
    have hlhs : innerSqCutoff R d x * v x = v x := by rw [(hval_lo x hx_lo).2, one_mul]
    have hbd_eq : (∫ τ in (-Real.pi)..Real.pi,
        (fderivWithin ℝ (fun y ↦ innerSqCutoff R d y * v y) (closure Ω) (circleParam 0 R τ))
          (R⁻¹ • circleParam 0 R τ) * neumannGreenKernel R x (circleParam 0 R τ)) =
        ∫ τ in (-Real.pi)..Real.pi,
          g₀ (circleParam 0 R τ) * neumannGreenKernel R x (circleParam 0 R τ) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hp_sp : circleParam 0 R τ ∈ Metric.sphere (0 : R2) R :=
        circleParam_mem_sphere 0 hR.le τ
      have hp_lt : ‖circleParam 0 R τ‖ < R + 3 * d / 8 := by
        rw [mem_sphere_zero_iff_norm.mp hp_sp]; linarith
      have hev : (fun y ↦ innerSqCutoff R d y * v y) =ᶠ[𝓝 (circleParam 0 R τ)] v := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hp_lt] with z hz
        rw [(hval_lo z (le_of_lt hz)).2, one_mul]
      rw [(hev.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hev.self_of_nhds,
        hv_bc _ hp_sp]
    have hvol_eq : (∫ y in Ω,
        Δ (fun q ↦ innerSqCutoff R d q * v q) y * neumannGreenKernel R x y) =
        -centeredVolumeGreenPot R (cutoffLaplacianExt R d v) x := by
      have hcongr : EqOn (fun y ↦ Δ (fun q ↦ innerSqCutoff R d q * v q) y *
          neumannGreenKernel R x y)
          (fun y ↦ -(cutoffLaplacianExt R d v y * neumannGreenKernel R x y)) Ω := fun y hy ↦ by
        dsimp only [cutoffLaplacianExt]
        rw [Set.indicator_of_mem hy]
        let w₁ : R2 → ℝ := fun q ↦ innerSqCutoff R d q * v q
        let w₂ : R2 → ℝ := fun q ↦ v q * outerSqCutoff R d q
        have hw1_cd : ContDiffAt ℝ 2 w₁ y :=
          (hζ_in_cd.contDiffAt.of_le (by simp)).mul ((hv_harm y hy).1.of_le (by simp))
        have hw2_cd : ContDiffAt ℝ 2 w₂ y :=
          ((hv_harm y hy).1.of_le (by simp)).mul (hζ_out_cd.contDiffAt.of_le (by simp))
        have hsum : w₁ + w₂ = v := by ext q; dsimp [w₁, w₂, innerSqCutoff]; ring
        have hΔ_add : Δ w₁ y + Δ w₂ y = 0 := by
          have hv0 : Δ v y = 0 := (hv_harm y hy).2.self_of_nhds
          rw [← hsum] at hv0
          simpa only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, Pi.add_apply,
            iteratedFDeriv_add_apply hw1_cd hw2_cd, add_apply, Finset.sum_add_distrib] using hv0
        change Δ w₁ y * neumannGreenKernel R x y = -(Δ w₂ y * neumannGreenKernel R x y)
        linear_combination neumannGreenKernel R x y * hΔ_add
      have hind_eq : (∫ y in Ω, cutoffLaplacianExt R d v y * neumannGreenKernel R x y) =
          centeredVolumeGreenPot R (cutoffLaplacianExt R d v) x := by
        dsimp only [Ω, centeredVolumeGreenPot, cutoffLaplacianExt]
        rw [← integral_indicator (isOpen_annulusSet 0 R (R + d)).measurableSet]
        congr 1; ext y
        by_cases hy : y ∈ annulusSet (0 : R2) R (R + d)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
      rw [setIntegral_congr_fun (isOpen_annulusSet 0 R (R + d)).measurableSet hcongr,
        integral_neg, hind_eq]
    have hrep0' : innerSqCutoff R d x * v x =
        ((Real.pi * R ^ 2)⁻¹ * ∫ y in Ω, innerSqCutoff R d y * v y) -
          R * (∫ τ in (-Real.pi)..Real.pi,
            (fderivWithin ℝ (fun y ↦ innerSqCutoff R d y * v y) (closure Ω) (circleParam 0 R τ))
              (R⁻¹ • circleParam 0 R τ) * neumannGreenKernel R x (circleParam 0 R τ)) -
          ∫ y in Ω, Δ (fun q ↦ innerSqCutoff R d q * v q) y * neumannGreenKernel R x y := hrep0
    rw [hlhs, hbd_eq, hvol_eq] at hrep0'
    dsimp only [c_mean, centeredBoundaryGreenPot]
    linarith [hrep0']
  obtain ⟨hreg_comb, hcomb⟩ := c2_linear_comb_on_open (isOpen_annulusSet 0 R (R + d / 3))
    hΩ_sub_ne hΩ_sub_bdd hrepr
    (fun x hx ↦ hreg_bd.1 x (hΩ_sub hx)) (fun x hx ↦ hreg_bd.2.1 x (hΩ_sub hx))
    (holderSeminormOn_mono hΩ_sub hreg_bd.2.2.1).1
    (holderSeminormOn_mono hΩ_sub hreg_bd.2.2.2).1
    (fun x hx ↦ hreg_vol.1 x (hΩ_sub hx)) (fun x hx ↦ hreg_vol.2.1 x (hΩ_sub hx))
    (holderSeminormOn_mono hΩ_sub hreg_vol.2.2.1).1
    (holderSeminormOn_mono hΩ_sub hreg_vol.2.2.2).1
  have hb_bd1 := (supNormOn_mono hΩ_sub_ne hΩ_sub
    (bddAbove_norm_image_of_memHolder hΩ_bdd hreg_bd.2.2.1)).trans hbnd_bd.1
  have hb_bd2 := ((c1HolderSeminormOn_def α (centeredBoundaryGreenPot R g₀) Ω_sub).trans_le
    (holderSeminormOn_mono hΩ_sub hreg_bd.2.2.1).2).trans
      ((c1HolderSeminormOn_def α (centeredBoundaryGreenPot R g₀) Ω).symm.trans_le hbnd_bd.2.1)
  have hb_bd3 := (supNormOn_mono hΩ_sub_ne hΩ_sub
    (bddAbove_norm_image_of_memHolder hΩ_bdd hreg_bd.2.2.2)).trans hbnd_bd.2.2.1
  have hb_bd4 := ((c2HolderSeminormOn_def α (centeredBoundaryGreenPot R g₀) Ω_sub).trans_le
    (holderSeminormOn_mono hΩ_sub hreg_bd.2.2.2).2).trans
      ((c2HolderSeminormOn_def α (centeredBoundaryGreenPot R g₀) Ω).symm.trans_le hbnd_bd.2.2.2)
  have hb_vol1 := (supNormOn_mono hΩ_sub_ne hΩ_sub
    (bddAbove_norm_image_of_memHolder hΩ_bdd hreg_vol.2.2.1)).trans hbnd_vol.1
  have hb_vol2 := ((c1HolderSeminormOn_def α
    (centeredVolumeGreenPot R (cutoffLaplacianExt R d v)) Ω_sub).trans_le
      (holderSeminormOn_mono hΩ_sub hreg_vol.2.2.1).2).trans
        ((c1HolderSeminormOn_def α
          (centeredVolumeGreenPot R (cutoffLaplacianExt R d v)) Ω).symm.trans_le hbnd_vol.2.1)
  have hb_vol3 := (supNormOn_mono hΩ_sub_ne hΩ_sub
    (bddAbove_norm_image_of_memHolder hΩ_bdd hreg_vol.2.2.2)).trans hbnd_vol.2.2.1
  have hb_vol4 := ((c2HolderSeminormOn_def α
    (centeredVolumeGreenPot R (cutoffLaplacianExt R d v)) Ω_sub).trans_le
      (holderSeminormOn_mono hΩ_sub hreg_vol.2.2.2).2).trans
        ((c2HolderSeminormOn_def α
          (centeredVolumeGreenPot R (cutoffLaplacianExt R d v)) Ω).symm.trans_le hbnd_vol.2.2.2)
  have hI_nn : 0 ≤ ∫ z in Ω, ‖v z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hsup_g_nn : 0 ≤ supNormOn g₀ (Metric.sphere 0 R) :=
    supNormOn_nonneg (sphere_nonempty_of_nonneg 0 hR.le)
  have hhol_g_nn : 0 ≤ holderSeminormOn α g₀ (Metric.sphere 0 R) := holderSeminormOn_nonneg _ _ _
  have hsup_dg_nn : 0 ≤ supNormOn (circleArcDeriv 0 R g₀) (Metric.sphere 0 R) :=
    supNormOn_nonneg (sphere_nonempty_of_nonneg 0 hR.le)
  have hhol_dg_nn : 0 ≤ holderSeminormOn α (circleArcDeriv 0 R g₀) (Metric.sphere 0 R) :=
    holderSeminormOn_nonneg _ _ _
  have hd_add : ∀ a b : ℝ, d ^ a * d ^ b = d ^ (a + b) := fun a b ↦ (Real.rpow_add hd a b).symm
  have hR_add : ∀ a b : ℝ, R ^ a * R ^ b = R ^ (a + b) := fun a b ↦ (Real.rpow_add hR a b).symm
  have hv1 : supNormOn (fderiv ℝ (centeredVolumeGreenPot R (cutoffLaplacianExt R d v))) Ω_sub ≤
      C * (R * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖) :=
    (hb_vol1.trans ((mul_le_mul_of_nonneg_left hf_bnds.2.1 (by positivity)).trans_eq
      (by ring))).trans (mul_le_mul_of_nonneg_right hC_ge_vol1 (by positivity))
  have hv2 : c1HolderSeminormOn α (centeredVolumeGreenPot R (cutoffLaplacianExt R d v)) Ω_sub ≤
      C * (R ^ (2 - (α : ℝ)) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖) := by
    have hp : d ^ (-1 : ℝ) * d ^ (-4 : ℝ) = d ^ (-5 : ℝ) := by rw [hd_add]; norm_num
    exact (hb_vol2.trans ((mul_le_mul_of_nonneg_left hf_bnds.2.1 (by positivity)).trans_eq
      (by linear_combination C_vol * C_lap * R ^ (2 - (α : ℝ)) * (∫ z in Ω, ‖v z‖) * hp))).trans
      (mul_le_mul_of_nonneg_right hC_ge_vol1 (by positivity))
  have hv3 : supNormOn (iteratedFDeriv ℝ 2
      (centeredVolumeGreenPot R (cutoffLaplacianExt R d v))) Ω_sub ≤
      C * (R * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖) := by
    have ht1 : R * d ^ (-1 : ℝ) * supNormOn (cutoffLaplacianExt R d v) Set.univ ≤
        C_lap * R * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by
      have hp : d ^ (-1 : ℝ) * d ^ (-4 : ℝ) = d ^ (-5 : ℝ) := by rw [hd_add]; norm_num
      exact (mul_le_mul_of_nonneg_left hf_bnds.2.1 (by positivity)).trans_eq
        (by linear_combination C_lap * R * (∫ z in Ω, ‖v z‖) * hp)
    have ht2 : R ^ (α : ℝ) * holderSeminormOn α (cutoffLaplacianExt R d v) Set.univ ≤
        C_lap * R * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by
      have hp : R ^ (α : ℝ) * R ^ (1 - (α : ℝ)) = R := by
        rw [hR_add, add_sub_cancel, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left hf_bnds.2.2 (by positivity)).trans_eq
        (by linear_combination C_lap * d ^ (-5 : ℝ) * (∫ z in Ω, ‖v z‖) * hp)
    exact (hb_vol3.trans ((mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC_vol.le).trans_eq
      (by ring))).trans (mul_le_mul_of_nonneg_right hC_ge_vol2 (by positivity))
  have hv4 : c2HolderSeminormOn α (centeredVolumeGreenPot R (cutoffLaplacianExt R d v)) Ω_sub ≤
      C * (R ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) * ∫ z in Ω, ‖v z‖) := by
    have ht1 : R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * supNormOn (cutoffLaplacianExt R d v) Set.univ ≤
        C_lap * R ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) * ∫ z in Ω, ‖v z‖ := by
      have hp : d ^ (-2 : ℝ) * d ^ (-4 : ℝ) = d ^ (-6 : ℝ) := by rw [hd_add]; norm_num
      exact (mul_le_mul_of_nonneg_left hf_bnds.2.1 (by positivity)).trans_eq
        (by linear_combination C_lap * R ^ (2 - (α : ℝ)) * (∫ z in Ω, ‖v z‖) * hp)
    have ht2 : holderSeminormOn α (cutoffLaplacianExt R d v) Set.univ ≤
        C_lap * R ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) * ∫ z in Ω, ‖v z‖ := by
      have hscale : 1 ≤ R * d ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hd]; exact hdR
      have hp : R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ) ≤ R ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) := by
        calc R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ)
            ≤ (R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ)) * (R * d ^ (-1 : ℝ)) :=
              le_mul_of_one_le_right (by positivity) hscale
          _ = (R ^ (1 - (α : ℝ)) * R ^ (1 : ℝ)) * (d ^ (-5 : ℝ) * d ^ (-1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = R ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) := by
              rw [hR_add, hd_add]; congr 2 <;> ring
      exact hf_bnds.2.2.trans (by
        calc C_lap * R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖
            = C_lap * (R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ)) * ∫ z in Ω, ‖v z‖ := by ring
          _ ≤ C_lap * (R ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ)) * ∫ z in Ω, ‖v z‖ := by gcongr
          _ = C_lap * R ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) * ∫ z in Ω, ‖v z‖ := by ring)
    exact (hb_vol4.trans ((mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC_vol.le).trans_eq
      (by ring))).trans (mul_le_mul_of_nonneg_right hC_ge_vol2 (by positivity))
  refine ⟨hreg_comb.2.2.1, hreg_comb.2.2.2, ?_, ?_, ?_, ?_⟩
  · have h := hcomb.1; rw [abs_neg, abs_one, one_mul, one_mul] at h
    exact (h.trans (add_le_add
      (hb_bd1.trans (mul_le_mul_of_nonneg_right hC_ge_bd (by positivity))) hv1)).trans_eq (by ring)
  · have h := hcomb.2.1; rw [abs_neg, abs_one, one_mul, one_mul] at h
    exact (h.trans (add_le_add
      (hb_bd2.trans (mul_le_mul_of_nonneg_right hC_ge_bd (by positivity))) hv2)).trans_eq (by ring)
  · have h := hcomb.2.2.1; rw [abs_neg, abs_one, one_mul, one_mul] at h
    exact (h.trans (add_le_add
      (hb_bd3.trans (mul_le_mul_of_nonneg_right hC_ge_bd (by positivity))) hv3)).trans_eq (by ring)
  · have h := hcomb.2.2.2; rw [abs_neg, abs_one, one_mul, one_mul] at h
    exact (h.trans (add_le_add
      (hb_bd4.trans (mul_le_mul_of_nonneg_right hC_ge_bd (by positivity))) hv4)).trans_eq (by ring)

/-- Centered outer-circle collar `C^{2,α}` bounds in terms of boundary `C^{1,α}(∂B_{r₀})` data and
`‖v‖_{L¹(B_{r₀} \ \overline{B_{r₀ - d}})}` for `0 < d` and `2 d ≤ r₀`. -/
theorem centered_outer_collar_c2_l1 {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r₀ d : ℝ}, 0 < d → 2 * d ≤ r₀ →
      ∀ {g₀ v : R2 → ℝ}, IsCircleC1Holder α 0 r₀ g₀ →
        HarmonicOnNhd v (annulusSet 0 (r₀ - d) r₀) →
        ContDiffOn ℝ 1 v (closure (annulusSet 0 (r₀ - d) r₀)) →
        (∀ y ∈ Metric.sphere 0 r₀,
          fderivWithin ℝ v (closure (annulusSet 0 (r₀ - d) r₀)) y (r₀⁻¹ • y) = g₀ y) →
        let Ω_sub := annulusSet (0 : R2) (r₀ - d / 3) r₀
        let S_r₀ := Metric.sphere (0 : R2) r₀
        let I_v := ∫ y in annulusSet (0 : R2) (r₀ - d) r₀, ‖v y‖
        MemHolder α (Ω_sub.domRestrict (fderiv ℝ v)) ∧
        MemHolder α (Ω_sub.domRestrict (iteratedFDeriv ℝ 2 v)) ∧
        supNormOn (fderiv ℝ v) Ω_sub ≤
          C * (supNormOn g₀ S_r₀ + r₀ * d ^ (-4 : ℝ) * I_v +
            r₀ ^ (α : ℝ) * holderSeminormOn α g₀ S_r₀) ∧
        c1HolderSeminormOn α v Ω_sub ≤
          C * (r₀ ^ (-(α : ℝ)) * supNormOn g₀ S_r₀ + r₀ ^ (2 - (α : ℝ)) * d ^ (-5 : ℝ) * I_v +
            holderSeminormOn α g₀ S_r₀) ∧
        supNormOn (iteratedFDeriv ℝ 2 v) Ω_sub ≤
          C * (r₀⁻¹ * supNormOn g₀ S_r₀ + r₀ * d ^ (-5 : ℝ) * I_v +
            r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g₀ S_r₀ +
            supNormOn (circleArcDeriv 0 r₀ g₀) S_r₀ +
            r₀ ^ (α : ℝ) * holderSeminormOn α (circleArcDeriv 0 r₀ g₀) S_r₀) ∧
        c2HolderSeminormOn α v Ω_sub ≤
          C * (r₀ ^ (-1 - (α : ℝ)) * supNormOn g₀ S_r₀ + r₀ ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) * I_v +
            r₀⁻¹ * holderSeminormOn α g₀ S_r₀ +
            r₀ ^ (-(α : ℝ)) * supNormOn (circleArcDeriv 0 r₀ g₀) S_r₀ +
            holderSeminormOn α (circleArcDeriv 0 r₀ g₀) S_r₀) := by
  obtain ⟨Cζ, hCζ_pos, hCζ⟩ := exists_sqCutoff_deriv_bound
  obtain ⟨C_lap, hC_lap, hlap⟩ := cutoff_laplacian_holder_exterior hα0 hα1 zero_lt_one hCζ_pos
  obtain ⟨C_vol, hC_vol, hvol⟩ := neumann_green_volume_potential_bounds_outer hα0 hα1 zero_lt_one
  obtain ⟨C_bd, hC_bd, hbd⟩ := circle_neumann_green_bounds_interior hα0 hα1
  let C : ℝ := C_bd + 2 * C_vol * C_lap + 1
  have hC_ge_bd : C_bd ≤ C := by dsimp [C]; linarith [mul_pos hC_vol hC_lap]
  have hC_ge_vol1 : C_vol * C_lap ≤ C := by dsimp [C]; linarith [mul_pos hC_vol hC_lap, hC_bd]
  have hC_ge_vol2 : 2 * C_vol * C_lap ≤ C := by dsimp [C]; linarith [hC_bd]
  refine ⟨C, by positivity, fun {r₀ d} hd hdr₀ {g₀ v} hg₀ hv_harm hv_c1 hv_bc ↦ ?_⟩
  dsimp only
  let R : ℝ := r₀ - d
  have hdR : d ≤ R := by dsimp [R]; linarith
  have hR : 0 < R := hd.trans_le hdR
  have hr₀_pos : 0 < r₀ := by linarith
  have hR_add_d : R + d = r₀ := sub_add_cancel r₀ d
  have hv_harm' : HarmonicOnNhd v (annulusSet 0 R (R + d)) := hR_add_d.symm ▸ hv_harm
  have hv_c1' : ContDiffOn ℝ 1 v (closure (annulusSet 0 R (R + d))) := hR_add_d.symm ▸ hv_c1
  let Ω := annulusSet (0 : R2) R (R + d)
  let Ω_sub := annulusSet (0 : R2) (r₀ - d / 3) r₀
  have hΩ_sub : Ω_sub ⊆ Ω := fun x hx ↦ by
    rw [mem_annulusSet_iff] at hx ⊢; dsimp [R]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hΩ_bdd : Bornology.IsBounded Ω :=
    Metric.isBounded_ball.subset (by dsimp [Ω]; rw [annulusSet_def]; exact sdiff_subset)
  have hΩ_sub_bdd : Bornology.IsBounded Ω_sub := hΩ_bdd.subset hΩ_sub
  have hΩ_sub_ne : Ω_sub.Nonempty := nonempty_annulusSet_plane (by linarith) (by linarith)
  have hv_int : IntegrableOn v Ω := by
    have hcl_cpt : IsCompact (closure Ω) := by
      rw [closure_annulusSet_eq hR.le (by linarith)]
      exact (isCompact_closedBall 0 (R + d)).diff isOpen_ball
    exact (hv_c1'.continuousOn.integrableOn_compact hcl_cpt).mono_set subset_closure
  obtain ⟨hζ_out_cd, _, hval_lo, hval_hi, hζ_der_out, _⟩ := hCζ hd hdR
  have hf_bnds := hlap hd (by simpa using hdR) hv_harm' hv_int (hζ_out_cd.of_le (by simp))
    (fun x hx ↦ (hval_lo x (by rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith)).1)
    (fun x hx ↦ (hval_hi x (by linarith)).1) hζ_der_out
  change Function.support (cutoffLaplacianExt R d v) ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3) ∧
    _ ∧ _ at hf_bnds
  have hf_hol : MemHolder α (cutoffLaplacianExt R d v) :=
    memHolder_cutoffLaplacianExt hα0 hα1 hd hdR hv_harm'
  have hreg_bd := regular_circle_neumann_green_interior hα0 hα1 hd (by linarith) hg₀
  have hbnd_bd := hbd hd (by linarith) hg₀
  have hreg_vol := regular_neumann_green_volume_potential_outer hα0 hα1 zero_lt_one hd
    (by simpa using hdR) hf_hol hf_bnds.1
  have hbnd_vol := hvol hd (by simpa using hdR) hf_hol hf_bnds.1
  let c_mean : ℝ := (Real.pi * (R + d) ^ 2)⁻¹ * ∫ y in Ω, outerSqCutoff R d y * v y
  have hrepr : ∀ x ∈ Ω_sub, v x = c_mean + 1 * centeredBoundaryGreenPot r₀ g₀ x +
      (-1) * centeredVolumeGreenPot (R + d) (cutoffLaplacianExt R d v) x := fun x hx ↦ by
    have hxΩ : x ∈ Ω := hΩ_sub hx
    have hrep0 := annulus_neumann_green_repr_outer hR hd hv_harm' hv_c1'
      (hζ_out_cd.of_le (by simp))
      (fun y hy ↦ (hval_lo y (by linarith)).1)
      (fun y hy ↦ (hval_hi y (by linarith)).1) x hxΩ
    have hx_hi : R + 5 * d / 8 ≤ ‖x‖ := by
      rw [mem_annulusSet_iff, dist_zero_right] at hx; dsimp [R]; linarith [hx.1]
    have hlhs : outerSqCutoff R d x * v x = v x := by rw [(hval_hi x hx_hi).1, one_mul]
    have hbd_eq : (∫ τ in (-Real.pi)..Real.pi,
        (fderivWithin ℝ (fun y ↦ outerSqCutoff R d y * v y) (closure Ω)
          (circleParam 0 (R + d) τ)) ((R + d)⁻¹ • circleParam 0 (R + d) τ) *
          neumannGreenKernel (R + d) x (circleParam 0 (R + d) τ)) =
        ∫ τ in (-Real.pi)..Real.pi,
          g₀ (circleParam 0 r₀ τ) * neumannGreenKernel r₀ x (circleParam 0 r₀ τ) := by
      rw [hR_add_d]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hp_sp : circleParam 0 r₀ τ ∈ Metric.sphere (0 : R2) r₀ :=
        circleParam_mem_sphere 0 hr₀_pos.le τ
      have hp_gt : R + 5 * d / 8 < ‖circleParam 0 r₀ τ‖ := by
        rw [mem_sphere_zero_iff_norm.mp hp_sp]; dsimp [R]; linarith
      have hev : (fun y ↦ outerSqCutoff R d y * v y) =ᶠ[𝓝 (circleParam 0 r₀ τ)] v := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp_gt] with z hz
        rw [(hval_hi z (le_of_lt hz)).1, one_mul]
      rw [(hev.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hev.self_of_nhds]
      have hcl_eq : closure Ω = closure (annulusSet (0 : R2) (r₀ - d) r₀) := by
        dsimp [Ω]; rw [hR_add_d]
      rw [hcl_eq, hv_bc _ hp_sp]
    have hvol_eq : (∫ y in Ω,
        Δ (fun q ↦ outerSqCutoff R d q * v q) y * neumannGreenKernel (R + d) x y) =
        centeredVolumeGreenPot (R + d) (cutoffLaplacianExt R d v) x := by
      dsimp only [Ω, centeredVolumeGreenPot, cutoffLaplacianExt]
      rw [← integral_indicator (isOpen_annulusSet 0 R (R + d)).measurableSet]
      congr 1; ext y
      by_cases hy : y ∈ annulusSet (0 : R2) R (R + d)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        simp only [mul_comm (outerSqCutoff R d _)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
    have hrep0' : outerSqCutoff R d x * v x =
        ((Real.pi * (R + d) ^ 2)⁻¹ * ∫ y in Ω, outerSqCutoff R d y * v y) +
          (R + d) * (∫ τ in (-Real.pi)..Real.pi,
            (fderivWithin ℝ (fun y ↦ outerSqCutoff R d y * v y) (closure Ω)
              (circleParam 0 (R + d) τ)) ((R + d)⁻¹ • circleParam 0 (R + d) τ) *
              neumannGreenKernel (R + d) x (circleParam 0 (R + d) τ)) -
          ∫ y in Ω, Δ (fun q ↦ outerSqCutoff R d q * v q) y * neumannGreenKernel (R + d) x y :=
      hrep0
    rw [hlhs, hbd_eq, hvol_eq] at hrep0'
    have hr₀_mul : (R + d) * (∫ τ in (-Real.pi)..Real.pi,
        g₀ (circleParam 0 r₀ τ) * neumannGreenKernel r₀ x (circleParam 0 r₀ τ)) =
        centeredBoundaryGreenPot r₀ g₀ x := by
      rw [hR_add_d]; rfl
    rw [hr₀_mul] at hrep0'
    dsimp only [c_mean]
    linarith [hrep0']
  obtain ⟨hreg_comb, hcomb⟩ := c2_linear_comb_on_open (isOpen_annulusSet 0 (r₀ - d / 3) r₀)
    hΩ_sub_ne hΩ_sub_bdd hrepr
    hreg_bd.1 hreg_bd.2.1 hreg_bd.2.2.1 hreg_bd.2.2.2
    (fun x hx ↦ hreg_vol.1 x (hΩ_sub hx)) (fun x hx ↦ hreg_vol.2.1 x (hΩ_sub hx))
    (holderSeminormOn_mono hΩ_sub hreg_vol.2.2.1).1
    (holderSeminormOn_mono hΩ_sub hreg_vol.2.2.2).1
  have hb_vol1 := (supNormOn_mono hΩ_sub_ne hΩ_sub
    (bddAbove_norm_image_of_memHolder hΩ_bdd hreg_vol.2.2.1)).trans hbnd_vol.1
  have hb_vol2 := ((c1HolderSeminormOn_def α
    (centeredVolumeGreenPot (R + d) (cutoffLaplacianExt R d v)) Ω_sub).trans_le
      (holderSeminormOn_mono hΩ_sub hreg_vol.2.2.1).2).trans
        ((c1HolderSeminormOn_def α
          (centeredVolumeGreenPot (R + d) (cutoffLaplacianExt R d v)) Ω).symm.trans_le hbnd_vol.2.1)
  have hb_vol3 := (supNormOn_mono hΩ_sub_ne hΩ_sub
    (bddAbove_norm_image_of_memHolder hΩ_bdd hreg_vol.2.2.2)).trans hbnd_vol.2.2.1
  have hb_vol4 := ((c2HolderSeminormOn_def α
    (centeredVolumeGreenPot (R + d) (cutoffLaplacianExt R d v)) Ω_sub).trans_le
      (holderSeminormOn_mono hΩ_sub hreg_vol.2.2.2).2).trans
        ((c2HolderSeminormOn_def α
          (centeredVolumeGreenPot (R + d) (cutoffLaplacianExt R d v)) Ω).symm.trans_le
            hbnd_vol.2.2.2)
  have hI_eq : (∫ z in Ω, ‖v z‖) = ∫ z in annulusSet (0 : R2) (r₀ - d) r₀, ‖v z‖ := by
    dsimp [Ω]; rw [hR_add_d]
  have hI_nn : 0 ≤ ∫ z in Ω, ‖v z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hR_le_r₀ : R ≤ r₀ := by dsimp [R]; linarith
  have hd_add : ∀ a b : ℝ, d ^ a * d ^ b = d ^ (a + b) := fun a b ↦ (Real.rpow_add hd a b).symm
  have hR_add : ∀ a b : ℝ, R ^ a * R ^ b = R ^ (a + b) := fun a b ↦ (Real.rpow_add hR a b).symm
  have hv1 :
      supNormOn (fderiv ℝ (centeredVolumeGreenPot (R + d) (cutoffLaplacianExt R d v))) Ω_sub ≤
        C * (r₀ * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖) := by
    have hstep :
        supNormOn (fderiv ℝ (centeredVolumeGreenPot (R + d) (cutoffLaplacianExt R d v))) Ω_sub ≤
          C_vol * C_lap * (r₀ * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖) := by
      refine hb_vol1.trans ((mul_le_mul_of_nonneg_left hf_bnds.2.1 (by positivity)).trans ?_)
      calc C_vol * R * (C_lap * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖)
          = C_vol * C_lap * (R * (d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖)) := by ring
        _ ≤ C_vol * C_lap * (r₀ * (d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖)) := by gcongr
        _ = C_vol * C_lap * (r₀ * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖) := by ring
    exact hstep.trans (mul_le_mul_of_nonneg_right hC_ge_vol1 (by positivity))
  have hv2 :
      c1HolderSeminormOn α (centeredVolumeGreenPot (R + d) (cutoffLaplacianExt R d v)) Ω_sub ≤
        C * (r₀ ^ (2 - (α : ℝ)) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖) := by
    have hR2 : R ^ (2 - (α : ℝ)) ≤ r₀ ^ (2 - (α : ℝ)) :=
      Real.rpow_le_rpow hR.le hR_le_r₀ (by linarith)
    have hp : d ^ (-1 : ℝ) * d ^ (-4 : ℝ) = d ^ (-5 : ℝ) := by rw [hd_add]; norm_num
    have hstep :
        c1HolderSeminormOn α (centeredVolumeGreenPot (R + d) (cutoffLaplacianExt R d v)) Ω_sub ≤
          C_vol * C_lap * (r₀ ^ (2 - (α : ℝ)) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖) := by
      refine hb_vol2.trans ((mul_le_mul_of_nonneg_left hf_bnds.2.1 (by positivity)).trans ?_)
      calc C_vol * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * (C_lap * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖)
          = C_vol * C_lap * (R ^ (2 - (α : ℝ)) * (d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖)) := by
            linear_combination C_vol * C_lap * R ^ (2 - (α : ℝ)) * (∫ z in Ω, ‖v z‖) * hp
        _ ≤ C_vol * C_lap * (r₀ ^ (2 - (α : ℝ)) * (d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖)) := by gcongr
        _ = C_vol * C_lap * (r₀ ^ (2 - (α : ℝ)) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖) := by ring
    exact hstep.trans (mul_le_mul_of_nonneg_right hC_ge_vol1 (by positivity))
  have hv3 : supNormOn (iteratedFDeriv ℝ 2
      (centeredVolumeGreenPot (R + d) (cutoffLaplacianExt R d v))) Ω_sub ≤
      C * (r₀ * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖) := by
    have ht1 : R * d ^ (-1 : ℝ) * supNormOn (cutoffLaplacianExt R d v) Set.univ ≤
        C_lap * r₀ * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by
      have hp : d ^ (-1 : ℝ) * d ^ (-4 : ℝ) = d ^ (-5 : ℝ) := by rw [hd_add]; norm_num
      refine (mul_le_mul_of_nonneg_left hf_bnds.2.1 (by positivity)).trans ?_
      calc R * d ^ (-1 : ℝ) * (C_lap * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖)
          = C_lap * (R * (d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖)) := by
            linear_combination C_lap * R * (∫ z in Ω, ‖v z‖) * hp
        _ ≤ C_lap * (r₀ * (d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖)) := by gcongr
        _ = C_lap * r₀ * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by ring
    have ht2 : R ^ (α : ℝ) * holderSeminormOn α (cutoffLaplacianExt R d v) Set.univ ≤
        C_lap * r₀ * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by
      have hp : R ^ (α : ℝ) * R ^ (1 - (α : ℝ)) = R := by
        rw [hR_add, add_sub_cancel, Real.rpow_one]
      refine (mul_le_mul_of_nonneg_left hf_bnds.2.2 (by positivity)).trans ?_
      calc R ^ (α : ℝ) * (C_lap * R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖)
          = C_lap * (R * (d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖)) := by
            linear_combination C_lap * d ^ (-5 : ℝ) * (∫ z in Ω, ‖v z‖) * hp
        _ ≤ C_lap * (r₀ * (d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖)) := by gcongr
        _ = C_lap * r₀ * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by ring
    exact (hb_vol3.trans ((mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC_vol.le).trans_eq
      (by ring))).trans (mul_le_mul_of_nonneg_right hC_ge_vol2 (by positivity))
  have hv4 : c2HolderSeminormOn α
      (centeredVolumeGreenPot (R + d) (cutoffLaplacianExt R d v)) Ω_sub ≤
      C * (r₀ ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) * ∫ z in Ω, ‖v z‖) := by
    have hR2 : R ^ (2 - (α : ℝ)) ≤ r₀ ^ (2 - (α : ℝ)) :=
      Real.rpow_le_rpow hR.le hR_le_r₀ (by linarith)
    have ht1 : R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * supNormOn (cutoffLaplacianExt R d v) Set.univ ≤
        C_lap * r₀ ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) * ∫ z in Ω, ‖v z‖ := by
      have hp : d ^ (-2 : ℝ) * d ^ (-4 : ℝ) = d ^ (-6 : ℝ) := by rw [hd_add]; norm_num
      refine (mul_le_mul_of_nonneg_left hf_bnds.2.1 (by positivity)).trans ?_
      calc R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * (C_lap * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖)
          = C_lap * (R ^ (2 - (α : ℝ)) * (d ^ (-6 : ℝ) * ∫ z in Ω, ‖v z‖)) := by
            linear_combination C_lap * R ^ (2 - (α : ℝ)) * (∫ z in Ω, ‖v z‖) * hp
        _ ≤ C_lap * (r₀ ^ (2 - (α : ℝ)) * (d ^ (-6 : ℝ) * ∫ z in Ω, ‖v z‖)) := by gcongr
        _ = C_lap * r₀ ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) * ∫ z in Ω, ‖v z‖ := by ring
    have ht2 : holderSeminormOn α (cutoffLaplacianExt R d v) Set.univ ≤
        C_lap * r₀ ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) * ∫ z in Ω, ‖v z‖ := by
      have hscale : 1 ≤ R * d ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hd]; exact hdR
      have hp : R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ) ≤ r₀ ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) := by
        calc R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ)
            ≤ (R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ)) * (R * d ^ (-1 : ℝ)) :=
              le_mul_of_one_le_right (by positivity) hscale
          _ = (R ^ (1 - (α : ℝ)) * R ^ (1 : ℝ)) * (d ^ (-5 : ℝ) * d ^ (-1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = R ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) := by
              rw [hR_add, hd_add]; congr 2 <;> ring
          _ ≤ r₀ ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) := by gcongr
      exact hf_bnds.2.2.trans (by
        calc C_lap * R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖
            = C_lap * (R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ)) * ∫ z in Ω, ‖v z‖ := by ring
          _ ≤ C_lap * (r₀ ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ)) * ∫ z in Ω, ‖v z‖ := by gcongr
          _ = C_lap * r₀ ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) * ∫ z in Ω, ‖v z‖ := by ring)
    exact (hb_vol4.trans ((mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC_vol.le).trans_eq
      (by ring))).trans (mul_le_mul_of_nonneg_right hC_ge_vol2 (by positivity))
  have hsup_g_nn : 0 ≤ supNormOn g₀ (Metric.sphere 0 r₀) :=
    supNormOn_nonneg (sphere_nonempty_of_nonneg 0 hr₀_pos.le)
  have hhol_g_nn : 0 ≤ holderSeminormOn α g₀ (Metric.sphere 0 r₀) := holderSeminormOn_nonneg _ _ _
  have hsup_dg_nn : 0 ≤ supNormOn (circleArcDeriv 0 r₀ g₀) (Metric.sphere 0 r₀) :=
    supNormOn_nonneg (sphere_nonempty_of_nonneg 0 hr₀_pos.le)
  have hhol_dg_nn : 0 ≤ holderSeminormOn α (circleArcDeriv 0 r₀ g₀) (Metric.sphere 0 r₀) :=
    holderSeminormOn_nonneg _ _ _
  rw [hI_eq] at hv1 hv2 hv3 hv4 hI_nn
  refine ⟨hreg_comb.2.2.1, hreg_comb.2.2.2, ?_, ?_, ?_, ?_⟩
  · have h := hcomb.1; rw [abs_neg, abs_one, one_mul, one_mul] at h
    exact (h.trans (add_le_add
      (hbnd_bd.1.trans (mul_le_mul_of_nonneg_right hC_ge_bd (by positivity))) hv1)).trans_eq
      (by ring)
  · have h := hcomb.2.1; rw [abs_neg, abs_one, one_mul, one_mul] at h
    exact (h.trans (add_le_add
      (hbnd_bd.2.1.trans (mul_le_mul_of_nonneg_right hC_ge_bd (by positivity))) hv2)).trans_eq
      (by ring)
  · have h := hcomb.2.2.1; rw [abs_neg, abs_one, one_mul, one_mul] at h
    exact (h.trans (add_le_add
      (hbnd_bd.2.2.1.trans (mul_le_mul_of_nonneg_right hC_ge_bd (by positivity))) hv3)).trans_eq
      (by ring)
  · have h := hcomb.2.2.2; rw [abs_neg, abs_one, one_mul, one_mul] at h
    exact (h.trans (add_le_add
      (hbnd_bd.2.2.2.trans (mul_le_mul_of_nonneg_right hC_ge_bd (by positivity))) hv4)).trans_eq
      (by ring)

end Papers.arxiv_1906_09110

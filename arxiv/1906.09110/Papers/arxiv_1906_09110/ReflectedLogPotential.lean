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

public import Papers.arxiv_1906_09110.CircularBoundaryGreen
public import Papers.arxiv_1906_09110.InteriorHarmonicCutoff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Reflected Logarithmic Volume Potentials on Planar Annuli (Lemma 5.3)

This module formalizes Lemma 5.3 (`lemma2`, lines 927–946 of `holder1906.tex`) of
Cañulef-Aguilar and Henao (`arXiv:1906.09110`), establishing the sphere-inversion logarithmic
reflection identity `(5.4)` (`log-reflection`) and `C^{1,α}`/`C^{2,α}` estimates on
`Ω = annulusSet 0 R (R + d)` (`c₀ * d ≤ R`) for the reflected logarithmic volume potential
`u(x) = ∫_{ℝ²} f(y) log ‖x^* - y‖ dy` when `supp(f) ⊆ Ω' = annulusSet 0 (R + d/3) (R + 2d/3)`,
both for inversion across the inner circle `∂B_R` and across the outer circle `∂B_{R+d}`.

## Main declarations

* `Papers.arxiv_1906_09110.log_sphereInversion_sub`: equation `(5.4)` (`log-reflection`),
  `log ‖y - x^*‖ = log ‖y^* - x‖ + log ‖y‖ - log ‖x‖`.
* `Papers.arxiv_1906_09110.reflected_log_potential_bounds`: Lemma 5.3 (`lemma2`),
  `C^{2,α}` bounds on `Ω` for `x ↦ ∫ f(y) log ‖sphereInversion R x - y‖ dy`.
* `Papers.arxiv_1906_09110.reflected_log_potential_bounds_outer`: outer-circle analogue on `Ω`
  for `x ↦ ∫ f(y) log ‖sphereInversion (R + d) x - y‖ dy`.

## Source correspondence

* Section 5.2, Lemma 5.3 (`lemma2`, `log-reflection`, lines 927–946 of `holder1906.tex`)
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ContDiff NNReal RealInnerProductSpace Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-! ### Logarithmic Reflection Identity and Homogeneous Kernel Derivative Bounds -/

/-- **Sphere-inversion logarithmic reflection identity (`(5.4)`, `log-reflection`)**: for `x, y ≠ 0`
with `y ≠ sphereInversion R x` (`0 < R`),
`log ‖y - sphereInversion R x‖ = log ‖sphereInversion R y - x‖ + log ‖y‖ - log ‖x‖`. -/
theorem log_sphereInversion_sub {R : ℝ} (hR : 0 < R)
    {x y : R2} (hx : x ≠ 0) (hy : y ≠ 0) (hyx : y ≠ sphereInversion R x) :
    Real.log ‖y - sphereInversion R x‖ =
      Real.log ‖sphereInversion R y - x‖ + Real.log ‖y‖ - Real.log ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hyx_pos : 0 < ‖y - sphereInversion R x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hsq : (‖x‖ * ‖y - sphereInversion R x‖) ^ 2 = (‖y‖ * ‖sphereInversion R y - x‖) ^ 2 := by
    rw [mul_pow, mul_pow, sphereInversion_def, sphereInversion_def, norm_sub_sq_real,
      norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), real_inner_smul_right, real_inner_smul_left,
      real_inner_comm x y]
    field_simp [hx_pos.ne', hy_pos.ne']; ring
  have hnorm : ‖x‖ * ‖y - sphereInversion R x‖ = ‖y‖ * ‖sphereInversion R y - x‖ :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hsyx_pos : 0 < ‖sphereInversion R y - x‖ := by
    by_contra hle
    have h0 : ‖sphereInversion R y - x‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, mul_zero] at hnorm; linarith [mul_pos hx_pos hyx_pos]
  have hlog := congrArg Real.log hnorm
  rw [Real.log_mul hx_pos.ne' hyx_pos.ne', Real.log_mul hy_pos.ne' hsyx_pos.ne'] at hlog
  linarith

private lemma contDiffAt_log_norm {z : R2} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : R2 ↦ Real.log ‖w‖) z := by
  have hcd : ContDiffAt ℝ ∞ (fun w : R2 ↦ (1 / 2 : ℝ) * Real.log ⟪w, w⟫_ℝ) z :=
    contDiffAt_const.mul (((ContDiff.inner ℝ contDiff_id contDiff_id).contDiffAt).log
      (real_inner_self_pos.mpr hz).ne')
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  rw [real_inner_self_eq_norm_sq, Real.log_pow]; ring

private lemma iteratedFDeriv_comp_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) :
    ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {u : E},
      ContDiffAt ℝ k φ (r • u) →
      iteratedFDeriv ℝ k (fun y ↦ φ (r • y)) u = r ^ k • iteratedFDeriv ℝ k φ (r • u) := by
  intro k; induction k with
  | zero => intro F _ _ φ u _; ext m; simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro F _ _ φ u hφ
    have hφ1 : ContDiffAt ℝ k (fderiv ℝ φ) (r • u) := hφ.fderiv_right (by simp)
    have hev : (fun y ↦ fderiv ℝ (fun z ↦ φ (r • z)) y) =ᶠ[𝓝 u]
        fun y ↦ r • fderiv ℝ φ (r • y) := by
      filter_upwards [(continuous_const_smul r).continuousAt.preimage_mem_nhds
        (hφ.eventually (by simp) : ∀ᶠ w in 𝓝 (r • u), ContDiffAt ℝ (k + 1 : ℕ) φ w)] with y hy
      have hy' : ContDiffAt ℝ (k + 1 : ℕ) φ (r • y) := hy
      have hd : HasFDerivAt (fun z ↦ φ (r • z))
          ((fderiv ℝ φ (r • y)).comp (r • ContinuousLinearMap.id ℝ E)) y :=
        (hy'.differentiableAt (by simp)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul r)
      rw [hd.fderiv]; ext v; simp
    have hcd_sm : ContDiffAt ℝ k (fun y ↦ fderiv ℝ φ (r • y)) u :=
      hφ1.comp u (contDiff_id.const_smul r).contDiffAt
    ext m
    rw [iteratedFDeriv_succ_apply_right, (hev.iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_const_smul_apply' hcd_sm, ih (φ := fderiv ℝ φ) hφ1]
    simp [iteratedFDeriv_succ_apply_right, pow_succ', smul_smul]

private lemma norm_iteratedFDeriv_log_norm_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z : R2}, z ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun w : R2 ↦ Real.log ‖w‖) z‖ ≤ C * ‖z‖ ^ (-(k : ℝ)) := by
  let φ : R2 → ℝ := fun w ↦ Real.log ‖w‖
  have hcont : ContinuousOn (fun w ↦ ‖iteratedFDeriv ℝ k φ w‖) (Metric.sphere (0 : R2) 1) := by
    refine ContinuousOn.norm fun w hw ↦ ?_
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
    exact ((contDiffAt_log_norm hw0).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : R2) 1).exists_bound_of_continuousOn hcont
  refine ⟨max M 1, by positivity, fun {z} hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let u : R2 := ‖z‖⁻¹ • z
  have hu_mem : u ∈ Metric.sphere (0 : R2) 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hz_pos.ne']
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_mem
  have hzu : ‖z‖ • u = z := by simp [u, smul_smul, mul_inv_cancel₀ hz_pos.ne']
  have hscale_eq : (fun y ↦ φ (‖z‖ • y)) =ᶠ[𝓝 u] (fun _ ↦ Real.log ‖z‖) + φ := by
    filter_upwards [isOpen_ne.mem_nhds hu0] with y hy
    simp [φ, norm_smul, Real.log_mul hz_pos.ne' (norm_ne_zero_iff.mpr hy)]
  have hconst_d : iteratedFDeriv ℝ k ((fun _ ↦ Real.log ‖z‖) + φ) u = iteratedFDeriv ℝ k φ u := by
    ext m
    rw [iteratedFDeriv_add_apply contDiffAt_const ((contDiffAt_log_norm hu0).of_le (by simp)),
      iteratedFDeriv_const_of_ne (Nat.ne_of_gt hk)]
    simp [φ]
  have hder_eq : ‖z‖ ^ k • iteratedFDeriv ℝ k φ z = iteratedFDeriv ℝ k φ u := by
    have hsmul := iteratedFDeriv_comp_smul ‖z‖ k
      ((contDiffAt_log_norm (hzu.symm ▸ hz)).of_le (by simp))
    rw [hzu] at hsmul
    rw [← hsmul, (hscale_eq.iteratedFDeriv ℝ k).eq_of_nhds, hconst_d]
  have hnorm_u : ‖iteratedFDeriv ℝ k φ u‖ ≤ max M 1 := by
    have h := hM u hu_mem; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hpow : (‖z‖ ^ k)⁻¹ = ‖z‖ ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg hz_pos.le, Real.rpow_natCast]
  calc ‖iteratedFDeriv ℝ k φ z‖ = (‖z‖ ^ k)⁻¹ * ‖‖z‖ ^ k • iteratedFDeriv ℝ k φ z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero k hz_pos.ne'), one_mul]
    _ = ‖z‖ ^ (-(k : ℝ)) * ‖iteratedFDeriv ℝ k φ u‖ := by rw [hder_eq, hpow]
    _ ≤ max M 1 * ‖z‖ ^ (-(k : ℝ)) :=
        (mul_le_mul_of_nonneg_left hnorm_u (by positivity)).trans_eq (mul_comm _ _)

/-! ### Annular Interpolation and Parameterized Differentiation Helpers -/

/-- Annulus `α`-Hölder seminorm bound from `L∞` and first-derivative `L∞` bounds (`c₀ * d ≤ R`). -/
theorem holderSeminormOn_annulus_of_bound_and_fderiv_le
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ R d M₀ M₁ : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (hRd : c₀ * d ≤ R)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {g : R2 → F} (hg : ContDiffOn ℝ 1 g (annulusSet 0 R (R + d)))
    (hbnd : ∀ y ∈ annulusSet 0 R (R + d), ‖g y‖ ≤ M₀)
    (hgrad : ∀ y ∈ annulusSet 0 R (R + d), ‖fderiv ℝ g y‖ ≤ M₁) :
    holderSeminormOn α g (annulusSet 0 R (R + d)) ≤
      2 * M₀ * d ^ (-(α : ℝ)) +
        (1 + (1 + c₀⁻¹) * (Real.pi / 2)) * M₁ * d ^ (1 - (α : ℝ)) := by
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  let K_lip : ℝ := 1 + (1 + c₀⁻¹) * (Real.pi / 2)
  let C_tot : ℝ := 2 * M₀ * d ^ (-(α : ℝ)) + K_lip * M₁ * d ^ (1 - (α : ℝ))
  have hC_nn : 0 ≤ C_tot := by dsimp only [C_tot, K_lip]; positivity
  refine holderSeminormOn_le_of_holderOnWith hC_nn fun x hx y hy ↦ ?_
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0.le,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.coe_toNNReal _ hC_nn]
  rcases le_or_gt (dist x y) d with hxy | hxy
  · rcases eq_or_ne x y with rfl | hne
    · simp [Real.zero_rpow hα0.ne']
    · have hdp : 0 < dist x y := dist_pos.mpr hne
      have hd_le_R : d ≤ c₀⁻¹ * R := by
        rw [← div_eq_inv_mul, le_div_iff₀ hc₀, mul_comm]; exact hRd
      have hlip := norm_sub_le_of_norm_fderiv_le_annulus hR hM₁ hg hgrad hy hx
      rw [← dist_eq_norm, ← dist_eq_norm] at hlip
      have hrat : (R + d) / R ≤ 1 + c₀⁻¹ := by rw [div_le_iff₀ hR]; nlinarith
      have hfac : 1 + ((R + d) / R) * (Real.pi / 2) ≤ K_lip :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hrat (by positivity))
      have hsplit : dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
        rw [← Real.rpow_add hdp]; norm_num
      have hrpow : dist x y ^ (1 - (α : ℝ)) ≤ d ^ (1 - (α : ℝ)) :=
        Real.rpow_le_rpow dist_nonneg hxy (by linarith)
      have hm1 : M₁ * (1 + ((R + d) / R) * (Real.pi / 2)) ≤ K_lip * M₁ :=
        (mul_comm M₁ _).trans_le (mul_le_mul_of_nonneg_right hfac hM₁)
      have hm2 : K_lip * M₁ * dist x y ≤
          (K_lip * M₁ * d ^ (1 - (α : ℝ))) * dist x y ^ (α : ℝ) := by
        conv_lhs => rw [hsplit]
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
      calc dist (g x) (g y)
          ≤ M₁ * (1 + ((R + d) / R) * (Real.pi / 2)) * dist x y := hlip
        _ ≤ K_lip * M₁ * dist x y := mul_le_mul_of_nonneg_right hm1 dist_nonneg
        _ ≤ (K_lip * M₁ * d ^ (1 - (α : ℝ))) * dist x y ^ (α : ℝ) := hm2
        _ ≤ C_tot * dist x y ^ (α : ℝ) := by
            dsimp only [C_tot]
            linarith [show 0 ≤ (2 * M₀ * d ^ (-(α : ℝ))) * dist x y ^ (α : ℝ) by positivity]
  · have hpow_ge : 1 ≤ d ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [Real.rpow_neg hd.le, inv_mul_eq_div, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hd.le hxy.le hα0.le
    calc dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * M₀ := by linarith [hbnd x hx, hbnd y hy]
      _ ≤ (2 * M₀) * (d ^ (-(α : ℝ)) * dist x y ^ (α : ℝ)) := by nlinarith
      _ ≤ C_tot * dist x y ^ (α : ℝ) := by
          dsimp only [C_tot]
          linarith [show 0 ≤ (K_lip * M₁ * d ^ (1 - (α : ℝ))) * dist x y ^ (α : ℝ) by positivity,
            show (2 * M₀) * (d ^ (-(α : ℝ)) * dist x y ^ (α : ℝ)) =
              (2 * M₀ * d ^ (-(α : ℝ))) * dist x y ^ (α : ℝ) by ring]

/-- Integrability of a bounded function continuous on `Ω'` and vanishing outside `Ω'`. -/
theorem integrable_of_continuousOn_annulus_zero_outside
    {F : Type} [NormedAddCommGroup F]
    {Ω' : Set R2} (hΩ'm : MeasurableSet Ω') (hΩ'f : volume Ω' ≠ ⊤)
    {g : R2 → F} {B : ℝ}
    (hg_c : ContinuousOn g Ω') (hg_z : ∀ y ∉ Ω', g y = 0) (hg_b : ∀ y ∈ Ω', ‖g y‖ ≤ B) :
    Integrable g volume := by
  have hion : IntegrableOn g Ω' volume :=
    (integrableOn_const (C := B) (hs := hΩ'f)).mono' (hg_c.aestronglyMeasurable hΩ'm)
      (ae_restrict_of_forall_mem hΩ'm hg_b)
  exact (hion.integrable_indicator hΩ'm).congr
    (.of_forall fun y ↦ by by_cases hy : y ∈ Ω' <;> simp [hy, hg_z])

/-- Area bound `volume.real Ω' ≤ π (1 + c₀⁻¹) R d` for `Ω' = annulusSet 0 (R + d/3) (R + 2d/3)`. -/
theorem volume_real_annulus_mid_le {c₀ R d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (hRd : c₀ * d ≤ R) :
    volume.real (annulusSet 0 (R + d / 3) (R + 2 * d / 3)) ≤ Real.pi * (1 + c₀⁻¹) * R * d := by
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hd_le_R : d ≤ c₀⁻¹ * R := by rw [← div_eq_inv_mul, le_div_iff₀ hc₀, mul_comm]; exact hRd
  have hsub : Metric.closedBall (0 : R2) (R + d / 3) ⊆ Metric.ball 0 (R + 2 * d / 3) :=
    Metric.closedBall_subset_ball (by linarith)
  have hmeas : volume (annulusSet 0 (R + d / 3) (R + 2 * d / 3)) ≤
      volume (Metric.ball (0 : R2) (R + 2 * d / 3)) -
        volume (Metric.ball (0 : R2) (R + d / 3)) := by
    rw [annulusSet_def, measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet
      measure_closedBall_lt_top.ne]
    exact tsub_le_tsub_left (measure_mono Metric.ball_subset_closedBall) _
  have hreal : volume.real (annulusSet 0 (R + d / 3) (R + 2 * d / 3)) ≤
      volume.real (Metric.ball (0 : R2) (R + 2 * d / 3)) -
        volume.real (Metric.ball (0 : R2) (R + d / 3)) := by
    rw [Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball (by linarith)))
        measure_ball_lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.sub_ne_top measure_ball_lt_top.ne) hmeas
  have hb1 : volume.real (Metric.ball (0 : R2) (R + 2 * d / 3)) =
      Real.pi * (R + 2 * d / 3) ^ 2 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ R + 2 * d / 3),
      ENNReal.toReal_ofReal Real.pi_nonneg, mul_comm]
  have hb2 : volume.real (Metric.ball (0 : R2) (R + d / 3)) =
      Real.pi * (R + d / 3) ^ 2 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ R + d / 3),
      ENNReal.toReal_ofReal Real.pi_nonneg, mul_comm]
  rw [hb1, hb2] at hreal
  have hpi : 0 < Real.pi := Real.pi_pos
  calc volume.real (annulusSet 0 (R + d / 3) (R + 2 * d / 3))
      ≤ Real.pi * ((R + 2 * d / 3) ^ 2 - (R + d / 3) ^ 2) := by linarith
    _ = Real.pi * ((2 / 3 : ℝ) * R + (1 / 3 : ℝ) * d) * d := by ring
    _ ≤ Real.pi * ((2 / 3 : ℝ) * R + (1 / 3 : ℝ) * (c₀⁻¹ * R)) * d := by gcongr
    _ ≤ Real.pi * (1 + c₀⁻¹) * R * d := by
        nlinarith [mul_nonneg hpi.le (mul_nonneg (inv_nonneg.mpr hc₀.le) (mul_nonneg hR.le hd.le))]

private lemma hasFDerivAt_integral_smul_sub_inv
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U Ω' K : Set R2} (hU : IsOpen U) (hK : IsCompact K)
    (hΩ'K : Ω' ⊆ K) (hΩ'm : MeasurableSet Ω') (hΩ'f : volume Ω' ≠ ⊤)
    {f : R2 → ℝ} (hf_cont : Continuous f) (hM_nn : 0 ≤ supNormOn f Set.univ)
    (hf_le_M : ∀ y, ‖f y‖ ≤ supNormOn f Set.univ) (hf_zero : ∀ y ∉ Ω', f y = 0) {R_inv : ℝ}
    (hinv_cont : ContinuousOn (sphereInversion R_inv) Ω')
    (hne : ∀ x ∈ U, ∀ y ∈ Ω', x - sphereInversion R_inv y ≠ 0)
    {ψ : R2 → F} (hψ_cd : ∀ {z : R2}, z ≠ 0 → ContDiffAt ℝ 2 ψ z)
    {B₀ B₁ : ℝ} (_hB₀ : 0 ≤ B₀) (_hB₁ : 0 ≤ B₁)
    (hb0 : ∀ x ∈ U, ∀ y ∈ Ω', ‖ψ (x - sphereInversion R_inv y)‖ ≤ B₀)
    (hb1 : ∀ x ∈ U, ∀ y ∈ Ω', ‖fderiv ℝ ψ (x - sphereInversion R_inv y)‖ ≤ B₁) :
    ∀ x ∈ U, HasFDerivAt
      (fun z ↦ ∫ y, f y • ψ (z - sphereInversion R_inv y))
      (∫ y, f y • fderiv ℝ ψ (x - sphereInversion R_inv y)) x := by
  let M : ℝ := supNormOn f Set.univ
  let g : R2 → R2 → F := fun x y ↦ f y • ψ (x - sphereInversion R_inv y)
  let g' : R2 → R2 → R2 →L[ℝ] F := fun x y ↦ f y • fderiv ℝ ψ (x - sphereInversion R_inv y)
  have hg'_le : ∀ x ∈ U, ∀ y ∈ Ω', ‖g' x y‖ ≤ M * B₁ := fun x hx y hy ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hf_le_M y) (hb1 x hx y hy) (norm_nonneg _) hM_nn
  have hψ_cont_compl : ContinuousOn ψ ({0}ᶜ : Set R2) := fun z hz ↦
    (hψ_cd (Set.mem_compl_singleton_iff.mp hz)).continuousAt.continuousWithinAt
  have hdψ_cont_compl : ContinuousOn (fderiv ℝ ψ) ({0}ᶜ : Set R2) := fun z hz ↦
    ((hψ_cd (Set.mem_compl_singleton_iff.mp hz)).fderiv_right
      (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hg_int : ∀ x ∈ U, Integrable (g x) volume := fun x hx ↦
    integrable_of_continuousOn_annulus_zero_outside hΩ'm hΩ'f
      (hf_cont.continuousOn.smul
        (hψ_cont_compl.comp (continuousOn_const.sub hinv_cont)
          fun y hy ↦ Set.mem_compl_singleton_iff.mpr (hne x hx y hy)))
      (fun y hy ↦ by simp only [g, hf_zero y hy, zero_smul])
      (fun y hy ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hf_le_M y) (hb0 x hx y hy) (norm_nonneg _) hM_nn)
  have hg'_int : ∀ x ∈ U, Integrable (g' x) volume := fun x hx ↦
    integrable_of_continuousOn_annulus_zero_outside hΩ'm hΩ'f
      (hf_cont.continuousOn.smul
        (hdψ_cont_compl.comp (continuousOn_const.sub hinv_cont)
          fun y hy ↦ Set.mem_compl_singleton_iff.mpr (hne x hx y hy)))
      (fun y hy ↦ by simp only [g', hf_zero y hy, zero_smul]) (hg'_le x hx)
  intro x hx
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hU x hx
  let bound : R2 → ℝ := K.indicator (fun _ ↦ M * B₁)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (C := M * B₁) (hs := hK.measure_lt_top.ne)).integrable_indicator
      hK.measurableSet
  have h_diff : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball x ε, HasFDerivAt (fun w ↦ g w y) (g' z y) z := by
    refine ae_of_all _ fun y z hz ↦ ?_
    by_cases hy : y ∈ Ω'
    · have hd := ((hψ_cd (hne z (hε_sub hz) y hy)).differentiableAt (by norm_num)).hasFDerivAt.comp
        z ((hasFDerivAt_id z).sub_const (sphereInversion R_inv y))
      exact (hd.const_smul (f y)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    · have hz_eq : (fun w ↦ g w y) = fun _ ↦ 0 := funext fun w ↦ by simp [g, hf_zero y hy]
      rw [hz_eq, show g' z y = 0 by simp [g', hf_zero y hy]]; exact hasFDerivAt_const 0 z
  have h_bound : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball x ε, ‖g' z y‖ ≤ bound y := by
    refine ae_of_all _ fun y z hz ↦ ?_
    by_cases hy : y ∈ Ω'
    · simp only [bound, Set.indicator_of_mem (hΩ'K hy)]; exact hg'_le z (hε_sub hz) y hy
    · rw [show g' z y = 0 by simp [g', hf_zero y hy], norm_zero]
      by_cases hyK : y ∈ K
      · dsimp only [bound]; rw [Set.indicator_of_mem hyK]; positivity
      · dsimp only [bound]; rw [Set.indicator_of_notMem hyK]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x hε_pos)
    (eventually_of_mem (Metric.ball_mem_nhds x hε_pos) fun z hz ↦ (hg_int z (hε_sub hz)).1)
    (hg_int x hx) (hg'_int x hx).1 h_bound hbound_int h_diff

/-! ### Unified Core Bound and Inner/Outer Specializations -/

private lemma annulus_c2_bounds_of_fderiv_three {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ B₁ B₂ B₃ : ℝ} (hc₀ : 0 < c₀)
    (hB1_pos : 0 < B₁) (hB2_pos : 0 < B₂) (hB3_pos : 0 < B₃) :
    ∃ C_tot : ℝ, 0 < C_tot ∧
      ∀ {R d M : ℝ} {u : R2 → ℝ}, 0 < d → c₀ * d ≤ R → 0 ≤ M →
        (∀ x ∈ annulusSet 0 R (R + d), DifferentiableAt ℝ u x) →
        (∀ x ∈ annulusSet 0 R (R + d), DifferentiableAt ℝ (fderiv ℝ u) x) →
        ContDiffOn ℝ 1 (fderiv ℝ u) (annulusSet 0 R (R + d)) →
        ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) (annulusSet 0 R (R + d)) →
        (∀ x ∈ annulusSet 0 R (R + d), ‖fderiv ℝ u x‖ ≤ B₁ * R * M) →
        (∀ x ∈ annulusSet 0 R (R + d), ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ B₂ * R * d⁻¹ * M) →
        (∀ x ∈ annulusSet 0 R (R + d),
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ B₃ * R * d ^ (-2 : ℝ) * M) →
        let Ω := annulusSet 0 R (R + d)
        ((∀ x ∈ Ω, DifferentiableAt ℝ u x) ∧
         (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
         MemHolder α (Ω.domRestrict (fderiv ℝ u)) ∧
         MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u))) ∧
        (supNormOn (fderiv ℝ u) Ω ≤ C_tot * R * M ∧
         c1HolderSeminormOn α u Ω ≤ C_tot * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * M ∧
         supNormOn (iteratedFDeriv ℝ 2 u) Ω ≤ C_tot * R * d ^ (-1 : ℝ) * M ∧
         c2HolderSeminormOn α u Ω ≤ C_tot * R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * M) := by
  let K_lip : ℝ := 1 + (1 + c₀⁻¹) * (Real.pi / 2)
  let H₁ : ℝ := (2 * B₁ + K_lip * B₂) * c₀ ^ ((α : ℝ) - 1)
  let H₂ : ℝ := (2 * B₂ + K_lip * B₃) * c₀ ^ ((α : ℝ) - 1)
  let C_tot : ℝ := max (max B₁ B₂) (max H₁ H₂)
  refine ⟨C_tot, by positivity,
    fun {R d M u} hd hRd hM_nn hu_d1 hu_d2 hfu_cd1 hffu_cd1 hb1 hb2 hb3 ↦ ?_⟩
  dsimp only
  set Ω := annulusSet (0 : R2) R (R + d)
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hd_le_R : d ≤ c₀⁻¹ * R := by rw [← div_eq_inv_mul, le_div_iff₀ hc₀, mul_comm]; exact hRd
  have hΩ_ne : Ω.Nonempty := nonempty_annulusSet_plane hR.le (by linarith)
  have hd_scale : d ^ (1 - (α : ℝ)) ≤ c₀ ^ ((α : ℝ) - 1) * R ^ (1 - (α : ℝ)) := by
    have h2 := Real.rpow_le_rpow hd.le hd_le_R (show 0 ≤ 1 - (α : ℝ) by linarith)
    rw [Real.mul_rpow (by positivity) hR.le, Real.inv_rpow hc₀.le, ← Real.rpow_neg hc₀.le,
      neg_sub] at h2
    exact h2
  have hK_lip_nn : 0 ≤ K_lip := by dsimp [K_lip]; positivity
  have hC_b1 : B₁ ≤ C_tot := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC_b2 : B₂ ≤ C_tot := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC_h1 : H₁ ≤ C_tot := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_h2 : H₂ ≤ C_tot := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM0_nn : 0 ≤ B₁ * R * M := mul_nonneg (mul_nonneg hB1_pos.le hR.le) hM_nn
  have hM1_nn : 0 ≤ B₂ * R * d⁻¹ * M :=
    mul_nonneg (mul_nonneg (mul_nonneg hB2_pos.le hR.le) (inv_nonneg.mpr hd.le)) hM_nn
  have hM2_nn : 0 ≤ B₃ * R * d ^ (-2 : ℝ) * M :=
    mul_nonneg (mul_nonneg (mul_nonneg hB3_pos.le hR.le) (Real.rpow_nonneg hd.le _)) hM_nn
  have hr_pow : R * R ^ (1 - (α : ℝ)) = R ^ (2 - (α : ℝ)) := by
    calc R * R ^ (1 - (α : ℝ)) = R ^ (1 : ℝ) * R ^ (1 - (α : ℝ)) := by rw [Real.rpow_one]
      _ = R ^ (2 - (α : ℝ)) := by rw [← Real.rpow_add hR]; congr 1; ring
  have hCl_du := holderOnWith_annulus_of_fderiv_le hα0 hα1 hR (by linarith) hM1_nn hfu_cd1 hb2
  have hCl_d2u := holderOnWith_annulus_of_fderiv_le hα0 hα1 hR (by linarith) hM2_nn hffu_cd1 hb3
  have hmem_du : MemHolder α (Ω.domRestrict (fderiv ℝ u)) :=
    ⟨_, fun x y ↦ hCl_du x.1 x.2 y.1 y.2⟩
  have hmem_d2u : MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u)) := by
    have hhol2 := (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).mp hCl_d2u
    exact ⟨_, fun x y ↦ hhol2 x.1 x.2 y.1 y.2⟩
  refine ⟨⟨hu_d1, hu_d2, hmem_du, hmem_d2u⟩, ?_, ?_, ?_, ?_⟩
  · exact supNormOn_le hΩ_ne fun x hx ↦ (hb1 x hx).trans (by gcongr)
  · rw [c1HolderSeminormOn_def]
    have hhol := holderSeminormOn_annulus_of_bound_and_fderiv_le hα0 hα1 hc₀ hd hRd
      hM0_nn hM1_nn hfu_cd1 hb1 hb2
    have h1 : 2 * (B₁ * R * M) * d ^ (-(α : ℝ)) +
        K_lip * (B₂ * R * d⁻¹ * M) * d ^ (1 - (α : ℝ)) =
        (2 * B₁ + K_lip * B₂) * R * d⁻¹ * M * d ^ (1 - (α : ℝ)) := by
      have hp : d ^ (-(α : ℝ)) = d⁻¹ * d ^ (1 - (α : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hd]; congr 1; ring
      dsimp only [K_lip]; rw [hp]; ring
    calc holderSeminormOn α (fderiv ℝ u) Ω
        ≤ (2 * B₁ + K_lip * B₂) * R * d⁻¹ * M * d ^ (1 - (α : ℝ)) := by rwa [h1] at hhol
      _ ≤ (2 * B₁ + K_lip * B₂) * R * d⁻¹ * M *
            (c₀ ^ ((α : ℝ) - 1) * R ^ (1 - (α : ℝ))) := by gcongr
      _ = H₁ * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * M := by
          dsimp only [H₁]
          calc (2 * B₁ + K_lip * B₂) * R * d⁻¹ * M * (c₀ ^ ((α : ℝ) - 1) * R ^ (1 - (α : ℝ)))
              = (2 * B₁ + K_lip * B₂) * c₀ ^ ((α : ℝ) - 1) *
                  (R * R ^ (1 - (α : ℝ))) * d⁻¹ * M := by ring
            _ = (2 * B₁ + K_lip * B₂) * c₀ ^ ((α : ℝ) - 1) *
                  R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * M := by
                  rw [hr_pow, ← Real.rpow_neg_one]
      _ ≤ C_tot * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * M := by gcongr
  · refine supNormOn_le hΩ_ne fun x hx ↦ ?_
    have h := hb2 x hx
    rw [← Real.rpow_neg_one] at h
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact h.trans (by gcongr)
  · rw [c2HolderSeminormOn_def]
    have hhol := holderSeminormOn_annulus_of_bound_and_fderiv_le hα0 hα1 hc₀ hd hRd
      hM1_nn hM2_nn hffu_cd1 hb2 hb3
    have h1 : 2 * (B₂ * R * d⁻¹ * M) * d ^ (-(α : ℝ)) +
        K_lip * (B₃ * R * d ^ (-2 : ℝ) * M) * d ^ (1 - (α : ℝ)) =
        (2 * B₂ + K_lip * B₃) * R * d ^ (-2 : ℝ) * M * d ^ (1 - (α : ℝ)) := by
      have hp : d⁻¹ * d ^ (-(α : ℝ)) = d ^ (-2 : ℝ) * d ^ (1 - (α : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hd, ← Real.rpow_add hd]; congr 1; ring
      dsimp only [K_lip]
      calc 2 * (B₂ * R * d⁻¹ * M) * d ^ (-(α : ℝ)) +
            K_lip * (B₃ * R * d ^ (-2 : ℝ) * M) * d ^ (1 - (α : ℝ))
          = 2 * B₂ * R * (d⁻¹ * d ^ (-(α : ℝ))) * M +
              K_lip * B₃ * R * d ^ (-2 : ℝ) * M * d ^ (1 - (α : ℝ)) := by ring
        _ = _ := by rw [hp]; ring
    have hhol_iso : holderSeminormOn α (iteratedFDeriv ℝ 2 u) Ω ≤
        holderSeminormOn α (fderiv ℝ (fderiv ℝ u)) Ω := by
      have hmem : MemHolder α (Ω.domRestrict (fderiv ℝ (fderiv ℝ u))) :=
        ⟨_, fun x y ↦ hCl_d2u x.1 x.2 y.1 y.2⟩
      have hhol2 : HolderOnWith (nnHolderNorm α (Ω.domRestrict (fderiv ℝ (fderiv ℝ u)))) α
          (iteratedFDeriv ℝ 2 u) Ω :=
        (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).mp
          fun x hx y hy ↦ hmem.holderWith ⟨x, hx⟩ ⟨y, hy⟩
      exact holderSeminormOn_le_of_holderOnWith (holderSeminormOn_nonneg α _ Ω) (by
        simpa [holderSeminormOn_def, Real.toNNReal_coe] using hhol2)
    calc holderSeminormOn α (iteratedFDeriv ℝ 2 u) Ω
        ≤ holderSeminormOn α (fderiv ℝ (fderiv ℝ u)) Ω := hhol_iso
      _ ≤ (2 * B₂ + K_lip * B₃) * R * d ^ (-2 : ℝ) * M * d ^ (1 - (α : ℝ)) := by rwa [h1] at hhol
      _ ≤ (2 * B₂ + K_lip * B₃) * R * d ^ (-2 : ℝ) * M *
            (c₀ ^ ((α : ℝ) - 1) * R ^ (1 - (α : ℝ))) := by gcongr
      _ = H₂ * R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * M := by
          dsimp only [H₂]
          calc (2 * B₂ + K_lip * B₃) * R * d ^ (-2 : ℝ) * M *
                (c₀ ^ ((α : ℝ) - 1) * R ^ (1 - (α : ℝ)))
              = (2 * B₂ + K_lip * B₃) * c₀ ^ ((α : ℝ) - 1) *
                  (R * R ^ (1 - (α : ℝ))) * d ^ (-2 : ℝ) * M := by ring
            _ = _ := by rw [hr_pow]
      _ ≤ C_tot * R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * M := by gcongr

private noncomputable def curry2LIE : (R2 [×2]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (R2 →L[ℝ] R2 →L[ℝ] ℝ) :=
  TauCeti.continuousMultilinearCurryFin2 ℝ R2 ℝ

private noncomputable def curry2CLM : (R2 [×2]→L[ℝ] ℝ) →L[ℝ] (R2 →L[ℝ] R2 →L[ℝ] ℝ) :=
  curry2LIE.toContinuousLinearEquiv.toContinuousLinearMap

private lemma opNorm_curry2CLM_comp_le (A : R2 →L[ℝ] (R2 [×2]→L[ℝ] ℝ)) :
    ‖curry2CLM.comp A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w ↦ by
    change ‖curry2LIE (A w)‖ ≤ ‖A‖ * ‖w‖
    rw [LinearIsometryEquiv.norm_map]
    exact A.le_opNorm w

private noncomputable def logNormFn (w : R2) : ℝ := Real.log ‖w‖

private noncomputable def reflPot (R_inv : ℝ) (f : R2 → ℝ) (x : R2) : ℝ :=
  ∫ y, f y * Real.log ‖sphereInversion R_inv x - y‖

private noncomputable def reflMain (R_inv : ℝ) (f : R2 → ℝ) (x : R2) : ℝ :=
  ∫ y, f y * Real.log ‖x - sphereInversion R_inv y‖

private noncomputable def reflConst (f : R2 → ℝ) : ℝ :=
  ∫ y, f y * Real.log ‖y‖

private noncomputable def reflMass (f : R2 → ℝ) : ℝ :=
  ∫ y, f y

private lemma midAnnulus_supp_props {R d : ℝ} (_hd : 0 < d) {f : R2 → ℝ} (hf_cont : Continuous f)
    (hsupp : Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)) :
    annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3) ⊆ Metric.closedBall 0 (R + d) ∧
    HasCompactSupport f ∧
    BddAbove ((fun y ↦ ‖f y‖) '' Set.univ) ∧
    0 ≤ supNormOn f Set.univ ∧
    (∀ y, ‖f y‖ ≤ supNormOn f Set.univ) ∧
    (∀ y ∉ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3), f y = 0) ∧
    MeasurableSet (annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3)) ∧
    volume (annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3)) ≠ ⊤ := by
  have hΩ'_sub_K : annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3) ⊆
      Metric.closedBall 0 (R + d) := fun y hy ↦ by
    rw [mem_annulusSet_iff, dist_zero_right] at hy
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [hy.2])
  have hf_comp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + d))
      (hsupp.trans hΩ'_sub_K)
  have hf_bdd : BddAbove ((fun y ↦ ‖f y‖) '' Set.univ) := by
    obtain ⟨B₀, hB₀⟩ := hf_comp.exists_bound_of_continuous hf_cont
    exact ⟨B₀, by rintro _ ⟨y, _, rfl⟩; exact hB₀ y⟩
  exact ⟨hΩ'_sub_K, hf_comp, hf_bdd, supNormOn_nonneg Set.univ_nonempty,
    fun y ↦ norm_le_supNormOn hf_bdd (Set.mem_univ y),
    fun y hy ↦ by_contra fun hne0 ↦ hy (hsupp (Function.mem_support.mpr hne0)),
    by rw [annulusSet_def]; exact measurableSet_ball.diff measurableSet_closedBall,
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hΩ'_sub_K)⟩

private lemma continuousOn_sphereInversion_midAnnulus {R d : ℝ} (hR : 0 < R) (_hd : 0 < d)
    (R_inv : ℝ) :
    ContinuousOn (sphereInversion R_inv) (annulusSet 0 (R + d / 3) (R + 2 * d / 3)) :=
  fun y hy ↦ by
    rw [mem_annulusSet_iff, dist_zero_right] at hy
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith [hy.1])
    exact (((continuousAt_const.div ((continuous_norm.pow 2).continuousAt)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy0))).smul continuousAt_id).congr
      (Eventually.of_forall fun z ↦ (sphereInversion_def R_inv z).symm)).continuousWithinAt

private lemma reflMass_abs_le {c₀ R d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (hRd : c₀ * d ≤ R)
    {f : R2 → ℝ} (hf_cont : Continuous f)
    (hsupp : Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)) :
    |reflMass f| ≤ (Real.pi * (1 + c₀⁻¹)) * R * d * supNormOn f Set.univ := by
  obtain ⟨hΩ'_sub_K, _, hf_bdd, _, _, _, hΩ'_meas, hΩ'_fin⟩ :=
    midAnnulus_supp_props hd hf_cont hsupp
  have hint : IntegrableOn f (annulusSet 0 (R + d / 3) (R + 2 * d / 3)) volume :=
    (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (R + d))).mono_set hΩ'_sub_K
  have hq_eq : reflMass f = ∫ y in annulusSet 0 (R + d / 3) (R + 2 * d / 3), f y := by
    rw [reflMass, ← integral_indicator hΩ'_meas]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3)
    · simp [hy]
    · have hf0 : f y = 0 := by_contra fun hne ↦ hy (hsupp (Function.mem_support.mpr hne))
      simp [hy, hf0]
  rw [hq_eq, ← Real.norm_eq_abs]
  calc ‖∫ y in annulusSet 0 (R + d / 3) (R + 2 * d / 3), f y‖
      ≤ ∫ y in annulusSet 0 (R + d / 3) (R + 2 * d / 3), ‖f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in annulusSet 0 (R + d / 3) (R + 2 * d / 3), supNormOn f Set.univ :=
        setIntegral_mono_on hint.norm
          (integrableOn_const (C := supNormOn f Set.univ) (hs := hΩ'_fin)) hΩ'_meas
          fun y _ ↦ norm_le_supNormOn hf_bdd (Set.mem_univ y)
    _ = volume.real (annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3)) * supNormOn f Set.univ := by
        simp [Measure.real]
    _ ≤ ((Real.pi * (1 + c₀⁻¹)) * R * d) * supNormOn f Set.univ :=
        mul_le_mul_of_nonneg_right (volume_real_annulus_mid_le hc₀ hd hRd)
          (supNormOn_nonneg Set.univ_nonempty)

private lemma reflPot_eq_split {c₁ R d R_inv B_hi : ℝ}
    (hc₁ : 0 < c₁) (hR : 0 < R) (hd : 0 < d) (hR_inv : 0 < R_inv)
    {U : Set R2} (hU_lo : ∀ x ∈ U, (5 / 6 : ℝ) * R ≤ ‖x‖)
    (hsep : ∀ x ∈ U, ∀ y ∈ annulusSet 0 (R + d / 3) (R + 2 * d / 3),
      c₁ * d ≤ ‖x - sphereInversion R_inv y‖ ∧ ‖x - sphereInversion R_inv y‖ ≤ B_hi)
    {f : R2 → ℝ} (hf_cont : Continuous f)
    (hsupp : Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)) :
    ∀ x ∈ U, reflPot R_inv f x = reflConst f + reflMain R_inv f x - reflMass f * logNormFn x := by
  obtain ⟨hΩ'_sub_K, hf_comp, hf_bdd, hM_nn, hf_le_M, hf_zero_Ω', hΩ'_meas, hΩ'_fin⟩ :=
    midAnnulus_supp_props hd hf_cont hsupp
  have hne_inv : ∀ x ∈ U, ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
      x - sphereInversion R_inv y ≠ 0 := fun x hx y hy ↦
    norm_ne_zero_iff.mp (by linarith [(hsep x hx y hy).1, mul_pos hc₁ hd])
  have hinv_cont := continuousOn_sphereInversion_midAnnulus hR hd R_inv
  have h0_log_c : ContinuousOn logNormFn ({0}ᶜ : Set R2) := fun z hz ↦
    (contDiffAt_log_norm (Set.mem_compl_singleton_iff.mp hz)).continuousAt.continuousWithinAt
  intro x hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hU_lo x hx])
  have hev : ∀ y, f y * Real.log ‖sphereInversion R_inv x - y‖ =
      (f y * Real.log ‖y‖ + f y * Real.log ‖x - sphereInversion R_inv y‖) -
        f y * Real.log ‖x‖ := fun y ↦ by
    by_cases hy : y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3)
    · have hy_mem := hy; rw [mem_annulusSet_iff, dist_zero_right] at hy_mem
      have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith [hy_mem.1])
      have hsyx : sphereInversion R_inv y ≠ x :=
        fun h0 ↦ hne_inv x hx y hy (by rw [h0, sub_self])
      have hyx : y ≠ sphereInversion R_inv x := fun h0 ↦ by
        have hinv_eq := congrArg (sphereInversion R_inv) h0
        rw [sphereInversion_involutive hR_inv.ne' hx0] at hinv_eq
        exact hsyx hinv_eq
      rw [norm_sub_rev, log_sphereInversion_sub hR_inv hx0 hy0 hyx, norm_sub_rev]; ring
    · simp [hf_zero_Ω' y hy]
  have hint1 : Integrable (fun y ↦ f y * Real.log ‖y‖) volume :=
    integrable_of_continuousOn_annulus_zero_outside hΩ'_meas hΩ'_fin
      (hf_cont.continuousOn.mul fun y hy ↦ by
        rw [mem_annulusSet_iff, dist_zero_right] at hy
        exact (contDiffAt_log_norm
          (norm_ne_zero_iff.mp (by linarith [hy.1]))).continuousAt.continuousWithinAt)
      (fun y hy ↦ by simp [hf_zero_Ω' y hy])
      (fun y hy ↦ by
        rw [mem_annulusSet_iff, dist_zero_right] at hy
        have hlog_le : |Real.log ‖y‖| ≤ |Real.log R| + |Real.log (R + d)| := by
          rw [abs_le]; constructor
          · linarith [neg_abs_le (Real.log R), abs_nonneg (Real.log (R + d)),
              Real.log_le_log hR (by linarith [hy.1] : R ≤ ‖y‖)]
          · linarith [le_abs_self (Real.log (R + d)), abs_nonneg (Real.log R),
              Real.log_le_log (by linarith [hy.1] : 0 < ‖y‖) (by linarith [hy.2] : ‖y‖ ≤ R + d)]
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_le_M y) hlog_le (abs_nonneg _) hM_nn)
  have hint2 : Integrable (fun y ↦ f y * Real.log ‖x - sphereInversion R_inv y‖) volume :=
    integrable_of_continuousOn_annulus_zero_outside hΩ'_meas hΩ'_fin
      (hf_cont.continuousOn.mul (h0_log_c.comp (continuousOn_const.sub hinv_cont)
        fun y hy ↦ Set.mem_compl_singleton_iff.mpr (hne_inv x hx y hy)))
      (fun y hy ↦ by simp [hf_zero_Ω' y hy])
      (fun y hy ↦ by
        obtain ⟨hlo, hhi⟩ := hsep x hx y hy
        have hlog_le : |Real.log ‖x - sphereInversion R_inv y‖| ≤
            |Real.log (c₁ * d)| + |Real.log B_hi| := by
          rw [abs_le]; constructor
          · linarith [neg_abs_le (Real.log (c₁ * d)), abs_nonneg (Real.log B_hi),
              Real.log_le_log (mul_pos hc₁ hd) hlo]
          · linarith [le_abs_self (Real.log B_hi), abs_nonneg (Real.log (c₁ * d)),
              Real.log_le_log (lt_of_lt_of_le (mul_pos hc₁ hd) hlo) hhi]
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_le_M y) hlog_le (abs_nonneg _) hM_nn)
  have hint3 : Integrable (fun y ↦ f y * Real.log ‖x‖) volume :=
    (hf_cont.integrable_of_hasCompactSupport hf_comp).mul_const _
  have hsum_eq : reflPot R_inv f x =
      ∫ y, (((fun y ↦ f y * Real.log ‖y‖) +
        fun y ↦ f y * Real.log ‖x - sphereInversion R_inv y‖) y - f y * Real.log ‖x‖) :=
    integral_congr_ae (.of_forall hev)
  rw [hsum_eq, integral_sub (hint1.add hint2) hint3]
  simp only [Pi.add_apply]
  rw [integral_add hint1 hint2, integral_mul_const]
  rfl

private lemma reflPot_hasFDerivAt_all {L₁ L₂ L₃ c₁ R d R_inv B_hi : ℝ}
    (hL1_pos : 0 < L₁) (hL2_pos : 0 < L₂) (hL3_pos : 0 < L₃)
    (hL1 : ∀ {z : R2}, z ≠ 0 → ‖iteratedFDeriv ℝ 1 logNormFn z‖ ≤ L₁ * ‖z‖ ^ (-(1 : ℕ) : ℝ))
    (hL2 : ∀ {z : R2}, z ≠ 0 → ‖iteratedFDeriv ℝ 2 logNormFn z‖ ≤ L₂ * ‖z‖ ^ (-(2 : ℕ) : ℝ))
    (hL3 : ∀ {z : R2}, z ≠ 0 → ‖iteratedFDeriv ℝ 3 logNormFn z‖ ≤ L₃ * ‖z‖ ^ (-(3 : ℕ) : ℝ))
    (hc₁ : 0 < c₁) (hR : 0 < R) (hd : 0 < d) (hR_inv : 0 < R_inv)
    {U : Set R2} (hU_open : IsOpen U) (hU_lo : ∀ x ∈ U, (5 / 6 : ℝ) * R ≤ ‖x‖)
    (hsep : ∀ x ∈ U, ∀ y ∈ annulusSet 0 (R + d / 3) (R + 2 * d / 3),
      c₁ * d ≤ ‖x - sphereInversion R_inv y‖ ∧ ‖x - sphereInversion R_inv y‖ ≤ B_hi)
    {f : R2 → ℝ} (hf_cont : Continuous f)
    (hsupp : Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)) :
    (∀ x ∈ U, HasFDerivAt (reflPot R_inv f)
      ((∫ y, f y • fderiv ℝ logNormFn (x - sphereInversion R_inv y)) -
        reflMass f • fderiv ℝ logNormFn x) x) ∧
    (∀ x ∈ U, HasFDerivAt (fderiv ℝ (reflPot R_inv f))
      ((∫ y, f y • fderiv ℝ (fderiv ℝ logNormFn) (x - sphereInversion R_inv y)) -
        reflMass f • fderiv ℝ (fderiv ℝ logNormFn) x) x) ∧
    (∀ x ∈ U, HasFDerivAt (fderiv ℝ (fderiv ℝ (reflPot R_inv f)))
      (curry2CLM.comp
        ((∫ y, f y • fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn) (x - sphereInversion R_inv y)) -
          reflMass f • fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn) x)) x) ∧
    ContinuousOn (fderiv ℝ (fderiv ℝ (fderiv ℝ (reflPot R_inv f)))) U := by
  obtain ⟨hΩ'_sub_K, hf_comp, hf_bdd, hM_nn, hf_le_M, hf_zero_Ω', hΩ'_meas, hΩ'_fin⟩ :=
    midAnnulus_supp_props hd hf_cont hsupp
  have hne_inv : ∀ x ∈ U, ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
      x - sphereInversion R_inv y ≠ 0 := fun x hx y hy ↦
    norm_ne_zero_iff.mp (by linarith [(hsep x hx y hy).1, mul_pos hc₁ hd])
  have hinv_cont := continuousOn_sphereInversion_midAnnulus hR hd R_inv
  have h0_bnd : ∀ x ∈ U, ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
      ‖logNormFn (x - sphereInversion R_inv y)‖ ≤ |Real.log (c₁ * d)| + |Real.log B_hi| := by
    intro x hx y hy; rw [logNormFn, Real.norm_eq_abs, abs_le]
    obtain ⟨hlo, hhi⟩ := hsep x hx y hy
    exact ⟨by linarith [neg_abs_le (Real.log (c₁ * d)), abs_nonneg (Real.log B_hi),
        Real.log_le_log (mul_pos hc₁ hd) hlo],
      by linarith [le_abs_self (Real.log B_hi), abs_nonneg (Real.log (c₁ * d)),
        Real.log_le_log (lt_of_lt_of_le (mul_pos hc₁ hd) hlo) hhi]⟩
  have hsep_pow (m : ℕ) {x y} (hx : x ∈ U)
      (hy : y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3)) :
      ‖x - sphereInversion R_inv y‖ ^ (-(m : ℝ)) ≤ (c₁ * d) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) (hsep x hx y hy).1
      (Nat.cast_nonneg m))
  have h1_bnd : ∀ x ∈ U, ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
      ‖fderiv ℝ logNormFn (x - sphereInversion R_inv y)‖ ≤ L₁ * (c₁ * d) ^ (-1 : ℝ) :=
    fun x hx y hy ↦ by
      have h := hL1 (hne_inv x hx y hy); rw [norm_iteratedFDeriv_one, Nat.cast_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by simpa using hsep_pow 1 hx hy) hL1_pos.le)
  have h2_ifd_bnd : ∀ x ∈ U, ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
      ‖iteratedFDeriv ℝ 2 logNormFn (x - sphereInversion R_inv y)‖ ≤ L₂ * (c₁ * d) ^ (-2 : ℝ) :=
    fun x hx y hy ↦ by
      have h := hL2 (hne_inv x hx y hy); rw [Nat.cast_ofNat] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by simpa using hsep_pow 2 hx hy) hL2_pos.le)
  have h2_bnd : ∀ x ∈ U, ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
      ‖fderiv ℝ (fderiv ℝ logNormFn) (x - sphereInversion R_inv y)‖ ≤ L₂ * (c₁ * d) ^ (-2 : ℝ) :=
    fun x hx y hy ↦ by
      have h := h2_ifd_bnd x hx y hy
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
  have h3_bnd : ∀ x ∈ U, ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
      ‖fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn) (x - sphereInversion R_inv y)‖ ≤
        L₃ * (c₁ * d) ^ (-3 : ℝ) := fun x hx y hy ↦ by
    have h := hL3 (hne_inv x hx y hy); rw [← norm_fderiv_iteratedFDeriv, Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa using hsep_pow 3 hx hy) hL3_pos.le)
  have hW_d1 : ∀ x ∈ U, HasFDerivAt (reflMain R_inv f)
      (∫ y, f y • fderiv ℝ logNormFn (x - sphereInversion R_inv y)) x := fun x hx ↦
    (hasFDerivAt_integral_smul_sub_inv (ψ := logNormFn) hU_open
      (isCompact_closedBall 0 (R + d)) hΩ'_sub_K hΩ'_meas hΩ'_fin hf_cont hM_nn hf_le_M
      hf_zero_Ω' hinv_cont hne_inv (fun hz ↦ (contDiffAt_log_norm hz).of_le (by simp))
      (by positivity) (by positivity) h0_bnd h1_bnd x hx).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [reflMain, logNormFn, smul_eq_mul])
  have hW_d2 := hasFDerivAt_integral_smul_sub_inv hU_open
    (isCompact_closedBall 0 (R + d)) hΩ'_sub_K hΩ'_meas hΩ'_fin hf_cont hM_nn hf_le_M
    hf_zero_Ω' hinv_cont hne_inv
    (fun hz ↦ (contDiffAt_log_norm hz).fderiv_right (m := 2) (by simp))
    (by positivity) (by positivity) h1_bnd h2_bnd
  have hW_d3 := hasFDerivAt_integral_smul_sub_inv hU_open
    (isCompact_closedBall 0 (R + d)) hΩ'_sub_K hΩ'_meas hΩ'_fin hf_cont hM_nn hf_le_M
    hf_zero_Ω' hinv_cont hne_inv
    (fun hz ↦ (contDiffAt_log_norm hz).iteratedFDeriv_right (m := 2) (i := 2) (by simp))
    (by positivity) (by positivity) h2_ifd_bnd h3_bnd
  have hu_split := reflPot_eq_split hc₁ hR hd hR_inv hU_lo hsep hf_cont hsupp
  have hu_d1_all : ∀ x ∈ U, HasFDerivAt (reflPot R_inv f)
      ((∫ y, f y • fderiv ℝ logNormFn (x - sphereInversion R_inv y)) -
        reflMass f • fderiv ℝ logNormFn x) x := by
    intro x hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hU_lo x hx])
    have hu_ev : reflPot R_inv f =ᶠ[𝓝 x]
        fun z ↦ reflConst f + reflMain R_inv f z - reflMass f * logNormFn z := by
      filter_upwards [hU_open.mem_nhds hx] with z hz; exact hu_split z hz
    have hd_c : HasFDerivAt (fun _ : R2 ↦ reflConst f) 0 x :=
      hasFDerivAt_const (𝕜 := ℝ) (reflConst f) x
    have hd_q : HasFDerivAt (fun z ↦ reflMass f * logNormFn z)
        (reflMass f • fderiv ℝ logNormFn x) x :=
      (((contDiffAt_log_norm hx0).differentiableAt (by simp)).hasFDerivAt).const_mul (reflMass f)
    have hd1 := (hd_c.add (hW_d1 x hx)).sub hd_q
    rw [zero_add] at hd1
    exact hd1.congr_of_eventuallyEq hu_ev
  have hu_ev1_all : ∀ x ∈ U, fderiv ℝ (reflPot R_inv f) =ᶠ[𝓝 x] fun z ↦
      (∫ y, f y • fderiv ℝ logNormFn (z - sphereInversion R_inv y)) -
        reflMass f • fderiv ℝ logNormFn z := fun x hx ↦ by
    filter_upwards [hU_open.mem_nhds hx] with z hz; exact (hu_d1_all z hz).fderiv
  have hu_d2_all : ∀ x ∈ U, HasFDerivAt (fderiv ℝ (reflPot R_inv f))
      ((∫ y, f y • fderiv ℝ (fderiv ℝ logNormFn) (x - sphereInversion R_inv y)) -
        reflMass f • fderiv ℝ (fderiv ℝ logNormFn) x) x := by
    intro x hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hU_lo x hx])
    exact ((hW_d2 x hx).sub
      ((((contDiffAt_log_norm hx0).fderiv_right (m := 1) (by simp)).differentiableAt
        one_ne_zero).hasFDerivAt.const_smul (reflMass f))).congr_of_eventuallyEq (hu_ev1_all x hx)
  have hcont_log_it (x : R2) (hx : x ∈ U) :
      ContinuousOn (fun y ↦ f y • iteratedFDeriv ℝ 2 logNormFn (x - sphereInversion R_inv y))
        (annulusSet 0 (R + d / 3) (R + 2 * d / 3)) := by
    have hit_c : ContinuousOn (iteratedFDeriv ℝ 2 logNormFn) ({0}ᶜ : Set R2) := fun z hz ↦
      (((contDiffAt_log_norm (Set.mem_compl_singleton_iff.mp hz)).iteratedFDeriv_right
        (m := 0) (i := 2) (by simp)).continuousAt).continuousWithinAt
    exact hf_cont.continuousOn.smul (hit_c.comp (continuousOn_const.sub hinv_cont)
      fun y hy ↦ Set.mem_compl_singleton_iff.mpr (hne_inv x hx y hy))
  have hu_d3_all : ∀ x ∈ U, HasFDerivAt (fderiv ℝ (fderiv ℝ (reflPot R_inv f)))
      (curry2CLM.comp
        ((∫ y, f y • fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn) (x - sphereInversion R_inv y)) -
          reflMass f • fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn) x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hU_lo x hx])
    have hu_ev2_symm :
        (fun z ↦ curry2LIE.symm (fderiv ℝ (fderiv ℝ (reflPot R_inv f)) z)) =ᶠ[𝓝 x] fun z ↦
          (∫ y, f y • iteratedFDeriv ℝ 2 logNormFn (z - sphereInversion R_inv y)) -
            reflMass f • iteratedFDeriv ℝ 2 logNormFn z := by
      filter_upwards [hU_open.mem_nhds hx] with z hz
      have hfd2 := (hu_d2_all z hz).fderiv
      have hint2 : Integrable (fun y ↦ f y • iteratedFDeriv ℝ 2 logNormFn
          (z - sphereInversion R_inv y)) volume :=
        integrable_of_continuousOn_annulus_zero_outside hΩ'_meas hΩ'_fin
          (hcont_log_it z hz) (fun y hy ↦ by simp only [hf_zero_Ω' y hy, zero_smul])
          (fun y hy ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hf_le_M y) (h2_ifd_bnd z hz y hy) (norm_nonneg _) hM_nn)
      have hcomm : curry2LIE
          (∫ y, f y • iteratedFDeriv ℝ 2 logNormFn (z - sphereInversion R_inv y)) =
          ∫ y, f y • fderiv ℝ (fderiv ℝ logNormFn) (z - sphereInversion R_inv y) := by
        have hci := (curry2CLM.integral_comp_comm hint2).symm
        change curry2CLM
          (∫ y, f y • iteratedFDeriv ℝ 2 logNormFn (z - sphereInversion R_inv y)) = _
        rw [hci]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        ext v w
        change (curry2LIE
          (f y • iteratedFDeriv ℝ 2 logNormFn (z - sphereInversion R_inv y)) v) w = _
        rw [map_smul]; unfold curry2LIE
        rw [TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two]
      have hq_eq : curry2LIE (iteratedFDeriv ℝ 2 logNormFn z) =
          fderiv ℝ (fderiv ℝ logNormFn) z :=
        TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two _ z
      rw [hfd2, ← hcomm, ← hq_eq, ← map_smul, ← map_sub, LinearIsometryEquiv.symm_apply_apply]
    have hd_symm := ((hW_d3 x hx).sub
      ((((contDiffAt_log_norm hx0).iteratedFDeriv_right (m := 1) (i := 2)
        (by simp)).differentiableAt one_ne_zero).hasFDerivAt.const_smul
        (reflMass f))).congr_of_eventuallyEq hu_ev2_symm
    exact (curry2LIE.hasFDerivAt.comp x hd_symm).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (curry2LIE.apply_symm_apply _).symm)
  have hu_d3_cont : ContinuousOn (fderiv ℝ (fderiv ℝ (fderiv ℝ (reflPot R_inv f)))) U := by
    have hψ3_c : ContinuousOn (fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn)) ({0}ᶜ : Set R2) :=
      fun z hz ↦ (((contDiffAt_log_norm
        (Set.mem_compl_singleton_iff.mp hz)).iteratedFDeriv_right (m := 1) (i := 2)
        (by simp)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    have hint_c : ContinuousOn
        (fun x ↦ ∫ y, f y • fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn)
          (x - sphereInversion R_inv y)) U :=
      continuousOn_of_dominated
        (F := fun x y ↦
          f y • fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn) (x - sphereInversion R_inv y))
        (bound := (Metric.closedBall 0 (R + d)).indicator
          (fun _ ↦ supNormOn f Set.univ * (L₃ * (c₁ * d) ^ (-3 : ℝ))))
        (fun x hx ↦ (integrable_of_continuousOn_annulus_zero_outside
          (g := fun y ↦
            f y • fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn) (x - sphereInversion R_inv y))
          hΩ'_meas hΩ'_fin
          (hf_cont.continuousOn.smul (hψ3_c.comp (continuousOn_const.sub hinv_cont)
            fun y hy ↦ Set.mem_compl_singleton_iff.mpr (hne_inv x hx y hy)))
          (fun y hy ↦ by simp only [hf_zero_Ω' y hy, zero_smul])
          (fun y hy ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hf_le_M y) (h3_bnd x hx y hy) (norm_nonneg _) hM_nn)).1)
        (fun x hx ↦ ae_of_all _ fun y ↦ by
          by_cases hy : y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3)
          · rw [Set.indicator_of_mem (hΩ'_sub_K hy), norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hf_le_M y) (h3_bnd x hx y hy) (norm_nonneg _) hM_nn
          · rw [hf_zero_Ω' y hy, zero_smul, norm_zero]
            by_cases hyK : y ∈ Metric.closedBall (0 : R2) (R + d)
            · rw [Set.indicator_of_mem hyK]; positivity
            · rw [Set.indicator_of_notMem hyK])
        ((integrableOn_const (C := supNormOn f Set.univ * (L₃ * (c₁ * d) ^ (-3 : ℝ)))
          (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall)
        (ae_of_all _ fun y ↦ by
          by_cases hy : y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3)
          · exact ContinuousOn.smul (f := fun _ : R2 ↦ f y) continuousOn_const
              (hψ3_c.comp (continuousOn_id.sub continuousOn_const)
                fun x hx ↦ Set.mem_compl_singleton_iff.mpr (hne_inv x hx y hy))
          · simp_rw [hf_zero_Ω' y hy, zero_smul]; exact continuousOn_const)
    have hq_c : ContinuousOn
        (fun x ↦ reflMass f • fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn) x) U :=
      ContinuousOn.smul (f := fun _ : R2 ↦ reflMass f) continuousOn_const
        (hψ3_c.mono fun x hx ↦
          Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by linarith [hU_lo x hx])))
    have hcomp_c : ContinuousOn (fun x ↦
        curry2CLM.comp
          ((∫ y, f y • fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn)
            (x - sphereInversion R_inv y)) -
            reflMass f • fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn) x)) U :=
      ((ContinuousLinearMap.compL ℝ R2 (R2 [×2]→L[ℝ] ℝ) (R2 →L[ℝ] R2 →L[ℝ] ℝ))
        curry2CLM).continuous.comp_continuousOn (hint_c.sub hq_c)
    exact hcomp_c.congr fun x hx ↦ (hu_d3_all x hx).fderiv
  exact ⟨hu_d1_all, hu_d2_all, hu_d3_all, hu_d3_cont⟩

private lemma reflPot_fderiv_bounds {L₁ L₂ L₃ c₀ c₁ R d R_inv B_hi : ℝ}
    (hL1_pos : 0 < L₁) (hL2_pos : 0 < L₂) (hL3_pos : 0 < L₃)
    (hL1 : ∀ {z : R2}, z ≠ 0 → ‖iteratedFDeriv ℝ 1 logNormFn z‖ ≤ L₁ * ‖z‖ ^ (-(1 : ℕ) : ℝ))
    (hL2 : ∀ {z : R2}, z ≠ 0 → ‖iteratedFDeriv ℝ 2 logNormFn z‖ ≤ L₂ * ‖z‖ ^ (-(2 : ℕ) : ℝ))
    (hL3 : ∀ {z : R2}, z ≠ 0 → ‖iteratedFDeriv ℝ 3 logNormFn z‖ ≤ L₃ * ‖z‖ ^ (-(3 : ℕ) : ℝ))
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hd : 0 < d) (hRd : c₀ * d ≤ R)
    {U : Set R2} (hU_lo : ∀ x ∈ U, (5 / 6 : ℝ) * R ≤ ‖x‖)
    (hsep : ∀ x ∈ U, ∀ y ∈ annulusSet 0 (R + d / 3) (R + 2 * d / 3),
      c₁ * d ≤ ‖x - sphereInversion R_inv y‖ ∧ ‖x - sphereInversion R_inv y‖ ≤ B_hi)
    {f : R2 → ℝ} (hf_cont : Continuous f)
    (hsupp : Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3))
    (hu_d1_all : ∀ x ∈ U, HasFDerivAt (reflPot R_inv f)
      ((∫ y, f y • fderiv ℝ logNormFn (x - sphereInversion R_inv y)) -
        reflMass f • fderiv ℝ logNormFn x) x)
    (hu_d2_all : ∀ x ∈ U, HasFDerivAt (fderiv ℝ (reflPot R_inv f))
      ((∫ y, f y • fderiv ℝ (fderiv ℝ logNormFn) (x - sphereInversion R_inv y)) -
        reflMass f • fderiv ℝ (fderiv ℝ logNormFn) x) x)
    (hu_d3_all : ∀ x ∈ U, HasFDerivAt (fderiv ℝ (fderiv ℝ (reflPot R_inv f)))
      (curry2CLM.comp
        ((∫ y, f y • fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn) (x - sphereInversion R_inv y)) -
          reflMass f • fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn) x)) x) :
    ∀ x ∈ U,
      ‖fderiv ℝ (reflPot R_inv f) x‖ ≤
        (Real.pi * (1 + c₀⁻¹) * L₁ * c₁⁻¹ + 2 * (Real.pi * (1 + c₀⁻¹)) * L₁ * c₀⁻¹) *
          R * supNormOn f Set.univ ∧
      ‖fderiv ℝ (fderiv ℝ (reflPot R_inv f)) x‖ ≤
        (Real.pi * (1 + c₀⁻¹) * L₂ * c₁⁻¹ ^ 2 + 4 * (Real.pi * (1 + c₀⁻¹)) * L₂ * c₀⁻¹ ^ 2) *
          R * d⁻¹ * supNormOn f Set.univ ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (reflPot R_inv f))) x‖ ≤
        (Real.pi * (1 + c₀⁻¹) * L₃ * c₁⁻¹ ^ 3 + 8 * (Real.pi * (1 + c₀⁻¹)) * L₃ * c₀⁻¹ ^ 3) *
          R * d ^ (-2 : ℝ) * supNormOn f Set.univ := by
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hd_le_R : d ≤ c₀⁻¹ * R := by rw [← div_eq_inv_mul, le_div_iff₀ hc₀, mul_comm]; exact hRd
  obtain ⟨hΩ'_sub_K, _, _, hM_nn, hf_le_M, hf_zero_Ω', hΩ'_meas, hΩ'_fin⟩ :=
    midAnnulus_supp_props hd hf_cont hsupp
  have hvol_Ω' := volume_real_annulus_mid_le hc₀ hd hRd
  have hQ_le := reflMass_abs_le hc₀ hd hRd hf_cont hsupp
  have hne_inv : ∀ x ∈ U, ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
      x - sphereInversion R_inv y ≠ 0 := fun x hx y hy ↦
    norm_ne_zero_iff.mp (by linarith [(hsep x hx y hy).1, mul_pos hc₁ hd])
  have hinv_cont := continuousOn_sphereInversion_midAnnulus hR hd R_inv
  have hsep_pow (m : ℕ) {x y} (hx : x ∈ U)
      (hy : y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3)) :
      ‖x - sphereInversion R_inv y‖ ^ (-(m : ℝ)) ≤ (c₁ * d) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) (hsep x hx y hy).1
      (Nat.cast_nonneg m))
  have h_int_bound : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (m : ℕ) {Lm : ℝ} (hLm : 0 ≤ Lm) {ψ : R2 → F},
      (∀ x ∈ U, ContinuousOn (fun y ↦ f y • ψ (x - sphereInversion R_inv y))
        (annulusSet 0 (R + d / 3) (R + 2 * d / 3))) →
      (∀ x ∈ U, ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
        ‖ψ (x - sphereInversion R_inv y)‖ ≤ Lm * (c₁ * d) ^ (-((m + 1 : ℕ) : ℝ))) →
      ∀ x ∈ U, ‖∫ y, f y • ψ (x - sphereInversion R_inv y)‖ ≤
        ((Real.pi * (1 + c₀⁻¹)) * Lm * c₁⁻¹ ^ (m + 1)) * R * d ^ (-(m : ℝ)) *
          supNormOn f Set.univ := by
    intro F _ _ m Lm hLm ψ hcont hψ_bnd x hx
    have hpt : ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
        ‖f y • ψ (x - sphereInversion R_inv y)‖ ≤
          supNormOn f Set.univ * Lm * (c₁ * d) ^ (-((m + 1 : ℕ) : ℝ)) := fun y hy ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hf_le_M y) (hψ_bnd x hx y hy) (norm_nonneg _) hM_nn).trans_eq (by ring)
    have hint_all := integrable_of_continuousOn_annulus_zero_outside hΩ'_meas hΩ'_fin
      (hcont x hx) (fun y hy ↦ by simp only [hf_zero_Ω' y hy, zero_smul]) hpt
    have heq : (∫ y, f y • ψ (x - sphereInversion R_inv y)) =
        ∫ y in annulusSet 0 (R + d / 3) (R + 2 * d / 3),
          f y • ψ (x - sphereInversion R_inv y) := by
      rw [← integral_indicator hΩ'_meas]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3) <;>
        simp [hy, hf_zero_Ω']
    have hd_pow : d * (c₁ * d) ^ (-((m + 1 : ℕ) : ℝ)) = c₁⁻¹ ^ (m + 1) * d ^ (-(m : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv, ← inv_pow,
        ← Real.rpow_natCast d (m + 1), ← Real.rpow_neg hd.le]
      calc d * (c₁⁻¹ ^ (m + 1) * d ^ (-((m + 1 : ℕ) : ℝ)))
          = c₁⁻¹ ^ (m + 1) * (d ^ (1 : ℝ) * d ^ (-((m + 1 : ℕ) : ℝ))) := by
              rw [Real.rpow_one]; ring
        _ = c₁⁻¹ ^ (m + 1) * d ^ (-(m : ℝ)) := by
              rw [← Real.rpow_add hd]; congr 2; push_cast; ring
    have hrpow_nn : 0 ≤ supNormOn f Set.univ * Lm * (c₁ * d) ^ (-((m + 1 : ℕ) : ℝ)) :=
      mul_nonneg (mul_nonneg hM_nn hLm) (Real.rpow_nonneg (by positivity) _)
    rw [heq]
    calc ‖∫ y in annulusSet 0 (R + d / 3) (R + 2 * d / 3),
            f y • ψ (x - sphereInversion R_inv y)‖
        ≤ ∫ y in annulusSet 0 (R + d / 3) (R + 2 * d / 3),
            ‖f y • ψ (x - sphereInversion R_inv y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in annulusSet 0 (R + d / 3) (R + 2 * d / 3),
            supNormOn f Set.univ * Lm * (c₁ * d) ^ (-((m + 1 : ℕ) : ℝ)) :=
          setIntegral_mono_on hint_all.integrableOn.norm
            (integrableOn_const
              (C := supNormOn f Set.univ * Lm * (c₁ * d) ^ (-((m + 1 : ℕ) : ℝ)))
              (hs := hΩ'_fin)) hΩ'_meas hpt
      _ = volume.real (annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3)) *
            (supNormOn f Set.univ * Lm * (c₁ * d) ^ (-((m + 1 : ℕ) : ℝ))) := by
          simp [Measure.real]
      _ ≤ ((Real.pi * (1 + c₀⁻¹)) * R * d) *
            (supNormOn f Set.univ * Lm * (c₁ * d) ^ (-((m + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hvol_Ω' hrpow_nn
      _ = ((Real.pi * (1 + c₀⁻¹)) * Lm * c₁⁻¹ ^ (m + 1)) * R * d ^ (-(m : ℝ)) *
            supNormOn f Set.univ := by
          calc ((Real.pi * (1 + c₀⁻¹)) * R * d) *
                (supNormOn f Set.univ * Lm * (c₁ * d) ^ (-((m + 1 : ℕ) : ℝ)))
              = (Real.pi * (1 + c₀⁻¹)) * Lm *
                  (d * (c₁ * d) ^ (-((m + 1 : ℕ) : ℝ))) * R * supNormOn f Set.univ := by ring
            _ = _ := by rw [hd_pow]; ring
  intro x hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hU_lo x hx])
  have hφ_le (m : ℕ) (Lm : ℝ) (hLm_nn : 0 ≤ Lm) (hLm : ∀ {z : R2}, z ≠ 0 →
      ‖iteratedFDeriv ℝ (m + 1) logNormFn z‖ ≤ Lm * ‖z‖ ^ (-((m + 1 : ℕ) : ℝ))) :
      ‖iteratedFDeriv ℝ (m + 1) logNormFn x‖ ≤ Lm * ((5 / 6 : ℝ) * R)⁻¹ ^ (m + 1) := by
    have h := hLm hx0
    rw [Real.rpow_neg (norm_nonneg x), Real.rpow_natCast, ← inv_pow] at h
    exact h.trans (by gcongr; exact hU_lo x hx)
  have hq_scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) (Lm : ℝ)
      (hLm_nn : 0 ≤ Lm) (v : F) (hv : ‖v‖ ≤ Lm * ((5 / 6 : ℝ) * R)⁻¹ ^ (m + 1)) :
      ‖reflMass f • v‖ ≤
        (2 ^ (m + 1) * (Real.pi * (1 + c₀⁻¹)) * Lm * c₀⁻¹ ^ (m + 1)) * R * d ^ (-(m : ℝ)) *
          supNormOn f Set.univ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hd_neg : d ^ (-(m : ℝ)) = d⁻¹ ^ m := by
      rw [Real.rpow_neg hd.le, Real.rpow_natCast, inv_pow]
    have hR_inv_le : R⁻¹ ≤ c₀⁻¹ * d⁻¹ := by
      rw [← mul_inv]; exact (inv_le_inv₀ hR (mul_pos hc₀ hd)).mpr hRd
    have hR_pow : R⁻¹ ^ m ≤ (c₀⁻¹ * d⁻¹) ^ m := pow_le_pow_left₀ (by positivity) hR_inv_le m
    have hR_id : R * ((5 / 6 : ℝ) * R)⁻¹ ^ (m + 1) = (6 / 5 : ℝ) ^ (m + 1) * R⁻¹ ^ m := by
      have h56 : ((5 / 6 : ℝ) * R)⁻¹ = (6 / 5 : ℝ) * R⁻¹ := by field_simp [hR.ne']
      rw [h56, mul_pow, pow_succ' R⁻¹]
      calc R * ((6 / 5 : ℝ) ^ (m + 1) * (R⁻¹ * R⁻¹ ^ m))
          = (6 / 5 : ℝ) ^ (m + 1) * (R * R⁻¹) * R⁻¹ ^ m := by ring
        _ = (6 / 5 : ℝ) ^ (m + 1) * R⁻¹ ^ m := by rw [mul_inv_cancel₀ hR.ne', mul_one]
    have h65 : (6 / 5 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) := by gcongr; norm_num
    calc |reflMass f| * ‖v‖
        ≤ ((Real.pi * (1 + c₀⁻¹)) * R * d * supNormOn f Set.univ) *
            (Lm * ((5 / 6 : ℝ) * R)⁻¹ ^ (m + 1)) :=
          mul_le_mul hQ_le hv (norm_nonneg _) (by positivity)
      _ ≤ ((Real.pi * (1 + c₀⁻¹)) * R * (c₀⁻¹ * R) * supNormOn f Set.univ) *
            (Lm * ((5 / 6 : ℝ) * R)⁻¹ ^ (m + 1)) := by gcongr
      _ = (Real.pi * (1 + c₀⁻¹)) * Lm * c₀⁻¹ * supNormOn f Set.univ * R *
            (R * ((5 / 6 : ℝ) * R)⁻¹ ^ (m + 1)) := by ring
      _ = (Real.pi * (1 + c₀⁻¹)) * Lm * c₀⁻¹ * supNormOn f Set.univ * R *
            ((6 / 5 : ℝ) ^ (m + 1) * R⁻¹ ^ m) := by rw [hR_id]
      _ ≤ (Real.pi * (1 + c₀⁻¹)) * Lm * c₀⁻¹ * supNormOn f Set.univ * R *
            ((2 : ℝ) ^ (m + 1) * (c₀⁻¹ * d⁻¹) ^ m) := by gcongr
      _ = (2 ^ (m + 1) * (Real.pi * (1 + c₀⁻¹)) * Lm * c₀⁻¹ ^ (m + 1)) * R * d ^ (-(m : ℝ)) *
            supNormOn f Set.univ := by rw [hd_neg, mul_pow]; ring
  have hfd1_c : ContinuousOn (fderiv ℝ logNormFn) ({0}ᶜ : Set R2) :=
    fun z hz ↦ ((contDiffAt_log_norm (Set.mem_compl_singleton_iff.mp hz)).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  have hfd2_c : ContinuousOn (fderiv ℝ (fderiv ℝ logNormFn)) ({0}ᶜ : Set R2) :=
    fun z hz ↦ (((contDiffAt_log_norm (Set.mem_compl_singleton_iff.mp hz)).fderiv_right (m := 1)
      (by simp)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hfd3_c : ContinuousOn (fderiv ℝ (iteratedFDeriv ℝ 2 logNormFn)) ({0}ᶜ : Set R2) :=
    fun z hz ↦ (((contDiffAt_log_norm (Set.mem_compl_singleton_iff.mp hz)).iteratedFDeriv_right
      (m := 1) (i := 2) (by simp)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  refine ⟨?_, ?_, ?_⟩
  · rw [(hu_d1_all x hx).fderiv]
    have hw1 := h_int_bound 0 hL1_pos.le
      (fun x' hx' ↦ hf_cont.continuousOn.smul (hfd1_c.comp (continuousOn_const.sub hinv_cont)
        fun y hy ↦ Set.mem_compl_singleton_iff.mpr (hne_inv x' hx' y hy)))
      (fun x' hx' y hy ↦ by
        have h := hL1 (hne_inv x' hx' y hy); rw [norm_iteratedFDeriv_one] at h
        exact h.trans (mul_le_mul_of_nonneg_left (by simpa using hsep_pow 1 hx' hy) hL1_pos.le))
      x hx
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hw1
    have hq1 := hq_scale 0 L₁ hL1_pos.le _
      (by simpa [norm_iteratedFDeriv_one] using hφ_le 0 L₁ hL1_pos.le hL1)
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hq1
    exact (norm_sub_le _ _).trans ((add_le_add hw1 hq1).trans_eq (by ring))
  · rw [(hu_d2_all x hx).fderiv]
    have hw2 := h_int_bound 1 hL2_pos.le
      (fun x' hx' ↦ hf_cont.continuousOn.smul (hfd2_c.comp (continuousOn_const.sub hinv_cont)
        fun y hy ↦ Set.mem_compl_singleton_iff.mpr (hne_inv x' hx' y hy)))
      (fun x' hx' y hy ↦ by
        have h := hL2 (hne_inv x' hx' y hy)
        rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
        exact h.trans (mul_le_mul_of_nonneg_left (by simpa using hsep_pow 2 hx' hy) hL2_pos.le))
      x hx
    rw [Nat.cast_one, Real.rpow_neg_one] at hw2
    have hq2 := hq_scale 1 L₂ hL2_pos.le _ (by
      have h := hφ_le 1 L₂ hL2_pos.le hL2
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h)
    rw [Nat.cast_one, Real.rpow_neg_one] at hq2
    exact (norm_sub_le _ _).trans ((add_le_add hw2 hq2).trans_eq (by norm_num; ring))
  · rw [(hu_d3_all x hx).fderiv]
    have hw3 := h_int_bound 2 hL3_pos.le
      (fun x' hx' ↦ hf_cont.continuousOn.smul (hfd3_c.comp (continuousOn_const.sub hinv_cont)
        fun y hy ↦ Set.mem_compl_singleton_iff.mpr (hne_inv x' hx' y hy)))
      (fun x' hx' y hy ↦ by
        have h := hL3 (hne_inv x' hx' y hy); rw [← norm_fderiv_iteratedFDeriv] at h
        exact h.trans (mul_le_mul_of_nonneg_left (by simpa using hsep_pow 3 hx' hy) hL3_pos.le))
      x hx
    rw [Nat.cast_ofNat] at hw3
    have hq3 := hq_scale 2 L₃ hL3_pos.le _ (by
      have h := hφ_le 2 L₃ hL3_pos.le hL3
      rwa [← norm_fderiv_iteratedFDeriv] at h)
    rw [Nat.cast_ofNat] at hq3
    exact (opNorm_curry2CLM_comp_le _).trans ((norm_sub_le _ _).trans
      ((add_le_add hw3 hq3).trans_eq (by norm_num; ring)))

private lemma reflected_log_potential_core {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d R_inv B_hi : ℝ}, 0 < d → c₀ * d ≤ R → 0 < R_inv → 0 < B_hi →
      ∀ {U : Set R2}, IsOpen U → annulusSet 0 R (R + d) ⊆ U →
        (∀ x ∈ U, (5 / 6 : ℝ) * R ≤ ‖x‖) →
        (∀ x ∈ U, ∀ y ∈ annulusSet 0 (R + d / 3) (R + 2 * d / 3),
          c₁ * d ≤ ‖x - sphereInversion R_inv y‖ ∧
            ‖x - sphereInversion R_inv y‖ ≤ B_hi) →
        ∀ {f : R2 → ℝ}, MemHolder α f →
          Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3) →
          (((∀ x ∈ annulusSet 0 R (R + d), DifferentiableAt ℝ (reflPot R_inv f) x) ∧
            (∀ x ∈ annulusSet 0 R (R + d), DifferentiableAt ℝ (fderiv ℝ (reflPot R_inv f)) x) ∧
            MemHolder α ((annulusSet 0 R (R + d)).domRestrict (fderiv ℝ (reflPot R_inv f))) ∧
            MemHolder α
              ((annulusSet 0 R (R + d)).domRestrict (iteratedFDeriv ℝ 2 (reflPot R_inv f)))) ∧
           (supNormOn (fderiv ℝ (reflPot R_inv f)) (annulusSet 0 R (R + d)) ≤
              C * R * supNormOn f Set.univ ∧
            c1HolderSeminormOn α (reflPot R_inv f) (annulusSet 0 R (R + d)) ≤
              C * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * supNormOn f Set.univ ∧
            supNormOn (iteratedFDeriv ℝ 2 (reflPot R_inv f)) (annulusSet 0 R (R + d)) ≤
              C * R * d ^ (-1 : ℝ) * supNormOn f Set.univ ∧
            c2HolderSeminormOn α (reflPot R_inv f) (annulusSet 0 R (R + d)) ≤
              C * R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * supNormOn f Set.univ)) := by
  obtain ⟨L₁, hL1_pos, hL1⟩ := norm_iteratedFDeriv_log_norm_le (k := 1) le_rfl
  obtain ⟨L₂, hL2_pos, hL2⟩ := norm_iteratedFDeriv_log_norm_le (k := 2) (by norm_num)
  obtain ⟨L₃, hL3_pos, hL3⟩ := norm_iteratedFDeriv_log_norm_le (k := 3) (by norm_num)
  obtain ⟨C_tot, hC_tot_pos, h_c2_bounds⟩ :=
    annulus_c2_bounds_of_fderiv_three hα0 hα1 hc₀
      (B₁ := Real.pi * (1 + c₀⁻¹) * L₁ * c₁⁻¹ + 2 * (Real.pi * (1 + c₀⁻¹)) * L₁ * c₀⁻¹)
      (B₂ := Real.pi * (1 + c₀⁻¹) * L₂ * c₁⁻¹ ^ 2 + 4 * (Real.pi * (1 + c₀⁻¹)) * L₂ * c₀⁻¹ ^ 2)
      (B₃ := Real.pi * (1 + c₀⁻¹) * L₃ * c₁⁻¹ ^ 3 + 8 * (Real.pi * (1 + c₀⁻¹)) * L₃ * c₀⁻¹ ^ 3)
      (by positivity) (by positivity) (by positivity)
  refine ⟨C_tot, hC_tot_pos,
    fun {R d R_inv B_hi} hd hRd hR_inv _ {U} hU_open hΩ_sub_U hU_lo hsep {f} hf hsupp ↦ ?_⟩
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hf_cont : Continuous f := hf.choose_spec.continuous (NNReal.coe_pos.mp hα0)
  obtain ⟨hu_d1_all, hu_d2_all, hu_d3_all, hu_d3_cont⟩ :=
    reflPot_hasFDerivAt_all hL1_pos hL2_pos hL3_pos hL1 hL2 hL3 hc₁ hR hd hR_inv
      hU_open hU_lo hsep hf_cont hsupp
  have hU_bounds := reflPot_fderiv_bounds hL1_pos hL2_pos hL3_pos hL1 hL2 hL3 hc₀ hc₁ hd hRd
    hU_lo hsep hf_cont hsupp hu_d1_all hu_d2_all hu_d3_all
  have hfu_cd1 : ContDiffOn ℝ 1 (fderiv ℝ (reflPot R_inv f)) (annulusSet 0 R (R + d)) := by
    rw [show (1 : WithTop ℕ∞) = ((0 + 1 : ℕ) : WithTop ℕ∞) by norm_num, Nat.cast_add_one,
      contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_annulusSet 0 R (R + d))]
    refine ⟨fun x hx ↦ (hu_d2_all x (hΩ_sub_U hx)).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx ↦ (hu_d3_all x (hΩ_sub_U hx)).differentiableAt.continuousAt.continuousWithinAt
  have hffu_cd1 :
      ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ (reflPot R_inv f))) (annulusSet 0 R (R + d)) := by
    rw [show (1 : WithTop ℕ∞) = ((0 + 1 : ℕ) : WithTop ℕ∞) by norm_num, Nat.cast_add_one,
      contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_annulusSet 0 R (R + d))]
    refine ⟨fun x hx ↦ (hu_d3_all x (hΩ_sub_U hx)).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact hu_d3_cont.mono hΩ_sub_U
  exact h_c2_bounds hd hRd (supNormOn_nonneg Set.univ_nonempty)
    (fun x hx ↦ (hu_d1_all x (hΩ_sub_U hx)).differentiableAt)
    (fun x hx ↦ (hu_d2_all x (hΩ_sub_U hx)).differentiableAt)
    hfu_cd1 hffu_cd1
    (fun x hx ↦ (hU_bounds x (hΩ_sub_U hx)).1)
    (fun x hx ↦ (hU_bounds x (hΩ_sub_U hx)).2.1)
    (fun x hx ↦ (hU_bounds x (hΩ_sub_U hx)).2.2)

/-- **Lemma 5.3 (`lemma2`, lines 927–946 of `holder1906.tex`)**: `C^{1,α}` and `C^{2,α}`
bounds on `Ω = annulusSet 0 R (R + d)` (`c₀ * d ≤ R`) for the reflected logarithmic volume potential
`u(x) = ∫ f(y) log ‖sphereInversion R x - y‖ dy` when
`supp(f) ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)`. -/
theorem reflected_log_potential_bounds {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d : ℝ}, 0 < d → c₀ * d ≤ R →
      ∀ {f : R2 → ℝ}, MemHolder α f →
        Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3) →
        let Ω := annulusSet 0 R (R + d)
        let u : R2 → ℝ := fun x ↦ ∫ y, f y * Real.log ‖sphereInversion R x - y‖
        supNormOn (fderiv ℝ u) Ω ≤ C * R * supNormOn f Set.univ ∧
        c1HolderSeminormOn α u Ω ≤
          C * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * supNormOn f Set.univ ∧
        supNormOn (iteratedFDeriv ℝ 2 u) Ω ≤
          C * R * d ^ (-1 : ℝ) * supNormOn f Set.univ ∧
        c2HolderSeminormOn α u Ω ≤
          C * R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * supNormOn f Set.univ := by
  let c₁ : ℝ := c₀ / (6 * c₀ + 6)
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨C, hC, hcore⟩ := reflected_log_potential_core hα0 hα1 hc₀ hc₁
  refine ⟨C, hC, fun {R d} hd hRd {f} hf hsupp ↦ ?_⟩
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hc₁d_le : c₁ * d ≤ R / 6 := by
    have h1 : c₁ ≤ c₀ / 6 := by
      dsimp only [c₁]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg c₀]
    calc c₁ * d ≤ (c₀ / 6) * d := mul_le_mul_of_nonneg_right h1 hd.le
      _ = (c₀ * d) / 6 := by ring
      _ ≤ R / 6 := div_le_div_of_nonneg_right hRd (by norm_num)
  let U : Set R2 := annulusSet 0 (R - c₁ * d) (R + d)
  exact (hcore hd hRd hR (by positivity : 0 < 2 * (R + d))
    (isOpen_annulusSet 0 (R - c₁ * d) (R + d))
    (fun x hx ↦ by
      rw [mem_annulusSet_iff, dist_zero_right] at hx ⊢
      exact ⟨by linarith [hx.1, mul_pos hc₁ hd], hx.2⟩)
    (fun x hx ↦ by rw [mem_annulusSet_iff, dist_zero_right] at hx; linarith [hx.1, hc₁d_le])
    (fun x hx y hy ↦ by
      rw [mem_annulusSet_iff, dist_zero_right] at hx hy
      have hy_pos : 0 < ‖y‖ := by linarith [hy.1]
      have hinv_norm : ‖sphereInversion R y‖ = R ^ 2 / ‖y‖ := by
        rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp [hy_pos.ne']
      have hinv_le : R ^ 2 / ‖y‖ ≤ R - 2 * c₁ * d := by
        rw [div_le_iff₀ hy_pos]
        have hratio : 2 * c₁ * (R + d / 3) ≤ R / 3 := by
          have h1 : 2 * c₁ * (R + d / 3) = (2 * c₀ * (R + d / 3)) / (6 * c₀ + 6) := by
            dsimp only [c₁]; ring
          rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_pos hc₀ hd]
        nlinarith [hy.1]
      exact ⟨by linarith [norm_sub_norm_le x (sphereInversion R y), hx.1, hinv_norm, hinv_le],
        by linarith [norm_sub_le x (sphereInversion R y), hx.2, hinv_norm, hinv_le,
          mul_pos hc₁ hd]⟩)
    hf hsupp).2

/-- Differentiability and `α`-Hölder membership on `Ω = annulusSet 0 R (R + d)` for the inner-circle
reflected logarithmic potential of Lemma 5.3 (`lemma2`). -/
theorem regular_reflected_log_potential {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {c₀ R d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (hRd : c₀ * d ≤ R)
    {f : R2 → ℝ} (hf : MemHolder α f)
    (hsupp : Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)) :
    let Ω := annulusSet 0 R (R + d)
    let u : R2 → ℝ := fun x ↦ ∫ y, f y * Real.log ‖sphereInversion R x - y‖
    (∀ x ∈ Ω, DifferentiableAt ℝ u x) ∧ (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
    MemHolder α (Ω.domRestrict (fderiv ℝ u)) ∧
    MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u)) := by
  let c₁ : ℝ := c₀ / (6 * c₀ + 6)
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨_, _, hcore⟩ := reflected_log_potential_core hα0 hα1 hc₀ hc₁
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hc₁d_le : c₁ * d ≤ R / 6 := by
    have h1 : c₁ ≤ c₀ / 6 := by
      dsimp only [c₁]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg c₀]
    calc c₁ * d ≤ (c₀ / 6) * d := mul_le_mul_of_nonneg_right h1 hd.le
      _ = (c₀ * d) / 6 := by ring
      _ ≤ R / 6 := div_le_div_of_nonneg_right hRd (by norm_num)
  exact (hcore hd hRd hR (by positivity : 0 < 2 * (R + d))
    (isOpen_annulusSet 0 (R - c₁ * d) (R + d))
    (fun x hx ↦ by
      rw [mem_annulusSet_iff, dist_zero_right] at hx ⊢
      exact ⟨by linarith [hx.1, mul_pos hc₁ hd], hx.2⟩)
    (fun x hx ↦ by rw [mem_annulusSet_iff, dist_zero_right] at hx; linarith [hx.1, hc₁d_le])
    (fun x hx y hy ↦ by
      rw [mem_annulusSet_iff, dist_zero_right] at hx hy
      have hy_pos : 0 < ‖y‖ := by linarith [hy.1]
      have hinv_norm : ‖sphereInversion R y‖ = R ^ 2 / ‖y‖ := by
        rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp [hy_pos.ne']
      have hinv_le : R ^ 2 / ‖y‖ ≤ R - 2 * c₁ * d := by
        rw [div_le_iff₀ hy_pos]
        have hratio : 2 * c₁ * (R + d / 3) ≤ R / 3 := by
          have h1 : 2 * c₁ * (R + d / 3) = (2 * c₀ * (R + d / 3)) / (6 * c₀ + 6) := by
            dsimp only [c₁]; ring
          rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_pos hc₀ hd]
        nlinarith [hy.1]
      exact ⟨by linarith [norm_sub_norm_le x (sphereInversion R y), hx.1, hinv_norm, hinv_le],
        by linarith [norm_sub_le x (sphereInversion R y), hx.2, hinv_norm, hinv_le,
          mul_pos hc₁ hd]⟩)
    hf hsupp).1

private lemma outer_separation_bounds {c₀ R d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d)
    (hRd : c₀ * d ≤ R) :
    ∀ x ∈ annulusSet (0 : R2) R (R + d + (1 / 6 : ℝ) * d),
      ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
        (1 / 6 : ℝ) * d ≤ ‖x - sphereInversion (R + d) y‖ ∧
          ‖x - sphereInversion (R + d) y‖ ≤ (3 + c₀⁻¹) * (R + d) := by
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  let r₀ : ℝ := R + d
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  intro x hx y hy
  rw [mem_annulusSet_iff, dist_zero_right] at hx hy
  have hy_pos : 0 < ‖y‖ := by linarith [hy.1]
  have hinv_norm : ‖sphereInversion r₀ y‖ = r₀ ^ 2 / ‖y‖ := by
    rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hy_pos.ne']
  have hinv_ge : r₀ + 2 * (1 / 6 : ℝ) * d ≤ r₀ ^ 2 / ‖y‖ := by
    rw [le_div_iff₀ hy_pos]
    have hy_lt : ‖y‖ ≤ r₀ - d / 3 := by dsimp [r₀]; linarith [hy.2]
    have hprod : (r₀ + 2 * (1 / 6 : ℝ) * d) * ‖y‖ ≤ (r₀ + d / 3) * (r₀ - d / 3) := by
      have : r₀ + 2 * (1 / 6 : ℝ) * d = r₀ + d / 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hy_lt (by positivity)
    nlinarith [sq_pos_of_pos hd]
  have hinv_hi : r₀ ^ 2 / ‖y‖ ≤ (1 + c₀⁻¹) * r₀ := by
    rw [div_le_iff₀ hy_pos]
    have hd_le_R : d ≤ c₀⁻¹ * R := by rw [← div_eq_inv_mul, le_div_iff₀ hc₀, mul_comm]; exact hRd
    have hr₀_le : r₀ ≤ (1 + c₀⁻¹) * R := by dsimp [r₀]; linarith
    have h1 : r₀ ^ 2 ≤ ((1 + c₀⁻¹) * r₀) * R := by
      calc r₀ ^ 2 = r₀ * r₀ := sq r₀
        _ ≤ r₀ * ((1 + c₀⁻¹) * R) := mul_le_mul_of_nonneg_left hr₀_le hr₀.le
        _ = ((1 + c₀⁻¹) * r₀) * R := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hy.1] : R ≤ ‖y‖) (by positivity))
  have htri_lo := norm_sub_norm_le (sphereInversion r₀ y) x
  rw [norm_sub_rev] at htri_lo
  have hx_lt2 : ‖x‖ ≤ 2 * r₀ := by dsimp [r₀] at hx ⊢; linarith [hx.2]
  exact ⟨by dsimp [r₀] at hinv_norm hinv_ge ⊢; linarith [htri_lo, hinv_norm, hinv_ge, hx.2],
    by dsimp [r₀] at hinv_norm hinv_hi hx_lt2 ⊢
       linarith [norm_sub_le x (sphereInversion (R + d) y), hx_lt2, hinv_norm, hinv_hi]⟩

/-- **Outer-circle analogue of Lemma 5.3 (`lemma2`)**: `C^{1,α}` and `C^{2,α}` bounds on
`Ω = annulusSet 0 R (R + d)` (`c₀ * d ≤ R`) for the reflected logarithmic volume potential
`u(x) = ∫ f(y) log ‖sphereInversion (R + d) x - y‖ dy` across the exterior circle `∂B_{R+d}` when
`supp(f) ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)`. -/
theorem reflected_log_potential_bounds_outer {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d : ℝ}, 0 < d → c₀ * d ≤ R →
      ∀ {f : R2 → ℝ}, MemHolder α f →
        Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3) →
        let Ω := annulusSet 0 R (R + d)
        let u : R2 → ℝ := fun x ↦ ∫ y, f y * Real.log ‖sphereInversion (R + d) x - y‖
        supNormOn (fderiv ℝ u) Ω ≤ C * R * supNormOn f Set.univ ∧
        c1HolderSeminormOn α u Ω ≤
          C * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * supNormOn f Set.univ ∧
        supNormOn (iteratedFDeriv ℝ 2 u) Ω ≤
          C * R * d ^ (-1 : ℝ) * supNormOn f Set.univ ∧
        c2HolderSeminormOn α u Ω ≤
          C * R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * supNormOn f Set.univ := by
  obtain ⟨C, hC, hcore⟩ := reflected_log_potential_core hα0 hα1 hc₀ (by norm_num : (0 : ℝ) < 1 / 6)
  refine ⟨C, hC, fun {R d} hd hRd {f} hf hsupp ↦ ?_⟩
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  exact (hcore hd hRd (by positivity) (by positivity : 0 < (3 + c₀⁻¹) * (R + d))
    (isOpen_annulusSet 0 R (R + d + (1 / 6 : ℝ) * d))
    (fun x hx ↦ by
      rw [mem_annulusSet_iff, dist_zero_right] at hx ⊢
      exact ⟨hx.1, by linarith [hx.2]⟩)
    (fun x hx ↦ by rw [mem_annulusSet_iff, dist_zero_right] at hx; linarith [hx.1])
    (outer_separation_bounds hc₀ hd hRd) hf hsupp).2

/-- Differentiability and `α`-Hölder membership on `Ω = annulusSet 0 R (R + d)` for the outer-circle
reflected logarithmic potential across `∂B_{R+d}`. -/
theorem regular_reflected_log_potential_outer {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {c₀ R d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (hRd : c₀ * d ≤ R)
    {f : R2 → ℝ} (hf : MemHolder α f)
    (hsupp : Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)) :
    let Ω := annulusSet 0 R (R + d)
    let u : R2 → ℝ := fun x ↦ ∫ y, f y * Real.log ‖sphereInversion (R + d) x - y‖
    (∀ x ∈ Ω, DifferentiableAt ℝ u x) ∧ (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
    MemHolder α (Ω.domRestrict (fderiv ℝ u)) ∧
    MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u)) := by
  obtain ⟨_, _, hcore⟩ := reflected_log_potential_core hα0 hα1 hc₀ (by norm_num : (0 : ℝ) < 1 / 6)
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  exact (hcore hd hRd (by positivity) (by positivity : 0 < (3 + c₀⁻¹) * (R + d))
    (isOpen_annulusSet 0 R (R + d + (1 / 6 : ℝ) * d))
    (fun x hx ↦ by
      rw [mem_annulusSet_iff, dist_zero_right] at hx ⊢
      exact ⟨hx.1, by linarith [hx.2]⟩)
    (fun x hx ↦ by rw [mem_annulusSet_iff, dist_zero_right] at hx; linarith [hx.1])
    (outer_separation_bounds hc₀ hd hRd) hf hsupp).1

end Papers.arxiv_1906_09110

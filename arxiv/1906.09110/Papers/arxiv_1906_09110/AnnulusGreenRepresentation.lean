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
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient

/-!
# Neumann Green's Representation Formula on Inner Planar Annular Collars

This module formalizes Proposition 5.2 (`prop1`) of Cañulef-Aguilar and Henao
(`arXiv:1906.09110`), establishing Green's representation formula for inner-cutoff harmonic
functions on `Ω = annulusSet 0 R (R + d)` against `neumannGreenKernel R`.

## Main declarations
* `Papers.arxiv_1906_09110.radial_deriv_neumannGreenKernel_eq_zero`: equation `(5.3)` (`benedetto`).
* `Papers.arxiv_1906_09110.annulus_neumann_green_repr_inner`: Proposition 5.2 (`prop1`).

## Source correspondence
* Section 5.2, Proposition 5.2 (`prop1`, `benedetto`, lines 845–871 of `holder1906.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped ContDiff Gradient Interval NNReal RealInnerProductSpace Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-! ### Annulus Closure, Unique Differentiability, and Polar Integration -/

/-- Closure of a nondegenerate open annulus `{r₁ < dist x z < r₂}` (`0 ≤ r₁ < r₂`). -/
theorem closure_annulusSet_eq {z : R2} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    closure (annulusSet z r₁ r₂) = Metric.closedBall z r₂ \ Metric.ball z r₁ := by
  apply Subset.antisymm
  · refine closure_minimal (fun x hx ↦ ?_) (isClosed_closedBall.sdiff isOpen_ball)
    rw [mem_annulusSet_iff] at hx
    exact ⟨Metric.mem_closedBall.mpr hx.2.le, fun hb ↦ not_lt_of_ge (Metric.mem_ball.mp hb).le hx.1⟩
  · intro y hy
    rcases hy with ⟨hy2, hy1⟩
    rw [Metric.mem_closedBall] at hy2
    rw [Metric.mem_ball, not_lt] at hy1
    let u : R2 := if h0 : y = z then EuclideanSpace.single 0 1 else (dist y z)⁻¹ • (y - z)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; split_ifs with h0
      · simp [PiLp.norm_single]
      · have hd : 0 < dist y z := dist_pos.mpr h0
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm,
          inv_mul_cancel₀ hd.ne']
    have hy_eq : z + dist y z • u = y := by
      dsimp only [u]; split_ifs with h0
      · subst h0; simp
      · have hd : dist y z ≠ 0 := (dist_pos.mpr h0).ne'
        rw [smul_smul, mul_inv_cancel₀ hd, one_smul, add_sub_cancel]
    let m : ℝ := (r₁ + r₂) / 2
    let yn : ℕ → R2 := fun n ↦
      z + ((1 - ((n : ℝ) + 2)⁻¹) * dist y z + ((n : ℝ) + 2)⁻¹ * m) • u
    refine mem_closure_iff_seq_limit.mpr ⟨yn, fun n ↦ ?_, ?_⟩
    · have ht_pos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
      have ht_lt1 : ((n : ℝ) + 2)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      set rn := (1 - ((n : ℝ) + 2)⁻¹) * dist y z + ((n : ℝ) + 2)⁻¹ * m
      have hrn_gt : r₁ < rn := by dsimp [rn, m]; nlinarith
      have hrn_lt : rn < r₂ := by dsimp [rn, m]; nlinarith
      have hrn_nn : 0 ≤ rn := hr₁.trans hrn_gt.le
      rw [mem_annulusSet_iff]
      have hdist : dist (yn n) z = rn := by
        dsimp only [yn]
        rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hrn_nn, hu_norm, mul_one]
      rw [hdist]; exact ⟨hrn_gt, hrn_lt⟩
    · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcoef : Tendsto
          (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * dist y z + ((n : ℝ) + 2)⁻¹ * m)
          atTop (𝓝 (dist y z)) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const (dist y z)).add
          (hinv.mul_const m)
      simpa only [yn, hy_eq] using (tendsto_const_nhds (x := z)).add (hcoef.smul_const u)

/-- Unique differentiability on the closure of a nondegenerate open annulus. -/
theorem uniqueDiffOn_closure_annulusSet {z : R2} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    UniqueDiffOn ℝ (closure (annulusSet z r₁ r₂)) := by
  rw [closure_annulusSet_eq hr₁.le hr]
  intro x hx
  simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt] at hx
  let r₀ := dist x z
  have hr₀_pos : 0 < r₀ := hr₁.trans_le hx.2
  let u : R2 := r₀⁻¹ • (x - z)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le), ← dist_eq_norm,
      inv_mul_cancel₀ hr₀_pos.ne']
  have hx_eq : x = z + r₀ • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul, add_sub_cancel]
  let δ := (r₂ - r₁) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hr)
  let c := z + ((r₁ + r₂) / 2) • u
  have hB_sub : Metric.ball c δ ⊆ Metric.closedBall z r₂ \ Metric.ball z r₁ := by
    intro y hy; rw [Metric.mem_ball] at hy
    have hcz : dist c z = (r₁ + r₂) / 2 := by
      dsimp only [c]; rw [dist_self_add_left, norm_smul,
        Real.norm_of_nonneg (by linarith : 0 ≤ (r₁ + r₂) / 2), hu_norm, mul_one]
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt]
    exact ⟨by have := dist_triangle y c z; dsimp only [δ] at hy; linarith,
      by have h1 := dist_triangle c y z; rw [dist_comm c y] at h1; dsimp only [δ] at hy; linarith⟩
  have hx_cl : x ∈ closure (Metric.ball c δ) := by
    rw [closure_ball c hδ_pos.ne', Metric.mem_closedBall, hx_eq]; dsimp only [c, δ]
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
      abs_le]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact (uniqueDiffWithinAt_convex (convex_ball c δ)
    ⟨c, by rw [isOpen_ball.interior_eq]; exact Metric.mem_ball_self hδ_pos⟩ hx_cl).mono hB_sub

/-- Scaling identity `circleParam 0 r τ = r • circleParam 0 1 τ`. -/
theorem circleParam_zero_eq_smul (r τ : ℝ) :
    circleParam 0 r τ = r • circleParam 0 1 τ := by
  rw [circleParam_def, circleParam_def, zero_add, zero_add, ← LinearIsometryEquiv.map_smul,
    Complex.real_smul, Complex.ofReal_one, one_mul]

/-- Unit norm of `circleParam 0 1 τ`. -/
theorem norm_circleParam_zero_one (τ : ℝ) : ‖circleParam 0 1 τ‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 zero_le_one τ)

/-- Joint continuity of `(r, τ) ↦ circleParam 0 r τ`. -/
theorem continuous_circleParam_pair :
    Continuous (fun p : ℝ × ℝ ↦ circleParam 0 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ circleParam 0 p.1 p.2) =
      fun p ↦ planeToComplex.symm ((p.1 : ℂ) * Complex.exp (Complex.I * p.2)) := by
    funext p; rw [circleParam_def, zero_add]
  rw [heq]; fun_prop

private lemma norm_polarCoord_symm_pos {p : ℝ × ℝ} (hp : 0 < p.1) :
    ‖Complex.polarCoord.symm p‖ = p.1 := by
  have heq : Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le,
    mul_comm (p.2 : ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Polar-coordinate formula for integrals over `annulusSet 0 r₁ r₂`. -/
theorem setIntegral_annulusSet_zero_eq_polar {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {H : R2 → ℝ} (hH : ContinuousOn H (Metric.closedBall 0 r₂ \ Metric.ball 0 r₁)) :
    ∫ y in annulusSet 0 r₁ r₂, H y =
      ∫ τ in (-Real.pi)..Real.pi, ∫ r in r₁..r₂, r * H (circleParam 0 r τ) := by
  let S₀ : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}
  have hS₀_meas : MeasurableSet S₀ :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hAnn_meas : MeasurableSet (annulusSet (0 : R2) r₁ r₂) :=
    (isOpen_annulusSet 0 r₁ r₂).measurableSet
  have hisom : ∫ y in annulusSet 0 r₁ r₂, H y = ∫ w in S₀, H (planeToComplex.symm w) := by
    rw [← planeToComplex.symm.measurePreserving.setIntegral_preimage_emb
      planeToComplex.symm.toHomeomorph.measurableEmbedding H (annulusSet 0 r₁ r₂)]
    have hpre : planeToComplex.symm ⁻¹' annulusSet 0 r₁ r₂ = S₀ := by
      ext w; simp [S₀, mem_annulusSet_iff]
    rw [hpre]
  have hpol : ∫ w in S₀, H (planeToComplex.symm w) =
      ∫ p in Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi, p.1 * H (circleParam 0 p.1 p.2) := by
    rw [← integral_indicator hS₀_meas, ← Complex.integral_comp_polarCoord_symm]
    have hrect : Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi =
        Complex.polarCoord.target ∩ Complex.polarCoord.symm ⁻¹' S₀ := by
      ext ⟨r, τ⟩; rw [Complex.polarCoord_target]
      simp only [mem_prod, mem_Ioo, mem_Ioi, mem_inter_iff, mem_preimage, S₀, Set.mem_ofPred]
      exact ⟨fun ⟨⟨ha, hb⟩, hc⟩ ↦ ⟨⟨hr₁.trans ha, hc⟩, by
          rw [norm_polarCoord_symm_pos (hr₁.trans ha)]; exact ⟨ha, hb⟩⟩,
        fun ⟨⟨hr0, hc⟩, ha, hb⟩ ↦ by
          rw [norm_polarCoord_symm_pos hr0] at ha hb; exact ⟨⟨ha, hb⟩, hc⟩⟩
    have hcont_symm : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
      have heq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
          fun p ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
        funext Complex.polarCoord_symm_apply
      rw [heq]; fun_prop
    have hpull : (fun p : ℝ × ℝ ↦
        p.1 • S₀.indicator (fun w ↦ H (planeToComplex.symm w)) (Complex.polarCoord.symm p)) =
        (Complex.polarCoord.symm ⁻¹' S₀).indicator
          (fun p ↦ p.1 * H (planeToComplex.symm (Complex.polarCoord.symm p))) := by
      ext p; by_cases hp : Complex.polarCoord.symm p ∈ S₀
      · rw [Set.indicator_of_mem hp,
          Set.indicator_of_mem (show p ∈ Complex.polarCoord.symm ⁻¹' S₀ from hp), smul_eq_mul]
      · rw [Set.indicator_of_notMem hp,
          Set.indicator_of_notMem (show p ∉ Complex.polarCoord.symm ⁻¹' S₀ from hp), smul_zero]
    have hpre_meas := hcont_symm.measurable hS₀_meas
    rw [hpull, setIntegral_indicator hpre_meas, hrect]
    refine setIntegral_congr_fun ((measurableSet_Ioi.prod measurableSet_Ioo).inter hpre_meas)
      fun p _ ↦ ?_
    congr 2; rw [circleParam_def, zero_add]
    congr 1
    simp [Complex.polarCoord_symm_apply, mul_comm Complex.I, Complex.exp_mul_I]
  have hmem_cl : ∀ p : ℝ × ℝ, p ∈ Icc r₁ r₂ ×ˢ Icc (-Real.pi) Real.pi →
      circleParam 0 p.1 p.2 ∈ Metric.closedBall (0 : R2) r₂ \ Metric.ball 0 r₁ := by
    rintro ⟨r, τ⟩ ⟨hr_mem, _⟩; dsimp only at hr_mem ⊢
    have hr0 : 0 ≤ r := hr₁.le.trans hr_mem.1
    have hnorm : ‖circleParam 0 r τ‖ = r :=
      mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 hr0 τ)
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, hnorm,
      not_lt]
    exact ⟨hr_mem.2, hr_mem.1⟩
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * H (circleParam 0 p.1 p.2))
      (Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    ((continuous_fst.continuousOn.mul
      (hH.comp continuous_circleParam_pair.continuousOn hmem_cl)).integrableOn_compact
      (μ := volume.prod volume)
      ((isCompact_Icc (a := r₁) (b := r₂)).prod
        (isCompact_Icc (a := -Real.pi) (b := Real.pi)))).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hint_prod' : Integrable (fun p : ℝ × ℝ ↦ p.1 * H (circleParam 0 p.1 p.2))
      ((volume.restrict (Ioo r₁ r₂)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod
  rw [hisom, hpol, Measure.volume_eq_prod, setIntegral_prod _ hint_prod,
    integral_integral_swap hint_prod',
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
  rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]

/-! ### Kernel Calculus: Exact Radial Vanishing and Distributional Pairing -/

/-- Local equality of two functions implies equality of their Laplacians at the base point. -/
theorem laplacian_eq_of_eventuallyEq {f g : R2 → ℝ} {y : R2} (h : f =ᶠ[𝓝 y] g) :
    Δ f y = Δ g y := by
  have hfd : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ g := h.eventuallyEq_nhds.mono fun _ hz ↦ hz.fderiv_eq
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hfd.fderiv_eq]

private lemma hasFDerivAt_norm_sq (y : R2) :
    HasFDerivAt (fun z : R2 ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y :=
  (((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (real_inner_self_eq_norm_sq z).symm)).congr_fderiv
    (by ext v; simp [real_inner_comm]; ring)

private lemma hasFDerivAt_fundamentalSolution2D_sub {x y : R2} (hyx : y ≠ x) :
    HasFDerivAt (fun z : R2 ↦ fundamentalSolution2D (z - x))
      ((-(2 * Real.pi)⁻¹ * (‖y - x‖ ^ 2)⁻¹) • innerSL ℝ (y - x)) y := by
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hsq := (hasFDerivAt_norm_sq (y - x)).comp y ((hasFDerivAt_id y).sub_const x)
  have hlog := ((Real.hasDerivAt_log (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt y hsq).const_mul
    (-(4 * Real.pi)⁻¹)
  have hev : (fun z : R2 ↦ fundamentalSolution2D (z - x)) =ᶠ[𝓝 y]
      fun z : R2 ↦ -(4 * Real.pi)⁻¹ * Real.log (‖z - x‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hyx] with z hz
    rw [fundamentalSolution2D_def, Real.log_pow]; push_cast; ring
  refine (hlog.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [Real.pi_ne_zero, hpos.ne']; ring

/-- Smoothness of `neumannCorrector R x` away from `sphereInversion R x`. -/
theorem contDiffAt_neumannCorrector {R : ℝ} {x y : R2}
    (hy : y ≠ sphereInversion R x) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (neumannCorrector R x) y := by
  have heq : neumannCorrector R x =
      fun z : R2 ↦ -TauCeti.planarNewtonianKernel
        (planeToComplex z - planeToComplex (sphereInversion R x)) -
        ‖z‖ ^ 2 / (4 * Real.pi * R ^ 2) := by
    funext z
    rw [neumannCorrector_def, TauCeti.planarNewtonianKernel_def, ← map_sub,
      LinearIsometryEquiv.norm_map]
    ring
  have hza : planeToComplex y ≠ planeToComplex (sphereInversion R x) :=
    fun h ↦ hy (planeToComplex.injective h)
  have h1 : ContDiffAt ℝ n (fun z : R2 ↦
      TauCeti.planarNewtonianKernel
        (planeToComplex z - planeToComplex (sphereInversion R x))) y :=
    (TauCeti.contDiffAt_planarNewtonianKernel_sub hza).comp y planeToComplex.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ n (fun z : R2 ↦ ‖z‖ ^ 2) y := by
    have hnsq : (fun z : R2 ↦ ‖z‖ ^ 2) = fun z : R2 ↦ ⟪z, z⟫_ℝ :=
      funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
    rw [hnsq]; exact (ContDiff.inner ℝ contDiff_id contDiff_id).contDiffAt
  rw [heq]
  exact h1.neg.sub (h2.div_const _)

/-- Smoothness of `neumannGreenKernel R x` away from `x` and `sphereInversion R x`. -/
theorem contDiffAt_neumannGreenKernel {R : ℝ} {x y : R2}
    (hyx : y ≠ x) (hyi : y ≠ sphereInversion R x) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (neumannGreenKernel R x) y := by
  have hza : planeToComplex y ≠ planeToComplex x := fun h ↦ hyx (planeToComplex.injective h)
  have h1 : ContDiffAt ℝ n (fun z : R2 ↦ fundamentalSolution2D (z - x)) y := by
    have heq : (fun z : R2 ↦ fundamentalSolution2D (z - x)) =
        fun z : R2 ↦ TauCeti.planarNewtonianKernel (planeToComplex z - planeToComplex x) :=
      funext fun z ↦ by rw [fundamentalSolution2D_eq_planarNewtonianKernel, map_sub]
    rw [heq]
    exact (TauCeti.contDiffAt_planarNewtonianKernel_sub hza).comp y
      planeToComplex.contDiff.contDiffAt
  rw [show neumannGreenKernel R x =
      (fun z ↦ fundamentalSolution2D (z - x)) - neumannCorrector R x from
      funext (neumannGreenKernel_def R x)]
  exact h1.sub (contDiffAt_neumannCorrector hyi)

private lemma hasFDerivAt_neumannCorrector {R : ℝ} (hR : R ≠ 0) {x y : R2}
    (hy : y ≠ sphereInversion R x) :
    HasFDerivAt (neumannCorrector R x)
      (((2 * Real.pi)⁻¹ * (‖y - sphereInversion R x‖ ^ 2)⁻¹) •
        innerSL ℝ (y - sphereInversion R x) -
        (2 * Real.pi * R ^ 2)⁻¹ • innerSL ℝ y) y := by
  have h1 := (hasFDerivAt_fundamentalSolution2D_sub hy).neg
  have h2 : HasFDerivAt (fun z : R2 ↦ ‖z‖ ^ 2 / (4 * Real.pi * R ^ 2))
      ((2 * Real.pi * R ^ 2)⁻¹ • innerSL ℝ y) y := by
    have hdiv := (hasFDerivAt_norm_sq y).const_mul (4 * Real.pi * R ^ 2)⁻¹
    refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)).congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [Real.pi_ne_zero, hR]; ring
  have heq : neumannCorrector R x =
      fun z : R2 ↦ -fundamentalSolution2D (z - sphereInversion R x) -
        ‖z‖ ^ 2 / (4 * Real.pi * R ^ 2) := by
    funext z; rw [neumannCorrector_def, fundamentalSolution2D_def]; ring
  rw [heq]
  refine (h1.sub h2).congr_fderiv ?_
  ext v
  simp only [sub_apply, neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- **Equation `(5.3)` (`benedetto`) boundary condition**: on `‖y‖ = R`, the radial normal
derivative of `neumannGreenKernel R x` vanishes identically for every `x ≠ 0` with `‖x‖ ≠ R`. -/
theorem radial_deriv_neumannGreenKernel_eq_zero {R : ℝ} (hR : 0 < R)
    {x y : R2} (hx0 : x ≠ 0) (hxR : ‖x‖ ≠ R) (hyR : ‖y‖ = R) :
    fderiv ℝ (neumannGreenKernel R x) y (R⁻¹ • y) = 0 := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hyx : y ≠ x := fun h ↦ hxR (h ▸ hyR)
  have hyi : y ≠ sphereInversion R x := by
    intro h
    have hn := congrArg norm h
    rw [hyR, sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)] at hn
    have hmul : R = R ^ 2 / ‖x‖ := by field_simp [hx_pos.ne'] at hn ⊢; linarith
    have : ‖x‖ = R := by field_simp [hx_pos.ne', hR.ne'] at hmul; nlinarith
    exact hxR this
  have hinv_norm_sq : ‖y - sphereInversion R x‖ ^ 2 =
      (R ^ 2 / ‖x‖ ^ 2) * ‖y - x‖ ^ 2 := by
    have h := norm_sub_sphereInversion_on_sphere hR hx0 hyR
    rw [h, mul_pow, div_pow]
  have hyx_sq_ne : ‖y - x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx))
  have hd : HasFDerivAt (neumannGreenKernel R x)
      (((-(2 * Real.pi)⁻¹ * (‖y - x‖ ^ 2)⁻¹) • innerSL ℝ (y - x)) -
        (((2 * Real.pi)⁻¹ * (‖y - sphereInversion R x‖ ^ 2)⁻¹) •
          innerSL ℝ (y - sphereInversion R x) -
          (2 * Real.pi * R ^ 2)⁻¹ • innerSL ℝ y)) y := by
    rw [show neumannGreenKernel R x =
        (fun z ↦ fundamentalSolution2D (z - x)) - neumannCorrector R x from
        funext (neumannGreenKernel_def R x)]
    exact (hasFDerivAt_fundamentalSolution2D_sub hyx).sub
      (hasFDerivAt_neumannCorrector hR.ne' hyi)
  rw [hd.fderiv]
  simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [hinv_norm_sq]
  simp only [sphereInversion_def, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hyR]
  have hyx_expand : ‖y - x‖ ^ 2 = R ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, hyR, real_inner_comm y x]
  have hyx_exp_ne : R ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 ≠ 0 := hyx_expand ▸ hyx_sq_ne
  simp only [inv_eq_one_div]; rw [hyx_expand]
  field_simp [Real.pi_ne_zero, hR.ne', hx_pos.ne', hyx_exp_ne]; ring

private lemma laplacian_neumannCorrector_eq {R : ℝ} {x y : R2} (hy : y ≠ sphereInversion R x) :
    Δ (neumannCorrector R x) y = -(Real.pi * R ^ 2)⁻¹ := by
  let f₁ : R2 → ℝ := fun z ↦
    -TauCeti.planarNewtonianKernel (planeToComplex z - planeToComplex (sphereInversion R x))
  let f₂ : R2 → ℝ := fun z ↦ -(4 * Real.pi * R ^ 2)⁻¹ * ‖z‖ ^ 2
  have hza : planeToComplex y ≠ planeToComplex (sphereInversion R x) :=
    fun h ↦ hy (planeToComplex.injective h)
  have hf₁_cd : ContDiffAt ℝ 2 f₁ y :=
    ((TauCeti.contDiffAt_planarNewtonianKernel_sub hza).comp y
      planeToComplex.contDiff.contDiffAt).neg
  have hf₂_cd : ContDiffAt ℝ 2 f₂ y := by
    have hnsq : ∀ z : R2, ‖z‖ ^ 2 = ⟪z, z⟫_ℝ := fun z ↦ (real_inner_self_eq_norm_sq z).symm
    dsimp only [f₂]; simp_rw [hnsq]
    exact contDiffAt_const.mul (ContDiff.inner ℝ contDiff_id contDiff_id).contDiffAt
  have hf₁_lap : Δ f₁ y = 0 := by
    let g : ℂ → ℝ := fun w ↦
      (-1 : ℝ) * TauCeti.planarNewtonianKernel (w - planeToComplex (sphereInversion R x))
    have hg_eq : f₁ = g ∘ planeToComplex := funext fun z ↦ by simp [f₁, g]
    rw [hg_eq, TauCeti.laplacian_comp_linearIsometryEquiv_right]
    dsimp only [Function.comp_apply, g]
    rw [contDiffAt_const.laplacian_fun_mul (TauCeti.contDiffAt_planarNewtonianKernel_sub hza),
      TauCeti.laplacian_planarNewtonianKernel_sub]
    have hlap_c : Δ (fun _ : ℂ ↦ (-1 : ℝ)) (planeToComplex y) = 0 := by
      rw [TauCeti.laplacian_eq_traceL]; simp
    simp [hlap_c]
  have hf₂_lap : Δ f₂ y = -(Real.pi * R ^ 2)⁻¹ := by
    let ρ : ℝ → ℝ := fun s ↦ -(4 * Real.pi * R ^ 2)⁻¹ * s
    have hρ : ContDiff ℝ 2 ρ := contDiff_const.mul contDiff_id
    have hf₂_eq : f₂ = fun z : R2 ↦ ρ (‖z‖ ^ 2) := rfl
    have hd1 : deriv ρ = fun _ ↦ -(4 * Real.pi * R ^ 2)⁻¹ := by ext s; simp [ρ]
    have hd2 : deriv (deriv ρ) = fun _ ↦ 0 := by rw [hd1]; ext s; simp
    rw [hf₂_eq, hρ.laplacian_comp_norm_sq, finrank_euclideanSpace_fin, hd2, hd1]
    rcases eq_or_ne R 0 with rfl | hR
    · simp
    · field_simp [Real.pi_ne_zero, hR]; ring
  have hadd : Δ (f₁ + f₂) y = Δ f₁ y + Δ f₂ y := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
      ← map_add]
    congr 1
    have hfd1 : fderiv ℝ (f₁ + f₂) =ᶠ[𝓝 y] fderiv ℝ f₁ + fderiv ℝ f₂ := by
      filter_upwards [hf₁_cd.eventually (by norm_num), hf₂_cd.eventually (by norm_num)]
        with z hz1 hz2
      exact fderiv_add (hz1.differentiableAt (by norm_num)) (hz2.differentiableAt (by norm_num))
    rw [hfd1.fderiv_eq]
    exact fderiv_add
      ((hf₁_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      ((hf₂_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have heq' : neumannCorrector R x = f₁ + f₂ := by
    ext z
    simp only [Pi.add_apply, f₁, f₂, neumannCorrector_def, TauCeti.planarNewtonianKernel_def,
      ← map_sub, LinearIsometryEquiv.norm_map]
    ring
  rw [heq', hadd, hf₁_lap, hf₂_lap, zero_add]

private lemma integral_fderiv_fderiv_mul_ibp {u₁ u₂ : R2 → ℝ}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₁_cpt : HasCompactSupport u₁)
    (hu₂ : ContDiff ℝ 2 u₂) (hu₂_cpt : HasCompactSupport u₂) (v : R2) :
    ∫ y, fderiv ℝ (fun z ↦ fderiv ℝ u₁ z v) y v * u₂ y =
      -∫ y, fderiv ℝ u₁ y v * fderiv ℝ u₂ y v := by
  have hg : ContDiff ℝ 1 (fun z ↦ fderiv ℝ u₁ z v) :=
    (hu₁.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgc : HasCompactSupport (fun z ↦ fderiv ℝ u₁ z v) :=
    (hu₁_cpt.fderiv ℝ).comp_left (g := fun L : R2 →L[ℝ] ℝ ↦ L v) rfl
  have hg' : Continuous (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ u₁ y v) z v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hu₂' : Continuous (fun z ↦ fderiv ℝ u₂ z v) :=
    ((hu₂.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := u₂) (f' := fun z ↦ fderiv ℝ u₂ z v)
    (g := fun z ↦ fderiv ℝ u₁ z v) (g' := fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ u₁ y v) z v)
    ((hu₂'.mul hg.continuous).integrable_of_hasCompactSupport (μ := volume) hgc.mul_left)
    ((hu₂.continuous.mul hg').integrable_of_hasCompactSupport (μ := volume) hu₂_cpt.mul_right)
    ((hu₂.continuous.mul hg.continuous).integrable_of_hasCompactSupport (μ := volume)
      hu₂_cpt.mul_right)
    (fun z _ ↦ ((hu₂.differentiable (by norm_num)) z).hasFDerivAt.hasLineDerivAt v)
    (fun z _ ↦ ((hg.differentiable one_ne_zero) z).hasFDerivAt.hasLineDerivAt v)
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [show (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u₁ z v) y v * u₂ y) =
      fun y ↦ u₂ y * fderiv ℝ (fun z ↦ fderiv ℝ u₁ z v) y v from funext fun _ ↦ mul_comm _ _, h]
  congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma integral_laplacian_mul_symm {w φ : R2 → ℝ}
    (hw : ContDiff ℝ 2 w) (hw_cpt : HasCompactSupport w)
    (hφ : ContDiff ℝ 2 φ) (hφ_cpt : HasCompactSupport φ) :
    ∫ y, Δ w y * φ y = ∫ y, w y * Δ φ y := by
  let b : OrthonormalBasis (Fin 2) ℝ R2 := EuclideanSpace.basisFun (Fin 2) ℝ
  have hw2 : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hφ2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hlhs : (fun y ↦ Δ w y * φ y) =
      fun y ↦ ∑ i : Fin 2, fderiv ℝ (fun z ↦ fderiv ℝ w z (b i)) y (b i) * φ y := by
    funext y; rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hw2 y), Finset.sum_mul]
  have hrhs : (fun y ↦ w y * Δ φ y) =
      fun y ↦ ∑ i : Fin 2, fderiv ℝ (fun z ↦ fderiv ℝ φ z (b i)) y (b i) * w y := by
    funext y; rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hφ2 y), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hint_w (i : Fin 2) :
      Integrable (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ w z (b i)) y (b i) * φ y) :=
    ((((hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero |>.clm_apply continuous_const).mul hφ.continuous).integrable_of_hasCompactSupport
      (μ := volume) hφ_cpt.mul_left
  have hint_φ (i : Fin 2) :
      Integrable (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z (b i)) y (b i) * w y) :=
    ((((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero |>.clm_apply continuous_const).mul hw.continuous).integrable_of_hasCompactSupport
      (μ := volume) hw_cpt.mul_left
  simp_rw [Fin.sum_univ_two] at hlhs hrhs
  rw [hlhs, hrhs, integral_add (hint_w 0) (hint_w 1), integral_add (hint_φ 0) (hint_φ 1),
    integral_fderiv_fderiv_mul_ibp hw hw_cpt hφ hφ_cpt (b 0),
    integral_fderiv_fderiv_mul_ibp hw hw_cpt hφ hφ_cpt (b 1),
    integral_fderiv_fderiv_mul_ibp hφ hφ_cpt hw hw_cpt (b 0),
    integral_fderiv_fderiv_mul_ibp hφ hφ_cpt hw hw_cpt (b 1)]
  congr 1 <;> (congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _))

/-- Distributional Green pairing of `Δw` with `neumannGreenKernel R x` for `w ∈ C²_c(ℝ²)`. -/
theorem green_identity_compact_support {R : ℝ} (hR : 0 < R) {x : R2}
    {w : R2 → ℝ} (hw : ContDiff ℝ 2 w) (hw_cpt : HasCompactSupport w)
    (hx_notMem : sphereInversion R x ∉ tsupport w) :
    ∫ y, Δ w y * neumannGreenKernel R x y = -w x + (Real.pi * R ^ 2)⁻¹ * ∫ y, w y := by
  let _ := hR
  let wc : ℂ → ℝ := w ∘ planeToComplex.symm
  have hwc_cd : ContDiff ℝ 2 wc := hw.comp planeToComplex.symm.contDiff
  have hwc_cpt : HasCompactSupport wc := hw_cpt.comp_homeomorph planeToComplex.symm.toHomeomorph
  have hfund_int : Integrable (fun y : R2 ↦ Δ w y * fundamentalSolution2D (y - x)) := by
    have hi := TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub hwc_cd hwc_cpt
      (planeToComplex x)
    refine ((planeToComplex.measurePreserving.integrable_comp_emb
      planeToComplex.toHomeomorph.measurableEmbedding).mpr hi).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_apply, wc]
    rw [congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right planeToComplex.symm w)
        (planeToComplex y), Function.comp_apply, LinearIsometryEquiv.symm_apply_apply,
      ← map_sub, ← fundamentalSolution2D_eq_planarNewtonianKernel]
  have hfund_eq : ∫ y, Δ w y * fundamentalSolution2D (y - x) = -w x := by
    have h1 := TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hwc_cd hwc_cpt
      (planeToComplex x)
    rw [← planeToComplex.measurePreserving.integral_comp
      planeToComplex.toHomeomorph.measurableEmbedding] at h1
    dsimp only [wc, Function.comp_apply] at h1
    rw [LinearIsometryEquiv.symm_apply_apply] at h1; rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right planeToComplex.symm w)
        (planeToComplex y), Function.comp_apply, LinearIsometryEquiv.symm_apply_apply,
      ← map_sub, ← fundamentalSolution2D_eq_planarNewtonianKernel]
  let U : Set R2 := {sphereInversion R x}ᶜ
  have hKU : tsupport w ⊆ U := fun y hy h_mem ↦
    hx_notMem ((Set.mem_singleton_iff.mp h_mem) ▸ hy)
  obtain ⟨ψ, hψ_cd, _, hψ_one, hψ_cpt, hψ_supp⟩ :=
    hw_cpt.isCompact.exists_contDiff_cutoff isOpen_compl_singleton hKU
  let φ : R2 → ℝ := fun y ↦ ψ y * neumannCorrector R x y
  have hφ_cd : ContDiff ℝ 2 φ := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hyU : y ∈ U
    · exact (hψ_cd.contDiffAt.of_le (by simp)).mul
        (contDiffAt_neumannCorrector (Set.mem_compl_singleton_iff.mp hyU))
    · have hy_not : y ∉ tsupport ψ := fun h ↦ hyU (hψ_supp h)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
        filter_upwards [isClosed_tsupport ψ |>.isOpen_compl.mem_nhds hy_not] with z hz
        dsimp only [φ]; rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
  have hcorr_congr : (fun y ↦ Δ w y * neumannCorrector R x y) = fun y ↦ Δ w y * φ y := by
    funext y; by_cases hy : y ∈ tsupport w
    · have h1 : ψ y = 1 :=
        Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset (hψ_one hy)))
      dsimp only [φ]; rw [h1, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (TauCeti.tsupport_laplacian_subset w h))]
  have hcorr_int : Integrable (fun y ↦ Δ w y * neumannCorrector R x y) := by
    rw [hcorr_congr]
    exact (hw.continuous_laplacian.mul hφ_cd.continuous).integrable_of_hasCompactSupport
      (μ := volume) hw_cpt.laplacian.mul_right
  have hcorr_eq : ∫ y, Δ w y * neumannCorrector R x y = -(Real.pi * R ^ 2)⁻¹ * ∫ y, w y := by
    rw [hcorr_congr, integral_laplacian_mul_symm hw hw_cpt hφ_cd hψ_cpt.mul_right]
    have hrhs_congr : (fun y ↦ w y * Δ φ y) = fun y ↦ -(Real.pi * R ^ 2)⁻¹ * w y := by
      funext y
      by_cases hy : y ∈ tsupport w
      · have hev_one : ψ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
          mem_interior_iff_mem_nhds.mp (hψ_one hy)
        have hev_φ : φ =ᶠ[𝓝 y] neumannCorrector R x := by
          filter_upwards [hev_one] with z hz; simp [φ, hz]
        rw [laplacian_eq_of_eventuallyEq hev_φ,
          laplacian_neumannCorrector_eq (Set.mem_compl_singleton_iff.mp (hKU hy))]
        ring
      · rw [image_eq_zero_of_notMem_tsupport hy]; ring
    rw [hrhs_congr, integral_const_mul]
  have hsub : ∀ y, Δ w y * neumannGreenKernel R x y =
      Δ w y * fundamentalSolution2D (y - x) - Δ w y * neumannCorrector R x y :=
    fun y ↦ by rw [neumannGreenKernel_def, mul_sub]
  simp_rw [hsub]
  rw [integral_sub hfund_int hcorr_int, hfund_eq, hcorr_eq]
  ring

/-! ### Smooth Radial Cutoffs via Squared Norm and 1D Collar Integration by Parts -/

/-- Laplacian of `(ρ ∘ ‖·‖²) * u` when `u` is harmonic at `y ≠ 0`. -/
theorem radial_sq_laplacian_mul_harmonic {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {u : R2 → ℝ} {y : R2} (hu : HarmonicAt u y) (hy0 : y ≠ 0) :
    let χ : ℝ → ℝ := fun r ↦ ρ (r ^ 2)
    let η : R2 → ℝ := fun z ↦ ρ (‖z‖ ^ 2)
    Δ (fun z ↦ η z * u z) y =
      u y * (deriv (deriv χ) ‖y‖ + ‖y‖⁻¹ * deriv χ ‖y‖) +
        2 * deriv χ ‖y‖ * fderiv ℝ u y (‖y‖⁻¹ • y) := by
  dsimp only
  let χ : ℝ → ℝ := fun r ↦ ρ (r ^ 2)
  let η : R2 → ℝ := fun z ↦ ρ (‖z‖ ^ 2)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hnsq_cd : ContDiff ℝ ∞ (fun z : R2 ↦ ‖z‖ ^ 2) := by
    have heq : (fun z : R2 ↦ ‖z‖ ^ 2) = fun z : R2 ↦ ⟪z, z⟫_ℝ :=
      funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
    rw [heq]; exact ContDiff.inner ℝ contDiff_id contDiff_id
  have hη_cd : ContDiff ℝ ∞ η := hρ.comp hnsq_cd
  have hρ_d1 : Differentiable ℝ ρ := (hρ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
    one_ne_zero
  have hρ_d2 : Differentiable ℝ (deriv ρ) :=
    ((hρ.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).deriv').differentiable one_ne_zero
  have hχ_d1 : ∀ r : ℝ, HasDerivAt χ (2 * r * deriv ρ (r ^ 2)) r := fun r ↦ by
    have h1 := (hρ_d1 (r ^ 2)).hasDerivAt.comp r (hasDerivAt_pow 2 r)
    refine h1.congr_deriv ?_; simp [Nat.cast_ofNat]; ring
  have hχ_deriv : deriv χ = fun r ↦ 2 * r * deriv ρ (r ^ 2) := funext fun r ↦ (hχ_d1 r).deriv
  have hχ_d2_at : deriv (deriv χ) ‖y‖ =
      2 * deriv ρ (‖y‖ ^ 2) + 4 * ‖y‖ ^ 2 * deriv (deriv ρ) (‖y‖ ^ 2) := by
    rw [hχ_deriv]
    have hmul := (((hasDerivAt_id ‖y‖).const_mul (2 : ℝ)).mul
      ((hρ_d2 (‖y‖ ^ 2)).hasDerivAt.comp ‖y‖ (hasDerivAt_pow 2 ‖y‖)))
    rw [(hmul.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp)).deriv]
    simp [Function.comp_apply, Nat.cast_ofNat]; ring
  have hΔη : Δ η y = deriv (deriv χ) ‖y‖ + ‖y‖⁻¹ * deriv χ ‖y‖ := by
    have hlap := (hρ.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).laplacian_comp_norm_sq y
    rw [finrank_euclideanSpace_fin] at hlap
    dsimp only [η]; rw [hlap, hχ_d2_at, hχ_deriv]; field_simp [hy_pos.ne']; ring
  have hfd_η : fderiv ℝ η y = (2 * deriv ρ (‖y‖ ^ 2)) • innerSL ℝ y := by
    have hd := (hρ_d1 (‖y‖ ^ 2)).hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_norm_sq y)
    change fderiv ℝ (ρ ∘ fun z ↦ ‖z‖ ^ 2) y = _
    rw [hd.fderiv]; ext v; simp [smul_eq_mul]; ring
  have hinner_grad : ⟪∇ η y, ∇ u y⟫_ℝ = deriv χ ‖y‖ * fderiv ℝ u y (‖y‖⁻¹ • y) := by
    have hdual : (InnerProductSpace.toDual ℝ R2).symm (innerSL ℝ y) = y :=
      (InnerProductSpace.toDual ℝ R2).injective (by ext v; simp)
    have hy_app : fderiv ℝ u y y = ‖y‖ * fderiv ℝ u y (‖y‖⁻¹ • y) := by
      have hy1 : y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
      simpa only [map_smul, smul_eq_mul] using congrArg (fderiv ℝ u y) hy1
    rw [real_inner_comm, inner_gradient_left, gradient, hfd_η, map_smul, hdual, map_smul,
      smul_eq_mul, hχ_deriv, hy_app]
    ring
  dsimp only [χ, η] at hη_cd hΔη hinner_grad
  rw [(hη_cd.contDiffAt.of_le (by simp)).laplacian_fun_mul hu.1,
    hu.2.self_of_nhds, Pi.zero_apply, mul_zero, zero_add, hΔη, hinner_grad]
  ring

/-- Radial integration-by-parts identity across `[a, b]` with vanishing `χ'` at endpoints. -/
theorem collar_radial_ibp {a b : ℝ} (hab : a ≤ b)
    {χ f g : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχ_a : deriv χ a = 0) (hχ_b : deriv χ b = 0)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hg : ContDiffOn ℝ 1 g (Icc a b))
    (ha_pos : 0 < a) :
    ∫ r in a..b,
        r * (f r * (deriv (deriv χ) r + r⁻¹ * deriv χ r) +
          2 * deriv χ r * derivWithin f (Icc a b) r) *
          g r =
      ∫ r in a..b,
        deriv χ r * (r * (derivWithin f (Icc a b) r * g r - f r * derivWithin g (Icc a b) r)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hu_diff : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hlt
  have hχ1 : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  obtain ⟨hf_diff, _, hf'_cont⟩ := (contDiffOn_succ_iff_derivWithin hu_diff).mp
    (show ContDiffOn ℝ (0 + 1) f (Icc a b) from hf)
  obtain ⟨hg_diff, _, hg'_cont⟩ := (contDiffOn_succ_iff_derivWithin hu_diff).mp
    (show ContDiffOn ℝ (0 + 1) g (Icc a b) from hg)
  rw [contDiffOn_zero] at hf'_cont hg'_cont
  let P : ℝ → ℝ := fun r ↦ (r * deriv χ r) * (f r * g r)
  let P' : ℝ → ℝ := fun r ↦
    (deriv χ r + r * deriv (deriv χ) r) * (f r * g r) +
      (r * deriv χ r) * (derivWithin f (Icc a b) r * g r + f r * derivWithin g (Icc a b) r)
  have hP_deriv : ∀ r ∈ Ioo a b, HasDerivAt P (P' r) r := fun r hr ↦ by
    have hr_mem : r ∈ Icc a b := Ioo_subset_Icc_self hr
    have hnhds : Icc a b ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
    have hfd : HasDerivAt f (derivWithin f (Icc a b) r) r :=
      (hf_diff r hr_mem).hasDerivWithinAt.hasDerivAt hnhds
    have hgd : HasDerivAt g (derivWithin g (Icc a b) r) r :=
      (hg_diff r hr_mem).hasDerivWithinAt.hasDerivAt hnhds
    have h1 : HasDerivAt (fun s ↦ s * deriv χ s) (1 * deriv χ r + r * deriv (deriv χ) r) r :=
      (hasDerivAt_id r).mul ((hχ1.differentiable one_ne_zero r).hasDerivAt)
    rw [one_mul] at h1
    exact h1.mul (hfd.mul hgd)
  have hP_cont : ContinuousOn P (Icc a b) :=
    (continuousOn_id.mul hχ1.continuous.continuousOn).mul (hf.continuousOn.mul hg.continuousOn)
  have hP'_cont : ContinuousOn P' (Icc a b) := by
    dsimp only [P']
    exact (hχ1.continuous.continuousOn.add
      (continuousOn_id.mul (hχ1.continuous_deriv le_rfl).continuousOn)).mul
        (hf.continuousOn.mul hg.continuousOn) |>.add
      ((continuousOn_id.mul hχ1.continuous.continuousOn).mul
        ((hf'_cont.mul hg.continuousOn).add (hf.continuousOn.mul hg'_cont)))
  have hftc : ∫ r in a..b, P' r = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hP_cont hP_deriv
      (hP'_cont.intervalIntegrable_of_Icc hab)]
    simp [P, hχ_a, hχ_b]
  let Q : ℝ → ℝ := fun r ↦
    deriv χ r * (r * (derivWithin f (Icc a b) r * g r - f r * derivWithin g (Icc a b) r))
  have hQ_cont : ContinuousOn Q (Icc a b) :=
    hχ1.continuous.continuousOn.mul (continuousOn_id.mul
      ((hf'_cont.mul hg.continuousOn).sub (hf.continuousOn.mul hg'_cont)))
  have hid : Set.EqOn
      (fun r ↦ r * (f r * (deriv (deriv χ) r + r⁻¹ * deriv χ r) +
        2 * deriv χ r * derivWithin f (Icc a b) r) * g r)
      (fun r ↦ P' r + Q r) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro r hr
    have hr_pos : 0 < r := ha_pos.trans_le hr.1
    dsimp only [P', Q]
    field_simp [hr_pos.ne']; ring
  rw [intervalIntegral.integral_congr hid,
    intervalIntegral.integral_add (hP'_cont.intervalIntegrable_of_Icc hab)
      (hQ_cont.intervalIntegrable_of_Icc hab),
    hftc, zero_add]

/-- Upper bound `π (r₂² - r₁²)` for the planar Lebesgue area of `annulusSet 0 r₁ r₂`. -/
theorem volume_real_annulusSet_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    volume.real (annulusSet (0 : R2) r₁ r₂) ≤ Real.pi * (r₂ ^ 2 - r₁ ^ 2) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · have hemp : Metric.ball (0 : R2) r₁ \ Metric.closedBall 0 r₁ = ∅ := by
      ext x
      simp only [Set.mem_sdiff, mem_ball, dist_zero_right, mem_closedBall, not_le,
        mem_empty_iff_false, iff_false, not_and, not_lt]
      exact le_of_lt
    rw [annulusSet_def, hemp]; simp [Measure.real]
  have hsub : Metric.closedBall (0 : R2) r₁ ⊆ Metric.ball 0 r₂ :=
    Metric.closedBall_subset_ball hlt
  have hmeas : volume (annulusSet (0 : R2) r₁ r₂) ≤
      volume (Metric.ball (0 : R2) r₂) - volume (Metric.ball (0 : R2) r₁) := by
    rw [annulusSet_def, measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet
      measure_closedBall_lt_top.ne]
    exact tsub_le_tsub_left (measure_mono Metric.ball_subset_closedBall) _
  have hreal : volume.real (annulusSet (0 : R2) r₁ r₂) ≤
      volume.real (Metric.ball (0 : R2) r₂) - volume.real (Metric.ball (0 : R2) r₁) := by
    rw [Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball hlt.le))
        measure_ball_lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.sub_ne_top measure_ball_lt_top.ne) hmeas
  have hb2 : volume.real (Metric.ball (0 : R2) r₂) = Real.pi * r₂ ^ 2 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (hr₁.trans hr), ENNReal.toReal_ofReal Real.pi_nonneg, mul_comm]
  have hb1 : volume.real (Metric.ball (0 : R2) r₁) = Real.pi * r₁ ^ 2 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr₁, ENNReal.toReal_ofReal Real.pi_nonneg, mul_comm]
  rw [hb2, hb1] at hreal
  linarith

/-! ### Proposition 5.2 (`prop1`): Inner-Collar Representation -/

/-- Polar flux integrand `r (∂_r u · G_N - u · ∂_r G_N)` on `closure Ω` for Green's representation
on circular collars. -/
@[expose] def collarFluxIntegrand (R_ker : ℝ) (x : R2) (Ω : Set R2) (u : R2 → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  p.1 * ((fderivWithin ℝ u (closure Ω) (circleParam 0 p.1 p.2)) (circleParam 0 1 p.2) *
    neumannGreenKernel R_ker x (circleParam 0 p.1 p.2) -
    u (circleParam 0 p.1 p.2) *
      fderiv ℝ (neumannGreenKernel R_ker x) (circleParam 0 p.1 p.2) (circleParam 0 1 p.2))

/-- Continuity of `collarFluxIntegrand` on a closed polar rectangle `[a, b] × [-π, π]` inside
`closure Ω` that avoids the poles `x` and `sphereInversion R_ker x`. -/
theorem continuousOn_collarFluxIntegrand {R_ker a b : ℝ} {x : R2} {Ω : Set R2} {u : R2 → ℝ}
    (hu_cont : ContinuousOn u (closure Ω))
    (hu_fdw : ContinuousOn (fderivWithin ℝ u (closure Ω)) (closure Ω))
    (hmem_cl : ∀ p ∈ Icc a b ×ˢ Icc (-Real.pi) Real.pi, circleParam 0 p.1 p.2 ∈ closure Ω)
    (hpoles : ∀ p ∈ Icc a b ×ˢ Icc (-Real.pi) Real.pi,
      circleParam 0 p.1 p.2 ≠ x ∧ circleParam 0 p.1 p.2 ≠ sphereInversion R_ker x) :
    ContinuousOn (collarFluxIntegrand R_ker x Ω u) (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := by
  have hcp1 : Continuous (fun p : ℝ × ℝ ↦ circleParam 0 1 p.2) :=
    continuous_circleParam_pair.comp (continuous_const.prodMk continuous_snd)
  have hdu_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ (fderivWithin ℝ u (closure Ω) (circleParam 0 p.1 p.2))
        (circleParam 0 1 p.2)) (Icc a b ×ˢ Icc (-Real.pi) Real.pi) :=
    ContinuousOn.clm_apply
      (hu_fdw.comp continuous_circleParam_pair.continuousOn hmem_cl) hcp1.continuousOn
  have hG_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ neumannGreenKernel R_ker x (circleParam 0 p.1 p.2))
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := fun p hp ↦
    (ContinuousAt.comp (g := neumannGreenKernel R_ker x)
      (f := fun q : ℝ × ℝ ↦ circleParam 0 q.1 q.2)
      (contDiffAt_neumannGreenKernel (n := 1) (hpoles p hp).1 (hpoles p hp).2).continuousAt
      (continuous_circleParam_pair.continuousAt (x := p))).continuousWithinAt
  have hdG_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (neumannGreenKernel R_ker x) (circleParam 0 p.1 p.2) (circleParam 0 1 p.2))
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi) :=
    ContinuousOn.clm_apply (fun p hp ↦
      (ContinuousAt.comp (g := fderiv ℝ (neumannGreenKernel R_ker x))
        (f := fun q : ℝ × ℝ ↦ circleParam 0 q.1 q.2)
        ((contDiffAt_neumannGreenKernel (n := 1) (hpoles p hp).1
          (hpoles p hp).2).continuousAt_fderiv one_ne_zero)
        (continuous_circleParam_pair.continuousAt (x := p))).continuousWithinAt) hcp1.continuousOn
  have hu_p_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u (circleParam 0 p.1 p.2))
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi) :=
    hu_cont.comp continuous_circleParam_pair.continuousOn hmem_cl
  exact continuous_fst.continuousOn.mul ((hdu_cont.mul hG_cont).sub (hu_p_cont.mul hdG_cont))

/-- Elementary real equality test: `a = b` if `|a - b| ≤ tol` for every `tol > 0`. -/
theorem eq_of_forall_pos_abs_sub_le {a b : ℝ} (h : ∀ tol > 0, |a - b| ≤ tol) : a = b := by
  by_contra hne; have hp : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith [h (|a - b| / 2) (by linarith)]

/-- Uniform radial mollification error on `[r₁, r₂] × [-π, π]` against a nonnegative unit-mass
weight `w`. -/
theorem collar_mollifier_integral_approx {a₀ b₀ r₁ r₂ r_bd M : ℝ}
    (hr12 : r₁ < r₂) (ha : a₀ ≤ r₁) (hb : r₂ ≤ b₀) (hbd : r_bd ∈ Icc a₀ b₀)
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ r ∈ Icc r₁ r₂, 0 ≤ w r)
    (hw_int : ∫ r in r₁..r₂, w r = 1)
    {Ψ : ℝ × ℝ → ℝ} (hΨ_cont : ContinuousOn Ψ (Icc a₀ b₀ ×ˢ Icc (-Real.pi) Real.pi))
    (hΨ_err : ∀ r ∈ Icc r₁ r₂, ∀ τ ∈ Icc (-Real.pi) Real.pi, |Ψ (r, τ) - Ψ (r_bd, τ)| ≤ M) :
    |(∫ τ in (-Real.pi)..Real.pi, ∫ r in r₁..r₂, w r * Ψ (r, τ)) -
      (∫ τ in (-Real.pi)..Real.pi, Ψ (r_bd, τ))| ≤ 2 * Real.pi * M := by
  have hτ_err : ∀ τ ∈ Icc (-Real.pi) Real.pi,
      |(∫ r in r₁..r₂, w r * Ψ (r, τ)) - Ψ (r_bd, τ)| ≤ M := fun τ hτ ↦ by
    have hconst_eq : Ψ (r_bd, τ) = ∫ r in r₁..r₂, w r * Ψ (r_bd, τ) := by
      rw [intervalIntegral.integral_mul_const, hw_int, one_mul]
    have hint1 : IntervalIntegrable (fun r ↦ w r * Ψ (r, τ)) volume r₁ r₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hr12.le]
      exact hw_cont.continuousOn.mul
        (hΨ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun r hr ↦ ⟨⟨ha.trans hr.1, hr.2.trans hb⟩, hτ⟩)
    have hint2 : IntervalIntegrable (fun r ↦ w r * Ψ (r_bd, τ)) volume r₁ r₂ :=
      (hw_cont.mul_const _).intervalIntegrable _ _
    rw [hconst_eq, ← intervalIntegral.integral_sub hint1 hint2]
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun r ↦ w r * Ψ (r, τ) - w r * Ψ (r_bd, τ)) hr12.le
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hr12.le (hint1.sub hint2).abs
      ((hw_cont.mul_const M).intervalIntegrable _ _) fun r hr ↦ by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw_nn r hr)]
        exact mul_le_mul_of_nonneg_left (hΨ_err r hr τ hτ) (hw_nn r hr)
    rw [intervalIntegral.integral_mul_const, hw_int, one_mul] at hmono
    exact habs.trans hmono
  have hcont_sub : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 * Ψ p)
      (Icc r₁ r₂ ×ˢ Icc (-Real.pi) Real.pi) :=
    (hw_cont.comp continuous_fst).continuousOn.mul
      (hΨ_cont.mono (prod_mono (fun _ hr ↦ ⟨ha.trans hr.1, hr.2.trans hb⟩) Subset.rfl))
  have hint_I : IntervalIntegrable (fun τ ↦ ∫ r in r₁..r₂, w r * Ψ (r, τ))
      volume (-Real.pi) Real.pi := by
    obtain ⟨Mψ, hMψ⟩ := ((isCompact_Icc (a := r₁) (b := r₂)).prod
      (isCompact_Icc (a := -Real.pi) (b := Real.pi))).exists_bound_of_continuousOn hcont_sub
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith [Real.pi_pos]) ?_
    simp_rw [intervalIntegral.integral_of_le hr12.le]
    refine continuousOn_of_dominated (bound := fun _ ↦ Mψ)
      (fun τ hτ ↦ (hcont_sub.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr ↦ ⟨Ioc_subset_Icc_self hr, hτ⟩)).aestronglyMeasurable measurableSet_Ioc)
      (fun τ hτ ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact hMψ (r, τ) ⟨Ioc_subset_Icc_self hr, hτ⟩)
      (integrableOn_const measure_Ioc_lt_top.ne)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact hcont_sub.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs ↦ ⟨Ioc_subset_Icc_self hr, hs⟩)
  have hint_B : IntervalIntegrable (fun τ ↦ Ψ (r_bd, τ)) volume (-Real.pi) Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact hΨ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hτ ↦ ⟨hbd, hτ⟩
  rw [← intervalIntegral.integral_sub hint_I hint_B]
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (a := -Real.pi) (b := Real.pi)
    (f := fun τ ↦ (∫ r in r₁..r₂, w r * Ψ (r, τ)) - Ψ (r_bd, τ)) (by linarith [Real.pi_pos])
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
    (hint_I.sub hint_B).abs intervalIntegrable_const hτ_err
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact habs.trans (hmono.trans_eq (by ring))

private noncomputable def innerSmoothSq (R ε s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (R + ε) ^ 2) / ((R + 2 * ε) ^ 2 - (R + ε) ^ 2))

private noncomputable def innerCollarRadial (R ε r : ℝ) : ℝ :=
  innerSmoothSq R ε (r ^ 2)

private noncomputable def innerCollarCutoff (R ε : ℝ) (y : R2) : ℝ :=
  innerSmoothSq R ε (‖y‖ ^ 2)

private noncomputable def innerCollarTrunc (R d ε : ℝ) (u : R2 → ℝ) : R2 → ℝ :=
  (annulusSet 0 R (R + d)).indicator (fun y ↦ innerCollarCutoff R ε y * u y)

private lemma innerCollarCutoff_props {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ContDiff ℝ ∞ (innerSmoothSq R ε) ∧
    ContDiff ℝ ∞ (innerCollarRadial R ε) ∧
    ContDiff ℝ ∞ (innerCollarCutoff R ε) ∧
    (∀ r ≤ R + ε, 0 ≤ r → innerCollarRadial R ε r = 0) ∧
    (∀ r ≥ R + 2 * ε, innerCollarRadial R ε r = 1) ∧
    deriv (innerCollarRadial R ε) (R + ε) = 0 ∧
    deriv (innerCollarRadial R ε) (R + 2 * ε) = 0 ∧
    (∀ r > 0, 0 ≤ deriv (innerCollarRadial R ε) r) ∧
    (∫ r in (R + ε)..(R + 2 * ε), deriv (innerCollarRadial R ε) r = 1) := by
  have hab_sq : (R + ε) ^ 2 < (R + 2 * ε) ^ 2 := by nlinarith
  have hρ_cd : ContDiff ℝ ∞ (innerSmoothSq R ε) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ_cd : ContDiff ℝ ∞ (innerCollarRadial R ε) := hρ_cd.comp (contDiff_id.pow 2)
  have hη_cd : ContDiff ℝ ∞ (innerCollarCutoff R ε) := by
    have heq : innerCollarCutoff R ε = fun z : R2 ↦ innerSmoothSq R ε ⟪z, z⟫_ℝ :=
      funext fun z ↦ by simp [innerCollarCutoff]
    rw [heq]; exact hρ_cd.comp (ContDiff.inner ℝ contDiff_id contDiff_id)
  have hχ_zero : ∀ r ≤ R + ε, 0 ≤ r → innerCollarRadial R ε r = 0 := fun r hr hr0 ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
      (by linarith))
  have hχ_one : ∀ r ≥ R + 2 * ε, innerCollarRadial R ε r = 1 := fun r hr ↦
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by nlinarith))
  have hχ_da : deriv (innerCollarRadial R ε) (R + ε) = 0 := by
    have hlim : Tendsto (deriv (innerCollarRadial R ε)) (𝓝[<] (R + ε)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : 0 < R + ε)] with r hr
        have hev_r : innerCollarRadial R ε =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs; exact hχ_zero s hs.2.le hs.1.le
        simp [hev_r.deriv_eq])
    have : NeBot (𝓝[<] (R + ε)) := nhdsLT_neBot (R + ε)
    exact tendsto_nhds_unique
      (((hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv
        le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hχ_db : deriv (innerCollarRadial R ε) (R + 2 * ε) = 0 := by
    have hlim : Tendsto (deriv (innerCollarRadial R ε)) (𝓝[>] (R + 2 * ε)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hev_r : innerCollarRadial R ε =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hr)] with s hs; exact hχ_one s (le_of_lt hs)
        simp [hev_r.deriv_eq])
    have : NeBot (𝓝[>] (R + 2 * ε)) := nhdsGT_neBot (R + 2 * ε)
    exact tendsto_nhds_unique
      (((hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv
        le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hχ_mono_pos : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ →
      innerCollarRadial R ε r₁ ≤ innerCollarRadial R ε r₂ := fun r₁ r₂ hr1 hr12 ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by nlinarith) (by linarith))
  have hχ'_nn : ∀ r > 0, 0 ≤ deriv (innerCollarRadial R ε) r := fun r hr ↦ by
    have hd : Differentiable ℝ (innerCollarRadial R ε) :=
      (hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero
    refine ge_of_tendsto (hd r).hasDerivAt.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    exact smul_nonneg (inv_nonneg.mpr hs_pos.le)
      (sub_nonneg.mpr (hχ_mono_pos r (r + s) hr.le (by linarith)))
  have hχ_int : ∫ r in (R + ε)..(R + 2 * ε), deriv (innerCollarRadial R ε) r = 1 := by
    have hd : ∀ r ∈ Set.uIcc (R + ε) (R + 2 * ε),
        HasDerivAt (innerCollarRadial R ε) (deriv (innerCollarRadial R ε) r) r := fun r _ ↦
      ((hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero r).hasDerivAt
    have hci : IntervalIntegrable (deriv (innerCollarRadial R ε)) volume (R + ε) (R + 2 * ε) :=
      ((hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv
        le_rfl).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci,
      hχ_zero (R + ε) le_rfl (by positivity), hχ_one (R + 2 * ε) le_rfl, sub_zero]
  exact ⟨hρ_cd, hχ_cd, hη_cd, hχ_zero, hχ_one, hχ_da, hχ_db, hχ'_nn, hχ_int⟩

private lemma innerCollarTrunc_green_eq {R d ε : ℝ} (hR : 0 < R) (_hd : 0 < d) (hε : 0 < ε)
    (h2ε_d4 : 2 * ε < d / 4) {x : R2} (hx : x ∈ annulusSet 0 R (R + d))
    (h2ε_x : R + 2 * ε < (R + ‖x‖) / 2)
    {v : R2 → ℝ} (hv_harm : HarmonicOnNhd v (annulusSet 0 R (R + d)))
    (hv_c1 : ContDiffOn ℝ 1 v (closure (annulusSet 0 R (R + d))))
    {ζ : R2 → ℝ} (hζ_cd : ContDiff ℝ 2 ζ)
    (hζ_one : ∀ y, ‖y‖ ≤ R + d / 3 → ζ y = 1)
    (hζ_zero : ∀ y, R + 2 * d / 3 ≤ ‖y‖ → ζ y = 0) :
    let Ω := annulusSet (0 : R2) R (R + d)
    let u : R2 → ℝ := fun y ↦ ζ y * v y;
    -(u x) + (Real.pi * R ^ 2)⁻¹ * (∫ y in Ω, innerCollarCutoff R ε y * u y) =
      (∫ τ in (-Real.pi)..Real.pi, ∫ r in (R + ε)..(R + 2 * ε),
        deriv (innerCollarRadial R ε) r * collarFluxIntegrand R x Ω u (r, τ)) +
      ∫ y in Ω, Δ u y * neumannGreenKernel R x y := by
  dsimp only
  obtain ⟨hρ_cd, hχ_cd, hη_cd, hχ_zero, hχ_one, hχ_da, hχ_db, _, _⟩ :=
    innerCollarCutoff_props hR hε
  have hx_mem := hx; rw [mem_annulusSet_iff, dist_zero_right] at hx_mem
  have hu_c1_cl : ContDiffOn ℝ 1 (fun y ↦ ζ y * v y) (closure (annulusSet 0 R (R + d))) :=
    ((hζ_cd.of_le (by norm_num)).contDiffOn).mul hv_c1
  have hu_cd2_Ω : ContDiffOn ℝ 2 (fun y ↦ ζ y * v y) (annulusSet 0 R (R + d)) :=
    hζ_cd.contDiffOn.mul (harmonicOnNhd_contDiffOn_nat 2 (isOpen_annulusSet 0 R (R + d)) hv_harm)
  have hΔu_zero_in : ∀ y, R < ‖y‖ → ‖y‖ < R + d / 3 → Δ (fun q ↦ ζ q * v q) y = 0 :=
    fun y hy1 hy2 ↦ by
      have hy_Ω : y ∈ annulusSet (0 : R2) R (R + d) :=
        mem_annulusSet_iff.mpr ⟨by rwa [dist_zero_right], by rw [dist_zero_right]; linarith⟩
      have hev : (fun q ↦ ζ q * v q) =ᶠ[𝓝 y] v := by
        filter_upwards [(isOpen_annulusSet 0 R (R + d / 3)).mem_nhds
          (mem_annulusSet_iff.mpr ⟨by rwa [dist_zero_right], by rwa [dist_zero_right]⟩)] with z hz
        rw [mem_annulusSet_iff, dist_zero_right] at hz; simp [hζ_one z hz.2.le]
      rw [laplacian_eq_of_eventuallyEq hev, (hv_harm y hy_Ω).2.self_of_nhds, Pi.zero_apply]
  have hw_zero_in : ∀ y, ‖y‖ < R + ε → innerCollarTrunc R d ε (fun q ↦ ζ q * v q) y = 0 :=
    fun y hy ↦ by
      rw [innerCollarTrunc]
      by_cases hyΩ : y ∈ annulusSet (0 : R2) R (R + d)
      · rw [Set.indicator_of_mem hyΩ]
        have h0 : innerCollarCutoff R ε y = 0 := hχ_zero ‖y‖ hy.le (norm_nonneg y)
        rw [h0, zero_mul]
      · exact Set.indicator_of_notMem hyΩ _
  have hw_zero_out : ∀ y, R + 2 * d / 3 < ‖y‖ →
      innerCollarTrunc R d ε (fun q ↦ ζ q * v q) y = 0 := fun y hy ↦ by
    rw [innerCollarTrunc]
    by_cases hyΩ : y ∈ annulusSet (0 : R2) R (R + d)
    · rw [Set.indicator_of_mem hyΩ, hζ_zero y hy.le, zero_mul, mul_zero]
    · exact Set.indicator_of_notMem hyΩ _
  have hw_cd : ContDiff ℝ 2 (innerCollarTrunc R d ε (fun q ↦ ζ q * v q)) := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy1 : ‖y‖ < R + ε
    · exact contDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy1] with z hz
        exact hw_zero_in z hz)
    · by_cases hy2 : R + 2 * d / 3 < ‖y‖
      · exact contDiffAt_const.congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy2] with z hz
          exact hw_zero_out z hz)
      · have hyΩ : y ∈ annulusSet (0 : R2) R (R + d) :=
          mem_annulusSet_iff.mpr ⟨by rw [dist_zero_right]; linarith,
            by rw [dist_zero_right]; linarith⟩
        have hev : innerCollarTrunc R d ε (fun q ↦ ζ q * v q) =ᶠ[𝓝 y]
            fun z ↦ innerCollarCutoff R ε z * (ζ z * v z) := by
          filter_upwards [(isOpen_annulusSet 0 R (R + d)).mem_nhds hyΩ] with z hz
          exact Set.indicator_of_mem hz _
        exact (((hη_cd.contDiffAt.of_le (by simp)).mul
          (hu_cd2_Ω.contDiffAt
            ((isOpen_annulusSet 0 R (R + d)).mem_nhds hyΩ)))).congr_of_eventuallyEq hev
  have hw_supp : Function.support (innerCollarTrunc R d ε (fun q ↦ ζ q * v q)) ⊆
      Metric.closedBall (0 : R2) (R + 2 * d / 3) \ Metric.ball 0 (R + ε / 2) := by
    intro y hy; rw [Function.mem_support] at hy
    refine ⟨Metric.mem_closedBall.mpr ?_, fun hb ↦ hy ?_⟩
    · rw [dist_zero_right]; by_contra hgt; push Not at hgt; exact hy (hw_zero_out y hgt)
    · rw [Metric.mem_ball, dist_zero_right] at hb; exact hw_zero_in y (by linarith)
  have hw_cpt : HasCompactSupport (innerCollarTrunc R d ε (fun q ↦ ζ q * v q)) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall 0 (R + 2 * d / 3)).diff isOpen_ball) hw_supp
  have hx_inv_notMem :
      sphereInversion R x ∉ tsupport (innerCollarTrunc R d ε (fun q ↦ ζ q * v q)) := by
    intro hm
    have hm' := closure_minimal hw_supp (isClosed_closedBall.sdiff isOpen_ball) hm
    have hinv_norm : ‖sphereInversion R x‖ < R := by
      rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : R ^ 2 / ‖x‖ ^ 2 * ‖x‖ = R ^ 2 / ‖x‖ := by
        field_simp [(by linarith [hx_mem.1] : 0 < ‖x‖).ne']
      rw [h1, div_lt_iff₀ (by linarith [hx_mem.1])]; nlinarith [hx_mem.1]
    exact hm'.2 (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
  have hwx : innerCollarTrunc R d ε (fun q ↦ ζ q * v q) x = ζ x * v x := by
    rw [innerCollarTrunc, Set.indicator_of_mem hx]
    have hηx : innerCollarCutoff R ε x = 1 := hχ_one ‖x‖ (by linarith [hx_mem.1])
    rw [hηx, one_mul]
  have hint_w : (∫ y, innerCollarTrunc R d ε (fun q ↦ ζ q * v q) y) =
      ∫ y in annulusSet 0 R (R + d), innerCollarCutoff R ε y * (ζ y * v y) := by
    rw [innerCollarTrunc, integral_indicator (isOpen_annulusSet 0 R (R + d)).measurableSet]
  have hgreen := green_identity_compact_support hR hw_cd hw_cpt hx_inv_notMem
  rw [hwx, hint_w] at hgreen
  have hAε_sub_Ω : annulusSet (0 : R2) (R + ε) (R + 2 * ε) ⊆ annulusSet 0 R (R + d) :=
    fun y hy ↦ by
      rw [mem_annulusSet_iff, dist_zero_right] at hy ⊢
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hnull_spheres :
      volume ({y : R2 | ‖y‖ = R + ε} ∪ {y : R2 | ‖y‖ = R + 2 * ε}) = 0 := by
    have hs1 : {y : R2 | ‖y‖ = R + ε} = Metric.sphere 0 (R + ε) := by
      ext y; simp only [Set.mem_ofPred, Metric.mem_sphere, dist_zero_right]
    have hs2 : {y : R2 | ‖y‖ = R + 2 * ε} = Metric.sphere 0 (R + 2 * ε) := by
      ext y; simp only [Set.mem_ofPred, Metric.mem_sphere, dist_zero_right]
    rw [hs1, hs2]
    exact measure_union_null (Measure.addHaar_sphere volume 0 (R + ε))
      (Measure.addHaar_sphere volume 0 (R + 2 * ε))
  have h_ae_eq : (fun y ↦ Δ (innerCollarTrunc R d ε (fun q ↦ ζ q * v q)) y *
      neumannGreenKernel R x y) =ᵐ[volume]
      fun y ↦ (annulusSet 0 (R + ε) (R + 2 * ε)).indicator
        (fun z ↦ Δ (fun q ↦ innerCollarCutoff R ε q * (ζ q * v q)) z *
          neumannGreenKernel R x z) y +
        (annulusSet 0 R (R + d)).indicator
          (fun z ↦ Δ (fun q ↦ ζ q * v q) z * neumannGreenKernel R x z) y := by
    filter_upwards [compl_mem_ae_iff.mpr hnull_spheres] with y hy
    simp only [mem_compl_iff, mem_union, Set.mem_ofPred, not_or] at hy
    rcases lt_or_gt_of_ne hy.1 with hlt1 | hgt1
    · have hw0 : Δ (innerCollarTrunc R d ε (fun q ↦ ζ q * v q)) y = 0 := by
        have hev : innerCollarTrunc R d ε (fun q ↦ ζ q * v q) =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt1] with z hz
          exact hw_zero_in z hz
        rw [laplacian_eq_of_eventuallyEq hev, TauCeti.laplacian_eq_traceL]; simp
      have hnotA : y ∉ annulusSet (0 : R2) (R + ε) (R + 2 * ε) := fun h ↦ by
        rw [mem_annulusSet_iff, dist_zero_right] at h; linarith
      rw [hw0, zero_mul, Set.indicator_of_notMem hnotA, zero_add]
      by_cases hyΩ : y ∈ annulusSet (0 : R2) R (R + d)
      · rw [Set.indicator_of_mem hyΩ]
        rw [mem_annulusSet_iff, dist_zero_right] at hyΩ
        rw [hΔu_zero_in y hyΩ.1 (by linarith), zero_mul]
      · rw [Set.indicator_of_notMem hyΩ]
    · rcases lt_or_gt_of_ne hy.2 with hlt2 | hgt2
      · have hyA : y ∈ annulusSet (0 : R2) (R + ε) (R + 2 * ε) :=
          mem_annulusSet_iff.mpr ⟨by rwa [dist_zero_right], by rwa [dist_zero_right]⟩
        have hyΩ : y ∈ annulusSet (0 : R2) R (R + d) := hAε_sub_Ω hyA
        have hev : innerCollarTrunc R d ε (fun q ↦ ζ q * v q) =ᶠ[𝓝 y]
            fun q ↦ innerCollarCutoff R ε q * (ζ q * v q) := by
          filter_upwards [(isOpen_annulusSet 0 R (R + d)).mem_nhds hyΩ] with z hz
          exact Set.indicator_of_mem hz _
        rw [Set.indicator_of_mem hyA, Set.indicator_of_mem hyΩ, laplacian_eq_of_eventuallyEq hev,
          hΔu_zero_in y (by linarith) (by linarith), zero_mul, add_zero]
      · have hnotA : y ∉ annulusSet (0 : R2) (R + ε) (R + 2 * ε) := fun h ↦ by
          rw [mem_annulusSet_iff, dist_zero_right] at h; linarith
        rw [Set.indicator_of_notMem hnotA, zero_add]
        by_cases hyΩ : y ∈ annulusSet (0 : R2) R (R + d)
        · have hev : innerCollarTrunc R d ε (fun q ↦ ζ q * v q) =ᶠ[𝓝 y] fun q ↦ ζ q * v q := by
            filter_upwards [((isOpen_annulusSet 0 R (R + d)).inter
              (isOpen_lt continuous_const continuous_norm)).mem_nhds ⟨hyΩ, hgt2⟩] with z ⟨hzΩ, hzgt⟩
            rw [innerCollarTrunc, Set.indicator_of_mem hzΩ]
            have h1 : innerCollarCutoff R ε z = 1 := hχ_one ‖z‖ hzgt.le
            rw [h1, one_mul]
          rw [Set.indicator_of_mem hyΩ, laplacian_eq_of_eventuallyEq hev]
        · have hy_ge : R + d ≤ ‖y‖ := by
            by_contra hlt; push Not at hlt
            exact hyΩ (mem_annulusSet_iff.mpr ⟨by rw [dist_zero_right]; linarith,
              by rwa [dist_zero_right]⟩)
          have hev : innerCollarTrunc R d ε (fun q ↦ ζ q * v q) =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
              (by linarith : R + 2 * d / 3 < ‖y‖)] with z hz
            exact hw_zero_out z hz
          rw [Set.indicator_of_notMem hyΩ, laplacian_eq_of_eventuallyEq hev,
            TauCeti.laplacian_eq_traceL]; simp
  have hcollar_cont : ContinuousOn
      (fun z ↦ Δ (fun q ↦ innerCollarCutoff R ε q * (ζ q * v q)) z * neumannGreenKernel R x z)
      (Metric.closedBall 0 (R + 2 * ε) \ Metric.ball 0 (R + ε)) := by
    have hsub_Ω : Metric.closedBall (0 : R2) (R + 2 * ε) \ Metric.ball 0 (R + ε) ⊆
        annulusSet 0 R (R + d) := by
      intro z hz
      simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
        not_lt] at hz
      exact mem_annulusSet_iff.mpr ⟨by rw [dist_zero_right]; linarith [hz.2],
        by rw [dist_zero_right]; linarith [hz.1]⟩
    have hlap_cont := (((hη_cd.of_le (by simp)).contDiffOn.mul hu_cd2_Ω).continuousOn_laplacian
      (isOpen_annulusSet 0 R (R + d))).mono hsub_Ω
    refine hlap_cont.mul (fun z hz ↦ ?_)
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hz
    have hzx : z ≠ x := fun h ↦ by have := congrArg norm h; linarith [hz.1, hx_mem.1]
    have hzi : z ≠ sphereInversion R x := fun h ↦ by
      have hn := congrArg norm h
      rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)] at hn
      have h1 : R ^ 2 / ‖x‖ ^ 2 * ‖x‖ = R ^ 2 / ‖x‖ := by
        field_simp [(by linarith [hx_mem.1] : 0 < ‖x‖).ne']
      rw [h1] at hn
      have : R ^ 2 / ‖x‖ < R := by rw [div_lt_iff₀ (by linarith [hx_mem.1])]; nlinarith [hx_mem.1]
      linarith [hz.2]
    exact (contDiffAt_neumannGreenKernel (n := 1) hzx hzi).continuousAt.continuousWithinAt
  have hAε_int : Integrable ((annulusSet 0 (R + ε) (R + 2 * ε)).indicator
      (fun z ↦ Δ (fun q ↦ innerCollarCutoff R ε q * (ζ q * v q)) z *
        neumannGreenKernel R x z)) := by
    rw [integrable_indicator_iff (isOpen_annulusSet 0 (R + ε) (R + 2 * ε)).measurableSet]
    refine (hcollar_cont.integrableOn_compact
      ((isCompact_closedBall 0 (R + 2 * ε)).diff isOpen_ball)).mono_set (fun z hz ↦ ?_)
    rw [mem_annulusSet_iff, dist_zero_right] at hz
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.2.le),
      fun hb ↦ by rw [Metric.mem_ball, dist_zero_right] at hb; linarith [hz.1]⟩
  have hΔw_int : Integrable
      (fun y ↦ Δ (innerCollarTrunc R d ε (fun q ↦ ζ q * v q)) y * neumannGreenKernel R x y) := by
    have hfund_i : Integrable (fun y : R2 ↦
        Δ (innerCollarTrunc R d ε (fun q ↦ ζ q * v q)) y * fundamentalSolution2D (y - x)) := by
      have hi := TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub
        (hw_cd.comp planeToComplex.symm.contDiff)
        (hw_cpt.comp_homeomorph planeToComplex.symm.toHomeomorph) (planeToComplex x)
      exact ((planeToComplex.measurePreserving.integrable_comp_emb
        planeToComplex.toHomeomorph.measurableEmbedding).mpr hi).congr (ae_of_all _ fun y ↦ by
          dsimp only [Function.comp_apply]
          rw [congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right planeToComplex.symm
              (innerCollarTrunc R d ε (fun q ↦ ζ q * v q))) (planeToComplex y),
            Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, ← map_sub,
            ← fundamentalSolution2D_eq_planarNewtonianKernel])
    obtain ⟨ψ, hψ_cd, _, hψ_one, hψ_cpt, hψ_supp⟩ :=
      hw_cpt.isCompact.exists_contDiff_cutoff (U := {sphereInversion R x}ᶜ) isOpen_compl_singleton
        (fun y hy h_mem ↦ hx_inv_notMem ((Set.mem_singleton_iff.mp h_mem) ▸ hy))
    have hcorr_i : Integrable (fun y ↦
        Δ (innerCollarTrunc R d ε (fun q ↦ ζ q * v q)) y * neumannCorrector R x y) := by
      have hφ_c : Continuous (fun y ↦ ψ y * neumannCorrector R x y) := by
        rw [continuous_iff_continuousAt]; intro y
        by_cases hyU : y ∈ ({sphereInversion R x}ᶜ : Set R2)
        · exact hψ_cd.continuous.continuousAt.mul
            (contDiffAt_neumannCorrector (n := 1)
              (Set.mem_compl_singleton_iff.mp hyU)).continuousAt
        · have hy_not : y ∉ tsupport ψ := fun h ↦ hyU (hψ_supp h)
          exact (continuousAt_const (y := (0 : ℝ))).congr (by
            filter_upwards [isClosed_tsupport ψ |>.isOpen_compl.mem_nhds hy_not] with z hz
            rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
      refine ((hw_cd.continuous_laplacian.mul hφ_c).integrable_of_hasCompactSupport (μ := volume)
        hw_cpt.laplacian.mul_right).congr (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ tsupport (innerCollarTrunc R d ε (fun q ↦ ζ q * v q))
      · have h1 : ψ y = 1 :=
          Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset (hψ_one hy)))
        simp only [Pi.mul_apply]; rw [h1, one_mul]
      · simp [image_eq_zero_of_notMem_tsupport
          (fun h ↦ hy (TauCeti.tsupport_laplacian_subset _ h))]
    exact (hfund_i.sub hcorr_i).congr
      (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply, neumannGreenKernel_def, mul_sub])
  have hΩ_Δ_int : Integrable ((annulusSet 0 R (R + d)).indicator
      (fun z ↦ Δ (fun q ↦ ζ q * v q) z * neumannGreenKernel R x z)) :=
    ((hΔw_int.congr h_ae_eq).sub hAε_int).congr (ae_of_all _ fun _ ↦ add_sub_cancel_left _ _)
  have hsplit_int : ∫ y, Δ (innerCollarTrunc R d ε (fun q ↦ ζ q * v q)) y *
      neumannGreenKernel R x y =
      (∫ y in annulusSet 0 (R + ε) (R + 2 * ε),
        Δ (fun q ↦ innerCollarCutoff R ε q * (ζ q * v q)) y * neumannGreenKernel R x y) +
      ∫ y in annulusSet 0 R (R + d), Δ (fun q ↦ ζ q * v q) y * neumannGreenKernel R x y := by
    rw [integral_congr_ae h_ae_eq, integral_add hAε_int hΩ_Δ_int,
      integral_indicator (isOpen_annulusSet 0 (R + ε) (R + 2 * ε)).measurableSet,
      integral_indicator (isOpen_annulusSet 0 R (R + d)).measurableSet]
  have hpolar_Aε : ∫ y in annulusSet 0 (R + ε) (R + 2 * ε),
      Δ (fun q ↦ innerCollarCutoff R ε q * (ζ q * v q)) y * neumannGreenKernel R x y =
      ∫ τ in (-Real.pi)..Real.pi, ∫ r in (R + ε)..(R + 2 * ε),
        deriv (innerCollarRadial R ε) r *
          collarFluxIntegrand R x (annulusSet 0 R (R + d)) (fun q ↦ ζ q * v q) (r, τ) := by
    rw [setIntegral_annulusSet_zero_eq_polar (by positivity) (by linarith) hcollar_cont]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hlin : ContDiff ℝ 1 (fun s : ℝ ↦ circleParam 0 s τ) := by
      rw [funext fun s ↦ circleParam_zero_eq_smul s τ]; exact contDiff_id.smul contDiff_const
    have hmem_Ω_ray : ∀ r ∈ Icc (R + ε) (R + 2 * ε),
        circleParam 0 r τ ∈ annulusSet (0 : R2) R (R + d) := fun r hr ↦ by
      rw [mem_annulusSet_iff, dist_zero_right,
        mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 (by linarith [hr.1]) τ)]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hpoles_ray : ∀ r ∈ Icc (R + ε) (R + 2 * ε),
        circleParam 0 r τ ≠ x ∧ circleParam 0 r τ ≠ sphereInversion R x := fun r hr ↦ by
      have hn : ‖circleParam 0 r τ‖ = r :=
        mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 (by linarith [hr.1]) τ)
      have hinv_norm : ‖sphereInversion R x‖ < R := by
        rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 : R ^ 2 / ‖x‖ ^ 2 * ‖x‖ = R ^ 2 / ‖x‖ := by
          field_simp [(by linarith [hx_mem.1] : 0 < ‖x‖).ne']
        rw [h1, div_lt_iff₀ (by linarith [hx_mem.1])]; nlinarith [hx_mem.1]
      exact ⟨fun h ↦ by have := congrArg norm h; linarith [hr.2, hx_mem.1],
        fun h ↦ by have := congrArg norm h; linarith [hr.1]⟩
    have hf_ray_c1 : ContDiffOn ℝ 1 (fun r ↦ (ζ (circleParam 0 r τ) * v (circleParam 0 r τ)))
        (Icc (R + ε) (R + 2 * ε)) :=
      hu_c1_cl.comp hlin.contDiffOn fun r hr ↦ subset_closure (hmem_Ω_ray r hr)
    have hg_ray_c1 : ContDiffOn ℝ 1 (fun r ↦ neumannGreenKernel R x (circleParam 0 r τ))
        (Icc (R + ε) (R + 2 * ε)) := fun r hr ↦
      ((contDiffAt_neumannGreenKernel (n := 1) (hpoles_ray r hr).1
        (hpoles_ray r hr).2).comp r hlin.contDiffAt).contDiffWithinAt
    have hray_dw_f : ∀ r ∈ Icc (R + ε) (R + 2 * ε),
        derivWithin (fun s ↦ ζ (circleParam 0 s τ) * v (circleParam 0 s τ))
          (Icc (R + ε) (R + 2 * ε)) r =
          (fderivWithin ℝ (fun q ↦ ζ q * v q) (closure (annulusSet 0 R (R + d)))
            (circleParam 0 r τ)) (circleParam 0 1 τ) := fun r hr ↦ by
      have hyΩ := hmem_Ω_ray r hr
      have hu_at := ((hu_cd2_Ω.contDiffAt
        ((isOpen_annulusSet 0 R (R + d)).mem_nhds hyΩ)).differentiableAt (by norm_num)).hasFDerivAt
      have hcurve : HasDerivAt (fun s : ℝ ↦ circleParam 0 s τ) (circleParam 0 1 τ) r := by
        rw [funext fun s ↦ circleParam_zero_eq_smul s τ]
        simpa using (hasDerivAt_id r).smul_const (circleParam 0 1 τ)
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset
        ((isOpen_annulusSet 0 R (R + d)).mem_nhds hyΩ) subset_closure)]
      exact (hu_at.comp_hasDerivAt r hcurve).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by linarith : R + ε < R + 2 * ε) r hr)
    have hray_dw_g : ∀ r ∈ Icc (R + ε) (R + 2 * ε),
        derivWithin (fun s ↦ neumannGreenKernel R x (circleParam 0 s τ))
          (Icc (R + ε) (R + 2 * ε)) r =
          fderiv ℝ (neumannGreenKernel R x) (circleParam 0 r τ) (circleParam 0 1 τ) :=
      fun r hr ↦ by
        have hg_at := ((contDiffAt_neumannGreenKernel (n := 1) (hpoles_ray r hr).1
          (hpoles_ray r hr).2).differentiableAt one_ne_zero).hasFDerivAt
        have hcurve : HasDerivAt (fun s : ℝ ↦ circleParam 0 s τ) (circleParam 0 1 τ) r := by
          rw [funext fun s ↦ circleParam_zero_eq_smul s τ]
          simpa using (hasDerivAt_id r).smul_const (circleParam 0 1 τ)
        exact (hg_at.comp_hasDerivAt r hcurve).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (by linarith : R + ε < R + 2 * ε) r hr)
    have hcongr_in : Set.EqOn
        (fun r ↦ r * (Δ (fun q ↦ innerCollarCutoff R ε q * (ζ q * v q)) (circleParam 0 r τ) *
          neumannGreenKernel R x (circleParam 0 r τ)))
        (fun r ↦ r * ((ζ (circleParam 0 r τ) * v (circleParam 0 r τ)) *
            (deriv (deriv (innerCollarRadial R ε)) r + r⁻¹ * deriv (innerCollarRadial R ε) r) +
          2 * deriv (innerCollarRadial R ε) r *
            derivWithin (fun s ↦ ζ (circleParam 0 s τ) * v (circleParam 0 s τ))
              (Icc (R + ε) (R + 2 * ε)) r) *
          neumannGreenKernel R x (circleParam 0 r τ))
        (Set.uIcc (R + ε) (R + 2 * ε)) := by
      rw [Set.uIcc_of_le (by linarith)]; intro r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hy_norm : ‖circleParam 0 r τ‖ = r :=
        mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 hr_pos.le τ)
      have hyΩ := hmem_Ω_ray r hr
      have hy_u : (fun q ↦ ζ q * v q) =ᶠ[𝓝 (circleParam 0 r τ)] v := by
        have hy_lt : ‖circleParam 0 r τ‖ < R + d / 3 := by rw [hy_norm]; linarith [hr.2]
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy_lt] with z hz
        simp [hζ_one z hz.le]
      have hu_harm_at : HarmonicAt (fun q ↦ ζ q * v q) (circleParam 0 r τ) := by
        refine ⟨hu_cd2_Ω.contDiffAt ((isOpen_annulusSet 0 R (R + d)).mem_nhds hyΩ), ?_⟩
        filter_upwards [(hv_harm _ hyΩ).2, hy_u.eventuallyEq_nhds] with z hz2 hz1
        rw [laplacian_eq_of_eventuallyEq hz1, hz2, Pi.zero_apply]
      have hrad := radial_sq_laplacian_mul_harmonic hρ_cd hu_harm_at
        (norm_ne_zero_iff.mp (by linarith [hy_norm]))
      have hunit : ‖circleParam 0 r τ‖⁻¹ • circleParam 0 r τ = circleParam 0 1 τ := by
        rw [hy_norm, circleParam_zero_eq_smul r τ, inv_smul_smul₀ hr_pos.ne']
      have hfd_eq : fderiv ℝ (fun q ↦ ζ q * v q) (circleParam 0 r τ) (circleParam 0 1 τ) =
          derivWithin (fun s ↦ ζ (circleParam 0 s τ) * v (circleParam 0 s τ))
            (Icc (R + ε) (R + 2 * ε)) r := by
        rw [hray_dw_f r hr, fderivWithin_of_mem_nhds
          (Filter.mem_of_superset ((isOpen_annulusSet 0 R (R + d)).mem_nhds hyΩ) subset_closure)]
      change r * (Δ (fun z ↦ innerSmoothSq R ε (‖z‖ ^ 2) * (ζ z * v z)) (circleParam 0 r τ) *
        neumannGreenKernel R x (circleParam 0 r τ)) = _
      rw [show innerCollarRadial R ε = fun s ↦ innerSmoothSq R ε (s ^ 2) from rfl,
        hrad, hunit, hy_norm, hfd_eq]; ring
    rw [intervalIntegral.integral_congr hcongr_in,
      collar_radial_ibp (by linarith) (hχ_cd.of_le (by simp)) hχ_da hχ_db
        hf_ray_c1 hg_ray_c1 (by linarith)]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hr
    rw [collarFluxIntegrand, hray_dw_f r hr, hray_dw_g r hr]
  linarith [hgreen, hsplit_int, hpolar_Aε]

/-- **Proposition 5.2 (`prop1`, lines 845–871 of `holder1906.tex`)**: Green's representation
formula on `Ω = annulusSet 0 R (R + d)` for `u = ζ v`, where `v` is harmonic in `Ω` and `C¹` on
`closure Ω`, and `ζ` equals `1` on `‖y‖ ≤ R + d / 3` and `0` on `R + 2 * d / 3 ≤ ‖y‖`. The unit
normal `ν(y) = R⁻¹ • y` on `∂B_R` points outside `B_R`. -/
theorem annulus_neumann_green_repr_inner {R d : ℝ} (hR : 0 < R) (hd : 0 < d)
    {v : R2 → ℝ} (hv_harm : HarmonicOnNhd v (annulusSet 0 R (R + d)))
    (hv_c1 : ContDiffOn ℝ 1 v (closure (annulusSet 0 R (R + d))))
    {ζ : R2 → ℝ} (hζ_cd : ContDiff ℝ 2 ζ)
    (hζ_one : ∀ y, ‖y‖ ≤ R + d / 3 → ζ y = 1)
    (hζ_zero : ∀ y, R + 2 * d / 3 ≤ ‖y‖ → ζ y = 0) :
    let Ω := annulusSet (0 : R2) R (R + d)
    let u : R2 → ℝ := fun y ↦ ζ y * v y
    ∀ x ∈ Ω,
      u x = (Real.pi * R ^ 2)⁻¹ * (∫ y in Ω, u y) -
        R * (∫ τ in (-Real.pi)..Real.pi,
          (fderivWithin ℝ u (closure Ω) (circleParam 0 R τ)) (R⁻¹ • circleParam 0 R τ) *
            neumannGreenKernel R x (circleParam 0 R τ)) -
        ∫ y in Ω, Δ u y * neumannGreenKernel R x y := by
  dsimp only
  intro x hx
  have hx_mem := hx; rw [mem_annulusSet_iff, dist_zero_right] at hx_mem
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hx_mem.1])
  have hxR : ‖x‖ ≠ R := hx_mem.1.ne'
  have hcl_eq : closure (annulusSet (0 : R2) R (R + d)) =
      Metric.closedBall 0 (R + d) \ Metric.ball 0 R :=
    closure_annulusSet_eq hR.le (by linarith)
  have hcl_compact : IsCompact (closure (annulusSet (0 : R2) R (R + d))) := by
    rw [hcl_eq]; exact (isCompact_closedBall 0 (R + d)).diff isOpen_ball
  have hu_c1_cl : ContDiffOn ℝ 1 (fun y ↦ ζ y * v y) (closure (annulusSet 0 R (R + d))) :=
    ((hζ_cd.of_le (by norm_num)).contDiffOn).mul hv_c1
  have hu_diff_cl := (contDiffOn_succ_iff_fderivWithin
    (uniqueDiffOn_closure_annulusSet hR (by linarith))).mp
    (show ContDiffOn ℝ (0 + 1) (fun y ↦ ζ y * v y) (closure (annulusSet 0 R (R + d)))
      from hu_c1_cl)
  have hu_fdw_cont :
      ContinuousOn (fderivWithin ℝ (fun y ↦ ζ y * v y) (closure (annulusSet 0 R (R + d))))
        (closure (annulusSet 0 R (R + d))) := by
    simpa [contDiffOn_zero] using hu_diff_cl.2.2
  obtain ⟨Mu, hMu⟩ := hcl_compact.exists_bound_of_continuousOn hu_c1_cl.continuousOn
  have hMu_nn : 0 ≤ max Mu 1 := by positivity
  let r_hi : ℝ := min (R + d / 4) ((R + ‖x‖) / 2)
  have hr_hi_gt : R < r_hi := lt_min (by linarith) (by linarith [hx_mem.1])
  have hr_hi_le_d4 : r_hi ≤ R + d / 4 := min_le_left _ _
  have hr_hi_le_mid : r_hi ≤ (R + ‖x‖) / 2 := min_le_right _ _
  have hmem_cl_Rect : ∀ p ∈ Icc R r_hi ×ˢ Icc (-Real.pi) Real.pi,
      circleParam 0 p.1 p.2 ∈ closure (annulusSet (0 : R2) R (R + d)) := by
    rintro ⟨r, τ⟩ ⟨hr_m, _⟩; dsimp only at hr_m ⊢; rw [hcl_eq]
    have hnorm : ‖circleParam 0 r τ‖ = r :=
      mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 (hR.le.trans hr_m.1) τ)
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, hnorm,
      not_lt]
    exact ⟨by linarith [hr_m.2, hr_hi_le_d4], hr_m.1⟩
  have hG_poles : ∀ p ∈ Icc R r_hi ×ˢ Icc (-Real.pi) Real.pi,
      circleParam 0 p.1 p.2 ≠ x ∧ circleParam 0 p.1 p.2 ≠ sphereInversion R x := by
    rintro ⟨r, τ⟩ ⟨hr_m, _⟩; dsimp only at hr_m ⊢
    have hnorm : ‖circleParam 0 r τ‖ = r :=
      mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 (hR.le.trans hr_m.1) τ)
    have hinv_norm : ‖sphereInversion R x‖ < R := by
      rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : R ^ 2 / ‖x‖ ^ 2 * ‖x‖ = R ^ 2 / ‖x‖ := by
        field_simp [(by linarith [hx_mem.1] : 0 < ‖x‖).ne']
      rw [h1, div_lt_iff₀ (by linarith [hx_mem.1])]; nlinarith [hx_mem.1]
    exact ⟨fun h ↦ by have := congrArg norm h; linarith [hr_m.2, hr_hi_le_mid, hx_mem.1],
      fun h ↦ by have := congrArg norm h; linarith [hr_m.1]⟩
  have hΨ_cont := continuousOn_collarFluxIntegrand (R_ker := R) hu_c1_cl.continuousOn
    hu_fdw_cont hmem_cl_Rect hG_poles
  have hΨ_uc : UniformContinuousOn
      (collarFluxIntegrand R x (annulusSet 0 R (R + d)) (fun y ↦ ζ y * v y))
      (Icc R r_hi ×ˢ Icc (-Real.pi) Real.pi) :=
    ((isCompact_Icc (a := R) (b := r_hi)).prod
      (isCompact_Icc (a := -Real.pi) (b := Real.pi))).uniformContinuousOn_of_continuous hΨ_cont
  have hB_eq : R * (∫ τ in (-Real.pi)..Real.pi,
      (fderivWithin ℝ (fun y ↦ ζ y * v y) (closure (annulusSet 0 R (R + d)))
        (circleParam 0 R τ)) (R⁻¹ • circleParam 0 R τ) *
        neumannGreenKernel R x (circleParam 0 R τ)) =
      ∫ τ in (-Real.pi)..Real.pi,
        collarFluxIntegrand R x (annulusSet 0 R (R + d)) (fun y ↦ ζ y * v y) (R, τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hsmul : circleParam 0 1 τ = R⁻¹ • circleParam 0 R τ := by
      rw [circleParam_zero_eq_smul R τ, inv_smul_smul₀ hR.ne']
    have hnormR : ‖circleParam 0 R τ‖ = R :=
      mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 hR.le τ)
    rw [collarFluxIntegrand, hsmul, radial_deriv_neumannGreenKernel_eq_zero hR hx0 hxR hnormR,
      mul_zero, sub_zero]
  suffices hmain : -(ζ x * v x) +
      (Real.pi * R ^ 2)⁻¹ * (∫ y in annulusSet 0 R (R + d), ζ y * v y) =
      (∫ τ in (-Real.pi)..Real.pi,
        collarFluxIntegrand R x (annulusSet 0 R (R + d)) (fun y ↦ ζ y * v y) (R, τ)) +
      (∫ y in annulusSet 0 R (R + d), Δ (fun q ↦ ζ q * v q) y * neumannGreenKernel R x y) by
    linarith [hB_eq]
  refine eq_of_forall_pos_abs_sub_le fun tol htol_pos ↦ ?_
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hΨ_uc
    (tol / (4 * Real.pi + 1)) (by positivity)
  let K_den : ℝ := (Real.pi * R ^ 2)⁻¹ * max Mu 1 * (Real.pi * (4 * R + 4 * r_hi))
  have hK_nn : 0 ≤ K_den := by dsimp [K_den]; positivity
  let ε : ℝ := min (min ((r_hi - R) / 3) (δ_uc / 3))
    (min ((tol / 2) / (K_den + 1)) (r_hi - R))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (by linarith) (by positivity)) (lt_min (by positivity) (by linarith))
  have h2ε_lt_rhi : R + 2 * ε < r_hi := by
    have : ε ≤ (r_hi - R) / 3 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have h2ε_lt_uc : 2 * ε < δ_uc := by
    have : ε ≤ δ_uc / 3 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hε_le_ε3 : ε ≤ (tol / 2) / (K_den + 1) := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨_, hχ_cd, hη_cd, _, hχ_one, _, _, hχ'_nn, hχ_int_one⟩ :=
    innerCollarCutoff_props hR hε_pos
  have hsplit_eq := innerCollarTrunc_green_eq hR hd hε_pos
    (by linarith [h2ε_lt_rhi, hr_hi_le_d4]) hx (by linarith [h2ε_lt_rhi, hr_hi_le_mid])
    hv_harm hv_c1 hζ_cd hζ_one hζ_zero
  have hχ'_cont : Continuous (deriv (innerCollarRadial R ε)) :=
    (hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
  have hcollar_err :
      |(∫ τ in (-Real.pi)..Real.pi, ∫ r in (R + ε)..(R + 2 * ε),
          deriv (innerCollarRadial R ε) r *
            collarFluxIntegrand R x (annulusSet 0 R (R + d)) (fun y ↦ ζ y * v y) (r, τ)) -
        (∫ τ in (-Real.pi)..Real.pi,
          collarFluxIntegrand R x (annulusSet 0 R (R + d)) (fun y ↦ ζ y * v y) (R, τ))| ≤
      tol / 2 := by
    have hm := collar_mollifier_integral_approx (a₀ := R) (b₀ := r_hi)
      (r₁ := R + ε) (r₂ := R + 2 * ε) (r_bd := R) (M := tol / (4 * Real.pi + 1))
      (by linarith) (by linarith) h2ε_lt_rhi.le ⟨le_rfl, hr_hi_gt.le⟩ hχ'_cont
      (fun r hr ↦ hχ'_nn r (by linarith [hr.1])) hχ_int_one hΨ_cont
      fun r hr τ hτ ↦ by
        have hdist : dist (r, τ) (R, τ) < δ_uc := by
          rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _),
            abs_of_nonneg (by linarith [hr.1])]
          linarith [hr.2]
        simpa [Real.dist_eq] using le_of_lt
          (hδ_uc (r, τ) ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hτ⟩
            (R, τ) ⟨⟨le_rfl, hr_hi_gt.le⟩, hτ⟩ hdist)
    have hcalc : 2 * Real.pi * (tol / (4 * Real.pi + 1)) ≤ tol / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.pi_pos, htol_pos]
    exact hm.trans hcalc
  have hmean_err : |(Real.pi * R ^ 2)⁻¹ *
      (∫ y in annulusSet 0 R (R + d), innerCollarCutoff R ε y * (ζ y * v y)) -
      (Real.pi * R ^ 2)⁻¹ * (∫ y in annulusSet 0 R (R + d), ζ y * v y)| ≤ tol / 2 := by
    have hu_int_Ω : IntegrableOn (fun y ↦ ζ y * v y) (annulusSet 0 R (R + d)) volume :=
      (hu_c1_cl.continuousOn.integrableOn_compact hcl_compact).mono_set subset_closure
    have hηu_int_Ω : IntegrableOn (fun y ↦ innerCollarCutoff R ε y * (ζ y * v y))
        (annulusSet 0 R (R + d)) volume :=
      (hη_cd.continuous.continuousOn.mul hu_c1_cl.continuousOn |>.integrableOn_compact
        hcl_compact).mono_set subset_closure
    rw [← mul_sub, ← integral_sub hηu_int_Ω hu_int_Ω, abs_mul,
      abs_of_pos (by positivity : 0 < (Real.pi * R ^ 2)⁻¹)]
    have hS2ε_sub : annulusSet (0 : R2) R (R + 2 * ε) ⊆ annulusSet 0 R (R + d) := fun y hy ↦ by
      rw [mem_annulusSet_iff, dist_zero_right] at hy ⊢
      exact ⟨hy.1, by linarith [hy.2, h2ε_lt_rhi, hr_hi_le_d4]⟩
    have hsub_eq : (∫ y in annulusSet 0 R (R + d),
        (innerCollarCutoff R ε y * (ζ y * v y) - (ζ y * v y))) =
        ∫ y in annulusSet 0 R (R + 2 * ε),
          (innerCollarCutoff R ε y * (ζ y * v y) - (ζ y * v y)) := by
      rw [← integral_indicator (isOpen_annulusSet 0 R (R + d)).measurableSet,
        ← integral_indicator (isOpen_annulusSet 0 R (R + 2 * ε)).measurableSet]
      congr 1; funext y
      by_cases hyS : y ∈ annulusSet (0 : R2) R (R + 2 * ε)
      · rw [Set.indicator_of_mem hyS, Set.indicator_of_mem (hS2ε_sub hyS)]
      · rw [Set.indicator_of_notMem hyS]
        by_cases hyΩ : y ∈ annulusSet (0 : R2) R (R + d)
        · rw [Set.indicator_of_mem hyΩ]
          rw [mem_annulusSet_iff, dist_zero_right] at hyΩ
          have hge : R + 2 * ε ≤ ‖y‖ := by
            by_contra hlt; push Not at hlt
            exact hyS (mem_annulusSet_iff.mpr ⟨by rw [dist_zero_right]; exact hyΩ.1,
              by rwa [dist_zero_right]⟩)
          have h1 : innerCollarCutoff R ε y = 1 := hχ_one ‖y‖ hge
          rw [h1, one_mul, sub_self]
        · rw [Set.indicator_of_notMem hyΩ]
    rw [hsub_eq, ← Real.norm_eq_abs]
    have hpt_le : ∀ y ∈ annulusSet (0 : R2) R (R + 2 * ε),
        ‖innerCollarCutoff R ε y * (ζ y * v y) - (ζ y * v y)‖ ≤ max Mu 1 := fun y hy ↦ by
      have hη_01 : 0 ≤ innerCollarCutoff R ε y ∧ innerCollarCutoff R ε y ≤ 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have h1 : |innerCollarCutoff R ε y - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      rw [show innerCollarCutoff R ε y * (ζ y * v y) - (ζ y * v y) =
          (innerCollarCutoff R ε y - 1) * (ζ y * v y) by ring,
        norm_mul, Real.norm_eq_abs (innerCollarCutoff R ε y - 1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
        ((hMu y (subset_closure (hS2ε_sub hy))).trans (le_max_left _ _))
    have hvol_S2ε : volume.real (annulusSet (0 : R2) R (R + 2 * ε)) ≤
        Real.pi * (4 * R + 4 * r_hi) * ε := by
      have hv := volume_real_annulusSet_le hR.le (by linarith : R ≤ R + 2 * ε)
      have hsq : (R + 2 * ε) ^ 2 - R ^ 2 ≤ (4 * R + 4 * r_hi) * ε := by nlinarith [h2ε_lt_rhi]
      exact hv.trans ((mul_le_mul_of_nonneg_left hsq Real.pi_pos.le).trans_eq (by ring))
    have hint_S2ε := (hηu_int_Ω.sub hu_int_Ω).mono_set hS2ε_sub
    have hS2ε_fin : volume (annulusSet (0 : R2) R (R + 2 * ε)) ≠ ⊤ :=
      ne_top_of_le_ne_top hcl_compact.measure_lt_top.ne
        (measure_mono (hS2ε_sub.trans subset_closure))
    have hint_norm : ‖∫ y in annulusSet 0 R (R + 2 * ε),
        (innerCollarCutoff R ε y * (ζ y * v y) - (ζ y * v y))‖ ≤
        volume.real (annulusSet (0 : R2) R (R + 2 * ε)) * max Mu 1 :=
      (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on hint_S2ε.norm (integrableOn_const (C := max Mu 1) (hs := hS2ε_fin))
          (isOpen_annulusSet 0 R (R + 2 * ε)).measurableSet hpt_le).trans_eq
          (by simp [Measure.real]))
    calc (Real.pi * R ^ 2)⁻¹ * ‖∫ y in annulusSet 0 R (R + 2 * ε),
            (innerCollarCutoff R ε y * (ζ y * v y) - (ζ y * v y))‖
        ≤ (Real.pi * R ^ 2)⁻¹ *
            (volume.real (annulusSet (0 : R2) R (R + 2 * ε)) * max Mu 1) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ ≤ (Real.pi * R ^ 2)⁻¹ * ((Real.pi * (4 * R + 4 * r_hi) * ε) * max Mu 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvol_S2ε hMu_nn) (by positivity)
      _ = K_den * ε := by dsimp [K_den]; ring
      _ ≤ K_den * ((tol / 2) / (K_den + 1)) := mul_le_mul_of_nonneg_left hε_le_ε3 hK_nn
      _ ≤ (K_den + 1) * ((tol / 2) / (K_den + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = tol / 2 := mul_div_cancel₀ _ (by positivity)
  rw [abs_le] at hcollar_err hmean_err ⊢
  constructor <;> linarith [hsplit_eq]

end Papers.arxiv_1906_09110

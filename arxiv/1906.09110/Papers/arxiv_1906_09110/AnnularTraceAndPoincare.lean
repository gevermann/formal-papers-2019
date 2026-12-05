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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Annular Trace Inequality, Holed-Domain Geometry, and Sobolev Poincaré Bound

This module formalizes the annular `L²` trace lemma (`trace`, lines 991–995 of
`holder1906.tex`), geometric collar separation and connectedness properties of circularly
perforated domains `E : HoledDomain`, and the unconditional Sobolev `W^{1,2}` Poincaré–Wirtinger
inequality `∫_E u² ≤ C_P(E)² ∫_E ‖Du‖²` on `E.domain` for `E.poincareConstant` defined in `(1.4)`
of Cañulef-Aguilar and Henao (`arXiv:1906.09110`).

## Main declarations

* `Papers.arxiv_1906_09110.annulus_trace_l2_bound_of_contDiffOn`: classical `C¹` Lemma 5.4
  (`trace`; full Sobolev `H¹` statement is in `AnnularSobolevTrace.annulus_trace_l2_bound`).
* `Papers.arxiv_1906_09110.HoledDomain.poincareConstant_nonneg`: nonnegativity `0 ≤ C_P(E)`.
* `Papers.arxiv_1906_09110.poincare_l2_le_of_zero_mean`: unconditional Poincaré `L²` inequality
  `∫_E u² ≤ C_P(E)² ∫_E ‖Du‖²` for zero-mean `C¹` functions on `closure E.domain` (together with
  square-root exponent identities `rpow_half_sq` and `rpow_neg_half_sq`).

## Source correspondence

* Section 1 (`(1.1)`–`(1.5)`) and Section 5.3, Lemma 5.4 (`trace`, lines 991–995 of
  `holder1906.tex`)
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex InnerProductSpace MeasureTheory Metric Real Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- Closed planar annulus `\overline{B(z, r₂)} \ B(z, r₁)`. -/
abbrev closedAnnulus (z : R2) (r₁ r₂ : ℝ) : Set R2 :=
  Metric.closedBall z r₂ \ Metric.ball z r₁

/-- Unnormalized circular integral `2 π r · ⨍_{∂B(z, r)} f`. -/
abbrev circleFlux (f : R2 → ℝ) (z : R2) (r : ℝ) : ℝ :=
  circleAverage (fun w ↦ f (planeToComplex.symm w)) (planeToComplex z) r * (2 * Real.pi * r)

/-- Outer half-width collar `B(z₀, r₀) \ \overline{B(z₀, r₀ - d / 2)}`. -/
abbrev outerHalfCollar (E : HoledDomain) : Set R2 :=
  annulusSet E.z₀ (E.r₀ - E.d / 2) E.r₀

/-- `k`-th inner half-width collar `B(z_k, r_k + d / 2) \ \overline{B(z_k, r_k)}`. -/
abbrev innerHalfCollar (E : HoledDomain) (k : Fin E.n) : Set R2 :=
  annulusSet (E.z k) (E.r k) (E.r k + E.d / 2)

/-! ### General Calculus, Segment, and Polar Helpers -/

/-- `fderivWithin` agrees with `fderiv` on an open subset of the domain of differentiation. -/
theorem fderivWithin_eq_fderiv_of_open {s t : Set R2} (hs : IsOpen s) (hst : s ⊆ t)
    {u : R2 → ℝ} {x : R2} (hx : x ∈ s) : fderivWithin ℝ u t x = fderiv ℝ u x :=
  fderivWithin_of_mem_nhds (Filter.mem_of_superset (hs.mem_nhds hx) hst)

/-- `(x ^ (1 / 2)) ^ 2 = x` for `0 ≤ x`. -/
theorem rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- `(x ^ (-1 / 2)) ^ 2 = x⁻¹` for `0 < x`. -/
theorem rpow_neg_half_sq {x : ℝ} (hx : 0 < x) : (x ^ (-(1 : ℝ) / 2)) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num [Real.rpow_neg_one]

private theorem dist_add_unit_smul {x y : R2} (hxy : x ≠ y) (t : ℝ) :
    dist (x + t • ((dist x y)⁻¹ • (y - x))) x = |t| ∧
      dist (x + t • ((dist x y)⁻¹ • (y - x))) y = |dist x y - t| := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hu : ‖(dist x y)⁻¹ • (y - x)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm, dist_comm y x,
      inv_mul_cancel₀ hd.ne']
  refine ⟨by rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, hu, mul_one], ?_⟩
  have heq : x + t • ((dist x y)⁻¹ • (y - x)) - y = (t * (dist x y)⁻¹ - 1) • (y - x) := by module
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm y x,
    ← abs_of_pos hd, ← abs_mul, abs_of_pos hd, abs_sub_comm]; congr 1; field_simp [hd.ne']

/-- Measurability of `annulusSet z r₁ r₂`. -/
theorem measurableSet_annulusSet (z : R2) (r₁ r₂ : ℝ) :
    MeasurableSet (annulusSet z r₁ r₂) := by
  rw [annulusSet_def]; exact (isOpen_ball.sdiff isClosed_closedBall).measurableSet

/-- Unit radial direction `e^{i θ}` in `ℝ²`. -/
def polarUnit (θ : ℝ) : R2 := planeToComplex.symm (Complex.exp ((θ : ℂ) * I))

/-- Polar point `z + r e^{i θ}` in `ℝ²`. -/
def polarPt (z : R2) (r θ : ℝ) : R2 := z + r • polarUnit θ

private theorem planeToComplex_polarPt (z : R2) (r θ : ℝ) :
    planeToComplex (polarPt z r θ) = planeToComplex z + (r : ℂ) * Complex.exp ((θ : ℂ) * I) := by
  simp [polarPt, polarUnit, Complex.real_smul]

/-- `polarPt z r θ` equals `planeToComplex.symm (circleMap (planeToComplex z) r θ)`. -/
theorem polarPt_eq_symm_circleMap (z : R2) (r θ : ℝ) :
    polarPt z r θ = planeToComplex.symm (circleMap (planeToComplex z) r θ) := by
  apply planeToComplex.injective; simp [planeToComplex_polarPt, circleMap]

/-- `polarUnit θ` has Euclidean norm `1`. -/
theorem norm_polarUnit (θ : ℝ) : ‖polarUnit θ‖ = 1 := by
  rw [← LinearIsometryEquiv.norm_map planeToComplex, polarUnit,
    LinearIsometryEquiv.apply_symm_apply, mul_comm (θ : ℂ) I, norm_exp_I_mul_ofReal]

/-- Distance from `polarPt z r θ` to `z` equals `r` for `0 ≤ r`. -/
theorem dist_polarPt (z : R2) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    dist (polarPt z r θ) z = r := by
  rw [polarPt, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr, norm_polarUnit, mul_one]

/-- `2π`-periodicity of `polarPt` in the angle `θ`. -/
theorem polarPt_periodic (z : R2) (r θ : ℝ) :
    polarPt z r (θ + 2 * Real.pi) = polarPt z r θ := by
  apply planeToComplex.injective
  simp only [planeToComplex_polarPt, ofReal_add, ofReal_mul, ofReal_ofNat, add_mul,
    Complex.exp_add, exp_two_pi_mul_I, mul_one]

/-- Radial derivative of `s ↦ polarPt z s θ`. -/
theorem hasDerivAt_polarPt_radius (z : R2) (θ r : ℝ) :
    HasDerivAt (fun s ↦ polarPt z s θ) (polarUnit θ) r := by
  simpa [polarPt] using ((hasDerivAt_id r).smul_const (polarUnit θ)).const_add z

/-- Joint continuity of `(r, θ) ↦ polarPt z r θ`. -/
theorem continuous_polarPt (z : R2) : Continuous (fun p : ℝ × ℝ ↦ polarPt z p.1 p.2) := by
  unfold polarPt polarUnit; fun_prop

/-- `polarPt z r θ` belongs to `closedAnnulus z ρ₁ ρ₂` when `r ∈ [ρ₁, ρ₂]`. -/
theorem polarPt_mem_closedAnnulus {z : R2} {ρ₁ ρ₂ r : ℝ} (hr₁ : 0 ≤ ρ₁)
    (hr : r ∈ Icc ρ₁ ρ₂) (θ : ℝ) : polarPt z r θ ∈ closedAnnulus z ρ₁ ρ₂ := by
  simp only [closedAnnulus, mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt,
    dist_polarPt z (hr₁.trans hr.1)]
  exact ⟨hr.2, hr.1⟩

/-- `polarPt z r θ` belongs to `annulusSet z ρ₁ ρ₂` when `r ∈ (ρ₁, ρ₂)`. -/
theorem polarPt_mem_annulusSet {z : R2} {ρ₁ ρ₂ r : ℝ} (hρ₁ : 0 ≤ ρ₁)
    (hr : r ∈ Ioo ρ₁ ρ₂) (θ : ℝ) : polarPt z r θ ∈ annulusSet z ρ₁ ρ₂ := by
  rw [mem_annulusSet_iff, dist_polarPt z (hρ₁.trans hr.1.le)]; exact hr

/-- Polar-integral representation of `circleFlux`. -/
theorem circleFlux_eq_polar (f : R2 → ℝ) (z : R2) (r : ℝ) :
    circleFlux f z r = ∫ θ in (0 : ℝ)..(2 * Real.pi), r * f (polarPt z r θ) := by
  dsimp only [circleFlux]; rw [Real.circleAverage_def, smul_eq_mul,
    intervalIntegral.integral_congr fun θ _ ↦ by rw [← polarPt_eq_symm_circleMap]]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  calc (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), f (polarPt z r θ)) * (2 * Real.pi * r)
      = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) *
          (r * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (polarPt z r θ)) := by ring
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), r * f (polarPt z r θ) := by
        rw [inv_mul_cancel₀ hpi, one_mul, ← intervalIntegral.integral_const_mul]

private theorem norm_polarCoord_symm_of_pos {p : ℝ × ℝ} (hp : 0 < p.1) :
    ‖Complex.polarCoord.symm p‖ = p.1 := by
  have heq : Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I) := by
    apply Complex.ext <;> simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le, mul_comm (p.2 : ℂ) I,
    norm_exp_I_mul_ofReal, mul_one]

/-- `UniqueDiffOn` for `closedAnnulus z ρ₁ ρ₂` (`0 < ρ₁ < ρ₂`). -/
theorem uniqueDiffOn_closedAnnulus {z : R2} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) :
    UniqueDiffOn ℝ (closedAnnulus z ρ₁ ρ₂) := by
  intro x hx; simp only [closedAnnulus, mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
    not_lt] at hx
  let r₀ := dist x z; have hr₀_pos : 0 < r₀ := hρ₁.trans_le hx.2; let u : R2 := r₀⁻¹ • (x - z)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le),
      ← dist_eq_norm, inv_mul_cancel₀ hr₀_pos.ne']
  have hx_eq : x = z + r₀ • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul, add_sub_cancel]
  let δ := (ρ₂ - ρ₁) / 2; have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hρ)
  let c := z + ((ρ₁ + ρ₂) / 2) • u
  have hB_sub : Metric.ball c δ ⊆ closedAnnulus z ρ₁ ρ₂ := by
    intro y hy; rw [Metric.mem_ball] at hy; have hcz : dist c z = (ρ₁ + ρ₂) / 2 := by
      dsimp only [c]; rw [dist_self_add_left, norm_smul,
        Real.norm_of_nonneg (by linarith : 0 ≤ (ρ₁ + ρ₂) / 2), hu_norm, mul_one]
    simp only [closedAnnulus, mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt]
    exact ⟨by have := dist_triangle y c z; dsimp only [δ] at hy; linarith,
      by have h1 := dist_triangle c y z; rw [dist_comm c y] at h1; dsimp only [δ] at hy; linarith⟩
  have hx_cl : x ∈ closure (Metric.ball c δ) := by
    rw [closure_ball c hδ_pos.ne', Metric.mem_closedBall, hx_eq]; dsimp only [c, δ]
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
      abs_le]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact (uniqueDiffWithinAt_convex (convex_ball c δ)
    ⟨c, by rw [isOpen_ball.interior_eq]; exact Metric.mem_ball_self hδ_pos⟩ hx_cl).mono hB_sub

/-- Polar-coordinate integration formula on `annulusSet z ρ₁ ρ₂`. -/
theorem integral_annulusSet_eq_polar {z : R2} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂)
    {H : R2 → ℝ} (hH : ContinuousOn H (closedAnnulus z ρ₁ ρ₂)) :
    ∫ x in annulusSet z ρ₁ ρ₂, H x =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in ρ₁..ρ₂, r * H (polarPt z r θ) := by
  classical
  let S₀ : Set ℂ := {w : ℂ | ρ₁ < ‖w‖ ∧ ‖w‖ < ρ₂}
  have hS₀_meas : MeasurableSet S₀ := (isOpen_lt continuous_const
    continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have htrans : ∫ x in annulusSet z ρ₁ ρ₂, H x = ∫ y in annulusSet 0 ρ₁ ρ₂, H (z + y) := by
    rw [← integral_indicator (measurableSet_annulusSet z ρ₁ ρ₂),
      ← integral_indicator (measurableSet_annulusSet 0 ρ₁ ρ₂), ← integral_add_left_eq_self _ z]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ annulusSet 0 ρ₁ ρ₂
    · simp [hy, show z + y ∈ annulusSet z ρ₁ ρ₂ by simpa [mem_annulusSet_iff] using hy]
    · simp [hy, show z + y ∉ annulusSet z ρ₁ ρ₂ by simpa [mem_annulusSet_iff] using hy]
  have hisom : ∫ y in annulusSet 0 ρ₁ ρ₂, H (z + y) = ∫ w in S₀, H (z + planeToComplex.symm w) := by
    rw [← planeToComplex.symm.measurePreserving.setIntegral_preimage_emb
      planeToComplex.symm.toHomeomorph.measurableEmbedding (fun y ↦ H (z + y)) (annulusSet 0 ρ₁ ρ₂)]
    have hpre : planeToComplex.symm ⁻¹' annulusSet 0 ρ₁ ρ₂ = S₀ := by
      ext w; simp [S₀, mem_annulusSet_iff]
    rw [hpre]
  have hpol : ∫ w in S₀, H (z + planeToComplex.symm w) =
      ∫ p in Ioo ρ₁ ρ₂ ×ˢ Ioo (-Real.pi) Real.pi, p.1 * H (polarPt z p.1 p.2) := by
    rw [← integral_indicator hS₀_meas, ← Complex.integral_comp_polarCoord_symm]
    have hrect : Ioo ρ₁ ρ₂ ×ˢ Ioo (-Real.pi) Real.pi =
        Complex.polarCoord.target ∩ Complex.polarCoord.symm ⁻¹' S₀ := by
      ext ⟨r, θ⟩; rw [Complex.polarCoord_target]
      simp only [mem_prod, mem_Ioo, mem_Ioi, mem_inter_iff, mem_preimage, mem_ofPred_eq, S₀]
      exact ⟨fun ⟨⟨hr1, hr2⟩, hθ⟩ ↦ ⟨⟨hρ₁.trans hr1, hθ⟩, by
          rw [norm_polarCoord_symm_of_pos (hρ₁.trans hr1)]; exact ⟨hr1, hr2⟩⟩,
        fun ⟨⟨hr0, hθ⟩, hr1, hr2⟩ ↦ by
          rw [norm_polarCoord_symm_of_pos hr0] at hr1 hr2; exact ⟨⟨hr1, hr2⟩, hθ⟩⟩
    have hcont_symm : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
      have heq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
          fun p ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I) :=
        funext Complex.polarCoord_symm_apply
      rw [heq]; fun_prop
    have hpull : (fun p : ℝ × ℝ ↦
        p.1 • S₀.indicator (fun w ↦ H (z + planeToComplex.symm w)) (Complex.polarCoord.symm p)) =
        (Complex.polarCoord.symm ⁻¹' S₀).indicator
          (fun p ↦ p.1 * H (z + planeToComplex.symm (Complex.polarCoord.symm p))) := by
      ext p; by_cases hp : Complex.polarCoord.symm p ∈ S₀
      · rw [Set.indicator_of_mem hp,
          Set.indicator_of_mem (show p ∈ Complex.polarCoord.symm ⁻¹' S₀ from hp), smul_eq_mul]
      · rw [Set.indicator_of_notMem hp,
          Set.indicator_of_notMem (show p ∉ Complex.polarCoord.symm ⁻¹' S₀ from hp), smul_zero]
    have hpre_meas := hcont_symm.measurable hS₀_meas
    rw [hpull, setIntegral_indicator hpre_meas, hrect]
    refine setIntegral_congr_fun ((measurableSet_Ioi.prod measurableSet_Ioo).inter hpre_meas)
      fun p _ ↦ ?_
    congr 2; apply planeToComplex.injective
    rw [map_add, planeToComplex_polarPt, Complex.polarCoord_symm_apply, ← exp_ofReal_mul_I]; simp
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * H (polarPt z p.1 p.2))
      (Ioo ρ₁ ρ₂ ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    ((continuous_fst.continuousOn.mul (hH.comp (continuous_polarPt z).continuousOn
      fun ⟨r, θ⟩ ⟨hr, _⟩ ↦ polarPt_mem_closedAnnulus hρ₁.le hr θ)).integrableOn_compact
      (μ := volume.prod volume)
      ((isCompact_Icc (a := ρ₁) (b := ρ₂)).prod
        (isCompact_Icc (a := -Real.pi) (b := Real.pi)))).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hfubini : ∫ p in Ioo ρ₁ ρ₂ ×ˢ Ioo (-Real.pi) Real.pi, p.1 * H (polarPt z p.1 p.2) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in ρ₁..ρ₂, r * H (polarPt z r θ) := by
    have hint_prod' : Integrable (fun p : ℝ × ℝ ↦ p.1 * H (polarPt z p.1 p.2))
        ((volume.restrict (Ioo ρ₁ ρ₂)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod, integral_integral_swap hint_prod']
    have h1 : (∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioo ρ₁ ρ₂, r * H (polarPt z r θ)) =
        ∫ θ in (-Real.pi)..Real.pi, ∫ r in ρ₁..ρ₂, r * H (polarPt z r θ) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      rw [intervalIntegral.integral_of_le hρ.le, integral_Ioc_eq_integral_Ioo]
    rw [h1]
    have hper : Function.Periodic (fun θ ↦ ∫ r in ρ₁..ρ₂, r * H (polarPt z r θ)) (2 * Real.pi) :=
      fun θ ↦ intervalIntegral.integral_congr fun r _ ↦ by rw [polarPt_periodic]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  rw [htrans, hisom, hpol, hfubini]

private theorem integrableOn_annulus_sq_and_fderiv {z : R2} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ : ρ₁ < ρ₂) {φ : R2 → ℝ} (hφ : ContDiffOn ℝ 1 φ (closedAnnulus z ρ₁ ρ₂)) :
    IntegrableOn (fun x ↦ φ x ^ 2) (annulusSet z ρ₁ ρ₂) ∧
      IntegrableOn (fun x ↦ ‖fderiv ℝ φ x‖ ^ 2) (annulusSet z ρ₁ ρ₂) := by
  have hsub : annulusSet z ρ₁ ρ₂ ⊆ closedAnnulus z ρ₁ ρ₂ := by
    rw [annulusSet_def, closedAnnulus]
    exact sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
  have hcomp : IsCompact (closedAnnulus z ρ₁ ρ₂) :=
    (isCompact_closedBall (x := z) (r := ρ₂)).diff isOpen_ball
  have ha_open : IsOpen (annulusSet z ρ₁ ρ₂) := by
    rw [annulusSet_def]; exact isOpen_ball.sdiff isClosed_closedBall
  refine ⟨((hφ.continuousOn.pow 2).integrableOn_compact hcomp).mono_set hsub, ?_⟩
  exact (((hφ.continuousOn_fderivWithin (uniqueDiffOn_closedAnnulus hρ₁ hρ) le_rfl).norm.pow
    2).integrableOn_compact hcomp).mono_set hsub |>.congr_fun
    (fun _ hx ↦ by
      dsimp only [Pi.pow_apply]
      rw [fderivWithin_eq_fderiv_of_open ha_open hsub hx])
    (measurableSet_annulusSet z ρ₁ ρ₂)

/-! ### Section 5.3, Lemma 5.4 (`trace`): Annular Trace Inequality -/

private theorem radial_trace_sq_endpoint {ρ₁ ρ₂ ρ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂)
    (hcase : ρ = ρ₁ ∨ (ρ = ρ₂ ∧ ρ₂ ≤ 2 * ρ₁)) {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc ρ₁ ρ₂))
    (hf_deriv : ∀ r ∈ Ioo ρ₁ ρ₂, HasDerivAt f (f' r) r) (hf'_cont : ContinuousOn f' (Icc ρ₁ ρ₂)) :
    ρ * f ρ ^ 2 ≤ (4 / (ρ₂ - ρ₁)) * (∫ r in ρ₁..ρ₂, r * f r ^ 2) +
      2 * (ρ₂ - ρ₁) * (∫ r in ρ₁..ρ₂, r * f' r ^ 2) := by
  classical
  have hδ : 0 < ρ₂ - ρ₁ := sub_pos.mpr hρ; let sgn : ℝ := if ρ = ρ₁ then -1 else 1
  let w : ℝ → ℝ := fun r ↦ if ρ = ρ₁ then (ρ₂ - r) / (ρ₂ - ρ₁) else (r - ρ₁) / (ρ₂ - ρ₁)
  let g : ℝ → ℝ := fun r ↦ w r * f r ^ 2
  let g' : ℝ → ℝ := fun r ↦ (sgn / (ρ₂ - ρ₁)) * f r ^ 2 + w r * (2 * f r * f' r)
  have hg_cont : ContinuousOn g (Icc ρ₁ ρ₂) := by dsimp only [g, w]; split_ifs <;> fun_prop
  have hg_deriv : ∀ r ∈ Ioo ρ₁ ρ₂, HasDerivAt g (g' r) r := fun r hr ↦ by
    have hfsq : HasDerivAt (fun s ↦ f s ^ 2) (2 * f r * f' r) r := by
      convert (hf_deriv r hr).pow 2 using 1; norm_num
    have hw : HasDerivAt w (sgn / (ρ₂ - ρ₁)) r := by
      dsimp only [w, sgn]; split_ifs
      · simpa using ((hasDerivAt_id r).const_sub ρ₂).div_const (ρ₂ - ρ₁)
      · simpa using ((hasDerivAt_id r).sub_const ρ₁).div_const (ρ₂ - ρ₁)
    convert hw.mul hfsq using 1
  have hg'_int : IntervalIntegrable g' volume ρ₁ ρ₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hρ.le]; dsimp only [g', w]; split_ifs <;> fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ.le hg_cont hg_deriv hg'_int
  have hfg : f ρ ^ 2 = ∫ r in ρ₁..ρ₂, (sgn * g' r) := by
    rw [intervalIntegral.integral_const_mul, hftc]; dsimp only [g, w, sgn]
    rcases hcase with rfl | ⟨rfl, _⟩ <;> simp [hρ.ne', div_self hδ.ne']
  have hpt : ∀ r ∈ Icc ρ₁ ρ₂,
      ρ * (sgn * g' r) ≤ (4 / (ρ₂ - ρ₁)) * (r * f r ^ 2) + 2 * (ρ₂ - ρ₁) * (r * f' r ^ 2) := by
    intro r hr; have hw_nn : 0 ≤ w r := by
      dsimp only [w]; split_ifs <;> exact div_nonneg (by linarith [hr.1, hr.2]) hδ.le
    have hw_le1 : w r ≤ 1 := by
      dsimp only [w]; split_ifs <;> exact (div_le_one hδ).mpr (by linarith [hr.1, hr.2])
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hyoung : sgn * (2 * f r * f' r) ≤ (1 / (ρ₂ - ρ₁)) * f r ^ 2 + (ρ₂ - ρ₁) * f' r ^ 2 := by
      have hmul := mul_nonneg hδ.le (sq_nonneg ((ρ₂ - ρ₁)⁻¹ * f r - sgn * f' r))
      have hexp : (ρ₂ - ρ₁) * ((ρ₂ - ρ₁)⁻¹ * f r - sgn * f' r) ^ 2 =
          (1 / (ρ₂ - ρ₁)) * f r ^ 2 + (ρ₂ - ρ₁) * (sgn ^ 2 * f' r ^ 2) -
            sgn * (2 * f r * f' r) := by field_simp [hδ.ne']; ring
      rw [hsgn_sq, one_mul] at hexp; linarith
    have hneg_le : sgn * g' r ≤ (2 / (ρ₂ - ρ₁)) * f r ^ 2 + (ρ₂ - ρ₁) * f' r ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hyoung hw_nn
      have h2 := mul_le_mul_of_nonneg_right hw_le1
        (by positivity : 0 ≤ (1 / (ρ₂ - ρ₁)) * f r ^ 2 + (ρ₂ - ρ₁) * f' r ^ 2)
      rw [one_mul] at h2
      calc sgn * g' r = (1 / (ρ₂ - ρ₁)) * f r ^ 2 + w r * (sgn * (2 * f r * f' r)) := by
            dsimp only [g']; rw [← hsgn_sq]; ring
        _ ≤ (1 / (ρ₂ - ρ₁)) * f r ^ 2 +
              ((1 / (ρ₂ - ρ₁)) * f r ^ 2 + (ρ₂ - ρ₁) * f' r ^ 2) := by linarith
        _ = (2 / (ρ₂ - ρ₁)) * f r ^ 2 + (ρ₂ - ρ₁) * f' r ^ 2 := by ring
    have hρ_le_2r : ρ ≤ 2 * r := by
      rcases hcase with rfl | ⟨rfl, hnarrow⟩
      · linarith [hρ₁, hr.1]
      · exact hnarrow.trans (by linarith [hr.1])
    have hρ_nn : 0 ≤ ρ := by rcases hcase with rfl | ⟨rfl, _⟩ <;> linarith [hρ₁, hρ]
    calc ρ * (sgn * g' r) ≤ ρ * ((2 / (ρ₂ - ρ₁)) * f r ^ 2 + (ρ₂ - ρ₁) * f' r ^ 2) :=
          mul_le_mul_of_nonneg_left hneg_le hρ_nn
      _ ≤ (2 * r) * ((2 / (ρ₂ - ρ₁)) * f r ^ 2 + (ρ₂ - ρ₁) * f' r ^ 2) :=
          mul_le_mul_of_nonneg_right hρ_le_2r (by positivity)
      _ = (4 / (ρ₂ - ρ₁)) * (r * f r ^ 2) + 2 * (ρ₂ - ρ₁) * (r * f' r ^ 2) := by ring
  have hint1 : IntervalIntegrable (fun r ↦ r * f r ^ 2) volume ρ₁ ρ₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hρ.le]; exact continuous_id.continuousOn.mul (hf_cont.pow 2)
  have hint2 : IntervalIntegrable (fun r ↦ r * f' r ^ 2) volume ρ₁ ρ₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hρ.le]; exact continuous_id.continuousOn.mul (hf'_cont.pow 2)
  calc ρ * f ρ ^ 2
      = ∫ r in ρ₁..ρ₂, ρ * (sgn * g' r) := by rw [hfg, ← intervalIntegral.integral_const_mul]
    _ ≤ ∫ r in ρ₁..ρ₂, ((4 / (ρ₂ - ρ₁)) * (r * f r ^ 2) + 2 * (ρ₂ - ρ₁) * (r * f' r ^ 2)) :=
        intervalIntegral.integral_mono_on hρ.le ((hg'_int.const_mul sgn).const_mul ρ)
          ((hint1.const_mul _).add (hint2.const_mul _)) hpt
    _ = (4 / (ρ₂ - ρ₁)) * (∫ r in ρ₁..ρ₂, r * f r ^ 2) +
          2 * (ρ₂ - ρ₁) * (∫ r in ρ₁..ρ₂, r * f' r ^ 2) := by
        rw [intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem annulus_trace_l2_bound_aux {z : R2} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂)
    {φ : R2 → ℝ} (hφ : ContDiffOn ℝ 1 φ (closedAnnulus z ρ₁ ρ₂))
    {ρ : ℝ} (hcase : ρ = ρ₁ ∨ (ρ = ρ₂ ∧ ρ₂ ≤ 2 * ρ₁)) :
    circleFlux (fun y ↦ φ y ^ 2) z ρ ≤ (4 / (ρ₂ - ρ₁)) * (∫ x in annulusSet z ρ₁ ρ₂, φ x ^ 2) +
        2 * (ρ₂ - ρ₁) * (∫ x in annulusSet z ρ₁ ρ₂, ‖fderiv ℝ φ x‖ ^ 2) := by
  let S : Set R2 := closedAnnulus z ρ₁ ρ₂; have hφ_cont := hφ.continuousOn
  have hDfW_cont := hφ.continuousOn_fderivWithin (uniqueDiffOn_closedAnnulus hρ₁ hρ) le_rfl
  have ha_open : IsOpen (annulusSet z ρ₁ ρ₂) := by
    rw [annulusSet_def]; exact isOpen_ball.sdiff isClosed_closedBall
  have hsub : annulusSet z ρ₁ ρ₂ ⊆ S := by
    rw [annulusSet_def]; exact sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
  have hfderiv_eq : EqOn (fderivWithin ℝ φ S) (fderiv ℝ φ) (annulusSet z ρ₁ ρ₂) := fun _ hx ↦
    fderivWithin_eq_fderiv_of_open ha_open hsub hx
  have hφ_diff : ∀ x ∈ annulusSet z ρ₁ ρ₂, HasFDerivAt φ (fderiv ℝ φ x) x := fun x hx ↦
    (((hφ.mono hsub).differentiableOn one_ne_zero x hx).differentiableAt
      (ha_open.mem_nhds hx)).hasFDerivAt
  let I₁ : ℝ → ℝ := fun θ ↦ ∫ r in ρ₁..ρ₂, r * φ (polarPt z r θ) ^ 2
  let I₂ : ℝ → ℝ := fun θ ↦ ∫ r in ρ₁..ρ₂, r * ‖fderivWithin ℝ φ S (polarPt z r θ)‖ ^ 2
  have hθ_bound : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ρ * φ (polarPt z ρ θ) ^ 2 ≤ (4 / (ρ₂ - ρ₁)) * I₁ θ + 2 * (ρ₂ - ρ₁) * I₂ θ := by
    intro θ _; let f : ℝ → ℝ := fun r ↦ φ (polarPt z r θ)
    let f' : ℝ → ℝ := fun r ↦ fderivWithin ℝ φ S (polarPt z r θ) (polarUnit θ)
    have hray : Continuous (fun r : ℝ ↦ polarPt z r θ) := by unfold polarPt; fun_prop
    have hf_cont : ContinuousOn f (Icc ρ₁ ρ₂) :=
      hφ_cont.comp hray.continuousOn (fun r hr ↦ polarPt_mem_closedAnnulus hρ₁.le hr θ)
    have hf_deriv : ∀ r ∈ Ioo ρ₁ ρ₂, HasDerivAt f (f' r) r := fun r hr ↦ by
      have hmem := polarPt_mem_annulusSet (z := z) hρ₁.le hr θ
      have hfw : f' r = fderiv ℝ φ (polarPt z r θ) (polarUnit θ) := by
        dsimp only [f']; rw [hfderiv_eq hmem]
      rw [hfw]; exact (hφ_diff _ hmem).comp_hasDerivAt r (hasDerivAt_polarPt_radius z θ r)
    have hf'_cont : ContinuousOn f' (Icc ρ₁ ρ₂) := (hDfW_cont.comp hray.continuousOn
        (fun r hr ↦ polarPt_mem_closedAnnulus hρ₁.le hr θ)).clm_apply continuousOn_const
    have hgrad_le : (∫ r in ρ₁..ρ₂, r * f' r ^ 2) ≤ I₂ θ := by
      refine intervalIntegral.integral_mono_on hρ.le (ContinuousOn.intervalIntegrable
          (by rw [uIcc_of_le hρ.le]; exact continuous_id.continuousOn.mul (hf'_cont.pow 2)))
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hρ.le]
          exact continuous_id.continuousOn.mul ((hDfW_cont.comp hray.continuousOn
            (fun r hr ↦ polarPt_mem_closedAnnulus hρ₁.le hr θ)).norm.pow 2))) fun r hr ↦ ?_
      have hnorm : |f' r| ≤ ‖fderivWithin ℝ φ S (polarPt z r θ)‖ := Real.norm_eq_abs _ ▸
        (ContinuousLinearMap.le_opNorm _ _).trans (by rw [norm_polarUnit, mul_one])
      exact mul_le_mul_of_nonneg_left
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2) (hρ₁.le.trans hr.1)
    exact (radial_trace_sq_endpoint hρ₁ hρ hcase hf_cont hf_deriv hf'_cont).trans (by gcongr)
  have hL_cont : Continuous (fun θ ↦ ρ * φ (polarPt z ρ θ) ^ 2) := by
    have hρ_mem : ρ ∈ Icc ρ₁ ρ₂ := by
      rcases hcase with rfl | ⟨rfl, _⟩
      · exact left_mem_Icc.mpr hρ.le
      · exact right_mem_Icc.mpr hρ.le
    exact continuous_const.mul ((hφ_cont.comp_continuous
      (by unfold polarPt polarUnit; fun_prop : Continuous fun θ : ℝ ↦ polarPt z ρ θ)
      (fun θ ↦ polarPt_mem_closedAnnulus hρ₁.le hρ_mem θ)).pow 2)
  have hG_cont : ∀ (G' : R2 → ℝ), (∀ x ∈ S, 0 ≤ G' x) → ContinuousOn G' S →
      Continuous (fun θ ↦ ∫ r in ρ₁..ρ₂, r * G' (polarPt z r θ)) := by
    intro G' hG'0 hG'c
    obtain ⟨B₀, hB₀⟩ := (((isCompact_closedBall (x := z) (r := ρ₂)).diff
      isOpen_ball).image_of_continuousOn hG'c).bddAbove
    let B := ρ₂ * max B₀ 0
    rw [show (fun θ ↦ ∫ r in ρ₁..ρ₂, r * G' (polarPt z r θ)) =
      fun θ ↦ ∫ r in Ioc ρ₁ ρ₂, r * G' (polarPt z r θ) from
      funext fun _ ↦ intervalIntegral.integral_of_le hρ.le]
    refine continuous_of_dominated (bound := fun _ ↦ B)
      (fun θ ↦ (continuous_id.continuousOn.mul (hG'c.comp
        (by unfold polarPt; fun_prop : Continuous fun r : ℝ ↦ polarPt z r θ).continuousOn
        fun r hr ↦
          polarPt_mem_closedAnnulus hρ₁.le (Ioc_subset_Icc_self hr) θ)).aestronglyMeasurable
        measurableSet_Ioc)
      (fun θ ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
      (integrable_const B)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ continuous_const.mul
        (hG'c.comp_continuous
          (by unfold polarPt polarUnit; fun_prop : Continuous fun θ : ℝ ↦ polarPt z r θ)
          fun θ ↦ polarPt_mem_closedAnnulus hρ₁.le (Ioc_subset_Icc_self hr) θ))
    have hmem := polarPt_mem_closedAnnulus (z := z) hρ₁.le (Ioc_subset_Icc_self hr) θ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ₁.le.trans hr.1.le) (hG'0 _ hmem))]
    exact mul_le_mul hr.2 ((hB₀ (mem_image_of_mem G' hmem)).trans (le_max_left _ _))
      (hG'0 _ hmem) (hρ₁.trans hρ).le
  have hI₁_cont := hG_cont _ (fun _ _ ↦ sq_nonneg _) (hφ_cont.pow 2)
  have hI₂_cont := hG_cont _ (fun _ _ ↦ sq_nonneg _) (hDfW_cont.norm.pow 2)
  have hθ_int := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (hL_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (((hI₁_cont.const_mul (4 / (ρ₂ - ρ₁))).add
      (hI₂_cont.const_mul (2 * (ρ₂ - ρ₁)))).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    hθ_bound
  simp only [Pi.add_apply] at hθ_int
  rw [intervalIntegral.integral_add
      ((hI₁_cont.const_mul _).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      ((hI₂_cont.const_mul _).intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hθ_int
  have harea2 : ∫ x in annulusSet z ρ₁ ρ₂, ‖fderiv ℝ φ x‖ ^ 2 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), I₂ θ :=
    (setIntegral_congr_fun (measurableSet_annulusSet z ρ₁ ρ₂)
      (fun x hx ↦ congrArg (fun L ↦ ‖L‖ ^ 2) (hfderiv_eq hx).symm)).trans
      (integral_annulusSet_eq_polar hρ₁ hρ (hDfW_cont.norm.pow 2))
  have hφ2_cont : ContinuousOn (fun x ↦ φ x ^ 2) (closedAnnulus z ρ₁ ρ₂) := hφ_cont.pow 2
  rwa [circleFlux_eq_polar (fun y ↦ φ y ^ 2),
    integral_annulusSet_eq_polar hρ₁ hρ hφ2_cont, harea2, intervalIntegral.integral_const_mul]

/-- Classical `C¹` specialization of **Lemma 5.4 (`trace`, lines 991–995 of `holder1906.tex`)**:
for `φ ∈ C¹` on the closed annulus `\overline{B(z, ρ₂)} \ B(z, ρ₁)` (`0 < ρ₁ < ρ₂`), the `L²`
integral of `φ` on either boundary circle `∂B(z, ρ)` (`ρ ∈ {ρ₁, ρ₂}`) is bounded by
`8 / (ρ₂ - ρ₁)` times its annular `L²` norm squared plus `4 (ρ₂ - ρ₁)` times the annular `L²` norm
squared of `Dφ`. See `Papers.arxiv_1906_09110.annulus_trace_l2_bound` in
`AnnularSobolevTrace.lean` for the full Sobolev `H¹` statement. -/
theorem annulus_trace_l2_bound_of_contDiffOn {z : R2} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) {φ : R2 → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Metric.closedBall z ρ₂ \ Metric.ball z ρ₁))
    {ρ : ℝ} (hρ_mem : ρ ∈ ({ρ₁, ρ₂} : Set ℝ)) :
    circleAverage (fun w ↦ φ (planeToComplex.symm w) ^ 2) (planeToComplex z) ρ *
        (2 * Real.pi * ρ) ≤
      (8 / (ρ₂ - ρ₁)) * (∫ x in annulusSet z ρ₁ ρ₂, φ x ^ 2) +
        4 * (ρ₂ - ρ₁) * (∫ x in annulusSet z ρ₁ ρ₂, ‖fderiv ℝ φ x‖ ^ 2) := by
  classical
  have hδ : 0 < ρ₂ - ρ₁ := sub_pos.mpr hρ
  have hdouble : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ →
      (4 / (r₂ - r₁)) * (∫ x in annulusSet z r₁ r₂, φ x ^ 2) +
        2 * (r₂ - r₁) * (∫ x in annulusSet z r₁ r₂, ‖fderiv ℝ φ x‖ ^ 2) ≤
      (8 / (r₂ - r₁)) * (∫ x in annulusSet z r₁ r₂, φ x ^ 2) +
        4 * (r₂ - r₁) * (∫ x in annulusSet z r₁ r₂, ‖fderiv ℝ φ x‖ ^ 2) := by
    intro r₁ r₂ _ hr12; have hd : 0 < r₂ - r₁ := sub_pos.mpr hr12
    have hn1 : 0 ≤ ∫ x in annulusSet z r₁ r₂, φ x ^ 2 :=
      setIntegral_nonneg (measurableSet_annulusSet z r₁ r₂) fun x _ ↦ sq_nonneg (φ x)
    have hn2 : 0 ≤ ∫ x in annulusSet z r₁ r₂, ‖fderiv ℝ φ x‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_annulusSet z r₁ r₂) fun x _ ↦ sq_nonneg ‖fderiv ℝ φ x‖
    have hc1 : 4 / (r₂ - r₁) ≤ 8 / (r₂ - r₁) := by gcongr; norm_num
    have hc2 : 2 * (r₂ - r₁) ≤ 4 * (r₂ - r₁) := by linarith
    exact add_le_add (mul_le_mul_of_nonneg_right hc1 hn1) (mul_le_mul_of_nonneg_right hc2 hn2)
  simp only [mem_insert_iff, mem_singleton_iff] at hρ_mem; rcases hρ_mem with hρ_eq | hρ_eq
  · exact (annulus_trace_l2_bound_aux hρ₁ hρ hφ (Or.inl hρ_eq)).trans (hdouble hρ₁ hρ)
  · by_cases hnarrow : ρ₂ ≤ 2 * ρ₁
    · exact (annulus_trace_l2_bound_aux hρ₁ hρ hφ (Or.inr ⟨hρ_eq, hnarrow⟩)).trans (hdouble hρ₁ hρ)
    · push Not at hnarrow; let ρ₁' : ℝ := ρ₂ / 2
      have hρ₁_lt : ρ₁ < ρ₁' := by dsimp only [ρ₁']; linarith
      obtain ⟨hint1, hint2⟩ := integrableOn_annulus_sq_and_fderiv hρ₁ hρ hφ
      have hsub_open : annulusSet z ρ₁' ρ₂ ⊆ annulusSet z ρ₁ ρ₂ := by
        rw [annulusSet_def, annulusSet_def]
        exact sdiff_subset_sdiff_right (closedBall_subset_closedBall hρ₁_lt.le)
      have hmono1 := setIntegral_mono_set hint1 (ae_of_all _ fun _ ↦ sq_nonneg _)
        hsub_open.eventuallySubset
      have hmono2 := setIntegral_mono_set hint2 (ae_of_all _ fun _ ↦ sq_nonneg _)
        hsub_open.eventuallySubset
      have haux := annulus_trace_l2_bound_aux (by dsimp only [ρ₁']; linarith)
        (by dsimp only [ρ₁']; linarith)
        (hφ.mono (sdiff_subset_sdiff_right (ball_subset_ball hρ₁_lt.le)))
        (Or.inr ⟨hρ_eq, by dsimp only [ρ₁']; linarith⟩)
      have hδ' : ρ₂ - ρ₁' = ρ₂ / 2 := by dsimp only [ρ₁']; ring
      have hc1 : 4 / (ρ₂ - ρ₁') ≤ 8 / (ρ₂ - ρ₁) := by
        rw [hδ', div_div_eq_mul_div, show (4 : ℝ) * 2 = 8 by norm_num]
        exact div_le_div_of_nonneg_left (by norm_num) hδ (by linarith)
      have hc2 : 2 * (ρ₂ - ρ₁') ≤ 4 * (ρ₂ - ρ₁) := by rw [hδ']; linarith
      have hn1 : 0 ≤ ∫ x in annulusSet z ρ₁' ρ₂, φ x ^ 2 :=
        setIntegral_nonneg (measurableSet_annulusSet z ρ₁' ρ₂) fun x _ ↦ sq_nonneg (φ x)
      have hn2 : 0 ≤ ∫ x in annulusSet z ρ₁' ρ₂, ‖fderiv ℝ φ x‖ ^ 2 :=
        setIntegral_nonneg (measurableSet_annulusSet z ρ₁' ρ₂) fun x _ ↦ sq_nonneg ‖fderiv ℝ φ x‖
      exact haux.trans (by gcongr)

/-! ### Geometric Separation and Collar Lemmas on `HoledDomain` -/

/-- Measurability of `E.domain`. -/
theorem measurableSet_holedDomain (E : HoledDomain) : MeasurableSet E.domain :=
  E.isOpen_domain.measurableSet

/-- `E.domain` is contained in the outer ball `B(z₀, r₀)`. -/
theorem holedDomain_domain_subset_ball (E : HoledDomain) :
    E.domain ⊆ Metric.ball E.z₀ E.r₀ := by
  rw [E.domain_def]; exact sdiff_subset

/-- Compactness of `closure E.domain`. -/
theorem isCompact_closure_holedDomain (E : HoledDomain) : IsCompact (closure E.domain) :=
  (isCompact_closedBall (x := E.z₀) (r := E.r₀)).of_isClosed_subset isClosed_closure
    (closure_minimal ((holedDomain_domain_subset_ball E).trans ball_subset_closedBall)
      isClosed_closedBall)

/-- Center-distance inequality `dist (z_k, z₀) + r_k + d ≤ r₀` for every hole `k`. -/
theorem holedDomain_center_dist_le (E : HoledDomain) (k : Fin E.n) :
    dist (E.z k) E.z₀ + E.r k + E.d ≤ E.r₀ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hrk : 0 < E.r k + E.d := by linarith [E.hd_pos, E.hr_ge k]
  let t := E.r k + E.d - min ((E.r k + E.d) / 2) (ε / 2)
  have ht_pos : 0 < t := by dsimp only [t]; linarith [min_le_left ((E.r k + E.d) / 2) (ε / 2)]
  have ht_lt : t < E.r k + E.d := by
    dsimp only [t]; linarith [lt_min (half_pos hrk) (half_pos hε)]
  by_cases hzk : E.z k = E.z₀
  · have hy := E.hball_subset k (Metric.mem_ball.mpr (by
      rw [dist_self_add_left, norm_smul t (polarUnit 0), Real.norm_of_nonneg ht_pos.le,
        norm_polarUnit, mul_one]; exact ht_lt))
    rw [Metric.mem_ball, hzk, dist_self_add_left, norm_smul t (polarUnit 0),
      Real.norm_of_nonneg ht_pos.le, norm_polarUnit, mul_one] at hy
    rw [hzk, dist_self]; dsimp only [t] at hy; linarith [min_le_right ((E.r k + E.d) / 2) (ε / 2)]
  · obtain ⟨h1, h2⟩ := dist_add_unit_smul hzk (-t)
    rw [abs_neg, abs_of_pos ht_pos] at h1
    rw [sub_neg_eq_add, abs_of_nonneg (by positivity)] at h2
    have hy := E.hball_subset k (Metric.mem_ball.mpr (h1.trans_lt ht_lt))
    rw [Metric.mem_ball, h2] at hy
    dsimp only [t] at hy; linarith [min_le_right ((E.r k + E.d) / 2) (ε / 2)]

/-- Center separation `r_i + r_j + 2 d ≤ dist (z_i, z_j)` between distinct holes `i ≠ j`. -/
theorem holedDomain_holes_sep_centers (E : HoledDomain) {i j : Fin E.n} (hij : i ≠ j) :
    E.r i + E.r j + 2 * E.d ≤ dist (E.z i) (E.z j) := by
  have hri : 0 < E.r i := E.hd_pos.trans_le (E.hr_ge i)
  have hrj : 0 < E.r j := E.hd_pos.trans_le (E.hr_ge j)
  by_cases hzij : E.z i = E.z j
  · have h := E.hsep i j hij (E.z i) (Metric.mem_closedBall_self hri.le)
      (E.z j) (Metric.mem_closedBall_self hrj.le)
    rw [hzij, dist_self] at h; linarith [E.hd_pos]
  · let d0 := dist (E.z i) (E.z j); have hd0 : 0 < d0 := dist_pos.mpr hzij
    have hle_d0 : E.r i + E.r j ≤ d0 := by
      by_contra hlt; push Not at hlt; let s := min (E.r i) d0
      obtain ⟨h1, h2⟩ := dist_add_unit_smul hzij s
      rw [abs_of_nonneg (le_min hri.le hd0.le)] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))] at h2
      have h0 := E.hsep i j hij _ (Metric.mem_closedBall.mpr (h1.trans_le (min_le_left _ _)))
        _ (Metric.mem_closedBall.mpr (by
          rw [h2]; rcases le_total (E.r i) d0 with h | h
          · dsimp only [s]; rw [min_eq_left h]; linarith
          · dsimp only [s]; rw [min_eq_right h]; linarith))
      rw [dist_self] at h0; linarith [E.hd_pos]
    let xi : R2 := E.z i + (E.r i) • ((dist (E.z i) (E.z j))⁻¹ • (E.z j - E.z i))
    let xj : R2 := E.z i + (d0 - E.r j) • ((dist (E.z i) (E.z j))⁻¹ • (E.z j - E.z i))
    obtain ⟨hxi1, _⟩ := dist_add_unit_smul hzij (E.r i)
    obtain ⟨hxj1, hxj2⟩ := dist_add_unit_smul hzij (d0 - E.r j)
    change dist xi (E.z i) = |E.r i| at hxi1
    change dist xj (E.z i) = |d0 - E.r j| at hxj1
    change dist xj (E.z j) = |d0 - (d0 - E.r j)| at hxj2
    rw [abs_of_pos hri] at hxi1
    rw [abs_of_nonneg (by linarith : 0 ≤ d0 - E.r j)] at hxj1
    rw [sub_sub_cancel, abs_of_pos hrj] at hxj2
    have hsep := E.hsep i j hij xi (Metric.mem_closedBall.mpr hxi1.le)
      xj (Metric.mem_closedBall.mpr hxj2.le)
    have hdxij : dist xi xj = d0 - E.r j - E.r i := by
      have hu : ‖(dist (E.z i) (E.z j))⁻¹ • (E.z j - E.z i)‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd0.le), ← dist_eq_norm,
          dist_comm (E.z j) (E.z i), inv_mul_cancel₀ hd0.ne']
      dsimp only [xi, xj]
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_sub_comm, abs_of_nonneg (by linarith [hle_d0] : 0 ≤ d0 - E.r j - E.r i)]
    rw [hdxij] at hsep
    change E.r i + E.r j + 2 * E.d ≤ d0
    linarith [hsep]

/-- The outer collar `annulusSet z₀ (r₀ - d) r₀` lies inside `E.domain`. -/
theorem holedDomain_outer_collar_subset (E : HoledDomain) :
    annulusSet E.z₀ (E.r₀ - E.d) E.r₀ ⊆ E.domain := by
  intro x hx; rw [mem_annulusSet_iff] at hx; rw [E.domain_def, mem_sdiff]
  refine ⟨Metric.mem_ball.mpr hx.2, ?_⟩
  simp only [mem_iUnion, Metric.mem_closedBall, not_exists, not_le]
  intro k; have := dist_triangle x (E.z k) E.z₀; have := holedDomain_center_dist_le E k
  linarith [hx.1]

/-- Each inner collar `annulusSet z_k r_k (r_k + d)` lies inside `E.domain`. -/
theorem holedDomain_inner_collar_subset (E : HoledDomain) (k : Fin E.n) :
    annulusSet (E.z k) (E.r k) (E.r k + E.d) ⊆ E.domain := by
  intro x hx; rw [mem_annulusSet_iff] at hx; rw [E.domain_def, mem_sdiff]
  refine ⟨E.hball_subset k (Metric.mem_ball.mpr hx.2), ?_⟩
  simp only [mem_iUnion, Metric.mem_closedBall, not_exists, not_le]
  intro j; by_cases hjk : j = k
  · subst hjk; exact hx.1
  · have h1 := dist_triangle (E.z j) x (E.z k); rw [dist_comm (E.z j) x] at h1
    have := holedDomain_holes_sep_centers E hjk; linarith [hx.2, E.hd_pos]

/-- Distinct inner collars `annulusSet z_i r_i (r_i + d)` are pairwise disjoint. -/
theorem holedDomain_inner_collars_pairwiseDisjoint (E : HoledDomain) :
    Pairwise fun i j : Fin E.n ↦ Disjoint (annulusSet (E.z i) (E.r i) (E.r i + E.d))
        (annulusSet (E.z j) (E.r j) (E.r j + E.d)) := by
  intro i j hij; rw [disjoint_left]; intro x hxi hxj; rw [mem_annulusSet_iff] at hxi hxj
  have h1 := dist_triangle (E.z i) x (E.z j); rw [dist_comm (E.z i) x] at h1
  have := holedDomain_holes_sep_centers E hij; linarith [hxi.2, hxj.2]

/-- `outerHalfCollar E ⊆ E.domain`. -/
theorem holedDomain_half_outer_collar_subset (E : HoledDomain) :
    outerHalfCollar E ⊆ E.domain := fun _ hx ↦ holedDomain_outer_collar_subset E
  (mem_annulusSet_iff.mpr ⟨by linarith [(mem_annulusSet_iff.mp hx).1, E.hd_pos],
    (mem_annulusSet_iff.mp hx).2⟩)

/-- `innerHalfCollar E k ⊆ E.domain`. -/
theorem holedDomain_half_inner_collar_subset (E : HoledDomain) (k : Fin E.n) :
    innerHalfCollar E k ⊆ E.domain := fun _ hx ↦ holedDomain_inner_collar_subset E k
  (mem_annulusSet_iff.mpr ⟨(mem_annulusSet_iff.mp hx).1,
    by linarith [(mem_annulusSet_iff.mp hx).2, E.hd_pos]⟩)

/-- Distinct `innerHalfCollar E i` are pairwise disjoint. -/
theorem holedDomain_half_inner_collars_disjoint (E : HoledDomain) :
    Pairwise fun i j : Fin E.n ↦ Disjoint (innerHalfCollar E i) (innerHalfCollar E j) := by
  intro i j hij; rw [disjoint_left]; intro x hxi hxj; rw [mem_annulusSet_iff] at hxi hxj
  have h1 := dist_triangle (E.z i) x (E.z j); rw [dist_comm (E.z i) x] at h1
  have := holedDomain_holes_sep_centers E hij; linarith [hxi.2, hxj.2, E.hd_pos]

/-- Strict positivity of the Lebesgue area `0 < |E|`. -/
theorem holedDomain_volume_pos (E : HoledDomain) : 0 < volume.real E.domain := by
  have ha_open : IsOpen (outerHalfCollar E) := by
    rw [outerHalfCollar, annulusSet_def]; exact isOpen_ball.sdiff isClosed_closedBall
  have hne : (outerHalfCollar E).Nonempty :=
    ⟨polarPt E.z₀ (E.r₀ - E.d / 4) 0, polarPt_mem_annulusSet (by linarith [E.hd_pos, E.hr₀_ge])
      ⟨by linarith [E.hd_pos], by linarith [E.hd_pos]⟩ 0⟩
  have hfin : volume E.domain ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (holedDomain_domain_subset_ball E))
  exact ENNReal.toReal_pos_iff.mpr
    ⟨lt_of_lt_of_le (ha_open.measure_pos volume hne)
      (measure_mono (holedDomain_half_outer_collar_subset E)), hfin.lt_top⟩

private theorem isPreconnected_annulusSet {z : R2} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (_hr : r₁ < r₂) : IsPreconnected (annulusSet z r₁ r₂) := by
  have himg : annulusSet z r₁ r₂ =
      (fun p : ℝ × ℝ ↦ polarPt z p.1 p.2) '' (Ioo r₁ r₂ ×ˢ univ) := by
    ext x; simp only [mem_annulusSet_iff, mem_image, mem_prod, mem_Ioo, mem_univ, and_true,
      Prod.exists]
    refine ⟨fun ⟨hr1, hr2⟩ ↦ ?_, fun ⟨r, θ, hrt, hxeq⟩ ↦ by
      subst hxeq; rw [dist_polarPt z (hr₁.trans hrt.1.le)]; exact hrt⟩
    let w := planeToComplex (x - z)
    have hw_norm : ‖w‖ = dist x z := by
      dsimp only [w]; rw [LinearIsometryEquiv.norm_map, dist_eq_norm]
    refine ⟨dist x z, Complex.arg w, ⟨hr1, hr2⟩, ?_⟩
    apply planeToComplex.injective
    rw [planeToComplex_polarPt, ← hw_norm, norm_mul_exp_arg_mul_I]
    dsimp only [w]; rw [map_sub, add_sub_cancel]
  rw [himg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (continuous_polarPt z).continuousOn

/-- Preconnectedness of the perforated domain `E.domain`. -/
theorem isPreconnected_holedDomain (E : HoledDomain) : IsPreconnected E.domain := by
  classical
  rw [isPreconnected_iff_subset_of_disjoint]; intro U V hU hV hsub hdisj
  let U₀ := E.domain ∩ U; let V₀ := E.domain ∩ V
  have hU₀ := E.isOpen_domain.inter hU; have hV₀ := E.isOpen_domain.inter hV
  have hsub₀ : E.domain ⊆ U₀ ∪ V₀ := fun _ hx ↦
    (hsub hx).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)
  have hdisj₀ : Disjoint U₀ V₀ := disjoint_left.mpr fun x hxu hxv ↦
    eq_empty_iff_forall_notMem.mp hdisj x ⟨hxu.1, hxu.2, hxv.2⟩
  let A : Fin E.n → Set R2 := fun k ↦ annulusSet (E.z k) (E.r k) (E.r k + E.d)
  let B : Fin E.n → Set R2 := fun k ↦ Metric.ball (E.z k) (E.r k + E.d / 2)
  have hA_conn : ∀ k : Fin E.n, A k ⊆ U₀ ∨ A k ⊆ V₀ := fun k ↦
    (isPreconnected_iff_subset_of_disjoint.mp
      (isPreconnected_annulusSet (E.hd_pos.trans_le (E.hr_ge k)).le
        (by linarith [E.hd_pos] : E.r k < E.r k + E.d))) U₀ V₀ hU₀ hV₀
      ((holedDomain_inner_collar_subset E k).trans hsub₀)
      (by ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro _ hxu hxv; exact disjoint_left.mp hdisj₀ hxu hxv)
  let U' := U₀ ∪ ⋃ (k : Fin E.n) (_ : A k ⊆ U₀), B k
  let V' := V₀ ∪ ⋃ (k : Fin E.n) (_ : A k ⊆ V₀), B k
  have hball_sub : Metric.ball E.z₀ E.r₀ ⊆ U' ∪ V' := by
    intro x hx; by_cases hxe : x ∈ E.domain
    · exact (hsub₀ hxe).elim (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inr (Or.inl h))
    · rw [E.domain_def, mem_sdiff] at hxe; push Not at hxe
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (hxe hx); rw [Metric.mem_closedBall] at hxk
      have hxb : x ∈ B k := Metric.mem_ball.mpr (by linarith [E.hd_pos])
      rcases hA_conn k with hAk | hAk
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨k, hAk, hxb⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨k, hAk, hxb⟩))
  have hnot_hole : ∀ {x} (_ : x ∈ E.domain) (k : Fin E.n), E.r k < dist x (E.z k) := by
    intro x hx k; rw [E.domain_def, mem_sdiff, mem_iUnion] at hx
    exact not_le.mp fun hcl ↦ hx.2 ⟨k, Metric.mem_closedBall.mpr hcl⟩
  have hbridge : ∀ {W₁ W₂ : Set R2}, Disjoint W₁ W₂ →
      ∀ {k x}, x ∈ E.domain → x ∈ W₁ → x ∈ B k → A k ⊆ W₂ → False := by
    intro _ _ hd k x hxe hxw hxb hAk; rw [Metric.mem_ball] at hxb
    exact disjoint_left.mp hd hxw
      (hAk (mem_annulusSet_iff.mpr ⟨hnot_hole hxe k, by linarith [E.hd_pos]⟩))
  have hdisj' : Metric.ball E.z₀ E.r₀ ∩ (U' ∩ V') = ∅ := by
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]; intro _ hxu' hxv'
    rcases hxu' with hxu | hxu
    · rcases hxv' with hxv | hxv
      · exact disjoint_left.mp hdisj₀ hxu hxv
      · obtain ⟨k, hAk, hxk⟩ := mem_iUnion₂.mp hxv; exact hbridge hdisj₀ hxu.1 hxu hxk hAk
    · obtain ⟨i, hAi, hxi⟩ := mem_iUnion₂.mp hxu
      rcases hxv' with hxv | hxv
      · exact hbridge hdisj₀.symm hxv.1 hxv hxi hAi
      · obtain ⟨j, hAj, hxj⟩ := mem_iUnion₂.mp hxv
        by_cases hij : i = j
        · subst hij; obtain ⟨y, hy⟩ : (A i).Nonempty := ⟨polarPt (E.z i) (E.r i + E.d / 2) 0,
            polarPt_mem_annulusSet (E.hd_pos.trans_le (E.hr_ge i)).le
              ⟨by linarith [E.hd_pos], by linarith [E.hd_pos]⟩ 0⟩
          exact disjoint_left.mp hdisj₀ (hAi hy) (hAj hy)
        · rw [Metric.mem_ball] at hxi hxj
          have h1 := dist_triangle (E.z i) x (E.z j); rw [dist_comm (E.z i) x] at h1
          have := holedDomain_holes_sep_centers E hij; linarith [E.hd_pos]
  rcases (isPreconnected_iff_subset_of_disjoint.mp (convex_ball E.z₀ E.r₀).isPreconnected)
      U' V' (hU₀.union (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball))
      (hV₀.union (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball)) hball_sub hdisj'
      with h | h
  · left; intro x hx; rcases h (holedDomain_domain_subset_ball E hx) with hxw | hxk
    · exact hxw.2
    · obtain ⟨k, hAk, hxb⟩ := mem_iUnion₂.mp hxk; rw [Metric.mem_ball] at hxb
      exact (hAk (mem_annulusSet_iff.mpr ⟨hnot_hole hx k, by linarith [E.hd_pos]⟩)).2
  · right; intro x hx; rcases h (holedDomain_domain_subset_ball E hx) with hxw | hxk
    · exact hxw.2
    · obtain ⟨k, hAk, hxb⟩ := mem_iUnion₂.mp hxk; rw [Metric.mem_ball] at hxb
      exact (hAk (mem_annulusSet_iff.mpr ⟨hnot_hole hx k, by linarith [E.hd_pos]⟩)).2

private theorem sphere_subset_closure_radial (E : HoledDomain) {z y : R2} {r sgn : ℝ}
    (hcol : ∀ t : ℝ, 0 < t → t < E.d → y + (sgn * t) • (r⁻¹ • (y - z)) ∈ E.domain) :
    y ∈ closure E.domain := by
  let u : R2 := r⁻¹ • (y - z); let tseq : ℕ → ℝ := fun m ↦ (E.d / 2) / ((m : ℝ) + 1)
  have ht0 : Filter.Tendsto tseq Filter.atTop (𝓝 0) :=
    (tendsto_const_nhds (x := E.d / 2)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Filter.Tendsto (fun m ↦ y + (sgn * tseq m) • u) Filter.atTop (𝓝 y) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul ht0).smul_const u)
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦ ?_)
  have ht_pos : 0 < tseq m := by dsimp only [tseq]; positivity [E.hd_pos]
  have ht_lt : tseq m < E.d := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hle : tseq m ≤ E.d / 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [E.hd_pos])
    linarith [E.hd_pos]
  exact hcol (tseq m) ht_pos ht_lt

/-- The outer boundary circle `∂B(z₀, r₀)` lies in `closure E.domain`. -/
theorem sphere_outer_subset_closure_holedDomain (E : HoledDomain) :
    Metric.sphere E.z₀ E.r₀ ⊆ closure E.domain := fun y hy ↦ by
  have hr₀ : 0 < E.r₀ := E.r₀_pos
  refine sphere_subset_closure_radial E (z := E.z₀) (r := E.r₀) (sgn := -1) fun t ht0 htd ↦ ?_
  apply holedDomain_outer_collar_subset E; rw [mem_annulusSet_iff]
  have hy' := Metric.mem_sphere.mp hy
  have hne : E.z₀ ≠ y := fun h ↦ by subst h; rw [dist_self] at hy'; linarith
  obtain ⟨h1, _⟩ := dist_add_unit_smul hne (E.r₀ - t)
  have heq : y + (-1 * t) • (E.r₀⁻¹ • (y - E.z₀)) =
      E.z₀ + (E.r₀ - t) • ((dist E.z₀ y)⁻¹ • (y - E.z₀)) := by
    rw [dist_comm, hy', smul_smul, smul_smul]
    have hc : (-1 * t) * E.r₀⁻¹ = (E.r₀ - t) * E.r₀⁻¹ - 1 := by field_simp [hr₀.ne']; ring
    rw [hc]; module
  rw [heq, h1, abs_of_nonneg (by linarith [E.hr₀_ge])]
  exact ⟨by linarith [E.hr₀_ge], by linarith⟩

/-- Each inner hole circle `∂B(z_k, r_k)` lies in `closure E.domain`. -/
theorem sphere_inner_subset_closure_holedDomain (E : HoledDomain) (k : Fin E.n) :
    Metric.sphere (E.z k) (E.r k) ⊆ closure E.domain := fun y hy ↦ by
  have hrk : 0 < E.r k := E.r_pos k
  refine sphere_subset_closure_radial E (z := E.z k) (r := E.r k) (sgn := 1) fun t ht0 htd ↦ ?_
  apply holedDomain_inner_collar_subset E k; rw [mem_annulusSet_iff]
  have hy' := Metric.mem_sphere.mp hy
  have hne : E.z k ≠ y := fun h ↦ by subst h; rw [dist_self] at hy'; linarith
  obtain ⟨h1, _⟩ := dist_add_unit_smul hne (E.r k + t)
  have heq : y + (1 * t) • ((E.r k)⁻¹ • (y - E.z k)) =
      E.z k + (E.r k + t) • ((dist (E.z k) y)⁻¹ • (y - E.z k)) := by
    rw [dist_comm, hy', smul_smul, smul_smul]
    have hc : (1 * t) * (E.r k)⁻¹ = (E.r k + t) * (E.r k)⁻¹ - 1 := by field_simp [hrk.ne']; ring
    rw [hc]; module
  rw [heq, h1, abs_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩

/-- `closedAnnulus z₀ (r₀ - d / 2) r₀ ⊆ closure E.domain`. -/
theorem closedHalfOuterCollar_subset_closure (E : HoledDomain) :
    closedAnnulus E.z₀ (E.r₀ - E.d / 2) E.r₀ ⊆ closure E.domain := by
  intro y hy; rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hy.1) with heq | hlt
  · exact sphere_outer_subset_closure_holedDomain E (Metric.mem_sphere.mpr heq)
  · exact subset_closure (holedDomain_outer_collar_subset E
      (mem_annulusSet_iff.mpr ⟨by linarith [not_lt.mp (by simpa using hy.2), E.hd_pos], hlt⟩))

/-- `closedAnnulus z_k r_k (r_k + d / 2) ⊆ closure E.domain`. -/
theorem closedHalfInnerCollar_subset_closure (E : HoledDomain) (k : Fin E.n) :
    closedAnnulus (E.z k) (E.r k) (E.r k + E.d / 2) ⊆ closure E.domain := by
  intro y hy; rcases eq_or_lt_of_le (not_lt.mp (by simpa using hy.2)) with heq | hgt
  · exact sphere_inner_subset_closure_holedDomain E k (Metric.mem_sphere.mpr heq.symm)
  · exact subset_closure (holedDomain_inner_collar_subset E k
      (mem_annulusSet_iff.mpr ⟨hgt, by linarith [Metric.mem_closedBall.mp hy.1, E.hd_pos]⟩))

/-- Exact frontier characterization `frontier E.domain = E.boundary`. -/
theorem frontier_holedDomain_eq_boundary (E : HoledDomain) :
    frontier E.domain = E.boundary := by
  rw [frontier, E.isOpen_domain.interior_eq, E.boundary_def]
  ext x; simp only [mem_sdiff, mem_union, mem_iUnion]
  refine ⟨fun ⟨hx_cl, hxin⟩ ↦ ?_, fun hbd ↦ ?_⟩
  · have hx_le : dist x E.z₀ ≤ E.r₀ := Metric.mem_closedBall.mp
      (closure_minimal ((holedDomain_domain_subset_ball E).trans ball_subset_closedBall)
        isClosed_closedBall hx_cl)
    have hx_ge : ∀ k : Fin E.n, E.r k ≤ dist x (E.z k) := fun k ↦ by
      by_contra hlt; push Not at hlt
      obtain ⟨y, hyb, hyd⟩ :=
        mem_closure_iff_nhds.mp hx_cl _ (Metric.ball_mem_nhds x (sub_pos.mpr hlt))
      rw [E.domain_def, mem_sdiff, mem_iUnion] at hyd
      refine hyd.2 ⟨k, Metric.mem_closedBall.mpr ?_⟩
      have := dist_triangle y x (E.z k); rw [Metric.mem_ball] at hyb; linarith
    by_cases houter : dist x E.z₀ = E.r₀
    · exact Or.inl (Metric.mem_sphere.mpr houter)
    · right
      by_contra hall; push Not at hall; apply hxin; rw [E.domain_def, mem_sdiff, mem_iUnion]
      exact ⟨Metric.mem_ball.mpr (lt_of_le_of_ne hx_le houter),
        fun ⟨k, hcl⟩ ↦ hall k (Metric.mem_sphere.mpr
          (le_antisymm (Metric.mem_closedBall.mp hcl) (hx_ge k)))⟩
  · rcases hbd with hs0 | ⟨k, hsk⟩
    · refine ⟨sphere_outer_subset_closure_holedDomain E hs0, fun hxin ↦ ?_⟩
      have hb := Metric.mem_ball.mp (holedDomain_domain_subset_ball E hxin)
      rw [Metric.mem_sphere.mp hs0] at hb; exact lt_irrefl _ hb
    · refine ⟨sphere_inner_subset_closure_holedDomain E k hsk, fun hxin ↦ ?_⟩
      rw [E.domain_def, mem_sdiff, mem_iUnion] at hxin
      exact hxin.2 ⟨k, Metric.sphere_subset_closedBall hsk⟩

/-- Compactness of `E.boundary`. -/
theorem isCompact_holedDomain_boundary (E : HoledDomain) : IsCompact E.boundary := by
  rw [E.boundary_def]
  exact (isCompact_sphere E.z₀ E.r₀).union
    (isCompact_iUnion fun k ↦ isCompact_sphere (E.z k) (E.r k))

/-- Nonemptiness of `E.boundary`. -/
theorem holedDomain_boundary_nonempty (E : HoledDomain) : E.boundary.Nonempty :=
  ⟨polarPt E.z₀ E.r₀ 0, by
    rw [E.boundary_def]; left; exact Metric.mem_sphere.mpr (dist_polarPt E.z₀ E.r₀_pos.le 0)⟩

/-- `UniqueDiffOn` for `closure E.domain`. -/
theorem uniqueDiffOn_closure_holedDomain (E : HoledDomain) :
    UniqueDiffOn ℝ (closure E.domain) := by
  intro x hx; by_cases hxin : x ∈ E.domain
  · exact (E.isOpen_domain.uniqueDiffWithinAt hxin).closure
  · have hfr : x ∈ E.boundary := by
      rw [← frontier_holedDomain_eq_boundary, frontier, E.isOpen_domain.interior_eq]
      exact ⟨hx, hxin⟩
    rw [E.boundary_def, mem_union, mem_iUnion] at hfr
    rcases hfr with hs0 | ⟨k, hsk⟩
    · rw [Metric.mem_sphere] at hs0
      exact (uniqueDiffOn_closedAnnulus (by linarith [E.hd_pos, E.hr₀_ge])
        (by linarith [E.hd_pos]) x ⟨Metric.mem_closedBall.mpr hs0.le,
          by rw [Metric.mem_ball, not_lt]; linarith [E.hd_pos]⟩).mono
        (closedHalfOuterCollar_subset_closure E)
    · rw [Metric.mem_sphere] at hsk
      exact (uniqueDiffOn_closedAnnulus (E.r_pos k)
        (by linarith [E.hd_pos]) x ⟨Metric.mem_closedBall.mpr (by linarith [E.hd_pos]),
          by rw [Metric.mem_ball, not_lt]; linarith⟩).mono
        (closedHalfInnerCollar_subset_closure E k)

/-- Continuous functions on `closure E.domain` are integrable on `E.domain`. -/
theorem integrableOn_holedDomain_of_continuousOn {E : HoledDomain} {f : R2 → ℝ}
    (hf : ContinuousOn f (closure E.domain)) : IntegrableOn f E.domain :=
  (hf.integrableOn_compact (isCompact_closure_holedDomain E)).mono_set subset_closure

/-- Square-integrability of `fderiv ℝ u` on `E.domain` for `u ∈ C¹(closure E.domain)`. -/
theorem integrableOn_fderiv_norm_sq {E : HoledDomain} {u : R2 → ℝ}
    (hu : ContDiffOn ℝ 1 u (closure E.domain)) :
    IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) E.domain :=
  (integrableOn_holedDomain_of_continuousOn ((hu.continuousOn_fderivWithin
      (uniqueDiffOn_closure_holedDomain E) le_rfl).norm.pow 2)).congr_fun
    (fun _ hx ↦ by
      dsimp only [Pi.pow_apply]
      rw [fderivWithin_eq_fderiv_of_open E.isOpen_domain subset_closure hx])
    (measurableSet_holedDomain E)

/-! ### Lipschitz-Domain Regularity and Unconditional Sobolev `W^{1,2}` Poincaré Bound -/

/-- Canonical linear isometry equivalence `R2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)` into TauCeti's model
Euclidean plane. -/
def planeToModel : R2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
  { toFun := fun x ↦ WithLp.toLp 2 (x 0, x 1)
    invFun := fun p ↦ !₂[p.fst, p.snd]
    map_add' := fun x y ↦ by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
      ext <;> simp
    map_smul' := fun c x ↦ by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
      ext <;> simp
    left_inv := fun x ↦ by ext i; fin_cases i <;> simp
    right_inv := fun p ↦ by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
      ext <;> simp
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp }

private def orthoPerp (ν : R2) : R2 := !₂[-(ν 1), ν 0]

private lemma norm_orthoPerp {ν : R2} (hν : ‖ν‖ = 1) : ‖orthoPerp ν‖ = 1 := by
  have h1 : ‖ν‖ ^ 2 = 1 := by rw [hν, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [orthoPerp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs] at h1 ⊢
  linarith

private lemma inner_orthoPerp (ν : R2) : ⟪ν, orthoPerp ν⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [orthoPerp, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

private def orthoToPlane (ν : R2) (hν : ‖ν‖ = 1) : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] R2 :=
  { toFun := fun q ↦ q.fst • ν + q.snd • orthoPerp ν
    invFun := fun y ↦ WithLp.toLp 2 (⟪y, ν⟫_ℝ, ⟪y, orthoPerp ν⟫_ℝ)
    map_add' := fun q₁ q₂ ↦ by
      change (q₁.fst + q₂.fst) • ν + (q₁.snd + q₂.snd) • orthoPerp ν =
        (q₁.fst • ν + q₁.snd • orthoPerp ν) + (q₂.fst • ν + q₂.snd • orthoPerp ν)
      rw [add_smul, add_smul]; abel
    map_smul' := fun c q ↦ by
      change (c * q.fst) • ν + (c * q.snd) • orthoPerp ν =
        c • (q.fst • ν + q.snd • orthoPerp ν)
      rw [mul_smul, mul_smul, smul_add]
    left_inv := fun q ↦ by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
      have hτ := norm_orthoPerp hν
      ext <;> simp [inner_add_left, real_inner_smul_left, hν, hτ,
        inner_orthoPerp, real_inner_comm ν (orthoPerp ν)]
    right_inv := fun y ↦ by
      have hsq : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
        have h1 : ‖ν‖ ^ 2 = 1 := by rw [hν, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
          Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, orthoPerp, Matrix.cons_val_zero,
          Matrix.cons_val_one, WithLp.toLp_fst, WithLp.toLp_snd]
        linear_combination y 0 * hsq
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
          Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, orthoPerp, Matrix.cons_val_zero,
          Matrix.cons_val_one, WithLp.toLp_fst, WithLp.toLp_snd]
        linear_combination y 1 * hsq
    norm_map' := fun q ↦ by
      have hτ := norm_orthoPerp hν
      change ‖q.fst • ν + q.snd • orthoPerp ν‖ = ‖q‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
        WithLp.prod_norm_sq_eq_of_L2, real_inner_smul_left, real_inner_smul_right,
        inner_orthoPerp, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, hν, hτ,
        mul_one, mul_one] }

private lemma circle_graph_contDiffAt {R : ℝ} (hR : 0 < R) (sgn : ℝ) :
    let φ : ℝ → ℝ := fun s ↦ sgn * (Real.sqrt (R ^ 2 - s ^ 2) - R)
    φ 0 = 0 ∧ ContDiffAt ℝ 1 φ 0 ∧ fderiv ℝ φ 0 = 0 := by
  intro φ
  have hpos : R ^ 2 - (0 : ℝ) ^ 2 ≠ 0 := by rw [zero_pow two_ne_zero, sub_zero]; positivity
  have hφ0 : φ 0 = 0 := by simp [φ, Real.sqrt_sq hR.le]
  have hφ_cd : ContDiffAt ℝ 1 φ 0 :=
    contDiffAt_const.mul
      (((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hpos).sub contDiffAt_const)
  have hd_in : HasDerivAt (fun s : ℝ ↦ R ^ 2 - s ^ 2) 0 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).pow 2).const_sub (R ^ 2)
    refine h.congr_deriv ?_; norm_num
  have hd_sq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (R ^ 2 - s ^ 2)) 0 0 := by
    refine (hd_in.sqrt hpos).congr_deriv ?_; norm_num
  have hd_φ : HasDerivAt φ 0 0 := by
    refine ((hd_sq.sub_const R).const_mul sgn).congr_deriv ?_; norm_num
  exact ⟨hφ0, hφ_cd, hd_φ.hasFDerivAt.fderiv.trans (by ext; simp)⟩

/-- Every circularly perforated domain `E : HoledDomain`, transported to `WithLp 2 (ℝ × ℝ)` via
`planeToModel`, is a `1`-Lipschitz domain. -/
theorem isLipschitzDomainWith_model_holedDomain (E : HoledDomain) :
    (planeToModel '' E.domain).IsLipschitzDomainWith 1 := by
  have hopen : IsOpen (planeToModel '' E.domain) :=
    planeToModel.toHomeomorph.isOpenMap E.domain E.isOpen_domain
  refine TauCeti.isLipschitzDomainWith_of_contDiffAt_fderiv_eq_zero hopen zero_lt_one ?_
  intro q hq
  rw [← planeToModel.coe_toHomeomorph, ← Homeomorph.image_frontier,
    planeToModel.coe_toHomeomorph, frontier_holedDomain_eq_boundary] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  rw [E.boundary_def] at hp
  rcases hp with hp_out | hp_in
  · -- Outer boundary circle `p ∈ ∂B(z₀, r₀)`: inward normal `ν = -(r₀⁻¹ • (p - z₀))`.
    let R := E.r₀; have hR : 0 < R := E.r₀_pos
    have hp_dist : dist p E.z₀ = R := Metric.mem_sphere.mp hp_out
    let ν : R2 := -(R⁻¹ • (p - E.z₀))
    have hν : ‖ν‖ = 1 := by
      dsimp only [ν]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        ← dist_eq_norm, hp_dist, inv_mul_cancel₀ hR.ne']
    let chartToPlane : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] R2 :=
      (orthoToPlane ν hν).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ R2 p)
    let e : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ) :=
      planeToModel.symm.toAffineIsometryEquiv.trans chartToPlane.symm
    let a : ℝ := min (R / 2) (E.d / 2); have ha : 0 < a := lt_min (half_pos hR) (half_pos E.hd_pos)
    obtain ⟨hφ0, hφ_cd, hφ_fd⟩ := circle_graph_contDiffAt hR (-1)
    refine ⟨e, fun s ↦ (-1 : ℝ) * (Real.sqrt (R ^ 2 - s ^ 2) - R), a, a, ?_, ha, ha,
      hφ0, hφ_cd, hφ_fd, fun z hz ↦ ?_⟩
    · have hp0 : chartToPlane 0 = p := by simp [chartToPlane, orthoToPlane]
      simp [e, ← hp0]
    · rw [TauCeti.mem_normalCylinder] at hz
      have ht_abs : |z.fst| < a := abs_lt.mpr ⟨hz.1, hz.2.1⟩
      have hs_abs : |z.snd| < a := by simpa [Real.norm_eq_abs] using hz.2.2
      have ht_R : |z.fst| < R / 2 := ht_abs.trans_le (min_le_left _ _)
      have hs_R : |z.snd| < R / 2 := hs_abs.trans_le (min_le_left _ _)
      have ht_d : |z.fst| < E.d / 2 := ht_abs.trans_le (min_le_right _ _)
      have hs_d : |z.snd| < E.d / 2 := hs_abs.trans_le (min_le_right _ _)
      let x : R2 := p + (z.fst • ν + z.snd • orthoPerp ν)
      have hes : e.symm z = planeToModel x := by
        change planeToModel (chartToPlane z) = planeToModel x
        congr 1
      rw [hes, planeToModel.injective.mem_set_image]
      have hdist_xp : dist x p < E.d := by
        have hsq : dist x p ^ 2 < E.d ^ 2 := by
          have hn : dist x p = ‖(orthoToPlane ν hν) z‖ := by
            dsimp only [x, orthoToPlane]; rw [dist_self_add_left]; rfl
          rw [hn, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
          simp only [Real.norm_eq_abs, sq_abs]
          have h1 : z.fst ^ 2 < (E.d / 2) ^ 2 :=
            sq_lt_sq.mpr (by rw [abs_of_pos (half_pos E.hd_pos)]; exact ht_d)
          have h2 : z.snd ^ 2 < (E.d / 2) ^ 2 :=
            sq_lt_sq.mpr (by rw [abs_of_pos (half_pos E.hd_pos)]; exact hs_d)
          nlinarith [sq_pos_of_pos E.hd_pos]
        exact lt_of_pow_lt_pow_left₀ 2 E.hd_pos.le hsq
      have hno_hole : ∀ k : Fin E.n, x ∉ Metric.closedBall (E.z k) (E.r k) := fun k hxk ↦ by
        rw [Metric.mem_closedBall] at hxk
        have h1 := dist_triangle p x E.z₀; have h2 := dist_triangle x (E.z k) E.z₀
        rw [dist_comm p x] at h1; linarith [holedDomain_center_dist_le E k, hp_dist]
      have hdom_iff : x ∈ E.domain ↔ dist x E.z₀ < R := by
        rw [E.domain_def, mem_sdiff, Metric.mem_ball]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [mem_iUnion, hno_hole]⟩⟩
      have hsub_eq : x - E.z₀ = (orthoToPlane ν hν) (WithLp.toLp 2 (z.fst - R, z.snd)) := by
        have hp_vec : p - E.z₀ = (-R) • ν := by
          dsimp only [ν]; rw [smul_neg, neg_smul, neg_neg, smul_smul, mul_inv_cancel₀ hR.ne',
            one_smul]
        change p + (z.fst • ν + z.snd • orthoPerp ν) - E.z₀ = (z.fst - R) • ν + z.snd • orthoPerp ν
        rw [sub_smul]
        calc p + (z.fst • ν + z.snd • orthoPerp ν) - E.z₀
            = (p - E.z₀) + z.fst • ν + z.snd • orthoPerp ν := by abel
          _ = z.fst • ν - R • ν + z.snd • orthoPerp ν := by rw [hp_vec, neg_smul]; abel
      have hnorm_sq : dist x E.z₀ ^ 2 = (R - z.fst) ^ 2 + z.snd ^ 2 := by
        rw [dist_eq_norm, hsub_eq, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]; ring
      have hRt_pos : 0 < R - z.fst := by linarith [(abs_lt.mp ht_R).2]
      have hRs_pos : 0 < R ^ 2 - z.snd ^ 2 := by
        have : z.snd ^ 2 < (R / 2) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos (half_pos hR)]; exact hs_R)
        nlinarith [sq_pos_of_pos hR]
      rw [hdom_iff, ← sq_lt_sq₀ dist_nonneg hR.le, hnorm_sq]; constructor
      · intro hlt
        have hlt' : (R - z.fst) ^ 2 < Real.sqrt (R ^ 2 - z.snd ^ 2) ^ 2 := by
          rw [Real.sq_sqrt hRs_pos.le]; linarith
        linarith [(sq_lt_sq₀ hRt_pos.le (Real.sqrt_nonneg _)).mp hlt']
      · intro hgt
        have hlt' := (sq_lt_sq₀ hRt_pos.le (Real.sqrt_nonneg _)).mpr (by linarith)
        rw [Real.sq_sqrt hRs_pos.le] at hlt'; linarith
  · -- Inner hole circle `p ∈ ∂B(z_k, r_k)`: inward normal `ν = r_k⁻¹ • (p - z_k)`.
    obtain ⟨k, hp_k⟩ := mem_iUnion.mp hp_in
    let R := E.r k; have hR : 0 < R := E.r_pos k
    have hp_dist : dist p (E.z k) = R := Metric.mem_sphere.mp hp_k
    let ν : R2 := R⁻¹ • (p - E.z k)
    have hν : ‖ν‖ = 1 := by
      dsimp only [ν]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        ← dist_eq_norm, hp_dist, inv_mul_cancel₀ hR.ne']
    let chartToPlane : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] R2 :=
      (orthoToPlane ν hν).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ R2 p)
    let e : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ) :=
      planeToModel.symm.toAffineIsometryEquiv.trans chartToPlane.symm
    let a : ℝ := min (R / 2) (E.d / 2); have ha : 0 < a := lt_min (half_pos hR) (half_pos E.hd_pos)
    obtain ⟨hφ0, hφ_cd, hφ_fd⟩ := circle_graph_contDiffAt hR 1
    refine ⟨e, fun s ↦ (1 : ℝ) * (Real.sqrt (R ^ 2 - s ^ 2) - R), a, a, ?_, ha, ha,
      hφ0, hφ_cd, hφ_fd, fun z hz ↦ ?_⟩
    · have hp0 : chartToPlane 0 = p := by simp [chartToPlane, orthoToPlane]
      simp [e, ← hp0]
    · rw [TauCeti.mem_normalCylinder] at hz
      have ht_abs : |z.fst| < a := abs_lt.mpr ⟨hz.1, hz.2.1⟩
      have hs_abs : |z.snd| < a := by simpa [Real.norm_eq_abs] using hz.2.2
      have ht_R : |z.fst| < R / 2 := ht_abs.trans_le (min_le_left _ _)
      have hs_R : |z.snd| < R / 2 := hs_abs.trans_le (min_le_left _ _)
      have ht_d : |z.fst| < E.d / 2 := ht_abs.trans_le (min_le_right _ _)
      have hs_d : |z.snd| < E.d / 2 := hs_abs.trans_le (min_le_right _ _)
      let x : R2 := p + (z.fst • ν + z.snd • orthoPerp ν)
      have hes : e.symm z = planeToModel x := by
        change planeToModel (chartToPlane z) = planeToModel x
        congr 1
      rw [hes, planeToModel.injective.mem_set_image]
      have hdist_xp : dist x p < E.d := by
        have hsq : dist x p ^ 2 < E.d ^ 2 := by
          have hn : dist x p = ‖(orthoToPlane ν hν) z‖ := by
            dsimp only [x, orthoToPlane]; rw [dist_self_add_left]; rfl
          rw [hn, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
          simp only [Real.norm_eq_abs, sq_abs]
          have h1 : z.fst ^ 2 < (E.d / 2) ^ 2 :=
            sq_lt_sq.mpr (by rw [abs_of_pos (half_pos E.hd_pos)]; exact ht_d)
          have h2 : z.snd ^ 2 < (E.d / 2) ^ 2 :=
            sq_lt_sq.mpr (by rw [abs_of_pos (half_pos E.hd_pos)]; exact hs_d)
          nlinarith [sq_pos_of_pos E.hd_pos]
        exact lt_of_pow_lt_pow_left₀ 2 E.hd_pos.le hsq
      have hx_in_outer : x ∈ Metric.ball E.z₀ E.r₀ := by
        rw [Metric.mem_ball]
        have h1 := dist_triangle x p E.z₀
        have h2 := dist_triangle p (E.z k) E.z₀
        linarith [holedDomain_center_dist_le E k, hp_dist]
      have hother_holes : ∀ j : Fin E.n, j ≠ k → x ∉ Metric.closedBall (E.z j) (E.r j) :=
        fun j hjk hxj ↦ by
          rw [Metric.mem_closedBall] at hxj
          have hlt : dist (E.z j) (E.z k) < E.r j + E.r k + 2 * E.d :=
            calc dist (E.z j) (E.z k)
                ≤ dist (E.z j) p + dist p (E.z k) := dist_triangle _ _ _
              _ ≤ (dist (E.z j) x + dist x p) + dist p (E.z k) :=
                  add_le_add (dist_triangle _ _ _) le_rfl
              _ = dist x (E.z j) + dist x p + dist p (E.z k) := by rw [dist_comm (E.z j) x]
              _ < E.r j + E.d + E.r k :=
                  add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hxj hdist_xp) hp_dist.le
              _ < E.r j + E.r k + 2 * E.d := by linarith [E.hd_pos]
          exact not_le.mpr hlt (holedDomain_holes_sep_centers E hjk)
      have hdom_iff : x ∈ E.domain ↔ R < dist x (E.z k) := by
        rw [E.domain_def, mem_sdiff]
        refine ⟨fun ⟨_, hno⟩ ↦ ?_, fun hgt ↦ ⟨hx_in_outer, ?_⟩⟩
        · rw [mem_iUnion] at hno
          exact not_le.mp fun hle ↦ hno ⟨k, Metric.mem_closedBall.mpr hle⟩
        · rw [mem_iUnion]; rintro ⟨j, hxj⟩
          by_cases hjk : j = k
          · subst hjk; exact not_le.mpr hgt (Metric.mem_closedBall.mp hxj)
          · exact hother_holes j hjk hxj
      have hsub_eq : x - E.z k = (orthoToPlane ν hν) (WithLp.toLp 2 (R + z.fst, z.snd)) := by
        have hp_vec : p - E.z k = R • ν := by
          dsimp only [ν]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
        change p + (z.fst • ν + z.snd • orthoPerp ν) - E.z k = (R + z.fst) • ν + z.snd • orthoPerp ν
        rw [add_smul]
        calc p + (z.fst • ν + z.snd • orthoPerp ν) - E.z k
            = (p - E.z k) + z.fst • ν + z.snd • orthoPerp ν := by abel
          _ = R • ν + z.fst • ν + z.snd • orthoPerp ν := by rw [hp_vec]
      have hnorm_sq : dist x (E.z k) ^ 2 = (R + z.fst) ^ 2 + z.snd ^ 2 := by
        rw [dist_eq_norm, hsub_eq, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
      have hRt_pos : 0 < R + z.fst := by linarith [(abs_lt.mp ht_R).1]
      have hRs_pos : 0 < R ^ 2 - z.snd ^ 2 := by
        have : z.snd ^ 2 < (R / 2) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos (half_pos hR)]; exact hs_R)
        nlinarith [sq_pos_of_pos hR]
      rw [hdom_iff, ← sq_lt_sq₀ hR.le dist_nonneg, hnorm_sq]
      constructor
      · intro hgt
        have hgt' : Real.sqrt (R ^ 2 - z.snd ^ 2) ^ 2 < (R + z.fst) ^ 2 := by
          rw [Real.sq_sqrt hRs_pos.le]; linarith
        have hrt := (sq_lt_sq₀ (Real.sqrt_nonneg _) hRt_pos.le).mp hgt'
        linarith
      · intro hlt
        have hrt : Real.sqrt (R ^ 2 - z.snd ^ 2) < R + z.fst := by linarith
        have hgt' := (sq_lt_sq₀ (Real.sqrt_nonneg _) hRt_pos.le).mpr hrt
        rw [Real.sq_sqrt hRs_pos.le] at hgt'
        linarith

private lemma lp_two_norm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private lemma setIntegral_openDomain (E : HoledDomain) (F : R2 → ℝ) :
    (∫ x in (E.openDomain : Set R2), F x) = ∫ x in E.domain, F x := by
  have h : volume.restrict (E.openDomain : Set R2) = volume.restrict E.domain := by
    rw [HoledDomain.openDomain_coe]
  rw [h]

private lemma ae_openDomain_iff (E : HoledDomain) {β : Type*} (f g : R2 → β) :
    (f =ᵐ[volume.restrict (E.openDomain : Set R2)] g) ↔ (f =ᵐ[volume.restrict E.domain] g) := by
  have h : volume.restrict (E.openDomain : Set R2) = volume.restrict E.domain := by
    rw [HoledDomain.openDomain_coe]
  rw [h]

private lemma bddAbove_poincare_w1p_set (E : HoledDomain) :
    BddAbove { ‖TauCeti.W1p.value φ‖ |
      (φ : TauCeti.W1p volume E.openDomain 2)
      (_ : ‖TauCeti.W1p.gradient φ‖ = 1)
      (_ : (∫ x in E.domain, TauCeti.W1p.value φ x) = 0) } := by
  let Ω_M : TopologicalSpace.Opens (WithLp 2 (ℝ × ℝ)) :=
    ⟨planeToModel '' E.domain, planeToModel.toHomeomorph.isOpenMap E.domain E.isOpen_domain⟩
  have hΩ_lip : (Ω_M : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith 1 :=
    isLipschitzDomainWith_model_holedDomain E
  have hΩ_bdd : Bornology.IsBounded (Ω_M : Set (WithLp 2 (ℝ × ℝ))) :=
    planeToModel.lipschitzWith.isBounded_image
      (Metric.isBounded_ball.subset (holedDomain_domain_subset_ball E))
  have hΩ_conn : IsPreconnected (Ω_M : Set (WithLp 2 (ℝ × ℝ))) :=
    (isPreconnected_holedDomain E).image _ planeToModel.continuous.continuousOn
  let g_iso : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] R2 := planeToModel.symm.toAffineIsometryEquiv
  have hpre : (Ω_M : Set (WithLp 2 (ℝ × ℝ))) = g_iso ⁻¹' (E.openDomain : Set R2) := by
    ext y; refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩; simpa [g_iso] using hx
    · intro hy; exact ⟨planeToModel.symm y, by simpa [g_iso] using hy,
        planeToModel.apply_symm_apply y⟩
  have hΩ_vol_ne0 : volume (Ω_M : Set (WithLp 2 (ℝ × ℝ))) ≠ 0 := by
    rw [hpre, HoledDomain.openDomain_coe]
    change volume (planeToModel.symm ⁻¹' E.domain) ≠ 0
    rw [planeToModel.symm.measurePreserving.measure_preimage
      E.isOpen_domain.measurableSet.nullMeasurableSet]
    exact ((ENNReal.toReal_pos_iff.mp (holedDomain_volume_pos E)).1).ne'
  obtain ⟨C_M, hCM_nn, hCM⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith
      (p := 2) hΩ_lip hΩ_bdd hΩ_conn subset_rfl hΩ_vol_ne0
  refine ⟨C_M, ?_⟩
  rintro _ ⟨φ, hgrad, hmean, rfl⟩
  let v : TauCeti.W1p volume Ω_M 2 := TauCeti.W1p.compAffineIsometryEquivL g_iso hpre φ
  have hv_ae := TauCeti.W1p.value_compAffineIsometryEquivL_ae g_iso hpre φ
  have hg_ae := TauCeti.W1p.gradient_compAffineIsometryEquivL_ae g_iso hpre φ
  have hmean_v : (∫ y in (Ω_M : Set (WithLp 2 (ℝ × ℝ))), TauCeti.W1p.value v y) = 0 := by
    calc ∫ y in (Ω_M : Set (WithLp 2 (ℝ × ℝ))), TauCeti.W1p.value v y
        = ∫ y in g_iso ⁻¹' E.domain, TauCeti.W1p.value φ (planeToModel.symm y) := by
          have hc := integral_congr_ae hv_ae
          simpa [hpre, g_iso] using hc
      _ = ∫ x in E.domain, TauCeti.W1p.value φ x :=
          planeToModel.symm.measurePreserving.setIntegral_preimage_emb
            planeToModel.symm.toHomeomorph.measurableEmbedding _ E.domain
      _ = 0 := hmean
  have havg_v : (⨍ y in (Ω_M : Set (WithLp 2 (ℝ × ℝ))), TauCeti.W1p.value v y) = 0 := by
    rw [setAverage_eq, hmean_v, smul_zero]
  have hval_norm : ‖TauCeti.W1p.value φ‖ = ‖TauCeti.W1p.value v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      lp_two_norm_sq (TauCeti.W1p.value φ), lp_two_norm_sq (TauCeti.W1p.value v),
      setIntegral_openDomain E]
    have hc : ∫ y in (Ω_M : Set (WithLp 2 (ℝ × ℝ))), ‖TauCeti.W1p.value v y‖ ^ 2 =
        ∫ y in g_iso ⁻¹' E.domain, ‖TauCeti.W1p.value φ (planeToModel.symm y)‖ ^ 2 := by
      have h1 : (fun y ↦ ‖TauCeti.W1p.value v y‖ ^ 2) =ᵐ[volume.restrict Ω_M]
          fun y ↦ ‖TauCeti.W1p.value φ (g_iso y)‖ ^ 2 :=
        hv_ae.mono fun y hy ↦ by dsimp only; rw [hy]
      simpa [hpre, g_iso] using integral_congr_ae h1
    rw [hc]
    exact (planeToModel.symm.measurePreserving.setIntegral_preimage_emb
      planeToModel.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ ‖TauCeti.W1p.value φ x‖ ^ 2) E.domain).symm
  have hgrad_norm : ‖TauCeti.W1p.gradient v‖ = ‖TauCeti.W1p.gradient φ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      lp_two_norm_sq (TauCeti.W1p.gradient v), lp_two_norm_sq (TauCeti.W1p.gradient φ),
      setIntegral_openDomain E]
    have hc : ∫ y in (Ω_M : Set (WithLp 2 (ℝ × ℝ))), ‖TauCeti.W1p.gradient v y‖ ^ 2 =
        ∫ y in g_iso ⁻¹' E.domain, ‖TauCeti.W1p.gradient φ (planeToModel.symm y)‖ ^ 2 := by
      have h1 : (fun y ↦ ‖TauCeti.W1p.gradient v y‖ ^ 2) =ᵐ[volume.restrict Ω_M]
          fun y ↦ ‖TauCeti.W1p.gradient φ (planeToModel.symm y)‖ ^ 2 :=
        hg_ae.mono fun y hy ↦ by
          dsimp only; rw [hy]
          change ‖planeToModel (TauCeti.W1p.gradient φ (planeToModel.symm y))‖ ^ 2 = _
          rw [LinearIsometryEquiv.norm_map]
      simpa [hpre, g_iso] using integral_congr_ae h1
    rw [hc]
    exact planeToModel.symm.measurePreserving.setIntegral_preimage_emb
      planeToModel.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ ‖TauCeti.W1p.gradient φ x‖ ^ 2) E.domain
  have hpoinc := hCM v
  simp only [havg_v, sub_zero, ← Lp.eNorm_def] at hpoinc
  have htoR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_ne_top))
    hpoinc
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCM_nn, toReal_eNorm, hgrad_norm,
    hgrad, mul_one] at htoR
  rwa [hval_norm]

private lemma exists_w1p_of_contDiffOn_closure {E : HoledDomain} {u : R2 → ℝ}
    (hu : ContDiffOn ℝ 1 u (closure E.domain)) :
    ∃ U : TauCeti.W1p volume E.openDomain 2,
      TauCeti.W1p.value U =ᵐ[volume.restrict E.openDomain] u ∧
      TauCeti.W1p.gradient U =ᵐ[volume.restrict E.openDomain] ∇ u ∧
      ‖TauCeti.W1p.value U‖ ^ 2 = (∫ x in E.domain, u x ^ 2) ∧
      ‖TauCeti.W1p.gradient U‖ ^ 2 = (∫ x in E.domain, ‖fderiv ℝ u x‖ ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict (E.openDomain : Set R2)) := by
    rw [HoledDomain.openDomain_coe]
    exact isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (holedDomain_domain_subset_ball E)))
  obtain ⟨Mu, hMu⟩ :=
    ((isCompact_closure_holedDomain E).image_of_continuousOn hu.continuousOn.norm).bddAbove
  have hDfW_cl := hu.continuousOn_fderivWithin (uniqueDiffOn_closure_holedDomain E) le_rfl
  obtain ⟨Mdu, hMdu⟩ :=
    ((isCompact_closure_holedDomain E).image_of_continuousOn hDfW_cl.norm).bddAbove
  have hu_open : ContDiffOn ℝ 1 u E.openDomain :=
    hu.mono (by rw [HoledDomain.openDomain_coe]; exact subset_closure)
  have hu_meas : AEStronglyMeasurable u (volume.restrict E.openDomain) :=
    hu_open.continuousOn.aestronglyMeasurable E.openDomain.isOpen.measurableSet
  have hg_cont : ContinuousOn (∇ u) E.openDomain :=
    (InnerProductSpace.toDual ℝ R2).symm.continuous.comp_continuousOn
      (hu_open.continuousOn_fderiv_of_isOpen E.openDomain.isOpen le_rfl)
  have hg_meas : AEStronglyMeasurable (∇ u) (volume.restrict E.openDomain) :=
    hg_cont.aestronglyMeasurable E.openDomain.isOpen.measurableSet
  have hu_mem : MemLp u 2 (volume.restrict E.openDomain) :=
    MemLp.of_bound hu_meas (max Mu 0)
      ((ae_restrict_iff' E.openDomain.isOpen.measurableSet).mpr (.of_forall fun x hx ↦ by
        rw [HoledDomain.openDomain_coe] at hx
        exact (hMu (mem_image_of_mem (fun y ↦ ‖u y‖) (subset_closure hx))).trans (le_max_left _ _)))
  have hg_mem : MemLp (∇ u) 2 (volume.restrict E.openDomain) :=
    MemLp.of_bound hg_meas (max Mdu 0)
      ((ae_restrict_iff' E.openDomain.isOpen.measurableSet).mpr (.of_forall fun x hx ↦ by
        rw [HoledDomain.openDomain_coe] at hx
        rw [gradient, LinearIsometryEquiv.norm_map,
          ← fderivWithin_eq_fderiv_of_open E.isOpen_domain subset_closure hx]
        exact (hMdu (mem_image_of_mem (fun y ↦ ‖fderivWithin ℝ u (closure E.domain) y‖)
          (subset_closure hx))).trans (le_max_left _ _)))
  obtain ⟨U, hv_ae, hg_ae⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hu_open hu_mem hg_mem
  refine ⟨U, hv_ae, hg_ae, ?_, ?_⟩
  · rw [lp_two_norm_sq (TauCeti.W1p.value U), setIntegral_openDomain E]
    exact integral_congr_ae (((ae_openDomain_iff E _ _).mp hv_ae).mono fun x hx ↦ by
      dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
  · rw [lp_two_norm_sq (TauCeti.W1p.gradient U), setIntegral_openDomain E]
    exact integral_congr_ae (((ae_openDomain_iff E _ _).mp hg_ae).mono fun x hx ↦ by
      dsimp only; rw [hx, gradient, LinearIsometryEquiv.norm_map])

/-- Unconditional nonnegativity `0 ≤ E.poincareConstant` of the Sobolev Poincaré constant
`(1.4)`. -/
theorem HoledDomain.poincareConstant_nonneg (E : HoledDomain) : 0 ≤ E.poincareConstant := by
  let L : R2 →L[ℝ] ℝ := reCLM.comp planeToComplex.toContinuousLinearMap
  let m := (∫ x in E.domain, L x) / volume.real E.domain
  let ψ : R2 → ℝ := fun x ↦ L x - m
  have hψ_smooth : ContDiff ℝ ⊤ ψ := L.contDiff.sub contDiff_const
  have hfin : volume E.domain ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (holedDomain_domain_subset_ball E))
  have hψ_mean : (∫ x in E.domain, ψ x) = 0 := by
    dsimp only [ψ]
    rw [integral_sub (integrableOn_holedDomain_of_continuousOn L.continuous.continuousOn)
        (integrableOn_const (C := m) (hs := hfin)), setIntegral_const, smul_eq_mul, mul_comm,
      div_mul_cancel₀ _ (holedDomain_volume_pos E).ne', sub_self]
  have hψ_grad : ∀ x, ‖fderiv ℝ ψ x‖ = 1 := fun x ↦ by
    rw [(L.hasFDerivAt.sub_const m).fderiv]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [one_mul]; exact (abs_re_le_norm _).trans_eq (LinearIsometryEquiv.norm_map _ _)) ?_
    have h1 := ContinuousLinearMap.le_opNorm L (planeToComplex.symm 1)
    have hn : ‖planeToComplex.symm (1 : ℂ)‖ = 1 := by simp
    have hl : L (planeToComplex.symm 1) = 1 := by simp [L]
    rwa [hn, mul_one, hl, norm_one] at h1
  let V := volume.real E.domain; have hV_pos : 0 < V := holedDomain_volume_pos E
  let c := (Real.sqrt V)⁻¹; have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hV_pos)
  have hc_sq : c ^ 2 = V⁻¹ := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt hV_pos.le]
  let φ_fn : R2 → ℝ := fun x ↦ c * ψ x
  have hφ_grad : (∫ x in E.domain, ‖fderiv ℝ φ_fn x‖ ^ 2) = 1 := by
    have hpt : EqOn (fun x ↦ ‖fderiv ℝ φ_fn x‖ ^ 2) (fun _ ↦ c ^ 2) E.domain := fun x _ ↦ by
      change ‖fderiv ℝ (c • ψ) x‖ ^ 2 = c ^ 2
      rw [fderiv_const_smul (hψ_smooth.differentiable (by simp) x) c, norm_smul,
        Real.norm_of_nonneg hc_pos.le, hψ_grad x, mul_one]
    rw [setIntegral_congr_fun (measurableSet_holedDomain E) hpt, setIntegral_const, smul_eq_mul,
      mul_comm, hc_sq, inv_mul_cancel₀ hV_pos.ne']
  obtain ⟨Φ, hv_ae, _, _, hgrad_sq⟩ := exists_w1p_of_contDiffOn_closure (E := E)
    ((contDiff_const.mul hψ_smooth).of_le le_top).contDiffOn
  have hΦ_grad : ‖TauCeti.W1p.gradient Φ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hgrad_sq, hφ_grad, one_pow]
  have hΦ_mean : (∫ x in E.domain, TauCeti.W1p.value Φ x) = 0 := by
    calc ∫ x in E.domain, TauCeti.W1p.value Φ x
        = ∫ x in E.domain, φ_fn x := integral_congr_ae ((ae_openDomain_iff E _ _).mp hv_ae)
      _ = c * ∫ x in E.domain, ψ x := integral_const_mul c ψ
      _ = 0 := by rw [hψ_mean, mul_zero]
  rw [E.poincareConstant_def]
  exact (norm_nonneg _).trans (le_csSup (bddAbove_poincare_w1p_set E) ⟨Φ, hΦ_grad, hΦ_mean, rfl⟩)

/-- **Unconditional Poincaré `L²` inequality** on `E.domain`: for any `C¹` function `u` on
`closure E.domain` with zero mean `∫_E u = 0`,
`∫_E u² ≤ E.poincareConstant ^ 2 * ∫_E ‖fderiv ℝ u‖ ^ 2`. -/
theorem poincare_l2_le_of_zero_mean {E : HoledDomain} {u : R2 → ℝ}
    (hu : ContDiffOn ℝ 1 u (closure E.domain)) (hmean : (∫ x in E.domain, u x) = 0) :
    ∫ x in E.domain, u x ^ 2 ≤ E.poincareConstant ^ 2 * ∫ x in E.domain, ‖fderiv ℝ u x‖ ^ 2 := by
  classical
  let D := ∫ x in E.domain, ‖fderiv ℝ u x‖ ^ 2
  have hD_nn : 0 ≤ D := setIntegral_nonneg (measurableSet_holedDomain E) fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · have hD_zero : ∫ x in E.domain, ‖fderiv ℝ u x‖ ^ 2 = 0 := hD0.symm
    have hDf_cont : ContinuousOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) E.domain :=
      (((hu.mono subset_closure).continuousOn_fderivWithin
        E.isOpen_domain.uniqueDiffOn le_rfl).congr
        fun _ hx ↦ (fderivWithin_of_mem_nhds (E.isOpen_domain.mem_nhds hx)).symm).norm.pow 2
    have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrableOn_fderiv_norm_sq hu)).mp hD_zero
    have hDf_all_zero : ∀ x ∈ E.domain, fderiv ℝ u x = 0 := fun _ hx ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp
        (Measure.eqOn_open_of_ae_eq hae_zero E.isOpen_domain hDf_cont continuousOn_const hx))
    have hu_diff : ∀ x ∈ E.domain, HasFDerivAt u (0 : R2 →L[ℝ] ℝ) x := fun x hx ↦ by
      have hd := (((hu.mono subset_closure).differentiableOn one_ne_zero x hx).differentiableAt
        (E.isOpen_domain.mem_nhds hx)).hasFDerivAt
      rwa [hDf_all_zero x hx] at hd
    obtain ⟨x₀, hx₀⟩ : E.domain.Nonempty := ⟨polarPt E.z₀ (E.r₀ - E.d / 4) 0,
      holedDomain_half_outer_collar_subset E (polarPt_mem_annulusSet
        (by linarith [E.hd_pos, E.hr₀_ge]) ⟨by linarith [E.hd_pos], by linarith [E.hd_pos]⟩ 0)⟩
    let S := {x ∈ E.domain | u x = u x₀}
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]; intro x hx
      obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp E.isOpen_domain x hx.1
      refine Filter.mem_of_superset (Metric.ball_mem_nhds x hρ_pos) fun y hy ↦ ⟨hball hy, ?_⟩
      have hle0 := (convex_ball x ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz ↦ (hu_diff z (hball hz)).hasFDerivWithinAt) (C := 0)
        (fun _ _ ↦ by simp) (Metric.mem_ball_self hρ_pos) hy
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle0; exact hle0.trans hx.2
    have hC_open : IsOpen (E.domain \ S) := by
      have heq : E.domain \ S = {x ∈ E.domain | u x ≠ u x₀} := by ext x; simp [S]
      rw [heq]; exact (hu.continuousOn.mono subset_closure).isOpen_inter_preimage
        E.isOpen_domain isClosed_singleton.isOpen_compl
    have hsub_S : E.domain ⊆ S := by
      rcases (isPreconnected_iff_subset_of_disjoint.mp (isPreconnected_holedDomain E))
          S (E.domain \ S) hS_open hC_open (fun x hx ↦ by by_cases h : x ∈ S <;> simp [h, hx])
          (by ext x; simp [S]; tauto) with h | h
      · exact h
      · exfalso; have := h hx₀; simp [S] at this
    have hu_const : ∀ x ∈ E.domain, u x = u x₀ := fun _ hx ↦ (hsub_S hx).2
    have hint_const : ∫ x in E.domain, u x = u x₀ * volume.real E.domain := by
      rw [setIntegral_congr_fun (measurableSet_holedDomain E) hu_const, setIntegral_const,
        smul_eq_mul, mul_comm]
    rw [hmean] at hint_const
    have hux₀ : u x₀ = 0 :=
      (mul_eq_zero.mp hint_const.symm).resolve_right (holedDomain_volume_pos E).ne'
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ by rw [hu_const x hx, hux₀]; norm_num),
      hD_zero]; norm_num
  · let c : ℝ := (Real.sqrt D)⁻¹; have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hD_pos)
    have hc_sq : c ^ 2 = D⁻¹ := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt hD_nn]
    let φ_fn : R2 → ℝ := fun x ↦ c * u x
    have hφ_grad : (∫ x in E.domain, ‖fderiv ℝ φ_fn x‖ ^ 2) = 1 := by
      have hpt : EqOn (fun x ↦ ‖fderiv ℝ φ_fn x‖ ^ 2)
          (fun x ↦ c ^ 2 * ‖fderiv ℝ u x‖ ^ 2) E.domain := fun x hx ↦ by
        have hdiff := (((hu.mono subset_closure).differentiableOn one_ne_zero x hx).differentiableAt
          (E.isOpen_domain.mem_nhds hx))
        change ‖fderiv ℝ (c • u) x‖ ^ 2 = c ^ 2 * ‖fderiv ℝ u x‖ ^ 2
        rw [fderiv_const_smul hdiff c, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
      rw [setIntegral_congr_fun (measurableSet_holedDomain E) hpt, integral_const_mul, hc_sq,
        inv_mul_cancel₀ hD_pos.ne']
    obtain ⟨Φ, hv_ae, _, hval_sq, hgrad_sq⟩ :=
      exists_w1p_of_contDiffOn_closure (E := E) (hu.const_smul c)
    simp only [smul_eq_mul] at hv_ae hval_sq hgrad_sq
    have hΦ_grad : ‖TauCeti.W1p.gradient Φ‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hgrad_sq, hφ_grad, one_pow]
    have hΦ_mean : (∫ x in E.domain, TauCeti.W1p.value Φ x) = 0 := by
      calc ∫ x in E.domain, TauCeti.W1p.value Φ x
          = ∫ x in E.domain, (c * u x) := integral_congr_ae ((ae_openDomain_iff E _ _).mp hv_ae)
        _ = c * ∫ x in E.domain, u x := integral_const_mul c u
        _ = 0 := by rw [hmean, mul_zero]
    have hle : ‖TauCeti.W1p.value Φ‖ ≤ E.poincareConstant := by
      rw [E.poincareConstant_def]
      exact le_csSup (bddAbove_poincare_w1p_set E) ⟨Φ, hΦ_grad, hΦ_mean, rfl⟩
    have hsq_le : c ^ 2 * ∫ x in E.domain, u x ^ 2 ≤ E.poincareConstant ^ 2 := by
      rw [← integral_const_mul]; simp_rw [← mul_pow]
      rw [← hval_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hc_sq] at hsq_le
    calc ∫ x in E.domain, u x ^ 2 = D * (D⁻¹ * ∫ x in E.domain, u x ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ hD_pos.ne', one_mul]
      _ ≤ D * E.poincareConstant ^ 2 := mul_le_mul_of_nonneg_left hsq_le hD_pos.le
      _ = E.poincareConstant ^ 2 * ∫ x in E.domain, ‖fderiv ℝ u x‖ ^ 2 := by ring

end Papers.arxiv_1906_09110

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

public import Papers.arxiv_1906_09110.AnnulusGreenRepresentation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# Exterior-Collar Neumann Green's Representation and Boundary-Circle Repair

This module formalizes Proposition 5.10 (`prop15`, lines 1062–1070 of `holder1906.tex`) of
Cañulef-Aguilar and Henao (`arXiv:1906.09110`) for functions supported near the exterior circle
`∂B_{r₀}` (`r₀ = R + d`) of `Ω = annulusSet 0 R r₀`, together with a public counterexample
refuting the literal printed `∂B_R` display in the source text.

## Main declarations

* `Papers.arxiv_1906_09110.annulus_neumann_green_repr_outer`: repaired Proposition 5.10
  (`prop15`), representing `u = ζ v` on `Ω` via its Neumann trace on `∂B_{R+d}` and volume
  Laplacian against `neumannGreenKernel (R + d)`.
* `Papers.arxiv_1906_09110.annulus_neumann_green_repr_outer_printed_false`: public counterexample
  refuting the literal printed `∂B_R` / `neumannGreenKernel R` display in `holder1906.tex`,
  line 1065.

## Source correspondence

* Section 5.4, Proposition 5.10 (`prop15`, lines 1062–1070 of `holder1906.tex`)

## Formalization notes

* Line 1065 of `holder1906.tex` prints `\int_{\partial B_R}` and the `B_R` corrector `\phi^x`
  instead of `\int_{\partial B_{R+d}}` and the `B_{R+d}` corrector (which Proposition 5.11 right
  below uses on `\partial B_{r_0}` with `r_0 = R + d`). We refute the literal display in
  `annulus_neumann_green_repr_outer_printed_false` and prove the repaired formula in
  `annulus_neumann_green_repr_outer`. See `README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped ContDiff Gradient Interval NNReal RealInnerProductSpace Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-! ### Hoisted Smooth Outer-Collar Cutoffs and Truncated Green Identity -/

private noncomputable def outerSmoothSq (r₀ ε s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - (r₀ - 2 * ε) ^ 2) / ((r₀ - ε) ^ 2 - (r₀ - 2 * ε) ^ 2))

private noncomputable def outerCollarRadial (r₀ ε r : ℝ) : ℝ :=
  outerSmoothSq r₀ ε (r ^ 2)

private noncomputable def outerCollarCutoff (r₀ ε : ℝ) (y : R2) : ℝ :=
  outerSmoothSq r₀ ε (‖y‖ ^ 2)

private noncomputable def outerCollarTrunc (R r₀ ε : ℝ) (u : R2 → ℝ) : R2 → ℝ :=
  (annulusSet 0 R r₀).indicator (fun y ↦ outerCollarCutoff r₀ ε y * u y)

private lemma outerCollarCutoff_props {r₀ ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε < r₀) :
    ContDiff ℝ ∞ (outerSmoothSq r₀ ε) ∧
    ContDiff ℝ ∞ (outerCollarRadial r₀ ε) ∧
    ContDiff ℝ ∞ (outerCollarCutoff r₀ ε) ∧
    (∀ r ≤ r₀ - 2 * ε, 0 ≤ r → outerCollarRadial r₀ ε r = 1) ∧
    (∀ r ≥ r₀ - ε, outerCollarRadial r₀ ε r = 0) ∧
    deriv (outerCollarRadial r₀ ε) (r₀ - 2 * ε) = 0 ∧
    deriv (outerCollarRadial r₀ ε) (r₀ - ε) = 0 ∧
    (∀ r > 0, deriv (outerCollarRadial r₀ ε) r ≤ 0) ∧
    (∫ r in (r₀ - 2 * ε)..(r₀ - ε), deriv (outerCollarRadial r₀ ε) r = -1) := by
  have hab_sq : (r₀ - 2 * ε) ^ 2 < (r₀ - ε) ^ 2 := by nlinarith
  have hρ_cd : ContDiff ℝ ∞ (outerSmoothSq r₀ ε) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  have hχ_cd : ContDiff ℝ ∞ (outerCollarRadial r₀ ε) := hρ_cd.comp (contDiff_id.pow 2)
  have hη_cd : ContDiff ℝ ∞ (outerCollarCutoff r₀ ε) := by
    have heq : outerCollarCutoff r₀ ε = fun z : R2 ↦ outerSmoothSq r₀ ε ⟪z, z⟫_ℝ :=
      funext fun z ↦ by simp [outerCollarCutoff]
    rw [heq]; exact hρ_cd.comp (ContDiff.inner ℝ contDiff_id contDiff_id)
  have hχ_one : ∀ r ≤ r₀ - 2 * ε, 0 ≤ r → outerCollarRadial r₀ ε r = 1 := fun r hr hr0 ↦ by
    rw [outerCollarRadial, outerSmoothSq,
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)),
      sub_zero]
  have hχ_zero : ∀ r ≥ r₀ - ε, outerCollarRadial r₀ ε r = 0 := fun r hr ↦ by
    rw [outerCollarRadial, outerSmoothSq,
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by nlinarith)),
      sub_self]
  have hχ_da : deriv (outerCollarRadial r₀ ε) (r₀ - 2 * ε) = 0 := by
    have hlim : Tendsto (deriv (outerCollarRadial r₀ ε)) (𝓝[<] (r₀ - 2 * ε)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : 0 < r₀ - 2 * ε)] with r hr
        have hev_r : outerCollarRadial r₀ ε =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs; exact hχ_one s hs.2.le hs.1.le
        simp [hev_r.deriv_eq])
    have : NeBot (𝓝[<] (r₀ - 2 * ε)) := nhdsLT_neBot (r₀ - 2 * ε)
    exact tendsto_nhds_unique
      (((hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv
        le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hχ_db : deriv (outerCollarRadial r₀ ε) (r₀ - ε) = 0 := by
    have hlim : Tendsto (deriv (outerCollarRadial r₀ ε)) (𝓝[>] (r₀ - ε)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hev_r : outerCollarRadial r₀ ε =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hr)] with s hs; exact hχ_zero s (le_of_lt hs)
        simp [hev_r.deriv_eq])
    have : NeBot (𝓝[>] (r₀ - ε)) := nhdsGT_neBot (r₀ - ε)
    exact tendsto_nhds_unique
      (((hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv
        le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hχ_anti_pos : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ →
      outerCollarRadial r₀ ε r₂ ≤ outerCollarRadial r₀ ε r₁ := fun r₁ r₂ hr1 hr12 ↦ by
    rw [outerCollarRadial, outerCollarRadial, outerSmoothSq, outerSmoothSq]
    linarith [Real.smoothTransition.monotone
      (a := (r₁ ^ 2 - (r₀ - 2 * ε) ^ 2) / ((r₀ - ε) ^ 2 - (r₀ - 2 * ε) ^ 2))
      (b := (r₂ ^ 2 - (r₀ - 2 * ε) ^ 2) / ((r₀ - ε) ^ 2 - (r₀ - 2 * ε) ^ 2))
      (div_le_div_of_nonneg_right (by nlinarith) (by linarith))]
  have hχ'_np : ∀ r > 0, deriv (outerCollarRadial r₀ ε) r ≤ 0 := fun r hr ↦ by
    have hd : Differentiable ℝ (outerCollarRadial r₀ ε) :=
      (hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero
    refine le_of_tendsto (hd r).hasDerivAt.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    exact smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs_pos.le)
      (sub_nonpos.mpr (hχ_anti_pos r (r + s) hr.le (by linarith)))
  have hχ_int : ∫ r in (r₀ - 2 * ε)..(r₀ - ε), deriv (outerCollarRadial r₀ ε) r = -1 := by
    have hd : ∀ r ∈ Set.uIcc (r₀ - 2 * ε) (r₀ - ε),
        HasDerivAt (outerCollarRadial r₀ ε) (deriv (outerCollarRadial r₀ ε) r) r := fun r _ ↦
      ((hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero r).hasDerivAt
    have hci : IntervalIntegrable (deriv (outerCollarRadial r₀ ε)) volume
        (r₀ - 2 * ε) (r₀ - ε) :=
      ((hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv
        le_rfl).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci,
      hχ_one (r₀ - 2 * ε) le_rfl (by linarith), hχ_zero (r₀ - ε) le_rfl, zero_sub]
  exact ⟨hρ_cd, hχ_cd, hη_cd, hχ_one, hχ_zero, hχ_da, hχ_db, hχ'_np, hχ_int⟩

private lemma outerCollarTrunc_green_eq {R d ε : ℝ} (hR : 0 < R) (hd : 0 < d) (hε : 0 < ε)
    (h2ε_d4 : 2 * ε < d / 4) {x : R2} (hx : x ∈ annulusSet 0 R (R + d))
    (h2ε_x : (‖x‖ + (R + d)) / 2 < R + d - 2 * ε)
    {v : R2 → ℝ} (hv_harm : HarmonicOnNhd v (annulusSet 0 R (R + d)))
    (hv_c1 : ContDiffOn ℝ 1 v (closure (annulusSet 0 R (R + d))))
    {ζ : R2 → ℝ} (hζ_cd : ContDiff ℝ 2 ζ)
    (hζ_zero : ∀ y, ‖y‖ ≤ R + d / 3 → ζ y = 0)
    (hζ_one : ∀ y, R + 2 * d / 3 ≤ ‖y‖ → ζ y = 1) :
    let r₀ : ℝ := R + d
    let Ω := annulusSet (0 : R2) R r₀
    let u : R2 → ℝ := fun y ↦ ζ y * v y;
    -(u x) + (Real.pi * r₀ ^ 2)⁻¹ * (∫ y in Ω, outerCollarCutoff r₀ ε y * u y) =
      (∫ τ in (-Real.pi)..Real.pi, ∫ r in (r₀ - 2 * ε)..(r₀ - ε),
        deriv (outerCollarRadial r₀ ε) r * collarFluxIntegrand r₀ x Ω u (r, τ)) +
      ∫ y in Ω, Δ u y * neumannGreenKernel r₀ x y := by
  dsimp only
  have hr₀_pos : 0 < R + d := by positivity
  obtain ⟨hρ_cd, hχ_cd, hη_cd, hχ_one, hχ_zero, hχ_da, hχ_db, _, _⟩ :=
    outerCollarCutoff_props (r₀ := R + d) hε (by linarith)
  have hx_mem := hx; rw [mem_annulusSet_iff, dist_zero_right] at hx_mem
  have hu_c1_cl : ContDiffOn ℝ 1 (fun y ↦ ζ y * v y) (closure (annulusSet 0 R (R + d))) :=
    ((hζ_cd.of_le (by norm_num)).contDiffOn).mul hv_c1
  have hu_cd2_Ω : ContDiffOn ℝ 2 (fun y ↦ ζ y * v y) (annulusSet 0 R (R + d)) :=
    hζ_cd.contDiffOn.mul (harmonicOnNhd_contDiffOn_nat 2 (isOpen_annulusSet 0 R (R + d)) hv_harm)
  have hΔu_zero_out : ∀ y, R + 2 * d / 3 < ‖y‖ → ‖y‖ < R + d →
      Δ (fun q ↦ ζ q * v q) y = 0 := fun y hy1 hy2 ↦ by
    have hy_Ω : y ∈ annulusSet (0 : R2) R (R + d) :=
      mem_annulusSet_iff.mpr ⟨by rw [dist_zero_right]; linarith, by rwa [dist_zero_right]⟩
    have hev : (fun q ↦ ζ q * v q) =ᶠ[𝓝 y] v := by
      filter_upwards [(isOpen_annulusSet 0 (R + 2 * d / 3) (R + d)).mem_nhds
        (mem_annulusSet_iff.mpr ⟨by rwa [dist_zero_right], by rwa [dist_zero_right]⟩)] with z hz
      rw [mem_annulusSet_iff, dist_zero_right] at hz; simp [hζ_one z hz.1.le]
    rw [laplacian_eq_of_eventuallyEq hev, (hv_harm y hy_Ω).2.self_of_nhds, Pi.zero_apply]
  have hw_zero_in : ∀ y, ‖y‖ < R + d / 3 →
      outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q) y = 0 := fun y hy ↦ by
    rw [outerCollarTrunc]
    by_cases hyΩ : y ∈ annulusSet (0 : R2) R (R + d)
    · rw [Set.indicator_of_mem hyΩ, hζ_zero y hy.le, zero_mul, mul_zero]
    · exact Set.indicator_of_notMem hyΩ _
  have hw_zero_out : ∀ y, R + d - ε < ‖y‖ →
      outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q) y = 0 := fun y hy ↦ by
    rw [outerCollarTrunc]
    by_cases hyΩ : y ∈ annulusSet (0 : R2) R (R + d)
    · rw [Set.indicator_of_mem hyΩ]
      have h0 : outerCollarCutoff (R + d) ε y = 0 := hχ_zero ‖y‖ hy.le
      rw [h0, zero_mul]
    · exact Set.indicator_of_notMem hyΩ _
  have hw_cd : ContDiff ℝ 2 (outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q)) := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy1 : ‖y‖ < R + d / 3
    · exact contDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy1] with z hz
        exact hw_zero_in z hz)
    · by_cases hy2 : R + d - ε < ‖y‖
      · exact contDiffAt_const.congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy2] with z hz
          exact hw_zero_out z hz)
      · have hyΩ : y ∈ annulusSet (0 : R2) R (R + d) :=
          mem_annulusSet_iff.mpr ⟨by rw [dist_zero_right]; linarith,
            by rw [dist_zero_right]; linarith⟩
        have hev : outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q) =ᶠ[𝓝 y]
            fun z ↦ outerCollarCutoff (R + d) ε z * (ζ z * v z) := by
          filter_upwards [(isOpen_annulusSet 0 R (R + d)).mem_nhds hyΩ] with z hz
          exact Set.indicator_of_mem hz _
        exact (((hη_cd.contDiffAt.of_le (by simp)).mul
          (hu_cd2_Ω.contDiffAt
            ((isOpen_annulusSet 0 R (R + d)).mem_nhds hyΩ)))).congr_of_eventuallyEq hev
  have hw_supp : Function.support (outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q)) ⊆
      Metric.closedBall (0 : R2) (R + d - ε / 2) \ Metric.ball 0 (R + d / 6) := by
    intro y hy; rw [Function.mem_support] at hy
    refine ⟨Metric.mem_closedBall.mpr ?_, fun hb ↦ hy ?_⟩
    · rw [dist_zero_right]
      have : ‖y‖ ≤ R + d - ε := by by_contra hgt; push Not at hgt; exact hy (hw_zero_out y hgt)
      linarith
    · rw [Metric.mem_ball, dist_zero_right] at hb; exact hw_zero_in y (by linarith)
  have hw_cpt : HasCompactSupport (outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q)) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall 0 (R + d - ε / 2)).diff isOpen_ball) hw_supp
  have hx_inv_notMem : sphereInversion (R + d) x ∉
      tsupport (outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q)) := by
    intro hm
    have hm' := closure_minimal hw_supp (isClosed_closedBall.sdiff isOpen_ball) hm
    have hinv_norm : R + d < ‖sphereInversion (R + d) x‖ := by
      rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : (R + d) ^ 2 / ‖x‖ ^ 2 * ‖x‖ = (R + d) ^ 2 / ‖x‖ := by
        field_simp [(by linarith [hx_mem.1] : 0 < ‖x‖).ne']
      rw [h1, lt_div_iff₀ (by linarith [hx_mem.1])]; nlinarith [hx_mem.2]
    have hle := Metric.mem_closedBall.mp hm'.1
    rw [dist_zero_right] at hle; linarith
  have hwx : outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q) x = ζ x * v x := by
    rw [outerCollarTrunc, Set.indicator_of_mem hx]
    have hηx : outerCollarCutoff (R + d) ε x = 1 :=
      hχ_one ‖x‖ (by linarith [hx_mem.2]) (norm_nonneg x)
    rw [hηx, one_mul]
  have hint_w : (∫ y, outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q) y) =
      ∫ y in annulusSet 0 R (R + d), outerCollarCutoff (R + d) ε y * (ζ y * v y) := by
    rw [outerCollarTrunc, integral_indicator (isOpen_annulusSet 0 R (R + d)).measurableSet]
  have hgreen := green_identity_compact_support hr₀_pos hw_cd hw_cpt hx_inv_notMem
  rw [hwx, hint_w] at hgreen
  have hAε_sub_Ω : annulusSet (0 : R2) (R + d - 2 * ε) (R + d - ε) ⊆
      annulusSet 0 R (R + d) := fun y hy ↦ by
    rw [mem_annulusSet_iff, dist_zero_right] at hy ⊢
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hnull_spheres :
      volume ({y : R2 | ‖y‖ = R + d - 2 * ε} ∪ {y : R2 | ‖y‖ = R + d - ε}) = 0 := by
    have hs1 : {y : R2 | ‖y‖ = R + d - 2 * ε} = Metric.sphere 0 (R + d - 2 * ε) := by
      ext y; simp only [Set.mem_ofPred, Metric.mem_sphere, dist_zero_right]
    have hs2 : {y : R2 | ‖y‖ = R + d - ε} = Metric.sphere 0 (R + d - ε) := by
      ext y; simp only [Set.mem_ofPred, Metric.mem_sphere, dist_zero_right]
    rw [hs1, hs2]
    exact measure_union_null (Measure.addHaar_sphere volume 0 (R + d - 2 * ε))
      (Measure.addHaar_sphere volume 0 (R + d - ε))
  have h_ae_eq : (fun y ↦ Δ (outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q)) y *
      neumannGreenKernel (R + d) x y) =ᵐ[volume]
      fun y ↦ (annulusSet 0 (R + d - 2 * ε) (R + d - ε)).indicator
        (fun z ↦ Δ (fun q ↦ outerCollarCutoff (R + d) ε q * (ζ q * v q)) z *
          neumannGreenKernel (R + d) x z) y +
        (annulusSet 0 R (R + d)).indicator
          (fun z ↦ Δ (fun q ↦ ζ q * v q) z * neumannGreenKernel (R + d) x z) y := by
    filter_upwards [compl_mem_ae_iff.mpr hnull_spheres] with y hy
    simp only [mem_compl_iff, mem_union, Set.mem_ofPred, not_or] at hy
    rcases lt_or_gt_of_ne hy.1 with hlt1 | hgt1
    · have hnotA : y ∉ annulusSet (0 : R2) (R + d - 2 * ε) (R + d - ε) := fun h ↦ by
        rw [mem_annulusSet_iff, dist_zero_right] at h; linarith
      rw [Set.indicator_of_notMem hnotA, zero_add]
      by_cases hyΩ : y ∈ annulusSet (0 : R2) R (R + d)
      · have hev : outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q) =ᶠ[𝓝 y]
            fun q ↦ ζ q * v q := by
          filter_upwards [((isOpen_annulusSet 0 R (R + d)).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hyΩ, hlt1⟩] with z ⟨hzΩ, hzlt⟩
          rw [outerCollarTrunc, Set.indicator_of_mem hzΩ]
          have h1 : outerCollarCutoff (R + d) ε z = 1 := hχ_one ‖z‖ hzlt.le (norm_nonneg z)
          rw [h1, one_mul]
        rw [Set.indicator_of_mem hyΩ, laplacian_eq_of_eventuallyEq hev]
      · have hy_le : ‖y‖ ≤ R := by
          by_contra hgt; push Not at hgt
          exact hyΩ (mem_annulusSet_iff.mpr ⟨by rwa [dist_zero_right],
            by rw [dist_zero_right]; linarith⟩)
        have hev : outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q) =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
            (by linarith : ‖y‖ < R + d / 3)] with z hz
          exact hw_zero_in z hz
        rw [Set.indicator_of_notMem hyΩ, laplacian_eq_of_eventuallyEq hev,
          TauCeti.laplacian_eq_traceL]; simp
    · rcases lt_or_gt_of_ne hy.2 with hlt2 | hgt2
      · have hyA : y ∈ annulusSet (0 : R2) (R + d - 2 * ε) (R + d - ε) :=
          mem_annulusSet_iff.mpr ⟨by rwa [dist_zero_right], by rwa [dist_zero_right]⟩
        have hyΩ : y ∈ annulusSet (0 : R2) R (R + d) := hAε_sub_Ω hyA
        have hev : outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q) =ᶠ[𝓝 y]
            fun q ↦ outerCollarCutoff (R + d) ε q * (ζ q * v q) := by
          filter_upwards [(isOpen_annulusSet 0 R (R + d)).mem_nhds hyΩ] with z hz
          exact Set.indicator_of_mem hz _
        rw [Set.indicator_of_mem hyA, Set.indicator_of_mem hyΩ, laplacian_eq_of_eventuallyEq hev,
          hΔu_zero_out y (by linarith) (by linarith), zero_mul, add_zero]
      · have hw0 : Δ (outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q)) y = 0 := by
          have hev : outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q) =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt2] with z hz
            exact hw_zero_out z hz
          rw [laplacian_eq_of_eventuallyEq hev, TauCeti.laplacian_eq_traceL]; simp
        have hnotA : y ∉ annulusSet (0 : R2) (R + d - 2 * ε) (R + d - ε) := fun h ↦ by
          rw [mem_annulusSet_iff, dist_zero_right] at h; linarith
        rw [hw0, zero_mul, Set.indicator_of_notMem hnotA, zero_add]
        by_cases hyΩ : y ∈ annulusSet (0 : R2) R (R + d)
        · rw [Set.indicator_of_mem hyΩ]
          rw [mem_annulusSet_iff, dist_zero_right] at hyΩ
          rw [hΔu_zero_out y (by linarith) hyΩ.2, zero_mul]
        · rw [Set.indicator_of_notMem hyΩ]
  have hcollar_cont : ContinuousOn
      (fun z ↦ Δ (fun q ↦ outerCollarCutoff (R + d) ε q * (ζ q * v q)) z *
        neumannGreenKernel (R + d) x z)
      (Metric.closedBall 0 (R + d - ε) \ Metric.ball 0 (R + d - 2 * ε)) := by
    have hsub_Ω : Metric.closedBall (0 : R2) (R + d - ε) \ Metric.ball 0 (R + d - 2 * ε) ⊆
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
    have hzx : z ≠ x := fun h ↦ by have := congrArg norm h; linarith [hz.2, hx_mem.2]
    have hzi : z ≠ sphereInversion (R + d) x := fun h ↦ by
      have hn := congrArg norm h
      rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)] at hn
      have h1 : (R + d) ^ 2 / ‖x‖ ^ 2 * ‖x‖ = (R + d) ^ 2 / ‖x‖ := by
        field_simp [(by linarith [hx_mem.1] : 0 < ‖x‖).ne']
      rw [h1] at hn
      have : R + d < (R + d) ^ 2 / ‖x‖ := by
        rw [lt_div_iff₀ (by linarith [hx_mem.1])]; nlinarith [hx_mem.2]
      linarith [hz.1]
    exact (contDiffAt_neumannGreenKernel (n := 1) hzx hzi).continuousAt.continuousWithinAt
  have hAε_int : Integrable ((annulusSet 0 (R + d - 2 * ε) (R + d - ε)).indicator
      (fun z ↦ Δ (fun q ↦ outerCollarCutoff (R + d) ε q * (ζ q * v q)) z *
        neumannGreenKernel (R + d) x z)) := by
    rw [integrable_indicator_iff (isOpen_annulusSet 0 (R + d - 2 * ε) (R + d - ε)).measurableSet]
    refine (hcollar_cont.integrableOn_compact
      ((isCompact_closedBall 0 (R + d - ε)).diff isOpen_ball)).mono_set (fun z hz ↦ ?_)
    rw [mem_annulusSet_iff, dist_zero_right] at hz
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.2.le),
      fun hb ↦ by rw [Metric.mem_ball, dist_zero_right] at hb; linarith [hz.1]⟩
  have hΔw_int : Integrable (fun y ↦
      Δ (outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q)) y *
        neumannGreenKernel (R + d) x y) := by
    have hfund_i : Integrable (fun y : R2 ↦
        Δ (outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q)) y *
          fundamentalSolution2D (y - x)) := by
      have hi := TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub
        (hw_cd.comp planeToComplex.symm.contDiff)
        (hw_cpt.comp_homeomorph planeToComplex.symm.toHomeomorph) (planeToComplex x)
      exact ((planeToComplex.measurePreserving.integrable_comp_emb
        planeToComplex.toHomeomorph.measurableEmbedding).mpr hi).congr (ae_of_all _ fun y ↦ by
          dsimp only [Function.comp_apply]
          rw [congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right planeToComplex.symm
              (outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q))) (planeToComplex y),
            Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, ← map_sub,
            ← fundamentalSolution2D_eq_planarNewtonianKernel])
    obtain ⟨ψ, hψ_cd, _, hψ_one, hψ_cpt, hψ_supp⟩ :=
      hw_cpt.isCompact.exists_contDiff_cutoff (U := {sphereInversion (R + d) x}ᶜ)
        isOpen_compl_singleton
        (fun y hy h_mem ↦ hx_inv_notMem ((Set.mem_singleton_iff.mp h_mem) ▸ hy))
    have hcorr_i : Integrable (fun y ↦
        Δ (outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q)) y *
          neumannCorrector (R + d) x y) := by
      have hφ_c : Continuous (fun y ↦ ψ y * neumannCorrector (R + d) x y) := by
        rw [continuous_iff_continuousAt]; intro y
        by_cases hyU : y ∈ ({sphereInversion (R + d) x}ᶜ : Set R2)
        · exact hψ_cd.continuous.continuousAt.mul
            (contDiffAt_neumannCorrector (n := 1)
              (Set.mem_compl_singleton_iff.mp hyU)).continuousAt
        · have hy_not : y ∉ tsupport ψ := fun h ↦ hyU (hψ_supp h)
          exact (continuousAt_const (y := (0 : ℝ))).congr (by
            filter_upwards [isClosed_tsupport ψ |>.isOpen_compl.mem_nhds hy_not] with z hz
            rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
      refine ((hw_cd.continuous_laplacian.mul hφ_c).integrable_of_hasCompactSupport (μ := volume)
        hw_cpt.laplacian.mul_right).congr (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ tsupport (outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q))
      · have h1 : ψ y = 1 :=
          Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset (hψ_one hy)))
        simp only [Pi.mul_apply]; rw [h1, one_mul]
      · simp [image_eq_zero_of_notMem_tsupport
          (fun h ↦ hy (TauCeti.tsupport_laplacian_subset _ h))]
    exact (hfund_i.sub hcorr_i).congr
      (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply, neumannGreenKernel_def, mul_sub])
  have hΩ_Δ_int : Integrable ((annulusSet 0 R (R + d)).indicator
      (fun z ↦ Δ (fun q ↦ ζ q * v q) z * neumannGreenKernel (R + d) x z)) :=
    ((hΔw_int.congr h_ae_eq).sub hAε_int).congr (ae_of_all _ fun _ ↦ add_sub_cancel_left _ _)
  have hsplit_int : ∫ y, Δ (outerCollarTrunc R (R + d) ε (fun q ↦ ζ q * v q)) y *
      neumannGreenKernel (R + d) x y =
      (∫ y in annulusSet 0 (R + d - 2 * ε) (R + d - ε),
        Δ (fun q ↦ outerCollarCutoff (R + d) ε q * (ζ q * v q)) y *
          neumannGreenKernel (R + d) x y) +
      ∫ y in annulusSet 0 R (R + d),
        Δ (fun q ↦ ζ q * v q) y * neumannGreenKernel (R + d) x y := by
    rw [integral_congr_ae h_ae_eq, integral_add hAε_int hΩ_Δ_int,
      integral_indicator (isOpen_annulusSet 0 (R + d - 2 * ε) (R + d - ε)).measurableSet,
      integral_indicator (isOpen_annulusSet 0 R (R + d)).measurableSet]
  have hpolar_Aε : ∫ y in annulusSet 0 (R + d - 2 * ε) (R + d - ε),
      Δ (fun q ↦ outerCollarCutoff (R + d) ε q * (ζ q * v q)) y *
        neumannGreenKernel (R + d) x y =
      ∫ τ in (-Real.pi)..Real.pi, ∫ r in (R + d - 2 * ε)..(R + d - ε),
        deriv (outerCollarRadial (R + d) ε) r *
          collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d)) (fun q ↦ ζ q * v q) (r, τ) := by
    rw [setIntegral_annulusSet_zero_eq_polar (by linarith) (by linarith) hcollar_cont]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hlin : ContDiff ℝ 1 (fun s : ℝ ↦ circleParam 0 s τ) := by
      rw [funext fun s ↦ circleParam_zero_eq_smul s τ]; exact contDiff_id.smul contDiff_const
    have hmem_Ω_ray : ∀ r ∈ Icc (R + d - 2 * ε) (R + d - ε),
        circleParam 0 r τ ∈ annulusSet (0 : R2) R (R + d) := fun r hr ↦ by
      rw [mem_annulusSet_iff, dist_zero_right,
        mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 (by linarith [hr.1]) τ)]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hpoles_ray : ∀ r ∈ Icc (R + d - 2 * ε) (R + d - ε),
        circleParam 0 r τ ≠ x ∧ circleParam 0 r τ ≠ sphereInversion (R + d) x := fun r hr ↦ by
      have hn : ‖circleParam 0 r τ‖ = r :=
        mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 (by linarith [hr.1]) τ)
      have hinv_norm : R + d < ‖sphereInversion (R + d) x‖ := by
        rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 : (R + d) ^ 2 / ‖x‖ ^ 2 * ‖x‖ = (R + d) ^ 2 / ‖x‖ := by
          field_simp [(by linarith [hx_mem.1] : 0 < ‖x‖).ne']
        rw [h1, lt_div_iff₀ (by linarith [hx_mem.1])]; nlinarith [hx_mem.2]
      exact ⟨fun h ↦ by have := congrArg norm h; linarith [hr.1, hx_mem.2],
        fun h ↦ by have := congrArg norm h; linarith [hr.2]⟩
    have hf_ray_c1 : ContDiffOn ℝ 1 (fun r ↦ ζ (circleParam 0 r τ) * v (circleParam 0 r τ))
        (Icc (R + d - 2 * ε) (R + d - ε)) :=
      hu_c1_cl.comp hlin.contDiffOn fun r hr ↦ subset_closure (hmem_Ω_ray r hr)
    have hg_ray_c1 : ContDiffOn ℝ 1
        (fun r ↦ neumannGreenKernel (R + d) x (circleParam 0 r τ))
        (Icc (R + d - 2 * ε) (R + d - ε)) := fun r hr ↦
      ((contDiffAt_neumannGreenKernel (n := 1) (hpoles_ray r hr).1
        (hpoles_ray r hr).2).comp r hlin.contDiffAt).contDiffWithinAt
    have hray_dw_f : ∀ r ∈ Icc (R + d - 2 * ε) (R + d - ε),
        derivWithin (fun s ↦ ζ (circleParam 0 s τ) * v (circleParam 0 s τ))
          (Icc (R + d - 2 * ε) (R + d - ε)) r =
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
        (uniqueDiffOn_Icc (by linarith : R + d - 2 * ε < R + d - ε) r hr)
    have hray_dw_g : ∀ r ∈ Icc (R + d - 2 * ε) (R + d - ε),
        derivWithin (fun s ↦ neumannGreenKernel (R + d) x (circleParam 0 s τ))
          (Icc (R + d - 2 * ε) (R + d - ε)) r =
          fderiv ℝ (neumannGreenKernel (R + d) x) (circleParam 0 r τ) (circleParam 0 1 τ) :=
      fun r hr ↦ by
        have hg_at := ((contDiffAt_neumannGreenKernel (n := 1) (hpoles_ray r hr).1
          (hpoles_ray r hr).2).differentiableAt one_ne_zero).hasFDerivAt
        have hcurve : HasDerivAt (fun s : ℝ ↦ circleParam 0 s τ) (circleParam 0 1 τ) r := by
          rw [funext fun s ↦ circleParam_zero_eq_smul s τ]
          simpa using (hasDerivAt_id r).smul_const (circleParam 0 1 τ)
        exact (hg_at.comp_hasDerivAt r hcurve).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (by linarith : R + d - 2 * ε < R + d - ε) r hr)
    have hcongr_in : Set.EqOn
        (fun r ↦ r * (Δ (fun q ↦ outerCollarCutoff (R + d) ε q * (ζ q * v q)) (circleParam 0 r τ) *
          neumannGreenKernel (R + d) x (circleParam 0 r τ)))
        (fun r ↦ r * ((ζ (circleParam 0 r τ) * v (circleParam 0 r τ)) *
            (deriv (deriv (outerCollarRadial (R + d) ε)) r +
              r⁻¹ * deriv (outerCollarRadial (R + d) ε) r) +
          2 * deriv (outerCollarRadial (R + d) ε) r *
            derivWithin (fun s ↦ ζ (circleParam 0 s τ) * v (circleParam 0 s τ))
              (Icc (R + d - 2 * ε) (R + d - ε)) r) *
          neumannGreenKernel (R + d) x (circleParam 0 r τ))
        (Set.uIcc (R + d - 2 * ε) (R + d - ε)) := by
      rw [Set.uIcc_of_le (by linarith)]; intro r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hy_norm : ‖circleParam 0 r τ‖ = r :=
        mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 hr_pos.le τ)
      have hyΩ := hmem_Ω_ray r hr
      have hy_u : (fun q ↦ ζ q * v q) =ᶠ[𝓝 (circleParam 0 r τ)] v := by
        have hy_gt : R + 2 * d / 3 < ‖circleParam 0 r τ‖ := by rw [hy_norm]; linarith [hr.1]
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy_gt] with z hz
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
            (Icc (R + d - 2 * ε) (R + d - ε)) r := by
        rw [hray_dw_f r hr, fderivWithin_of_mem_nhds
          (Filter.mem_of_superset ((isOpen_annulusSet 0 R (R + d)).mem_nhds hyΩ) subset_closure)]
      change r * (Δ (fun z ↦ outerSmoothSq (R + d) ε (‖z‖ ^ 2) * (ζ z * v z)) (circleParam 0 r τ) *
        neumannGreenKernel (R + d) x (circleParam 0 r τ)) = _
      rw [show outerCollarRadial (R + d) ε = fun s ↦ outerSmoothSq (R + d) ε (s ^ 2) from rfl,
        hrad, hunit, hy_norm, hfd_eq]; ring
    rw [intervalIntegral.integral_congr hcongr_in,
      collar_radial_ibp (by linarith) (hχ_cd.of_le (by simp)) hχ_da hχ_db
        hf_ray_c1 hg_ray_c1 (by linarith)]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hr
    have hcf : collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d))
        (fun q ↦ ζ q * v q) (r, τ) =
        r * ((fderivWithin ℝ (fun q ↦ ζ q * v q) (closure (annulusSet 0 R (R + d)))
          (circleParam 0 r τ)) (circleParam 0 1 τ) *
            neumannGreenKernel (R + d) x (circleParam 0 r τ) -
          (ζ (circleParam 0 r τ) * v (circleParam 0 r τ)) *
            fderiv ℝ (neumannGreenKernel (R + d) x) (circleParam 0 r τ)
              (circleParam 0 1 τ)) := rfl
    rw [hcf, hray_dw_f r hr, hray_dw_g r hr]
  linarith [hgreen, hsplit_int, hpolar_Aε]

/-! ### Proposition 5.10 (`prop15`): Repaired Outer-Collar Representation & Counterexample -/

/-- **Proposition 5.10 (repaired, `prop15`, lines 1062–1070 of `holder1906.tex`)**: Green's
representation formula on `Ω = annulusSet 0 R r₀` (`r₀ = R + d`) for `u = ζ v`, where `v` is
harmonic in `Ω` and `C¹` on `closure Ω`, and `ζ` vanishes on `‖y‖ ≤ R + d / 3` and equals `1` on
`R + 2 * d / 3 ≤ ‖y‖`. The boundary integral and Neumann Green's function are taken on the exterior
circle `∂B_{r₀}` with normal `ν(y) = r₀⁻¹ • y` pointing outside `B_{r₀}`. -/
theorem annulus_neumann_green_repr_outer {R d : ℝ} (hR : 0 < R) (hd : 0 < d)
    {v : R2 → ℝ} (hv_harm : HarmonicOnNhd v (annulusSet 0 R (R + d)))
    (hv_c1 : ContDiffOn ℝ 1 v (closure (annulusSet 0 R (R + d))))
    {ζ : R2 → ℝ} (hζ_cd : ContDiff ℝ 2 ζ)
    (hζ_zero : ∀ y, ‖y‖ ≤ R + d / 3 → ζ y = 0)
    (hζ_one : ∀ y, R + 2 * d / 3 ≤ ‖y‖ → ζ y = 1) :
    let r₀ : ℝ := R + d
    let Ω := annulusSet (0 : R2) R r₀
    let u : R2 → ℝ := fun y ↦ ζ y * v y
    ∀ x ∈ Ω,
      u x = (Real.pi * r₀ ^ 2)⁻¹ * (∫ y in Ω, u y) +
        r₀ * (∫ τ in (-Real.pi)..Real.pi,
          (fderivWithin ℝ u (closure Ω) (circleParam 0 r₀ τ)) (r₀⁻¹ • circleParam 0 r₀ τ) *
            neumannGreenKernel r₀ x (circleParam 0 r₀ τ)) -
        ∫ y in Ω, Δ u y * neumannGreenKernel r₀ x y := by
  dsimp only
  intro x hx
  have hr₀ : 0 < R + d := by positivity
  have hx_mem := hx; rw [mem_annulusSet_iff, dist_zero_right] at hx_mem
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hx_mem.1])
  have hxr₀ : ‖x‖ ≠ R + d := hx_mem.2.ne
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
  let r_lo : ℝ := max (R + d - d / 4) ((‖x‖ + (R + d)) / 2)
  have hr_lo_lt : r_lo < R + d := max_lt (by linarith) (by linarith [hx_mem.2])
  have hr_lo_ge_d4 : R + d - d / 4 ≤ r_lo := le_max_left _ _
  have hr_lo_ge_mid : (‖x‖ + (R + d)) / 2 ≤ r_lo := le_max_right _ _
  have hr_lo_gt_R : R < r_lo := by linarith
  have hmem_cl_Rect : ∀ p ∈ Icc r_lo (R + d) ×ˢ Icc (-Real.pi) Real.pi,
      circleParam 0 p.1 p.2 ∈ closure (annulusSet (0 : R2) R (R + d)) := by
    rintro ⟨r, τ⟩ ⟨hr_m, _⟩; dsimp only at hr_m ⊢; rw [hcl_eq]
    have hnorm : ‖circleParam 0 r τ‖ = r :=
      mem_sphere_zero_iff_norm.mp
        (circleParam_mem_sphere 0 ((hR.trans hr_lo_gt_R).le.trans hr_m.1) τ)
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, hnorm,
      not_lt]
    exact ⟨hr_m.2, hr_lo_gt_R.le.trans hr_m.1⟩
  have hG_poles : ∀ p ∈ Icc r_lo (R + d) ×ˢ Icc (-Real.pi) Real.pi,
      circleParam 0 p.1 p.2 ≠ x ∧ circleParam 0 p.1 p.2 ≠ sphereInversion (R + d) x := by
    rintro ⟨r, τ⟩ ⟨hr_m, _⟩; dsimp only at hr_m ⊢
    have hnorm : ‖circleParam 0 r τ‖ = r :=
      mem_sphere_zero_iff_norm.mp
        (circleParam_mem_sphere 0 ((hR.trans hr_lo_gt_R).le.trans hr_m.1) τ)
    have hinv_norm : R + d < ‖sphereInversion (R + d) x‖ := by
      rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : (R + d) ^ 2 / ‖x‖ ^ 2 * ‖x‖ = (R + d) ^ 2 / ‖x‖ := by
        field_simp [(by linarith [hx_mem.1] : 0 < ‖x‖).ne']
      rw [h1, lt_div_iff₀ (by linarith [hx_mem.1])]; nlinarith [hx_mem.2]
    exact ⟨fun h ↦ by have := congrArg norm h; linarith [hr_m.1, hr_lo_ge_mid, hx_mem.2],
      fun h ↦ by have := congrArg norm h; linarith [hr_m.2]⟩
  have hΨ_cont := continuousOn_collarFluxIntegrand (R_ker := R + d) hu_c1_cl.continuousOn
    hu_fdw_cont hmem_cl_Rect hG_poles
  have hΨ_uc : UniformContinuousOn
      (collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d)) (fun y ↦ ζ y * v y))
      (Icc r_lo (R + d) ×ˢ Icc (-Real.pi) Real.pi) :=
    ((isCompact_Icc (a := r_lo) (b := R + d)).prod
      (isCompact_Icc (a := -Real.pi) (b := Real.pi))).uniformContinuousOn_of_continuous hΨ_cont
  have hB_eq : (R + d) * (∫ τ in (-Real.pi)..Real.pi,
      (fderivWithin ℝ (fun y ↦ ζ y * v y) (closure (annulusSet 0 R (R + d)))
        (circleParam 0 (R + d) τ)) ((R + d)⁻¹ • circleParam 0 (R + d) τ) *
        neumannGreenKernel (R + d) x (circleParam 0 (R + d) τ)) =
      ∫ τ in (-Real.pi)..Real.pi,
        collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d)) (fun y ↦ ζ y * v y) (R + d, τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hsmul : circleParam 0 1 τ = (R + d)⁻¹ • circleParam 0 (R + d) τ := by
      rw [circleParam_zero_eq_smul (R + d) τ, inv_smul_smul₀ hr₀.ne']
    have hnorm0 : ‖circleParam 0 (R + d) τ‖ = R + d :=
      mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 hr₀.le τ)
    have hcf : collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d))
        (fun y ↦ ζ y * v y) (R + d, τ) =
        (R + d) * ((fderivWithin ℝ (fun y ↦ ζ y * v y) (closure (annulusSet 0 R (R + d)))
          (circleParam 0 (R + d) τ)) (circleParam 0 1 τ) *
            neumannGreenKernel (R + d) x (circleParam 0 (R + d) τ) -
          (ζ (circleParam 0 (R + d) τ) * v (circleParam 0 (R + d) τ)) *
            fderiv ℝ (neumannGreenKernel (R + d) x) (circleParam 0 (R + d) τ)
              (circleParam 0 1 τ)) := rfl
    rw [hcf, hsmul, radial_deriv_neumannGreenKernel_eq_zero hr₀ hx0 hxr₀ hnorm0,
      mul_zero, sub_zero]
  suffices hmain : -(ζ x * v x) +
      (Real.pi * (R + d) ^ 2)⁻¹ * (∫ y in annulusSet 0 R (R + d), ζ y * v y) =
      -(∫ τ in (-Real.pi)..Real.pi,
        collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d)) (fun y ↦ ζ y * v y) (R + d, τ)) +
      (∫ y in annulusSet 0 R (R + d),
        Δ (fun q ↦ ζ q * v q) y * neumannGreenKernel (R + d) x y) by
    linarith [hB_eq]
  refine eq_of_forall_pos_abs_sub_le fun tol htol_pos ↦ ?_
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hΨ_uc
    (tol / (4 * Real.pi + 1)) (by positivity)
  let K_den : ℝ := (Real.pi * (R + d) ^ 2)⁻¹ * max Mu 1 * (Real.pi * (8 * (R + d)))
  have hK_nn : 0 ≤ K_den := by dsimp [K_den]; positivity
  let ε : ℝ := min (min ((R + d - r_lo) / 3) (δ_uc / 3))
    (min ((tol / 2) / (K_den + 1)) (R + d - r_lo))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (by linarith) (by positivity)) (lt_min (by positivity) (by linarith))
  have h2ε_gt_rlo : r_lo < R + d - 2 * ε := by
    have : ε ≤ (R + d - r_lo) / 3 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have h2ε_lt_uc : 2 * ε < δ_uc := by
    have : ε ≤ δ_uc / 3 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hε_le_ε3 : ε ≤ (tol / 2) / (K_den + 1) := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨_, hχ_cd, hη_cd, hχ_one, _, _, _, hχ'_np, hχ_int_neg_one⟩ :=
    outerCollarCutoff_props (r₀ := R + d) hε_pos (by linarith)
  have hsplit_eq := outerCollarTrunc_green_eq hR hd hε_pos
    (by linarith [h2ε_gt_rlo, hr_lo_ge_d4]) hx (by linarith [h2ε_gt_rlo, hr_lo_ge_mid])
    hv_harm hv_c1 hζ_cd hζ_zero hζ_one
  have hχ'_cont : Continuous (deriv (outerCollarRadial (R + d) ε)) :=
    (hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
  have hcollar_err :
      |(∫ τ in (-Real.pi)..Real.pi, ∫ r in (R + d - 2 * ε)..(R + d - ε),
          deriv (outerCollarRadial (R + d) ε) r *
            collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d)) (fun y ↦ ζ y * v y) (r, τ)) -
        (-(∫ τ in (-Real.pi)..Real.pi,
          collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d))
            (fun y ↦ ζ y * v y) (R + d, τ)))| ≤
      tol / 2 := by
    have hneg_rw :
        (∫ τ in (-Real.pi)..Real.pi, ∫ r in (R + d - 2 * ε)..(R + d - ε),
          deriv (outerCollarRadial (R + d) ε) r *
            collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d)) (fun y ↦ ζ y * v y) (r, τ)) =
        -(∫ τ in (-Real.pi)..Real.pi, ∫ r in (R + d - 2 * ε)..(R + d - ε),
          (-deriv (outerCollarRadial (R + d) ε) r) *
            collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d)) (fun y ↦ ζ y * v y) (r, τ)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun r _ ↦ by ring
    have hm := collar_mollifier_integral_approx (a₀ := r_lo) (b₀ := R + d)
      (r₁ := R + d - 2 * ε) (r₂ := R + d - ε) (r_bd := R + d) (M := tol / (4 * Real.pi + 1))
      (by linarith) h2ε_gt_rlo.le (by linarith) ⟨hr_lo_lt.le, le_rfl⟩ hχ'_cont.neg
      (fun r hr ↦ neg_nonneg.mpr (hχ'_np r (by linarith [hr.1])))
      (by simp only [Pi.neg_apply, intervalIntegral.integral_neg, hχ_int_neg_one, neg_neg]) hΨ_cont
      fun r hr τ hτ ↦ by
        have hdist : dist (r, τ) (R + d, τ) < δ_uc := by
          rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _),
            abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
          linarith [hr.1]
        simpa [Real.dist_eq] using le_of_lt
          (hδ_uc (r, τ) ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hτ⟩
            (R + d, τ) ⟨⟨hr_lo_lt.le, le_rfl⟩, hτ⟩ hdist)
    have hcalc : 2 * Real.pi * (tol / (4 * Real.pi + 1)) ≤ tol / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.pi_pos, htol_pos]
    rw [hneg_rw, neg_sub_neg, abs_sub_comm]
    exact hm.trans hcalc
  have hmean_err : |(Real.pi * (R + d) ^ 2)⁻¹ *
      (∫ y in annulusSet 0 R (R + d), outerCollarCutoff (R + d) ε y * (ζ y * v y)) -
      (Real.pi * (R + d) ^ 2)⁻¹ * (∫ y in annulusSet 0 R (R + d), ζ y * v y)| ≤ tol / 2 := by
    have hu_int_Ω : IntegrableOn (fun y ↦ ζ y * v y) (annulusSet 0 R (R + d)) volume :=
      (hu_c1_cl.continuousOn.integrableOn_compact hcl_compact).mono_set subset_closure
    have hηu_int_Ω : IntegrableOn (fun y ↦ outerCollarCutoff (R + d) ε y * (ζ y * v y))
        (annulusSet 0 R (R + d)) volume :=
      (hη_cd.continuous.continuousOn.mul hu_c1_cl.continuousOn |>.integrableOn_compact
        hcl_compact).mono_set subset_closure
    rw [← mul_sub, ← integral_sub hηu_int_Ω hu_int_Ω, abs_mul,
      abs_of_pos (by positivity : 0 < (Real.pi * (R + d) ^ 2)⁻¹)]
    have hS2ε_sub : annulusSet (0 : R2) (R + d - 2 * ε) (R + d) ⊆
        annulusSet 0 R (R + d) := fun y hy ↦ by
      rw [mem_annulusSet_iff, dist_zero_right] at hy ⊢
      exact ⟨by linarith [hy.1, h2ε_gt_rlo, hr_lo_gt_R], hy.2⟩
    have hsub_eq : (∫ y in annulusSet 0 R (R + d),
        (outerCollarCutoff (R + d) ε y * (ζ y * v y) - (ζ y * v y))) =
        ∫ y in annulusSet 0 (R + d - 2 * ε) (R + d),
          (outerCollarCutoff (R + d) ε y * (ζ y * v y) - (ζ y * v y)) := by
      rw [← integral_indicator (isOpen_annulusSet 0 R (R + d)).measurableSet,
        ← integral_indicator (isOpen_annulusSet 0 (R + d - 2 * ε) (R + d)).measurableSet]
      congr 1; funext y
      by_cases hyS : y ∈ annulusSet (0 : R2) (R + d - 2 * ε) (R + d)
      · rw [Set.indicator_of_mem hyS, Set.indicator_of_mem (hS2ε_sub hyS)]
      · rw [Set.indicator_of_notMem hyS]
        by_cases hyΩ : y ∈ annulusSet (0 : R2) R (R + d)
        · rw [Set.indicator_of_mem hyΩ]
          rw [mem_annulusSet_iff, dist_zero_right] at hyΩ
          have hle : ‖y‖ ≤ R + d - 2 * ε := by
            by_contra hgt; push Not at hgt
            exact hyS (mem_annulusSet_iff.mpr ⟨by rwa [dist_zero_right],
              by rw [dist_zero_right]; exact hyΩ.2⟩)
          have h1 : outerCollarCutoff (R + d) ε y = 1 := hχ_one ‖y‖ hle (norm_nonneg y)
          rw [h1, one_mul, sub_self]
        · rw [Set.indicator_of_notMem hyΩ]
    rw [hsub_eq, ← Real.norm_eq_abs]
    have hpt_le : ∀ y ∈ annulusSet (0 : R2) (R + d - 2 * ε) (R + d),
        ‖outerCollarCutoff (R + d) ε y * (ζ y * v y) - (ζ y * v y)‖ ≤ max Mu 1 := fun y hy ↦ by
      have hη_01 : 0 ≤ outerCollarCutoff (R + d) ε y ∧ outerCollarCutoff (R + d) ε y ≤ 1 :=
        ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
          sub_le_self _ (Real.smoothTransition.nonneg _)⟩
      have h1 : |outerCollarCutoff (R + d) ε y - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      rw [show outerCollarCutoff (R + d) ε y * (ζ y * v y) - (ζ y * v y) =
          (outerCollarCutoff (R + d) ε y - 1) * (ζ y * v y) by ring,
        norm_mul, Real.norm_eq_abs (outerCollarCutoff (R + d) ε y - 1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
        ((hMu y (subset_closure (hS2ε_sub hy))).trans (le_max_left _ _))
    have hvol_S2ε : volume.real (annulusSet (0 : R2) (R + d - 2 * ε) (R + d)) ≤
        Real.pi * (8 * (R + d)) * ε := by
      have hv := volume_real_annulusSet_le (r₁ := R + d - 2 * ε) (r₂ := R + d)
        (by linarith [h2ε_gt_rlo, hr_lo_gt_R, hR]) (by linarith [hε_pos])
      have hsq : (R + d) ^ 2 - (R + d - 2 * ε) ^ 2 ≤ 8 * (R + d) * ε := by
        nlinarith [hε_pos, h2ε_gt_rlo, hr_lo_gt_R, hR]
      exact hv.trans ((mul_le_mul_of_nonneg_left hsq Real.pi_pos.le).trans_eq (by ring))
    have hint_S2ε := (hηu_int_Ω.sub hu_int_Ω).mono_set hS2ε_sub
    have hS2ε_fin : volume (annulusSet (0 : R2) (R + d - 2 * ε) (R + d)) ≠ ⊤ :=
      ne_top_of_le_ne_top hcl_compact.measure_lt_top.ne
        (measure_mono (hS2ε_sub.trans subset_closure))
    have hint_norm : ‖∫ y in annulusSet 0 (R + d - 2 * ε) (R + d),
        (outerCollarCutoff (R + d) ε y * (ζ y * v y) - (ζ y * v y))‖ ≤
        volume.real (annulusSet (0 : R2) (R + d - 2 * ε) (R + d)) * max Mu 1 :=
      (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on hint_S2ε.norm (integrableOn_const (C := max Mu 1) (hs := hS2ε_fin))
          (isOpen_annulusSet 0 (R + d - 2 * ε) (R + d)).measurableSet hpt_le).trans_eq
          (by simp [Measure.real]))
    calc (Real.pi * (R + d) ^ 2)⁻¹ * ‖∫ y in annulusSet 0 (R + d - 2 * ε) (R + d),
            (outerCollarCutoff (R + d) ε y * (ζ y * v y) - (ζ y * v y))‖
        ≤ (Real.pi * (R + d) ^ 2)⁻¹ *
            (volume.real (annulusSet (0 : R2) (R + d - 2 * ε) (R + d)) * max Mu 1) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ ≤ (Real.pi * (R + d) ^ 2)⁻¹ * ((Real.pi * (8 * (R + d)) * ε) * max Mu 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvol_S2ε hMu_nn) (by positivity)
      _ = K_den * ε := by dsimp [K_den]; ring
      _ ≤ K_den * ((tol / 2) / (K_den + 1)) := mul_le_mul_of_nonneg_left hε_le_ε3 hK_nn
      _ ≤ (K_den + 1) * ((tol / 2) / (K_den + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = tol / 2 := mul_div_cancel₀ _ (by positivity)
  have hid_eps :
      (-(ζ x * v x) + (Real.pi * (R + d) ^ 2)⁻¹ * (∫ y in annulusSet 0 R (R + d), ζ y * v y)) -
        (-(∫ τ in (-Real.pi)..Real.pi,
          collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d))
            (fun y ↦ ζ y * v y) (R + d, τ)) +
        (∫ y in annulusSet 0 R (R + d),
          Δ (fun q ↦ ζ q * v q) y * neumannGreenKernel (R + d) x y)) =
      ((∫ τ in (-Real.pi)..Real.pi, ∫ r in (R + d - 2 * ε)..(R + d - ε),
          deriv (outerCollarRadial (R + d) ε) r *
            collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d)) (fun y ↦ ζ y * v y) (r, τ)) -
        (-(∫ τ in (-Real.pi)..Real.pi,
          collarFluxIntegrand (R + d) x (annulusSet 0 R (R + d))
            (fun y ↦ ζ y * v y) (R + d, τ)))) -
      ((Real.pi * (R + d) ^ 2)⁻¹ *
          (∫ y in annulusSet 0 R (R + d), outerCollarCutoff (R + d) ε y * (ζ y * v y)) -
        (Real.pi * (R + d) ^ 2)⁻¹ * (∫ y in annulusSet 0 R (R + d), ζ y * v y)) := by
    linarith [hsplit_eq]
  rw [hid_eps]
  exact (abs_sub _ _).trans (by linarith [hcollar_err, hmean_err])

/-- **Counterexample to the literal printed Proposition 5.10 (`prop15`, line 1065 of
`holder1906.tex`)**: the display in the paper retains the inner boundary `∂B_R` and inner Neumann
Green's function `G_{N, R}` instead of `∂B_{R+d}` and `G_{N, R+d}`. Adding Proposition 5.2 for
`(1 - ζ) v` to the hypothetical printed formula for `ζ v` with `R = 1`, `d = 3`, and harmonic
coordinate `v(x) = x 0` cancels the volume potential identically and forces `x 0` to be bounded by
a unit-circle single-layer integral, yielding a contradiction on `Ω = annulusSet 0 1 4`. -/
theorem annulus_neumann_green_repr_outer_printed_false :
    ¬ (∀ {R d : ℝ}, 0 < R → 0 < d →
      ∀ {v : R2 → ℝ}, HarmonicOnNhd v (annulusSet 0 R (R + d)) →
        ContDiffOn ℝ 1 v (closure (annulusSet 0 R (R + d))) →
      ∀ {ζ : R2 → ℝ}, ContDiff ℝ ∞ ζ →
        (∀ y, ‖y‖ ≤ R + d / 3 → ζ y = 0) →
        (∀ y, R + 2 * d / 3 ≤ ‖y‖ → ζ y = 1) →
        let Ω := annulusSet (0 : R2) R (R + d)
        let u : R2 → ℝ := fun y ↦ ζ y * v y
        ∃ C : ℝ, ∀ x ∈ Ω,
          u x = C +
            R * (∫ τ in (-Real.pi)..Real.pi,
              (fderivWithin ℝ u (closure Ω) (circleParam 0 R τ)) (R⁻¹ • circleParam 0 R τ) *
                neumannGreenKernel R x (circleParam 0 R τ)) -
            ∫ y in Ω, Δ u y * neumannGreenKernel R x y) := by
  intro hall
  let Ω := annulusSet (0 : R2) 1 (1 + 3)
  let L0 : R2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let v : R2 → ℝ := fun y ↦ L0 y
  have hv_harm : HarmonicOnNhd v Ω := fun y _ ↦ by
    refine ⟨L0.contDiff.contDiffAt, Eventually.of_forall fun z ↦ ?_⟩
    change Δ (fun q ↦ L0 q) z = 0
    rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (fun q ↦ L0 q) = fun _ ↦ L0 from
      funext fun _ ↦ L0.fderiv, fderiv_const_apply L0, map_zero]
  have hv_c1 : ContDiffOn ℝ 1 v (closure Ω) := L0.contDiff.contDiffOn
  let ζ : R2 → ℝ := fun y ↦ Real.smoothTransition ((⟪y, y⟫_ℝ - 4) / 5)
  have hζ_cd : ContDiff ℝ ∞ ζ :=
    Real.smoothTransition.contDiff.comp
      (((ContDiff.inner ℝ contDiff_id contDiff_id).sub contDiff_const).div_const _)
  have hζ_zero : ∀ y, ‖y‖ ≤ 1 + (3 : ℝ) / 3 → ζ y = 0 := fun y hy ↦ by
    dsimp only [ζ]; rw [real_inner_self_eq_norm_sq]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg y]) (by norm_num))
  have hζ_one : ∀ y, 1 + 2 * (3 : ℝ) / 3 ≤ ‖y‖ → ζ y = 1 := fun y hy ↦ by
    dsimp only [ζ]; rw [real_inner_self_eq_norm_sq]
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by nlinarith))
  obtain ⟨Cu, hCu⟩ := hall zero_lt_one (by norm_num : (0 : ℝ) < 3) hv_harm hv_c1
    hζ_cd hζ_zero hζ_one
  let ζ_in : R2 → ℝ := fun y ↦ 1 - ζ y
  have hζ_in_cd : ContDiff ℝ 2 ζ_in := contDiff_const.sub (hζ_cd.of_le (by simp))
  have hζ_in_one : ∀ y, ‖y‖ ≤ 1 + (3 : ℝ) / 3 → ζ_in y = 1 := fun y hy ↦ by
    simp [ζ_in, hζ_zero y hy]
  have hζ_in_zero : ∀ y, 1 + 2 * (3 : ℝ) / 3 ≤ ‖y‖ → ζ_in y = 0 := fun y hy ↦ by
    simp [ζ_in, hζ_one y hy]
  have hCw := annulus_neumann_green_repr_inner zero_lt_one (by norm_num : (0 : ℝ) < 3)
    hv_harm hv_c1 hζ_in_cd hζ_in_one hζ_in_zero
  let u : R2 → ℝ := fun y ↦ ζ y * v y
  let w : R2 → ℝ := fun y ↦ ζ_in y * v y
  have hu_bd0 : ∀ τ : ℝ,
      (fderivWithin ℝ u (closure Ω) (circleParam 0 1 τ)) ((1 : ℝ)⁻¹ • circleParam 0 1 τ) = 0 :=
    fun τ ↦ by
      have hnorm : ‖circleParam 0 1 τ‖ < 2 := by rw [norm_circleParam_zero_one]; norm_num
      have hev : u =ᶠ[𝓝 (circleParam 0 1 τ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hnorm] with z hz
        simp [u, hζ_zero z (by change ‖z‖ < 2 at hz; linarith)]
      rw [(hev.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hev.self_of_nhds,
        fderivWithin_const_apply, zero_apply]
  have hw_bd : ∀ τ : ℝ,
      (fderivWithin ℝ w (closure Ω) (circleParam 0 1 τ)) ((1 : ℝ)⁻¹ • circleParam 0 1 τ) =
        Real.cos τ := fun τ ↦ by
    have hnorm : ‖circleParam 0 1 τ‖ < 2 := by rw [norm_circleParam_zero_one]; norm_num
    have hev : w =ᶠ[𝓝 (circleParam 0 1 τ)] v := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hnorm] with z hz
      simp [w, hζ_in_one z (by change ‖z‖ < 2 at hz; linarith)]
    have hy_cl : circleParam 0 1 τ ∈ closure Ω := by
      rw [closure_annulusSet_eq zero_le_one (by norm_num : (1 : ℝ) < 1 + 3)]
      simp [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, norm_circleParam_zero_one]
    rw [(hev.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hev.self_of_nhds, inv_one, one_smul,
      L0.hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_closure_annulusSet zero_lt_one (by norm_num) _ hy_cl)]
    simp [L0, circleParam_def, planeToComplex_symm_apply, mul_comm Complex.I (τ : ℂ),
      Complex.exp_ofReal_mul_I_re]
  have hΔ_sum : ∀ y : R2, Δ w y + Δ u y = 0 := fun y ↦ by
    have hsum : w + u = v := by ext z; dsimp [w, u, ζ_in]; ring
    have hw_cd2 : ContDiff ℝ 2 w := hζ_in_cd.mul L0.contDiff
    have hu_cd2 : ContDiff ℝ 2 u := (hζ_cd.of_le (by simp)).mul L0.contDiff
    have hadd : Δ (w + u) y = Δ w y + Δ u y := by
      rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
        ← map_add]
      congr 1
      have hfd1 : fderiv ℝ (w + u) =ᶠ[𝓝 y] fderiv ℝ w + fderiv ℝ u :=
        Eventually.of_forall fun z ↦
          fderiv_add (hw_cd2.differentiable (by norm_num) z) (hu_cd2.differentiable (by norm_num) z)
      rw [hfd1.fderiv_eq]
      exact fderiv_add
        ((hw_cd2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)
        ((hu_cd2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)
    have hv0 : Δ v y = 0 := by
      change Δ (fun q ↦ L0 q) y = 0
      rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (fun q ↦ L0 q) = fun _ ↦ L0 from
        funext fun _ ↦ L0.fderiv, fderiv_const_apply L0, map_zero]
    linarith [hsum ▸ hadd]
  let e0 : R2 := EuclideanSpace.single 0 1
  let x_pos : R2 := (7 / 2 : ℝ) • e0
  let x_neg : R2 := -(7 / 2 : ℝ) • e0
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hx_pos_norm : ‖x_pos‖ = 7 / 2 := by simp [x_pos, norm_smul, he0_norm]
  have hx_neg_norm : ‖x_neg‖ = 7 / 2 := by simp [x_neg, norm_smul, he0_norm]
  have hx_pos_mem : x_pos ∈ Ω := by
    rw [mem_annulusSet_iff, dist_zero_right, hx_pos_norm]; constructor <;> norm_num
  have hx_neg_mem : x_neg ∈ Ω := by
    rw [mem_annulusSet_iff, dist_zero_right, hx_neg_norm]; constructor <;> norm_num
  let C_tot : ℝ := (Real.pi * (1 : ℝ) ^ 2)⁻¹ * (∫ y in Ω, w y) + Cu
  have hbound_at : ∀ x ∈ Ω, ‖x‖ = 7 / 2 → |v x - C_tot| ≤ 2 := fun x hx hxn ↦ by
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have eq_u := hCu x hx
    have eq_w := hCw x hx
    have hvol_cancel : (∫ y in Ω, Δ w y * neumannGreenKernel 1 x y) +
        (∫ y in Ω, Δ u y * neumannGreenKernel 1 x y) = 0 := by
      have hneg_eq : ∀ y, Δ w y * neumannGreenKernel 1 x y =
          -(Δ u y * neumannGreenKernel 1 x y) := fun y ↦ by
        linear_combination neumannGreenKernel 1 x y * hΔ_sum y
      simp_rw [hneg_eq, integral_neg, neg_add_cancel]
    have hub0 : (∫ τ in (-Real.pi)..Real.pi,
        (fderivWithin ℝ u (closure Ω) (circleParam 0 1 τ)) ((1 : ℝ)⁻¹ • circleParam 0 1 τ) *
          neumannGreenKernel 1 x (circleParam 0 1 τ)) = 0 := by
      simp_rw [hu_bd0, zero_mul, intervalIntegral.integral_zero]
    have hv_eq : v x - C_tot =
        -∫ τ in (-Real.pi)..Real.pi, Real.cos τ * neumannGreenKernel 1 x (circleParam 0 1 τ) := by
      have hvw : w x + u x = v x := by dsimp [w, u, ζ_in]; ring
      have hb_w : (∫ τ in (-Real.pi)..Real.pi,
          (fderivWithin ℝ w (closure Ω) (circleParam 0 1 τ)) ((1 : ℝ)⁻¹ • circleParam 0 1 τ) *
            neumannGreenKernel 1 x (circleParam 0 1 τ)) =
          ∫ τ in (-Real.pi)..Real.pi, Real.cos τ * neumannGreenKernel 1 x (circleParam 0 1 τ) :=
        intervalIntegral.integral_congr fun τ _ ↦ by rw [hw_bd τ]
      have eq_u' : u x = (Cu + 1 * ∫ τ in (-Real.pi)..Real.pi,
          (fderivWithin ℝ u (closure Ω) (circleParam 0 1 τ)) ((1 : ℝ)⁻¹ • circleParam 0 1 τ) *
            neumannGreenKernel 1 x (circleParam 0 1 τ)) -
          ∫ y in Ω, Δ u y * neumannGreenKernel 1 x y := eq_u
      have eq_w' : w x = (((Real.pi * (1 : ℝ) ^ 2)⁻¹ * ∫ y in Ω, w y) -
          1 * ∫ τ in (-Real.pi)..Real.pi,
            (fderivWithin ℝ w (closure Ω) (circleParam 0 1 τ)) ((1 : ℝ)⁻¹ • circleParam 0 1 τ) *
              neumannGreenKernel 1 x (circleParam 0 1 τ)) -
          ∫ y in Ω, Δ w y * neumannGreenKernel 1 x y := eq_w
      dsimp only [C_tot]
      rw [← hvw, eq_w', eq_u', hb_w, hub0]
      linear_combination -hvol_cancel
    have hcos_zero : ∫ τ in (-Real.pi)..Real.pi, Real.cos τ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ Real.hasDerivAt_sin τ)
        (Real.continuous_cos.intervalIntegrable _ _),
        Real.sin_pi, Real.sin_neg, Real.sin_pi, neg_zero, sub_zero]
    have hcp_cont : Continuous (circleParam 0 1) := by
      rw [funext (circleParam_def 0 1)]; fun_prop
    have hne_sp : ∀ τ : ℝ, circleParam 0 1 τ ≠ x := fun τ h ↦ by
      have := congrArg norm h; rw [norm_circleParam_zero_one, hxn] at this; norm_num at this
    have hker_rw : (∫ τ in (-Real.pi)..Real.pi,
        Real.cos τ * neumannGreenKernel 1 x (circleParam 0 1 τ)) =
        -(Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi,
          Real.cos τ * Real.log (‖circleParam 0 1 τ - x‖ / (7 / 2)) := by
      let c_const : ℝ := -(Real.pi)⁻¹ * Real.log (7 / 2) +
        (2 * Real.pi)⁻¹ * Real.log ‖x‖ - (2 * Real.pi)⁻¹ * Real.log 1 + (4 * Real.pi)⁻¹
      have hpt : ∀ τ : ℝ, Real.cos τ * neumannGreenKernel 1 x (circleParam 0 1 τ) =
          (-(Real.pi)⁻¹) * (Real.cos τ * Real.log (‖circleParam 0 1 τ - x‖ / (7 / 2))) +
            Real.cos τ * c_const := fun τ ↦ by
        have hpos_d : 0 < ‖circleParam 0 1 τ - x‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hne_sp τ))
        rw [neumannGreenKernel_on_sphere zero_lt_one hx_ne (norm_circleParam_zero_one τ) (hne_sp τ),
          Real.log_div hpos_d.ne' (by norm_num)]
        dsimp only [c_const]; ring
      have hint_main : IntervalIntegrable
          (fun τ ↦ (-(Real.pi)⁻¹) * (Real.cos τ * Real.log (‖circleParam 0 1 τ - x‖ / (7 / 2))))
          volume (-Real.pi) Real.pi := by
        refine Continuous.intervalIntegrable ?_ _ _
        exact continuous_const.mul (Real.continuous_cos.mul
          (Continuous.log (((hcp_cont.sub continuous_const).norm).div_const _)
            fun τ ↦ (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_sp τ)))
              (by norm_num)).ne'))
      have hint_c : IntervalIntegrable (fun τ ↦ Real.cos τ * c_const) volume (-Real.pi) Real.pi :=
        (Real.continuous_cos.mul continuous_const).intervalIntegrable _ _
      simp_rw [hpt]
      rw [intervalIntegral.integral_add hint_main hint_c,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        hcos_zero, zero_mul, add_zero]
    rw [hv_eq, hker_rw, abs_neg, abs_mul, abs_neg, abs_inv, abs_of_pos Real.pi_pos]
    have hlog_le1 : ∀ τ ∈ Icc (-Real.pi) Real.pi,
        |Real.cos τ * Real.log (‖circleParam 0 1 τ - x‖ / (7 / 2))| ≤ 1 := fun τ _ ↦ by
      have hn_lo : (5 / 2 : ℝ) ≤ ‖circleParam 0 1 τ - x‖ := by
        have htri := norm_sub_norm_le x (circleParam 0 1 τ)
        rw [norm_sub_rev, hxn, norm_circleParam_zero_one] at htri; linarith
      have hn_hi : ‖circleParam 0 1 τ - x‖ ≤ 9 / 2 := by
        have htri := norm_sub_le (circleParam 0 1 τ) x
        rw [norm_circleParam_zero_one, hxn] at htri; linarith
      have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hdiv_gt : Real.exp (-1) ≤ ‖circleParam 0 1 τ - x‖ / (7 / 2) := by
        rw [Real.exp_neg]
        have : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
        linarith
      have hdiv_lt : ‖circleParam 0 1 τ - x‖ / (7 / 2) ≤ Real.exp 1 := by linarith
      have hlog_abs : |Real.log (‖circleParam 0 1 τ - x‖ / (7 / 2))| ≤ 1 := by
        rw [abs_le]; refine ⟨?_, ?_⟩
        · have h := Real.log_le_log (Real.exp_pos (-1)) hdiv_gt
          rwa [Real.log_exp] at h
        · have h := Real.log_le_log (by linarith) hdiv_lt
          rwa [Real.log_exp] at h
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one τ) hlog_abs (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    have hint_log : IntervalIntegrable
        (fun τ ↦ Real.cos τ * Real.log (‖circleParam 0 1 τ - x‖ / (7 / 2)))
        volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact Real.continuous_cos.mul
        (Continuous.log (((hcp_cont.sub continuous_const).norm).div_const _)
          fun τ ↦ (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_sp τ)))
            (by norm_num)).ne')
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (a := -Real.pi) (b := Real.pi)
      (f := fun τ ↦ Real.cos τ * Real.log (‖circleParam 0 1 τ - x‖ / (7 / 2)))
      (by linarith [Real.pi_pos])
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
      hint_log.abs intervalIntegrable_const hlog_le1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
    calc Real.pi⁻¹ * |∫ τ in (-Real.pi)..Real.pi,
            Real.cos τ * Real.log (‖circleParam 0 1 τ - x‖ / (7 / 2))|
        ≤ Real.pi⁻¹ * (Real.pi - -Real.pi) :=
          mul_le_mul_of_nonneg_left (habs.trans hmono) (inv_nonneg.mpr Real.pi_pos.le)
      _ = 2 := by field_simp [Real.pi_ne_zero]; ring
  have hb_pos := hbound_at x_pos hx_pos_mem hx_pos_norm
  have hb_neg := hbound_at x_neg hx_neg_mem hx_neg_norm
  have hv_pos : v x_pos = 7 / 2 := by simp [v, L0, x_pos, e0]
  have hv_neg : v x_neg = -(7 / 2) := by simp [v, L0, x_neg, e0]
  rw [hv_pos] at hb_pos
  rw [hv_neg] at hb_neg
  have h7 : (7 : ℝ) ≤ |(7 / 2 : ℝ) - C_tot| + |-(7 / 2 : ℝ) - C_tot| := by
    have htri := abs_sub_le (7 / 2 : ℝ) C_tot (-(7 / 2 : ℝ))
    rw [show (7 / 2 : ℝ) - -(7 / 2 : ℝ) = 7 by ring, abs_of_pos (by norm_num),
      abs_sub_comm C_tot] at htri
    exact htri
  linarith

end Papers.arxiv_1906_09110

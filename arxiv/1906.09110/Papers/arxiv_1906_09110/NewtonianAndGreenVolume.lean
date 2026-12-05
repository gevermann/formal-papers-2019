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

public import Papers.arxiv_1906_09110.ReflectedLogPotential
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gain
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Complex.Pompeiu.Newtonian
import TauCeti.Analysis.Complex.Pompeiu.Holder.Basic
import TauCeti.Analysis.Complex.Pompeiu.Holder.Gain
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Annular Schauder Bounds for Newtonian and Neumann Green Volume Potentials

This module formalizes Propositions 5.3 and 5.4 (`prop3` and `prop4`, lines 873–957 of
`holder1906.tex`) of Cañulef-Aguilar and Henao (`arXiv:1906.09110`), establishing scale-explicit
`C^{1,α}` and `C^{2,α}` Schauder bounds on `Ω = annulusSet 0 R (R + d)` (`c₀ * d ≤ R`) for the
planar Newtonian potential `u(x) = ∫ f(y) Φ(x - y) dy` and for the Neumann Green's function volume
potentials `∫ f(y) G_{N, R}(x, y) dy` and `∫ f(y) G_{N, R+d}(x, y) dy` when
`supp(f) ⊆ Ω' = annulusSet 0 (R + d/3) (R + 2d/3)`.

## Main declarations

* `Papers.arxiv_1906_09110.newtonian_potential_annulus_schauder`: Proposition 5.3 (`prop3`).
* `Papers.arxiv_1906_09110.neumann_green_volume_potential_bounds`: Proposition 5.4
  (`prop4`).
* `Papers.arxiv_1906_09110.neumann_green_volume_potential_bounds_outer`: outer-circle analogue of
  Proposition 5.4 across `∂B_{R+d}`.

## Source correspondence

* Section 5.2, Proposition 5.3 (`prop3`, lines 873–925 of `holder1906.tex`)
* Section 5.2, Proposition 5.4 (`prop4`, lines 948–957 of `holder1906.tex`)
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped Convolution ContDiff NNReal RealInnerProductSpace Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-! ### `supNormOn` and `holderSeminormOn` Subadditivity Helpers -/

private theorem holderWith_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C α : ℝ≥0} {f : X → Y} (hf : HolderWith C α f) (x y : X) :
    dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ) := by
  have hed := hf x y
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed

private lemma complex_volume_ball (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball w r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hpre : planeToComplex ⁻¹' Metric.ball w r = Metric.ball (planeToComplex.symm w) r := by
    ext x
    rw [mem_preimage, Metric.mem_ball, Metric.mem_ball,
      ← planeToComplex.dist_map x (planeToComplex.symm w), LinearIsometryEquiv.apply_symm_apply]
  rw [← planeToComplex.measurePreserving.measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet, hpre,
    EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul Real.pi_nonneg,
    ENNReal.ofReal_pow hr, mul_comm]

/-- Any `α`-Hölder map on a bounded set has bounded norm image. -/
theorem bddAbove_norm_image_of_memHolder {E F : Type*} [MetricSpace E] [NormedAddCommGroup F]
    {α : ℝ≥0} {S : Set E} (hbdd : Bornology.IsBounded S) {g : E → F}
    (hg : MemHolder α (S.domRestrict g)) :
    BddAbove ((fun x ↦ ‖g x‖) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · refine ⟨‖g x₀‖ + holderSeminormOn α g S * Metric.diam S ^ (α : ℝ), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have htri : ‖g x‖ ≤ ‖g x₀‖ + dist (g x) (g x₀) := by
      rw [dist_eq_norm]; linarith [norm_sub_norm_le (g x) (g x₀)]
    have hinc := dist_le_holderSeminormOn hg hx hx₀
    have hd : dist x x₀ ^ (α : ℝ) ≤ Metric.diam S ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg (Metric.dist_le_diam_of_mem hbdd hx hx₀) (NNReal.coe_nonneg α)
    exact htri.trans (add_le_add le_rfl
      (hinc.trans (mul_le_mul_of_nonneg_left hd (holderSeminormOn_nonneg α g S))))

/-- Subadditivity of `holderSeminormOn` for sums of `α`-Hölder maps on `S`. -/
theorem holderSeminormOn_add_le {E F : Type*} [MetricSpace E] [NormedAddCommGroup F]
    {α : ℝ≥0} {S : Set E} {g₁ g₂ : E → F}
    (h₁ : MemHolder α (S.domRestrict g₁)) (h₂ : MemHolder α (S.domRestrict g₂)) :
    MemHolder α (S.domRestrict (fun x ↦ g₁ x + g₂ x)) ∧
      holderSeminormOn α (fun x ↦ g₁ x + g₂ x) S ≤
        holderSeminormOn α g₁ S + holderSeminormOn α g₂ S := by
  let B : ℝ := holderSeminormOn α g₁ S + holderSeminormOn α g₂ S
  have hB : 0 ≤ B := add_nonneg (holderSeminormOn_nonneg α g₁ S) (holderSeminormOn_nonneg α g₂ S)
  have hpt : ∀ x ∈ S, ∀ y ∈ S, dist (g₁ x + g₂ x) (g₁ y + g₂ y) ≤ B * dist x y ^ (α : ℝ) :=
    fun x hx y hy ↦ by
      rw [dist_eq_norm, show (g₁ x + g₂ x) - (g₁ y + g₂ y) = (g₁ x - g₁ y) + (g₂ x - g₂ y) by abel]
      calc ‖(g₁ x - g₁ y) + (g₂ x - g₂ y)‖
          ≤ dist (g₁ x) (g₁ y) + dist (g₂ x) (g₂ y) := by
            simpa [dist_eq_norm] using norm_add_le (g₁ x - g₁ y) (g₂ x - g₂ y)
        _ ≤ holderSeminormOn α g₁ S * dist x y ^ (α : ℝ) +
              holderSeminormOn α g₂ S * dist x y ^ (α : ℝ) :=
            add_le_add (dist_le_holderSeminormOn h₁ hx hy) (dist_le_holderSeminormOn h₂ hx hy)
        _ = B * dist x y ^ (α : ℝ) := ( add_mul _ _ _ ).symm
  have hhol : HolderOnWith B.toNNReal α (fun x ↦ g₁ x + g₂ x) S := fun x hx y hy ↦ by
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity), Real.coe_toNNReal _ hB]
    exact hpt x hx y hy
  exact ⟨⟨B.toNNReal, fun x y ↦ hhol x.1 x.2 y.1 y.2⟩,
    holderSeminormOn_le_of_holderOnWith hB hhol⟩

/-- Scalar-multiple rule for `holderSeminormOn`. -/
theorem holderSeminormOn_const_smul_le {E F : Type*} [MetricSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ≥0} {S : Set E} (c : ℝ) {g : E → F}
    (hg : MemHolder α (S.domRestrict g)) :
    MemHolder α (S.domRestrict (fun x ↦ c • g x)) ∧
      holderSeminormOn α (fun x ↦ c • g x) S ≤ |c| * holderSeminormOn α g S := by
  let B : ℝ := |c| * holderSeminormOn α g S
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg c) (holderSeminormOn_nonneg α g S)
  have hpt : ∀ x ∈ S, ∀ y ∈ S, dist (c • g x) (c • g y) ≤ B * dist x y ^ (α : ℝ) :=
    fun x hx y hy ↦ by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (dist_le_holderSeminormOn hg hx hy) (abs_nonneg c)
  have hhol : HolderOnWith B.toNNReal α (fun x ↦ c • g x) S := fun x hx y hy ↦ by
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity), Real.coe_toNNReal _ hB]
    exact hpt x hx y hy
  exact ⟨⟨B.toNNReal, fun x y ↦ hhol x.1 x.2 y.1 y.2⟩,
    holderSeminormOn_le_of_holderOnWith hB hhol⟩

/-- Linear combination of `C^{2,α}` bounds on a bounded nonempty open set `Ω ⊆ ℝ²`. -/
theorem c2_linear_comb_on_open {α : ℝ≥0} {Ω : Set R2}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {c₀ c₁ c₂ : ℝ} {u u₁ u₂ : R2 → ℝ}
    (heq : ∀ x ∈ Ω, u x = c₀ + c₁ * u₁ x + c₂ * u₂ x)
    (hd1₁ : ∀ x ∈ Ω, DifferentiableAt ℝ u₁ x)
    (hd2₁ : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u₁) x)
    (hm1₁ : MemHolder α (Ω.domRestrict (fderiv ℝ u₁)))
    (hm2₁ : MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u₁)))
    (hd1₂ : ∀ x ∈ Ω, DifferentiableAt ℝ u₂ x)
    (hd2₂ : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u₂) x)
    (hm1₂ : MemHolder α (Ω.domRestrict (fderiv ℝ u₂)))
    (hm2₂ : MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u₂))) :
    ((∀ x ∈ Ω, DifferentiableAt ℝ u x) ∧
     (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
     MemHolder α (Ω.domRestrict (fderiv ℝ u)) ∧
     MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u))) ∧
    (supNormOn (fderiv ℝ u) Ω ≤
       |c₁| * supNormOn (fderiv ℝ u₁) Ω + |c₂| * supNormOn (fderiv ℝ u₂) Ω ∧
     c1HolderSeminormOn α u Ω ≤
       |c₁| * c1HolderSeminormOn α u₁ Ω + |c₂| * c1HolderSeminormOn α u₂ Ω ∧
     supNormOn (iteratedFDeriv ℝ 2 u) Ω ≤
       |c₁| * supNormOn (iteratedFDeriv ℝ 2 u₁) Ω +
         |c₂| * supNormOn (iteratedFDeriv ℝ 2 u₂) Ω ∧
     c2HolderSeminormOn α u Ω ≤
       |c₁| * c2HolderSeminormOn α u₁ Ω + |c₂| * c2HolderSeminormOn α u₂ Ω) := by
  have hev_u : ∀ x ∈ Ω, u =ᶠ[𝓝 x] fun y ↦ c₀ + c₁ * u₁ y + c₂ * u₂ y := fun x hx ↦
    Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hx) heq
  have hhd1 : ∀ x ∈ Ω, HasFDerivAt u (c₁ • fderiv ℝ u₁ x + c₂ • fderiv ℝ u₂ x) x :=
    fun x hx ↦ by
      have hd := ((hasFDerivAt_const (𝕜 := ℝ) c₀ x).add
        (((hd1₁ x hx).hasFDerivAt).const_mul c₁)).add (((hd1₂ x hx).hasFDerivAt).const_mul c₂)
      rw [zero_add] at hd
      exact hd.congr_of_eventuallyEq (hev_u x hx)
  have hfd1_eq : ∀ x ∈ Ω, fderiv ℝ u x = c₁ • fderiv ℝ u₁ x + c₂ • fderiv ℝ u₂ x :=
    fun x hx ↦ (hhd1 x hx).fderiv
  have hev_fd1 : ∀ x ∈ Ω, fderiv ℝ u =ᶠ[𝓝 x] fun y ↦ c₁ • fderiv ℝ u₁ y + c₂ • fderiv ℝ u₂ y :=
    fun x hx ↦ Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hx) hfd1_eq
  have hhd2 : ∀ x ∈ Ω, HasFDerivAt (fderiv ℝ u)
      (c₁ • fderiv ℝ (fderiv ℝ u₁) x + c₂ • fderiv ℝ (fderiv ℝ u₂) x) x := fun x hx ↦
    ((((hd2₁ x hx).hasFDerivAt.const_smul c₁).add
      ((hd2₂ x hx).hasFDerivAt.const_smul c₂))).congr_of_eventuallyEq (hev_fd1 x hx)
  have hifd2_eq : ∀ x ∈ Ω,
      iteratedFDeriv ℝ 2 u x = c₁ • iteratedFDeriv ℝ 2 u₁ x + c₂ • iteratedFDeriv ℝ 2 u₂ x :=
    fun x hx ↦ by
      ext m; rw [iteratedFDeriv_two_apply, (hhd2 x hx).fderiv]; simp [iteratedFDeriv_two_apply]
  have hb1₁ := bddAbove_norm_image_of_memHolder hΩ_bdd hm1₁
  have hb1₂ := bddAbove_norm_image_of_memHolder hΩ_bdd hm1₂
  have hb2₁ := bddAbove_norm_image_of_memHolder hΩ_bdd hm2₁
  have hb2₂ := bddAbove_norm_image_of_memHolder hΩ_bdd hm2₂
  obtain ⟨hms1₁, hhs1₁⟩ := holderSeminormOn_const_smul_le c₁ hm1₁
  obtain ⟨hms1₂, hhs1₂⟩ := holderSeminormOn_const_smul_le c₂ hm1₂
  obtain ⟨hm_sum1, hh_sum1⟩ := holderSeminormOn_add_le hms1₁ hms1₂
  obtain ⟨hms2₁, hhs2₁⟩ := holderSeminormOn_const_smul_le c₁ hm2₁
  obtain ⟨hms2₂, hhs2₂⟩ := holderSeminormOn_const_smul_le c₂ hm2₂
  obtain ⟨hm_sum2, hh_sum2⟩ := holderSeminormOn_add_le hms2₁ hms2₂
  have hdom1 : Ω.domRestrict (fderiv ℝ u) =
      Ω.domRestrict (fun x ↦ c₁ • fderiv ℝ u₁ x + c₂ • fderiv ℝ u₂ x) := by
    funext x; exact hfd1_eq x.1 x.2
  have hdom2 : Ω.domRestrict (iteratedFDeriv ℝ 2 u) =
      Ω.domRestrict (fun x ↦ c₁ • iteratedFDeriv ℝ 2 u₁ x + c₂ • iteratedFDeriv ℝ 2 u₂ x) := by
    funext x; exact hifd2_eq x.1 x.2
  refine ⟨⟨fun x hx ↦ (hhd1 x hx).differentiableAt, fun x hx ↦ (hhd2 x hx).differentiableAt,
      hdom1 ▸ hm_sum1, hdom2 ▸ hm_sum2⟩, ?_, ?_, ?_, ?_⟩
  · refine supNormOn_le hΩ_ne fun x hx ↦ ?_
    rw [hfd1_eq x hx]
    calc ‖c₁ • fderiv ℝ u₁ x + c₂ • fderiv ℝ u₂ x‖
        ≤ |c₁| * ‖fderiv ℝ u₁ x‖ + |c₂| * ‖fderiv ℝ u₂ x‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using
            norm_add_le (c₁ • fderiv ℝ u₁ x) (c₂ • fderiv ℝ u₂ x)
      _ ≤ |c₁| * supNormOn (fderiv ℝ u₁) Ω + |c₂| * supNormOn (fderiv ℝ u₂) Ω :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_le_supNormOn hb1₁ hx) (abs_nonneg c₁))
            (mul_le_mul_of_nonneg_left (norm_le_supNormOn hb1₂ hx) (abs_nonneg c₂))
  · rw [c1HolderSeminormOn_def, c1HolderSeminormOn_def, c1HolderSeminormOn_def,
      holderSeminormOn_def, hdom1, ← holderSeminormOn_def]
    exact hh_sum1.trans (add_le_add hhs1₁ hhs1₂)
  · refine supNormOn_le hΩ_ne fun x hx ↦ ?_
    rw [hifd2_eq x hx]
    calc ‖c₁ • iteratedFDeriv ℝ 2 u₁ x + c₂ • iteratedFDeriv ℝ 2 u₂ x‖
        ≤ |c₁| * ‖iteratedFDeriv ℝ 2 u₁ x‖ + |c₂| * ‖iteratedFDeriv ℝ 2 u₂ x‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using
            norm_add_le (c₁ • iteratedFDeriv ℝ 2 u₁ x) (c₂ • iteratedFDeriv ℝ 2 u₂ x)
      _ ≤ |c₁| * supNormOn (iteratedFDeriv ℝ 2 u₁) Ω +
            |c₂| * supNormOn (iteratedFDeriv ℝ 2 u₂) Ω :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_le_supNormOn hb2₁ hx) (abs_nonneg c₁))
            (mul_le_mul_of_nonneg_left (norm_le_supNormOn hb2₂ hx) (abs_nonneg c₂))
  · rw [c2HolderSeminormOn_def, c2HolderSeminormOn_def, c2HolderSeminormOn_def,
      holderSeminormOn_def, hdom2, ← holderSeminormOn_def]
    exact hh_sum2.trans (add_le_add hhs2₁ hhs2₂)

/-! ### Unit-Scale Planar Newtonian Potential via Cauchy Transform -/

private def wirtingerToFDerivCLM : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (-(1 / 2 : ℝ)) •
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp
      (ContinuousLinearMap.mul ℝ ℂ))

private lemma wirtingerToFDerivCLM_apply (c v : ℂ) :
    wirtingerToFDerivCLM c v = -(1 / 2 : ℝ) * (c * v).re := by
  simp [wirtingerToFDerivCLM, ContinuousLinearMap.compL_apply]

private lemma norm_wirtingerToFDerivCLM_apply_le (c : ℂ) :
    ‖wirtingerToFDerivCLM c‖ ≤ (1 / 2 : ℝ) * ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    rw [wirtingerToFDerivCLM_apply, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm (c * v)).trans_eq (norm_mul c v)) (by norm_num)

private lemma fderiv_planarNewtonianKernel_convolution_eq_wirtinger {g : ℂ → ℝ}
    (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) (w : ℂ) :
    fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) w =
      wirtingerToFDerivCLM ((Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • (g z : ℂ)) := by
  have hweak := TauCeti.hasWeakFDerivOn_planarNewtonianKernel_convolution hg_cont hg_cpt ⊤
  have hu_c : ContinuousOn (TauCeti.planarNewtonianKernel ⋆ g)
      (⊤ : TopologicalSpace.Opens ℂ) :=
    (hg_cpt.continuous_convolution_right _ TauCeti.locallyIntegrable_planarNewtonianKernel
      hg_cont).continuousOn
  have hU_c : ContinuousOn
      (fderiv ℝ TauCeti.planarNewtonianKernel ⋆[(lsmul ℝ ℝ).flip] g)
      (⊤ : TopologicalSpace.Opens ℂ) :=
    (hg_cpt.continuous_convolution_right _ TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel
      hg_cont).continuousOn
  have hfd_eq : fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) w =
      (fderiv ℝ TauCeti.planarNewtonianKernel ⋆[(lsmul ℝ ℝ).flip] g) w :=
    hweak.fderiv_eq_of_continuousOn hu_c hU_c (Set.mem_univ w)
  have hfc : Continuous (fun z ↦ g (w - z)) := hg_cont.comp (continuous_const.sub continuous_id)
  have hfs : HasCompactSupport (fun z ↦ g (w - z)) :=
    hg_cpt.comp_homeomorph (Homeomorph.subLeft w)
  have hi : Integrable (fun z ↦ g (w - z) • fderiv ℝ TauCeti.planarNewtonianKernel z) :=
    TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel.integrable_smul_left_of_hasCompactSupport
      hfc hfs
  have hconv_apply (v : ℂ) :
      fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) w v =
        ∫ z, fderiv ℝ TauCeti.planarNewtonianKernel z v * g (w - z) := by
    rw [hfd_eq, MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
    rw [ContinuousLinearMap.integral_apply hi]
    exact integral_congr_ae (.of_forall fun z ↦ by simp [mul_comm])
  have hi_v (v : ℂ) :
      Integrable (fun z ↦ fderiv ℝ TauCeti.planarNewtonianKernel z v * g (w - z)) := by
    simpa [mul_comm] using hi.apply_continuousLinearMap v
  have hiC (v : ℂ) :
      Integrable (fun z ↦ (fderiv ℝ TauCeti.planarNewtonianKernel z v : ℂ) * (g (w - z) : ℂ)) := by
    simpa using Complex.ofRealCLM.integrable_comp (hi_v v)
  have hiEq (v : ℂ) :
      ((∫ z, fderiv ℝ TauCeti.planarNewtonianKernel z v * g (w - z) : ℝ) : ℂ) =
        ∫ z, (fderiv ℝ TauCeti.planarNewtonianKernel z v : ℂ) * (g (w - z) : ℂ) := by
    simpa using (Complex.ofRealCLM.integral_comp_comm (hi_v v)).symm
  have hswap : (∫ z, (w - z)⁻¹ * (g z : ℂ)) = ∫ z, z⁻¹ * (g (w - z) : ℂ) := by
    simpa only [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun z : ℂ ↦ (w - z)⁻¹ * (g z : ℂ)) volume w).symm
  have hT_eq : (Real.pi : ℂ)⁻¹ • (∫ z, (w - z)⁻¹ • (g z : ℂ)) =
      -2 * ((fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) w 1 : ℂ) -
        Complex.I * (fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) w Complex.I : ℂ)) := by
    simp only [smul_eq_mul]
    rw [hswap]
    calc (Real.pi : ℂ)⁻¹ * ∫ z, z⁻¹ * (g (w - z) : ℂ)
        = ∫ z, ((Real.pi : ℂ)⁻¹ * z⁻¹) * (g (w - z) : ℂ) := by
            rw [← integral_const_mul]; congr 1; funext z; ring
      _ = ∫ z, (-2 : ℂ) * ((fderiv ℝ TauCeti.planarNewtonianKernel z 1 : ℂ) * (g (w - z) : ℂ) -
            Complex.I *
              ((fderiv ℝ TauCeti.planarNewtonianKernel z Complex.I : ℂ) * (g (w - z) : ℂ))) := by
            congr 1; funext z
            rw [TauCeti.pi_inv_mul_inv_eq_fderiv_planarNewtonianKernel z]; ring
      _ = -2 * ((∫ z, (fderiv ℝ TauCeti.planarNewtonianKernel z 1 : ℂ) * (g (w - z) : ℂ)) -
            Complex.I *
              (∫ z, (fderiv ℝ TauCeti.planarNewtonianKernel z Complex.I : ℂ) *
                (g (w - z) : ℂ))) := by
            rw [integral_const_mul, integral_sub (hiC 1) ((hiC Complex.I).const_mul Complex.I),
              integral_const_mul]
      _ = _ := by rw [← hiEq 1, ← hiEq Complex.I, ← hconv_apply 1, ← hconv_apply Complex.I]
  ext v
  rw [hT_eq, wirtingerToFDerivCLM_apply]
  have hv_decomp : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, show (2 : ℂ).re = 2 from rfl, show (2 : ℂ).im = 0 from rfl]
  ring

private lemma norm_sub_inv_sub_sub_inv_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {w₁ w₂ z : ℂ} (hw : w₁ ≠ w₂) (hz₁ : z ≠ w₁) (hz₂ : z ≠ w₂) :
    ‖(w₁ - z)⁻¹ - (w₂ - z)⁻¹‖ ≤
      3 * ‖w₁ - w₂‖ ^ (α : ℝ) *
        (‖w₁ - z‖ ^ (-(1 + (α : ℝ))) + ‖w₂ - z‖ ^ (-(1 + (α : ℝ)))) := by
  set δ := ‖w₁ - w₂‖
  set a := ‖w₁ - z‖
  set b := ‖w₂ - z‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have ha : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hz₁.symm)
  have hb : 0 < b := norm_pos_iff.mpr (sub_ne_zero.mpr hz₂.symm)
  have hnear : ∀ {t : ℝ}, 0 < t → t ≤ 3 * δ →
      t⁻¹ ≤ 3 * δ ^ (α : ℝ) * t ^ (-(1 + (α : ℝ))) := fun {t} ht ht_le ↦ by
    have h3 : (3 : ℝ) ^ (α : ℝ) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le).trans_eq (Real.rpow_one 3)
    have ht_pow : t ^ (α : ℝ) ≤ 3 * δ ^ (α : ℝ) :=
      (Real.rpow_le_rpow ht.le ht_le hα0.le).trans
        ((Real.mul_rpow (by norm_num) hδ.le).trans_le
          (mul_le_mul_of_nonneg_right h3 (by positivity)))
    have hid : t ^ (α : ℝ) * t ^ (-(1 + (α : ℝ))) = t⁻¹ := by
      rw [← Real.rpow_add ht, show (α : ℝ) + -(1 + (α : ℝ)) = -1 by ring, Real.rpow_neg_one]
    calc t⁻¹ = t ^ (α : ℝ) * t ^ (-(1 + (α : ℝ))) := hid.symm
      _ ≤ (3 * δ ^ (α : ℝ)) * t ^ (-(1 + (α : ℝ))) :=
          mul_le_mul_of_nonneg_right ht_pow (by positivity)
  rcases le_or_gt a (2 * δ) with hle | hgt
  · have hb_le : b ≤ 3 * δ := by
      have htri : b ≤ a + δ := by
        simpa only [a, b, δ, show w₂ - z = (w₁ - z) - (w₁ - w₂) by abel] using
          norm_sub_le (w₁ - z) (w₁ - w₂)
      linarith
    have hsum : ‖(w₁ - z)⁻¹ - (w₂ - z)⁻¹‖ ≤ a⁻¹ + b⁻¹ :=
      (norm_sub_le _ _).trans_eq (by simp [a, b])
    linarith [hnear ha (by linarith), hnear hb hb_le]
  · have hb_gt : a / 2 < b := by
      have htri : a ≤ b + δ := by
        simpa only [a, b, δ, show w₁ - z = (w₂ - z) + (w₁ - w₂) by abel] using
          norm_add_le (w₂ - z) (w₁ - w₂)
      linarith
    have hdiff_eq : (w₁ - z)⁻¹ - (w₂ - z)⁻¹ = (w₂ - w₁) / ((w₁ - z) * (w₂ - z)) := by
      field_simp [sub_ne_zero.mpr hz₁.symm, sub_ne_zero.mpr hz₂.symm]; ring
    have hn_eq : ‖(w₁ - z)⁻¹ - (w₂ - z)⁻¹‖ = δ / (a * b) := by
      rw [hdiff_eq, norm_div, norm_mul, norm_sub_rev]
    have hdiv : δ / (a * b) ≤ 2 * δ * a ^ (-2 : ℝ) := by
      have h1 : δ / (a * b) ≤ δ / (a * (a / 2)) :=
        div_le_div_of_nonneg_left hδ.le (by positivity)
          (mul_le_mul_of_nonneg_left hb_gt.le ha.le)
      have h2 : δ / (a * (a / 2)) = 2 * δ * a ^ (-2 : ℝ) := by
        rw [Real.rpow_neg ha.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [ha.ne']
      exact h1.trans_eq h2
    have hδ_split : δ ≤ δ ^ (α : ℝ) * a ^ (1 - (α : ℝ)) := by
      calc δ = δ ^ (α : ℝ) * δ ^ (1 - (α : ℝ)) := by
            rw [← Real.rpow_add hδ, show (α : ℝ) + (1 - (α : ℝ)) = 1 by ring, Real.rpow_one]
        _ ≤ δ ^ (α : ℝ) * a ^ (1 - (α : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hδ.le (by linarith) (by linarith)) (by positivity)
    have ha_comb : a ^ (1 - (α : ℝ)) * a ^ (-2 : ℝ) = a ^ (-(1 + (α : ℝ))) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    have hmain : 2 * δ * a ^ (-2 : ℝ) ≤ 2 * δ ^ (α : ℝ) * a ^ (-(1 + (α : ℝ))) := by
      calc 2 * δ * a ^ (-2 : ℝ)
          ≤ 2 * (δ ^ (α : ℝ) * a ^ (1 - (α : ℝ))) * a ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hδ_split (by norm_num)) (by positivity)
        _ = 2 * δ ^ (α : ℝ) * (a ^ (1 - (α : ℝ)) * a ^ (-2 : ℝ)) := by ring
        _ = 2 * δ ^ (α : ℝ) * a ^ (-(1 + (α : ℝ))) := by rw [ha_comb]
    have hb_nn : 0 ≤ b ^ (-(1 + (α : ℝ))) := by positivity
    have hδa_nn : 0 ≤ δ ^ (α : ℝ) * a ^ (-(1 + (α : ℝ))) := by positivity
    have hδb_nn : 0 ≤ δ ^ (α : ℝ) * b ^ (-(1 + (α : ℝ))) := by positivity
    rw [hn_eq]
    linarith [hdiv.trans hmain]

private lemma cauchy_global_and_holder_of_sup {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {r_supp M : ℝ} (hr : 0 < r_supp) (hM : 0 ≤ M) {g : ℂ → ℝ}
    (hg_cont : Continuous g) (hsupp : Function.support g ⊆ Metric.closedBall 0 r_supp)
    (hg_le : ∀ z, ‖g z‖ ≤ M) :
    let T : ℂ → ℂ := fun w ↦ (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • (g z : ℂ)
    (∀ w : ℂ, ‖T w‖ ≤ 6 * r_supp * M) ∧
    (∀ w₁ ∈ Metric.closedBall (0 : ℂ) r_supp, ∀ w₂ ∈ Metric.closedBall (0 : ℂ) r_supp,
      dist (T w₁) (T w₂) ≤
        (12 * (3 * r_supp) ^ (1 - (α : ℝ)) / (1 - (α : ℝ))) * M * dist w₁ w₂ ^ (α : ℝ)) := by
  intro T
  have hsC : Function.support (fun z ↦ (g z : ℂ)) ⊆ Metric.closedBall 0 r_supp :=
    (Function.support_comp_subset Complex.ofReal_zero g).trans hsupp
  have hMC : ∀ z : ℂ, ‖(g z : ℂ)‖ ≤ M := fun z ↦ by simpa using hg_le z
  refine ⟨fun w ↦ ?_, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  · rcases le_or_gt ‖w‖ (2 * r_supp) with hw_in | hw_out
    · have hw_cb : w ∈ Metric.closedBall (0 : ℂ) (2 * r_supp) := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      exact (TauCeti.norm_pi_inv_smul_integral_sub_inv_smul_le hr.le (by positivity) hsC hMC
        hw_cb).trans_eq (by ring)
    · have hzero_out : ∀ z ∉ Metric.closedBall (0 : ℂ) r_supp,
          (w - z)⁻¹ • (g z : ℂ) = 0 := fun z hz ↦ by
        have hg0 : g z = 0 := by_contra fun hne ↦ hz (hsupp (Function.mem_support.mpr hne))
        simp [hg0]
      have hsep : ∀ z ∈ Metric.closedBall (0 : ℂ) r_supp, r_supp ≤ ‖w - z‖ := fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        linarith [norm_sub_norm_le w z]
      have hcont_on : ContinuousOn (fun z : ℂ ↦ (w - z)⁻¹ • (g z : ℂ))
          (Metric.closedBall 0 r_supp) :=
        (ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun z hz ↦
          norm_ne_zero_iff.mp (lt_of_lt_of_le hr (hsep z hz)).ne').smul
          (Complex.continuous_ofReal.comp hg_cont).continuousOn
      have hion : IntegrableOn (fun z : ℂ ↦ (w - z)⁻¹ • (g z : ℂ))
          (Metric.closedBall 0 r_supp) :=
        hcont_on.integrableOn_compact (isCompact_closedBall 0 r_supp)
      have heq_int : (∫ z, (w - z)⁻¹ • (g z : ℂ)) =
          ∫ z in Metric.closedBall 0 r_supp, (w - z)⁻¹ • (g z : ℂ) := by
        rw [← integral_indicator measurableSet_closedBall]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ Metric.closedBall (0 : ℂ) r_supp
        · rw [Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz]; exact hzero_out z hz
      have hvol : volume.real (Metric.closedBall (0 : ℂ) r_supp) = Real.pi * r_supp ^ 2 := by
        rw [Measure.real, volume.addHaar_closedBall (0 : ℂ) hr.le, Complex.finrank_real_complex,
          complex_volume_ball 0 zero_le_one, one_pow, mul_one,
          mul_comm, ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.pi_pos.le,
          ENNReal.toReal_ofReal (sq_nonneg _)]
      dsimp only [T]
      rw [heq_int, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      calc Real.pi⁻¹ * ‖∫ z in Metric.closedBall 0 r_supp, (w - z)⁻¹ • (g z : ℂ)‖
          ≤ Real.pi⁻¹ * ∫ z in Metric.closedBall 0 r_supp, ‖(w - z)⁻¹ • (g z : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ ≤ Real.pi⁻¹ * ∫ _ in Metric.closedBall (0 : ℂ) r_supp, r_supp⁻¹ * M := by
            refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hion.norm
              (integrableOn_const (C := r_supp⁻¹ * M) (hs := measure_closedBall_lt_top.ne))
              measurableSet_closedBall fun z hz ↦ ?_) (by positivity)
            rw [norm_smul, norm_inv]
            exact mul_le_mul (inv_anti₀ hr (hsep z hz)) (hMC z) (norm_nonneg _) (by positivity)
        _ = r_supp * M := by
            rw [setIntegral_const, smul_eq_mul, hvol]
            field_simp [Real.pi_ne_zero, hr.ne']
        _ ≤ 6 * r_supp * M := by nlinarith
  · rcases eq_or_ne w₁ w₂ with rfl | hw_ne
    · simp [Real.zero_rpow hα0.ne']
    · have hint_i (w : ℂ) : IntegrableOn (fun z : ℂ ↦ (w - z)⁻¹ * (g z : ℂ))
          (Metric.closedBall 0 r_supp) := by
        have hloc := ((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
          (isCompact_closedBall (0 : ℂ) r_supp))
        refine (hloc.norm.mul_const M).mono'
          (((measurable_const.sub measurable_id).inv.mul
            (Complex.continuous_ofReal.comp hg_cont).measurable).aestronglyMeasurable)
          (ae_of_all _ fun z ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hMC z) (norm_nonneg _)
      have heq_cb (w : ℂ) : (∫ z, (w - z)⁻¹ • (g z : ℂ)) =
          ∫ z in Metric.closedBall 0 r_supp, (w - z)⁻¹ * (g z : ℂ) := by
        rw [← integral_indicator measurableSet_closedBall]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ Metric.closedBall (0 : ℂ) r_supp
        · simp [hz]
        · have hg0 : g z = 0 := by_contra fun hne ↦ hz (hsupp (Function.mem_support.mpr hne))
          simp [hz, hg0]
      have hT_diff : T w₁ - T w₂ = (Real.pi : ℂ)⁻¹ •
          ∫ z in Metric.closedBall 0 r_supp, ((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * (g z : ℂ) := by
        dsimp only [T]
        rw [heq_cb w₁, heq_cb w₂, ← smul_sub, ← integral_sub (hint_i w₁) (hint_i w₂)]
        congr 2; funext z; ring
      have hsub_ball (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) r_supp) :
          Metric.closedBall (0 : ℂ) r_supp ⊆ Metric.ball w (3 * r_supp) := fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hw hz
        rw [Metric.mem_ball, dist_eq_norm]
        linarith [norm_sub_le z w]
      have hrpow_int (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) r_supp) :
          IntegrableOn (fun z : ℂ ↦ ‖w - z‖ ^ (-(1 + (α : ℝ))))
            (Metric.closedBall 0 r_supp) ∧
          (∫ z in Metric.closedBall 0 r_supp, ‖w - z‖ ^ (-(1 + (α : ℝ)))) ≤
            2 * Real.pi * ((3 * r_supp) ^ (1 - (α : ℝ)) / (1 - (α : ℝ))) := by
        have hs_gt : -(Module.finrank ℝ ℂ : ℝ) < -(1 + (α : ℝ)) := by
          rw [Complex.finrank_real_complex]; push_cast; linarith
        have hib : IntegrableOn (fun z : ℂ ↦ ‖w - z‖ ^ (-(1 + (α : ℝ))))
            (Metric.ball w (3 * r_supp)) :=
          TauCeti.integrableOn_norm_sub_rpow_ball hs_gt w
        refine ⟨hib.mono_set (hsub_ball w hw), ?_⟩
        calc (∫ z in Metric.closedBall 0 r_supp, ‖w - z‖ ^ (-(1 + (α : ℝ))))
            ≤ ∫ z in Metric.ball w (3 * r_supp), ‖w - z‖ ^ (-(1 + (α : ℝ))) :=
              setIntegral_mono_set hib (ae_of_all _ fun _ ↦ by positivity)
                (hsub_ball w hw).eventuallySubset
          _ = 2 * Real.pi * ((3 * r_supp) ^ (1 - (α : ℝ)) / (1 - (α : ℝ))) := by
              rw [TauCeti.integral_norm_sub_rpow_ball hs_gt (by positivity) w,
                Complex.finrank_real_complex]
              simp only [Nat.cast_ofNat, Measure.real, complex_volume_ball 0 zero_le_one, one_pow,
                mul_one, ENNReal.toReal_ofReal Real.pi_pos.le,
                show (2 : ℝ) + -(1 + (α : ℝ)) = 1 - (α : ℝ) by ring]
      obtain ⟨hir1, hval1⟩ := hrpow_int w₁ hw₁
      obtain ⟨hir2, hval2⟩ := hrpow_int w₂ hw₂
      have hnull : volume ({w₁} ∪ {w₂} : Set ℂ) = 0 :=
        measure_union_null (measure_singleton w₁) (measure_singleton w₂)
      have hae_le : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) r_supp)),
          ‖((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * (g z : ℂ)‖ ≤
            (3 * M * ‖w₁ - w₂‖ ^ (α : ℝ)) *
              (‖w₁ - z‖ ^ (-(1 + (α : ℝ))) + ‖w₂ - z‖ ^ (-(1 + (α : ℝ)))) := by
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with z hz
        simp only [mem_union, mem_singleton_iff, not_or] at hz
        rw [norm_mul]
        calc ‖(w₁ - z)⁻¹ - (w₂ - z)⁻¹‖ * ‖(g z : ℂ)‖
            ≤ (3 * ‖w₁ - w₂‖ ^ (α : ℝ) *
                (‖w₁ - z‖ ^ (-(1 + (α : ℝ))) + ‖w₂ - z‖ ^ (-(1 + (α : ℝ))))) * M :=
              mul_le_mul (norm_sub_inv_sub_sub_inv_le hα0 hα1 hw_ne hz.1 hz.2) (hMC z)
                (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hint_diff : IntegrableOn (fun z : ℂ ↦ ((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * (g z : ℂ))
          (Metric.closedBall 0 r_supp) :=
        ((hint_i w₁).sub (hint_i w₂)).congr_fun (fun _ _ ↦ (sub_mul _ _ _).symm)
          measurableSet_closedBall
      have hint_maj : IntegrableOn
          (fun z : ℂ ↦ (3 * M * ‖w₁ - w₂‖ ^ (α : ℝ)) *
            (‖w₁ - z‖ ^ (-(1 + (α : ℝ))) + ‖w₂ - z‖ ^ (-(1 + (α : ℝ)))))
          (Metric.closedBall 0 r_supp) :=
        (hir1.add hir2).const_mul _
      rw [dist_eq_norm, hT_diff, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hint_le : ‖∫ z in Metric.closedBall 0 r_supp,
            ((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * (g z : ℂ)‖ ≤
          (3 * M * ‖w₁ - w₂‖ ^ (α : ℝ)) *
            (4 * Real.pi * ((3 * r_supp) ^ (1 - (α : ℝ)) / (1 - (α : ℝ)))) := by
        calc ‖∫ z in Metric.closedBall 0 r_supp, ((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * (g z : ℂ)‖
            ≤ ∫ z in Metric.closedBall 0 r_supp,
                ‖((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * (g z : ℂ)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ z in Metric.closedBall 0 r_supp,
                (3 * M * ‖w₁ - w₂‖ ^ (α : ℝ)) *
                  (‖w₁ - z‖ ^ (-(1 + (α : ℝ))) + ‖w₂ - z‖ ^ (-(1 + (α : ℝ)))) :=
              integral_mono_ae hint_diff.norm hint_maj hae_le
          _ = (3 * M * ‖w₁ - w₂‖ ^ (α : ℝ)) *
                ((∫ z in Metric.closedBall 0 r_supp, ‖w₁ - z‖ ^ (-(1 + (α : ℝ)))) +
                 (∫ z in Metric.closedBall 0 r_supp, ‖w₂ - z‖ ^ (-(1 + (α : ℝ))))) := by
              rw [integral_const_mul, integral_add hir1 hir2]
          _ ≤ (3 * M * ‖w₁ - w₂‖ ^ (α : ℝ)) *
                (4 * Real.pi * ((3 * r_supp) ^ (1 - (α : ℝ)) / (1 - (α : ℝ)))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc Real.pi⁻¹ * ‖∫ z in Metric.closedBall 0 r_supp,
              ((w₁ - z)⁻¹ - (w₂ - z)⁻¹) * (g z : ℂ)‖
          ≤ Real.pi⁻¹ * ((3 * M * ‖w₁ - w₂‖ ^ (α : ℝ)) *
              (4 * Real.pi * ((3 * r_supp) ^ (1 - (α : ℝ)) / (1 - (α : ℝ))))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (12 * (3 * r_supp) ^ (1 - (α : ℝ)) / (1 - (α : ℝ))) * M *
              dist w₁ w₂ ^ (α : ℝ) := by
            rw [dist_eq_norm]; field_simp [Real.pi_ne_zero]; ring

/-! ### Rescaling Between `ℝ²` and `ℂ` and Proposition 5.3 (`prop3`) -/

private lemma integral_complex_comp_inv_smul {R : ℝ} (hR : 0 < R) (G : ℂ → ℝ) :
    ∫ w : ℂ, G (R⁻¹ • w) = R ^ 2 * ∫ z : ℂ, G z := by
  let L_e : ℂ ≃L[ℝ] ℂ :=
    { toFun := fun w ↦ R⁻¹ • w
      map_add' := smul_add R⁻¹
      map_smul' := fun c w ↦ smul_comm R⁻¹ c w
      invFun := fun z ↦ R • z
      left_inv := fun w ↦ smul_inv_smul₀ hR.ne' w
      right_inv := fun z ↦ inv_smul_smul₀ hR.ne' z
      continuous_toFun := continuous_const_smul R⁻¹
      continuous_invFun := continuous_const_smul R }
  have hmap_eq : Measure.map (fun w : ℂ ↦ R⁻¹ • w) (volume : Measure ℂ) =
      ENNReal.ofReal (R ^ 2) • (volume : Measure ℂ) := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hR.ne'), Complex.finrank_real_complex]
    congr 2
    rw [inv_pow, inv_inv, abs_of_nonneg (sq_nonneg R)]
  have hemb := L_e.toHomeomorph.measurableEmbedding
  have hint := hemb.integral_map (μ := (volume : Measure ℂ)) G
  change (∫ y, G y ∂Measure.map (fun w : ℂ ↦ R⁻¹ • w) volume) = ∫ w, G (R⁻¹ • w) at hint
  rw [← hint, hmap_eq, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg R), smul_eq_mul]

private lemma newtonian_rescaled_identity {R : ℝ} (hR : 0 < R) {f : R2 → ℝ}
    (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f) (x : R2) :
    let f_R : ℂ → ℝ := fun z ↦ f (R • planeToComplex.symm z)
    (∫ y : R2, f y * fundamentalSolution2D (x - y)) =
      (-(2 * Real.pi)⁻¹ * R ^ 2 * Real.log R * ∫ z : ℂ, f_R z) +
        R ^ 2 * (TauCeti.planarNewtonianKernel ⋆ f_R) (R⁻¹ • planeToComplex x) := by
  intro f_R
  let w_x : ℂ := R⁻¹ • planeToComplex x
  have hfR_cont : Continuous f_R :=
    hf_cont.comp (continuous_const_smul R |>.comp planeToComplex.symm.continuous)
  let h_e : ℂ ≃ₜ R2 :=
    { toFun := fun z ↦ R • planeToComplex.symm z
      invFun := fun y ↦ R⁻¹ • planeToComplex y
      left_inv := fun z ↦ by
        dsimp only
        rw [LinearIsometryEquiv.map_smul, LinearIsometryEquiv.apply_symm_apply,
          inv_smul_smul₀ hR.ne']
      right_inv := fun y ↦ by
        dsimp only
        rw [LinearIsometryEquiv.map_smul, LinearIsometryEquiv.symm_apply_apply,
          smul_inv_smul₀ hR.ne']
      continuous_toFun := (continuous_const_smul R).comp planeToComplex.symm.continuous
      continuous_invFun := (continuous_const_smul R⁻¹).comp planeToComplex.continuous }
  have hfR_cpt : HasCompactSupport f_R := hf_cpt.comp_homeomorph h_e
  have hstep1 : (∫ y : R2, f y * fundamentalSolution2D (x - y)) =
      ∫ w : ℂ, f (planeToComplex.symm w) *
        fundamentalSolution2D (x - planeToComplex.symm w) := by
    simpa using (planeToComplex.symm.measurePreserving.integral_comp
      planeToComplex.symm.toHomeomorph.measurableEmbedding
      (fun y : R2 ↦ f y * fundamentalSolution2D (x - y))).symm
  let G : ℂ → ℝ := fun z ↦ f_R z * TauCeti.planarNewtonianKernel (R • (w_x - z))
  have hstep2 : (∫ w : ℂ, f (planeToComplex.symm w) *
        fundamentalSolution2D (x - planeToComplex.symm w)) = R ^ 2 * ∫ z : ℂ, G z := by
    rw [← integral_complex_comp_inv_smul hR G]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [G, f_R, w_x]
    rw [LinearIsometryEquiv.map_smul, smul_inv_smul₀ hR.ne',
      fundamentalSolution2D_eq_planarNewtonianKernel, map_sub,
      LinearIsometryEquiv.apply_symm_apply, smul_sub, smul_inv_smul₀ hR.ne',
      smul_inv_smul₀ hR.ne']
  have hint_fR : Integrable f_R volume := hfR_cont.integrable_of_hasCompactSupport hfR_cpt
  have hint_conv : Integrable (fun z : ℂ ↦ TauCeti.planarNewtonianKernel (w_x - z) * f_R z) := by
    simpa [smul_eq_mul] using
      (hfR_cpt.convolutionExists_right (lsmul ℝ ℝ) TauCeti.locallyIntegrable_planarNewtonianKernel
        hfR_cont w_x).integrable_swap
  have hae_G : G =ᵐ[volume] fun z ↦
      (-(2 * Real.pi)⁻¹ * Real.log R) * f_R z +
        TauCeti.planarNewtonianKernel (w_x - z) * f_R z := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℂ)) w_x)]
      with z hz
    have hne : w_x - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    dsimp only [G]
    rw [TauCeti.planarNewtonianKernel_def, TauCeti.planarNewtonianKernel_def,
      norm_smul, Real.norm_of_nonneg hR.le,
      Real.log_mul hR.ne' (norm_ne_zero_iff.mpr hne)]
    ring
  rw [hstep1, hstep2, integral_congr_ae hae_G,
    integral_add (hint_fR.const_mul _) hint_conv, integral_const_mul,
    MeasureTheory.convolution_lsmul_swap]
  simp only [smul_eq_mul]; ring

private lemma newtonian_potential_annulus_core {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d : ℝ}, 0 < d → c₀ * d ≤ R →
      ∀ {f : R2 → ℝ}, MemHolder α f →
        Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3) →
        let Ω := annulusSet 0 R (R + d)
        let u : R2 → ℝ := fun x ↦ ∫ y, f y * fundamentalSolution2D (x - y)
        ((∀ x, DifferentiableAt ℝ u x) ∧
         (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
         BddAbove ((fun x ↦ ‖fderiv ℝ u x‖) '' Set.univ) ∧
         MemHolder α (Ω.domRestrict (fderiv ℝ u)) ∧
         MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u))) ∧
        (supNormOn (fderiv ℝ u) Set.univ ≤ C * R * supNormOn f Set.univ ∧
         c1HolderSeminormOn α u Ω ≤ C * R ^ (1 - (α : ℝ)) * supNormOn f Set.univ ∧
         supNormOn (iteratedFDeriv ℝ 2 u) Ω ≤ C * R ^ (α : ℝ) * holderSeminormOn α f Set.univ ∧
         (∀ β γ : Fin 2,
           supNormOn (fun x ↦ iteratedFDeriv ℝ 2 u x
             ![EuclideanSpace.single β 1, EuclideanSpace.single γ 1]) Ω ≤
             C * R ^ (α : ℝ) * holderSeminormOn α f Set.univ +
               (if β = γ then (1 / 2 : ℝ) else 0) * supNormOn f Set.univ) ∧
         c2HolderSeminormOn α u Ω ≤ C * holderSeminormOn α f Set.univ) := by
  let r_supp : ℝ := 1 + c₀⁻¹
  have hr_pos : 0 < r_supp := by dsimp [r_supp]; positivity
  have hα_nn : 0 < α := NNReal.coe_pos.mp hα0
  have hα1_nn : α < 1 := by exact_mod_cast hα1
  obtain ⟨C_TC, hC_TC⟩ :=
    TauCeti.exists_contDiffOn_holderOnWith_fderiv_pi_inv_smul_integral_sub_inv_smul_real
      hα_nn hα1_nn 0 hr_pos.le hr_pos.le
  let C_1 : ℝ := 6 * (3 * r_supp) ^ (1 - (α : ℝ)) / (1 - (α : ℝ))
  let C_2 : ℝ := (C_TC : ℝ) * (1 + c₀⁻¹ ^ (α : ℝ))
  let C_tot : ℝ := max (max (3 * r_supp) C_1) (max C_2 1)
  refine ⟨C_tot, by dsimp [C_tot, C_1, C_2, r_supp]; positivity,
    fun {R d} hd hRd {f} hf hsupp ↦ ?_⟩
  dsimp only
  set Ω := annulusSet (0 : R2) R (R + d)
  set Ω' := annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3)
  set u : R2 → ℝ := fun x ↦ ∫ y, f y * fundamentalSolution2D (x - y)
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hd_le_R : d ≤ c₀⁻¹ * R := by rw [← div_eq_inv_mul, le_div_iff₀ hc₀, mul_comm]; exact hRd
  have hf_cont : Continuous f := by
    obtain ⟨_, hCf⟩ := hf; exact hCf.continuous hα_nn
  have hΩ'_sub_cb : Ω' ⊆ Metric.closedBall 0 (R + d) := fun y hy ↦ by
    rw [mem_annulusSet_iff, dist_zero_right] at hy
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [hy.2])
  have hf_cpt : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + d))
      (hsupp.trans hΩ'_sub_cb)
  let M : ℝ := supNormOn f Set.univ
  have hM_nn : 0 ≤ M := supNormOn_nonneg Set.univ_nonempty
  have hf_bdd : BddAbove ((fun y ↦ ‖f y‖) '' Set.univ) := by
    obtain ⟨B₀, hB₀⟩ := hf_cpt.exists_bound_of_continuous hf_cont
    exact ⟨B₀, by rintro _ ⟨y, _, rfl⟩; exact hB₀ y⟩
  have hf_le_M : ∀ y, ‖f y‖ ≤ M := fun y ↦ norm_le_supNormOn hf_bdd (Set.mem_univ y)
  let H_f : ℝ := holderSeminormOn α f Set.univ
  have hHf_nn : 0 ≤ H_f := holderSeminormOn_nonneg α f Set.univ
  have hf_univ_mem : MemHolder α ((Set.univ : Set R2).domRestrict f) := by
    obtain ⟨Cf, hCf⟩ := hf; exact ⟨Cf, fun x y ↦ hCf x.1 y.1⟩
  let f_R : ℂ → ℝ := fun z ↦ f (R • planeToComplex.symm z)
  have hfR_supp : Function.support f_R ⊆ Metric.closedBall 0 r_supp := fun z hz ↦ by
    have hmem := hsupp (Function.mem_support.mpr (Function.mem_support.mp hz))
    rw [mem_annulusSet_iff, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
      LinearIsometryEquiv.norm_map] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : R * ‖z‖ ≤ R * r_supp := by dsimp [r_supp]; linarith [hmem.2, hd_le_R]
    exact le_of_mul_le_mul_left h1 hR
  have hfR_zero_in : ∀ z : ℂ, ‖z‖ ≤ 1 → f_R z = 0 := fun z hz ↦ by
    by_contra hne
    have hmem := hsupp (Function.mem_support.mpr hne)
    rw [mem_annulusSet_iff, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
      LinearIsometryEquiv.norm_map] at hmem
    nlinarith [hmem.1]
  let H_R : ℝ := R ^ (α : ℝ) * H_f
  have hHR_nn : 0 ≤ H_R := by positivity
  have hfR_hol : HolderWith H_R.toNNReal α f_R :=
    holderWith_of_dist_bound (M := H_R) hHR_nn fun z₁ z₂ ↦ by
      have hinc := dist_le_holderSeminormOn hf_univ_mem
        (Set.mem_univ (R • planeToComplex.symm z₁)) (Set.mem_univ (R • planeToComplex.symm z₂))
      have hd_eq : dist (R • planeToComplex.symm z₁) (R • planeToComplex.symm z₂) =
          R * dist z₁ z₂ := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, ← map_sub,
          LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      rw [hd_eq, Real.mul_rpow hR.le dist_nonneg] at hinc
      exact hinc.trans_eq (by dsimp [H_R, H_f]; ring)
  let M_osc : ℝ := c₀⁻¹ ^ (α : ℝ) * H_R
  have hMosc_nn : 0 ≤ M_osc := by positivity
  have hfR_le_osc : ∀ z : ℂ, ‖f_R z‖ ≤ M_osc.toNNReal := fun z ↦ by
    rw [Real.coe_toNNReal _ hMosc_nn]
    by_cases hz_supp : z ∈ Function.support f_R
    · have hz_cb := hfR_supp hz_supp
      rw [Metric.mem_closedBall, dist_zero_right] at hz_cb
      have hz_gt1 : 1 < ‖z‖ := by
        by_contra hle; exact hz_supp (hfR_zero_in z (not_lt.mp hle))
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz_gt1
      let z₀ : ℂ := (‖z‖⁻¹ : ℝ) • z
      have hz₀_norm : ‖z₀‖ = 1 := by simp [z₀, inv_mul_cancel₀ hz_pos.ne']
      have hz₀_zero : f_R z₀ = 0 := hfR_zero_in z₀ hz₀_norm.le
      have hdist_z : dist z z₀ ≤ c₀⁻¹ := by
        have hsub : z - z₀ = (1 - ‖z‖⁻¹ : ℝ) • z := by
          dsimp [z₀]; push_cast; ring
        have hnn : 0 ≤ 1 - ‖z‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hz_gt1.le)
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hnn, sub_mul, one_mul,
          inv_mul_cancel₀ hz_pos.ne']
        dsimp [r_supp] at hz_cb; linarith
      have hinc := holderWith_dist_le hfR_hol z z₀
      rw [Real.coe_toNNReal _ hHR_nn, hz₀_zero, dist_zero_right] at hinc
      exact hinc.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hdist_z hα0.le) hHR_nn).trans_eq (by dsimp [M_osc]; ring))
    · rw [Function.notMem_support.mp hz_supp, norm_zero]; exact hMosc_nn
  have hfR_le_M : ∀ z : ℂ, ‖f_R z‖ ≤ M := fun z ↦ hf_le_M _
  have hfR_cont : Continuous f_R := hfR_hol.continuous hα_nn
  have hfR_cpt : HasCompactSupport f_R :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r_supp) hfR_supp
  let u₁ : ℂ → ℝ := TauCeti.planarNewtonianKernel ⋆ f_R
  let T : ℂ → ℂ := fun w ↦ (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • (f_R z : ℂ)
  have hu₁_cd1 : ContDiff ℝ 1 u₁ := by
    simpa using TauCeti.contDiff_succ_planarNewtonianKernel_convolution (k := 0)
      (contDiff_zero.mpr hfR_cont) hfR_cpt
  have hfd_u₁ : ∀ w : ℂ, fderiv ℝ u₁ w = wirtingerToFDerivCLM (T w) :=
    fderiv_planarNewtonianKernel_convolution_eq_wirtinger hfR_cont hfR_cpt
  obtain ⟨hT_glob, hT_hol⟩ :=
    cauchy_global_and_holder_of_sup hα0 hα1 hr_pos hM_nn hfR_cont hfR_supp hfR_le_M
  obtain ⟨hT_cd1, hDT_hol, hDT_sup, _⟩ := hC_TC hfR_supp hfR_hol hfR_le_osc
  have hB_TC : ((C_TC * (H_R.toNNReal + M_osc.toNNReal) : ℝ≥0) : ℝ) = C_2 * H_R := by
    push_cast
    rw [Real.coe_toNNReal _ hHR_nn, Real.coe_toNNReal _ hMosc_nn]
    dsimp [C_2, M_osc]; ring
  let v : ℂ → ℝ := fun w ↦ R * u₁ w
  have hv_d1_all : ∀ w : ℂ, DifferentiableAt ℝ v w :=
    fun w ↦ ((hu₁_cd1.differentiable one_ne_zero) w).const_mul R
  have hv_fd1 : ∀ w : ℂ, fderiv ℝ v w = R • wirtingerToFDerivCLM (T w) := fun w ↦ by
    rw [show v = fun z ↦ R * u₁ z from rfl,
      fderiv_const_mul ((hu₁_cd1.differentiable one_ne_zero) w) R, hfd_u₁ w]
  have hv1_glob : ∀ w : ℂ, ‖fderiv ℝ v w‖ ≤ (3 * r_supp) * R * M := fun w ↦ by
    rw [hv_fd1 w, norm_smul, Real.norm_of_nonneg hR.le]
    calc R * ‖wirtingerToFDerivCLM (T w)‖
        ≤ R * ((1 / 2 : ℝ) * ‖T w‖) :=
          mul_le_mul_of_nonneg_left (norm_wirtingerToFDerivCLM_apply_le (T w)) hR.le
      _ ≤ R * ((1 / 2 : ℝ) * (6 * r_supp * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hT_glob w) (by norm_num)) hR.le
      _ = (3 * r_supp) * R * M := by ring
  have hv1_hol_cb : ∀ z₁ ∈ Metric.closedBall (0 : ℂ) r_supp,
      ∀ z₂ ∈ Metric.closedBall (0 : ℂ) r_supp,
        dist (fderiv ℝ v z₁) (fderiv ℝ v z₂) ≤ (R * C_1 * M) * dist z₁ z₂ ^ (α : ℝ) :=
    fun z₁ hz₁ z₂ hz₂ ↦ by
      rw [dist_eq_norm, hv_fd1 z₁, hv_fd1 z₂, ← smul_sub, ← map_sub, norm_smul,
        Real.norm_of_nonneg hR.le]
      calc R * ‖wirtingerToFDerivCLM (T z₁ - T z₂)‖
          ≤ R * ((1 / 2 : ℝ) * dist (T z₁) (T z₂)) := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_left
              (norm_wirtingerToFDerivCLM_apply_le (T z₁ - T z₂)) hR.le
        _ ≤ R * ((1 / 2 : ℝ) * ((12 * (3 * r_supp) ^ (1 - (α : ℝ)) / (1 - (α : ℝ))) * M *
              dist z₁ z₂ ^ (α : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hT_hol z₁ hz₁ z₂ hz₂) (by norm_num)) hR.le
        _ = (R * C_1 * M) * dist z₁ z₂ ^ (α : ℝ) := by dsimp [C_1]; ring
  have hv_hd2_ball : ∀ w ∈ Metric.ball (0 : ℂ) (r_supp + 1),
      HasFDerivAt (fderiv ℝ v) ((R • wirtingerToFDerivCLM).comp (fderiv ℝ T w)) w :=
    fun w hw ↦ by
      have hdT : DifferentiableAt ℝ T w :=
        (hT_cd1.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero
      exact (((R • wirtingerToFDerivCLM).hasFDerivAt.comp w hdT.hasFDerivAt)).congr_of_eventuallyEq
        (Eventually.of_forall hv_fd1)
  have hcb_sub_ball : Metric.closedBall (0 : ℂ) r_supp ⊆ Metric.ball 0 (r_supp + 1) :=
    Metric.closedBall_subset_ball (by linarith)
  have hv_ifd2 : ∀ w ∈ Metric.closedBall (0 : ℂ) r_supp, ∀ m : Fin 2 → ℂ,
      iteratedFDeriv ℝ 2 v w m = R * wirtingerToFDerivCLM (fderiv ℝ T w (m 0)) (m 1) :=
    fun w hw m ↦ by
      rw [iteratedFDeriv_two_apply, (hv_hd2_ball w (hcb_sub_ball hw)).fderiv]
      simp
  have hv2_sup_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) r_supp,
      ‖iteratedFDeriv ℝ 2 v z‖ ≤ R * C_2 * H_R := fun z hz ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    rw [hv_ifd2 z hz m, Real.norm_eq_abs, abs_mul, abs_of_pos hR, Fin.prod_univ_two]
    have h1 := ((wirtingerToFDerivCLM (fderiv ℝ T z (m 0))).le_opNorm (m 1)).trans
      (mul_le_mul_of_nonneg_right
        (norm_wirtingerToFDerivCLM_apply_le (fderiv ℝ T z (m 0))) (norm_nonneg _))
    have h2 : ‖fderiv ℝ T z (m 0)‖ ≤ C_2 * H_R * ‖m 0‖ :=
      ((fderiv ℝ T z).le_opNorm (m 0)).trans
        (mul_le_mul_of_nonneg_right ((hDT_sup z hz).trans_eq hB_TC) (norm_nonneg _))
    have h12 : R * |wirtingerToFDerivCLM (fderiv ℝ T z (m 0)) (m 1)| ≤
        (1 / 2 : ℝ) * (R * C_2 * H_R * (‖m 0‖ * ‖m 1‖)) := by
      have ha : |wirtingerToFDerivCLM (fderiv ℝ T z (m 0)) (m 1)| ≤
          (1 / 2 : ℝ) * (C_2 * H_R * ‖m 0‖) * ‖m 1‖ :=
        h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (by norm_num)) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left ha hR.le).trans_eq (by ring)
    have hnn : 0 ≤ R * C_2 * H_R * (‖m 0‖ * ‖m 1‖) := by positivity
    linarith
  have hv2_hol_cb : ∀ z₁ ∈ Metric.closedBall (0 : ℂ) r_supp,
      ∀ z₂ ∈ Metric.closedBall (0 : ℂ) r_supp,
        dist (iteratedFDeriv ℝ 2 v z₁) (iteratedFDeriv ℝ 2 v z₂) ≤
          (R * C_2 * H_R) * dist z₁ z₂ ^ (α : ℝ) := fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [dist_eq_norm]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    let Ddiff := fderiv ℝ T z₁ - fderiv ℝ T z₂
    have heq_m : (iteratedFDeriv ℝ 2 v z₁ - iteratedFDeriv ℝ 2 v z₂) m =
        R * wirtingerToFDerivCLM (Ddiff (m 0)) (m 1) := by
      rw [sub_apply, hv_ifd2 z₁ hz₁ m, hv_ifd2 z₂ hz₂ m, ← mul_sub]
      congr 1
      rw [show Ddiff (m 0) = fderiv ℝ T z₁ (m 0) - fderiv ℝ T z₂ (m 0) from rfl,
        map_sub, sub_apply]
    rw [heq_m, Real.norm_eq_abs, abs_mul, abs_of_pos hR, Fin.prod_univ_two]
    have h1 := ((wirtingerToFDerivCLM (Ddiff (m 0))).le_opNorm (m 1)).trans
      (mul_le_mul_of_nonneg_right
        (norm_wirtingerToFDerivCLM_apply_le (Ddiff (m 0))) (norm_nonneg _))
    have hD_le : ‖Ddiff‖ ≤ C_2 * H_R * dist z₁ z₂ ^ (α : ℝ) := by
      have hd := hDT_hol.dist_le hz₁ hz₂
      rwa [dist_eq_norm, hB_TC] at hd
    have h2 : ‖Ddiff (m 0)‖ ≤ C_2 * H_R * dist z₁ z₂ ^ (α : ℝ) * ‖m 0‖ :=
      (Ddiff.le_opNorm (m 0)).trans (mul_le_mul_of_nonneg_right hD_le (norm_nonneg _))
    have ha : R * |wirtingerToFDerivCLM (Ddiff (m 0)) (m 1)| ≤
        (1 / 2 : ℝ) * ((R * C_2 * H_R) * dist z₁ z₂ ^ (α : ℝ) * (‖m 0‖ * ‖m 1‖)) :=
      (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (by norm_num)) (norm_nonneg _))) hR.le).trans_eq (by ring)
    have hnn : 0 ≤ (R * C_2 * H_R) * dist z₁ z₂ ^ (α : ℝ) * (‖m 0‖ * ‖m 1‖) := by positivity
    linarith
  let c_const : ℝ := -(2 * Real.pi)⁻¹ * R ^ 2 * Real.log R * ∫ z : ℂ, f_R z
  have hu_eq : ∀ x : R2, u x = c_const + R * v (((R⁻¹ : ℝ) : ℂ) * planeToComplex x) := fun x ↦ by
    dsimp only [u]
    rw [newtonian_rescaled_identity hR hf_cont hf_cpt x]
    dsimp [c_const, v, u₁]; ring
  have hmem_cb : ∀ x ∈ Ω, (((R⁻¹ : ℝ) : ℂ) * planeToComplex x) ∈ Metric.closedBall 0 r_supp :=
    fun x hx ↦ by
      rw [mem_annulusSet_iff, dist_zero_right] at hx
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le), LinearIsometryEquiv.norm_map]
      calc R⁻¹ * ‖x‖ ≤ R⁻¹ * (R + d) := mul_le_mul_of_nonneg_left hx.2.le (by positivity)
        _ ≤ R⁻¹ * (R * r_supp) :=
            mul_le_mul_of_nonneg_left (by dsimp [r_supp]; linarith [hd_le_R]) (by positivity)
        _ = r_supp := inv_mul_cancel_left₀ hR.ne' r_supp
  -- Global `C¹` derivative and `supNormOn` bound on `Set.univ`.
  let L_sc : R2 →L[ℝ] ℂ := (R⁻¹ : ℝ) • planeToComplex.toContinuousLinearEquiv.toContinuousLinearMap
  have hu_hd1_univ : ∀ x : R2, HasFDerivAt u (R • ((fderiv ℝ v (L_sc x)).comp L_sc)) x := fun x ↦ by
    have hd := (((hv_d1_all (L_sc x)).hasFDerivAt.comp x L_sc.hasFDerivAt).const_mul R).const_add
      c_const
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      rw [hu_eq y]; simp [L_sc, Complex.real_smul])
  have hu_glob_sup : ∀ x : R2, ‖fderiv ℝ u x‖ ≤ (3 * r_supp) * R * M := fun x ↦ by
    rw [(hu_hd1_univ x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have happ : (R • ((fderiv ℝ v (L_sc x)).comp L_sc)) w =
        fderiv ℝ v (L_sc x) (planeToComplex w) := by
      simp [L_sc, ← mul_assoc, mul_inv_cancel₀ hR.ne']
    rw [happ]
    exact ((fderiv ℝ v (L_sc x)).le_opNorm _).trans
      ((LinearIsometryEquiv.norm_map planeToComplex w).symm ▸
        mul_le_mul_of_nonneg_right (hv1_glob (L_sc x)) (norm_nonneg w))
  -- Rescaled `C^{2,α}` bounds on `Ω`.
  obtain ⟨hd1_Ω, hd2_Ω, _, hb1_hol, hb2_sup, hb2_hol⟩ :=
    rescaled_annulus_bounds (r₁ := 1) (r₂ := r_supp) (c₀ := c_const)
      hα0 hR zero_le_one (by positivity) (by positivity) (by positivity) (by positivity)
      (isOpen_annulusSet_plane 0 R (R + d)) hmem_cb
      (fun z _ ↦ hv_d1_all z)
      (fun z hz ↦ (hv_hd2_ball z (hcb_sub_ball hz)).differentiableAt)
      (fun z _ ↦ hv1_glob z) hv1_hol_cb hv2_sup_cb hv2_hol_cb
  have hu_fun_eq : u = fun x ↦ c_const + R * v (((R⁻¹ : ℝ) : ℂ) * planeToComplex x) :=
    funext hu_eq
  rw [← hu_fun_eq] at hd1_Ω hd2_Ω hb1_hol hb2_sup hb2_hol
  have hr1 : R ^ (-(α : ℝ)) * (R * C_1 * M) = C_1 * R ^ (1 - (α : ℝ)) * M := by
    calc R ^ (-(α : ℝ)) * (R * C_1 * M)
        = C_1 * (R ^ (1 : ℝ) * R ^ (-(α : ℝ))) * M := by rw [Real.rpow_one]; ring
      _ = C_1 * R ^ (1 - (α : ℝ)) * M := by rw [← Real.rpow_add hR, ← sub_eq_add_neg]
  have hr2 : R⁻¹ * (R * C_2 * H_R) = C_2 * R ^ (α : ℝ) * H_f := by
    dsimp [H_R]
    calc R⁻¹ * (R * C_2 * (R ^ (α : ℝ) * H_f))
        = (R⁻¹ * R) * (C_2 * R ^ (α : ℝ) * H_f) := by ring
      _ = C_2 * R ^ (α : ℝ) * H_f := by rw [inv_mul_cancel₀ hR.ne', one_mul]
  have hr3 : R ^ (-1 - (α : ℝ)) * (R * C_2 * H_R) = C_2 * H_f := by
    dsimp [H_R]
    calc R ^ (-1 - (α : ℝ)) * (R * C_2 * (R ^ (α : ℝ) * H_f))
        = C_2 * (R ^ (-1 - (α : ℝ)) * (R ^ (1 : ℝ) * R ^ (α : ℝ))) * H_f := by
            rw [Real.rpow_one]; ring
      _ = C_2 * H_f := by
            rw [← Real.rpow_add hR, ← Real.rpow_add hR,
              show -1 - (α : ℝ) + (1 + (α : ℝ)) = 0 by ring, Real.rpow_zero, mul_one]
  have hΩ_ne : Ω.Nonempty := nonempty_annulusSet_plane hR.le (by linarith)
  have hC_ge0 : 3 * r_supp ≤ C_tot := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC_ge1 : C_1 ≤ C_tot := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC_ge2 : C_2 ≤ C_tot := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm1_Ω : MemHolder α (Ω.domRestrict (fderiv ℝ u)) :=
    ⟨_, holderWith_of_dist_bound (M := C_1 * R ^ (1 - (α : ℝ)) * M) (by positivity)
      fun x y ↦ by simpa [Subtype.dist_eq, hr1] using hb1_hol x.1 x.2 y.1 y.2⟩
  have hm2_Ω : MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u)) :=
    ⟨_, holderWith_of_dist_bound (M := C_2 * H_f) (by positivity)
      fun x y ↦ by simpa [Subtype.dist_eq, hr3] using hb2_hol x.1 x.2 y.1 y.2⟩
  have hbdd_du_univ : BddAbove ((fun x ↦ ‖fderiv ℝ u x‖) '' Set.univ) :=
    ⟨(3 * r_supp) * R * M, by rintro _ ⟨x, _, rfl⟩; exact hu_glob_sup x⟩
  refine ⟨⟨fun x ↦ (hu_hd1_univ x).differentiableAt, hd2_Ω, hbdd_du_univ, hm1_Ω, hm2_Ω⟩,
    supNormOn_le Set.univ_nonempty fun x _ ↦ (hu_glob_sup x).trans (by gcongr),
    ?_, ?_, ?_, ?_⟩
  · rw [c1HolderSeminormOn_def]
    refine (holderSeminormOn_le_of_holderOnWith (M := C_1 * R ^ (1 - (α : ℝ)) * M)
      (by positivity) fun x hx y hy ↦ ?_).trans (by gcongr)
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity), Real.coe_toNNReal _ (by positivity)]
    simpa [hr1] using hb1_hol x hx y hy
  · refine supNormOn_le hΩ_ne fun x hx ↦ ?_
    exact (hb2_sup x hx).trans ((le_of_eq hr2).trans (by gcongr))
  · intro β γ
    refine supNormOn_le hΩ_ne fun x hx ↦ ?_
    have hprod : (∏ i : Fin 2,
        ‖(![EuclideanSpace.single β (1 : ℝ), EuclideanSpace.single γ 1] : Fin 2 → R2) i‖) = 1 := by
      simp [Fin.prod_univ_two, PiLp.norm_single]
    have hop := (iteratedFDeriv ℝ 2 u x).le_opNorm
      ![EuclideanSpace.single β 1, EuclideanSpace.single γ 1]
    rw [hprod, mul_one] at hop
    have hmain : ‖iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single β 1, EuclideanSpace.single γ 1]‖ ≤
        C_tot * R ^ (α : ℝ) * H_f :=
      hop.trans ((hb2_sup x hx).trans ((le_of_eq hr2).trans (by gcongr)))
    have hextra : 0 ≤ (if β = γ then (1 / 2 : ℝ) else 0) * M := by split_ifs <;> positivity
    linarith
  · rw [c2HolderSeminormOn_def]
    refine (holderSeminormOn_le_of_holderOnWith (M := C_2 * H_f)
      (by positivity) fun x hx y hy ↦ ?_).trans (by gcongr)
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity), Real.coe_toNNReal _ (by positivity)]
    simpa [hr3] using hb2_hol x hx y hy

/-- **Proposition 5.3 (`prop3`, lines 873–879 of `holder1906.tex`)**: global `C¹` bound on
`ℝ²` and annular `C^{1,α}`/`C^{2,α}` Schauder bounds on `Ω = annulusSet 0 R (R + d)` (`c₀ * d ≤ R`)
for the planar Newtonian potential `u(x) = ∫ f(y) Φ(x - y) dy` when
`supp(f) ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)`. -/
theorem newtonian_potential_annulus_schauder {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d : ℝ}, 0 < d → c₀ * d ≤ R →
      ∀ {f : R2 → ℝ}, MemHolder α f →
        Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3) →
        let Ω := annulusSet 0 R (R + d)
        let u : R2 → ℝ := fun x ↦ ∫ y, f y * fundamentalSolution2D (x - y)
        supNormOn (fderiv ℝ u) Set.univ ≤ C * R * supNormOn f Set.univ ∧
        c1HolderSeminormOn α u Ω ≤ C * R ^ (1 - (α : ℝ)) * supNormOn f Set.univ ∧
        supNormOn (iteratedFDeriv ℝ 2 u) Ω ≤ C * R ^ (α : ℝ) * holderSeminormOn α f Set.univ ∧
        (∀ β γ : Fin 2,
          supNormOn (fun x ↦ iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single β 1, EuclideanSpace.single γ 1]) Ω ≤
            C * R ^ (α : ℝ) * holderSeminormOn α f Set.univ +
              (if β = γ then (1 / 2 : ℝ) else 0) * supNormOn f Set.univ) ∧
        c2HolderSeminormOn α u Ω ≤ C * holderSeminormOn α f Set.univ := by
  obtain ⟨C, hC, hcore⟩ := newtonian_potential_annulus_core hα0 hα1 hc₀
  exact ⟨C, hC, fun {R d} hd hRd {f} hf hsupp ↦ (hcore hd hRd hf hsupp).2⟩

/-- Differentiability and `α`-Hölder membership on `Ω = annulusSet 0 R (R + d)` for the Newtonian
potential of Proposition 5.3 (`prop3`). -/
theorem regular_newtonian_potential_annulus {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ R d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (hRd : c₀ * d ≤ R)
    {f : R2 → ℝ} (hf : MemHolder α f)
    (hsupp : Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)) :
    let Ω := annulusSet 0 R (R + d)
    let u : R2 → ℝ := fun x ↦ ∫ y, f y * fundamentalSolution2D (x - y)
    (∀ x ∈ Ω, DifferentiableAt ℝ u x) ∧
    (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
    BddAbove ((fun x ↦ ‖fderiv ℝ u x‖) '' Set.univ) ∧
    MemHolder α (Ω.domRestrict (fderiv ℝ u)) ∧
    MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u)) := by
  obtain ⟨_, _, hcore⟩ := newtonian_potential_annulus_core hα0 hα1 hc₀
  have h := (hcore hd hRd hf hsupp).1
  exact ⟨fun x _ ↦ h.1 x, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ### Proposition 5.4 (`prop4`): Neumann Green Volume Potential Bounds -/

private lemma neumannGreen_volume_split {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    {R d R_inv : ℝ} (hd : 0 < d) (hR : 0 < R) (_hR_inv : 0 < R_inv)
    {f : R2 → ℝ} (hf : MemHolder α f)
    (hsupp : Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3))
    {x : R2} (hsep : ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
      d / 6 ≤ ‖sphereInversion R_inv x - y‖) :
    (∫ y, f y * neumannGreenKernel R_inv x y) =
      (∫ y, f y * (‖y‖ ^ 2 / (4 * Real.pi * R_inv ^ 2))) +
        1 * (∫ y, f y * fundamentalSolution2D (x - y)) +
        (-(2 * Real.pi)⁻¹) * (∫ y, f y * Real.log ‖sphereInversion R_inv x - y‖) := by
  set Ω' := annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3)
  have hf_cont : Continuous f := by
    obtain ⟨_, hCf⟩ := hf; exact hCf.continuous (NNReal.coe_pos.mp hα0)
  have hΩ'_sub : Ω' ⊆ Metric.closedBall 0 (R + d) := fun y hy ↦ by
    rw [mem_annulusSet_iff, dist_zero_right] at hy
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [hy.2])
  have hf_cpt : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + d))
      (hsupp.trans hΩ'_sub)
  have hf_zero : ∀ y ∉ Ω', f y = 0 := fun y hy ↦
    by_contra fun hne ↦ hy (hsupp (Function.mem_support.mpr hne))
  obtain ⟨B₀, hB₀⟩ := hf_cpt.exists_bound_of_continuous hf_cont
  have hB₀_nn : 0 ≤ B₀ := (norm_nonneg (f 0)).trans (hB₀ 0)
  have hΩ'_meas : MeasurableSet Ω' := by
    dsimp only [Ω']; rw [annulusSet_def]; exact measurableSet_ball.diff measurableSet_closedBall
  have hΩ'_fin : volume Ω' ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hΩ'_sub)
  -- Integrability of Newtonian term via complex pushforward.
  let f_R : ℂ → ℝ := fun z ↦ f (planeToComplex.symm z)
  have hfR_cont : Continuous f_R := hf_cont.comp planeToComplex.symm.continuous
  have hfR_cpt : HasCompactSupport f_R :=
    hf_cpt.comp_homeomorph planeToComplex.symm.toHomeomorph
  have hint_newt_C : Integrable
      (fun w : ℂ ↦ TauCeti.planarNewtonianKernel (planeToComplex x - w) * f_R w) := by
    simpa [smul_eq_mul] using
      (hfR_cpt.convolutionExists_right (lsmul ℝ ℝ) TauCeti.locallyIntegrable_planarNewtonianKernel
        hfR_cont (planeToComplex x)).integrable_swap
  have hint_newt : Integrable (fun y : R2 ↦ f y * fundamentalSolution2D (x - y)) := by
    have hi := (planeToComplex.measurePreserving.integrable_comp_emb
      planeToComplex.toHomeomorph.measurableEmbedding).mpr hint_newt_C
    refine hi.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_apply, f_R]
    rw [LinearIsometryEquiv.symm_apply_apply, ← map_sub,
      ← fundamentalSolution2D_eq_planarNewtonianKernel, mul_comm]
  -- Integrability of reflected logarithmic term.
  let B_hi : ℝ := ‖sphereInversion R_inv x‖ + (R + d) + 1
  have hB_hi : 0 < B_hi := by dsimp [B_hi]; positivity
  have hint_refl : Integrable (fun y : R2 ↦ f y * Real.log ‖sphereInversion R_inv x - y‖) :=
    integrable_of_continuousOn_annulus_zero_outside hΩ'_meas hΩ'_fin
      (hf_cont.continuousOn.mul (ContinuousOn.log
        (continuousOn_const.sub continuousOn_id).norm fun y hy ↦
        (lt_of_lt_of_le (by positivity) (hsep y hy)).ne'))
      (fun y hy ↦ by simp [hf_zero y hy])
      (fun y hy ↦ by
        have hy_mem := hy
        rw [mem_annulusSet_iff, dist_zero_right] at hy
        have hlo := hsep y hy_mem
        have hhi : ‖sphereInversion R_inv x - y‖ ≤ B_hi := by
          dsimp [B_hi]; linarith [norm_sub_le (sphereInversion R_inv x) y, hy.2]
        have hlog_le : |Real.log ‖sphereInversion R_inv x - y‖| ≤
            |Real.log (d / 6)| + |Real.log B_hi| := by
          have hlog_lo : -(|Real.log (d / 6)| + |Real.log B_hi|) ≤
              Real.log ‖sphereInversion R_inv x - y‖ := by
            linarith [neg_abs_le (Real.log (d / 6)), abs_nonneg (Real.log B_hi),
              Real.log_le_log (by positivity) hlo]
          have hlog_hi : Real.log ‖sphereInversion R_inv x - y‖ ≤
              |Real.log (d / 6)| + |Real.log B_hi| := by
            linarith [le_abs_self (Real.log B_hi), abs_nonneg (Real.log (d / 6)),
              Real.log_le_log (lt_of_lt_of_le (by positivity) hlo) hhi]
          exact abs_le.mpr ⟨hlog_lo, hlog_hi⟩
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (f y)]
        exact mul_le_mul (hB₀ y) hlog_le (abs_nonneg _) hB₀_nn)
  have hint_quad : Integrable (fun y : R2 ↦ f y * (‖y‖ ^ 2 / (4 * Real.pi * R_inv ^ 2))) :=
    (hf_cont.mul ((continuous_norm.pow 2).div_const _)).integrable_of_hasCompactSupport
      hf_cpt.mul_right
  have hpt : ∀ y : R2, f y * neumannGreenKernel R_inv x y =
      f y * (‖y‖ ^ 2 / (4 * Real.pi * R_inv ^ 2)) +
        (f y * fundamentalSolution2D (x - y) +
          (-(2 * Real.pi)⁻¹) * (f y * Real.log ‖sphereInversion R_inv x - y‖)) := fun y ↦ by
    rw [neumannGreenKernel_def, neumannCorrector_def, fundamentalSolution2D_def,
      fundamentalSolution2D_def, norm_sub_rev y x, norm_sub_rev y (sphereInversion R_inv x)]
    ring
  simp_rw [hpt]
  have hadd1 := integral_add hint_quad (hint_newt.add (hint_refl.const_mul (-(2 * Real.pi)⁻¹)))
  have hadd2 := integral_add hint_newt (hint_refl.const_mul (-(2 * Real.pi)⁻¹))
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [hadd1, hadd2, integral_const_mul, one_mul, add_assoc]

private lemma neumann_green_volume_combine {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {C_N C_R : ℝ} (hCN : 0 < C_N) (hCR : 0 < C_R)
    {R d R_inv : ℝ} (hd : 0 < d) (hRd : c₀ * d ≤ R) (hR_inv : 0 < R_inv)
    {f : R2 → ℝ} (hf : MemHolder α f)
    (hsupp : Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3))
    (hsep : ∀ x ∈ annulusSet (0 : R2) R (R + d),
      ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
        d / 6 ≤ ‖sphereInversion R_inv x - y‖)
    (hreg_R :
      let Ω := annulusSet 0 R (R + d)
      let u_r : R2 → ℝ := fun x ↦ ∫ y, f y * Real.log ‖sphereInversion R_inv x - y‖
      (∀ x ∈ Ω, DifferentiableAt ℝ u_r x) ∧ (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u_r) x) ∧
      MemHolder α (Ω.domRestrict (fderiv ℝ u_r)) ∧
      MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u_r)))
    (hbnd_R :
      let Ω := annulusSet 0 R (R + d)
      let u_r : R2 → ℝ := fun x ↦ ∫ y, f y * Real.log ‖sphereInversion R_inv x - y‖
      supNormOn (fderiv ℝ u_r) Ω ≤ C_R * R * supNormOn f Set.univ ∧
      c1HolderSeminormOn α u_r Ω ≤
        C_R * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * supNormOn f Set.univ ∧
      supNormOn (iteratedFDeriv ℝ 2 u_r) Ω ≤ C_R * R * d ^ (-1 : ℝ) * supNormOn f Set.univ ∧
      c2HolderSeminormOn α u_r Ω ≤
        C_R * R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * supNormOn f Set.univ)
    (hreg_N :
      let Ω := annulusSet 0 R (R + d)
      let u_n : R2 → ℝ := fun x ↦ ∫ y, f y * fundamentalSolution2D (x - y)
      (∀ x ∈ Ω, DifferentiableAt ℝ u_n x) ∧ (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u_n) x) ∧
      BddAbove ((fun x ↦ ‖fderiv ℝ u_n x‖) '' Set.univ) ∧
      MemHolder α (Ω.domRestrict (fderiv ℝ u_n)) ∧
      MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u_n)))
    (hbnd_N :
      let Ω := annulusSet 0 R (R + d)
      let u_n : R2 → ℝ := fun x ↦ ∫ y, f y * fundamentalSolution2D (x - y)
      supNormOn (fderiv ℝ u_n) Set.univ ≤ C_N * R * supNormOn f Set.univ ∧
      c1HolderSeminormOn α u_n Ω ≤ C_N * R ^ (1 - (α : ℝ)) * supNormOn f Set.univ ∧
      supNormOn (iteratedFDeriv ℝ 2 u_n) Ω ≤ C_N * R ^ (α : ℝ) * holderSeminormOn α f Set.univ ∧
      c2HolderSeminormOn α u_n Ω ≤ C_N * holderSeminormOn α f Set.univ) :
    let Ω := annulusSet 0 R (R + d)
    let u : R2 → ℝ := fun x ↦ ∫ y, f y * neumannGreenKernel R_inv x y
    let C_out : ℝ := C_N * (1 + c₀⁻¹) + C_R
    ((∀ x ∈ Ω, DifferentiableAt ℝ u x) ∧
     (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
     MemHolder α (Ω.domRestrict (fderiv ℝ u)) ∧
     MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u))) ∧
    (supNormOn (fderiv ℝ u) Ω ≤ C_out * R * supNormOn f Set.univ ∧
     c1HolderSeminormOn α u Ω ≤
       C_out * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * supNormOn f Set.univ ∧
     supNormOn (iteratedFDeriv ℝ 2 u) Ω ≤
       C_out * (R * d ^ (-1 : ℝ) * supNormOn f Set.univ +
         R ^ (α : ℝ) * holderSeminormOn α f Set.univ) ∧
     c2HolderSeminormOn α u Ω ≤
       C_out * (R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * supNormOn f Set.univ +
         holderSeminormOn α f Set.univ)) := by
  have _ := hα1
  dsimp only at hreg_R hbnd_R hreg_N hbnd_N ⊢
  set Ω := annulusSet (0 : R2) R (R + d)
  set u : R2 → ℝ := fun x ↦ ∫ y, f y * neumannGreenKernel R_inv x y
  set u_n : R2 → ℝ := fun x ↦ ∫ y, f y * fundamentalSolution2D (x - y)
  set u_r : R2 → ℝ := fun x ↦ ∫ y, f y * Real.log ‖sphereInversion R_inv x - y‖
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hΩ_ne : Ω.Nonempty := nonempty_annulusSet_plane hR.le (by linarith)
  have hΩ_bdd : Bornology.IsBounded Ω :=
    Metric.isBounded_ball.subset fun x hx ↦ by
      dsimp only [Ω] at hx; rw [annulusSet_def] at hx; exact hx.1
  have hcomb := c2_linear_comb_on_open (isOpen_annulusSet_plane 0 R (R + d)) hΩ_ne hΩ_bdd
    (c₀ := ∫ y, f y * (‖y‖ ^ 2 / (4 * Real.pi * R_inv ^ 2)))
    (c₁ := 1) (c₂ := -(2 * Real.pi)⁻¹) (u := u) (u₁ := u_n) (u₂ := u_r)
    (fun x hx ↦ neumannGreen_volume_split hα0 hd hR hR_inv hf hsupp (hsep x hx))
    hreg_N.1 hreg_N.2.1 hreg_N.2.2.2.1 hreg_N.2.2.2.2
    hreg_R.1 hreg_R.2.1 hreg_R.2.2.1 hreg_R.2.2.2
  have hpi_le1 : |-(2 * Real.pi)⁻¹| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hM_nn : 0 ≤ supNormOn f Set.univ := supNormOn_nonneg Set.univ_nonempty
  have hHf_nn : 0 ≤ holderSeminormOn α f Set.univ := holderSeminormOn_nonneg α f Set.univ
  have hbN_Ω : supNormOn (fderiv ℝ u_n) Ω ≤ C_N * R * supNormOn f Set.univ :=
    supNormOn_le hΩ_ne fun x _ ↦ (norm_le_supNormOn hreg_N.2.2.1 (Set.mem_univ x)).trans hbnd_N.1
  refine ⟨hcomb.1, ?_, ?_, ?_, ?_⟩
  · calc supNormOn (fderiv ℝ u) Ω
        ≤ |1| * supNormOn (fderiv ℝ u_n) Ω + |-(2 * Real.pi)⁻¹| * supNormOn (fderiv ℝ u_r) Ω :=
          hcomb.2.1
      _ ≤ 1 * (C_N * R * supNormOn f Set.univ) + 1 * (C_R * R * supNormOn f Set.univ) := by
          rw [abs_one]
          exact add_le_add (mul_le_mul_of_nonneg_left hbN_Ω zero_le_one)
            (mul_le_mul hpi_le1 hbnd_R.1 (supNormOn_nonneg hΩ_ne) zero_le_one)
      _ ≤ (C_N * (1 + c₀⁻¹) + C_R) * R * supNormOn f Set.univ := by
          have : 0 ≤ C_N * c₀⁻¹ * R * supNormOn f Set.univ := by positivity
          linarith
  · have hscale : R ^ (1 - (α : ℝ)) ≤ c₀⁻¹ * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) := by
      have h1 : 1 ≤ c₀⁻¹ * R * d ^ (-1 : ℝ) := by
        have hrew : c₀⁻¹ * R * d⁻¹ = R / (c₀ * d) := by rw [div_eq_mul_inv, mul_inv]; ring
        rw [Real.rpow_neg_one, hrew, one_le_div (mul_pos hc₀ hd)]
        exact hRd
      calc R ^ (1 - (α : ℝ)) = R ^ (1 - (α : ℝ)) * 1 := (mul_one _).symm
        _ ≤ R ^ (1 - (α : ℝ)) * (c₀⁻¹ * R * d ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c₀⁻¹ * (R ^ (1 - (α : ℝ)) * R ^ (1 : ℝ)) * d ^ (-1 : ℝ) := by
            rw [Real.rpow_one]; ring
        _ = c₀⁻¹ * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hR, show 1 - (α : ℝ) + 1 = 2 - (α : ℝ) by ring]
    calc c1HolderSeminormOn α u Ω
        ≤ |1| * c1HolderSeminormOn α u_n Ω +
            |-(2 * Real.pi)⁻¹| * c1HolderSeminormOn α u_r Ω := hcomb.2.2.1
      _ ≤ 1 * (C_N * R ^ (1 - (α : ℝ)) * supNormOn f Set.univ) +
            1 * (C_R * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * supNormOn f Set.univ) := by
          rw [abs_one]
          exact add_le_add (mul_le_mul_of_nonneg_left hbnd_N.2.1 zero_le_one)
            (mul_le_mul hpi_le1 hbnd_R.2.1
              (by rw [c1HolderSeminormOn_def]; exact holderSeminormOn_nonneg _ _ _) zero_le_one)
      _ ≤ C_N * (c₀⁻¹ * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ)) * supNormOn f Set.univ +
            C_R * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * supNormOn f Set.univ := by
          rw [one_mul, one_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hCN.le) hM_nn) le_rfl
      _ ≤ (C_N * (1 + c₀⁻¹) + C_R) * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) *
            supNormOn f Set.univ := by
          have : 0 ≤ C_N * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * supNormOn f Set.univ := by
            positivity
          linarith
  · calc supNormOn (iteratedFDeriv ℝ 2 u) Ω
        ≤ |1| * supNormOn (iteratedFDeriv ℝ 2 u_n) Ω +
            |-(2 * Real.pi)⁻¹| * supNormOn (iteratedFDeriv ℝ 2 u_r) Ω := hcomb.2.2.2.1
      _ ≤ 1 * (C_N * R ^ (α : ℝ) * holderSeminormOn α f Set.univ) +
            1 * (C_R * R * d ^ (-1 : ℝ) * supNormOn f Set.univ) := by
          rw [abs_one]
          exact add_le_add (mul_le_mul_of_nonneg_left hbnd_N.2.2.1 zero_le_one)
            (mul_le_mul hpi_le1 hbnd_R.2.2.1 (supNormOn_nonneg hΩ_ne) zero_le_one)
      _ ≤ (C_N * (1 + c₀⁻¹) + C_R) * (R * d ^ (-1 : ℝ) * supNormOn f Set.univ +
            R ^ (α : ℝ) * holderSeminormOn α f Set.univ) := by
          nlinarith [show 0 ≤ C_N * (1 + c₀⁻¹) * (R * d ^ (-1 : ℝ) * supNormOn f Set.univ) by
              positivity,
            show 0 ≤ (C_N * c₀⁻¹ + C_R) * (R ^ (α : ℝ) * holderSeminormOn α f Set.univ) by
              positivity]
  · calc c2HolderSeminormOn α u Ω
        ≤ |1| * c2HolderSeminormOn α u_n Ω +
            |-(2 * Real.pi)⁻¹| * c2HolderSeminormOn α u_r Ω := hcomb.2.2.2.2
      _ ≤ 1 * (C_N * holderSeminormOn α f Set.univ) +
            1 * (C_R * R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * supNormOn f Set.univ) := by
          rw [abs_one]
          exact add_le_add (mul_le_mul_of_nonneg_left hbnd_N.2.2.2 zero_le_one)
            (mul_le_mul hpi_le1 hbnd_R.2.2.2
              (by rw [c2HolderSeminormOn_def]; exact holderSeminormOn_nonneg _ _ _) zero_le_one)
      _ ≤ (C_N * (1 + c₀⁻¹) + C_R) * (R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * supNormOn f Set.univ +
            holderSeminormOn α f Set.univ) := by
          nlinarith [show 0 ≤ C_N * (1 + c₀⁻¹) *
                (R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * supNormOn f Set.univ) by positivity,
            show 0 ≤ (C_N * c₀⁻¹ + C_R) * holderSeminormOn α f Set.univ by positivity]

private lemma inner_inversion_sep {R d : ℝ} (hR : 0 < R) :
    ∀ x ∈ annulusSet (0 : R2) R (R + d),
      ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
        d / 6 ≤ ‖sphereInversion R x - y‖ := fun x hx y hy ↦ by
  rw [mem_annulusSet_iff, dist_zero_right] at hx hy
  have hx_pos : 0 < ‖x‖ := hR.trans hx.1
  have hinv : ‖sphereInversion R x‖ ≤ R := by
    rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : R ^ 2 / ‖x‖ ^ 2 * ‖x‖ = R ^ 2 / ‖x‖ := by field_simp [hx_pos.ne']
    rw [h1, div_le_iff₀ hx_pos]; nlinarith [hx.1]
  have htri := norm_sub_norm_le y (sphereInversion R x)
  rw [norm_sub_rev] at htri
  have hd_pos : 0 < d := by linarith [hx.1, hx.2]
  linarith [hy.1]

private lemma outer_inversion_sep {R d : ℝ} (hR : 0 < R) :
    ∀ x ∈ annulusSet (0 : R2) R (R + d),
      ∀ y ∈ annulusSet (0 : R2) (R + d / 3) (R + 2 * d / 3),
        d / 6 ≤ ‖sphereInversion (R + d) x - y‖ := fun x hx y hy ↦ by
  rw [mem_annulusSet_iff, dist_zero_right] at hx hy
  have hx_pos : 0 < ‖x‖ := hR.trans hx.1
  have hd_pos : 0 < d := by linarith [hx.1, hx.2]
  have hinv : R + d ≤ ‖sphereInversion (R + d) x‖ := by
    rw [sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (R + d) ^ 2 / ‖x‖ ^ 2 * ‖x‖ = (R + d) ^ 2 / ‖x‖ := by field_simp [hx_pos.ne']
    rw [h1, le_div_iff₀ hx_pos]; nlinarith [hx.2]
  linarith [norm_sub_norm_le (sphereInversion (R + d) x) y, hy.2]

/-- **Proposition 5.4 (`prop4`, lines 948–954 of `holder1906.tex`)**: `C^{1,α}` and `C^{2,α}`
bounds on `Ω = annulusSet 0 R (R + d)` (`c₀ * d ≤ R`) for the Neumann Green volume potential
`u(x) = ∫ f(y) neumannGreenKernel R x y dy` when
`supp(f) ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)`. -/
theorem neumann_green_volume_potential_bounds {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d : ℝ}, 0 < d → c₀ * d ≤ R →
      ∀ {f : R2 → ℝ}, MemHolder α f →
        Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3) →
        let Ω := annulusSet 0 R (R + d)
        let u : R2 → ℝ := fun x ↦ ∫ y, f y * neumannGreenKernel R x y
        supNormOn (fderiv ℝ u) Ω ≤ C * R * supNormOn f Set.univ ∧
        c1HolderSeminormOn α u Ω ≤
          C * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * supNormOn f Set.univ ∧
        supNormOn (iteratedFDeriv ℝ 2 u) Ω ≤
          C * (R * d ^ (-1 : ℝ) * supNormOn f Set.univ +
            R ^ (α : ℝ) * holderSeminormOn α f Set.univ) ∧
        c2HolderSeminormOn α u Ω ≤
          C * (R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * supNormOn f Set.univ +
            holderSeminormOn α f Set.univ) := by
  obtain ⟨C_N, hCN, hbndN⟩ := newtonian_potential_annulus_schauder hα0 hα1 hc₀
  obtain ⟨C_R, hCR, hbndR⟩ := reflected_log_potential_bounds hα0 hα1 hc₀
  refine ⟨C_N * (1 + c₀⁻¹) + C_R, by positivity, fun {R d} hd hRd {f} hf hsupp ↦ ?_⟩
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hn := hbndN hd hRd hf hsupp
  exact (neumann_green_volume_combine hα0 hα1 hc₀ hCN hCR hd hRd hR hf hsupp
    (inner_inversion_sep hR) (regular_reflected_log_potential hα0 hα1 hc₀ hd hRd hf hsupp)
    (hbndR hd hRd hf hsupp) (regular_newtonian_potential_annulus hα0 hα1 hc₀ hd hRd hf hsupp)
    ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.2⟩).2

/-- Differentiability and `α`-Hölder membership on `Ω = annulusSet 0 R (R + d)` for the inner-circle
Neumann Green volume potential of Proposition 5.4 (`prop4`). -/
theorem regular_neumann_green_volume_potential {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ R d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (hRd : c₀ * d ≤ R)
    {f : R2 → ℝ} (hf : MemHolder α f)
    (hsupp : Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)) :
    let Ω := annulusSet 0 R (R + d)
    let u : R2 → ℝ := fun x ↦ ∫ y, f y * neumannGreenKernel R x y
    (∀ x ∈ Ω, DifferentiableAt ℝ u x) ∧
    (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
    MemHolder α (Ω.domRestrict (fderiv ℝ u)) ∧
    MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u)) := by
  obtain ⟨C_N, hCN, hbndN⟩ := newtonian_potential_annulus_schauder hα0 hα1 hc₀
  obtain ⟨C_R, hCR, hbndR⟩ := reflected_log_potential_bounds hα0 hα1 hc₀
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hn := hbndN hd hRd hf hsupp
  exact (neumann_green_volume_combine hα0 hα1 hc₀ hCN hCR hd hRd hR hf hsupp
    (inner_inversion_sep hR) (regular_reflected_log_potential hα0 hα1 hc₀ hd hRd hf hsupp)
    (hbndR hd hRd hf hsupp) (regular_newtonian_potential_annulus hα0 hα1 hc₀ hd hRd hf hsupp)
    ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.2⟩).1

/-- **Outer-circle analogue of Proposition 5.4 (`prop4`)**: `C^{1,α}` and `C^{2,α}` bounds on
`Ω = annulusSet 0 R (R + d)` (`c₀ * d ≤ R`) for the exterior-circle Neumann Green volume potential
`u(x) = ∫ f(y) neumannGreenKernel (R + d) x y dy` when
`supp(f) ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)`. -/
theorem neumann_green_volume_potential_bounds_outer {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d : ℝ}, 0 < d → c₀ * d ≤ R →
      ∀ {f : R2 → ℝ}, MemHolder α f →
        Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3) →
        let Ω := annulusSet 0 R (R + d)
        let u : R2 → ℝ := fun x ↦ ∫ y, f y * neumannGreenKernel (R + d) x y
        supNormOn (fderiv ℝ u) Ω ≤ C * R * supNormOn f Set.univ ∧
        c1HolderSeminormOn α u Ω ≤
          C * R ^ (2 - (α : ℝ)) * d ^ (-1 : ℝ) * supNormOn f Set.univ ∧
        supNormOn (iteratedFDeriv ℝ 2 u) Ω ≤
          C * (R * d ^ (-1 : ℝ) * supNormOn f Set.univ +
            R ^ (α : ℝ) * holderSeminormOn α f Set.univ) ∧
        c2HolderSeminormOn α u Ω ≤
          C * (R ^ (2 - (α : ℝ)) * d ^ (-2 : ℝ) * supNormOn f Set.univ +
            holderSeminormOn α f Set.univ) := by
  obtain ⟨C_N, hCN, hbndN⟩ := newtonian_potential_annulus_schauder hα0 hα1 hc₀
  obtain ⟨C_R, hCR, hbndR⟩ := reflected_log_potential_bounds_outer hα0 hα1 hc₀
  refine ⟨C_N * (1 + c₀⁻¹) + C_R, by positivity, fun {R d} hd hRd {f} hf hsupp ↦ ?_⟩
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hn := hbndN hd hRd hf hsupp
  exact (neumann_green_volume_combine hα0 hα1 hc₀ hCN hCR hd hRd (by positivity) hf hsupp
    (outer_inversion_sep hR) (regular_reflected_log_potential_outer hα0 hα1 hc₀ hd hRd hf hsupp)
    (hbndR hd hRd hf hsupp) (regular_newtonian_potential_annulus hα0 hα1 hc₀ hd hRd hf hsupp)
    ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.2⟩).2

/-- Differentiability and `α`-Hölder membership on `Ω = annulusSet 0 R (R + d)` for the outer-circle
Neumann Green volume potential across `∂B_{R+d}`. -/
theorem regular_neumann_green_volume_potential_outer {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {c₀ R d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (hRd : c₀ * d ≤ R)
    {f : R2 → ℝ} (hf : MemHolder α f)
    (hsupp : Function.support f ⊆ annulusSet 0 (R + d / 3) (R + 2 * d / 3)) :
    let Ω := annulusSet 0 R (R + d)
    let u : R2 → ℝ := fun x ↦ ∫ y, f y * neumannGreenKernel (R + d) x y
    (∀ x ∈ Ω, DifferentiableAt ℝ u x) ∧
    (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
    MemHolder α (Ω.domRestrict (fderiv ℝ u)) ∧
    MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u)) := by
  obtain ⟨C_N, hCN, hbndN⟩ := newtonian_potential_annulus_schauder hα0 hα1 hc₀
  obtain ⟨C_R, hCR, hbndR⟩ := reflected_log_potential_bounds_outer hα0 hα1 hc₀
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hn := hbndN hd hRd hf hsupp
  exact (neumann_green_volume_combine hα0 hα1 hc₀ hCN hCR hd hRd (by positivity) hf hsupp
    (outer_inversion_sep hR) (regular_reflected_log_potential_outer hα0 hα1 hc₀ hd hRd hf hsupp)
    (hbndR hd hRd hf hsupp) (regular_newtonian_potential_annulus hα0 hα1 hc₀ hd hRd hf hsupp)
    ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.2⟩).1

end Papers.arxiv_1906_09110

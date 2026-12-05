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

public import Papers.arxiv_1906_09110.AnnularTraceAndPoincare
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz

/-!
# Sobolev `H¹` Annular Trace Inequality (Lemma 5.4)

This module formalizes Lemma 5.4 (`trace`, lines 991–995 of `holder1906.tex`) of Cañulef-Aguilar
and Henao (`arXiv:1906.09110v1`) in its full Sobolev `H¹ = W^{1,2}` generality on any planar
annulus `Ω = B(z, ρ₂) \ \overline{B(z, ρ₁)}` (`0 < ρ₁ < ρ₂`), using TauCeti's canonical bounded
Lipschitz-domain boundary trace `TauCeti.W1p.frontierTrace` and density of smooth test-function
restrictions.

## Main declarations

* `Papers.arxiv_1906_09110.annulusOpen`: the open planar annulus `annulusSet z ρ₁ ρ₂` as an
  element of `TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))`.
* `Papers.arxiv_1906_09110.annulusTrace`: the canonical Sobolev boundary trace operator
  `W^{1,2}(Ω) →L[ℝ] L²(∂Ω, μHE[1])` on an annulus `0 < ρ₁ < ρ₂`.
* `Papers.arxiv_1906_09110.annulusTrace_ae_eq_of_continuousOn`: agreement of `annulusTrace` with
  classical boundary values for functions continuous on `closure Ω`.
* `Papers.arxiv_1906_09110.annulus_trace_l2_bound`: Lemma 5.4 (`trace`, `holder1906.tex:991–995`),
  bounding `∫_{∂B(z, ρ_i)} (T φ)² dμHE[1]` for every `φ ∈ W^{1,2}(Ω)` and `i ∈ {1, 2}`.

## Source correspondence

* Section 5.3, Lemma 5.4 (`trace`, lines 991–995 of `holder1906.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex InnerProductSpace MeasureTheory Metric Module Real Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- Open planar annulus `B(z, ρ₂) \ \overline{B(z, ρ₁)}` as an element of `Opens R2`. -/
def annulusOpen (z : R2) (ρ₁ ρ₂ : ℝ) : Opens R2 :=
  ⟨annulusSet z ρ₁ ρ₂, by rw [annulusSet_def]; exact isOpen_ball.sdiff isClosed_closedBall⟩

@[simp]
theorem annulusOpen_coe (z : R2) (ρ₁ ρ₂ : ℝ) :
    (annulusOpen z ρ₁ ρ₂ : Set R2) = annulusSet z ρ₁ ρ₂ := by rfl

private def annulusHoledDomain (z : R2) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) :
    HoledDomain where
  z₀ := z
  r₀ := ρ₂
  n := 1
  z := fun _ ↦ z
  r := fun _ ↦ ρ₁
  d := min ρ₁ (ρ₂ - ρ₁) / 2
  hn_pos := Nat.zero_lt_one
  hd_pos := half_pos (lt_min hρ₁ (sub_pos.mpr hρ))
  hr_ge := fun _ ↦
    (half_le_self (le_min hρ₁.le (sub_pos.mpr hρ).le)).trans (min_le_left _ _)
  hball_subset := fun _ x hx ↦ by
    rw [Metric.mem_ball] at hx ⊢
    have hmin : min ρ₁ (ρ₂ - ρ₁) / 2 ≤ (ρ₂ - ρ₁) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  hsep := fun i j hij ↦ absurd (Subsingleton.elim i j) hij

private lemma annulusHoledDomain_domain (z : R2) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) :
    (annulusHoledDomain z hρ₁ hρ).domain = annulusSet z ρ₁ ρ₂ := by
  rw [HoledDomain.domain_def, annulusSet_def]
  simp [annulusHoledDomain, Set.iUnion_const]

/-- The frontier of `annulusSet z ρ₁ ρ₂` (`0 < ρ₁ < ρ₂`) is the union of its two boundary
circles `∂B(z, ρ₂) ∪ ∂B(z, ρ₁)`. -/
theorem frontier_annulusSet (z : R2) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) :
    frontier (annulusSet z ρ₁ ρ₂) = Metric.sphere z ρ₂ ∪ Metric.sphere z ρ₁ := by
  rw [← annulusHoledDomain_domain z hρ₁ hρ, frontier_holedDomain_eq_boundary,
    HoledDomain.boundary_def]
  simp [annulusHoledDomain, Set.iUnion_const]

private def modelAnnulusOpen (z : R2) (ρ₁ ρ₂ : ℝ) : Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨planeToModel '' annulusSet z ρ₁ ρ₂,
    planeToModel.toHomeomorph.isOpenMap _ (annulusOpen z ρ₁ ρ₂).isOpen⟩

private lemma isLipschitzDomainWith_modelAnnulus (z : R2) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) :
    (modelAnnulusOpen z ρ₁ ρ₂ : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith 1 := by
  change (planeToModel '' annulusSet z ρ₁ ρ₂).IsLipschitzDomainWith 1
  rw [← annulusHoledDomain_domain z hρ₁ hρ]
  exact isLipschitzDomainWith_model_holedDomain (annulusHoledDomain z hρ₁ hρ)

private lemma isBounded_modelAnnulus (z : R2) (ρ₁ ρ₂ : ℝ) :
    Bornology.IsBounded (modelAnnulusOpen z ρ₁ ρ₂ : Set (WithLp 2 (ℝ × ℝ))) :=
  planeToModel.lipschitzWith.isBounded_image
    (isBounded_ball.subset (by rw [annulusSet_def]; exact sdiff_subset))

private lemma preimage_modelAnnulus (z : R2) (ρ₁ ρ₂ : ℝ) :
    (modelAnnulusOpen z ρ₁ ρ₂ : Set (WithLp 2 (ℝ × ℝ))) =
      planeToModel.symm.toAffineIsometryEquiv ⁻¹' (annulusOpen z ρ₁ ρ₂ : Set R2) := by
  ext y
  change y ∈ planeToModel '' annulusSet z ρ₁ ρ₂ ↔ planeToModel.symm y ∈ annulusSet z ρ₁ ρ₂
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro hy; exact ⟨planeToModel.symm y, hy, planeToModel.apply_symm_apply y⟩

private lemma frontier_modelAnnulus (z : R2) (ρ₁ ρ₂ : ℝ) :
    frontier (modelAnnulusOpen z ρ₁ ρ₂ : Set (WithLp 2 (ℝ × ℝ))) =
      planeToModel '' frontier (annulusSet z ρ₁ ρ₂) := by
  change frontier (planeToModel.toHomeomorph '' annulusSet z ρ₁ ρ₂) = _
  rw [← Homeomorph.image_frontier]; rfl

private lemma measurePreserving_planeToModel_frontier (z : R2) (ρ₁ ρ₂ : ℝ) :
    MeasurePreserving planeToModel
      ((μHE[1] : Measure R2).restrict (frontier (annulusSet z ρ₁ ρ₂)))
      ((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (modelAnnulusOpen z ρ₁ ρ₂ : Set (WithLp 2 (ℝ × ℝ))))) := by
  rw [Module.finrank_self, frontier_modelAnnulus]
  refine ⟨planeToModel.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply planeToModel.continuous.measurable hs,
    Measure.restrict_apply (planeToModel.continuous.measurable hs), Measure.restrict_apply hs,
    ← planeToModel.isometry.euclideanHausdorffMeasure_image, Set.image_inter planeToModel.injective,
    Set.image_preimage_eq _ planeToModel.surjective]

/-- The canonical Sobolev boundary trace operator on an annulus `Ω = B(z, ρ₂) \ \overline{B(z, ρ₁)}`
(`0 < ρ₁ < ρ₂`), mapping `W^{1,2}(Ω)` boundedly and linearly to `L²(∂Ω, μHE[1])`. -/
def annulusTrace {z : R2} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) :
    TauCeti.W1p volume (annulusOpen z ρ₁ ρ₂) 2 →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure R2).restrict (frontier (annulusSet z ρ₁ ρ₂))) :=
  (Lp.compMeasurePreservingₗᵢ ℝ planeToModel
      (measurePreserving_planeToModel_frontier z ρ₁ ρ₂)).toContinuousLinearMap.comp <|
    (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
      (isLipschitzDomainWith_modelAnnulus z hρ₁ hρ) (isBounded_modelAnnulus z ρ₁ ρ₂)).comp <|
    TauCeti.W1p.compAffineIsometryEquivL planeToModel.symm.toAffineIsometryEquiv
      (preimage_modelAnnulus z ρ₁ ρ₂)

private lemma measurePreserving_planeToModel_annulus (z : R2) (ρ₁ ρ₂ : ℝ) :
    MeasurePreserving planeToModel
      (volume.restrict (annulusSet z ρ₁ ρ₂))
      (volume.restrict (modelAnnulusOpen z ρ₁ ρ₂ : Set (WithLp 2 (ℝ × ℝ)))) := by
  refine ⟨planeToModel.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply planeToModel.continuous.measurable hs,
    Measure.restrict_apply (planeToModel.continuous.measurable hs), Measure.restrict_apply hs,
    ← planeToModel.measurePreserving.measure_preimage
      (hs.inter (modelAnnulusOpen z ρ₁ ρ₂).isOpen.measurableSet).nullMeasurableSet,
    Set.preimage_inter]
  congr 2
  ext x
  change x ∈ annulusSet z ρ₁ ρ₂ ↔ planeToModel x ∈ planeToModel '' annulusSet z ρ₁ ρ₂
  exact (planeToModel.injective.mem_set_image).symm

private lemma measurePreserving_planeToModel_symm_annulus (z : R2) (ρ₁ ρ₂ : ℝ) :
    MeasurePreserving planeToModel.symm
      (volume.restrict (modelAnnulusOpen z ρ₁ ρ₂ : Set (WithLp 2 (ℝ × ℝ))))
      (volume.restrict (annulusSet z ρ₁ ρ₂)) := by
  refine ⟨planeToModel.symm.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply planeToModel.symm.continuous.measurable hs,
    Measure.restrict_apply (planeToModel.symm.continuous.measurable hs), Measure.restrict_apply hs,
    ← annulusOpen_coe z ρ₁ ρ₂,
    ← planeToModel.symm.measurePreserving.measure_preimage
      (hs.inter (annulusOpen z ρ₁ ρ₂).isOpen.measurableSet).nullMeasurableSet, Set.preimage_inter]
  congr 2
  exact preimage_modelAnnulus z ρ₁ ρ₂

/-- **Classical boundary values of `annulusTrace`.** If `φ ∈ W^{1,2}(Ω)` agrees almost everywhere
on `Ω = B(z, ρ₂) \ \overline{B(z, ρ₁)}` with a function `f` continuous on `closure Ω`, then
`annulusTrace hρ₁ hρ φ` agrees with `f` almost everywhere on `∂Ω` for `1`-dimensional Euclidean
Hausdorff measure. -/
theorem annulusTrace_ae_eq_of_continuousOn {z : R2} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂)
    {φ : TauCeti.W1p volume (annulusOpen z ρ₁ ρ₂) 2} {f : R2 → ℝ}
    (hf : ContinuousOn f (closure (annulusSet z ρ₁ ρ₂)))
    (hφ : TauCeti.W1p.value φ =ᵐ[volume.restrict (annulusSet z ρ₁ ρ₂)] f) :
    annulusTrace hρ₁ hρ φ =ᵐ[(μHE[1] : Measure R2).restrict (frontier (annulusSet z ρ₁ ρ₂))]
      f := by
  let v := TauCeti.W1p.compAffineIsometryEquivL planeToModel.symm.toAffineIsometryEquiv
    (preimage_modelAnnulus z ρ₁ ρ₂) φ
  have hcl : closure (modelAnnulusOpen z ρ₁ ρ₂ : Set (WithLp 2 (ℝ × ℝ))) =
      planeToModel '' closure (annulusSet z ρ₁ ρ₂) := by
    change closure (planeToModel.toHomeomorph '' annulusSet z ρ₁ ρ₂) = _
    rw [← Homeomorph.image_closure]; rfl
  have hf_m : ContinuousOn (f ∘ planeToModel.symm)
      (closure (modelAnnulusOpen z ρ₁ ρ₂ : Set (WithLp 2 (ℝ × ℝ)))) := by
    rw [hcl]
    exact hf.comp planeToModel.symm.continuous.continuousOn fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := hy; simpa using hx
  have hv_ae : TauCeti.W1p.value v =ᵐ[volume.restrict
      (modelAnnulusOpen z ρ₁ ρ₂ : Set (WithLp 2 (ℝ × ℝ)))] (f ∘ planeToModel.symm) :=
    (TauCeti.W1p.value_compAffineIsometryEquivL_ae planeToModel.symm.toAffineIsometryEquiv
      (preimage_modelAnnulus z ρ₁ ρ₂) φ).trans
      ((measurePreserving_planeToModel_symm_annulus z ρ₁ ρ₂).quasiMeasurePreserving.ae_eq_comp hφ)
  have htr_m := TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
    (isLipschitzDomainWith_modelAnnulus z hρ₁ hρ) (isBounded_modelAnnulus z ρ₁ ρ₂) hf_m hv_ae
  have hmpF := measurePreserving_planeToModel_frontier z ρ₁ ρ₂
  have hpull := Lp.coeFn_compMeasurePreserving
    (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
      (isLipschitzDomainWith_modelAnnulus z hρ₁ hρ) (isBounded_modelAnnulus z ρ₁ ρ₂) v) hmpF
  filter_upwards [hpull, hmpF.quasiMeasurePreserving.ae_eq_comp htr_m] with x hx1 hx2
  change (Lp.compMeasurePreservingₗᵢ ℝ planeToModel hmpF _) x = f x
  rw [Lp.compMeasurePreservingₗᵢ_apply]
  simpa using hx1.trans hx2

private lemma lp_two_norm_sq' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private lemma setIntegral_sphere_hausdorff_eq_circleFlux (z : R2) {ρ : ℝ} (hρ : 0 < ρ)
    {f : R2 → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x in Metric.sphere z ρ, f x ∂μHE[1] = circleFlux f z ρ := by
  let γ : ℝ → R2 := fun θ ↦ planeToComplex.symm (circleMap (planeToComplex z) ρ θ)
  have hγ_hasDeriv : ∀ θ : ℝ,
      HasDerivAt γ (planeToComplex.symm (deriv (circleMap (planeToComplex z) ρ) θ)) θ := by
    intro θ
    have h1 := planeToComplex.symm.hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_circleMap (planeToComplex z) ρ θ)
    simpa [Function.comp_def, γ, deriv_circleMap] using h1
  have hγ_deriv_norm : ∀ θ : ℝ, ‖deriv γ θ‖ = ρ := fun θ ↦ by
    rw [(hγ_hasDeriv θ).deriv, LinearIsometryEquiv.norm_map, deriv_circleMap, norm_mul,
      norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hρ]
  have hγ_lip : LipschitzWith ρ.toNNReal γ :=
    lipschitzWith_of_nnNorm_deriv_le (fun θ ↦ (hγ_hasDeriv θ).differentiableAt) fun θ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, hγ_deriv_norm θ, Real.coe_toNNReal ρ hρ.le]
  have hγ_inj : Set.InjOn γ (Ioo 0 (2 * Real.pi)) := fun θ₁ h₁ θ₂ h₂ heq ↦ by
    have hcm : circleMap (planeToComplex z) ρ θ₁ = circleMap (planeToComplex z) ρ θ₂ := by
      have := congrArg planeToComplex heq
      simpa [γ] using this
    exact (injOn_circleMap_of_abs_sub_le' hρ.ne' (by simp)).mono Ioo_subset_Ico_self h₁ h₂ hcm
  have hγ_img : γ '' Ioo 0 (2 * Real.pi) = Metric.sphere z ρ \ {γ 0} := by
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨?_, fun h0 ↦ ?_⟩
      · rw [Metric.mem_sphere, ← planeToComplex.dist_map]
        simp only [γ, LinearIsometryEquiv.apply_symm_apply]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere (planeToComplex z) hρ.le θ)
      · have hcm : circleMap (planeToComplex z) ρ θ = circleMap (planeToComplex z) ρ 0 := by
          have := congrArg planeToComplex h0; simpa [γ] using this
        have h0θ := (injOn_circleMap_of_abs_sub_le' hρ.ne' (by simp))
          (Ioo_subset_Ico_self hθ) (left_mem_Ico.mpr (by positivity)) hcm
        linarith [hθ.1]
    · rintro ⟨hxS, hx0⟩
      have hw : planeToComplex x ∈ Metric.sphere (planeToComplex z) |ρ| := by
        rw [abs_of_pos hρ, Metric.mem_sphere, planeToComplex.dist_map]
        exact Metric.mem_sphere.mp hxS
      obtain ⟨θ, hθ, hcm⟩ := (image_circleMap_Ioc (planeToComplex z) ρ).symm.subset hw
      have hθ_lt : θ < 2 * Real.pi := hθ.2.lt_of_ne fun heq ↦ hx0 <| by
        apply planeToComplex.injective
        rw [← hcm, heq, ← zero_add (2 * Real.pi), periodic_circleMap]
        simp [γ]
      exact ⟨θ, ⟨hθ.1, hθ_lt⟩, planeToComplex.injective (by simpa [γ] using hcm)⟩
  have hnull0 : (μHE[1] : Measure R2) {γ 0} = 0 := by
    have h0 := hγ_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul (measurableSet_singleton 0)
      (Set.injOn_singleton γ 0) (fun _ ↦ (1 : ℝ≥0∞))
    rw [Module.finrank_self, Set.image_singleton, setLIntegral_one] at h0
    rw [h0, Measure.restrict_singleton, Real.volume_singleton]
    simp
  have hrestrict_eq : (μHE[1] : Measure R2).restrict (Metric.sphere z ρ \ {γ 0}) =
      (μHE[1] : Measure R2).restrict (Metric.sphere z ρ) :=
    Measure.restrict_congr_set (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hnull0))
  have harea := hγ_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul measurableSet_Ioo hγ_inj
    (fun x ↦ ENNReal.ofReal (f x))
  rw [Module.finrank_self, hγ_img, hrestrict_eq] at harea
  have hrhs_lint : ∫⁻ θ in Ioo 0 (2 * Real.pi),
      ENNReal.ofReal (fderiv ℝ γ θ).normDet * ENNReal.ofReal (f (γ θ)) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), ρ * f (γ θ)) := by
    have hcongr : ∀ θ ∈ Ioo 0 (2 * Real.pi),
        ENNReal.ofReal (fderiv ℝ γ θ).normDet * ENNReal.ofReal (f (γ θ)) =
          ENNReal.ofReal (ρ * f (γ θ)) := fun θ _ ↦ by
      rw [LinearMap.normDet_eq_norm_apply_one, ContinuousLinearMap.coe_coe,
        fderiv_apply_one_eq_deriv, hγ_deriv_norm θ, ← ENNReal.ofReal_mul hρ.le]
    have hint_rhs : IntegrableOn (fun θ ↦ ρ * f (γ θ)) (Ioo 0 (2 * Real.pi)) :=
      ((continuous_const.mul (hf_cont.comp hγ_lip.continuous)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_rhs
        (ae_of_all _ fun θ ↦ mul_nonneg hρ.le (hf_nn _)),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      integral_Ioc_eq_integral_Ioo]
  have hfin_sphere : (μHE[1] : Measure R2) (Metric.sphere z ρ) ≠ ⊤ := by
    have h1 := hγ_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul measurableSet_Ioo hγ_inj
      (fun _ ↦ (1 : ℝ≥0∞))
    rw [Module.finrank_self, hγ_img, hrestrict_eq, setLIntegral_one] at h1
    rw [h1]
    have hcongr : ∀ θ ∈ Ioo 0 (2 * Real.pi),
        ENNReal.ofReal (fderiv ℝ γ θ).normDet * 1 = ENNReal.ofReal ρ := fun θ _ ↦ by
      rw [mul_one, LinearMap.normDet_eq_norm_apply_one, ContinuousLinearMap.coe_coe,
        fderiv_apply_one_eq_deriv, hγ_deriv_norm θ]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const, Real.volume_Ioo,
      sub_zero]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have : IsFiniteMeasure ((μHE[1] : Measure R2).restrict (Metric.sphere z ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin_sphere.lt_top⟩
  have hf_int_S : IntegrableOn f (Metric.sphere z ρ) μHE[1] := by
    obtain ⟨C, hC⟩ := (isCompact_sphere z ρ).exists_bound_of_continuousOn hf_cont.continuousOn
    exact (integrable_const C).mono' hf_cont.aestronglyMeasurable
      ((ae_restrict_iff' isClosed_sphere.measurableSet).mpr (ae_of_all _ hC))
  have hlhs_lint : ∫⁻ x in Metric.sphere z ρ, ENNReal.ofReal (f x) ∂μHE[1] =
      ENNReal.ofReal (∫ x in Metric.sphere z ρ, f x ∂μHE[1]) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int_S (ae_of_all _ hf_nn)).symm
  rw [hlhs_lint, hrhs_lint] at harea
  have hnn1 : 0 ≤ ∫ x in Metric.sphere z ρ, f x ∂μHE[1] :=
    setIntegral_nonneg isClosed_sphere.measurableSet fun x _ ↦ hf_nn x
  have hnn2 : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ρ * f (γ θ) :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ mul_nonneg hρ.le (hf_nn _)
  have hflux : circleFlux f z ρ = ∫ θ in (0 : ℝ)..(2 * Real.pi), ρ * f (γ θ) := by
    rw [circleFlux_eq_polar]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [polarPt_eq_symm_circleMap]
  rw [hflux]
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp harea

private lemma preimage_annulusOpen (z : R2) (ρ₁ ρ₂ : ℝ) :
    (annulusOpen z ρ₁ ρ₂ : Set R2) =
      planeToModel.toAffineIsometryEquiv ⁻¹'
        (modelAnnulusOpen z ρ₁ ρ₂ : Set (WithLp 2 (ℝ × ℝ))) := by
  ext x
  change x ∈ annulusSet z ρ₁ ρ₂ ↔ planeToModel x ∈ planeToModel '' annulusSet z ρ₁ ρ₂
  exact (planeToModel.injective.mem_set_image).symm

private def annulusBackCLM (z : R2) (ρ₁ ρ₂ : ℝ) :
    TauCeti.W1p volume (modelAnnulusOpen z ρ₁ ρ₂) 2 →L[ℝ]
      TauCeti.W1p volume (annulusOpen z ρ₁ ρ₂) 2 :=
  TauCeti.W1p.compAffineIsometryEquivL planeToModel.toAffineIsometryEquiv
    (preimage_annulusOpen z ρ₁ ρ₂)

private lemma annulusBackCLM_comp (z : R2) (ρ₁ ρ₂ : ℝ)
    (φ : TauCeti.W1p volume (annulusOpen z ρ₁ ρ₂) 2) :
    annulusBackCLM z ρ₁ ρ₂
      (TauCeti.W1p.compAffineIsometryEquivL planeToModel.symm.toAffineIsometryEquiv
        (preimage_modelAnnulus z ρ₁ ρ₂) φ) = φ := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have h1 := TauCeti.W1p.value_compAffineIsometryEquivL_ae planeToModel.toAffineIsometryEquiv
    (preimage_annulusOpen z ρ₁ ρ₂)
    (TauCeti.W1p.compAffineIsometryEquivL planeToModel.symm.toAffineIsometryEquiv
      (preimage_modelAnnulus z ρ₁ ρ₂) φ)
  have h2 := TauCeti.W1p.value_compAffineIsometryEquivL_ae planeToModel.symm.toAffineIsometryEquiv
    (preimage_modelAnnulus z ρ₁ ρ₂) φ
  filter_upwards [h1,
    (measurePreserving_planeToModel_annulus z ρ₁ ρ₂).quasiMeasurePreserving.ae_eq_comp h2]
    with x hx1 hx2
  simpa [annulusBackCLM] using hx1.trans hx2

private lemma annulus_trace_l2_bound_of_testFunction {z : R2} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) {ρ : ℝ} (hρ_mem : ρ ∈ ({ρ₁, ρ₂} : Set ℝ))
    (ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × ℝ))), ℝ)) :
    let uψ := annulusBackCLM z ρ₁ ρ₂
      (TauCeti.W1p.restrictL (le_top : modelAnnulusOpen z ρ₁ ρ₂ ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ))
    ∫ x in Metric.sphere z ρ, (annulusTrace hρ₁ hρ uψ x) ^ 2 ∂μHE[1] ≤
      (8 / (ρ₂ - ρ₁)) * (∫ x in annulusSet z ρ₁ ρ₂, (TauCeti.W1p.value uψ x) ^ 2) +
        4 * (ρ₂ - ρ₁) * (∫ x in annulusSet z ρ₁ ρ₂, ‖TauCeti.W1p.gradient uψ x‖ ^ 2) := by
  intro uψ
  have hρ_pos : 0 < ρ := by
    simp only [mem_insert_iff, mem_singleton_iff] at hρ_mem
    rcases hρ_mem with rfl | rfl <;> linarith
  have hS_sub : Metric.sphere z ρ ⊆ frontier (annulusSet z ρ₁ ρ₂) := by
    rw [frontier_annulusSet z hρ₁ hρ]
    simp only [mem_insert_iff, mem_singleton_iff] at hρ_mem
    rcases hρ_mem with rfl | rfl
    · exact subset_union_right
    · exact subset_union_left
  let fψ : R2 → ℝ := fun x ↦ ψ (planeToModel x)
  have hfψ_cd : ContDiff ℝ ∞ fψ := ψ.contDiff.comp planeToModel.contDiff
  have hmp_inv := measurePreserving_planeToModel_annulus z ρ₁ ρ₂
  have huψ_val : TauCeti.W1p.value uψ =ᵐ[volume.restrict (annulusSet z ρ₁ ρ₂)] fψ := by
    have h1 := TauCeti.W1p.value_compAffineIsometryEquivL_ae planeToModel.toAffineIsometryEquiv
      (preimage_annulusOpen z ρ₁ ρ₂)
      (TauCeti.W1p.restrictL (le_top : modelAnnulusOpen z ρ₁ ρ₂ ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ))
    have h2 := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : modelAnnulusOpen z ρ₁ ρ₂ ≤ ⊤) ψ
    exact h1.trans (hmp_inv.quasiMeasurePreserving.ae_eq_comp h2)
  have huψ_grad : TauCeti.W1p.gradient uψ =ᵐ[volume.restrict (annulusSet z ρ₁ ρ₂)]
      fun x ↦ planeToModel.symm (∇ (ψ : WithLp 2 (ℝ × ℝ) → ℝ) (planeToModel x)) := by
    have h1 := TauCeti.W1p.gradient_compAffineIsometryEquivL_ae planeToModel.toAffineIsometryEquiv
      (preimage_annulusOpen z ρ₁ ρ₂)
      (TauCeti.W1p.restrictL (le_top : modelAnnulusOpen z ρ₁ ρ₂ ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ))
    have h2 : TauCeti.W1p.gradient
        (TauCeti.W1p.restrictL (le_top : modelAnnulusOpen z ρ₁ ρ₂ ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) =ᵐ[volume.restrict
            (modelAnnulusOpen z ρ₁ ρ₂ : Set _)]
        ∇ (ψ : WithLp 2 (ℝ × ℝ) → ℝ) :=
      (TauCeti.W1p.gradient_restrictL_ae (le_top : modelAnnulusOpen z ρ₁ ρ₂ ≤ ⊤) _).trans
        (ae_restrict_of_ae (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) ψ))
    filter_upwards [h1, hmp_inv.quasiMeasurePreserving.ae_eq_comp h2] with x hx1 hx2
    simpa [uψ, annulusBackCLM] using hx1.trans (congrArg _ hx2)
  have htr_ae := annulusTrace_ae_eq_of_continuousOn hρ₁ hρ (φ := uψ)
    hfψ_cd.continuous.continuousOn huψ_val
  have htr_S : annulusTrace hρ₁ hρ uψ =ᵐ[(μHE[1] : Measure R2).restrict (Metric.sphere z ρ)] fψ :=
    ae_restrict_of_ae_restrict_of_subset hS_sub htr_ae
  have hlhs_fψ : ∫ x in Metric.sphere z ρ, (annulusTrace hρ₁ hρ uψ x) ^ 2 ∂μHE[1] =
      circleFlux (fun x ↦ fψ x ^ 2) z ρ := by
    have hcongr : ∫ x in Metric.sphere z ρ, (annulusTrace hρ₁ hρ uψ x) ^ 2 ∂μHE[1] =
        ∫ x in Metric.sphere z ρ, fψ x ^ 2 ∂μHE[1] :=
      integral_congr_ae (htr_S.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr]
    exact setIntegral_sphere_hausdorff_eq_circleFlux z hρ_pos
      (hfψ_cd.continuous.pow 2) (fun _ ↦ sq_nonneg _)
  have hval_fψ : ∫ x in annulusSet z ρ₁ ρ₂, (TauCeti.W1p.value uψ x) ^ 2 =
      ∫ x in annulusSet z ρ₁ ρ₂, fψ x ^ 2 :=
    integral_congr_ae (huψ_val.mono fun x hx ↦ by dsimp only; rw [hx])
  have hgrad_fψ : ∫ x in annulusSet z ρ₁ ρ₂, ‖TauCeti.W1p.gradient uψ x‖ ^ 2 =
      ∫ x in annulusSet z ρ₁ ρ₂, ‖fderiv ℝ fψ x‖ ^ 2 := by
    refine integral_congr_ae (huψ_grad.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, LinearIsometryEquiv.norm_map, gradient, LinearIsometryEquiv.norm_map]
    have hfd : fderiv ℝ fψ x =
        (fderiv ℝ (ψ : WithLp 2 (ℝ × ℝ) → ℝ) (planeToModel x)).comp
          (planeToModel : R2 →L[ℝ] WithLp 2 (ℝ × ℝ)) :=
      ((ψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp x
        planeToModel.hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  rw [hlhs_fψ, hval_fψ, hgrad_fψ]
  exact annulus_trace_l2_bound_of_contDiffOn hρ₁ hρ
    ((hfψ_cd.of_le (by norm_num)).contDiffOn) hρ_mem

/-- **Lemma 5.4 (`trace`, lines 991–995 of `holder1906.tex`)**: for every Sobolev function
`φ ∈ H¹(B(z, ρ₂) \ \overline{B(z, ρ₁)})` (`0 < ρ₁ < ρ₂`), the `L²` boundary integral of its
canonical Sobolev trace `annulusTrace hρ₁ hρ φ` on either boundary circle `∂B(z, ρ)`
(`ρ ∈ {ρ₁, ρ₂}`) satisfies
`∫_{∂B(z, ρ)} (T φ)² dμHE[1] ≤ (8 / (ρ₂ - ρ₁)) ∫_Ω φ² + 4 (ρ₂ - ρ₁) ∫_Ω ‖∇ φ‖²`. -/
theorem annulus_trace_l2_bound {z : R2} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂)
    (φ : TauCeti.W1p volume (annulusOpen z ρ₁ ρ₂) 2)
    {ρ : ℝ} (hρ_mem : ρ ∈ ({ρ₁, ρ₂} : Set ℝ)) :
    ∫ x in Metric.sphere z ρ, (annulusTrace hρ₁ hρ φ x) ^ 2 ∂μHE[1] ≤
      (8 / (ρ₂ - ρ₁)) * (∫ x in annulusSet z ρ₁ ρ₂, (TauCeti.W1p.value φ x) ^ 2) +
        4 * (ρ₂ - ρ₁) * (∫ x in annulusSet z ρ₁ ρ₂, ‖TauCeti.W1p.gradient φ x‖ ^ 2) := by
  have hS_sub : Metric.sphere z ρ ⊆ frontier (annulusSet z ρ₁ ρ₂) := by
    rw [frontier_annulusSet z hρ₁ hρ]
    simp only [mem_insert_iff, mem_singleton_iff] at hρ_mem
    rcases hρ_mem with rfl | rfl
    · exact subset_union_right
    · exact subset_union_left
  let μF : Measure R2 := (μHE[1] : Measure R2).restrict (frontier (annulusSet z ρ₁ ρ₂))
  let R_S : TauCeti.W1p volume (annulusOpen z ρ₁ ρ₂) 2 →L[ℝ]
      Lp ℝ 2 (μF.restrict (Metric.sphere z ρ)) :=
    (LpToLpRestrictCLM R2 ℝ ℝ μF 2 (Metric.sphere z ρ)).comp (annulusTrace hρ₁ hρ)
  have hμF_S : μF.restrict (Metric.sphere z ρ) =
      (μHE[1] : Measure R2).restrict (Metric.sphere z ρ) := by
    dsimp only [μF]
    rw [Measure.restrict_restrict isClosed_sphere.measurableSet, inter_eq_left.mpr hS_sub]
  have hLHS_eq : ∀ u : TauCeti.W1p volume (annulusOpen z ρ₁ ρ₂) 2,
      ‖R_S u‖ ^ 2 = ∫ x in Metric.sphere z ρ, (annulusTrace hρ₁ hρ u x) ^ 2 ∂μHE[1] := fun u ↦ by
    rw [lp_two_norm_sq' (R_S u)]
    have hae := LpToLpRestrictCLM_coeFn ℝ (Metric.sphere z ρ) (annulusTrace hρ₁ hρ u)
    have hcongr : ∫ x, ‖(R_S u) x‖ ^ 2 ∂(μF.restrict (Metric.sphere z ρ)) =
        ∫ x, (annulusTrace hρ₁ hρ u x) ^ 2 ∂(μF.restrict (Metric.sphere z ρ)) :=
      integral_congr_ae (hae.mono fun x hx ↦ by
        dsimp only [R_S, ContinuousLinearMap.comp_apply] at hx ⊢
        rw [hx, Real.norm_eq_abs, sq_abs])
    rw [hcongr, hμF_S]
  have hRHS_eq : ∀ u : TauCeti.W1p volume (annulusOpen z ρ₁ ρ₂) 2,
      (8 / (ρ₂ - ρ₁)) * ‖TauCeti.W1p.valueL u‖ ^ 2 +
          4 * (ρ₂ - ρ₁) * ‖TauCeti.W1p.gradientL u‖ ^ 2 =
        (8 / (ρ₂ - ρ₁)) * (∫ x in annulusSet z ρ₁ ρ₂, (TauCeti.W1p.value u x) ^ 2) +
          4 * (ρ₂ - ρ₁) * (∫ x in annulusSet z ρ₁ ρ₂, ‖TauCeti.W1p.gradient u x‖ ^ 2) := fun u ↦ by
    rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply,
      lp_two_norm_sq' (TauCeti.W1p.value u), lp_two_norm_sq' (TauCeti.W1p.gradient u)]
    simp only [Real.norm_eq_abs, sq_abs]
    have hval : ∫ x in (annulusOpen z ρ₁ ρ₂ : Set R2), (TauCeti.W1p.value u x) ^ 2 =
        ∫ x in annulusSet z ρ₁ ρ₂, (TauCeti.W1p.value u x) ^ 2 :=
      setIntegral_congr_set (by rw [annulusOpen_coe])
    have hgrad : ∫ x in (annulusOpen z ρ₁ ρ₂ : Set R2), ‖TauCeti.W1p.gradient u x‖ ^ 2 =
        ∫ x in annulusSet z ρ₁ ρ₂, ‖TauCeti.W1p.gradient u x‖ ^ 2 :=
      setIntegral_congr_set (by rw [annulusOpen_coe])
    rw [hval, hgrad]
  have hmain : ∀ v : TauCeti.W1p volume (modelAnnulusOpen z ρ₁ ρ₂) 2,
      ‖R_S (annulusBackCLM z ρ₁ ρ₂ v)‖ ^ 2 ≤
        (8 / (ρ₂ - ρ₁)) * ‖TauCeti.W1p.valueL (annulusBackCLM z ρ₁ ρ₂ v)‖ ^ 2 +
          4 * (ρ₂ - ρ₁) * ‖TauCeti.W1p.gradientL (annulusBackCLM z ρ₁ ρ₂ v)‖ ^ 2 := by
    intro v
    refine (TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2)
      ENNReal.ofNat_ne_top (isLipschitzDomainWith_modelAnnulus z hρ₁ hρ)
      (isBounded_modelAnnulus z ρ₁ ρ₂)).induction_on v ?_ ?_
    · exact isClosed_le
        ((R_S.continuous.comp (annulusBackCLM z ρ₁ ρ₂).continuous).norm.pow 2)
        ((continuous_const.mul
            ((TauCeti.W1p.valueL.continuous.comp
              (annulusBackCLM z ρ₁ ρ₂).continuous).norm.pow 2)).add
          (continuous_const.mul
            ((TauCeti.W1p.gradientL.continuous.comp
              (annulusBackCLM z ρ₁ ρ₂).continuous).norm.pow 2)))
    · intro ψ
      let uψ := annulusBackCLM z ρ₁ ρ₂
        (TauCeti.W1p.restrictL (le_top : modelAnnulusOpen z ρ₁ ρ₂ ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ))
      exact (hLHS_eq uψ).trans_le
        ((annulus_trace_l2_bound_of_testFunction hρ₁ hρ hρ_mem ψ).trans_eq (hRHS_eq uψ).symm)
  have h0 := hmain (TauCeti.W1p.compAffineIsometryEquivL planeToModel.symm.toAffineIsometryEquiv
    (preimage_modelAnnulus z ρ₁ ρ₂) φ)
  rw [annulusBackCLM_comp] at h0
  exact (hLHS_eq φ).symm.trans_le (h0.trans_eq (hRHS_eq φ))

end Papers.arxiv_1906_09110

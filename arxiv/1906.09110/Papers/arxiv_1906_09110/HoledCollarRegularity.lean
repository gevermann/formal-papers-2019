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
public import Papers.arxiv_1906_09110.CircularBoundaryGreen
public import Papers.arxiv_1906_09110.NewtonianAndGreenVolume
public import Papers.arxiv_1906_09110.AnnularTraceAndPoincare
public import Papers.arxiv_1906_09110.NeumannEnergyAndL1
public import Papers.arxiv_1906_09110.CollarRegularity


/-!
# Collar `C^{2,α}` Regularity on Holed Domains (Propositions 5.8 and 5.12)

This module transfers the centered annular collar estimates of `CollarRegularity` to each excised
circular hole collar `B(z_k, r_k + d/3) \ \overline{B(z_k, r_k)}` and to the exterior boundary
collar `B(z₀, r₀) \ \overline{B(z₀, r₀ - d/3)}` of a general `HoledDomain`, proving Proposition
5.8 (`prop13`) and Proposition 5.12 (`prop17`) of Cañulef-Aguilar and Henao
(`arXiv:1906.09110`).

## Main declarations

* `Papers.arxiv_1906_09110.holed_inner_collars_c2_l1`,
  `Papers.arxiv_1906_09110.neumann_inner_collars_regularity`: Proposition 5.8 (`prop13`).
* `Papers.arxiv_1906_09110.holed_outer_collar_c2_l1`,
  `Papers.arxiv_1906_09110.neumann_outer_collar_regularity`: Proposition 5.12 (`prop17`).

## Source correspondence

* Sections 5.3–5.4, Proposition 5.8 (`prop13`, lines 1023–1034) and Proposition 5.12 (`prop17`,
  lines 1088–1101 of `holder1906.tex`).

## Formalization notes

* Proposition 5.12 (`prop17`) uses the repaired outer-collar Green's representation
  `annulus_neumann_green_repr_outer` (`prop15`, see `README.md`).
-/


public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped ContDiff Gradient Interval NNReal RealInnerProductSpace Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-! ### Exponent Monotonicity and Collar Norm Transfer Helpers -/

/-- Anti-monotonicity of real powers `x ↦ x ^ p` on `(0, ∞)` when `p ≤ 0`. -/
theorem rpow_anti_of_nonpos {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : p ≤ 0) :
    b ^ p ≤ a ^ p := by
  have hq : 0 ≤ -p := neg_nonneg.mpr hp
  have hb : 0 < b := ha.trans_le hab
  have h1 : a ^ (-p) ≤ b ^ (-p) := Real.rpow_le_rpow ha.le hab hq
  have h2 := inv_anti₀ (Real.rpow_pos_of_pos ha (-p)) h1
  rwa [← Real.rpow_neg hb.le, ← Real.rpow_neg ha.le, neg_neg] at h2

/-- Fast membership equivalence for translated annuli without running `simp` at call sites. -/
theorem add_mem_annulusSet_iff (z w : R2) (r₁ r₂ : ℝ) :
    z + w ∈ annulusSet z r₁ r₂ ↔ w ∈ annulusSet 0 r₁ r₂ := by
  simp [mem_annulusSet_iff, dist_eq_norm]

private lemma add_mem_sphere_iff (z w : R2) (R : ℝ) :
    z + w ∈ Metric.sphere z R ↔ w ∈ Metric.sphere 0 R := by
  simp

/-- Nonnegativity of the geometric constant `B(E)` for every `E : HoledDomain`. -/
theorem geomConstantB_nonneg (E : HoledDomain) : 0 ≤ E.geomConstantB := by
  rw [E.geomConstantB_def]
  have hV : 0 ≤ volume.real E.domain := (holedDomain_volume_pos E).le
  have hCP : 0 ≤ E.poincareConstant := E.poincareConstant_nonneg
  have hd : 0 ≤ E.d := E.hd_pos.le
  have hr₀ : 0 ≤ E.r₀ := E.r₀_pos.le
  positivity

private lemma holderSeminormOn_congr_set {F : Type} [MetricSpace F] {α : ℝ≥0}
    {f₁ f₂ : R2 → F} {S₁ S₂ : Set R2} (hS : S₁ = S₂) (hf : ∀ x ∈ S₁, f₁ x = f₂ x)
    (hm₁ : MemHolder α (S₁.domRestrict f₁)) :
    MemHolder α (S₂.domRestrict f₂) ∧
      holderSeminormOn α f₁ S₁ = holderSeminormOn α f₂ S₂ := by
  subst hS
  have hdom : S₁.domRestrict f₁ = S₁.domRestrict f₂ := funext fun x ↦ hf x.1 x.2
  exact ⟨hdom ▸ hm₁, by rw [holderSeminormOn_def, holderSeminormOn_def, hdom]⟩

private lemma c2_norms_translate_back {α : ℝ≥0} (z : R2) {r₁ r₂ : ℝ}
    {E : HoledDomain} (hsub : annulusSet z r₁ r₂ ⊆ E.domain)
    {u : R2 → ℝ} (hu_harm : HarmonicOnNhd u E.domain)
    (hm1 : MemHolder α ((annulusSet 0 r₁ r₂).domRestrict (fderiv ℝ (fun w ↦ u (z + w)))))
    (hm2 : MemHolder α
      ((annulusSet 0 r₁ r₂).domRestrict (iteratedFDeriv ℝ 2 (fun w ↦ u (z + w))))) :
    let Ω_z := annulusSet z r₁ r₂
    let Ω_0 := annulusSet (0 : R2) r₁ r₂
    let v : R2 → ℝ := fun w ↦ u (z + w)
    MemHolder α (Ω_z.domRestrict (fderiv ℝ u)) ∧
    MemHolder α (Ω_z.domRestrict (iteratedFDeriv ℝ 2 u)) ∧
    supNormOn (fderiv ℝ u) Ω_z = supNormOn (fderiv ℝ v) Ω_0 ∧
    c1HolderSeminormOn α u Ω_z = c1HolderSeminormOn α v Ω_0 ∧
    supNormOn (iteratedFDeriv ℝ 2 u) Ω_z = supNormOn (iteratedFDeriv ℝ 2 v) Ω_0 ∧
    c2HolderSeminormOn α u Ω_z = c2HolderSeminormOn α v Ω_0 := by
  dsimp only
  let Ω_z := annulusSet z r₁ r₂
  let Ω_0 := annulusSet (0 : R2) r₁ r₂
  let v : R2 → ℝ := fun w ↦ u (z + w)
  have hd1 : ∀ x ∈ E.domain, DifferentiableAt ℝ u x :=
    fun x hx ↦ (hu_harm x hx).1.differentiableAt (by simp)
  have hu_cd2 := harmonicOnNhd_contDiffOn_nat 2 E.isOpen_domain hu_harm
  have hd2 : ∀ x ∈ E.domain, DifferentiableAt ℝ (fderiv ℝ u) x := fun x hx ↦
    ((hu_cd2.fderiv_of_isOpen E.isOpen_domain (m := 1) (by norm_num)).differentiableOn
      one_ne_zero x hx).differentiableAt (E.isOpen_domain.mem_nhds hx)
  have hpre_eq : (fun w ↦ z + w) ⁻¹' Ω_z = Ω_0 := annulusSet_preimage_add z r₁ r₂
  have hfd_eq : ∀ w ∈ Ω_0, fderiv ℝ v w = fderiv ℝ u (z + w) := fun w hw ↦
    fderiv_translate_eq z (hd1 (z + w) (hsub ((add_mem_annulusSet_iff z w r₁ r₂).mpr hw)))
  have hifd_eq : ∀ w ∈ Ω_0, iteratedFDeriv ℝ 2 v w = iteratedFDeriv ℝ 2 u (z + w) := fun w hw ↦
    iteratedFDeriv_two_translate_eq z E.isOpen_domain hd1 hd2
      (hsub ((add_mem_annulusSet_iff z w r₁ r₂).mpr hw))
  obtain ⟨hm1_sh, heq_sh1⟩ := holderSeminormOn_congr_set hpre_eq.symm hfd_eq hm1
  obtain ⟨hm2_sh, heq_sh2⟩ := holderSeminormOn_congr_set hpre_eq.symm hifd_eq hm2
  obtain ⟨hm1_back, _⟩ := holderSeminormOn_translate_le (-z) hm1_sh
  obtain ⟨hm2_back, _⟩ := holderSeminormOn_translate_le (-z) hm2_sh
  have hpre_back : (fun w ↦ -z + w) ⁻¹' ((fun w ↦ z + w) ⁻¹' Ω_z) = Ω_z := by ext w; simp
  obtain ⟨hm1_u, _⟩ := holderSeminormOn_congr_set (f₂ := fderiv ℝ u) hpre_back
    (fun w _ ↦ by simp) hm1_back
  obtain ⟨hm2_u, _⟩ := holderSeminormOn_congr_set (f₂ := iteratedFDeriv ℝ 2 u) hpre_back
    (fun w _ ↦ by simp) hm2_back
  have hsup1 : supNormOn (fderiv ℝ v) Ω_0 = supNormOn (fderiv ℝ u) Ω_z := by
    have himg : (fun w ↦ ‖fderiv ℝ v w‖) '' Ω_0 =
        (fun w ↦ ‖fderiv ℝ u (z + w)‖) '' ((fun w ↦ z + w) ⁻¹' Ω_z) := by
      rw [hpre_eq]; exact image_congr fun w hw ↦ congrArg norm (hfd_eq w hw)
    rw [supNormOn_def, himg, ← supNormOn_def, supNormOn_translate]
  have hsup2 : supNormOn (iteratedFDeriv ℝ 2 v) Ω_0 = supNormOn (iteratedFDeriv ℝ 2 u) Ω_z := by
    have himg : (fun w ↦ ‖iteratedFDeriv ℝ 2 v w‖) '' Ω_0 =
        (fun w ↦ ‖iteratedFDeriv ℝ 2 u (z + w)‖) '' ((fun w ↦ z + w) ⁻¹' Ω_z) := by
      rw [hpre_eq]; exact image_congr fun w hw ↦ congrArg norm (hifd_eq w hw)
    rw [supNormOn_def, himg, ← supNormOn_def, supNormOn_translate]
  have hsem1 : c1HolderSeminormOn α v Ω_0 = c1HolderSeminormOn α u Ω_z := by
    rw [c1HolderSeminormOn_def, c1HolderSeminormOn_def]
    exact heq_sh1.trans (holderSeminormOn_translate z hm1_u)
  have hsem2 : c2HolderSeminormOn α v Ω_0 = c2HolderSeminormOn α u Ω_z := by
    rw [c2HolderSeminormOn_def, c2HolderSeminormOn_def]
    exact heq_sh2.trans (holderSeminormOn_translate z hm2_u)
  exact ⟨hm1_u, hm2_u, hsup1.symm, hsem1.symm, hsup2.symm, hsem2.symm⟩

/-! ### Proposition 5.8 (`prop13`) and Proposition 5.12 (`prop17`) -/

/-- `L¹(E)`-form of Proposition 5.8 (`prop13`) on the inner hole collars. -/
theorem holed_inner_collars_c2_l1 {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : HoledDomain) {g u : R2 → ℝ},
      E.IsBoundaryC1Holder α g → IsNeumannSolution E g u →
      let A := ⋃ k : Fin E.n, annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)
      let g' := E.boundaryTangentialDeriv g
      let I_u := ∫ x in E.domain, ‖u x‖
      (∀ k : Fin E.n,
        MemHolder α ((annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)).domRestrict (fderiv ℝ u)) ∧
        MemHolder α
          ((annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)).domRestrict (iteratedFDeriv ℝ 2 u))) ∧
      supNormOn (fderiv ℝ u) A ≤
        C * (supNormOn g E.boundary + E.d ^ (-4 : ℝ) * E.r₀ * I_u) +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary ∧
      (∀ k : Fin E.n, c1HolderSeminormOn α u (annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) ≤
        C * (E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u +
          E.d ^ (-(α : ℝ)) * supNormOn g E.boundary) +
          C * holderSeminormOn α g E.boundary) ∧
      supNormOn (iteratedFDeriv ℝ 2 u) A ≤
        C * (E.d ^ (-5 : ℝ) * E.r₀ * I_u + E.d ^ (-1 : ℝ) * supNormOn g E.boundary) +
          C * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
          C * supNormOn g' E.boundary +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary ∧
      (∀ k : Fin E.n, c2HolderSeminormOn α u (annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) ≤
        C * (E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u +
          E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary) +
          C * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
          C * E.d ^ (-(α : ℝ)) * supNormOn g' E.boundary +
          C * holderSeminormOn α g' E.boundary) := by
  obtain ⟨C₀, hC₀, hcen⟩ := centered_inner_collar_c2_l1 hα0 hα1
  refine ⟨C₀, hC₀, fun E {g u} hg hu ↦ ?_⟩
  dsimp only
  obtain ⟨hu_harm, hu_c2, _, _, hu_bc_in, _⟩ := (isNeumannSolution_iff E g u).mp hu
  obtain ⟨_, hm_g_bd, hbdd_g_bd, hm_g'_bd, hbdd_g'_bd⟩ := boundary_c1Holder_props hα0 hα1 hg
  have hu_c1 : ContDiffOn ℝ 1 u (closure E.domain) := hu_c2.of_le (by norm_num)
  have hu_int_norm : IntegrableOn (fun x ↦ ‖u x‖) E.domain :=
    (hu_c2.continuousOn.norm.integrableOn_compact
      (isCompact_closure_holedDomain E)).mono_set subset_closure
  have hk_all : ∀ k : Fin E.n,
      let C_k := annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)
      let g' := E.boundaryTangentialDeriv g
      let I_u := ∫ x in E.domain, ‖u x‖
      MemHolder α (C_k.domRestrict (fderiv ℝ u)) ∧
      MemHolder α (C_k.domRestrict (iteratedFDeriv ℝ 2 u)) ∧
      supNormOn (fderiv ℝ u) C_k ≤
        C₀ * (supNormOn g E.boundary + E.d ^ (-4 : ℝ) * E.r₀ * I_u) +
          C₀ * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary ∧
      c1HolderSeminormOn α u C_k ≤
        C₀ * (E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u +
          E.d ^ (-(α : ℝ)) * supNormOn g E.boundary) +
          C₀ * holderSeminormOn α g E.boundary ∧
      supNormOn (iteratedFDeriv ℝ 2 u) C_k ≤
        C₀ * (E.d ^ (-5 : ℝ) * E.r₀ * I_u + E.d ^ (-1 : ℝ) * supNormOn g E.boundary) +
          C₀ * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
          C₀ * supNormOn g' E.boundary +
          C₀ * E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary ∧
      c2HolderSeminormOn α u C_k ≤
        C₀ * (E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u +
          E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary) +
          C₀ * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
          C₀ * E.d ^ (-(α : ℝ)) * supNormOn g' E.boundary +
          C₀ * holderSeminormOn α g' E.boundary := fun k ↦ by
    dsimp only
    let z := E.z k; let R := E.r k; let d := E.d
    have hd : 0 < d := E.hd_pos
    have hdR : d ≤ R := E.hr_ge k
    have hR : 0 < R := E.r_pos k
    have hr₀ : 0 < E.r₀ := E.r₀_pos
    have hRr₀ : R ≤ E.r₀ := by linarith [E.r_add_d_le_r₀ k]
    have hcol_sub : annulusSet z R (R + d) ⊆ E.domain := holedDomain_inner_collar_subset E k
    have hsub3 : annulusSet z R (R + d / 3) ⊆ E.domain := fun x hx ↦
      hcol_sub (mem_annulusSet_iff.mpr
        ⟨(mem_annulusSet_iff.mp hx).1, by linarith [(mem_annulusSet_iff.mp hx).2]⟩)
    let v : R2 → ℝ := fun w ↦ u (z + w)
    let g₀ : R2 → ℝ := fun w ↦ g (z + w)
    have hg₀ : IsCircleC1Holder α 0 R g₀ :=
      isCircleC1Holder_translate ((E.isBoundaryC1Holder_iff α g).mp hg |>.2 k)
    have hv_harm : HarmonicOnNhd v (annulusSet 0 R (R + d)) := by
      rw [← annulusSet_preimage_add z R (R + d)]
      exact harmonicOnNhd_translate z (isOpen_annulusSet z R (R + d)) (hu_harm.mono hcol_sub)
    have hv_c1 : ContDiffOn ℝ 1 v (closure (annulusSet 0 R (R + d))) := by
      have hsub0 : annulusSet 0 R (R + d) ⊆ (fun w ↦ z + w) ⁻¹' closure E.domain := fun q hq ↦
        subset_closure (hcol_sub ((add_mem_annulusSet_iff z q R (R + d)).mpr hq))
      have hmaps : MapsTo (fun w ↦ z + w) (closure (annulusSet 0 R (R + d))) (closure E.domain) :=
        fun w hw ↦ closure_minimal hsub0 (isClosed_closure.preimage (by fun_prop)) hw
      exact hu_c1.comp (contDiff_const.add contDiff_id).contDiffOn hmaps
    have hv_bc : ∀ y ∈ Metric.sphere (0 : R2) R,
        fderivWithin ℝ v (closure (annulusSet 0 R (R + d))) y (R⁻¹ • y) = g₀ y := fun y hy ↦ by
      have hy_cl : y ∈ closure (annulusSet 0 R (R + d)) := by
        rw [closure_annulusSet_eq hR.le (by linarith)]
        simp [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
          mem_sphere_zero_iff_norm.mp hy, hd.le]
      rw [fderivWithin_collar_translate hR hd hcol_sub hu_c1 hy_cl]
      have hzy_sp : z + y ∈ Metric.sphere z R := (add_mem_sphere_iff z y R).mpr hy
      have hbc := hu_bc_in k (z + y) hzy_sp
      rwa [add_sub_cancel_left] at hbc
    obtain ⟨hm1, hm2, hb1, hb2, hb3, hb4⟩ := hcen hd hdR hg₀ hv_harm hv_c1 hv_bc
    obtain ⟨hm1_u, hm2_u, heq1, heq2, heq3, heq4⟩ :=
      c2_norms_translate_back z hsub3 hu_harm hm1 hm2
    have hI_le : (∫ w in annulusSet (0 : R2) R (R + d), ‖v w‖) ≤ ∫ x in E.domain, ‖u x‖ := by
      rw [← annulusSet_preimage_add z R (R + d),
        setIntegral_preimage_add_left z (isOpen_annulusSet z R (R + d)).measurableSet
          (fun x ↦ ‖u x‖)]
      exact setIntegral_mono_set hu_int_norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        hcol_sub.eventuallySubset
    have hSk_sub : Metric.sphere z R ⊆ E.boundary := fun y hy ↦ by
      rw [E.boundary_def]; exact Or.inr (mem_iUnion.mpr ⟨k, hy⟩)
    have hSk_ne : (Metric.sphere z R).Nonempty := sphere_nonempty_of_nonneg _ hR.le
    obtain ⟨hm_g_Sk, hhol_g_Sk⟩ := holderSeminormOn_mono hSk_sub hm_g_bd
    obtain ⟨hm_g'_Sk, hhol_g'_Sk⟩ := holderSeminormOn_mono hSk_sub hm_g'_bd
    have hsup_g : supNormOn g₀ (Metric.sphere 0 R) ≤ supNormOn g E.boundary := by
      rw [← sphere_preimage_add z R, supNormOn_translate]
      exact supNormOn_mono hSk_ne hSk_sub hbdd_g_bd
    have hhol_g : holderSeminormOn α g₀ (Metric.sphere 0 R) ≤ holderSeminormOn α g E.boundary := by
      rw [← sphere_preimage_add z R, holderSeminormOn_translate z hm_g_Sk]
      exact hhol_g_Sk
    have hsup_dg : supNormOn (circleArcDeriv 0 R g₀) (Metric.sphere 0 R) ≤
        supNormOn (E.boundaryTangentialDeriv g) E.boundary := by
      have himg : (fun y ↦ ‖circleArcDeriv 0 R g₀ y‖) '' Metric.sphere 0 R =
          (fun y ↦ ‖E.boundaryTangentialDeriv g (z + y)‖) ''
            ((fun y ↦ z + y) ⁻¹' Metric.sphere z R) := by
        rw [sphere_preimage_add]
        refine image_congr fun y hy ↦ congrArg norm ?_
        have hzy : z + y ∈ Metric.sphere z R := (add_mem_sphere_iff z y R).mpr hy
        rw [circleArcDeriv_translate, boundaryTangentialDeriv_eq_inner E g k hzy]
      rw [supNormOn_def, himg, ← supNormOn_def, supNormOn_translate]
      exact supNormOn_mono hSk_ne hSk_sub hbdd_g'_bd
    have hhol_dg : holderSeminormOn α (circleArcDeriv 0 R g₀) (Metric.sphere 0 R) ≤
        holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by
      obtain ⟨hm_sh, _⟩ := holderSeminormOn_translate_le z hm_g'_Sk
      obtain ⟨_, heq_sh⟩ := holderSeminormOn_congr_set (f₂ := circleArcDeriv 0 R g₀)
        (sphere_preimage_add z R)
        (fun y hy ↦ by
          rw [circleArcDeriv_translate, boundaryTangentialDeriv_eq_inner E g k hy]) hm_sh
      rw [← heq_sh, holderSeminormOn_translate z hm_g'_Sk]
      exact hhol_g'_Sk
    have hI0_nn : 0 ≤ ∫ w in annulusSet (0 : R2) R (R + d), ‖v w‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hsg0_nn : 0 ≤ supNormOn g₀ (Metric.sphere 0 R) :=
      supNormOn_nonneg (sphere_nonempty_of_nonneg _ hR.le)
    have hhg0_nn : 0 ≤ holderSeminormOn α g₀ (Metric.sphere 0 R) := holderSeminormOn_nonneg _ _ _
    have hsdg0_nn : 0 ≤ supNormOn (circleArcDeriv 0 R g₀) (Metric.sphere 0 R) :=
      supNormOn_nonneg (sphere_nonempty_of_nonneg _ hR.le)
    have hhdg0_nn : 0 ≤ holderSeminormOn α (circleArcDeriv 0 R g₀) (Metric.sphere 0 R) :=
      holderSeminormOn_nonneg _ _ _
    have hp_α : R ^ (α : ℝ) ≤ E.r₀ ^ (α : ℝ) := Real.rpow_le_rpow hR.le hRr₀ hα0.le
    have hp_2α : R ^ (2 - (α : ℝ)) ≤ E.r₀ ^ (2 - (α : ℝ)) :=
      Real.rpow_le_rpow hR.le hRr₀ (by linarith)
    have hp_nα : R ^ (-(α : ℝ)) ≤ d ^ (-(α : ℝ)) :=
      rpow_anti_of_nonpos hd hdR (by linarith)
    have hp_n1 : R⁻¹ ≤ d ^ (-1 : ℝ) := by
      rw [← Real.rpow_neg_one R]; exact rpow_anti_of_nonpos hd hdR (by norm_num)
    have hp_α1 : R ^ ((α : ℝ) - 1) ≤ d ^ ((α : ℝ) - 1) :=
      rpow_anti_of_nonpos hd hdR (by linarith)
    have hp_n1α : R ^ (-1 - (α : ℝ)) ≤ d ^ (-1 - (α : ℝ)) :=
      rpow_anti_of_nonpos hd hdR (by linarith)
    refine ⟨hm1_u, hm2_u, ?_, ?_, ?_, ?_⟩
    · rw [heq1]
      refine hb1.trans ?_
      have ht1 : R * d ^ (-4 : ℝ) * (∫ w in annulusSet (0 : R2) R (R + d), ‖v w‖) ≤
          d ^ (-4 : ℝ) * E.r₀ * ∫ x in E.domain, ‖u x‖ :=
        (mul_le_mul (mul_le_mul_of_nonneg_right hRr₀ (by positivity)) hI_le hI0_nn
          (by positivity)).trans_eq (by ring)
      have ht2 : R ^ (α : ℝ) * holderSeminormOn α g₀ (Metric.sphere 0 R) ≤
          E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary :=
        mul_le_mul hp_α hhol_g hhg0_nn (by positivity)
      exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hsup_g ht1) ht2) hC₀.le).trans_eq
        (by ring)
    · rw [heq2]
      refine hb2.trans ?_
      have ht1 : R ^ (-(α : ℝ)) * supNormOn g₀ (Metric.sphere 0 R) ≤
          d ^ (-(α : ℝ)) * supNormOn g E.boundary :=
        mul_le_mul hp_nα hsup_g hsg0_nn (by positivity)
      have ht2 : R ^ (2 - (α : ℝ)) * d ^ (-5 : ℝ) *
            (∫ w in annulusSet (0 : R2) R (R + d), ‖v w‖) ≤
          d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * ∫ x in E.domain, ‖u x‖ :=
        (mul_le_mul (mul_le_mul_of_nonneg_right hp_2α (by positivity)) hI_le hI0_nn
          (by positivity)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) hhol_g) hC₀.le).trans_eq
        (by ring)
    · rw [heq3]
      refine hb3.trans ?_
      have ht1 : R⁻¹ * supNormOn g₀ (Metric.sphere 0 R) ≤
          d ^ (-1 : ℝ) * supNormOn g E.boundary :=
        mul_le_mul hp_n1 hsup_g hsg0_nn (by positivity)
      have ht2 : R * d ^ (-5 : ℝ) * (∫ w in annulusSet (0 : R2) R (R + d), ‖v w‖) ≤
          d ^ (-5 : ℝ) * E.r₀ * ∫ x in E.domain, ‖u x‖ :=
        (mul_le_mul (mul_le_mul_of_nonneg_right hRr₀ (by positivity)) hI_le hI0_nn
          (by positivity)).trans_eq (by ring)
      have ht3 : R ^ ((α : ℝ) - 1) * holderSeminormOn α g₀ (Metric.sphere 0 R) ≤
          d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary :=
        mul_le_mul hp_α1 hhol_g hhg0_nn (by positivity)
      have ht5 : R ^ (α : ℝ) * holderSeminormOn α (circleArcDeriv 0 R g₀) (Metric.sphere 0 R) ≤
          E.r₀ ^ (α : ℝ) * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary :=
        mul_le_mul hp_α hhol_dg hhdg0_nn (by positivity)
      exact (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) hsup_dg) ht5)
        hC₀.le).trans_eq (by ring)
    · rw [heq4]
      refine hb4.trans ?_
      have ht1 : R ^ (-1 - (α : ℝ)) * supNormOn g₀ (Metric.sphere 0 R) ≤
          d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary :=
        mul_le_mul hp_n1α hsup_g hsg0_nn (by positivity)
      have ht2 : R ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) *
            (∫ w in annulusSet (0 : R2) R (R + d), ‖v w‖) ≤
          d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * ∫ x in E.domain, ‖u x‖ :=
        (mul_le_mul (mul_le_mul_of_nonneg_right hp_2α (by positivity)) hI_le hI0_nn
          (by positivity)).trans_eq (by ring)
      have ht3 : R⁻¹ * holderSeminormOn α g₀ (Metric.sphere 0 R) ≤
          d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary :=
        mul_le_mul hp_n1 hhol_g hhg0_nn (by positivity)
      have ht4 : R ^ (-(α : ℝ)) * supNormOn (circleArcDeriv 0 R g₀) (Metric.sphere 0 R) ≤
          d ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary :=
        mul_le_mul hp_nα hsup_dg hsdg0_nn (by positivity)
      exact (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) hhol_dg)
        hC₀.le).trans_eq (by ring)
  let k₀ : Fin E.n := ⟨0, E.hn_pos⟩
  have hCk_ne : ∀ k : Fin E.n, (annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)).Nonempty := fun k ↦ by
    obtain ⟨w, hw⟩ := nonempty_annulusSet_plane (E.r_pos k).le
      (by linarith [E.hd_pos] : E.r k < E.r k + E.d / 3)
    exact ⟨E.z k + w, (add_mem_annulusSet_iff (E.z k) w (E.r k) (E.r k + E.d / 3)).mpr hw⟩
  have hA_ne : (⋃ k : Fin E.n, annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)).Nonempty := by
    obtain ⟨x, hx⟩ := hCk_ne k₀
    exact ⟨x, mem_iUnion.mpr ⟨k₀, hx⟩⟩
  have hCk_bdd : ∀ k : Fin E.n,
      Bornology.IsBounded (annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) := fun k ↦
    Metric.isBounded_ball.subset (by rw [annulusSet_def]; exact sdiff_subset)
  refine ⟨fun k ↦ ⟨(hk_all k).1, (hk_all k).2.1⟩,
    supNormOn_le hA_ne fun x hx ↦ ?_,
    fun k ↦ (hk_all k).2.2.2.1,
    supNormOn_le hA_ne fun x hx ↦ ?_,
    fun k ↦ (hk_all k).2.2.2.2.2⟩
  · obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    exact (norm_le_supNormOn (bddAbove_norm_image_of_memHolder (hCk_bdd k) (hk_all k).1)
      hxk).trans (hk_all k).2.2.1
  · obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    exact (norm_le_supNormOn (bddAbove_norm_image_of_memHolder (hCk_bdd k) (hk_all k).2.1)
      hxk).trans (hk_all k).2.2.2.2.1

/-- **Proposition 5.8 (`prop13`, lines 1023–1029 of `holder1906.tex`)**: `C^{2,α}` regularity
near the circular holes `A = ⋃_{k=1}^n B(z_k, r_k + d/3) \ \overline{B(z_k, r_k)}`. -/
theorem neumann_inner_collars_regularity {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : HoledDomain) {g u : R2 → ℝ},
      E.IsBoundaryC1Holder α g → IsNeumannSolution E g u →
      let A := ⋃ k : Fin E.n, annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)
      let g' := E.boundaryTangentialDeriv g
      supNormOn (fderiv ℝ u) A ≤
        C * (1 + E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀) * supNormOn g E.boundary +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary ∧
      (∀ k : Fin E.n, c1HolderSeminormOn α u (annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) ≤
        C * (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) + E.d ^ (-(α : ℝ))) *
          supNormOn g E.boundary + C * holderSeminormOn α g E.boundary) ∧
      supNormOn (iteratedFDeriv ℝ 2 u) A ≤
        C * (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ + E.d ^ (-1 : ℝ)) * supNormOn g E.boundary +
          C * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
          C * supNormOn g' E.boundary +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary ∧
      (∀ k : Fin E.n, c2HolderSeminormOn α u (annulusSet (E.z k) (E.r k) (E.r k + E.d / 3)) ≤
        C * (E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) + E.d ^ (-1 - (α : ℝ))) *
          supNormOn g E.boundary +
          C * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
          C * E.d ^ (-(α : ℝ)) * supNormOn g' E.boundary +
          C * holderSeminormOn α g' E.boundary) := by
  obtain ⟨C₁, hC₁, hin⟩ := holed_inner_collars_c2_l1 hα0 hα1
  obtain ⟨C_L, hC_L, hl1⟩ := neumann_holed_l1_bound
  let C : ℝ := C₁ * max C_L 1
  have hC1_le : C₁ ≤ C := le_mul_of_one_le_right hC₁.le (le_max_right _ _)
  have hCL_le : C₁ * C_L ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) hC₁.le
  refine ⟨C, by positivity, fun E {g u} hg hu ↦ ?_⟩
  dsimp only
  obtain ⟨hg_cont, _, _, _, _⟩ := boundary_c1Holder_props hα0 hα1 hg
  have hI_le := hl1 E hg_cont hu
  obtain ⟨_, hb1, hb2, hb3, hb4⟩ := hin E hg hu
  have hbd_ne : E.boundary.Nonempty := by
    obtain ⟨y, hy⟩ := sphere_nonempty_of_nonneg _ E.r₀_pos.le
    exact ⟨y, by rw [E.boundary_def]; exact Or.inl hy⟩
  have hsg_nn : 0 ≤ supNormOn g E.boundary := supNormOn_nonneg hbd_ne
  have hhg_nn : 0 ≤ holderSeminormOn α g E.boundary := holderSeminormOn_nonneg _ _ _
  have hsdg_nn : 0 ≤ supNormOn (E.boundaryTangentialDeriv g) E.boundary := supNormOn_nonneg hbd_ne
  have hhdg_nn : 0 ≤ holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary :=
    holderSeminormOn_nonneg _ _ _
  have hB_nn : 0 ≤ E.geomConstantB := geomConstantB_nonneg E
  have hd : 0 < E.d := E.hd_pos
  have hr₀ : 0 < E.r₀ := E.r₀_pos
  refine ⟨?_, fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · calc supNormOn (fderiv ℝ u) _
        ≤ C₁ * (supNormOn g E.boundary +
            E.d ^ (-4 : ℝ) * E.r₀ * (C_L * E.geomConstantB * supNormOn g E.boundary)) +
            C₁ * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary := hb1.trans (by gcongr)
      _ = C₁ * supNormOn g E.boundary +
            (C₁ * C_L) * (E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀ * supNormOn g E.boundary) +
            C₁ * (E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary) := by ring
      _ ≤ C * supNormOn g E.boundary +
            C * (E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀ * supNormOn g E.boundary) +
            C * (E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary) := by gcongr
      _ = C * (1 + E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀) * supNormOn g E.boundary +
            C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary := by ring
  · calc c1HolderSeminormOn α u _
        ≤ C₁ * (E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) *
              (C_L * E.geomConstantB * supNormOn g E.boundary) +
            E.d ^ (-(α : ℝ)) * supNormOn g E.boundary) +
            C₁ * holderSeminormOn α g E.boundary :=
          (hb2 k).trans (by gcongr)
      _ = (C₁ * C_L) *
            (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * supNormOn g E.boundary) +
            C₁ * (E.d ^ (-(α : ℝ)) * supNormOn g E.boundary) +
            C₁ * holderSeminormOn α g E.boundary := by ring
      _ ≤ C *
            (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * supNormOn g E.boundary) +
            C * (E.d ^ (-(α : ℝ)) * supNormOn g E.boundary) +
            C * holderSeminormOn α g E.boundary := by gcongr
      _ = C * (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) + E.d ^ (-(α : ℝ))) *
            supNormOn g E.boundary + C * holderSeminormOn α g E.boundary := by ring
  · calc supNormOn (iteratedFDeriv ℝ 2 u) _
        ≤ C₁ * (E.d ^ (-5 : ℝ) * E.r₀ * (C_L * E.geomConstantB * supNormOn g E.boundary) +
            E.d ^ (-1 : ℝ) * supNormOn g E.boundary) +
            C₁ * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
            C₁ * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C₁ * E.r₀ ^ (α : ℝ) * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary :=
          hb3.trans (by gcongr)
      _ = (C₁ * C_L) * (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ * supNormOn g E.boundary) +
            C₁ * (E.d ^ (-1 : ℝ) * supNormOn g E.boundary) +
            C₁ * (E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary) +
            C₁ * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C₁ * (E.r₀ ^ (α : ℝ) *
              holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary) := by ring
      _ ≤ C * (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ * supNormOn g E.boundary) +
            C * (E.d ^ (-1 : ℝ) * supNormOn g E.boundary) +
            C * (E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary) +
            C * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C * (E.r₀ ^ (α : ℝ) *
              holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary) := by gcongr
      _ = C * (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ + E.d ^ (-1 : ℝ)) * supNormOn g E.boundary +
            C * E.d ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
            C * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C * E.r₀ ^ (α : ℝ) *
              holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by ring
  · calc c2HolderSeminormOn α u _
        ≤ C₁ * (E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) *
              (C_L * E.geomConstantB * supNormOn g E.boundary) +
            E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary) +
            C₁ * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
            C₁ * E.d ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C₁ * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary :=
          (hb4 k).trans (by gcongr)
      _ = (C₁ * C_L) *
            (E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * supNormOn g E.boundary) +
            C₁ * (E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary) +
            C₁ * (E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary) +
            C₁ * (E.d ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary) +
            C₁ * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by ring
      _ ≤ C *
            (E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * supNormOn g E.boundary) +
            C * (E.d ^ (-1 - (α : ℝ)) * supNormOn g E.boundary) +
            C * (E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary) +
            C * (E.d ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary) +
            C * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by gcongr
      _ = C * (E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) + E.d ^ (-1 - (α : ℝ))) *
            supNormOn g E.boundary +
            C * E.d ^ (-1 : ℝ) * holderSeminormOn α g E.boundary +
            C * E.d ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by ring

/-- `L¹(E)`-form of Proposition 5.12 (`prop17`) on the outer boundary collar. -/
theorem holed_outer_collar_c2_l1 {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : HoledDomain) {g u : R2 → ℝ},
      E.IsBoundaryC1Holder α g → IsNeumannSolution E g u →
      let C_out := annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀
      let g' := E.boundaryTangentialDeriv g
      let I_u := ∫ x in E.domain, ‖u x‖
      MemHolder α (C_out.domRestrict (fderiv ℝ u)) ∧
      MemHolder α (C_out.domRestrict (iteratedFDeriv ℝ 2 u)) ∧
      supNormOn (fderiv ℝ u) C_out ≤
        C * (supNormOn g E.boundary + E.d ^ (-4 : ℝ) * E.r₀ * I_u) +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary ∧
      c1HolderSeminormOn α u C_out ≤
        C * (E.r₀ ^ (-(α : ℝ)) * supNormOn g E.boundary +
          E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u) +
          C * holderSeminormOn α g E.boundary ∧
      supNormOn (iteratedFDeriv ℝ 2 u) C_out ≤
        C * (E.r₀⁻¹ * supNormOn g E.boundary + E.d ^ (-5 : ℝ) * E.r₀ * I_u) +
          C * E.r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
          C * supNormOn g' E.boundary +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary ∧
      c2HolderSeminormOn α u C_out ≤
        C * (E.r₀ ^ (-1 - (α : ℝ)) * supNormOn g E.boundary +
          E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * I_u) +
          C * E.r₀⁻¹ * holderSeminormOn α g E.boundary +
          C * E.r₀ ^ (-(α : ℝ)) * supNormOn g' E.boundary +
          C * holderSeminormOn α g' E.boundary := by
  obtain ⟨C₀, hC₀, hcen⟩ := centered_outer_collar_c2_l1 hα0 hα1
  refine ⟨C₀, hC₀, fun E {g u} hg hu ↦ ?_⟩
  dsimp only
  obtain ⟨hu_harm, hu_c2, _, hu_bc_out, _, _⟩ := (isNeumannSolution_iff E g u).mp hu
  obtain ⟨_, hm_g_bd, hbdd_g_bd, hm_g'_bd, hbdd_g'_bd⟩ := boundary_c1Holder_props hα0 hα1 hg
  have hu_c1 : ContDiffOn ℝ 1 u (closure E.domain) := hu_c2.of_le (by norm_num)
  have hu_int_norm : IntegrableOn (fun x ↦ ‖u x‖) E.domain :=
    (hu_c2.continuousOn.norm.integrableOn_compact
      (isCompact_closure_holedDomain E)).mono_set subset_closure
  let z := E.z₀; let r₀ := E.r₀; let d := E.d
  have hd : 0 < d := E.hd_pos
  have hdr₀ : 2 * d ≤ r₀ := E.hr₀_ge
  have hr₀ : 0 < r₀ := E.r₀_pos
  have hcol_sub : annulusSet z (r₀ - d) r₀ ⊆ E.domain := holedDomain_outer_collar_subset E
  have hsub3 : annulusSet z (r₀ - d / 3) r₀ ⊆ E.domain := fun x hx ↦
    hcol_sub (mem_annulusSet_iff.mpr
      ⟨by linarith [(mem_annulusSet_iff.mp hx).1], (mem_annulusSet_iff.mp hx).2⟩)
  let v : R2 → ℝ := fun w ↦ u (z + w)
  let g₀ : R2 → ℝ := fun w ↦ g (z + w)
  have hg₀ : IsCircleC1Holder α 0 r₀ g₀ :=
    isCircleC1Holder_translate ((E.isBoundaryC1Holder_iff α g).mp hg |>.1)
  have hv_harm : HarmonicOnNhd v (annulusSet 0 (r₀ - d) r₀) := by
    rw [← annulusSet_preimage_add z (r₀ - d) r₀]
    exact harmonicOnNhd_translate z (isOpen_annulusSet z (r₀ - d) r₀) (hu_harm.mono hcol_sub)
  have hv_c1 : ContDiffOn ℝ 1 v (closure (annulusSet 0 (r₀ - d) r₀)) := by
    have hsub0 : annulusSet 0 (r₀ - d) r₀ ⊆ (fun w ↦ z + w) ⁻¹' closure E.domain := fun q hq ↦
      subset_closure (hcol_sub ((add_mem_annulusSet_iff z q (r₀ - d) r₀).mpr hq))
    have hmaps : MapsTo (fun w ↦ z + w) (closure (annulusSet 0 (r₀ - d) r₀)) (closure E.domain) :=
      fun w hw ↦ closure_minimal hsub0 (isClosed_closure.preimage (by fun_prop)) hw
    exact hu_c1.comp (contDiff_const.add contDiff_id).contDiffOn hmaps
  have hv_bc : ∀ y ∈ Metric.sphere (0 : R2) r₀,
      fderivWithin ℝ v (closure (annulusSet 0 (r₀ - d) r₀)) y (r₀⁻¹ • y) = g₀ y := fun y hy ↦ by
    have hy_cl : y ∈ closure (annulusSet 0 (r₀ - d) r₀) := by
      rw [closure_annulusSet_eq (by linarith) (by linarith)]
      simp [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
        mem_sphere_zero_iff_norm.mp hy, hd.le]
    have hcol_eq : annulusSet z (r₀ - d) (r₀ - d + d) = annulusSet z (r₀ - d) r₀ := by
      rw [sub_add_cancel]
    have hy_cl' : y ∈ closure (annulusSet 0 (r₀ - d) (r₀ - d + d)) := by
      rwa [sub_add_cancel]
    have htr := fderivWithin_collar_translate (R := r₀ - d) (d := d) (by linarith) hd
      (hcol_eq.symm ▸ hcol_sub) hu_c1 hy_cl'
    rw [sub_add_cancel] at htr
    rw [htr]
    have hzy_sp : z + y ∈ Metric.sphere z r₀ := (add_mem_sphere_iff z y r₀).mpr hy
    have hbc := hu_bc_out (z + y) hzy_sp
    rwa [add_sub_cancel_left] at hbc
  obtain ⟨hm1, hm2, hb1, hb2, hb3, hb4⟩ := hcen hd hdr₀ hg₀ hv_harm hv_c1 hv_bc
  obtain ⟨hm1_u, hm2_u, heq1, heq2, heq3, heq4⟩ :=
    c2_norms_translate_back z hsub3 hu_harm hm1 hm2
  have hI_le : (∫ w in annulusSet (0 : R2) (r₀ - d) r₀, ‖v w‖) ≤ ∫ x in E.domain, ‖u x‖ := by
    rw [← annulusSet_preimage_add z (r₀ - d) r₀,
      setIntegral_preimage_add_left z (isOpen_annulusSet z (r₀ - d) r₀).measurableSet
        (fun x ↦ ‖u x‖)]
    exact setIntegral_mono_set hu_int_norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      hcol_sub.eventuallySubset
  have hS0_sub : Metric.sphere z r₀ ⊆ E.boundary := fun y hy ↦ by
    rw [E.boundary_def]; exact Or.inl hy
  have hS0_ne : (Metric.sphere z r₀).Nonempty := sphere_nonempty_of_nonneg _ hr₀.le
  obtain ⟨hm_g_S0, hhol_g_S0⟩ := holderSeminormOn_mono hS0_sub hm_g_bd
  obtain ⟨hm_g'_S0, hhol_g'_S0⟩ := holderSeminormOn_mono hS0_sub hm_g'_bd
  have hsup_g : supNormOn g₀ (Metric.sphere 0 r₀) ≤ supNormOn g E.boundary := by
    rw [← sphere_preimage_add z r₀, supNormOn_translate]
    exact supNormOn_mono hS0_ne hS0_sub hbdd_g_bd
  have hhol_g : holderSeminormOn α g₀ (Metric.sphere 0 r₀) ≤ holderSeminormOn α g E.boundary := by
    rw [← sphere_preimage_add z r₀, holderSeminormOn_translate z hm_g_S0]
    exact hhol_g_S0
  have hsup_dg : supNormOn (circleArcDeriv 0 r₀ g₀) (Metric.sphere 0 r₀) ≤
      supNormOn (E.boundaryTangentialDeriv g) E.boundary := by
    have himg : (fun y ↦ ‖circleArcDeriv 0 r₀ g₀ y‖) '' Metric.sphere 0 r₀ =
        (fun y ↦ ‖E.boundaryTangentialDeriv g (z + y)‖) ''
          ((fun y ↦ z + y) ⁻¹' Metric.sphere z r₀) := by
      rw [sphere_preimage_add]
      refine image_congr fun y hy ↦ congrArg norm ?_
      have hzy : z + y ∈ Metric.sphere z r₀ := (add_mem_sphere_iff z y r₀).mpr hy
      rw [circleArcDeriv_translate, boundaryTangentialDeriv_eq_outer E g hzy]
    rw [supNormOn_def, himg, ← supNormOn_def, supNormOn_translate]
    exact supNormOn_mono hS0_ne hS0_sub hbdd_g'_bd
  have hhol_dg : holderSeminormOn α (circleArcDeriv 0 r₀ g₀) (Metric.sphere 0 r₀) ≤
      holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by
    obtain ⟨hm_sh, _⟩ := holderSeminormOn_translate_le z hm_g'_S0
    obtain ⟨_, heq_sh⟩ := holderSeminormOn_congr_set (f₂ := circleArcDeriv 0 r₀ g₀)
      (sphere_preimage_add z r₀)
      (fun y hy ↦ by
        rw [circleArcDeriv_translate, boundaryTangentialDeriv_eq_outer E g hy]) hm_sh
    rw [← heq_sh, holderSeminormOn_translate z hm_g'_S0]
    exact hhol_g'_S0
  refine ⟨hm1_u, hm2_u, ?_, ?_, ?_, ?_⟩
  · rw [heq1]
    refine hb1.trans ?_
    have ht1 : r₀ * d ^ (-4 : ℝ) * (∫ w in annulusSet (0 : R2) (r₀ - d) r₀, ‖v w‖) ≤
        d ^ (-4 : ℝ) * r₀ * ∫ x in E.domain, ‖u x‖ :=
      (mul_le_mul_of_nonneg_left hI_le (by positivity)).trans_eq (by ring)
    have ht2 : r₀ ^ (α : ℝ) * holderSeminormOn α g₀ (Metric.sphere 0 r₀) ≤
        r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary :=
      mul_le_mul_of_nonneg_left hhol_g (by positivity)
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hsup_g ht1) ht2) hC₀.le).trans_eq
      (by ring)
  · rw [heq2]
    refine hb2.trans ?_
    have ht1 : r₀ ^ (-(α : ℝ)) * supNormOn g₀ (Metric.sphere 0 r₀) ≤
        r₀ ^ (-(α : ℝ)) * supNormOn g E.boundary :=
      mul_le_mul_of_nonneg_left hsup_g (by positivity)
    have ht2 : r₀ ^ (2 - (α : ℝ)) * d ^ (-5 : ℝ) *
          (∫ w in annulusSet (0 : R2) (r₀ - d) r₀, ‖v w‖) ≤
        d ^ (-5 : ℝ) * r₀ ^ (2 - (α : ℝ)) * ∫ x in E.domain, ‖u x‖ :=
      (mul_le_mul_of_nonneg_left hI_le (by positivity)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) hhol_g) hC₀.le).trans_eq
      (by ring)
  · rw [heq3]
    refine hb3.trans ?_
    have ht1 : r₀⁻¹ * supNormOn g₀ (Metric.sphere 0 r₀) ≤ r₀⁻¹ * supNormOn g E.boundary :=
      mul_le_mul_of_nonneg_left hsup_g (by positivity)
    have ht2 : r₀ * d ^ (-5 : ℝ) * (∫ w in annulusSet (0 : R2) (r₀ - d) r₀, ‖v w‖) ≤
        d ^ (-5 : ℝ) * r₀ * ∫ x in E.domain, ‖u x‖ :=
      (mul_le_mul_of_nonneg_left hI_le (by positivity)).trans_eq (by ring)
    have ht3 : r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g₀ (Metric.sphere 0 r₀) ≤
        r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary :=
      mul_le_mul_of_nonneg_left hhol_g (by positivity)
    have ht5 : r₀ ^ (α : ℝ) * holderSeminormOn α (circleArcDeriv 0 r₀ g₀) (Metric.sphere 0 r₀) ≤
        r₀ ^ (α : ℝ) * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary :=
      mul_le_mul_of_nonneg_left hhol_dg (by positivity)
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) hsup_dg) ht5)
      hC₀.le).trans_eq (by ring)
  · rw [heq4]
    refine hb4.trans ?_
    have ht1 : r₀ ^ (-1 - (α : ℝ)) * supNormOn g₀ (Metric.sphere 0 r₀) ≤
        r₀ ^ (-1 - (α : ℝ)) * supNormOn g E.boundary :=
      mul_le_mul_of_nonneg_left hsup_g (by positivity)
    have ht2 : r₀ ^ (2 - (α : ℝ)) * d ^ (-6 : ℝ) *
          (∫ w in annulusSet (0 : R2) (r₀ - d) r₀, ‖v w‖) ≤
        d ^ (-6 : ℝ) * r₀ ^ (2 - (α : ℝ)) * ∫ x in E.domain, ‖u x‖ :=
      (mul_le_mul_of_nonneg_left hI_le (by positivity)).trans_eq (by ring)
    have ht3 : r₀⁻¹ * holderSeminormOn α g₀ (Metric.sphere 0 r₀) ≤
        r₀⁻¹ * holderSeminormOn α g E.boundary :=
      mul_le_mul_of_nonneg_left hhol_g (by positivity)
    have ht4 : r₀ ^ (-(α : ℝ)) * supNormOn (circleArcDeriv 0 r₀ g₀) (Metric.sphere 0 r₀) ≤
        r₀ ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary :=
      mul_le_mul_of_nonneg_left hsup_dg (by positivity)
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) hhol_dg)
      hC₀.le).trans_eq (by ring)

/-- **Proposition 5.12 (`prop17`, lines 1088–1095 of `holder1906.tex`)**: `C^{2,α}` regularity
near the exterior boundary `B(z₀, r₀) \ \overline{B(z₀, r₀ - d/3)}`. -/
theorem neumann_outer_collar_regularity {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : HoledDomain) {g u : R2 → ℝ},
      E.IsBoundaryC1Holder α g → IsNeumannSolution E g u →
      let C_out := annulusSet E.z₀ (E.r₀ - E.d / 3) E.r₀
      let g' := E.boundaryTangentialDeriv g
      supNormOn (fderiv ℝ u) C_out ≤
        C * (1 + E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀) * supNormOn g E.boundary +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary ∧
      c1HolderSeminormOn α u C_out ≤
        C * (E.r₀ ^ (-(α : ℝ)) + E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ))) *
          supNormOn g E.boundary + C * holderSeminormOn α g E.boundary ∧
      supNormOn (iteratedFDeriv ℝ 2 u) C_out ≤
        C * (E.r₀⁻¹ + E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀) * supNormOn g E.boundary +
          C * E.r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
          C * supNormOn g' E.boundary +
          C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g' E.boundary ∧
      c2HolderSeminormOn α u C_out ≤
        C * (E.r₀ ^ (-1 - (α : ℝ)) + E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ))) *
          supNormOn g E.boundary +
          C * E.r₀⁻¹ * holderSeminormOn α g E.boundary +
          C * E.r₀ ^ (-(α : ℝ)) * supNormOn g' E.boundary +
          C * holderSeminormOn α g' E.boundary := by
  obtain ⟨C₁, hC₁, hout⟩ := holed_outer_collar_c2_l1 hα0 hα1
  obtain ⟨C_L, hC_L, hl1⟩ := neumann_holed_l1_bound
  let C : ℝ := C₁ * max C_L 1
  have hC1_le : C₁ ≤ C := le_mul_of_one_le_right hC₁.le (le_max_right _ _)
  have hCL_le : C₁ * C_L ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) hC₁.le
  refine ⟨C, by positivity, fun E {g u} hg hu ↦ ?_⟩
  dsimp only
  obtain ⟨hg_cont, _, _, _, _⟩ := boundary_c1Holder_props hα0 hα1 hg
  have hI_le := hl1 E hg_cont hu
  obtain ⟨_, _, hb1, hb2, hb3, hb4⟩ := hout E hg hu
  have hbd_ne : E.boundary.Nonempty := by
    obtain ⟨y, hy⟩ := sphere_nonempty_of_nonneg _ E.r₀_pos.le
    exact ⟨y, by rw [E.boundary_def]; exact Or.inl hy⟩
  have hsg_nn : 0 ≤ supNormOn g E.boundary := supNormOn_nonneg hbd_ne
  have hhg_nn : 0 ≤ holderSeminormOn α g E.boundary := holderSeminormOn_nonneg _ _ _
  have hsdg_nn : 0 ≤ supNormOn (E.boundaryTangentialDeriv g) E.boundary := supNormOn_nonneg hbd_ne
  have hhdg_nn : 0 ≤ holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary :=
    holderSeminormOn_nonneg _ _ _
  have hB_nn : 0 ≤ E.geomConstantB := geomConstantB_nonneg E
  have hd : 0 < E.d := E.hd_pos
  have hr₀ : 0 < E.r₀ := E.r₀_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc supNormOn (fderiv ℝ u) _
        ≤ C₁ * (supNormOn g E.boundary +
            E.d ^ (-4 : ℝ) * E.r₀ * (C_L * E.geomConstantB * supNormOn g E.boundary)) +
            C₁ * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary := hb1.trans (by gcongr)
      _ = C₁ * supNormOn g E.boundary +
            (C₁ * C_L) * (E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀ * supNormOn g E.boundary) +
            C₁ * (E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary) := by ring
      _ ≤ C * supNormOn g E.boundary +
            C * (E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀ * supNormOn g E.boundary) +
            C * (E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary) := by gcongr
      _ = C * (1 + E.geomConstantB * E.d ^ (-4 : ℝ) * E.r₀) * supNormOn g E.boundary +
            C * E.r₀ ^ (α : ℝ) * holderSeminormOn α g E.boundary := by ring
  · calc c1HolderSeminormOn α u _
        ≤ C₁ * (E.r₀ ^ (-(α : ℝ)) * supNormOn g E.boundary +
            E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) *
              (C_L * E.geomConstantB * supNormOn g E.boundary)) +
            C₁ * holderSeminormOn α g E.boundary := hb2.trans (by gcongr)
      _ = C₁ * (E.r₀ ^ (-(α : ℝ)) * supNormOn g E.boundary) +
            (C₁ * C_L) *
              (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * supNormOn g E.boundary) +
            C₁ * holderSeminormOn α g E.boundary := by ring
      _ ≤ C * (E.r₀ ^ (-(α : ℝ)) * supNormOn g E.boundary) +
            C *
              (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * supNormOn g E.boundary) +
            C * holderSeminormOn α g E.boundary := by gcongr
      _ = C * (E.r₀ ^ (-(α : ℝ)) + E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ ^ (2 - (α : ℝ))) *
            supNormOn g E.boundary + C * holderSeminormOn α g E.boundary := by ring
  · calc supNormOn (iteratedFDeriv ℝ 2 u) _
        ≤ C₁ * (E.r₀⁻¹ * supNormOn g E.boundary +
            E.d ^ (-5 : ℝ) * E.r₀ * (C_L * E.geomConstantB * supNormOn g E.boundary)) +
            C₁ * E.r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
            C₁ * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C₁ * E.r₀ ^ (α : ℝ) * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary :=
          hb3.trans (by gcongr)
      _ = C₁ * (E.r₀⁻¹ * supNormOn g E.boundary) +
            (C₁ * C_L) * (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ * supNormOn g E.boundary) +
            C₁ * (E.r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary) +
            C₁ * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C₁ * (E.r₀ ^ (α : ℝ) *
              holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary) := by ring
      _ ≤ C * (E.r₀⁻¹ * supNormOn g E.boundary) +
            C * (E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀ * supNormOn g E.boundary) +
            C * (E.r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary) +
            C * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C * (E.r₀ ^ (α : ℝ) *
              holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary) := by gcongr
      _ = C * (E.r₀⁻¹ + E.geomConstantB * E.d ^ (-5 : ℝ) * E.r₀) * supNormOn g E.boundary +
            C * E.r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g E.boundary +
            C * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C * E.r₀ ^ (α : ℝ) *
              holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by ring
  · calc c2HolderSeminormOn α u _
        ≤ C₁ * (E.r₀ ^ (-1 - (α : ℝ)) * supNormOn g E.boundary +
            E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) *
              (C_L * E.geomConstantB * supNormOn g E.boundary)) +
            C₁ * E.r₀⁻¹ * holderSeminormOn α g E.boundary +
            C₁ * E.r₀ ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C₁ * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary :=
          hb4.trans (by gcongr)
      _ = C₁ * (E.r₀ ^ (-1 - (α : ℝ)) * supNormOn g E.boundary) +
            (C₁ * C_L) *
              (E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * supNormOn g E.boundary) +
            C₁ * (E.r₀⁻¹ * holderSeminormOn α g E.boundary) +
            C₁ * (E.r₀ ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary) +
            C₁ * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by ring
      _ ≤ C * (E.r₀ ^ (-1 - (α : ℝ)) * supNormOn g E.boundary) +
            C *
              (E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ)) * supNormOn g E.boundary) +
            C * (E.r₀⁻¹ * holderSeminormOn α g E.boundary) +
            C * (E.r₀ ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary) +
            C * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by gcongr
      _ = C * (E.r₀ ^ (-1 - (α : ℝ)) + E.geomConstantB * E.d ^ (-6 : ℝ) * E.r₀ ^ (2 - (α : ℝ))) *
            supNormOn g E.boundary +
            C * E.r₀⁻¹ * holderSeminormOn α g E.boundary +
            C * E.r₀ ^ (-(α : ℝ)) * supNormOn (E.boundaryTangentialDeriv g) E.boundary +
            C * holderSeminormOn α (E.boundaryTangentialDeriv g) E.boundary := by ring


end Papers.arxiv_1906_09110

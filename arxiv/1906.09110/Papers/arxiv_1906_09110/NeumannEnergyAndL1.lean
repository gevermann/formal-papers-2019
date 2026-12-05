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
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Green's Energy Identity and Uniform `L¹` Bound on Holed Domains (Proposition 5.7)

This module formalizes Green's energy identity and Proposition 5.7 (`prop12`, lines
1004–1019 of `holder1906.tex`) of Cañulef-Aguilar and Henao (`arXiv:1906.09110`), proving that
there exists a universal constant `C > 0` such that for every circularly perforated domain
`E : HoledDomain`, every continuous boundary datum `g` on `∂E`, and every zero-mean classical
Neumann solution `u` on `E`, `∫_E ‖u‖ ≤ C * B(E) * ‖g‖_{∞(∂E)}`.

## Main declarations

* `Papers.arxiv_1906_09110.neumann_energy_identity`: Green's energy identity equating
  `∫_E ‖Du‖²` to the net boundary flux of `u g` on `∂E`.
* `Papers.arxiv_1906_09110.neumann_holed_l1_bound`: Proposition 5.7 (`prop12`), universal
  `L¹(E)` bound in terms of `E.geomConstantB` and `supNormOn g E.boundary`.

## Source correspondence

* Section 5.3, Proposition 5.7 (`prop12`, lines 1004–1019 of `holder1906.tex`)
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex InnerProductSpace MeasureTheory Metric Real Set
open scoped NNReal RealInnerProductSpace Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)

private def planeE0 : R2 := !₂[(1 : ℝ), 0]
private def planeE1 : R2 := !₂[0, (1 : ℝ)]

private abbrev gradDot (u v : R2 → ℝ) (x : R2) : ℝ :=
  fderiv ℝ u x planeE0 * fderiv ℝ v x planeE0 + fderiv ℝ u x planeE1 * fderiv ℝ v x planeE1

/-! ### Smooth Cutoff Divergence and Boundary Flux Approximation -/

private theorem hasDerivAt_smoothTransition (t : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
  ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) t).hasDerivAt

private theorem continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)

private theorem smoothTransition_deriv_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

private theorem deriv_smoothTransition_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hlt : ∀ s < (0 : ℝ), deriv Real.smoothTransition s = 0 := fun s hs ↦ by
    have heq : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Iio_mem_nhds hs) fun y hy ↦
        Real.smoothTransition.zero_of_nonpos hy.le
    rw [heq.deriv_eq]; simp
  rcases lt_or_eq_of_le ht with h | rfl
  · exact hlt t h
  · exact tendsto_nhds_unique continuous_deriv_smoothTransition.continuousAt.continuousWithinAt
      ((tendsto_const_nhds (x := (0 : ℝ))).congr'
        (Filter.mem_of_superset (self_mem_nhdsWithin (s := Iio (0 : ℝ))) fun s hs ↦
          (hlt s hs).symm))

private theorem deriv_smoothTransition_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hgt : ∀ s : ℝ, 1 < s → deriv Real.smoothTransition s = 0 := fun s hs ↦ by
    have heq : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (Ioi_mem_nhds hs) fun y hy ↦ Real.smoothTransition.one_of_one_le hy.le
    rw [heq.deriv_eq]; simp
  rcases lt_or_eq_of_le ht with h | rfl
  · exact hgt t h
  · exact tendsto_nhds_unique continuous_deriv_smoothTransition.continuousAt.continuousWithinAt
      ((tendsto_const_nhds (x := (0 : ℝ))).congr'
        (Filter.mem_of_superset (self_mem_nhdsWithin (s := Ioi (1 : ℝ))) fun s hs ↦
          (hgt s hs).symm))

private theorem norm_planeE0 : ‖planeE0‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [planeE0]

private theorem norm_planeE1 : ‖planeE1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [planeE1]

private theorem abs_clm_planeE0_le (L : R2 →L[ℝ] ℝ) : |L planeE0| ≤ ‖L‖ := by
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm L planeE0).trans (by rw [norm_planeE0, mul_one])

private theorem abs_clm_planeE1_le (L : R2 →L[ℝ] ℝ) : |L planeE1| ≤ ‖L‖ := by
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm L planeE1).trans (by rw [norm_planeE1, mul_one])

private theorem norm_clm_plane_sq (L : R2 →L[ℝ] ℝ) : ‖L‖ ^ 2 = L planeE0 ^ 2 + L planeE1 ^ 2 := by
  have hdecomp : ∀ y : R2, y = y 0 • planeE0 + y 1 • planeE1 := fun y ↦ by
    ext i; fin_cases i <;> simp [planeE0, planeE1]
  have hLe : ∀ y : R2, L y = y 0 * L planeE0 + y 1 * L planeE1 := fun y ↦ by
    conv_lhs => rw [hdecomp y]; simp [map_add, map_smul, smul_eq_mul]
  have hnorm_sq : ∀ y : R2, ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  let S := L planeE0 ^ 2 + L planeE1 ^ 2
  have hS : 0 ≤ S := add_nonneg (sq_nonneg _) (sq_nonneg _)
  apply le_antisymm
  · change ‖L‖ ^ 2 ≤ S
    rw [← Real.sq_sqrt hS,
      sq_le_sq₀ (a := ‖L‖) (b := Real.sqrt S) (norm_nonneg _) (Real.sqrt_nonneg _)]
    refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun y ↦ ?_
    rw [Real.norm_eq_abs, hLe y, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow,
      Real.sq_sqrt hS, hnorm_sq y]
    nlinarith [sq_nonneg (y 0 * L planeE1 - y 1 * L planeE0)]
  · change S ≤ ‖L‖ ^ 2
    let w := L planeE0 • planeE0 + L planeE1 • planeE1
    have hw : w 0 = L planeE0 ∧ w 1 = L planeE1 :=
      ⟨by simp [w, planeE0, planeE1], by simp [w, planeE0, planeE1]⟩
    have hLw : L w = S := by rw [hLe w, hw.1, hw.2]; dsimp only [S]; ring
    have hw_norm : ‖w‖ ^ 2 = S := by rw [hnorm_sq w, hw.1, hw.2]
    have h2 : S ^ 2 ≤ (‖L‖ * ‖w‖) ^ 2 := by
      rw [← hLw]
      exact pow_le_pow_left₀ (hLw ▸ hS) ((le_abs_self (L w)).trans
          ((Real.norm_eq_abs (L w)).symm.trans_le (ContinuousLinearMap.le_opNorm L w))) 2
    rw [mul_pow, hw_norm] at h2; rcases eq_or_lt_of_le hS with h0 | hpos
    · rw [← h0]; exact sq_nonneg _
    · exact le_of_mul_le_mul_right (by linarith) hpos

private theorem integral_div_eq_zero_of_compact_support {z₀ : R2} {r₀ : ℝ}
    (V : R2 → R2) (DV : R2 → R2 →L[ℝ] R2)
    (hsupp : ∀ x, x ∉ Metric.closedBall z₀ r₀ → V x = 0) (hdiff : ∀ x, HasFDerivAt V (DV x) x)
    (hcont : Continuous (fun x ↦ DV x planeE0 0 + DV x planeE1 1)) :
    ∫ x in Metric.closedBall z₀ r₀, (DV x planeE0 0 + DV x planeE1 1) = 0 := by
  classical
  let toPlaneCLM : (ℝ × ℝ) →L[ℝ] R2 := planeToComplex.symm.toContinuousLinearMap.comp
      Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have htoPlane : ∀ p : ℝ × ℝ, toPlaneCLM p = !₂[p.1, p.2] := fun p ↦ by
    apply planeToComplex.injective; apply Complex.ext <;> simp [toPlaneCLM, planeToComplex_apply]
  have hmp : MeasurePreserving toPlaneCLM volume volume :=
    planeToComplex.symm.measurePreserving.comp Complex.volume_preserving_equiv_real_prod.symm
  let R : ℝ := ‖z₀‖ + max r₀ 0 + 1; have hR_pos : 0 < R := by dsimp only [R]; positivity
  let p0 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let f : ℝ × ℝ → ℝ := fun p ↦ p0 (V (toPlaneCLM p))
  let g : ℝ × ℝ → ℝ := fun p ↦ p1 (V (toPlaneCLM p))
  let f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦ p0.comp ((DV (toPlaneCLM p)).comp toPlaneCLM)
  let g' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦ p1.comp ((DV (toPlaneCLM p)).comp toPlaneCLM)
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hdiff x).continuousAt
  have hdiv_eq : ∀ p : ℝ × ℝ, f' p (1, 0) + g' p (0, 1) =
      DV (toPlaneCLM p) planeE0 0 + DV (toPlaneCLM p) planeE1 1 := fun p ↦ by
    simp [f', g', p0, p1, htoPlane, planeE0, planeE1]
  have hbox : (∫ x in (-R)..R, ∫ y in (-R)..R,
      (DV (toPlaneCLM (x, y)) planeE0 0 + DV (toPlaneCLM (x, y)) planeE1 1)) = 0 := by
    have hdiv_int : IntegrableOn (fun p ↦ f' p (1, 0) + g' p (0, 1))
        (uIcc (-R) R ×ˢ uIcc (-R) R) volume := by
      rw [uIcc_of_le (by linarith : -R ≤ R)]
      exact ((hcont.comp toPlaneCLM.continuous).congr
        (fun p ↦ (hdiv_eq p).symm)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hdiv := integral2_divergence_prod_of_hasFDerivAt f g f' g' (-R) (-R) R R
      (fun _ _ ↦ (p0.continuous.comp (hV_cont.comp toPlaneCLM.continuous)).continuousWithinAt)
      (fun _ _ ↦ (p1.continuous.comp (hV_cont.comp toPlaneCLM.continuous)).continuousWithinAt)
      (fun p _ ↦ by
        simpa [f, f', Function.comp_def] using
          p0.hasFDerivAt.comp p ((hdiff (toPlaneCLM p)).comp p toPlaneCLM.hasFDerivAt))
      (fun p _ ↦ by
        simpa [g, g', Function.comp_def] using
          p1.hasFDerivAt.comp p ((hdiff (toPlaneCLM p)).comp p toPlaneCLM.hasFDerivAt)) hdiv_int
    simp_rw [hdiv_eq] at hdiv
    have hbdry_out : ∀ p : ℝ × ℝ, R ≤ |p.1| ∨ R ≤ |p.2| →
        toPlaneCLM p ∉ Metric.closedBall z₀ r₀ := by
      intro p hp hmem; rw [Metric.mem_closedBall, dist_eq_norm] at hmem
      have hp_norm : R ≤ ‖toPlaneCLM p‖ := by
        rw [← sq_le_sq₀ (a := R) (b := ‖toPlaneCLM p‖) hR_pos.le (norm_nonneg _),
          htoPlane, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.norm_eq_abs]
        rcases hp with h1 | h2
        · nlinarith [sq_nonneg p.2, abs_nonneg p.1]
        · nlinarith [sq_nonneg p.1, abs_nonneg p.2]
      have := norm_sub_norm_le (toPlaneCLM p) z₀
      dsimp only [R] at hp_norm; linarith [le_max_left r₀ 0]
    have hg_top : ∀ x, g (x, R) = 0 := fun x ↦ by
      dsimp only [g]; rw [hsupp _ (hbdry_out (x, R) (Or.inr (by simp [abs_of_pos hR_pos])))]; simp
    have hg_bot : ∀ x, g (x, -R) = 0 := fun x ↦ by
      dsimp only [g]; rw [hsupp _ (hbdry_out (x, -R) (Or.inr (by simp [abs_of_pos hR_pos])))]; simp
    have hf_right : ∀ y, f (R, y) = 0 := fun y ↦ by
      dsimp only [f]; rw [hsupp _ (hbdry_out (R, y) (Or.inl (by simp [abs_of_pos hR_pos])))]; simp
    have hf_left : ∀ y, f (-R, y) = 0 := fun y ↦ by
      dsimp only [f]; rw [hsupp _ (hbdry_out (-R, y) (Or.inl (by simp [abs_of_pos hR_pos])))]; simp
    simp_rw [hg_top, hg_bot, hf_right, hf_left, intervalIntegral.integral_zero] at hdiv; linarith
  let divV : R2 → ℝ := fun x ↦ DV x planeE0 0 + DV x planeE1 1
  have hdivV_zero : ∀ x, x ∉ Metric.closedBall z₀ r₀ → divV x = 0 := fun x hx ↦ by
    have heq : (0 : R2 → R2) =ᶠ[𝓝 x] V :=
      Filter.mem_of_superset (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx)
        fun y hy ↦ (hsupp y hy).symm
    have hDV0 : DV x = 0 :=
      (((hasFDerivAt_const (0 : R2) x).congr_of_eventuallyEq heq.symm).unique (hdiff x)).symm
    simp [divV, hDV0]
  let Q : Set (ℝ × ℝ) := Ioc (-R) R ×ˢ Ioc (-R) R
  have hbox_int : IntegrableOn (fun p ↦ divV (toPlaneCLM p)) Q (volume.prod volume) :=
    ((hcont.comp toPlaneCLM.continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self
        Ioc_subset_Icc_self)
  have hbox_prod : ∫ p in Q, divV (toPlaneCLM p) = 0 := by
    dsimp only [Q]; rw [← hbox, intervalIntegral.integral_of_le (by linarith)]
    change ∫ p in Ioc (-R) R ×ˢ Ioc (-R) R, divV (toPlaneCLM p) ∂(volume.prod volume) = _
    rw [setIntegral_prod (f := fun p ↦ divV (toPlaneCLM p)) hbox_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith)]
  have hball_sub : Metric.closedBall z₀ r₀ ⊆ toPlaneCLM '' Q := by
    intro x hx; rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hx_norm : ‖x‖ ≤ ‖z₀‖ + max r₀ 0 := by
      have := norm_sub_norm_le x z₀; linarith [le_max_left r₀ 0]
    have hcoord : ∀ i : Fin 2, |x i| ≤ ‖x‖ := fun i ↦ by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i
    refine ⟨(x 0, x 1), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · dsimp only [R]; linarith [(abs_le.mp (hcoord 0)).1]
    · dsimp only [R]; linarith [(abs_le.mp (hcoord 0)).2]
    · dsimp only [R]; linarith [(abs_le.mp (hcoord 1)).1]
    · dsimp only [R]; linarith [(abs_le.mp (hcoord 1)).2]
    · ext i; rw [htoPlane]; fin_cases i <;> simp
  have hemb : MeasurableEmbedding toPlaneCLM := (Complex.equivRealProdCLM.symm.toHomeomorph.trans
      planeToComplex.symm.toHomeomorph).measurableEmbedding
  have hinj : Function.Injective toPlaneCLM :=
    planeToComplex.symm.injective.comp Complex.equivRealProdCLM.symm.injective
  have himg_eq : ∫ x in toPlaneCLM '' Q, divV x = ∫ p in Q, divV (toPlaneCLM p) := by
    rw [← hmp.setIntegral_preimage_emb hemb divV (toPlaneCLM '' Q), preimage_image_eq _ hinj]
  have hball_eq : ∫ x in Metric.closedBall z₀ r₀, divV x = ∫ x in toPlaneCLM '' Q, divV x := by
    rw [← integral_indicator isClosed_closedBall.measurableSet,
      ← integral_indicator (hemb.measurableSet_image.mpr (measurableSet_Ioc.prod
        measurableSet_Ioc))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.closedBall z₀ r₀
    · rw [indicator_of_mem hx, indicator_of_mem (hball_sub hx)]
    · rw [indicator_of_notMem hx]; by_cases hxQ : x ∈ toPlaneCLM '' Q
      · rw [indicator_of_mem hxQ, hdivV_zero x hx]
      · rw [indicator_of_notMem hxQ]
  rw [hball_eq, himg_eq, hbox_prod]

private theorem intervalIntegrable_of_integral_eq_one {w : ℝ → ℝ} {a b : ℝ}
    (hw : (∫ r in a..b, w r) = 1) : IntervalIntegrable w volume a b := by
  by_contra hnot; have h0 := intervalIntegral.integral_undef hnot; rw [hw] at h0; norm_num at h0

private theorem tendsto_radial_mollifier {a b rStar : ℝ} (hab : a < b)
    (hrStar : rStar = a ∨ rStar = b) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a b))
    {w : ℕ → ℝ → ℝ} (hw_nonneg : ∀ m, ∀ r ∈ Icc a b, 0 ≤ w m r)
    (hw_int : ∀ m, (∫ r in a..b, w m r) = 1)
    (hw_supp : ∀ ε > 0, ∀ᶠ m in Filter.atTop, ∀ r ∈ Icc a b, ε ≤ |r - rStar| → w m r = 0) :
    Filter.Tendsto (fun m ↦ ∫ r in a..b, w m r * F r) Filter.atTop (𝓝 (F rStar)) := by
  classical
  rw [Metric.tendsto_nhds]; intro η hη
  have hrStar_mem : rStar ∈ Icc a b := by
    rcases hrStar with rfl | rfl
    · exact left_mem_Icc.mpr hab.le
    · exact right_mem_Icc.mpr hab.le
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) (η / 2) (half_pos hη)
  filter_upwards [hw_supp (δ / 2) (half_pos hδ_pos)] with m hm
  have hint_w := intervalIntegrable_of_integral_eq_one (hw_int m)
  have hint_wF : IntervalIntegrable (fun r ↦ w m r * F r) volume a b :=
    (hint_w.continuousOn_mul (by rwa [uIcc_of_le hab.le])).congr fun _ _ ↦ mul_comm _ _
  have hdiff_eq : (∫ r in a..b, w m r * F r) - F rStar = ∫ r in a..b, w m r * (F r - F rStar) := by
    have h1 : (∫ r in a..b, w m r * F r) - F rStar =
        (∫ r in a..b, w m r * F r) - ∫ r in a..b, w m r * F rStar := by
      rw [intervalIntegral.integral_mul_const, hw_int m, one_mul]
    rw [h1, ← intervalIntegral.integral_sub hint_wF (hint_w.mul_const _)]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [Real.dist_eq, hdiff_eq]
  have habs_le : |∫ r in a..b, w m r * (F r - F rStar)| ≤ ∫ r in a..b, w m r * (η / 2) := by
    calc |∫ r in a..b, w m r * (F r - F rStar)|
        ≤ ∫ r in a..b, |w m r * (F r - F rStar)| :=
          intervalIntegral.abs_integral_le_integral_abs hab.le
      _ ≤ ∫ r in a..b, w m r * (η / 2) := by
          refine intervalIntegral.integral_mono_on hab.le
            ((hint_wF.sub (hint_w.mul_const (F rStar))).congr fun r _ ↦ by ring).abs
            (hint_w.mul_const _) fun r hr ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw_nonneg m r hr)]
          by_cases hclose : |r - rStar| < δ / 2
          · refine mul_le_mul_of_nonneg_left (le_of_lt (hδ r hr rStar hrStar_mem ?_))
              (hw_nonneg m r hr)
            rw [Real.dist_eq]; linarith
          · push Not at hclose; rw [hm r hr hclose]; simp
  rw [intervalIntegral.integral_mul_const, hw_int m, one_mul] at habs_le; linarith

private theorem contDiffAt_dist_sub {x z : R2} (hne : x ≠ z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ dist y z) x := by
  have hpos : 0 < (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : x 0 = z 0 := by nlinarith
    have h1 : x 1 = z 1 := by nlinarith
    apply hne; ext i; fin_cases i <;> simp [h0, h1]
  let p0 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 ↦ (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2) :=
    ((p0.contDiff.sub contDiff_const).pow 2).add ((p1.contDiff.sub contDiff_const).pow 2)
  have heq : (fun y : R2 ↦ Real.sqrt ((y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2)) =
      (fun y ↦ dist y z) := by
    ext y; rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (y - z)),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
  rw [← heq]; exact hsq.contDiffAt.sqrt hpos.ne'

private theorem differentiableAt_dist_sub {x z : R2} (hne : x ≠ z) :
    DifferentiableAt ℝ (fun y ↦ dist y z) x :=
  (contDiffAt_dist_sub hne).differentiableAt (by simp)

private theorem polarPt_eq_add_smul (z : R2) (r θ : ℝ) :
    polarPt z r θ = z + r • polarUnit θ := by
  have hd : ∀ s : ℝ,
      HasDerivAt (fun t ↦ polarPt z t θ - (z + t • polarUnit θ)) 0 s := fun s ↦
    (((hasDerivAt_polarPt_radius z θ s).sub
      (((hasDerivAt_id s).smul_const (polarUnit θ)).const_add z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [one_smul, sub_self])
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) r 0
  have h0 : polarPt z 0 θ = z := dist_eq_zero.mp (dist_polarPt z le_rfl θ)
  rw [h0, zero_smul, add_zero, sub_self, sub_eq_zero] at hconst
  exact hconst

private theorem continuous_polarUnit' : Continuous polarUnit := by
  have heq : polarUnit = fun θ : ℝ ↦ polarPt 0 1 θ :=
    funext fun θ ↦ by rw [polarPt_eq_add_smul, zero_add, one_smul]
  rw [heq]; exact (continuous_polarPt 0).comp (continuous_const.prodMk continuous_id)

private theorem hasFDerivAt_dist_polarPt {z : R2} {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    HasFDerivAt (fun y ↦ dist y z) (toDual ℝ R2 (polarUnit θ)) (polarPt z r θ) := by
  let x := polarPt z r θ
  have hne : x ≠ z := fun h ↦ by
    have := dist_polarPt z hr.le θ; dsimp only [x] at h; rw [h, dist_self] at this; linarith
  have hdist_diff := differentiableAt_dist_sub hne
  have hsq1 : HasFDerivAt (fun y ↦ dist y z ^ 2) ((2 * r) • fderiv ℝ (fun y ↦ dist y z) x) x := by
    convert (hdist_diff.hasFDerivAt).pow 2 using 1; rw [dist_polarPt z hr.le]; norm_num
  have hsq2 : HasFDerivAt (fun y ↦ dist y z ^ 2) ((2 : ℝ) • toDual ℝ R2 (x - z)) x := by
    have h := ((hasFDerivAt_id x).sub_const z).inner ℝ ((hasFDerivAt_id x).sub_const z)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    · ext v
      simp [fderivInnerCLM, toDual_apply_apply, inner_sub_left, inner_sub_right, real_inner_comm]
      ring
    · dsimp only [id_eq]; rw [dist_eq_norm, real_inner_self_eq_norm_sq]
  have hmatch : (2 : ℝ) • toDual ℝ R2 (x - z) = (2 * r) • toDual ℝ R2 (polarUnit θ) := by
    dsimp only [x]; rw [polarPt_eq_add_smul, add_sub_cancel_left, map_smul, smul_smul]
  rw [hmatch] at hsq2
  have hfd_eq : fderiv ℝ (fun y ↦ dist y z) x = toDual ℝ R2 (polarUnit θ) :=
    smul_right_injective _ (by positivity : (2 * r : ℝ) ≠ 0) (hsq1.unique hsq2)
  rw [← hfd_eq]; exact hdist_diff.hasFDerivAt

private theorem radial_clm_grad_pairing {z : R2} {r : ℝ} (hr : 0 < r) (θ : ℝ)
    {h : ℝ → ℝ} {h' : ℝ} (hh : HasDerivAt h h' r) (L : R2 →L[ℝ] ℝ) :
    L planeE0 * fderiv ℝ (fun y ↦ h (dist y z)) (polarPt z r θ) planeE0 +
      L planeE1 * fderiv ℝ (fun y ↦ h (dist y z)) (polarPt z r θ) planeE1 =
    h' * L (polarUnit θ) := by
  have hh_at : HasDerivAt h h' (dist (polarPt z r θ) z) := by rwa [dist_polarPt z hr.le]
  have hfd : fderiv ℝ (fun y ↦ h (dist y z)) (polarPt z r θ) = h' • toDual ℝ R2 (polarUnit θ) :=
    (hh_at.comp_hasFDerivAt (polarPt z r θ) (hasFDerivAt_dist_polarPt hr θ)).fderiv
  have hdecomp : polarUnit θ = (polarUnit θ 0) • planeE0 + (polarUnit θ 1) • planeE1 := by
    ext i; fin_cases i <;> simp [planeE0, planeE1]
  have hL : L (polarUnit θ) = polarUnit θ 0 * L planeE0 + polarUnit θ 1 * L planeE1 := by
    conv_lhs => rw [hdecomp]; simp [map_add, map_smul, smul_eq_mul]
  rw [hfd, hL]
  simp only [smul_apply, toDual_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
    planeE0, planeE1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

private def outerCut (E : HoledDomain) (ε : ℝ) (x : R2) : ℝ :=
  Real.smoothTransition ((E.r₀ - dist x E.z₀) / ε)

private def innerCut (E : HoledDomain) (ε : ℝ) (k : Fin E.n) (x : R2) : ℝ :=
  Real.smoothTransition ((dist x (E.z k) - E.r k) / ε)

private def cutoffFn (E : HoledDomain) (ε : ℝ) (x : R2) : ℝ :=
  outerCut E ε x * ∏ k : Fin E.n, innerCut E ε k x

private theorem hasFDerivAt_smoothTransition_outer {x z : R2} (hne : x ≠ z) {r ε : ℝ}
    (hderiv0 : deriv Real.smoothTransition ((r - dist x z) / ε) = 0) :
    HasFDerivAt (fun y ↦ Real.smoothTransition ((r - dist y z) / ε)) (0 : R2 →L[ℝ] ℝ) x := by
  have hlin : HasFDerivAt (fun y ↦ (r - dist y z) / ε)
      (ε⁻¹ • ((0 : R2 →L[ℝ] ℝ) - fderiv ℝ (fun y ↦ dist y z) x)) x := by
    convert ((hasFDerivAt_const r x).sub (differentiableAt_dist_sub hne).hasFDerivAt).const_smul ε⁻¹
      using 1
    funext y; simp [div_eq_mul_inv, mul_comm]
  have hc := (hasDerivAt_smoothTransition ((r - dist x z) / ε)).comp_hasFDerivAt x hlin
  rwa [hderiv0, zero_smul] at hc

private theorem hasFDerivAt_smoothTransition_inner {x z : R2} (hne : x ≠ z) {r ε : ℝ}
    (hderiv0 : deriv Real.smoothTransition ((dist x z - r) / ε) = 0) :
    HasFDerivAt (fun y ↦ Real.smoothTransition ((dist y z - r) / ε)) (0 : R2 →L[ℝ] ℝ) x := by
  have hlin : HasFDerivAt (fun y ↦ (dist y z - r) / ε)
      (ε⁻¹ • (fderiv ℝ (fun y ↦ dist y z) x - (0 : R2 →L[ℝ] ℝ))) x := by
    convert ((differentiableAt_dist_sub hne).hasFDerivAt.sub (hasFDerivAt_const r x)).const_smul ε⁻¹
      using 1
    funext y; simp [div_eq_mul_inv, mul_comm]
  have hc := (hasDerivAt_smoothTransition ((dist x z - r) / ε)).comp_hasFDerivAt x hlin
  rwa [hderiv0, zero_smul] at hc

private theorem contDiff_outerCut (E : HoledDomain) {ε : ℝ} (hε : 0 < ε) (_hε_lt : ε < E.d / 2) :
    ContDiff ℝ (⊤ : ℕ∞) (outerCut E ε) := by
  classical
  rw [contDiff_iff_contDiffAt]; intro x; by_cases hx : x = E.z₀
  · have heq : outerCut E ε =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      refine Filter.mem_of_superset
        (Metric.ball_mem_nhds x (by linarith [E.hd_pos] : 0 < E.d)) fun y hy ↦ ?_
      rw [hx, Metric.mem_ball] at hy; dsimp only [outerCut]
      exact Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith [E.hr₀_ge]))
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp x
      (((contDiffAt_const (c := E.r₀)).sub (contDiffAt_dist_sub hx)).div_const ε)

private theorem contDiff_innerCut (E : HoledDomain) {ε : ℝ} (hε : 0 < ε) (k : Fin E.n) :
    ContDiff ℝ (⊤ : ℕ∞) (innerCut E ε k) := by
  classical
  rw [contDiff_iff_contDiffAt]; intro x; by_cases hx : x = E.z k
  · have heq : innerCut E ε k =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      refine Filter.mem_of_superset
        (Metric.ball_mem_nhds x (E.r_pos k)) fun y hy ↦ ?_
      rw [hx, Metric.mem_ball] at hy; dsimp only [innerCut]
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp x
      (((contDiffAt_dist_sub hx).sub (contDiffAt_const (c := E.r k))).div_const ε)

private theorem contDiff_finset_prod_innerCut (E : HoledDomain) {ε : ℝ} (hε : 0 < ε)
    (s : Finset (Fin E.n)) : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ∏ k ∈ s, innerCut E ε k y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    have heq : (fun y ↦ ∏ k ∈ insert a s, innerCut E ε k y) =
        fun y ↦ innerCut E ε a y * ∏ k ∈ s, innerCut E ε k y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]; exact (contDiff_innerCut E hε a).mul ih

private theorem contDiff_cutoffFn (E : HoledDomain) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < E.d / 2) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffFn E ε) :=
  (contDiff_outerCut E hε hε_lt).mul (contDiff_finset_prod_innerCut E hε Finset.univ)

private theorem cutoffFn_bounds (E : HoledDomain) (ε : ℝ) (x : R2) :
    0 ≤ cutoffFn E ε x ∧ cutoffFn E ε x ≤ 1 := by
  dsimp only [cutoffFn, outerCut, innerCut]
  have h0 := Real.smoothTransition.nonneg ((E.r₀ - dist x E.z₀) / ε)
  have h1 := Real.smoothTransition.le_one ((E.r₀ - dist x E.z₀) / ε)
  have hp0 := Finset.prod_nonneg (s := Finset.univ)
    fun k _ ↦ Real.smoothTransition.nonneg ((dist x (E.z k) - E.r k) / ε)
  have hp1 : (∏ k : Fin E.n, Real.smoothTransition ((dist x (E.z k) - E.r k) / ε)) ≤ 1 := by
    induction (Finset.univ : Finset (Fin E.n)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := Real.smoothTransition.nonneg ((dist x (E.z a) - E.r a) / ε)
      have ha1 := Real.smoothTransition.le_one ((dist x (E.z a) - E.r a) / ε)
      have hs0 := Finset.prod_nonneg (s := s) fun k _ ↦
        Real.smoothTransition.nonneg ((dist x (E.z k) - E.r k) / ε)
      nlinarith
  exact ⟨mul_nonneg h0 hp0, by nlinarith⟩

private theorem cutoffFn_vanish_outside (E : HoledDomain) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < E.d / 2) {x : R2} (hx : x ∉ E.domain) :
    cutoffFn E ε x = 0 ∧ fderiv ℝ (cutoffFn E ε) x = 0 := by
  classical
  rw [E.domain_def, mem_sdiff, Metric.mem_ball, mem_iUnion] at hx
  have hprod_diff := (contDiff_finset_prod_innerCut E hε Finset.univ).differentiable (by simp) x
  have hout_diff := (contDiff_outerCut E hε hε_lt).differentiable (by simp) x
  by_cases houter : E.r₀ ≤ dist x E.z₀
  · have hne : x ≠ E.z₀ := fun h ↦ by
      subst h; rw [dist_self] at houter; linarith [E.hd_pos, E.hr₀_ge]
    have harg : (E.r₀ - dist x E.z₀) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    have hval0 : outerCut E ε x = 0 := Real.smoothTransition.zero_of_nonpos harg
    have hfd0 := hasFDerivAt_smoothTransition_outer hne (deriv_smoothTransition_of_nonpos harg)
    refine ⟨by dsimp only [cutoffFn]; rw [hval0, zero_mul], ?_⟩
    have hm := hfd0.mul hprod_diff.hasFDerivAt
    dsimp only [outerCut] at hval0
    rw [hval0, zero_smul, smul_zero, add_zero] at hm; exact hm.fderiv
  · push Not at houter
    obtain ⟨k, hxk⟩ : ∃ k : Fin E.n, x ∈ Metric.closedBall (E.z k) (E.r k) := by
      by_contra hno; exact hx ⟨houter, hno⟩
    rw [Metric.mem_closedBall] at hxk; by_cases hzk : x = E.z k
    · have heq : innerCut E ε k =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        refine Filter.mem_of_superset
          (Metric.ball_mem_nhds x (E.r_pos k)) fun y hy ↦ ?_
        rw [hzk, Metric.mem_ball] at hy; dsimp only [innerCut]
        exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
      have hcut0 : cutoffFn E ε =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [heq] with y hy; dsimp only [cutoffFn]
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ innerCut E ε j y) (Finset.mem_univ k), hy]
        ring
      exact ⟨by simpa using hcut0.eq_of_nhds, by rw [hcut0.fderiv_eq]; simp⟩
    · have harg : (dist x (E.z k) - E.r k) / ε ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      have hvalk : innerCut E ε k x = 0 := Real.smoothTransition.zero_of_nonpos harg
      have hfdk := hasFDerivAt_smoothTransition_inner hzk (deriv_smoothTransition_of_nonpos harg)
      have hrest := hout_diff.mul
        ((contDiff_finset_prod_innerCut E hε (Finset.univ.erase k)).differentiable (by simp) x)
      have heq_fn : cutoffFn E ε = fun y ↦
          innerCut E ε k y * (outerCut E ε y * ∏ j ∈ Finset.univ.erase k, innerCut E ε j y) := by
        ext y; dsimp only [cutoffFn]
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ innerCut E ε j y) (Finset.mem_univ k)]
        ring
      rw [heq_fn]; refine ⟨by dsimp only; rw [hvalk, zero_mul], ?_⟩
      have hm := hfdk.mul hrest.hasFDerivAt
      dsimp only [innerCut] at hvalk
      rw [hvalk, zero_smul, smul_zero, add_zero] at hm; exact hm.fderiv

private theorem holedDomain_c2_bounds {E : HoledDomain} {u : R2 → ℝ}
    (hc2 : ContDiffOn ℝ 2 u (closure E.domain)) :
    ∃ Mu Mdu : ℝ, 0 < Mu ∧ 0 < Mdu ∧
      (∀ x ∈ closure E.domain, |u x| ≤ Mu) ∧ (∀ x ∈ E.domain, ‖fderiv ℝ u x‖ ≤ Mdu) := by
  have hDfW_cl := hc2.continuousOn_fderivWithin (uniqueDiffOn_closure_holedDomain E) (by norm_num)
  obtain ⟨Mu₀, hMu₀⟩ :=
    ((isCompact_closure_holedDomain E).image_of_continuousOn hc2.continuousOn.norm).bddAbove
  obtain ⟨Mdu₀, hMdu₀⟩ :=
    ((isCompact_closure_holedDomain E).image_of_continuousOn hDfW_cl.norm).bddAbove
  refine ⟨max Mu₀ 0 + 1, max Mdu₀ 0 + 1, by positivity, by positivity, ?_, ?_⟩
  · intro x hx
    exact (hMu₀ (mem_image_of_mem (fun y ↦ ‖u y‖) hx)).trans (by linarith [le_max_left Mu₀ 0])
  · intro x hx; rw [← fderivWithin_eq_fderiv_of_open E.isOpen_domain subset_closure hx]
    exact (hMdu₀ (mem_image_of_mem (fun y ↦ ‖fderivWithin ℝ u (closure E.domain) y‖)
      (subset_closure hx))).trans (by linarith [le_max_left Mdu₀ 0])

private def neumannCutoffVec (E : HoledDomain) (u : R2 → ℝ) (ε : ℝ) : R2 → R2 :=
  E.domain.indicator fun x ↦
    (cutoffFn E ε x * u x) • ((fderiv ℝ u x planeE0) • planeE0 + (fderiv ℝ u x planeE1) • planeE1)

private def neumannCutoffDiv (E : HoledDomain) (u : R2 → ℝ) (ε : ℝ) : R2 → ℝ :=
  E.domain.indicator fun x ↦
    cutoffFn E ε x * ‖fderiv ℝ u x‖ ^ 2 + u x * gradDot u (cutoffFn E ε) x

private theorem neumannCutoffVec_hasFDerivAt {E : HoledDomain} {u : R2 → ℝ}
    (hharm : HarmonicOnNhd u E.domain) (hc2 : ContDiffOn ℝ 2 u (closure E.domain))
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < E.d / 2) :
    ∃ DV : R2 → R2 →L[ℝ] R2, (∀ x, HasFDerivAt (neumannCutoffVec E u ε) (DV x) x) ∧
      (∀ x, DV x planeE0 0 + DV x planeE1 1 = neumannCutoffDiv E u ε x) := by
  classical
  obtain ⟨Mu, Mdu, hMu_pos, hMdu_pos, hMu, hMdu⟩ := holedDomain_c2_bounds hc2
  have hψ_smooth := contDiff_cutoffFn E hε hε_lt
  let VIn : R2 → R2 := fun x ↦
    (cutoffFn E ε x * u x) • ((fderiv ℝ u x planeE0) • planeE0 + (fderiv ℝ u x planeE1) • planeE1)
  let DVIn : R2 → R2 →L[ℝ] R2 := fun x ↦
    ((u x • fderiv ℝ (cutoffFn E ε) x + cutoffFn E ε x • fderiv ℝ u x).smulRight
      ((fderiv ℝ u x planeE0) • planeE0 + (fderiv ℝ u x planeE1) • planeE1)) +
    (cutoffFn E ε x * u x) • (((fderiv ℝ (fderiv ℝ u) x).flip planeE0).smulRight planeE0 +
        ((fderiv ℝ (fderiv ℝ u) x).flip planeE1).smulRight planeE1)
  have hVIn_fd : ∀ x ∈ E.domain, HasFDerivAt VIn (DVIn x) x := fun x hx ↦ by
    have hu_c2 := (hharm x hx).1
    have hu_diff := hu_c2.differentiableAt (by norm_num)
    have hdu_diff := (hu_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hψ_diff := hψ_smooth.differentiable (by simp) x
    have hprod : HasFDerivAt (fun y ↦ cutoffFn E ε y * u y)
        (u x • fderiv ℝ (cutoffFn E ε) x + cutoffFn E ε x • fderiv ℝ u x) x := by
      change HasFDerivAt (cutoffFn E ε * u) _ x
      simpa [add_comm] using hψ_diff.hasFDerivAt.mul hu_diff.hasFDerivAt
    let e0 : (R2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ planeE0
    let e1 : (R2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ planeE1
    have h0 : HasFDerivAt (fun y ↦ fderiv ℝ u y planeE0)
        ((fderiv ℝ (fderiv ℝ u) x).flip planeE0) x := by
      have ha := e0.hasFDerivAt.comp x hdu_diff.hasFDerivAt
      have he : e0.comp (fderiv ℝ (fderiv ℝ u) x) = (fderiv ℝ (fderiv ℝ u) x).flip planeE0 := by
        ext v; rfl
      rwa [he] at ha
    have h1 : HasFDerivAt (fun y ↦ fderiv ℝ u y planeE1)
        ((fderiv ℝ (fderiv ℝ u) x).flip planeE1) x := by
      have ha := e1.hasFDerivAt.comp x hdu_diff.hasFDerivAt
      have he : e1.comp (fderiv ℝ (fderiv ℝ u) x) = (fderiv ℝ (fderiv ℝ u) x).flip planeE1 := by
        ext v; rfl
      rwa [he] at ha
    convert hprod.smul ((h0.smul_const planeE0).add (h1.smul_const planeE1)) using 1
    ext v; simp [DVIn]; abel
  refine ⟨E.domain.indicator DVIn, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ E.domain
    · rw [indicator_of_mem hx]
      exact (hVIn_fd x hx).congr_of_eventuallyEq
        (Filter.mem_of_superset (E.isOpen_domain.mem_nhds hx) fun y hy ↦ by
          change E.domain.indicator VIn y = VIn y; rw [indicator_of_mem hy])
    · rw [indicator_of_notMem hx, hasFDerivAt_iff_tendsto]
      have hV0 : neumannCutoffVec E u ε x = 0 := by
        dsimp only [neumannCutoffVec]; rw [indicator_of_notMem hx]
      rw [hV0]; obtain ⟨hψ0, hdψ0⟩ := cutoffFn_vanish_outside E hε hε_lt hx
      have hψ_tend := hasFDerivAt_iff_tendsto.mp
        (by simpa [hψ0, hdψ0] using (hψ_smooth.differentiable (by simp) x).hasFDerivAt)
      have hlim0 : Filter.Tendsto (fun y ↦ ‖y - x‖⁻¹ *
          ‖cutoffFn E ε y - cutoffFn E ε x - (0 : R2 →L[ℝ] ℝ) (y - x)‖ * (Mu * (2 * Mdu)))
          (𝓝 x) (𝓝 0) := by simpa using hψ_tend.mul_const (Mu * (2 * Mdu))
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hlim0)
      simp only [sub_zero, zero_apply, Real.norm_eq_abs, hψ0]
      by_cases hy : y ∈ E.domain
      · dsimp only [neumannCutoffVec]; rw [indicator_of_mem hy]
        simp only [norm_smul, norm_mul, Real.norm_eq_abs]
        have h0 := (abs_clm_planeE0_le (fderiv ℝ u y)).trans (hMdu y hy)
        have h1 := (abs_clm_planeE1_le (fderiv ℝ u y)).trans (hMdu y hy)
        have hg_norm : ‖(fderiv ℝ u y planeE0) • planeE0 + (fderiv ℝ u y planeE1) • planeE1‖ ≤
            2 * Mdu := by
          calc ‖(fderiv ℝ u y planeE0) • planeE0 + (fderiv ℝ u y planeE1) • planeE1‖
              ≤ ‖(fderiv ℝ u y planeE0) • planeE0‖ + ‖(fderiv ℝ u y planeE1) • planeE1‖ :=
                norm_add_le _ _
            _ = |fderiv ℝ u y planeE0| + |fderiv ℝ u y planeE1| := by
                simp [norm_smul, Real.norm_eq_abs, norm_planeE0, norm_planeE1]
            _ ≤ 2 * Mdu := by linarith
        have hu_y := hMu y (subset_closure hy); have hM : 0 ≤ Mu * (2 * Mdu) := by positivity
        calc |‖y - x‖⁻¹ * (|cutoffFn E ε y| * |u y| *
              ‖(fderiv ℝ u y planeE0) • planeE0 + (fderiv ℝ u y planeE1) • planeE1‖)|
            = ‖y - x‖⁻¹ * (|cutoffFn E ε y| * |u y| *
              ‖(fderiv ℝ u y planeE0) • planeE0 + (fderiv ℝ u y planeE1) • planeE1‖) :=
              abs_of_nonneg (by positivity)
          _ ≤ ‖y - x‖⁻¹ * (|cutoffFn E ε y| * Mu * (2 * Mdu)) := by gcongr
          _ = ‖y - x‖⁻¹ * |cutoffFn E ε y| * (Mu * (2 * Mdu)) := by ring
      · dsimp only [neumannCutoffVec]; rw [indicator_of_notMem hy]
        simp only [norm_zero, mul_zero, abs_zero]; positivity
  · by_cases hx : x ∈ E.domain
    · rw [indicator_of_mem hx]; dsimp only [neumannCutoffDiv]; rw [indicator_of_mem hx]
      have hlap : fderiv ℝ (fderiv ℝ u) x planeE0 planeE0 +
          fderiv ℝ (fderiv ℝ u) x planeE1 planeE1 = 0 := by
        have h0 : Laplacian.laplacian u x = 0 := (hharm x hx).2.self_of_nhds
        rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 2) ℝ)]
          at h0
        dsimp only at h0; rw [Fin.sum_univ_two] at h0
        have hb0 : EuclideanSpace.basisFun (Fin 2) ℝ 0 = planeE0 := by
          ext i; fin_cases i <;> simp [planeE0]
        have hb1 : EuclideanSpace.basisFun (Fin 2) ℝ 1 = planeE1 := by
          ext i; fin_cases i <;> simp [planeE1]
        rw [hb0, hb1, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h0; simpa using h0
      have hnorm2 := norm_clm_plane_sq (fderiv ℝ u x)
      have he0 : planeE0 0 = 1 ∧ planeE0 1 = 0 := ⟨rfl, rfl⟩
      have he1 : planeE1 0 = 0 ∧ planeE1 1 = 1 := ⟨rfl, rfl⟩
      simp only [DVIn, gradDot, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, he0, he1, mul_one, mul_zero, add_zero, zero_add]
      rw [hnorm2]; linear_combination (cutoffFn E ε x * u x) * hlap
    · rw [indicator_of_notMem hx]; dsimp only [neumannCutoffDiv]; rw [indicator_of_notMem hx]; simp

private theorem continuous_neumannCutoffDiv {E : HoledDomain} {u : R2 → ℝ}
    (hc2 : ContDiffOn ℝ 2 u (closure E.domain)) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < E.d / 2) :
    Continuous (neumannCutoffDiv E u ε) := by
  classical
  obtain ⟨Mu, Mdu, hMu_pos, hMdu_pos, hMu, hMdu⟩ := holedDomain_c2_bounds hc2
  have hψ_smooth := contDiff_cutoffFn E hε hε_lt
  rw [continuous_iff_continuousAt]; intro x; by_cases hx : x ∈ E.domain
  · have hdu_c : ContinuousOn (fderiv ℝ u) E.domain :=
      ((hc2.continuousOn_fderivWithin (uniqueDiffOn_closure_holedDomain E) (by norm_num)).mono
        subset_closure).congr fun _ hy ↦
          (fderivWithin_eq_fderiv_of_open E.isOpen_domain subset_closure hy).symm
    have hcont_in : ContinuousOn (fun y ↦ cutoffFn E ε y * ‖fderiv ℝ u y‖ ^ 2 +
        u y * gradDot u (cutoffFn E ε) y) E.domain :=
      ((hψ_smooth.continuous.continuousOn.mul (hdu_c.norm.pow 2)).add
        ((hc2.continuousOn.mono subset_closure).mul (((hdu_c.clm_apply continuousOn_const).mul
            ((hψ_smooth.continuous_fderiv (by simp)).continuousOn.clm_apply
              continuousOn_const)).add
            ((hdu_c.clm_apply continuousOn_const).mul
              ((hψ_smooth.continuous_fderiv (by simp)).continuousOn.clm_apply
                continuousOn_const)))))
    exact (hcont_in.congr fun y hy ↦ by
      dsimp only [neumannCutoffDiv]; rw [indicator_of_mem hy]).continuousAt
      (E.isOpen_domain.mem_nhds hx)
  · have hdiv0 : neumannCutoffDiv E u ε x = 0 := by
      dsimp only [neumannCutoffDiv]; rw [indicator_of_notMem hx]
    obtain ⟨hψ0, hdψ0⟩ := cutoffFn_vanish_outside E hε hε_lt hx; rw [ContinuousAt, hdiv0]
    let B : R2 → ℝ :=
      fun y ↦ |cutoffFn E ε y| * Mdu ^ 2 + Mu * (2 * Mdu * ‖fderiv ℝ (cutoffFn E ε) y‖)
    have hBc : Continuous B := (hψ_smooth.continuous.abs.mul continuous_const).add
        (continuous_const.mul (continuous_const.mul (hψ_smooth.continuous_fderiv (by simp)).norm))
    have hB0 : B x = 0 := by simp [B, hψ0, hdψ0]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun y ↦ ?_) (by rw [← hB0]; exact hBc.continuousAt))
    rw [Real.norm_eq_abs]; by_cases hy : y ∈ E.domain
    · dsimp only [neumannCutoffDiv, gradDot]; rw [indicator_of_mem hy]
      have h0 := (abs_clm_planeE0_le (fderiv ℝ u y)).trans (hMdu y hy)
      have h1 := (abs_clm_planeE1_le (fderiv ℝ u y)).trans (hMdu y hy)
      have hd0 := abs_clm_planeE0_le (fderiv ℝ (cutoffFn E ε) y)
      have hd1 := abs_clm_planeE1_le (fderiv ℝ (cutoffFn E ε) y)
      have hp1 : |cutoffFn E ε y * ‖fderiv ℝ u y‖ ^ 2| ≤ |cutoffFn E ε y| * Mdu ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖fderiv ℝ u y‖)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hMdu y hy) 2) (abs_nonneg _)
      have hp2 : |u y * (fderiv ℝ u y planeE0 * fderiv ℝ (cutoffFn E ε) y planeE0 +
          fderiv ℝ u y planeE1 * fderiv ℝ (cutoffFn E ε) y planeE1)| ≤
          Mu * (2 * Mdu * ‖fderiv ℝ (cutoffFn E ε) y‖) := by
        rw [abs_mul]
        refine mul_le_mul (hMu y (subset_closure hy)) ?_ (abs_nonneg _) (by positivity)
        calc |fderiv ℝ u y planeE0 * fderiv ℝ (cutoffFn E ε) y planeE0 +
              fderiv ℝ u y planeE1 * fderiv ℝ (cutoffFn E ε) y planeE1|
            ≤ |fderiv ℝ u y planeE0| * |fderiv ℝ (cutoffFn E ε) y planeE0| +
                |fderiv ℝ u y planeE1| * |fderiv ℝ (cutoffFn E ε) y planeE1| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ Mdu * ‖fderiv ℝ (cutoffFn E ε) y‖ + Mdu * ‖fderiv ℝ (cutoffFn E ε) y‖ := by gcongr
          _ = 2 * Mdu * ‖fderiv ℝ (cutoffFn E ε) y‖ := by ring
      dsimp only [B]; exact (abs_add_le _ _).trans (add_le_add hp1 hp2)
    · dsimp only [neumannCutoffDiv, B]; rw [indicator_of_notMem hy, abs_zero]; positivity

private theorem integrableOn_cutoff_mul_fderiv_sq {E : HoledDomain} {u : R2 → ℝ}
    (hc1 : ContDiffOn ℝ 1 u (closure E.domain)) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < E.d / 2) :
    IntegrableOn (fun x ↦ cutoffFn E ε x * ‖fderiv ℝ u x‖ ^ 2) E.domain :=
  (integrableOn_fderiv_norm_sq hc1).bdd_mul
    (contDiff_cutoffFn E hε hε_lt).continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cutoffFn_bounds E ε x).1]
      exact (cutoffFn_bounds E ε x).2)

private theorem integrableOn_u_gradDot_cutoff {E : HoledDomain} {u : R2 → ℝ}
    (hc2 : ContDiffOn ℝ 2 u (closure E.domain)) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < E.d / 2) :
    IntegrableOn (fun x ↦ u x * gradDot u (cutoffFn E ε) x) E.domain :=
  ((((continuous_neumannCutoffDiv hc2 hε hε_lt).continuousOn.integrableOn_compact
    (isCompact_closedBall (x := E.z₀) (r := E.r₀))).mono_set
    ((holedDomain_domain_subset_ball E).trans ball_subset_closedBall)).sub
    (integrableOn_cutoff_mul_fderiv_sq (hc2.of_le (by norm_num)) hε hε_lt)).congr_fun
    (fun x hx ↦ by
      change neumannCutoffDiv E u ε x - _ = _
      dsimp only [neumannCutoffDiv]; rw [indicator_of_mem hx]; ring)
    (measurableSet_holedDomain E)

private theorem neumann_cutoff_energy_eq {E : HoledDomain} {g u : R2 → ℝ}
    (hu : IsNeumannSolution E g u) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < E.d / 2) :
    (∫ x in E.domain, cutoffFn E ε x * ‖fderiv ℝ u x‖ ^ 2) +
      ∫ x in E.domain, u x * gradDot u (cutoffFn E ε) x = 0 := by
  classical
  obtain ⟨hharm, hc2, _, _, _, _⟩ := (isNeumannSolution_iff E g u).mp hu
  obtain ⟨DV, hV_fd, hDV_eq⟩ := neumannCutoffVec_hasFDerivAt hharm hc2 hε hε_lt
  have hsupp : ∀ x, x ∉ Metric.closedBall E.z₀ E.r₀ → neumannCutoffVec E u ε x = 0 := fun x hx ↦ by
    dsimp only [neumannCutoffVec]
    rw [indicator_of_notMem fun h ↦
      hx (ball_subset_closedBall (holedDomain_domain_subset_ball E h))]
  have hzero := integral_div_eq_zero_of_compact_support (neumannCutoffVec E u ε) DV hsupp hV_fd
    ((continuous_neumannCutoffDiv hc2 hε hε_lt).congr fun x ↦ (hDV_eq x).symm)
  have hzero' : ∫ x in Metric.closedBall E.z₀ E.r₀, neumannCutoffDiv E u ε x = 0 := by
    rw [← hzero]
    exact setIntegral_congr_fun isClosed_closedBall.measurableSet fun x _ ↦ (hDV_eq x).symm
  have hdom_eq : ∫ x in E.domain, neumannCutoffDiv E u ε x =
      ∫ x in Metric.closedBall E.z₀ E.r₀, neumannCutoffDiv E u ε x := by
    rw [← integral_indicator (measurableSet_holedDomain E),
      ← integral_indicator isClosed_closedBall.measurableSet]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ E.domain
    · rw [indicator_of_mem hx,
        indicator_of_mem (ball_subset_closedBall (holedDomain_domain_subset_ball E hx))]
    · rw [indicator_of_notMem hx]
      have h0 : neumannCutoffDiv E u ε x = 0 := by
        dsimp only [neumannCutoffDiv]; rw [indicator_of_notMem hx]
      by_cases hxB : x ∈ Metric.closedBall E.z₀ E.r₀
      · rw [indicator_of_mem hxB, h0]
      · rw [indicator_of_notMem hxB]
  rw [← integral_add (integrableOn_cutoff_mul_fderiv_sq (hc2.of_le (by norm_num)) hε hε_lt)
    (integrableOn_u_gradDot_cutoff hc2 hε hε_lt)]
  refine (setIntegral_congr_fun (measurableSet_holedDomain E) fun x hx ↦ ?_).trans
    (hdom_eq.trans hzero')
  dsimp only [neumannCutoffDiv]; rw [indicator_of_mem hx]

private theorem cutoffFn_fderiv_zero_off_half_collars (E : HoledDomain) {ε : ℝ}
    (hε : 0 < ε) (hε_lt : ε < E.d / 2) {x : R2} (hx : x ∈ E.domain)
    (hout : x ∉ outerHalfCollar E) (hins : ∀ k : Fin E.n, x ∉ innerHalfCollar E k) :
    fderiv ℝ (cutoffFn E ε) x = 0 := by
  classical
  have hx_ball : dist x E.z₀ < E.r₀ := Metric.mem_ball.mp (holedDomain_domain_subset_ball E hx)
  have hx_not_hole : ∀ k : Fin E.n, E.r k < dist x (E.z k) := fun k ↦ by
    have hx' := hx; rw [E.domain_def, mem_sdiff, mem_iUnion] at hx'
    exact not_le.mp fun hle ↦ hx'.2 ⟨k, Metric.mem_closedBall.mpr hle⟩
  have houter_le : dist x E.z₀ ≤ E.r₀ - E.d / 2 := by
    rw [mem_annulusSet_iff, not_and] at hout
    by_contra hgt; exact absurd hx_ball (hout (by linarith))
  have hinner_ge : ∀ k : Fin E.n, E.r k + E.d / 2 ≤ dist x (E.z k) := fun k ↦ by
    have hk := hins k; rw [mem_annulusSet_iff, not_and] at hk
    exact not_lt.mp (hk (hx_not_hole k))
  have hout_fd : HasFDerivAt (outerCut E ε) (0 : R2 →L[ℝ] ℝ) x := by
    by_cases hxz : x = E.z₀
    · have heq : outerCut E ε =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        refine Filter.mem_of_superset (Metric.ball_mem_nhds x (half_pos E.hd_pos)) fun y hy ↦ ?_
        rw [hxz, Metric.mem_ball] at hy; dsimp only [outerCut]
        exact Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith [E.hr₀_ge]))
      simpa using (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq heq
    · exact hasFDerivAt_smoothTransition_outer hxz
        (deriv_smoothTransition_of_one_le ((one_le_div hε).mpr (by linarith)))
  have hin_one : ∀ k : Fin E.n, innerCut E ε k x = 1 := fun k ↦
    Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith [hinner_ge k]))
  have hin_fd : ∀ k : Fin E.n, HasFDerivAt (innerCut E ε k) (0 : R2 →L[ℝ] ℝ) x := fun k ↦ by
    have hne : x ≠ E.z k := by
      intro h; have := (E.r_pos k).trans (hx_not_hole k)
      rw [h, dist_self] at this; linarith
    exact hasFDerivAt_smoothTransition_inner hne
      (deriv_smoothTransition_of_one_le ((one_le_div hε).mpr (by linarith [hinner_ge k])))
  have hprod : ∀ s : Finset (Fin E.n), (∏ k ∈ s, innerCut E ε k x) = 1 ∧
        HasFDerivAt (fun y ↦ ∏ k ∈ s, innerCut E ε k y) (0 : R2 →L[ℝ] ℝ) x := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [hasFDerivAt_const]
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, hin_one a, ih.1, mul_one, true_and]
      have hm := (hin_fd a).mul ih.2; rw [smul_zero, smul_zero, add_zero] at hm; exact hm
  have hfull := hout_fd.mul (hprod Finset.univ).2
  rw [smul_zero, smul_zero, add_zero] at hfull; exact hfull.fderiv

private theorem cutoffFn_grad_pairing_outer (E : HoledDomain) (u : R2 → ℝ)
    {ε r : ℝ} (hε : 0 < ε) (hε_lt : ε < E.d / 2) (hr : r ∈ Ioo (E.r₀ - E.d / 2) E.r₀) (θ : ℝ) :
    gradDot u (cutoffFn E ε) (polarPt E.z₀ r θ) =
      (-ε⁻¹ * deriv Real.smoothTransition ((E.r₀ - r) / ε)) *
        fderiv ℝ u (polarPt E.z₀ r θ) (polarUnit θ) := by
  rcases hr with ⟨hr1, hr2⟩
  let x := polarPt E.z₀ r θ; have hr_pos : 0 < r := by linarith [E.hd_pos, E.hr₀_ge]
  have heq_nhds : cutoffFn E ε =ᶠ[𝓝 x] outerCut E ε := by
    have hall : ∀ k : Fin E.n, innerCut E ε k =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := fun k ↦ by
      have hdist_gt : E.r k + ε < dist x (E.z k) := by
        have h1 := dist_triangle x (E.z k) E.z₀; have h2 := holedDomain_center_dist_le E k
        have h3 : dist x E.z₀ = r := dist_polarPt E.z₀ hr_pos.le θ; linarith
      refine Filter.mem_of_superset
        ((continuous_id.dist continuous_const).isOpen_preimage (Ioi (E.r k + ε)) isOpen_Ioi
          |>.mem_nhds hdist_gt) fun y hy ↦ ?_
      exact Real.smoothTransition.one_of_one_le
        ((one_le_div hε).mpr (by linarith [show E.r k + ε < dist y (E.z k) from hy]))
    filter_upwards [Filter.eventually_all.mpr hall] with y hy; dsimp only [cutoffFn]; simp [hy]
  dsimp only [gradDot]; rw [heq_nhds.fderiv_eq]
  have hd : HasDerivAt (fun s ↦ Real.smoothTransition ((E.r₀ - s) / ε))
      (-ε⁻¹ * deriv Real.smoothTransition ((E.r₀ - r) / ε)) r := by
    have hc := (hasDerivAt_smoothTransition ((E.r₀ - r) / ε)).comp r
      (((hasDerivAt_id r).const_sub E.r₀).div_const ε)
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hc
  exact radial_clm_grad_pairing hr_pos θ hd (fderiv ℝ u x)

private theorem cutoffFn_grad_pairing_inner (E : HoledDomain) (u : R2 → ℝ)
    {ε r : ℝ} (hε : 0 < ε) (hε_lt : ε < E.d / 2) (k : Fin E.n)
    (hr : r ∈ Ioo (E.r k) (E.r k + E.d / 2)) (θ : ℝ) :
    gradDot u (cutoffFn E ε) (polarPt (E.z k) r θ) =
      (ε⁻¹ * deriv Real.smoothTransition ((r - E.r k) / ε)) *
        fderiv ℝ u (polarPt (E.z k) r θ) (polarUnit θ) := by
  rcases hr with ⟨hr1, hr2⟩
  let x := polarPt (E.z k) r θ; have hr_pos : 0 < r := (E.r_pos k).trans hr1
  have heq_nhds : cutoffFn E ε =ᶠ[𝓝 x] innerCut E ε k := by
    have hout : outerCut E ε =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      have hdist_lt : dist x E.z₀ < E.r₀ - ε := by
        have h1 := dist_triangle x (E.z k) E.z₀; have h2 := holedDomain_center_dist_le E k
        have h3 : dist x (E.z k) = r := dist_polarPt (E.z k) hr_pos.le θ; linarith
      refine Filter.mem_of_superset
        ((continuous_id.dist continuous_const).isOpen_preimage (Iio (E.r₀ - ε)) isOpen_Iio
          |>.mem_nhds hdist_lt) fun y hy ↦ ?_
      exact Real.smoothTransition.one_of_one_le
        ((one_le_div hε).mpr (by linarith [show dist y E.z₀ < E.r₀ - ε from hy]))
    have hothers : ∀ j : {j : Fin E.n // j ≠ k}, innerCut E ε j.1 =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      fun ⟨j, hjk⟩ ↦ by
        have hdist_gt : E.r j + ε < dist x (E.z j) := by
          have h1 := dist_triangle (E.z j) x (E.z k); rw [dist_comm (E.z j) x] at h1
          have h2 := holedDomain_holes_sep_centers E hjk
          have h3 : dist x (E.z k) = r := dist_polarPt (E.z k) hr_pos.le θ; linarith
        refine Filter.mem_of_superset
          ((continuous_id.dist continuous_const).isOpen_preimage (Ioi (E.r j + ε)) isOpen_Ioi
            |>.mem_nhds hdist_gt) fun y hy ↦ ?_
        exact Real.smoothTransition.one_of_one_le
          ((one_le_div hε).mpr (by linarith [show E.r j + ε < dist y (E.z j) from hy]))
    filter_upwards [hout, Filter.eventually_all.mpr hothers] with y hyo hyj; dsimp only [cutoffFn]
    rw [hyo, one_mul,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ innerCut E ε j y) (Finset.mem_univ k),
      Finset.prod_eq_one fun j hj ↦ hyj ⟨j, Finset.ne_of_mem_erase hj⟩, mul_one]
  dsimp only [gradDot]; rw [heq_nhds.fderiv_eq]
  have hd : HasDerivAt (fun s ↦ Real.smoothTransition ((s - E.r k) / ε))
      (ε⁻¹ * deriv Real.smoothTransition ((r - E.r k) / ε)) r := by
    have hc := (hasDerivAt_smoothTransition ((r - E.r k) / ε)).comp r
      (((hasDerivAt_id r).sub_const (E.r k)).div_const ε)
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hc
  exact radial_clm_grad_pairing hr_pos θ hd (fderiv ℝ u x)

private theorem tendsto_collar_mollified_integral {a b rStar : ℝ} (hab : a < b)
    (hrStar : rStar = a ∨ rStar = b) {F : ℝ × ℝ → ℝ} (hF : Continuous F) {w : ℕ → ℝ → ℝ}
    (hw_nonneg : ∀ m, ∀ r ∈ Icc a b, 0 ≤ w m r) (hw_int : ∀ m, (∫ r in a..b, w m r) = 1)
    (hw_supp : ∀ δ > 0, ∀ᶠ m in Filter.atTop, ∀ r ∈ Icc a b, δ ≤ |r - rStar| → w m r = 0) :
    Filter.Tendsto (fun m ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in a..b, w m r * F (r, θ))
      Filter.atTop (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), F (rStar, θ))) := by
  classical
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [intervalIntegral.integral_of_le hpi]
  obtain ⟨B₀, hB₀⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).image_of_continuousOn
    hF.norm.continuousOn |>.bddAbove
  let B := max B₀ 0
  refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ B)
    (fun m ↦ ?_) (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne))
    (fun m ↦ ?_) (ae_of_all _ fun θ ↦ ?_)
  · have hw_meas : AEStronglyMeasurable (fun r ↦ w m r) (volume.restrict (Ioc a b)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
        (intervalIntegrable_of_integral_eq_one (hw_int m))).aestronglyMeasurable
    simp_rw [intervalIntegral.integral_of_le hab.le]
    exact ((hw_meas.comp_snd).mul
      ((hF.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable)).integral_prod_right'
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ ?_
    have hint_w := intervalIntegrable_of_integral_eq_one (hw_int m)
    have hF_θ : ContinuousOn (fun r ↦ F (r, θ)) (uIcc a b) := by
      rw [uIcc_of_le hab.le]; exact (hF.comp (continuous_id.prodMk continuous_const)).continuousOn
    rw [Real.norm_eq_abs]
    calc |∫ r in a..b, w m r * F (r, θ)|
        ≤ ∫ r in a..b, |w m r * F (r, θ)| := intervalIntegral.abs_integral_le_integral_abs hab.le
      _ ≤ ∫ r in a..b, w m r * B := by
          refine intervalIntegral.integral_mono_on hab.le
            (((hint_w.continuousOn_mul hF_θ).congr fun r _ ↦ mul_comm _ _).abs)
            (hint_w.mul_const B) fun r hr ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw_nonneg m r hr), ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            ((hB₀ ⟨(r, θ), ⟨hr, Ioc_subset_Icc_self hθ⟩, rfl⟩).trans (le_max_left _ _))
            (hw_nonneg m r hr)
      _ = B := by rw [intervalIntegral.integral_mul_const, hw_int m, one_mul]
  · exact tendsto_radial_mollifier hab hrStar
      (hF.comp (continuous_id.prodMk continuous_const)).continuousOn hw_nonneg hw_int hw_supp

private theorem tendsto_smoothTransition_collar_flux {E : HoledDomain} {u g : R2 → ℝ}
    (hc2 : ContDiffOn ℝ 2 u (closure E.domain)) {z : R2} {a b rStar sgn : ℝ} (ha : 0 < a)
    (hab : a < b) (hrStar : rStar = a ∨ rStar = b) (hopen_sub : annulusSet z a b ⊆ E.domain)
    (hcl_sub : closedAnnulus z a b ⊆ closure E.domain)
    (hneumann : ∀ y ∈ Metric.sphere z rStar,
      fderivWithin ℝ u (closure E.domain) y (rStar⁻¹ • (y - z)) = g y)
    {ε : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε m) (hε_lt : ∀ m, ε m < b - a)
    (hε_half : ∀ m, ε m < E.d / 2) (hε_tend : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {G : ℕ → R2 → ℝ} (hG_eq : ∀ m, ∀ x ∈ E.domain, G m x = u x * gradDot u (cutoffFn E (ε m)) x)
    (hG_rad : ∀ m, ∀ r ∈ Ioo a b, ∀ θ : ℝ, gradDot u (cutoffFn E (ε m)) (polarPt z r θ) =
      (sgn * (ε m)⁻¹ *
          deriv Real.smoothTransition (if rStar = a then (r - a) / ε m else (b - r) / ε m)) *
        fderiv ℝ u (polarPt z r θ) (polarUnit θ)) :
    Filter.Tendsto (fun m ↦ ∫ x in annulusSet z a b, G m x) Filter.atTop
      (𝓝 (sgn * circleFlux (fun y ↦ u y * g y) z rStar)) := by
  classical
  have hDfW_cl := hc2.continuousOn_fderivWithin (uniqueDiffOn_closure_holedDomain E) (by norm_num)
  let w : ℕ → ℝ → ℝ := fun m r ↦
    (ε m)⁻¹ * deriv Real.smoothTransition (if rStar = a then (r - a) / ε m else (b - r) / ε m)
  have hw_nn : ∀ m, ∀ r ∈ Icc a b, 0 ≤ w m r := fun m _ _ ↦
    mul_nonneg (inv_nonneg.mpr (hε_pos m).le) (smoothTransition_deriv_nonneg _)
  have hw_int : ∀ m, (∫ r in a..b, w m r) = 1 := fun m ↦ by
    by_cases hcase : rStar = a
    · have hw_eq : w m = fun r ↦ (ε m)⁻¹ * deriv Real.smoothTransition ((r - a) / ε m) := by
        ext r; dsimp only [w]; simp only [hcase, ↓reduceIte]
      have hd : ∀ r ∈ Ioo a b,
          HasDerivAt (fun s ↦ Real.smoothTransition ((s - a) / ε m)) (w m r) r := fun r _ ↦ by
        rw [hw_eq]; have hc := (hasDerivAt_smoothTransition ((r - a) / ε m)).comp r
          (((hasDerivAt_id r).sub_const a).div_const (ε m))
        simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hc
      have hi : IntervalIntegrable (w m) volume a b := by
        rw [hw_eq]; exact (continuous_const.mul (continuous_deriv_smoothTransition.comp
          ((continuous_id.sub continuous_const).div_const (ε m)))).intervalIntegrable a b
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (by fun_prop) hd hi,
        sub_self, zero_div, Real.smoothTransition.zero_of_nonpos le_rfl,
        Real.smoothTransition.one_of_one_le ((one_le_div (hε_pos m)).mpr (hε_lt m).le), sub_zero]
    · have hw_eq : w m = fun r ↦ (ε m)⁻¹ * deriv Real.smoothTransition ((b - r) / ε m) := by
        ext r; dsimp only [w]; simp only [hcase, ↓reduceIte]
      have hd : ∀ r ∈ Ioo a b,
          HasDerivAt (fun s ↦ -Real.smoothTransition ((b - s) / ε m)) (w m r) r := fun r _ ↦ by
        rw [hw_eq]; have hc := ((hasDerivAt_smoothTransition ((b - r) / ε m)).comp r
          (((hasDerivAt_id r).const_sub b).div_const (ε m))).neg
        convert hc using 1
        · funext s; simp [Function.comp_def]
        · simp [div_eq_mul_inv, mul_comm]
      have hi : IntervalIntegrable (w m) volume a b := by
        rw [hw_eq]; exact (continuous_const.mul (continuous_deriv_smoothTransition.comp
          ((continuous_const.sub continuous_id).div_const (ε m)))).intervalIntegrable a b
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (by fun_prop) hd hi,
        sub_self, zero_div, Real.smoothTransition.zero_of_nonpos le_rfl,
        Real.smoothTransition.one_of_one_le ((one_le_div (hε_pos m)).mpr (hε_lt m).le)]
      norm_num
  have hw_supp : ∀ δ > 0, ∀ᶠ m in Filter.atTop, ∀ r ∈ Icc a b, δ ≤ |r - rStar| → w m r = 0 := by
    intro δ hδ; filter_upwards [(tendsto_order.mp hε_tend).2 δ hδ] with m hm r hr hdist
    dsimp only [w]; by_cases hcase : rStar = a
    · have hdist' : δ ≤ r - a := by
        rwa [hcase, abs_of_nonneg (sub_nonneg.mpr hr.1)] at hdist
      simp only [hcase, ↓reduceIte]
      rw [deriv_smoothTransition_of_one_le ((one_le_div (hε_pos m)).mpr (by linarith)), mul_zero]
    · have hb : rStar = b := hrStar.resolve_left hcase
      have hdist' : δ ≤ b - r := by
        rwa [hb, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.2)] at hdist
      simp only [hcase, ↓reduceIte]
      rw [deriv_smoothTransition_of_one_le ((one_le_div (hε_pos m)).mpr (by linarith)), mul_zero]
  let clamp : ℝ → ℝ := fun r ↦ max a (min b r)
  have hclamp_mem : ∀ r θ, polarPt z (clamp r) θ ∈ closure E.domain := fun r θ ↦
    hcl_sub (polarPt_mem_closedAnnulus ha.le ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩ θ)
  have hclamp_eq : ∀ r ∈ Icc a b, clamp r = r := fun r hr ↦ by
    dsimp only [clamp]; rw [min_eq_right hr.2, max_eq_right hr.1]
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * u (polarPt z (clamp p.1) p.2) *
    fderivWithin ℝ u (closure E.domain) (polarPt z (clamp p.1) p.2) (polarUnit p.2)
  have hF_cont : Continuous F := by
    have hp_cont : Continuous (fun p : ℝ × ℝ ↦ polarPt z (clamp p.1) p.2) :=
      (continuous_polarPt z).comp
        ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
    have h1 := hc2.continuousOn.comp_continuous hp_cont fun p ↦ hclamp_mem p.1 p.2
    have h2 := (hDfW_cl.comp_continuous hp_cont fun p ↦ hclamp_mem p.1 p.2).clm_apply
      (continuous_polarUnit'.comp continuous_snd)
    exact (continuous_fst.mul h1).mul h2
  have hlim := tendsto_collar_mollified_integral hab hrStar hF_cont hw_nn hw_int hw_supp
  have hrStar_mem : rStar ∈ Icc a b := by
    rcases hrStar with rfl | rfl
    · exact left_mem_Icc.mpr hab.le
    · exact right_mem_Icc.mpr hab.le
  have hrStar_pos : 0 < rStar := ha.trans_le hrStar_mem.1
  have hlim_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), F (rStar, θ)) =
      circleFlux (fun y ↦ u y * g y) z rStar := by
    rw [circleFlux_eq_polar (fun y ↦ u y * g y)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [F]; rw [hclamp_eq rStar hrStar_mem]
    have hpt_sph : polarPt z rStar θ ∈ Metric.sphere z rStar :=
      Metric.mem_sphere.mpr (dist_polarPt z hrStar_pos.le θ)
    have hunit_eq : polarUnit θ = rStar⁻¹ • (polarPt z rStar θ - z) := by
      rw [polarPt_eq_add_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrStar_pos.ne',
        one_smul]
    rw [hunit_eq, hneumann _ hpt_sph]; ring
  rw [hlim_eq] at hlim; refine (hlim.const_mul sgn).congr fun m ↦ ?_
  let GCl : R2 → ℝ := fun x ↦ u x *
    (fderivWithin ℝ u (closure E.domain) x planeE0 * fderiv ℝ (cutoffFn E (ε m)) x planeE0 +
      fderivWithin ℝ u (closure E.domain) x planeE1 * fderiv ℝ (cutoffFn E (ε m)) x planeE1)
  have hψ_s := contDiff_cutoffFn E (hε_pos m) (hε_half m)
  have hGCl_cont : ContinuousOn GCl (closedAnnulus z a b) := (hc2.continuousOn.mono hcl_sub).mul
      ((((hDfW_cl.mono hcl_sub).clm_apply continuousOn_const).mul
        ((hψ_s.continuous_fderiv (by simp)).continuousOn.clm_apply continuousOn_const)).add
        (((hDfW_cl.mono hcl_sub).clm_apply continuousOn_const).mul
          ((hψ_s.continuous_fderiv (by simp)).continuousOn.clm_apply continuousOn_const)))
  have hG_eq_GCl : EqOn (G m) GCl (annulusSet z a b) := fun x hx ↦ by
    rw [hG_eq m x (hopen_sub hx)]
    simp [GCl, gradDot,
      fderivWithin_eq_fderiv_of_open E.isOpen_domain subset_closure (hopen_sub hx)]
  rw [setIntegral_congr_fun (measurableSet_annulusSet z a b) hG_eq_GCl,
    integral_annulusSet_eq_polar ha hab hGCl_cont, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hpt_ann : polarPt z r θ ∈ annulusSet z a b := polarPt_mem_annulusSet ha.le hr θ
  rw [← hG_eq_GCl hpt_ann, hG_eq m _ (hopen_sub hpt_ann), hG_rad m r hr θ]
  dsimp only [F, w]; rw [hclamp_eq r (Ioo_subset_Icc_self hr),
    fderivWithin_eq_fderiv_of_open E.isOpen_domain subset_closure (hopen_sub hpt_ann)]; ring

private theorem integrableOn_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → R2 → ℝ} {D : Set R2} (hf : ∀ i ∈ s, IntegrableOn (f i) D) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]; exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem setIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → R2 → ℝ} {D : Set R2} (hf : ∀ i ∈ s, IntegrableOn (f i) D) :
    (∫ x in D, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in D, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Green's Energy Identity and Proposition 5.7 (`prop12`) -/

/-- **Green's energy identity** on `E.domain`: for any classical solution `u` to the Neumann
problem `Δ u = 0` in `E`, `∂u/∂ν = g` on `∂E`, the Dirichlet energy `∫_E ‖Du‖²` equals the outer
boundary flux minus the sum of the inner hole boundary fluxes of `u g`. -/
theorem neumann_energy_identity {E : HoledDomain} {g u : R2 → ℝ}
    (hu : IsNeumannSolution E g u) :
    ∫ x in E.domain, ‖fderiv ℝ u x‖ ^ 2 =
      circleAverage (fun w ↦ u (planeToComplex.symm w) * g (planeToComplex.symm w))
          (planeToComplex E.z₀) E.r₀ * (2 * Real.pi * E.r₀) -
        ∑ k : Fin E.n,
          circleAverage (fun w ↦ u (planeToComplex.symm w) * g (planeToComplex.symm w))
            (planeToComplex (E.z k)) (E.r k) * (2 * Real.pi * E.r k) := by
  classical
  obtain ⟨_, hc2, _, hg_out, hg_in, _⟩ := (isNeumannSolution_iff E g u).mp hu
  let ε : ℕ → ℝ := fun m ↦ (E.d / 3) / ((m : ℝ) + 1)
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity [E.hd_pos]
  have hε_lt : ∀ m, ε m < E.d / 2 := fun m ↦ by
    dsimp only [ε]; have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hle : (E.d / 3) / ((m : ℝ) + 1) ≤ E.d / 3 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [E.hd_pos])
    linarith [E.hd_pos]
  have hε_tend : Filter.Tendsto ε Filter.atTop (𝓝 0) :=
    (tendsto_const_nhds (x := E.d / 3)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdu_int := integrableOn_fderiv_norm_sq (hc2.of_le (by norm_num))
  have hlim1 : Filter.Tendsto
      (fun m ↦ ∫ x in E.domain, cutoffFn E (ε m) x * ‖fderiv ℝ u x‖ ^ 2) Filter.atTop
      (𝓝 (∫ x in E.domain, ‖fderiv ℝ u x‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun x ↦ ‖fderiv ℝ u x‖ ^ 2)
      (fun m ↦ (contDiff_cutoffFn E (hε_pos m) (hε_lt m)).continuous.aestronglyMeasurable.mul
        hdu_int.aestronglyMeasurable)
      hdu_int (fun m ↦ ae_of_all _ fun x ↦ ?_)
      (ae_restrict_of_forall_mem (measurableSet_holedDomain E) fun x hx ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoffFn_bounds E (ε m) x).1,
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) (cutoffFn_bounds E (ε m) x).2
    · have hx_ball : dist x E.z₀ < E.r₀ := Metric.mem_ball.mp (holedDomain_domain_subset_ball E hx)
      have hx_holes : ∀ k : Fin E.n, E.r k < dist x (E.z k) := fun k ↦ by
        have hx' := hx; rw [E.domain_def, mem_sdiff, mem_iUnion] at hx'
        exact not_le.mp fun hle ↦ hx'.2 ⟨k, Metric.mem_closedBall.mpr hle⟩
      have hev_out : ∀ᶠ m in Filter.atTop, ε m < E.r₀ - dist x E.z₀ :=
        (tendsto_order.mp hε_tend).2 _ (sub_pos.mpr hx_ball)
      have hev_in : ∀ k : Fin E.n, ∀ᶠ m in Filter.atTop, ε m < dist x (E.z k) - E.r k := fun k ↦
        (tendsto_order.mp hε_tend).2 _ (sub_pos.mpr (hx_holes k))
      have hev_one : ∀ᶠ m in Filter.atTop, cutoffFn E (ε m) x = 1 := by
        filter_upwards [hev_out, Filter.eventually_all.mpr hev_in] with m hm0 hmk
        dsimp only [cutoffFn, outerCut, innerCut]
        rw [Real.smoothTransition.one_of_one_le ((one_le_div (hε_pos m)).mpr hm0.le), one_mul]
        exact Finset.prod_eq_one fun k _ ↦
          Real.smoothTransition.one_of_one_le ((one_le_div (hε_pos m)).mpr (hmk k).le)
      exact tendsto_const_nhds.congr' (hev_one.mono fun m hm ↦ by simp [hm])
  let A₀ := outerHalfCollar E; let A := innerHalfCollar E
  have hA₀_disj : ∀ k : Fin E.n, Disjoint A₀ (A k) := fun k ↦ by
    rw [disjoint_left]; intro x hx0 hxk; rw [mem_annulusSet_iff] at hx0 hxk
    linarith [dist_triangle x (E.z k) E.z₀, holedDomain_center_dist_le E k, hx0.1, hxk.2]
  let G : ℕ → R2 → ℝ := fun m x ↦ u x * gradDot u (cutoffFn E (ε m)) x
  have hG_decomp : ∀ m, ∫ x in E.domain, G m x =
      (∫ x in A₀, G m x) + ∑ k : Fin E.n, ∫ x in A k, G m x := fun m ↦ by
    have hintG := integrableOn_u_gradDot_cutoff hc2 (hε_pos m) (hε_lt m)
    have hpt : EqOn (G m)
        (fun x ↦ A₀.indicator (G m) x + ∑ k : Fin E.n, (A k).indicator (G m) x) E.domain := by
      intro x hx; by_cases hx0 : x ∈ A₀
      · have hnotk : ∀ k : Fin E.n, x ∉ A k := fun k hxk ↦ disjoint_left.mp (hA₀_disj k) hx0 hxk
        simp [hx0, hnotk]
      · by_cases hex : ∃ k : Fin E.n, x ∈ A k
        · obtain ⟨k, hxk⟩ := hex
          have hnotj : ∀ j : Fin E.n, j ≠ k → x ∉ A j := fun _ hjk hxj ↦
            disjoint_left.mp (holedDomain_half_inner_collars_disjoint E hjk) hxj hxk
          simp only [hx0, not_false_eq_true, indicator_of_notMem, zero_add]
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ indicator_of_notMem (hnotj j hjk) _)
            (fun h ↦ absurd (Finset.mem_univ k) h), indicator_of_mem hxk]
        · push Not at hex
          have hfd0 := cutoffFn_fderiv_zero_off_half_collars E (hε_pos m) (hε_lt m) hx hx0 hex
          simp [G, gradDot, hfd0, hx0, hex]
    have hA_int : ∀ k ∈ (Finset.univ : Finset (Fin E.n)),
        IntegrableOn ((A k).indicator (G m)) E.domain :=
      fun _ _ ↦ hintG.indicator (measurableSet_annulusSet _ _ _)
    rw [setIntegral_congr_fun (measurableSet_holedDomain E) hpt,
      integral_add (hintG.indicator (measurableSet_annulusSet _ _ _))
        (integrableOn_finset_sum Finset.univ hA_int),
      setIntegral_indicator (measurableSet_annulusSet _ _ _),
      inter_eq_self_of_subset_right (holedDomain_half_outer_collar_subset E),
      setIntegral_finset_sum Finset.univ hA_int]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_indicator (measurableSet_annulusSet _ _ _),
      inter_eq_self_of_subset_right (holedDomain_half_inner_collar_subset E k)]
  have hlim_out : Filter.Tendsto (fun m ↦ ∫ x in A₀, G m x) Filter.atTop
      (𝓝 (-1 * circleFlux (fun y ↦ u y * g y) E.z₀ E.r₀)) := by
    refine tendsto_smoothTransition_collar_flux hc2 (by linarith [E.hd_pos, E.hr₀_ge])
      (by linarith [E.hd_pos]) (Or.inr rfl) (holedDomain_half_outer_collar_subset E)
      (closedHalfOuterCollar_subset_closure E) hg_out
      hε_pos (fun m ↦ by convert hε_lt m using 1; ring) hε_lt hε_tend
      (fun _ _ _ ↦ rfl) fun m r hr θ ↦ ?_
    have hne_r0 : ¬(E.r₀ = E.r₀ - E.d / 2) := by linarith [E.hd_pos]
    simp only [hne_r0, ↓reduceIte]
    rw [cutoffFn_grad_pairing_outer E u (hε_pos m) (hε_lt m) hr θ]; ring
  have hlim_in_k : ∀ k : Fin E.n, Filter.Tendsto (fun m ↦ ∫ x in A k, G m x) Filter.atTop
      (𝓝 ((1 : ℝ) * circleFlux (fun y ↦ u y * g y) (E.z k) (E.r k))) := fun k ↦ by
    refine tendsto_smoothTransition_collar_flux hc2 (E.r_pos k)
      (by linarith [E.hd_pos]) (Or.inl rfl) (holedDomain_half_inner_collar_subset E k)
      (closedHalfInnerCollar_subset_closure E k) (hg_in k)
      hε_pos (fun m ↦ by convert hε_lt m using 1; ring) hε_lt hε_tend
      (fun _ _ _ ↦ rfl) fun m r hr θ ↦ ?_
    simp only [↓reduceIte]
    rw [cutoffFn_grad_pairing_inner E u (hε_pos m) (hε_lt m) k hr θ]; ring
  have hlim_in : Filter.Tendsto (fun m ↦ ∑ k : Fin E.n, ∫ x in A k, G m x) Filter.atTop
      (𝓝 (∑ k : Fin E.n, (1 : ℝ) * circleFlux (fun y ↦ u y * g y) (E.z k) (E.r k))) := by
    induction (Finset.univ : Finset (Fin E.n)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hlim_in_k a).add ih
  have hsum_lim := hlim1.add ((hlim_out.add hlim_in).congr fun m ↦ (hG_decomp m).symm)
  have hsum_zero : Filter.Tendsto
      (fun m ↦ (∫ x in E.domain, cutoffFn E (ε m) x * ‖fderiv ℝ u x‖ ^ 2) + ∫ x in E.domain, G m x)
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun m ↦ by
      dsimp only [G]; exact (neumann_cutoff_energy_eq hu (hε_pos m) (hε_lt m)).symm
  have heq0 := tendsto_nhds_unique hsum_lim hsum_zero
  simp only [neg_one_mul, one_mul] at heq0
  linarith

private theorem le_sqrt_mul_of_amgm {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hquad : ∀ γ : ℝ, 0 < γ → 2 * γ * A ≤ γ ^ 2 * B + C) :
    A ≤ Real.sqrt B * Real.sqrt C := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · exact mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg C)
  · rcases eq_or_lt_of_le hB with rfl | hB_pos
    · exfalso; have h1 := hquad ((C + 1) / (2 * A)) (by positivity)
      have h2 : 2 * ((C + 1) / (2 * A)) * A = C + 1 := by field_simp [hA_pos.ne']
      linarith
    · rcases eq_or_lt_of_le hC with rfl | hC_pos
      · exfalso; have h1 := hquad (A / B) (div_pos hA_pos hB_pos)
        have h2 : 2 * (A / B) * A = 2 * (A ^ 2 / B) := by ring
        have h3 : (A / B) ^ 2 * B + 0 = A ^ 2 / B := by field_simp [hB_pos.ne']; ring
        have h4 : 0 < A ^ 2 / B := div_pos (sq_pos_of_pos hA_pos) hB_pos; linarith
      · let γ := Real.sqrt C / Real.sqrt B
        have hγ_pos : 0 < γ := div_pos (Real.sqrt_pos.mpr hC_pos) (Real.sqrt_pos.mpr hB_pos)
        have h1 := hquad γ hγ_pos
        have hγ_sq : γ ^ 2 * B = C := by
          dsimp only [γ]; rw [div_pow, Real.sq_sqrt hC_pos.le, Real.sq_sqrt hB_pos.le]
          field_simp [hB_pos.ne']
        have hdiv : A ≤ (2 * C) / (2 * γ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        have hquot : (2 * C) / (2 * γ) = Real.sqrt B * Real.sqrt C := by
          conv_lhs => rw [← Real.mul_self_sqrt hC_pos.le]
          dsimp only [γ]
          field_simp [(Real.sqrt_pos.mpr hB_pos).ne', (Real.sqrt_pos.mpr hC_pos).ne']
        exact hdiv.trans_eq hquot

private theorem boundary_flux_abs_le {z : R2} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    {u g : R2 → ℝ} (hu : ContinuousOn u (Metric.sphere z r))
    (hg : ContinuousOn g (Metric.sphere z r)) (hg_bdd : ∀ y ∈ Metric.sphere z r, |g y| ≤ M) :
    |circleFlux (fun y ↦ u y * g y) z r| ≤
      Real.sqrt (circleFlux (fun y ↦ u y ^ 2) z r) * (Real.sqrt (2 * Real.pi * r) * M) := by
  have hcirc_cont : Continuous (fun θ : ℝ ↦ polarPt z r θ) :=
    (continuous_polarPt z).comp (continuous_const.prodMk continuous_id)
  have hsph_mem : ∀ θ : ℝ, polarPt z r θ ∈ Metric.sphere z r := fun θ ↦
    Metric.mem_sphere.mpr (dist_polarPt z hr.le θ)
  have hu_c : Continuous (fun θ : ℝ ↦ u (polarPt z r θ)) := hu.comp_continuous hcirc_cont hsph_mem
  have hg_c : Continuous (fun θ : ℝ ↦ g (polarPt z r θ)) := hg.comp_continuous hcirc_cont hsph_mem
  rw [circleFlux_eq_polar (fun y ↦ u y * g y), circleFlux_eq_polar (fun y ↦ u y ^ 2)]
  have hR_eq : Real.sqrt ((2 * Real.pi * r) * M ^ 2) = Real.sqrt (2 * Real.pi * r) * M := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM]
  rw [← hR_eq]; refine le_sqrt_mul_of_amgm (abs_nonneg _)
    (intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ mul_nonneg hr.le (sq_nonneg _))
    (by positivity) fun γ hγ ↦ ?_
  have hintL : IntervalIntegrable
      (fun θ : ℝ ↦ 2 * γ * |r * (u (polarPt z r θ) * g (polarPt z r θ))|)
      volume 0 (2 * Real.pi) :=
    ((continuous_const.mul (hu_c.mul hg_c)).abs.const_mul (2 * γ)).intervalIntegrable _ _
  have hintR1 : IntervalIntegrable (fun θ : ℝ ↦ γ ^ 2 * (r * u (polarPt z r θ) ^ 2))
      volume 0 (2 * Real.pi) :=
    ((continuous_const.mul (hu_c.pow 2)).const_mul (γ ^ 2)).intervalIntegrable _ _
  have hintR2 : IntervalIntegrable (fun _ : ℝ ↦ r * M ^ 2) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hintL (hintR1.add hintR2) fun θ _ ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg hr.le]
      have h1 : |u (polarPt z r θ)| * |g (polarPt z r θ)| ≤ |u (polarPt z r θ)| * M :=
        mul_le_mul_of_nonneg_left (hg_bdd _ (hsph_mem θ)) (abs_nonneg _)
      have h2 : 2 * (γ * |u (polarPt z r θ)|) * M ≤ (γ * |u (polarPt z r θ)|) ^ 2 + M ^ 2 := by
        nlinarith [sq_nonneg (γ * |u (polarPt z r θ)| - M)]
      rw [mul_pow, sq_abs] at h2
      have h1r := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * γ * r)
      have h2r := mul_le_mul_of_nonneg_left h2 hr.le
      ring_nf at h1r h2r ⊢; linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hintR1 hintR2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hmono
  simp only [sub_zero, smul_eq_mul] at hmono
  have habs := mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun θ : ℝ ↦ r * (u (polarPt z r θ) * g (polarPt z r θ)))
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    (by positivity : 0 ≤ 2 * γ)
  rw [← mul_assoc (2 * Real.pi) r (M ^ 2)] at hmono; linarith

/-- **Proposition 5.7 (`prop12`, lines 1004–1018 of `holder1906.tex`)**: there exists a
universal constant `C > 0` such that for every circularly perforated domain `E : HoledDomain`,
every continuous boundary datum `g` on `∂E`, and every zero-mean classical Neumann solution `u` on
`E`, `∫_E ‖u‖ ≤ C * B(E) * ‖g‖_{∞(∂E)}`. -/
theorem neumann_holed_l1_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : HoledDomain) {g u : R2 → ℝ},
      ContinuousOn g E.boundary →
      IsNeumannSolution E g u →
      ∫ x in E.domain, ‖u x‖ ≤ C * E.geomConstantB * supNormOn g E.boundary := by
  refine ⟨8 * (2 * Real.pi) ^ ((1 : ℝ) / 2), by positivity [Real.pi_pos], ?_⟩
  intro E g u hg hu
  obtain ⟨_, hc2, hmean, _, _, _⟩ := (isNeumannSolution_iff E g u).mp hu
  let V := volume.real E.domain; have hV_pos : 0 < V := holedDomain_volume_pos E
  let CP := E.poincareConstant; have hCP_nonneg : 0 ≤ CP := E.poincareConstant_nonneg
  let D := ∫ x in E.domain, ‖fderiv ℝ u x‖ ^ 2
  have hD_nonneg : 0 ≤ D := setIntegral_nonneg (measurableSet_holedDomain E) fun _ _ ↦ sq_nonneg _
  let U2 := ∫ x in E.domain, u x ^ 2
  have hU2_nonneg : 0 ≤ U2 := setIntegral_nonneg (measurableSet_holedDomain E) fun _ _ ↦ sq_nonneg _
  let M := supNormOn g E.boundary
  have hM_nonneg : 0 ≤ M := supNormOn_nonneg (holedDomain_boundary_nonempty E)
  have hg_bdd : ∀ y ∈ E.boundary, |g y| ≤ M := fun y hy ↦ by
    rw [← Real.norm_eq_abs]
    exact norm_le_supNormOn ((isCompact_holedDomain_boundary E).image_of_continuousOn
      hg.norm).bddAbove hy
  have hs0_sub : Metric.sphere E.z₀ E.r₀ ⊆ E.boundary := fun y hy ↦ by
    rw [E.boundary_def]; exact Or.inl hy
  have hsk_sub : ∀ k : Fin E.n, Metric.sphere (E.z k) (E.r k) ⊆ E.boundary := fun k y hy ↦ by
    rw [E.boundary_def]; exact Or.inr (mem_iUnion.mpr ⟨k, hy⟩)
  have hint_u2 : IntegrableOn (fun x ↦ u x ^ 2) E.domain :=
    ((hc2.continuousOn.pow 2).integrableOn_compact
      (isCompact_closure_holedDomain E)).mono_set subset_closure
  have hint_du2 := integrableOn_fderiv_norm_sq (hc2.of_le (by norm_num))
  have hl1_le_l2 : ∫ x in E.domain, ‖u x‖ ≤ Real.sqrt V * Real.sqrt U2 := by
    rw [mul_comm]; refine le_sqrt_mul_of_amgm
      (setIntegral_nonneg (measurableSet_holedDomain E) fun _ _ ↦ norm_nonneg _)
      hU2_nonneg hV_pos.le fun γ hγ ↦ ?_
    have hint_u : IntegrableOn (fun x ↦ ‖u x‖) E.domain :=
      (hc2.continuousOn.norm.integrableOn_compact
        (isCompact_closure_holedDomain E)).mono_set subset_closure
    have hfin : volume E.domain ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (holedDomain_domain_subset_ball E))
    have hint_1 : IntegrableOn (fun _ : R2 ↦ (1 : ℝ)) E.domain :=
      integrableOn_const (C := (1 : ℝ)) (hs := hfin)
    have hmono := setIntegral_mono_on (hint_u.const_mul (2 * γ))
      ((hint_u2.const_mul (γ ^ 2)).add hint_1) (measurableSet_holedDomain E) fun x _ ↦ by
        simp only [Pi.add_apply]
        have h1 : 2 * (γ * ‖u x‖) ≤ (γ * ‖u x‖) ^ 2 + 1 := by
          nlinarith [sq_nonneg (γ * ‖u x‖ - 1)]
        rw [mul_pow, Real.norm_eq_abs, sq_abs] at h1; rw [Real.norm_eq_abs]; linarith
    simp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add (hint_u2.const_mul (γ ^ 2)) hint_1,
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_one] at hmono
    dsimp only [V, U2]; linarith
  have hpoinc : U2 ≤ CP ^ 2 * D := poincare_l2_le_of_zero_mean (hc2.of_le (by norm_num)) hmean
  let B0 := E.d ^ (-(1 : ℝ) / 2) * CP + E.d ^ ((1 : ℝ) / 2)
  have hB0_nonneg : 0 ≤ B0 := by dsimp only [B0]; positivity [E.hd_pos]
  have hB0_sq : (16 / E.d) * U2 + 2 * E.d * D ≤ 16 * B0 ^ 2 * D := by
    have hd16 : 0 ≤ 16 / E.d := by positivity [E.hd_pos]
    have h1 : (16 / E.d) * U2 + 2 * E.d * D ≤ (16 / E.d) * (CP ^ 2 * D) + 2 * E.d * D := by gcongr
    have hB0_exp : B0 ^ 2 = E.d⁻¹ * CP ^ 2 +
        2 * (E.d ^ (-(1 : ℝ) / 2) * E.d ^ ((1 : ℝ) / 2)) * CP + E.d := by
      dsimp only [B0]; rw [add_sq, mul_pow, rpow_neg_half_sq E.hd_pos, rpow_half_sq E.hd_pos.le]
      ring
    have hprod1 : E.d ^ (-(1 : ℝ) / 2) * E.d ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add E.hd_pos]; norm_num
    rw [hprod1, mul_one] at hB0_exp; rw [div_eq_mul_inv] at h1 ⊢
    nlinarith [E.hd_pos, hCP_nonneg, hD_nonneg]
  let Tout := circleFlux (fun y ↦ u y ^ 2) E.z₀ E.r₀
  have hTout_nonneg : 0 ≤ Tout := by
    dsimp only [Tout]; rw [circleFlux_eq_polar (fun y ↦ u y ^ 2)]
    exact intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
      mul_nonneg E.r₀_pos.le (sq_nonneg _)
  have hTout_le : Tout ≤ 16 * B0 ^ 2 * D := by
    have htr := annulus_trace_l2_bound_of_contDiffOn (z := E.z₀) (ρ₁ := E.r₀ - E.d / 2)
      (ρ₂ := E.r₀) (by linarith [E.hd_pos, E.hr₀_ge]) (by linarith [E.hd_pos])
      ((hc2.of_le (by norm_num)).mono (closedHalfOuterCollar_subset_closure E)) (Or.inr rfl)
    rw [sub_sub_cancel, show 8 / (E.d / 2) = 16 / E.d by ring,
      show 4 * (E.d / 2) = 2 * E.d by ring] at htr
    have hd16 : 0 ≤ 16 / E.d := by positivity [E.hd_pos]
    have hd2 : 0 ≤ 2 * E.d := by positivity [E.hd_pos]
    have hm1 := setIntegral_mono_set hint_u2 (ae_of_all _ fun _ ↦ sq_nonneg _)
      (holedDomain_half_outer_collar_subset E).eventuallySubset
    have hm2 := setIntegral_mono_set hint_du2 (ae_of_all _ fun _ ↦ sq_nonneg _)
      (holedDomain_half_outer_collar_subset E).eventuallySubset
    exact (htr.trans (by gcongr)).trans hB0_sq
  let Tin : Fin E.n → ℝ := fun k ↦ circleFlux (fun y ↦ u y ^ 2) (E.z k) (E.r k)
  have hTin_nonneg : ∀ k : Fin E.n, 0 ≤ Tin k := fun k ↦ by
    dsimp only [Tin]; rw [circleFlux_eq_polar (fun y ↦ u y ^ 2)]
    exact intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
      mul_nonneg (E.r_pos k).le (sq_nonneg _)
  have hTin_sum_le : ∑ k : Fin E.n, Tin k ≤ 16 * B0 ^ 2 * D := by
    have hterm : ∀ k : Fin E.n, Tin k ≤ (16 / E.d) * (∫ x in innerHalfCollar E k, u x ^ 2) +
          2 * E.d * (∫ x in innerHalfCollar E k, ‖fderiv ℝ u x‖ ^ 2) := fun k ↦ by
      have htr := annulus_trace_l2_bound_of_contDiffOn (z := E.z k) (ρ₁ := E.r k)
        (ρ₂ := E.r k + E.d / 2) (E.r_pos k) (by linarith [E.hd_pos])
        ((hc2.of_le (by norm_num)).mono (closedHalfInnerCollar_subset_closure E k)) (Or.inl rfl)
      rw [add_sub_cancel_left, show 8 / (E.d / 2) = 16 / E.d by ring,
        show 4 * (E.d / 2) = 2 * E.d by ring] at htr; exact htr
    have hsum1 : ∑ k : Fin E.n, Tin k ≤
        (16 / E.d) * (∑ k : Fin E.n, ∫ x in innerHalfCollar E k, u x ^ 2) +
          2 * E.d * (∑ k : Fin E.n, ∫ x in innerHalfCollar E k, ‖fderiv ℝ u x‖ ^ 2) :=
      (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
    have hunion_sub : (⋃ k ∈ (Finset.univ : Finset (Fin E.n)), innerHalfCollar E k) ⊆ E.domain := by
      intro x hx; simp only [Finset.mem_univ, mem_iUnion, exists_prop, true_and] at hx
      obtain ⟨k, hxk⟩ := hx; exact holedDomain_half_inner_collar_subset E k hxk
    have hdisj_on : ((Finset.univ : Finset (Fin E.n)) : Set (Fin E.n)).PairwiseDisjoint
        (innerHalfCollar E) := fun _ _ _ _ hij ↦ holedDomain_half_inner_collars_disjoint E hij
    have hu_union : (∑ k : Fin E.n, ∫ x in innerHalfCollar E k, u x ^ 2) ≤ U2 := by
      rw [← integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_annulusSet _ _ _) hdisj_on
        (fun k _ ↦ hint_u2.mono_set (holedDomain_half_inner_collar_subset E k))]
      exact setIntegral_mono_set hint_u2 (ae_of_all _ fun _ ↦ sq_nonneg _)
        hunion_sub.eventuallySubset
    have hdu_union : (∑ k : Fin E.n, ∫ x in innerHalfCollar E k, ‖fderiv ℝ u x‖ ^ 2) ≤ D := by
      rw [← integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_annulusSet _ _ _) hdisj_on
        (fun k _ ↦ hint_du2.mono_set (holedDomain_half_inner_collar_subset E k))]
      exact setIntegral_mono_set hint_du2 (ae_of_all _ fun _ ↦ sq_nonneg _)
        hunion_sub.eventuallySubset
    have hd16 : 0 ≤ 16 / E.d := by positivity [E.hd_pos]
    have hd2 : 0 ≤ 2 * E.d := by positivity [E.hd_pos]
    exact (hsum1.trans (by gcongr)).trans hB0_sq
  have hflux_out := boundary_flux_abs_le (z := E.z₀) (r := E.r₀) (M := M)
    E.r₀_pos hM_nonneg
    (hc2.continuousOn.mono (sphere_outer_subset_closure_holedDomain E))
    (hg.mono hs0_sub) (fun y hy ↦ hg_bdd y (hs0_sub hy))
  have hflux_in : ∀ k : Fin E.n, |circleFlux (fun y ↦ u y * g y) (E.z k) (E.r k)| ≤
      Real.sqrt (Tin k) * (Real.sqrt (2 * Real.pi * E.r k) * M) := fun k ↦
    boundary_flux_abs_le (z := E.z k) (r := E.r k) (M := M)
      (E.r_pos k) hM_nonneg
      (hc2.continuousOn.mono (sphere_inner_subset_closure_holedDomain E k))
      (hg.mono (hsk_sub k)) (fun y hy ↦ hg_bdd y (hsk_sub k hy))
  have hcs_fin : ∑ k : Fin E.n, Real.sqrt (Tin k) * (Real.sqrt (2 * Real.pi * E.r k) * M) ≤
      Real.sqrt (∑ k : Fin E.n, Tin k) * (Real.sqrt (∑ k : Fin E.n, 2 * Real.pi * E.r k) * M) := by
    have hcs0 : ∑ k : Fin E.n, Real.sqrt (Tin k) * Real.sqrt (2 * Real.pi * E.r k) ≤
        Real.sqrt (∑ k : Fin E.n, Tin k) * Real.sqrt (∑ k : Fin E.n, 2 * Real.pi * E.r k) := by
      refine le_sqrt_mul_of_amgm
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Finset.sum_nonneg fun k _ ↦ hTin_nonneg k)
        (Finset.sum_nonneg fun k _ ↦ by have := E.r_pos k; positivity [Real.pi_pos]) fun γ hγ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have ha2 := Real.sq_sqrt (hTin_nonneg k)
      have hb2 : Real.sqrt (2 * Real.pi * E.r k) ^ 2 = 2 * Real.pi * E.r k := by
        have := E.r_pos k; exact Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (γ * Real.sqrt (Tin k) - Real.sqrt (2 * Real.pi * E.r k))]
    calc ∑ k : Fin E.n, Real.sqrt (Tin k) * (Real.sqrt (2 * Real.pi * E.r k) * M)
        = (∑ k : Fin E.n, Real.sqrt (Tin k) * Real.sqrt (2 * Real.pi * E.r k)) * M := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (Real.sqrt (∑ k : Fin E.n, Tin k) *
            Real.sqrt (∑ k : Fin E.n, 2 * Real.pi * E.r k)) * M :=
          mul_le_mul_of_nonneg_right hcs0 hM_nonneg
      _ = Real.sqrt (∑ k : Fin E.n, Tin k) *
            (Real.sqrt (∑ k : Fin E.n, 2 * Real.pi * E.r k) * M) := by ring
  let K := 4 * Real.sqrt (2 * Real.pi) * B0 * Real.sqrt E.n * Real.sqrt E.r₀ * M
  have hD_le : D ≤ (2 * K) * Real.sqrt D := by
    have hD_abs : D ≤ |circleFlux (fun y ↦ u y * g y) E.z₀ E.r₀| +
        ∑ k : Fin E.n, |circleFlux (fun y ↦ u y * g y) (E.z k) (E.r k)| := by
      have h1 : D ≤ |D| := le_abs_self D
      conv_rhs at h1 => dsimp only [D]; rw [neumann_energy_identity hu]
      exact h1.trans ((abs_sub _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _))
    have hsqrt16 : Real.sqrt (16 * B0 ^ 2 * D) = 4 * B0 * Real.sqrt D := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_sq hB0_nonneg]
    have hTout_r := (Real.sqrt_le_sqrt hTout_le).trans_eq hsqrt16
    have hTin_r := (Real.sqrt_le_sqrt hTin_sum_le).trans_eq hsqrt16
    have hn_ge1 : (1 : ℝ) ≤ Real.sqrt E.n := Real.one_le_sqrt.mpr (by exact_mod_cast E.hn_pos)
    have hr₀_nn : 0 ≤ E.r₀ := E.r₀_pos.le
    have h2pi_r₀ : Real.sqrt (2 * Real.pi * E.r₀) = Real.sqrt (2 * Real.pi) * Real.sqrt E.r₀ :=
      Real.sqrt_mul (by positivity) _
    have hrad_sum : ∑ k : Fin E.n, 2 * Real.pi * E.r k ≤ (E.n : ℝ) * (2 * Real.pi * E.r₀) := by
      calc ∑ k : Fin E.n, 2 * Real.pi * E.r k ≤ ∑ _k : Fin E.n, 2 * Real.pi * E.r₀ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk : E.r k ≤ E.r₀ := by
              linarith [holedDomain_center_dist_le E k, E.hd_pos,
                dist_nonneg (x := E.z k) (y := E.z₀)]
            gcongr
        _ = (E.n : ℝ) * (2 * Real.pi * E.r₀) := by simp
    have hrad_r : Real.sqrt (∑ k : Fin E.n, 2 * Real.pi * E.r k) ≤
        Real.sqrt (2 * Real.pi) * Real.sqrt E.n * Real.sqrt E.r₀ := by
      calc Real.sqrt (∑ k : Fin E.n, 2 * Real.pi * E.r k)
          ≤ Real.sqrt ((E.n : ℝ) * (2 * Real.pi * E.r₀)) := Real.sqrt_le_sqrt hrad_sum
        _ = Real.sqrt (2 * Real.pi) * Real.sqrt E.n * Real.sqrt E.r₀ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), h2pi_r₀]; ring
    have hterm1 : Real.sqrt Tout * (Real.sqrt (2 * Real.pi * E.r₀) * M) ≤ K * Real.sqrt D := by
      calc Real.sqrt Tout * (Real.sqrt (2 * Real.pi * E.r₀) * M)
          ≤ (4 * B0 * Real.sqrt D) * (Real.sqrt (2 * Real.pi) * Real.sqrt E.r₀ * M) := by
            rw [h2pi_r₀]; gcongr
        _ = (4 * Real.sqrt (2 * Real.pi) * B0 * 1 * Real.sqrt E.r₀ * M) * Real.sqrt D := by ring
        _ ≤ K * Real.sqrt D := by dsimp only [K]; gcongr
    have hrad_M_nn : 0 ≤ Real.sqrt (∑ k : Fin E.n, 2 * Real.pi * E.r k) * M :=
      mul_nonneg (Real.sqrt_nonneg _) hM_nonneg
    have hterm2 : Real.sqrt (∑ k : Fin E.n, Tin k) *
        (Real.sqrt (∑ k : Fin E.n, 2 * Real.pi * E.r k) * M) ≤ K * Real.sqrt D := by
      calc Real.sqrt (∑ k : Fin E.n, Tin k) * (Real.sqrt (∑ k : Fin E.n, 2 * Real.pi * E.r k) * M)
          ≤ (4 * B0 * Real.sqrt D) *
              (Real.sqrt (2 * Real.pi) * Real.sqrt E.n * Real.sqrt E.r₀ * M) := by gcongr
        _ = K * Real.sqrt D := by dsimp only [K]; ring
    calc D ≤ |circleFlux (fun y ↦ u y * g y) E.z₀ E.r₀| +
            ∑ k : Fin E.n, |circleFlux (fun y ↦ u y * g y) (E.z k) (E.r k)| := hD_abs
      _ ≤ Real.sqrt Tout * (Real.sqrt (2 * Real.pi * E.r₀) * M) +
            ∑ k : Fin E.n, Real.sqrt (Tin k) * (Real.sqrt (2 * Real.pi * E.r k) * M) :=
          add_le_add hflux_out (Finset.sum_le_sum fun k _ ↦ hflux_in k)
      _ ≤ Real.sqrt Tout * (Real.sqrt (2 * Real.pi * E.r₀) * M) +
            Real.sqrt (∑ k : Fin E.n, Tin k) *
              (Real.sqrt (∑ k : Fin E.n, 2 * Real.pi * E.r k) * M) :=
          add_le_add_right hcs_fin _
      _ ≤ (2 * K) * Real.sqrt D := by linarith
  have hD_half_le : Real.sqrt D ≤ 2 * K := by
    rcases eq_or_lt_of_le hD_nonneg with hD0 | hD_pos
    · rw [← hD0, Real.sqrt_zero]; dsimp only [K]; positivity
    · have hD_sq : D = Real.sqrt D * Real.sqrt D := (Real.mul_self_sqrt hD_nonneg).symm
      conv_lhs at hD_le => rw [hD_sq]
      exact le_of_mul_le_mul_right hD_le (Real.sqrt_pos.mpr hD_pos)
  have hU2_half_le : Real.sqrt U2 ≤ CP * Real.sqrt D :=
    (Real.sqrt_le_sqrt hpoinc).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
      hCP_nonneg])
  calc ∫ x in E.domain, ‖u x‖
      ≤ Real.sqrt V * Real.sqrt U2 := hl1_le_l2
    _ ≤ Real.sqrt V * (CP * Real.sqrt D) := by gcongr
    _ ≤ Real.sqrt V * (CP * (2 * K)) := by gcongr
    _ = (8 * (2 * Real.pi) ^ ((1 : ℝ) / 2)) * E.geomConstantB * M := by
        rw [E.geomConstantB_def]; dsimp only [K, V, CP, B0]
        rw [show (2 : ℝ) * Real.pi = Real.pi * 2 by ring]
        simp only [Real.sqrt_eq_rpow]; ring

end Papers.arxiv_1906_09110

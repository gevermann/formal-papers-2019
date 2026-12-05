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
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
public import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Section 5.1: Interior Harmonic Estimates and Annular Cutoff Laplacians

This module formalizes Section 5.1 ("Estimates in the interior of the domain", lines 791–839 of
`holder1906.tex`) and Lemma 5.5 (`lemma16`, lines 1073–1078) of Cañulef-Aguilar and Henao
(`arXiv:1906.09110`), proving interior `L∞` and Hölder derivative bounds for harmonic functions on
balls and annuli together with global `C^{0,α}(ℝ²)` estimates for the cutoff Laplacians `Δ(v ζ)`
(extended by zero outside `Ω`) near both inner and outer circular boundaries. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1906_09110.harmonic_ball_deriv_le_l1`: interior `L∞` bounds for all derivatives
  of a harmonic function on `B(x, d / 2)` in terms of its `L¹(B(x, d))` norm (Lemma 5.1,
  `harm reg`).
* `Papers.arxiv_1906_09110.harmonic_annulus_interior_holder`: interior `L∞` and `C^{0,α}` /
  `C^{1,α}` Hölder bounds on `Ω' = annulusSet 0 (R + d/3) (R + 2d/3)` in terms of `‖v‖_{L¹(Ω)}`
  (Proposition 5.1, `prop2`).
* `Papers.arxiv_1906_09110.cutoff_laplacian_holder_interior`: global `L∞` and `C^{0,α}` bounds
  for `Δ(v ζ)` extended by zero outside `Ω` for inner cutoffs (Lemma 5.2, `lemma1`).
* `Papers.arxiv_1906_09110.cutoff_laplacian_holder_exterior`: global `L∞` and `C^{0,α}` bounds
  for `Δ(v ζ)` extended by zero outside `Ω` for outer cutoffs (Lemma 5.5, `lemma16`).

## Source correspondence

* Section 5.1: Lemma 5.1 (`harm reg`, lines 793–801), Proposition 5.1 (`prop2`, lines 803–809),
  Lemma 5.2 (`lemma1`, lines 812–839).
* Section 5.4: Lemma 5.5 (`lemma16`, lines 1073–1078).
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal RealInnerProductSpace

/-! ### Scaling and Interior Harmonic Estimates (Lemma 5.1) -/

/-- Smoothness of a planar harmonic function of any finite order `k` on an open set. -/
theorem harmonicOnNhd_contDiffOn_nat (k : ℕ) :
    ∀ {v : EuclideanSpace ℝ (Fin 2) → ℝ} {s : Set (EuclideanSpace ℝ (Fin 2))},
      IsOpen s → HarmonicOnNhd v s → ContDiffOn ℝ k v s := by
  induction k with
  | zero => intro v s _ hv; exact hv.contDiffOn.of_le (by simp)
  | succ k ih =>
    intro v s hs hv
    rw [Nat.cast_add_one, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨hv.contDiffOn.differentiableOn (by norm_num), by simp, ?_⟩
    have heq : fderiv ℝ v = fun x ↦
        ∑ i : Fin 2, fderiv ℝ v x (EuclideanSpace.single i 1) • EuclideanSpace.proj i := by
      funext x; ext w
      have hw : w = ∑ i : Fin 2, (w i) • EuclideanSpace.single i (1 : ℝ) := by
        ext j; fin_cases j <;> simp [Fin.sum_univ_two]
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [heq]
    exact ContDiffOn.sum fun i _ ↦
      (ih hs (hv.fderiv_apply (EuclideanSpace.single i 1))).smul contDiffOn_const

private lemma iteratedFDeriv_fderiv_apply_nat (k : ℕ) :
    ∀ {v : EuclideanSpace ℝ (Fin 2) → ℝ} {s : Set (EuclideanSpace ℝ (Fin 2))},
      IsOpen s → HarmonicOnNhd v s →
      ∀ y ∈ s, ∀ (p : Fin k → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        (iteratedFDeriv ℝ k (fderiv ℝ v) y p) w =
          iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ v z w) y p := by
  induction k with
  | zero => intro v s _ _ y _ p w; simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro v s hs hv y hy p w
    have h1 := harmonicOnNhd_contDiffOn_nat (k + 2) hs hv
    rw [Nat.cast_add_one, contDiffOn_succ_iff_fderiv_of_isOpen hs] at h1
    have hcd := h1.2.2
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fderiv ℝ v)) y :=
      ((hcd y hy).contDiffAt (hs.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    have hdiff_w : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun z ↦ fderiv ℝ v z w)) y :=
      (((hcd.clm_apply contDiffOn_const) y hy).contDiffAt
        (hs.mem_nhds hy)).differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
    have heq_nhds : (fun z ↦ (iteratedFDeriv ℝ k (fderiv ℝ v) z (Fin.tail p)) w) =ᶠ[𝓝 y]
        fun z ↦ iteratedFDeriv ℝ k (fun u ↦ fderiv ℝ v u w) z (Fin.tail p) := by
      filter_upwards [hs.mem_nhds hy] with z hz; exact ih hs hv z hz (Fin.tail p) w
    let ev_p := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (Fin.tail p)
    let ev_pw := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2)) ℝ
      (Fin.tail p)
    have hA := ((ContinuousLinearMap.apply ℝ ℝ w).comp ev_p).hasFDerivAt.comp y hdiff.hasFDerivAt
    have hB := ev_pw.hasFDerivAt.comp y hdiff_w.hasFDerivAt
    exact DFunLike.congr_fun ((hA.congr_of_eventuallyEq heq_nhds.symm).unique hB) (p 0)

private lemma map_smul_volume_fin2 {d : ℝ} (hd : 0 < d) :
    Measure.map (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ d • ζ)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal ((d ^ 2)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  rw [Measure.map_addHaar_smul volume hd.ne', finrank_euclideanSpace_fin,
    abs_inv, abs_of_pos (pow_pos hd 2)]

private lemma preimage_add_smul_ball (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : 0 < d) (r : ℝ) :
    (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ x + d • ζ) ⁻¹' Metric.ball x (d * r) =
      Metric.ball 0 r := by
  ext ζ; simp [norm_smul, Real.norm_of_nonneg hd.le, mul_lt_mul_iff_right₀ hd]

private lemma setIntegral_ball_rescale (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : 0 < d)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ z in Metric.ball x d, g z = d ^ 2 * ∫ ζ in Metric.ball 0 1, g (x + d • ζ) := by
  have hshift : ∫ z in Metric.ball x d, g z = ∫ z in Metric.ball 0 d, g (x + z) := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self (fun z ↦ (Metric.ball x d).indicator g z) x]
    exact integral_congr_ae (.of_forall fun z ↦ by simp [indicator])
  rw [hshift]
  have hemb : MeasurableEmbedding (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ d • ζ) :=
    (Homeomorph.smulOfNeZero d hd.ne').measurableEmbedding
  have hpre : (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ d • ζ) ⁻¹' Metric.ball 0 d = Metric.ball 0 1 := by
    simpa using preimage_add_smul_ball 0 hd 1
  have hmap := hemb.setIntegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (fun w ↦ g (x + w)) (Metric.ball 0 d)
  rw [map_smul_volume_fin2 hd, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hpre] at hmap
  calc ∫ z in Metric.ball 0 d, g (x + z)
      = d ^ 2 * ((d ^ 2)⁻¹ * ∫ z in Metric.ball 0 d, g (x + z)) := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hd.ne'), one_mul]
    _ = d ^ 2 * ∫ ζ in Metric.ball 0 1, g (x + d • ζ) := by rw [hmap]

private lemma integrableOn_ball_rescale (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : 0 < d)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv_int : IntegrableOn v (Metric.ball x d)) :
    IntegrableOn (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ v (x + d • ζ)) (Metric.ball 0 1) := by
  have hshift : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ v (x + z)) (Metric.ball 0 d) := by
    rw [← integrable_indicator_iff measurableSet_ball]
    exact ((hv_int.integrable_indicator measurableSet_ball).comp_add_left x).congr
      (.of_forall fun z ↦ by simp [indicator])
  have hemb : MeasurableEmbedding (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ d • ζ) :=
    (Homeomorph.smulOfNeZero d hd.ne').measurableEmbedding
  have hpre : (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ d • ζ) ⁻¹' Metric.ball 0 d = Metric.ball 0 1 := by
    simpa using preimage_add_smul_ball 0 hd 1
  rw [← hpre]
  change IntegrableOn ((fun z ↦ v (x + z)) ∘ fun ζ ↦ d • ζ) ((fun ζ ↦ d • ζ) ⁻¹' Metric.ball 0 d)
  rw [← hemb.integrableOn_map_iff, map_smul_volume_fin2 hd, IntegrableOn, Measure.restrict_smul]
  exact hshift.smul_measure ENNReal.ofReal_ne_top

private lemma harmonic_ball_norm_and_fderiv_le_of_ratio {r : ℝ} (hr1 : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ}, 0 < d →
      ∀ {v : EuclideanSpace ℝ (Fin 2) → ℝ}, HarmonicOnNhd v (Metric.ball x d) →
        IntegrableOn v (Metric.ball x d) →
        ∀ y ∈ Metric.closedBall x (r * d),
          ‖v y‖ ≤ C * d ^ (-2 : ℝ) * ∫ z in Metric.ball x d, ‖v z‖ ∧
          ‖fderiv ℝ v y‖ ≤ C * d ^ (-3 : ℝ) * ∫ z in Metric.ball x d, ‖v z‖ := by
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
      (F := ℝ) (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (0 : EuclideanSpace ℝ (Fin 2)) hr1
  refine ⟨max (C₀ : ℝ) 1, by positivity, fun x {d} hd {v} hv hv_int y hy ↦ ?_⟩
  have hC_ge : (C₀ : ℝ) ≤ max (C₀ : ℝ) 1 := le_max_left _ _
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun ζ ↦ v (x + d • ζ)
  have hw_harm : HarmonicOnNhd w (Metric.ball 0 1) := by
    rw [← show (fun ζ ↦ x + d • ζ) ⁻¹' Metric.ball x d = Metric.ball 0 1 by
      simpa using preimage_add_smul_ball x hd 1]
    exact (TauCeti.harmonicOnNhd_comp_const_add_smul_iff x hd.ne').2 hv
  let ζ : EuclideanSpace ℝ (Fin 2) := d⁻¹ • (y - x)
  have hy_eq : x + d • ζ = y := by simp [ζ, smul_smul, mul_inv_cancel₀ hd.ne']
  have hζ_mem : ζ ∈ Metric.closedBall 0 r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_le_iff₀ hd]
    rw [Metric.mem_closedBall, dist_eq_norm] at hy; linarith
  obtain ⟨hval, hder⟩ := hC₀ hw_harm (integrableOn_ball_rescale x hd hv_int) ζ hζ_mem
  have hint_eq : ∫ u in Metric.ball 0 1, ‖w u‖ = d ^ (-2 : ℝ) * ∫ z in Metric.ball x d, ‖v z‖ := by
    have hpow : d ^ (-2 : ℝ) * d ^ 2 = 1 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd.le, Real.rpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero 2 hd.ne')]
    rw [setIntegral_ball_rescale x hd (fun z ↦ ‖v z‖), ← mul_assoc, hpow, one_mul]
  have hI_nn : 0 ≤ ∫ z in Metric.ball x d, ‖v z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  constructor
  · calc ‖v y‖ = ‖w ζ‖ := by simp [w, hy_eq]
      _ ≤ (C₀ : ℝ) * ∫ u in Metric.ball 0 1, ‖w u‖ := hval
      _ = (C₀ : ℝ) * d ^ (-2 : ℝ) * ∫ z in Metric.ball x d, ‖v z‖ := by rw [hint_eq]; ring
      _ ≤ max (C₀ : ℝ) 1 * d ^ (-2 : ℝ) * ∫ z in Metric.ball x d, ‖v z‖ := by gcongr
  · have hv_diff : DifferentiableAt ℝ v (x + d • ζ) :=
      (hv (x + d • ζ)
        (Metric.closedBall_subset_ball (by nlinarith) (hy_eq ▸ hy))).1.differentiableAt
        (by norm_num)
    have hchain : fderiv ℝ w ζ = d • fderiv ℝ v y := by
      have hin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ x + d • u)
          (d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ζ := by
        simpa using ((hasFDerivAt_id ζ).const_smul d).const_add x
      have h2 : HasFDerivAt w ((fderiv ℝ v (x + d • ζ)).comp
          (d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) ζ :=
        hv_diff.hasFDerivAt.comp ζ hin
      rw [h2.fderiv, hy_eq]; ext u; simp
    have hmul : d * ‖fderiv ℝ v y‖ ≤ (C₀ : ℝ) * (d ^ (-2 : ℝ) * ∫ z in Metric.ball x d, ‖v z‖) := by
      rw [← hint_eq, ← Real.norm_of_nonneg hd.le, ← norm_smul, ← hchain]; exact hder
    have hd_pow : d⁻¹ * d ^ (-2 : ℝ) = d ^ (-3 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hd]; norm_num
    calc ‖fderiv ℝ v y‖ = d⁻¹ * (d * ‖fderiv ℝ v y‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
      _ ≤ d⁻¹ * ((C₀ : ℝ) * (d ^ (-2 : ℝ) * ∫ z in Metric.ball x d, ‖v z‖)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hd.le)
      _ = (C₀ : ℝ) * d ^ (-3 : ℝ) * ∫ z in Metric.ball x d, ‖v z‖ := by rw [← hd_pow]; ring
      _ ≤ max (C₀ : ℝ) 1 * d ^ (-3 : ℝ) * ∫ z in Metric.ball x d, ‖v z‖ := by gcongr

/-- **Lemma 5.1 (`harm reg`)**: Interior `L∞` bounds for all derivatives of a harmonic function on
`B(x, d/2)` in terms of its `L¹(B(x, d))` norm. -/
theorem harmonic_ball_deriv_le_l1 (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ}, 0 < d →
      ∀ {v : EuclideanSpace ℝ (Fin 2) → ℝ},
        HarmonicOnNhd v (Metric.ball x d) → IntegrableOn v (Metric.ball x d) →
        ∀ y ∈ Metric.closedBall x (d / 2),
          ‖iteratedFDeriv ℝ k v y‖ ≤ C * d ^ (-(2 : ℝ) - k) * ∫ z in Metric.ball x d, ‖v z‖ := by
  induction k with
  | zero =>
    obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
      harmonic_ball_norm_and_fderiv_le_of_ratio (r := 1 / 2) (by norm_num)
    refine ⟨C₀, hC₀_pos, fun x {d} hd {v} hv hv_int y hy ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero]
    exact (hC₀ x hd hv hv_int y (by rwa [one_div, inv_mul_eq_div])).1
  | succ k ih =>
    obtain ⟨C_k, hCk_pos, hCk⟩ := ih
    obtain ⟨C₁, _, hC₁⟩ := harmonic_ball_norm_and_fderiv_le_of_ratio (r := 3 / 4) (by norm_num)
    let C_vol : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    have hCvol_eq : C_vol = Real.pi := by
      simp [C_vol, Measure.real, EuclideanSpace.volume_ball_fin_two,
        ENNReal.toReal_ofReal Real.pi_nonneg]
    have hCvol_pos : 0 < C_vol := by rw [hCvol_eq]; exact Real.pi_pos
    refine ⟨2 * C_k * 4 ^ ((2 : ℝ) + k) * C_vol * C₁, by positivity,
      fun x {d} hd {v} hv hv_int y hy ↦ ?_⟩
    have hy_dist : dist y x ≤ d / 2 := Metric.mem_closedBall.mp hy
    have hsub_small : Metric.closedBall y (d / 4) ⊆ Metric.closedBall x ((3 / 4 : ℝ) * d) :=
      fun z hz ↦ Metric.mem_closedBall.mpr
        (by linarith [Metric.mem_closedBall.mp hz, dist_triangle z y x])
    have hsub_ball : Metric.ball y (d / 4) ⊆ Metric.ball x d :=
      fun z hz ↦ Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hz, dist_triangle z y x])
    have hv_fderiv_cont : ContinuousOn (fderiv ℝ v) (Metric.ball x d) :=
      hv.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
    let v_dir : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i z ↦ fderiv ℝ v z (e i)
    set M_step : ℝ := C_k * 4 ^ ((2 : ℝ) + k) * C_vol * C₁ * d ^ (-(2 : ℝ) - (k + 1 : ℕ)) *
      ∫ z in Metric.ball x d, ‖v z‖
    have hv_dir_bound : ∀ i : Fin 2, ‖iteratedFDeriv ℝ k (v_dir i) y‖ ≤ M_step := fun i ↦ by
      have hv_i_cont : ContinuousOn (v_dir i) (Metric.closedBall y (d / 4)) :=
        (hv_fderiv_cont.clm_apply continuousOn_const).mono
          (hsub_small.trans (Metric.closedBall_subset_ball (by linarith)))
      have hv_i_int : IntegrableOn (v_dir i) (Metric.ball y (d / 4)) :=
        (hv_i_cont.integrableOn_compact (isCompact_closedBall y (d / 4))).mono_set
          Metric.ball_subset_closedBall
      have hstep := hCk y (by positivity : 0 < d / 4) ((hv.fderiv_apply (e i)).mono hsub_ball)
        hv_i_int y (Metric.mem_closedBall_self (by positivity))
      have hpoint : ∀ z ∈ Metric.ball y (d / 4), ‖v_dir i z‖ ≤
          C₁ * d ^ (-3 : ℝ) * ∫ ζ in Metric.ball x d, ‖v ζ‖ := fun z hz ↦ by
        calc ‖v_dir i z‖ ≤ ‖fderiv ℝ v z‖ * ‖e i‖ := (fderiv ℝ v z).le_opNorm (e i)
          _ = ‖fderiv ℝ v z‖ := by simp [e, PiLp.norm_single]
          _ ≤ C₁ * d ^ (-3 : ℝ) * ∫ ζ in Metric.ball x d, ‖v ζ‖ :=
              (hC₁ x hd hv hv_int z (hsub_small (Metric.ball_subset_closedBall hz))).2
      have hvol_small : volume.real (Metric.ball y (d / 4)) ≤ C_vol * d ^ 2 := by
        rw [hCvol_eq]; simp [Measure.real, EuclideanSpace.volume_ball_fin_two,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ d / 4), ENNReal.toReal_ofReal Real.pi_nonneg]
        nlinarith [sq_nonneg d]
      have hint_i : ∫ z in Metric.ball y (d / 4), ‖v_dir i z‖ ≤
          C_vol * C₁ * d ^ (-1 : ℝ) * ∫ ζ in Metric.ball x d, ‖v ζ‖ := by
        have hI_nn : 0 ≤ ∫ ζ in Metric.ball x d, ‖v ζ‖ := integral_nonneg fun _ ↦ norm_nonneg _
        calc ∫ z in Metric.ball y (d / 4), ‖v_dir i z‖
            ≤ ∫ _ in Metric.ball y (d / 4), (C₁ * d ^ (-3 : ℝ) * ∫ ζ in Metric.ball x d, ‖v ζ‖) :=
              setIntegral_mono_on hv_i_int.norm (integrableOn_const measure_ball_lt_top.ne)
                measurableSet_ball hpoint
          _ = volume.real (Metric.ball y (d / 4)) *
                (C₁ * d ^ (-3 : ℝ) * ∫ ζ in Metric.ball x d, ‖v ζ‖) := by simp [Measure.real]
          _ ≤ (C_vol * d ^ 2) * (C₁ * d ^ (-3 : ℝ) * ∫ ζ in Metric.ball x d, ‖v ζ‖) := by gcongr
          _ = C_vol * C₁ * (d ^ (2 : ℝ) * d ^ (-3 : ℝ)) * ∫ ζ in Metric.ball x d, ‖v ζ‖ := by
              rw [Real.rpow_two]; ring
          _ = C_vol * C₁ * d ^ (-1 : ℝ) * ∫ ζ in Metric.ball x d, ‖v ζ‖ := by
              rw [← Real.rpow_add hd]; norm_num
      have hd4_pow : (d / 4) ^ (-(2 : ℝ) - k) * d ^ (-1 : ℝ) =
          4 ^ ((2 : ℝ) + k) * d ^ (-(2 : ℝ) - (k + 1 : ℕ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hd.le (by positivity : 0 ≤ (4 : ℝ)⁻¹),
          Real.inv_rpow (by positivity : (0 : ℝ) ≤ 4),
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4), neg_sub, sub_neg_eq_add,
          mul_comm (d ^ _), mul_assoc, ← Real.rpow_add hd]
        congr 2 <;> (push_cast; ring)
      calc ‖iteratedFDeriv ℝ k (v_dir i) y‖
          ≤ C_k * (d / 4) ^ (-(2 : ℝ) - k) * ∫ z in Metric.ball y (d / 4), ‖v_dir i z‖ := hstep
        _ ≤ C_k * (d / 4) ^ (-(2 : ℝ) - k) *
              (C_vol * C₁ * d ^ (-1 : ℝ) * ∫ ζ in Metric.ball x d, ‖v ζ‖) :=
            mul_le_mul_of_nonneg_left hint_i
              (mul_nonneg hCk_pos.le (Real.rpow_nonneg (by positivity) _))
        _ = M_step := by
            calc C_k * (d / 4) ^ (-(2 : ℝ) - k) *
                  (C_vol * C₁ * d ^ (-1 : ℝ) * ∫ ζ in Metric.ball x d, ‖v ζ‖)
                = C_k * C_vol * C₁ * ((d / 4) ^ (-(2 : ℝ) - k) * d ^ (-1 : ℝ)) *
                    ∫ ζ in Metric.ball x d, ‖v ζ‖ := by ring
              _ = _ := by rw [hd4_pow]; dsimp only [M_step]; ring
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    have hy_open : y ∈ Metric.ball x d := Metric.closedBall_subset_ball (by linarith) hy
    have hmlast : m (Fin.last k) = ∑ i : Fin 2, (m (Fin.last k) i) • e i := by
      ext j; fin_cases j <;> simp [e, Fin.sum_univ_two]
    have hsplit : iteratedFDeriv ℝ (k + 1) v y m =
        ∑ i : Fin 2, (m (Fin.last k) i) * iteratedFDeriv ℝ k (v_dir i) y (Fin.init m) := by
      rw [iteratedFDeriv_succ_apply_right,
        iteratedFDeriv_fderiv_apply_nat k isOpen_ball hv y hy_open (Fin.init m) (m (Fin.last k))]
      have hlin : (fun z ↦ fderiv ℝ v z (m (Fin.last k))) =
          (fun z ↦ (m (Fin.last k) 0) • v_dir 0 z) +
            (fun z ↦ (m (Fin.last k) 1) • v_dir 1 z) := by
        funext z; conv_lhs => rw [hmlast]
        simp [v_dir, Fin.sum_univ_two, map_add, map_smul, smul_eq_mul]
      have hcd_i (i : Fin 2) : ContDiffAt ℝ k (v_dir i) y :=
        ((harmonicOnNhd_contDiffOn_nat k isOpen_ball (hv.fderiv_apply (e i))) y hy_open).contDiffAt
          (isOpen_ball.mem_nhds hy_open)
      rw [hlin, iteratedFDeriv_add_apply ((hcd_i 0).const_smul _) ((hcd_i 1).const_smul _),
        add_apply, Fin.sum_univ_two, iteratedFDeriv_const_smul_apply' (hcd_i 0),
        iteratedFDeriv_const_smul_apply' (hcd_i 1)]
      simp [smul_eq_mul]
    rw [hsplit]
    have hprod_split : ∏ j : Fin (k + 1), ‖m j‖ =
        (∏ j : Fin k, ‖Fin.init m j‖) * ‖m (Fin.last k)‖ :=
      Fin.prod_univ_castSucc fun j ↦ ‖m j‖
    calc ‖∑ i : Fin 2, (m (Fin.last k) i) * iteratedFDeriv ℝ k (v_dir i) y (Fin.init m)‖
        ≤ ∑ i : Fin 2, ‖(m (Fin.last k) i) * iteratedFDeriv ℝ k (v_dir i) y (Fin.init m)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin 2, M_step * ((∏ j : Fin k, ‖Fin.init m j‖) * ‖m (Fin.last k)‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, Real.norm_eq_abs]
          have h1 := mul_le_mul (PiLp.norm_apply_le (m (Fin.last k)) i)
            ((iteratedFDeriv ℝ k (v_dir i) y).le_opNorm (Fin.init m))
            (norm_nonneg _) (norm_nonneg _)
          have h2 : ‖iteratedFDeriv ℝ k (v_dir i) y‖ * ∏ j : Fin k, ‖Fin.init m j‖ ≤
              M_step * ∏ j : Fin k, ‖Fin.init m j‖ :=
            mul_le_mul_of_nonneg_right (hv_dir_bound i)
              (Finset.prod_nonneg fun (_ : Fin k) _ ↦ norm_nonneg _)
          calc |m (Fin.last k) i| * ‖iteratedFDeriv ℝ k (v_dir i) y (Fin.init m)‖
              ≤ ‖m (Fin.last k)‖ *
                  (‖iteratedFDeriv ℝ k (v_dir i) y‖ * ∏ j : Fin k, ‖Fin.init m j‖) := h1
            _ ≤ ‖m (Fin.last k)‖ * (M_step * ∏ j : Fin k, ‖Fin.init m j‖) :=
                mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
            _ = M_step * ((∏ j : Fin k, ‖Fin.init m j‖) * ‖m (Fin.last k)‖) := by ring
      _ = 2 * C_k * 4 ^ ((2 : ℝ) + k) * C_vol * C₁ * d ^ (-(2 : ℝ) - (k + 1 : ℕ)) *
            (∫ z in Metric.ball x d, ‖v z‖) * ∏ j : Fin (k + 1), ‖m j‖ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← hprod_split]
          dsimp only [M_step]; ring

/-- Specialization of `harmonic_ball_deriv_le_l1` to `k = 0`: the `L∞` bound on `B(x, d/2)`. -/
theorem harmonic_ball_norm_le_l1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ}, 0 < d →
      ∀ {v : EuclideanSpace ℝ (Fin 2) → ℝ},
        HarmonicOnNhd v (Metric.ball x d) → IntegrableOn v (Metric.ball x d) →
        ∀ y ∈ Metric.closedBall x (d / 2),
          ‖v y‖ ≤ C * d ^ (-2 : ℝ) * ∫ z in Metric.ball x d, ‖v z‖ := by
  obtain ⟨C, hC_pos, hC⟩ := harmonic_ball_deriv_le_l1 0
  refine ⟨C, hC_pos, fun x {d} hd {v} hv hv_int y hy ↦ ?_⟩
  simpa [norm_iteratedFDeriv_zero] using hC x hd hv hv_int y hy

/-! ### Annulus Geometry, Interior Hölder Estimates (Proposition 5.1), and Cutoffs (Lemma 5.2) -/

/-- `annulusSet z r₁ r₂` is open in `ℝ²`. -/
theorem isOpen_annulusSet (z : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    IsOpen (annulusSet z r₁ r₂) := by
  rw [Metric.isOpen_iff]; intro x hx; rw [mem_annulusSet_iff] at hx
  refine ⟨min (dist x z - r₁) (r₂ - dist x z), lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
  rw [Metric.mem_ball] at hy; rw [mem_annulusSet_iff]
  have hd1 := dist_triangle y x z; have hd2 := dist_triangle x y z; rw [dist_comm x y] at hd2
  exact ⟨by linarith [lt_of_lt_of_le hy (min_le_left _ _)],
    by linarith [lt_of_lt_of_le hy (min_le_right _ _)]⟩

private lemma EventuallyEq.laplacian_eq' {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) :
    Laplacian.laplacian f x = Laplacian.laplacian g x := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(h.iteratedFDeriv ℝ 2).eq_of_nhds]

private lemma norm_sub_exp_mul_sq (r₁ r₂ θ₁ θ₂ : ℝ) :
    ‖(r₂ : ℂ) * Complex.exp (Complex.I * θ₂) - (r₁ : ℂ) * Complex.exp (Complex.I * θ₁)‖ ^ 2 =
      (r₂ - r₁) ^ 2 + 2 * r₁ * r₂ * (1 - Real.cos (θ₂ - θ₁)) := by
  rw [mul_comm Complex.I (θ₁ : ℂ), mul_comm Complex.I (θ₂ : ℂ), Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  have h1 := Real.cos_sq_add_sin_sq θ₁; have h2 := Real.cos_sq_add_sin_sq θ₂
  rw [Real.cos_sub]; ring_nf; linear_combination r₁ ^ 2 * h1 + r₂ ^ 2 * h2

/-- Polar-curve mean-value bound on `annulusSet 0 R₁ R₂`. -/
theorem norm_sub_le_of_norm_fderiv_le_annulus
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R₁ R₂ M : ℝ} (hR₁ : 0 < R₁) (hM : 0 ≤ M)
    {g : EuclideanSpace ℝ (Fin 2) → F} (hg : ContDiffOn ℝ 1 g (annulusSet 0 R₁ R₂))
    (hgrad : ∀ y ∈ annulusSet 0 R₁ R₂, ‖fderiv ℝ g y‖ ≤ M)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : x₁ ∈ annulusSet 0 R₁ R₂) (hx₂ : x₂ ∈ annulusSet 0 R₁ R₂) :
    ‖g x₂ - g x₁‖ ≤ M * (1 + (R₂ / R₁) * (Real.pi / 2)) * ‖x₂ - x₁‖ := by
  let z₁ := planeToComplex x₁; let z₂ := planeToComplex x₂
  let r₁ := ‖z₁‖; let r₂ := ‖z₂‖
  rw [mem_annulusSet_iff, dist_zero_right] at hx₁ hx₂
  have hr₁_b : R₁ < r₁ ∧ r₁ < R₂ := by simpa [r₁, z₁, LinearIsometryEquiv.norm_map] using hx₁
  have hr₂_b : R₁ < r₂ ∧ r₂ < R₂ := by simpa [r₂, z₂, LinearIsometryEquiv.norm_map] using hx₂
  let θ₁ := Complex.arg z₁; let θ₂₀ := Complex.arg z₂
  let θ₂ := if Real.pi < θ₂₀ - θ₁ then θ₂₀ - 2 * Real.pi
    else if θ₂₀ - θ₁ < -Real.pi then θ₂₀ + 2 * Real.pi else θ₂₀
  have hθ_diff : |θ₂ - θ₁| ≤ Real.pi := by
    have := Complex.neg_pi_lt_arg z₁; have := Complex.arg_le_pi z₁
    have := Complex.neg_pi_lt_arg z₂; have := Complex.arg_le_pi z₂
    dsimp only [θ₂, θ₁, θ₂₀]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hz₁_polar : (r₁ : ℂ) * Complex.exp (Complex.I * θ₁) = z₁ := by
    simp [r₁, θ₁, mul_comm Complex.I]
  have hz₂_polar : (r₂ : ℂ) * Complex.exp (Complex.I * θ₂) = z₂ := by
    have hexp : Complex.exp (Complex.I * θ₂) = Complex.exp ((θ₂₀ : ℂ) * Complex.I) := by
      dsimp only [θ₂]; split_ifs
      · rw [show Complex.I * ((θ₂₀ - 2 * Real.pi : ℝ) : ℂ) =
            (θ₂₀ : ℂ) * Complex.I - 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      · rw [show Complex.I * ((θ₂₀ + 2 * Real.pi : ℝ) : ℂ) =
            (θ₂₀ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      · rw [mul_comm]
    rw [hexp]; simp [r₂, θ₂₀]
  let r_p : ℝ → ℝ := fun t ↦ (1 - t) * r₁ + t * r₂
  let θ_p : ℝ → ℝ := fun t ↦ (1 - t) * θ₁ + t * θ₂
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    planeToComplex.symm ((r_p t : ℂ) * Complex.exp (Complex.I * θ_p t))
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ annulusSet 0 R₁ R₂ := by
    intro t ht; rw [mem_annulusSet_iff, dist_zero_right]
    have hlo : R₁ < r_p t := by
      dsimp only [r_p]; rcases eq_or_lt_of_le ht.1 with rfl | _
      · simp [hr₁_b.1]
      · nlinarith [ht.2, hr₁_b.1, hr₂_b.1]
    have hhi : r_p t < R₂ := by
      dsimp only [r_p]; rcases eq_or_lt_of_le ht.1 with rfl | _
      · simp [hr₁_b.2]
      · nlinarith [ht.2, hr₁_b.2, hr₂_b.2]
    have hnorm : ‖γ t‖ = |r_p t| := by simp [γ, Complex.norm_exp_I_mul_ofReal]
    rw [hnorm, abs_of_pos (hR₁.trans hlo)]; exact ⟨hlo, hhi⟩
  let γ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    planeToComplex.symm (((r₂ - r₁ : ℝ) : ℂ) * Complex.exp (Complex.I * θ_p t) +
      (r_p t : ℂ) * (Complex.exp (Complex.I * θ_p t) * (Complex.I * (θ₂ - θ₁))))
  have hγ_deriv : ∀ t, HasDerivAt γ (γ' t) t := fun t ↦ by
    have hlin_d (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * b) (b - a) t :=
      ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const a).add
        ((hasDerivAt_id t).mul_const b)).congr_deriv (by ring)
    have hr_d : HasDerivAt (fun s : ℝ ↦ (r_p s : ℂ)) ((r₂ - r₁ : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hlin_d r₁ r₂)
    have hθ_d : HasDerivAt (fun s : ℝ ↦ Complex.I * (θ_p s : ℂ)) (Complex.I * (θ₂ - θ₁)) t :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hlin_d θ₁ θ₂)).const_mul
        Complex.I).congr_deriv (by simp [Complex.ofReal_sub])
    exact planeToComplex.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hr_d.mul ((Complex.hasDerivAt_exp _).comp t hθ_d))
  have hdist_eq : ‖z₂ - z₁‖ = ‖x₂ - x₁‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hr_diff_le : |r₂ - r₁| ≤ ‖x₂ - x₁‖ := hdist_eq ▸ abs_norm_sub_norm_le z₂ z₁
  have hθ_arc_le : R₁ * |θ₂ - θ₁| ≤ (Real.pi / 2) * ‖x₂ - x₁‖ := by
    have hsq : ((2 / Real.pi) * R₁ * |θ₂ - θ₁|) ^ 2 ≤ ‖x₂ - x₁‖ ^ 2 := by
      rw [← hdist_eq, ← hz₁_polar, ← hz₂_polar, norm_sub_exp_mul_sq]
      have hcos := two_div_pi_sq_mul_sq_le_one_sub_cos hθ_diff
      have h1 : 2 * R₁ ^ 2 * ((2 / Real.pi ^ 2) * (θ₂ - θ₁) ^ 2) ≤
          2 * (r₁ * r₂) * (1 - Real.cos (θ₂ - θ₁)) :=
        mul_le_mul (by nlinarith [hr₁_b.1, hr₂_b.1]) hcos (by positivity) (by positivity)
      have halg : ((2 / Real.pi) * R₁ * |θ₂ - θ₁|) ^ 2 =
          2 * R₁ ^ 2 * ((2 / Real.pi ^ 2) * (θ₂ - θ₁) ^ 2) := by rw [mul_pow, mul_pow, sq_abs]; ring
      linarith [sq_nonneg (r₂ - r₁)]
    have hlin : (2 / Real.pi) * R₁ * |θ₂ - θ₁| ≤ ‖x₂ - x₁‖ := by
      have h1 := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)] at h1
    have hpi : 0 < Real.pi := Real.pi_pos
    calc R₁ * |θ₂ - θ₁| = (Real.pi / 2) * ((2 / Real.pi) * R₁ * |θ₂ - θ₁|) := by field_simp
      _ ≤ (Real.pi / 2) * ‖x₂ - x₁‖ := mul_le_mul_of_nonneg_left hlin (by positivity)
  have hR₂ : 0 < R₂ := hR₁.trans (hr₁_b.1.trans hr₁_b.2)
  have hγ'_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ' t‖ ≤ (1 + (R₂ / R₁) * (Real.pi / 2)) * ‖x₂ - x₁‖ := by
    intro t ht
    have hrt_nn : 0 ≤ r_p t := by dsimp only [r_p]; nlinarith [ht.1, ht.2, hr₁_b.1, hr₂_b.1]
    have hrt_le : r_p t ≤ R₂ := by dsimp only [r_p]; nlinarith [ht.1, ht.2, hr₁_b.2, hr₂_b.2]
    have htri : ‖γ' t‖ ≤ |r₂ - r₁| + R₂ * |θ₂ - θ₁| := by
      dsimp only [γ']; rw [LinearIsometryEquiv.norm_map]
      calc _ ≤ ‖((r₂ - r₁ : ℝ) : ℂ) * Complex.exp (Complex.I * θ_p t)‖ +
              ‖(r_p t : ℂ) * (Complex.exp (Complex.I * θ_p t) * (Complex.I * (θ₂ - θ₁)))‖ :=
            norm_add_le _ _
        _ = |r₂ - r₁| + r_p t * |θ₂ - θ₁| := by
            simp [← Complex.ofReal_sub, Complex.norm_exp_I_mul_ofReal, Real.norm_of_nonneg hrt_nn]
        _ ≤ |r₂ - r₁| + R₂ * |θ₂ - θ₁| := by gcongr
    have hR2 : R₂ * |θ₂ - θ₁| ≤ (R₂ / R₁) * (Real.pi / 2) * ‖x₂ - x₁‖ := by
      calc R₂ * |θ₂ - θ₁| = (R₂ / R₁) * (R₁ * |θ₂ - θ₁|) := by field_simp [hR₁.ne']
        _ ≤ (R₂ / R₁) * ((Real.pi / 2) * ‖x₂ - x₁‖) :=
          mul_le_mul_of_nonneg_left hθ_arc_le (by positivity)
        _ = (R₂ / R₁) * (Real.pi / 2) * ‖x₂ - x₁‖ := by ring
    linarith
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := M * (1 + (R₂ / R₁) * (Real.pi / 2)) * ‖x₂ - x₁‖)
    (fun t ht ↦ ((hg.differentiableOn one_ne_zero (γ t) (hγ_mem t ht)).differentiableAt
      ((isOpen_annulusSet 0 R₁ R₂).mem_nhds (hγ_mem t ht))).hasFDerivAt
      |>.comp_hasDerivAt t (hγ_deriv t) |>.hasDerivWithinAt)
    (fun t ht ↦ ((fderiv ℝ g (γ t)).le_opNorm (γ' t)).trans
      ((mul_le_mul (hgrad (γ t) (hγ_mem t ht)) (hγ'_bound t ht) (norm_nonneg _) hM).trans_eq
        (by ring)))
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = x₁ := by simp [γ, r_p, θ_p, hz₁_polar, z₁]
  have hγ1 : γ 1 = x₂ := by simp [γ, r_p, θ_p, hz₂_polar, z₂]
  rw [norm_sub_rev]; simpa [Function.comp_def, hγ0, hγ1] using hmvt

/-- `HolderOnWith` bound on `annulusSet 0 R₁ R₂` from a uniform `fderiv` bound. -/
theorem holderOnWith_annulus_of_fderiv_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {R₁ R₂ M : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hM : 0 ≤ M)
    {g : EuclideanSpace ℝ (Fin 2) → F} (hg : ContDiffOn ℝ 1 g (annulusSet 0 R₁ R₂))
    (hgrad : ∀ y ∈ annulusSet 0 R₁ R₂, ‖fderiv ℝ g y‖ ≤ M) :
    HolderOnWith
      (M * (1 + (R₂ / R₁) * (Real.pi / 2)) * (2 * R₂) ^ (1 - (α : ℝ))).toNNReal
      α g (annulusSet 0 R₁ R₂) := by
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  let C_hol : ℝ := M * (1 + (R₂ / R₁) * (Real.pi / 2)) * (2 * R₂) ^ (1 - (α : ℝ))
  have hCh_nn : 0 ≤ C_hol :=
    mul_nonneg (mul_nonneg hM (by positivity)) (Real.rpow_nonneg (by positivity) _)
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0.le,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.coe_toNNReal _ hCh_nn]
  rcases eq_or_ne x y with rfl | hxy
  · simp [Real.zero_rpow hα0.ne']
  · have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    have hx' := hx; have hy' := hy; rw [mem_annulusSet_iff, dist_zero_right] at hx' hy'
    have hd_le : dist x y ≤ 2 * R₂ := by
      rw [dist_eq_norm]; linarith [norm_sub_le x y, hx'.2, hy'.2]
    have hd_split : dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [← Real.rpow_add hd_pos]; norm_num
    have hd_rpow : dist x y ^ (1 - (α : ℝ)) ≤ (2 * R₂) ^ (1 - (α : ℝ)) :=
      Real.rpow_le_rpow dist_nonneg hd_le (by linarith)
    have hlip := norm_sub_le_of_norm_fderiv_le_annulus hR₁ hM hg hgrad hy hx
    rw [← dist_eq_norm, ← dist_eq_norm] at hlip
    calc dist (g x) (g y)
        ≤ M * (1 + (R₂ / R₁) * (Real.pi / 2)) *
            (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by rwa [← hd_split]
      _ ≤ M * (1 + (R₂ / R₁) * (Real.pi / 2)) *
            ((2 * R₂) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
      _ = C_hol * dist x y ^ (α : ℝ) := by dsimp only [C_hol]; ring

/-- `holderSeminormOn` bound on `annulusSet 0 R₁ R₂` from a uniform `fderiv` bound. -/
theorem holderSeminormOn_annulus_of_fderiv_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {R₁ R₂ M : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hM : 0 ≤ M)
    {g : EuclideanSpace ℝ (Fin 2) → F} (hg : ContDiffOn ℝ 1 g (annulusSet 0 R₁ R₂))
    (hgrad : ∀ y ∈ annulusSet 0 R₁ R₂, ‖fderiv ℝ g y‖ ≤ M) :
    holderSeminormOn α g (annulusSet 0 R₁ R₂) ≤
      M * (1 + (R₂ / R₁) * (Real.pi / 2)) * (2 * R₂) ^ (1 - (α : ℝ)) := by
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  exact holderSeminormOn_le_of_holderOnWith
    (mul_nonneg (mul_nonneg hM (by positivity)) (Real.rpow_nonneg (by positivity) _))
    (holderOnWith_annulus_of_fderiv_le hα0 hα1 hR₁ hR₁₂ hM hg hgrad)

private lemma harmonic_annulus_iteratedFDeriv_le (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d : ℝ}, 0 < d →
      ∀ {v : EuclideanSpace ℝ (Fin 2) → ℝ},
        HarmonicOnNhd v (annulusSet 0 R (R + d)) →
        IntegrableOn v (annulusSet 0 R (R + d)) →
        ∀ y ∈ annulusSet 0 (R + d / 3) (R + 2 * d / 3),
          ‖iteratedFDeriv ℝ m v y‖ ≤
            C * d ^ (-(2 : ℝ) - m) * ∫ z in annulusSet 0 R (R + d), ‖v z‖ := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := harmonic_ball_deriv_le_l1 m
  refine ⟨3 ^ ((2 : ℝ) + m) * Cm, by positivity, fun {R d} hd {v} hv hv_int y hy ↦ ?_⟩
  have hsub : Metric.ball y (d / 3) ⊆ annulusSet 0 R (R + d) := by
    intro z hz; rw [mem_annulusSet_iff, dist_zero_right] at hy ⊢
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri : ‖y‖ ≤ ‖z - y‖ + ‖z‖ := by rw [norm_sub_rev, add_comm]; exact norm_le_insert' y z
    exact ⟨by linarith [hy.1], by linarith [norm_le_insert' z y, hy.2]⟩
  have hbound := hCm y (by positivity : 0 < d / 3) (hv.mono hsub) (hv_int.mono_set hsub)
    y (Metric.mem_closedBall_self (by positivity))
  have hint_le : ∫ z in Metric.ball y (d / 3), ‖v z‖ ≤ ∫ z in annulusSet 0 R (R + d), ‖v z‖ :=
    setIntegral_mono_set hv_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _) hsub.eventuallySubset
  have hd3 : (d / 3) ^ (-(2 : ℝ) - m) = 3 ^ ((2 : ℝ) + m) * d ^ (-(2 : ℝ) - m) := by
    rw [div_eq_mul_inv, Real.mul_rpow hd.le (by positivity : 0 ≤ (3 : ℝ)⁻¹),
      Real.inv_rpow (by positivity : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 3),
      neg_sub, sub_neg_eq_add, mul_comm, add_comm (m : ℝ) 2]
  calc ‖iteratedFDeriv ℝ m v y‖
      ≤ Cm * (d / 3) ^ (-(2 : ℝ) - m) * ∫ z in annulusSet 0 R (R + d), ‖v z‖ :=
        hbound.trans (mul_le_mul_of_nonneg_left hint_le
          (mul_nonneg hCm_pos.le (Real.rpow_nonneg (by positivity) _)))
    _ = (3 ^ ((2 : ℝ) + m) * Cm) * d ^ (-(2 : ℝ) - m) *
          ∫ z in annulusSet 0 R (R + d), ‖v z‖ := by rw [hd3]; ring

/-- Annular Hölder scale factor bound when `c₀ * d ≤ R`. -/
theorem annulus_holder_scale_factor {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    {c₀ R d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (hRd : c₀ * d ≤ R) :
    (1 + ((R + 2 * d / 3) / (R + d / 3)) * (Real.pi / 2)) *
      (2 * (R + 2 * d / 3)) ^ (1 - (α : ℝ)) ≤
    ((1 + (1 + c₀⁻¹) * (Real.pi / 2)) * (2 * (1 + c₀⁻¹)) ^ (1 - (α : ℝ))) * R ^ (1 - (α : ℝ)) := by
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hd_le_R : d ≤ c₀⁻¹ * R := by rw [← div_eq_inv_mul, le_div_iff₀ hc₀, mul_comm]; exact hRd
  have hratio : (R + 2 * d / 3) / (R + d / 3) ≤ 1 + c₀⁻¹ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [mul_pos hc₀ hd]
  have hpow_le : (2 * (R + 2 * d / 3)) ^ (1 - (α : ℝ)) ≤
      (2 * (1 + c₀⁻¹)) ^ (1 - (α : ℝ)) * R ^ (1 - (α : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) hR.le]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
  have hfac1 : 1 + ((R + 2 * d / 3) / (R + d / 3)) * (Real.pi / 2) ≤
      1 + (1 + c₀⁻¹) * (Real.pi / 2) :=
    add_le_add_right (mul_le_mul_of_nonneg_right hratio (by positivity)) 1
  calc (1 + ((R + 2 * d / 3) / (R + d / 3)) * (Real.pi / 2)) *
        (2 * (R + 2 * d / 3)) ^ (1 - (α : ℝ))
      ≤ (1 + (1 + c₀⁻¹) * (Real.pi / 2)) *
          ((2 * (1 + c₀⁻¹)) ^ (1 - (α : ℝ)) * R ^ (1 - (α : ℝ))) :=
        mul_le_mul hfac1 hpow_le (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = _ := by ring

/-- **Proposition 5.1 (`prop2`)**: Interior `L∞` and `C^{0,α}` / `C^{1,α}` Hölder bounds on
`Ω' = annulusSet 0 (R + d/3) (R + 2d/3)` for a function harmonic and integrable on
`Ω = annulusSet 0 R (R + d)` when `c₀ d ≤ R`. -/
theorem harmonic_annulus_interior_holder {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d : ℝ}, 0 < d → c₀ * d ≤ R →
      ∀ {v : EuclideanSpace ℝ (Fin 2) → ℝ},
        HarmonicOnNhd v (annulusSet 0 R (R + d)) →
        IntegrableOn v (annulusSet 0 R (R + d)) →
        let Ω := annulusSet 0 R (R + d)
        let Ω' := annulusSet 0 (R + d / 3) (R + 2 * d / 3)
        supNormOn v Ω' ≤ C * d ^ (-2 : ℝ) * ∫ z in Ω, ‖v z‖ ∧
        holderSeminormOn α v Ω' ≤ C * d ^ (-3 : ℝ) * R ^ (1 - (α : ℝ)) * ∫ z in Ω, ‖v z‖ ∧
        supNormOn (iteratedFDeriv ℝ k v) Ω' ≤ C * d ^ (-(2 : ℝ) - k) * ∫ z in Ω, ‖v z‖ ∧
        c1HolderSeminormOn α v Ω' ≤ C * d ^ (-4 : ℝ) * R ^ (1 - (α : ℝ)) * ∫ z in Ω, ‖v z‖ := by
  obtain ⟨C₀, _, hC₀⟩ := harmonic_annulus_iteratedFDeriv_le 0
  obtain ⟨C₁, _, hC₁⟩ := harmonic_annulus_iteratedFDeriv_le 1
  obtain ⟨C₂, _, hC₂⟩ := harmonic_annulus_iteratedFDeriv_le 2
  obtain ⟨C_k, _, hCk⟩ := harmonic_annulus_iteratedFDeriv_le k
  let K_ann : ℝ := (1 + (1 + c₀⁻¹) * (Real.pi / 2)) * (2 * (1 + c₀⁻¹)) ^ (1 - (α : ℝ))
  let C : ℝ := max (max C₀ C_k) (max (C₁ * K_ann) (C₂ * K_ann))
  refine ⟨C, by positivity, fun {R d} hd hRd {v} hv hv_int ↦ ?_⟩
  dsimp only
  set Ω := annulusSet (0 : EuclideanSpace ℝ (Fin 2)) R (R + d)
  set Ω' := annulusSet (0 : EuclideanSpace ℝ (Fin 2)) (R + d / 3) (R + 2 * d / 3)
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hI_nn : 0 ≤ ∫ z in Ω, ‖v z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hΩ'_ne : Ω'.Nonempty := by
    refine ⟨(R + d / 2) • EuclideanSpace.single 0 1, ?_⟩
    rw [mem_annulusSet_iff, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single]
    simp only [Real.norm_eq_abs, abs_one, mul_one]; constructor <;> linarith
  have hΩ'_sub : Ω' ⊆ Ω := fun y hy ↦ by
    rw [mem_annulusSet_iff, dist_zero_right] at hy ⊢; constructor <;> linarith
  have hv_cd3 : ContDiffOn ℝ 3 v Ω' :=
    (harmonicOnNhd_contDiffOn_nat 3 (isOpen_annulusSet 0 R (R + d)) hv).mono hΩ'_sub
  have hR_fac := annulus_holder_scale_factor hα1 hc₀ hd hRd
  have h0_pt : ∀ y ∈ Ω', ‖v y‖ ≤ C₀ * d ^ (-2 : ℝ) * ∫ z in Ω, ‖v z‖ := fun y hy ↦ by
    have h := hC₀ hd hv hv_int y hy; rwa [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h
  have h1_pt : ∀ y ∈ Ω', ‖fderiv ℝ v y‖ ≤ C₁ * d ^ (-3 : ℝ) * ∫ z in Ω, ‖v z‖ := fun y hy ↦ by
    have h := hC₁ hd hv hv_int y hy
    rwa [norm_iteratedFDeriv_one, show -(2 : ℝ) - (1 : ℕ) = -3 by norm_num] at h
  have h2_pt : ∀ y ∈ Ω', ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ C₂ * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖ :=
    fun y hy ↦ by
      have h := hC₂ hd hv hv_int y hy
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
      rwa [show -(2 : ℝ) - (2 : ℕ) = -4 by norm_num] at h
  have hC0 : C₀ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCk' : C_k ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC1 : C₁ * K_ann ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2 : C₂ * K_ann ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨supNormOn_le hΩ'_ne fun y hy ↦ (h0_pt y hy).trans (by gcongr), ?_,
    supNormOn_le hΩ'_ne fun y hy ↦ (hCk hd hv hv_int y hy).trans (by gcongr), ?_⟩
  · have hhol0 := ((holderSeminormOn_annulus_of_fderiv_le hα0 hα1 (by positivity) (by linarith)
      (by positivity) (hv_cd3.of_le (by norm_num)) h1_pt).trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left hR_fac (by positivity))
    calc holderSeminormOn α v Ω'
        ≤ (C₁ * d ^ (-3 : ℝ) * ∫ z in Ω, ‖v z‖) * (K_ann * R ^ (1 - (α : ℝ))) := hhol0
      _ = (C₁ * K_ann) * d ^ (-3 : ℝ) * R ^ (1 - (α : ℝ)) * ∫ z in Ω, ‖v z‖ := by ring
      _ ≤ C * d ^ (-3 : ℝ) * R ^ (1 - (α : ℝ)) * ∫ z in Ω, ‖v z‖ := by gcongr
  · rw [c1HolderSeminormOn_def]
    have hfv_cd1 : ContDiffOn ℝ 1 (fderiv ℝ v) Ω' :=
      hv_cd3.fderiv_of_isOpen (isOpen_annulusSet 0 (R + d / 3) (R + 2 * d / 3)) (m := 1)
        (by norm_num)
    have hhol1 := ((holderSeminormOn_annulus_of_fderiv_le hα0 hα1 (by positivity) (by linarith)
      (by positivity) hfv_cd1 h2_pt).trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left hR_fac (by positivity))
    calc holderSeminormOn α (fderiv ℝ v) Ω'
        ≤ (C₂ * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖) * (K_ann * R ^ (1 - (α : ℝ))) := hhol1
      _ = (C₂ * K_ann) * d ^ (-4 : ℝ) * R ^ (1 - (α : ℝ)) * ∫ z in Ω, ‖v z‖ := by ring
      _ ≤ C * d ^ (-4 : ℝ) * R ^ (1 - (α : ℝ)) * ∫ z in Ω, ‖v z‖ := by gcongr

private lemma tendsto_nhds_unique_of_mem_closure {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [T2Space F] {s : Set E} {x : E} (hx : x ∈ closure s)
    {f : E → F} {a b : F} (ha : Tendsto f (𝓝[s] x) (𝓝 a)) (hb : Tendsto f (𝓝[s] x) (𝓝 b)) :
    a = b :=
  @tendsto_nhds_unique F E _ _ f (𝓝[s] x) a b (mem_closure_iff_clusterPt.mp hx) ha hb

private lemma le_of_tendsto_of_tendsto_of_mem_closure {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [Preorder F] [OrderClosedTopology F] {s : Set E} {x : E}
    (hx : x ∈ closure s) {f g : E → F} {a b : F}
    (hf : Tendsto f (𝓝[s] x) (𝓝 a)) (hg : Tendsto g (𝓝[s] x) (𝓝 b))
    (hfg : f ≤ᶠ[𝓝[s] x] g) :
    a ≤ b := by
  have : NeBot (𝓝[s] x) := mem_closure_iff_clusterPt.mp hx
  exact (isClosed_le continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg)
    (by filter_upwards [hfg] with y hy; exact hy)

private lemma sphere_mem_closure_annulus_lo {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = r₁) :
    x ∈ closure (annulusSet 0 r₁ r₂) := by
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n : ℕ ↦ ((r₁ + (n + 2 : ℝ)⁻¹ * (r₂ - r₁)) / r₁) • x, fun n ↦ ?_, ?_⟩
  · have hinv : (n + 2 : ℝ)⁻¹ ≤ 2⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpos : 0 < (n + 2 : ℝ)⁻¹ * (r₂ - r₁) := by positivity
    rw [mem_annulusSet_iff, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity), hx, div_mul_cancel₀ _ hr₁.ne']
    constructor <;> nlinarith
  · have hlim : Tendsto (fun n : ℕ ↦ (r₁ + (n + 2 : ℝ)⁻¹ * (r₂ - r₁)) / r₁)
        atTop (𝓝 ((r₁ + 0 * (r₂ - r₁)) / r₁)) :=
      (tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const _)).div_const _
    simpa [div_self hr₁.ne'] using hlim.smul_const x

private lemma sphere_mem_closure_annulus_hi {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = r₂) :
    x ∈ closure (annulusSet 0 r₁ r₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n : ℕ ↦ ((r₂ - (n + 2 : ℝ)⁻¹ * (r₂ - r₁)) / r₂) • x, fun n ↦ ?_, ?_⟩
  · have hinv : (n + 2 : ℝ)⁻¹ ≤ 2⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hnum : 0 ≤ r₂ - (n + 2 : ℝ)⁻¹ * (r₂ - r₁) := by
      nlinarith [mul_le_mul_of_nonneg_right hinv (sub_nonneg.mpr hr₁₂.le)]
    rw [mem_annulusSet_iff, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg hnum hr₂.le), hx, div_mul_cancel₀ _ hr₂.ne']
    have hpos : 0 < (n + 2 : ℝ)⁻¹ * (r₂ - r₁) := by positivity
    constructor <;> nlinarith
  · have hlim : Tendsto (fun n : ℕ ↦ (r₂ - (n + 2 : ℝ)⁻¹ * (r₂ - r₁)) / r₂)
        atTop (𝓝 ((r₂ - 0 * (r₂ - r₁)) / r₂)) :=
      (tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const _)).div_const _
    simpa [div_self hr₂.ne'] using hlim.smul_const x

private lemma laplacian_cutoff_eq_zero_outside {R d c_in c_out : ℝ} (_hd : 0 < d) (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : HarmonicOnNhd v (annulusSet 0 R (R + d)))
    {ζ : EuclideanSpace ℝ (Fin 2) → ℝ} (hζ_cd : ContDiff ℝ 3 ζ)
    (hζ_in : ∀ x, ‖x‖ ≤ R + d / 3 → ζ x = c_in)
    (hζ_out : ∀ x, R + 2 * d / 3 ≤ ‖x‖ → ζ x = c_out) :
    let Ω := annulusSet 0 R (R + d)
    let Ω' := annulusSet 0 (R + d / 3) (R + 2 * d / 3)
    let f := Set.indicator Ω (Laplacian.laplacian (fun x ↦ v x * ζ x))
    ContinuousOn f Ω ∧ ∀ x ∉ Ω', f x = 0 := by
  dsimp only
  set Ω := annulusSet (0 : EuclideanSpace ℝ (Fin 2)) R (R + d)
  set Ω' := annulusSet (0 : EuclideanSpace ℝ (Fin 2)) (R + d / 3) (R + 2 * d / 3)
  set w_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ v x * ζ x
  set f := Set.indicator Ω (Laplacian.laplacian w_fn)
  have hv_cd3 := harmonicOnNhd_contDiffOn_nat 3 (isOpen_annulusSet 0 R (R + d)) hv
  have hf_cont_Ω : ContinuousOn f Ω :=
    (((hv_cd3.of_le (by norm_num)).mul
      (hζ_cd.of_le (by norm_num)).contDiffOn).continuousOn_laplacian
      (isOpen_annulusSet 0 R (R + d))).congr fun x hx ↦ Set.indicator_of_mem hx _
  let S_in := annulusSet (0 : EuclideanSpace ℝ (Fin 2)) R (R + d / 3)
  have hS_in_sub : S_in ⊆ Ω := fun z hz ↦ by
    rw [mem_annulusSet_iff, dist_zero_right] at hz ⊢; exact ⟨hz.1, by linarith [hz.2]⟩
  have hzero_in : ∀ z ∈ S_in, f z = 0 := fun z hz ↦ by
    have hz_Ω : z ∈ Ω := hS_in_sub hz
    have hev : w_fn =ᶠ[𝓝 z] fun y ↦ c_in * v y := by
      filter_upwards [(isOpen_annulusSet 0 R (R + d / 3)).mem_nhds hz] with y hy
      rw [mem_annulusSet_iff, dist_zero_right] at hy
      dsimp [w_fn]; rw [hζ_in y hy.2.le, mul_comm]
    dsimp only [f]
    rw [Set.indicator_of_mem hz_Ω, EventuallyEq.laplacian_eq' hev,
      (contDiffAt_const.laplacian_fun_mul (hv z hz_Ω).1),
      (hv z hz_Ω).2.self_of_nhds, Pi.zero_apply, mul_zero]
    have hlap_c : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c_in) z = 0 := by
      rw [TauCeti.laplacian_eq_traceL]; simp
    simp [hlap_c]
  let S_out := annulusSet (0 : EuclideanSpace ℝ (Fin 2)) (R + 2 * d / 3) (R + d)
  have hS_out_sub : S_out ⊆ Ω := fun z hz ↦ by
    rw [mem_annulusSet_iff, dist_zero_right] at hz ⊢; exact ⟨by linarith [hz.1], hz.2⟩
  have hzero_out : ∀ z ∈ S_out, f z = 0 := fun z hz ↦ by
    have hz_Ω : z ∈ Ω := hS_out_sub hz
    have hev : w_fn =ᶠ[𝓝 z] fun y ↦ c_out * v y := by
      filter_upwards [(isOpen_annulusSet 0 (R + 2 * d / 3) (R + d)).mem_nhds hz] with y hy
      rw [mem_annulusSet_iff, dist_zero_right] at hy
      dsimp [w_fn]; rw [hζ_out y hy.1.le, mul_comm]
    dsimp only [f]
    rw [Set.indicator_of_mem hz_Ω, EventuallyEq.laplacian_eq' hev,
      (contDiffAt_const.laplacian_fun_mul (hv z hz_Ω).1),
      (hv z hz_Ω).2.self_of_nhds, Pi.zero_apply, mul_zero]
    have hlap_c : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c_out) z = 0 := by
      rw [TauCeti.laplacian_eq_traceL]; simp
    simp [hlap_c]
  refine ⟨hf_cont_Ω, fun x hx ↦ ?_⟩
  by_cases hx_Ω : x ∈ Ω
  · have hx_mem := hx_Ω; rw [mem_annulusSet_iff, dist_zero_right] at hx_mem
    rw [mem_annulusSet_iff, dist_zero_right, not_and_or, not_lt, not_lt] at hx
    rcases hx with hx_lo | hx_hi
    · rcases eq_or_lt_of_le hx_lo with hx_eq | hx_lt
      · exact tendsto_nhds_unique_of_mem_closure
          (sphere_mem_closure_annulus_hi hR (by linarith) hx_eq)
          ((hf_cont_Ω x hx_Ω).tendsto.mono_left (nhdsWithin_mono x hS_in_sub))
          (tendsto_const_nhds.congr'
            (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun z hz ↦ (hzero_in z hz).symm))
      · exact hzero_in x
          (mem_annulusSet_iff.mpr ⟨by rw [dist_zero_right]; exact hx_mem.1,
            by rwa [dist_zero_right]⟩)
    · rcases eq_or_lt_of_le hx_hi with hx_eq | hx_gt
      · exact tendsto_nhds_unique_of_mem_closure
          (sphere_mem_closure_annulus_lo (by linarith) (by linarith) hx_eq.symm)
          ((hf_cont_Ω x hx_Ω).tendsto.mono_left (nhdsWithin_mono x hS_out_sub))
          (tendsto_const_nhds.congr'
            (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun z hz ↦ (hzero_out z hz).symm))
      · exact hzero_out x
          (mem_annulusSet_iff.mpr
            ⟨by rwa [dist_zero_right], by rw [dist_zero_right]; exact hx_mem.2⟩)
  · exact Set.indicator_of_notMem hx_Ω _

private lemma laplacian_cutoff_bounds_on_inner {R d Cp Cζ : ℝ} (hd : 0 < d) (hCp : 0 ≤ Cp)
    {v ζ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv : HarmonicOnNhd v (annulusSet 0 R (R + d)))
    (hζ_cd : ContDiff ℝ 3 ζ)
    (hv0 : ∀ y ∈ annulusSet 0 (R + d / 3) (R + 2 * d / 3), ‖v y‖ ≤ Cp * d ^ (-2 : ℝ) *
      ∫ z in annulusSet 0 R (R + d), ‖v z‖)
    (hv1 : ∀ y ∈ annulusSet 0 (R + d / 3) (R + 2 * d / 3), ‖fderiv ℝ v y‖ ≤ Cp * d ^ (-3 : ℝ) *
      ∫ z in annulusSet 0 R (R + d), ‖v z‖)
    (hv2 : ∀ y ∈ annulusSet 0 (R + d / 3) (R + 2 * d / 3), ‖fderiv ℝ (fderiv ℝ v) y‖ ≤
      Cp * d ^ (-4 : ℝ) * ∫ z in annulusSet 0 R (R + d), ‖v z‖)
    (hζ1 : ∀ y, ‖fderiv ℝ ζ y‖ ≤ Cζ * d ^ (-1 : ℝ))
    (hζ2 : ∀ y, ‖fderiv ℝ (fderiv ℝ ζ) y‖ ≤ Cζ * d ^ (-2 : ℝ))
    (hΔζ0 : ∀ y, ‖Laplacian.laplacian ζ y‖ ≤ 2 * Cζ * d ^ (-2 : ℝ))
    (hΔζ1 : ∀ y, ‖fderiv ℝ (Laplacian.laplacian ζ) y‖ ≤ 2 * Cζ * d ^ (-3 : ℝ)) :
    let Ω := annulusSet 0 R (R + d)
    let Ω' := annulusSet 0 (R + d / 3) (R + 2 * d / 3)
    let u := Set.indicator Ω (fun x ↦ v x * ζ x)
    (∀ y ∈ Ω', ‖Laplacian.laplacian u y‖ ≤ (4 * Cp * Cζ) * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖) ∧
    ContDiffOn ℝ 1 (Laplacian.laplacian u) Ω' ∧
    (∀ y ∈ Ω', ‖fderiv ℝ (Laplacian.laplacian u) y‖ ≤
      (8 * Cp * Cζ) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖) := by
  dsimp only
  set Ω := annulusSet (0 : EuclideanSpace ℝ (Fin 2)) R (R + d)
  set Ω' := annulusSet (0 : EuclideanSpace ℝ (Fin 2)) (R + d / 3) (R + 2 * d / 3)
  set u := Set.indicator Ω (fun x ↦ v x * ζ x)
  have hΩ'_sub : Ω' ⊆ Ω := fun y hy ↦ by
    rw [mem_annulusSet_iff, dist_zero_right] at hy ⊢; constructor <;> linarith
  have hv_cd3 := harmonicOnNhd_contDiffOn_nat 3 (isOpen_annulusSet 0 R (R + d)) hv
  have hΔu_formula : ∀ y ∈ Ω', Laplacian.laplacian u =ᶠ[𝓝 y]
      fun z ↦ v z * Laplacian.laplacian ζ z + 2 * fderiv ℝ v z (gradient ζ z) := fun y hy ↦ by
    filter_upwards [(isOpen_annulusSet 0 R (R + d)).mem_nhds (hΩ'_sub hy)] with z hz
    have hu_eq : u =ᶠ[𝓝 z] fun w ↦ v w * ζ w := by
      filter_upwards [(isOpen_annulusSet 0 R (R + d)).mem_nhds hz] with w hw
      have hw' : w ∈ Ω := hw; simp [u, hw']
    have hfv_at : ContDiffAt ℝ 2 v z :=
      (hv_cd3.of_le (by norm_num) z hz).contDiffAt ((isOpen_annulusSet 0 R (R + d)).mem_nhds hz)
    rw [EventuallyEq.laplacian_eq' hu_eq,
      hfv_at.laplacian_fun_mul ((hζ_cd.of_le (by norm_num)).contDiffAt),
      (hv z hz).2.self_of_nhds, Pi.zero_apply, mul_zero, add_zero, inner_gradient_left]
  have hI_nn : 0 ≤ ∫ z in Ω, ‖v z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hprod (c : ℝ) {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
      (h1 : a₁ ≤ b₁ * d ^ c₁ * ∫ z in Ω, ‖v z‖) (h2 : a₂ ≤ b₂ * d ^ c₂)
      (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hc : c₁ + c₂ = c) :
      a₁ * a₂ ≤ (b₁ * b₂) * d ^ c * ∫ z in Ω, ‖v z‖ := by
    calc a₁ * a₂ ≤ (b₁ * d ^ c₁ * ∫ z in Ω, ‖v z‖) * (b₂ * d ^ c₂) :=
          mul_le_mul h1 h2 ha₂ (by positivity)
      _ = (b₁ * b₂) * (d ^ c₁ * d ^ c₂) * ∫ z in Ω, ‖v z‖ := by ring
      _ = (b₁ * b₂) * d ^ c * ∫ z in Ω, ‖v z‖ := by rw [← Real.rpow_add hd, hc]
  have hgrad_norm (y) : ‖gradient ζ y‖ = ‖fderiv ℝ ζ y‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
  have hsup : ∀ y ∈ Ω',
      ‖Laplacian.laplacian u y‖ ≤ (4 * Cp * Cζ) * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖ := by
    intro y hy; rw [(hΔu_formula y hy).self_of_nhds]
    have ht1 : ‖v y * Laplacian.laplacian ζ y‖ ≤
        (2 * Cp * Cζ) * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖ := by
      rw [norm_mul]
      exact (hprod (-4) (hv0 y hy) (hΔζ0 y) (norm_nonneg _) hCp (by norm_num)).trans_eq (by ring)
    have ht2 : ‖2 * fderiv ℝ v y (gradient ζ y)‖ ≤
        (2 * Cp * Cζ) * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
      have h1 : ‖fderiv ℝ v y (gradient ζ y)‖ ≤
          (Cp * Cζ) * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖ :=
        ((fderiv ℝ v y).le_opNorm _).trans (by
          rw [hgrad_norm]; exact hprod (-4) (hv1 y hy) (hζ1 y) (norm_nonneg _) hCp (by norm_num))
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hΔζ_cd1 : ContDiff ℝ 1 (Laplacian.laplacian ζ) := hζ_cd.laplacian (m := 1) (by norm_num)
  have hgradζ_cd1 : ContDiff ℝ 1 (gradient ζ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
      (hζ_cd.fderiv_right (m := 1) (by norm_num))
  have hΔu_cd1 : ContDiffOn ℝ 1 (Laplacian.laplacian u) Ω' := by
    refine ContDiffOn.congr ?_ (fun y hy ↦ (hΔu_formula y hy).self_of_nhds)
    have hfv_cd2 : ContDiffOn ℝ 2 (fderiv ℝ v) Ω' :=
      (hv_cd3.mono hΩ'_sub).fderiv_of_isOpen (isOpen_annulusSet 0 (R + d / 3) (R + 2 * d / 3))
        (m := 2) (by norm_num)
    exact ((hv_cd3.of_le (by norm_num)).mono hΩ'_sub).mul hΔζ_cd1.contDiffOn |>.add
      (contDiffOn_const.mul ((hfv_cd2.of_le (by norm_num)).clm_apply hgradζ_cd1.contDiffOn))
  refine ⟨hsup, hΔu_cd1, fun y hy ↦ ?_⟩
  have hy_Ω : y ∈ Ω := hΩ'_sub hy
  have hy_nhds : Ω ∈ 𝓝 y := (isOpen_annulusSet 0 R (R + d)).mem_nhds hy_Ω
  rw [(hΔu_formula y hy).fderiv_eq]
  have hv_d : DifferentiableAt ℝ v y := (hv y hy_Ω).1.differentiableAt (by norm_num)
  have hfv_d : DifferentiableAt ℝ (fderiv ℝ v) y :=
    ((hv_cd3.fderiv_of_isOpen (isOpen_annulusSet 0 R (R + d)) (m := 1)
      (by norm_num)).differentiableOn one_ne_zero y hy_Ω).differentiableAt hy_nhds
  have hΔζ_d : DifferentiableAt ℝ (Laplacian.laplacian ζ) y := hΔζ_cd1.differentiable one_ne_zero y
  have hgradζ_d : DifferentiableAt ℝ (gradient ζ) y := hgradζ_cd1.differentiable one_ne_zero y
  have hfgrad_norm : ‖fderiv ℝ (gradient ζ) y‖ = ‖fderiv ℝ (fderiv ℝ ζ) y‖ := by
    let eDual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
    have hfd2_d := (hζ_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
    have hcomp : fderiv ℝ (gradient ζ) y =
        eDual.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ ζ) y) :=
      (eDual.hasFDerivAt.comp y hfd2_d.hasFDerivAt).fderiv
    rw [hcomp]; refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ (fderiv ℝ ζ) y))
        fun w ↦ ?_
      simpa [eDual, LinearIsometryEquiv.norm_map] using (fderiv ℝ (fderiv ℝ ζ) y).le_opNorm w
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
      simpa [eDual, LinearIsometryEquiv.norm_map] using
        (eDual.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ ζ) y)).le_opNorm w
  change ‖fderiv ℝ ((v * Laplacian.laplacian ζ) +
    (fun z ↦ 2 * fderiv ℝ v z (gradient ζ z))) y‖ ≤ _
  have hsm : (fun z ↦ 2 * fderiv ℝ v z (gradient ζ z)) =
      (2 : ℝ) • fun z ↦ fderiv ℝ v z (gradient ζ z) := rfl
  rw [fderiv_add (hv_d.mul hΔζ_d) ((hfv_d.clm_apply hgradζ_d).const_mul 2),
    fderiv_mul hv_d hΔζ_d, hsm, fderiv_const_smul (hfv_d.clm_apply hgradζ_d),
    fderiv_clm_apply hfv_d hgradζ_d,
    add_comm ((fderiv ℝ v y).comp (fderiv ℝ (gradient ζ) y))]
  have hb1 : ‖v y • fderiv ℝ (Laplacian.laplacian ζ) y‖ ≤
      (2 * Cp * Cζ) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (hprod (-5) (hv0 y hy) (hΔζ1 y) (norm_nonneg _) hCp (by norm_num)).trans_eq (by ring)
  have hb2 : ‖Laplacian.laplacian ζ y • fderiv ℝ v y‖ ≤
      (2 * Cp * Cζ) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact (hprod (-5) (hv1 y hy) (hΔζ0 y) (norm_nonneg _) hCp (by norm_num)).trans_eq (by ring)
  have hb3 : ‖(fderiv ℝ (fderiv ℝ v) y).flip (gradient ζ y)‖ ≤
      (Cp * Cζ) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by
    refine ((fderiv ℝ (fderiv ℝ v) y).flip.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip, hgrad_norm]
    exact hprod (-5) (hv2 y hy) (hζ1 y) (norm_nonneg _) hCp (by norm_num)
  have hb4 : ‖(fderiv ℝ v y).comp (fderiv ℝ (gradient ζ) y)‖ ≤
      (Cp * Cζ) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [hfgrad_norm]
    exact hprod (-5) (hv1 y hy) (hζ2 y) (norm_nonneg (fderiv ℝ (fderiv ℝ ζ) y)) hCp (by norm_num)
  have hsum1 : ‖v y • fderiv ℝ (Laplacian.laplacian ζ) y +
      Laplacian.laplacian ζ y • fderiv ℝ v y‖ ≤
      (4 * Cp * Cζ) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ :=
    (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
  have hsum2 : ‖(2 : ℝ) • ((fderiv ℝ (fderiv ℝ v) y).flip (gradient ζ y) +
        (fderiv ℝ v y).comp (fderiv ℝ (gradient ζ) y))‖ ≤
      (4 * Cp * Cζ) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb3 hb4))
      (by norm_num)).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hsum1 hsum2).trans_eq (by ring))

private lemma holderSeminormOn_univ_of_eq_zero_outside_annulus
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ R d M : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (hRd : c₀ * d ≤ R) (hM : 0 ≤ M)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_cont : ContinuousOn g (annulusSet 0 R (R + d)))
    (hg_zero : ∀ x ∉ annulusSet 0 (R + d / 3) (R + 2 * d / 3), g x = 0)
    (hg_cd1 : ContDiffOn ℝ 1 g (annulusSet 0 (R + d / 3) (R + 2 * d / 3)))
    (hg_grad : ∀ y ∈ annulusSet 0 (R + d / 3) (R + 2 * d / 3), ‖fderiv ℝ g y‖ ≤ M) :
    holderSeminormOn α g Set.univ ≤
      ((1 + (1 + c₀⁻¹) * (Real.pi / 2)) * (2 * (1 + c₀⁻¹)) ^ (1 - (α : ℝ))) *
        M * R ^ (1 - (α : ℝ)) := by
  set Ω := annulusSet (0 : EuclideanSpace ℝ (Fin 2)) R (R + d)
  set Ω' := annulusSet (0 : EuclideanSpace ℝ (Fin 2)) (R + d / 3) (R + 2 * d / 3)
  let K_ann : ℝ := (1 + (1 + c₀⁻¹) * (Real.pi / 2)) * (2 * (1 + c₀⁻¹)) ^ (1 - (α : ℝ))
  let M_tot : ℝ := K_ann * M * R ^ (1 - (α : ℝ))
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hM_nn : 0 ≤ M_tot := by dsimp only [M_tot, K_ann]; positivity
  have h_on_Ω' : ∀ x ∈ Ω', ∀ y ∈ Ω', dist (g x) (g y) ≤ M_tot * dist x y ^ (α : ℝ) := by
    have hhol := holderOnWith_annulus_of_fderiv_le hα0 hα1 (by positivity) (by linarith)
      hM hg_cd1 hg_grad
    have hR_fac := annulus_holder_scale_factor hα1 hc₀ hd hRd
    have hsem_le : holderSeminormOn α g Ω' ≤ M_tot := by
      calc holderSeminormOn α g Ω'
          ≤ M * (((1 + ((R + 2 * d / 3) / (R + d / 3)) * (Real.pi / 2)) *
              (2 * (R + 2 * d / 3)) ^ (1 - (α : ℝ)))) :=
            (holderSeminormOn_le_of_holderOnWith
              (mul_nonneg (mul_nonneg hM (by positivity)) (Real.rpow_nonneg (by positivity) _))
              hhol).trans_eq (mul_assoc _ _ _)
        _ ≤ M * (K_ann * R ^ (1 - (α : ℝ))) := mul_le_mul_of_nonneg_left hR_fac hM
        _ = M_tot := by dsimp only [M_tot]; ring
    have hmem : MemHolder α (Ω'.domRestrict g) := ⟨_, fun x y ↦ hhol x.1 x.2 y.1 y.2⟩
    intro x hx y hy
    exact (dist_le_holderSeminormOn hmem hx hy).trans
      (mul_le_mul_of_nonneg_right hsem_le (Real.rpow_nonneg dist_nonneg _))
  have h_in_out : ∀ x ∈ Ω', ∀ y ∉ Ω', dist (g x) (g y) ≤ M_tot * dist x y ^ (α : ℝ) := by
    intro x hx y hy
    have hx_mem := hx; rw [mem_annulusSet_iff, dist_zero_right] at hx_mem
    have hy_not := hy
    rw [mem_annulusSet_iff, dist_zero_right, not_and_or, not_lt, not_lt] at hy_not
    let φ : ℝ → ℝ := fun t ↦ ‖x + t • (y - x)‖
    have hφ_cont : Continuous φ := (continuous_const.add (continuous_id.smul continuous_const)).norm
    have hφ0 : φ 0 = ‖x‖ := by simp [φ]
    have hφ1 : φ 1 = ‖y‖ := by simp [φ]
    have hex_bdry : ∃ t ∈ Icc (0 : ℝ) 1, (φ t = R + d / 3 ∨ φ t = R + 2 * d / 3) := by
      rcases hy_not with hy_lo | hy_hi
      · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one
          hφ_cont.continuousOn (⟨by linarith, by linarith⟩ : R + d / 3 ∈ Icc (φ 1) (φ 0))
        exact ⟨t, ht, Or.inl hft⟩
      · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one
          hφ_cont.continuousOn (⟨by linarith, by linarith⟩ : R + 2 * d / 3 ∈ Icc (φ 0) (φ 1))
        exact ⟨t, ht, Or.inr hft⟩
    obtain ⟨t, ht, hft⟩ := hex_bdry
    let z : EuclideanSpace ℝ (Fin 2) := x + t • (y - x)
    have hz_not : z ∉ Ω' := by
      rw [mem_annulusSet_iff, dist_zero_right, not_and_or, not_lt, not_lt]
      rcases hft with h1 | h2
      · left; change φ t ≤ R + d / 3; linarith
      · right; change R + 2 * d / 3 ≤ φ t; linarith
    have hz_Ω : z ∈ Ω := by
      rw [mem_annulusSet_iff, dist_zero_right]
      rcases hft with h1 | h2
      · change φ t = R + d / 3 at h1; constructor <;> linarith
      · change φ t = R + 2 * d / 3 at h2; constructor <;> linarith
    have hxz_le : dist x z ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm, show x - z = (-t) • (y - x) by simp [z, neg_smul],
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hcl_z : z ∈ closure Ω' := by
      rcases hft with h1 | h2
      · exact sphere_mem_closure_annulus_lo (by positivity) (by linarith) h1
      · exact sphere_mem_closure_annulus_hi (by positivity) (by linarith) h2
    have h_xz_bound : dist (g x) (g z) ≤ M_tot * dist x z ^ (α : ℝ) := by
      refine le_of_tendsto_of_tendsto_of_mem_closure hcl_z
        (tendsto_const_nhds.dist ((hg_cont z hz_Ω).continuousAt
          ((isOpen_annulusSet 0 R (R + d)).mem_nhds hz_Ω) |>.tendsto.mono_left nhdsWithin_le_nhds))
        (tendsto_const_nhds.mul ((tendsto_const_nhds.dist
          (tendsto_id.mono_left nhdsWithin_le_nhds)).rpow_const (Or.inr hα0.le))) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw; exact h_on_Ω' x hx w hw
    rw [hg_zero y hy, ← hg_zero z hz_not]
    exact h_xz_bound.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hxz_le hα0.le) hM_nn)
  refine holderSeminormOn_le_of_holderOnWith hM_nn fun x _ y _ ↦ ?_
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0.le,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.coe_toNNReal _ hM_nn]
  by_cases hx : x ∈ Ω' <;> by_cases hy : y ∈ Ω'
  · exact h_on_Ω' x hx y hy
  · exact h_in_out x hx y hy
  · rw [dist_comm, dist_comm x y]; exact h_in_out y hy x hx
  · rw [hg_zero x hx, hg_zero y hy, dist_self]
    exact mul_nonneg hM_nn (Real.rpow_nonneg dist_nonneg _)

private theorem cutoff_laplacian_holder_aux {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ Cζ c_in c_out : ℝ} (hc₀ : 0 < c₀) (hCζ : 0 < Cζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d : ℝ}, 0 < d → c₀ * d ≤ R →
      ∀ {v : EuclideanSpace ℝ (Fin 2) → ℝ},
        HarmonicOnNhd v (annulusSet 0 R (R + d)) →
        IntegrableOn v (annulusSet 0 R (R + d)) →
        ∀ {ζ : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ 3 ζ →
          (∀ x, ‖x‖ ≤ R + d / 3 → ζ x = c_in) →
          (∀ x, R + 2 * d / 3 ≤ ‖x‖ → ζ x = c_out) →
          (∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k ζ x‖ ≤ Cζ * d ^ (-(k : ℝ))) →
          Function.support
              (Set.indicator (annulusSet 0 R (R + d)) (Laplacian.laplacian (fun x ↦ v x * ζ x))) ⊆
            annulusSet 0 (R + d / 3) (R + 2 * d / 3) ∧
          supNormOn
              (Set.indicator (annulusSet 0 R (R + d)) (Laplacian.laplacian (fun x ↦ v x * ζ x)))
              Set.univ ≤
            C * d ^ (-4 : ℝ) * ∫ z in annulusSet 0 R (R + d), ‖v z‖ ∧
          holderSeminormOn α
              (Set.indicator (annulusSet 0 R (R + d)) (Laplacian.laplacian (fun x ↦ v x * ζ x)))
              Set.univ ≤
            C * R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ) * ∫ z in annulusSet 0 R (R + d), ‖v z‖ := by
  obtain ⟨Cp0, _, hCp0⟩ := harmonic_annulus_iteratedFDeriv_le 0
  obtain ⟨Cp1, _, hCp1⟩ := harmonic_annulus_iteratedFDeriv_le 1
  obtain ⟨Cp2, _, hCp2⟩ := harmonic_annulus_iteratedFDeriv_le 2
  let Cp : ℝ := max (max Cp0 Cp1) Cp2
  have hCp_pos : 0 < Cp := by positivity
  let K_ann : ℝ := (1 + (1 + c₀⁻¹) * (Real.pi / 2)) * (2 * (1 + c₀⁻¹)) ^ (1 - (α : ℝ))
  let C : ℝ := max (4 * Cp * Cζ) ((8 * Cp * Cζ) * K_ann)
  refine ⟨C, by positivity, fun {R d} hd hRd {v} hv hv_int {ζ} hζ_cd hζ_in hζ_out hζ_der ↦ ?_⟩
  set Ω := annulusSet (0 : EuclideanSpace ℝ (Fin 2)) R (R + d)
  set Ω' := annulusSet (0 : EuclideanSpace ℝ (Fin 2)) (R + d / 3) (R + 2 * d / 3)
  set f := Set.indicator Ω (Laplacian.laplacian (fun x ↦ v x * ζ x))
  set u_aux := Set.indicator Ω (fun x ↦ v x * ζ x)
  have hR : 0 < R := lt_of_lt_of_le (mul_pos hc₀ hd) hRd
  have hI_nn : 0 ≤ ∫ z in Ω, ‖v z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨hf_cont_Ω, hf_zero_outside⟩ :=
    laplacian_cutoff_eq_zero_outside hd hR hv hζ_cd hζ_in hζ_out
  change ContinuousOn f Ω at hf_cont_Ω
  change ∀ x ∉ Ω', f x = 0 at hf_zero_outside
  have hf_eq_on_Ω : ∀ y ∈ Ω, f y = Laplacian.laplacian u_aux y := fun y hy ↦ by
    have hev : (fun x ↦ v x * ζ x) =ᶠ[𝓝 y] u_aux := by
      filter_upwards [(isOpen_annulusSet 0 R (R + d)).mem_nhds hy] with z hz
      exact (Set.indicator_of_mem hz (fun x ↦ v x * ζ x)).symm
    dsimp only [f]; rw [Set.indicator_of_mem hy, EventuallyEq.laplacian_eq' hev]
  have hΩ'_sub : Ω' ⊆ Ω := fun y hy ↦ by
    rw [mem_annulusSet_iff, dist_zero_right] at hy ⊢; constructor <;> linarith
  have hv0_pt : ∀ y ∈ Ω', ‖v y‖ ≤ Cp * d ^ (-2 : ℝ) * ∫ z in Ω, ‖v z‖ := fun y hy ↦ by
    have h := hCp0 hd hv hv_int y hy; rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h
    exact h.trans (by gcongr; exact le_trans (le_max_left _ _) (le_max_left _ _))
  have hv1_pt : ∀ y ∈ Ω', ‖fderiv ℝ v y‖ ≤ Cp * d ^ (-3 : ℝ) * ∫ z in Ω, ‖v z‖ := fun y hy ↦ by
    have h := hCp1 hd hv hv_int y hy
    rw [norm_iteratedFDeriv_one, show -(2 : ℝ) - (1 : ℕ) = -3 by norm_num] at h
    exact h.trans (by gcongr; exact le_trans (le_max_right _ _) (le_max_left _ _))
  have hv2_pt : ∀ y ∈ Ω', ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ Cp * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖ :=
    fun y hy ↦ by
      have h := hCp2 hd hv hv_int y hy
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
        show -(2 : ℝ) - (2 : ℕ) = -4 by norm_num] at h
      exact h.trans (by gcongr; exact le_max_right _ _)
  have hζ1 : ∀ y, ‖fderiv ℝ ζ y‖ ≤ Cζ * d ^ (-1 : ℝ) := fun y ↦ by
    have h := hζ_der 1 (by norm_num) y; rwa [norm_iteratedFDeriv_one, Nat.cast_one] at h
  have hζ2 : ∀ y, ‖fderiv ℝ (fderiv ℝ ζ) y‖ ≤ Cζ * d ^ (-2 : ℝ) := fun y ↦ by
    have h := hζ_der 2 (by norm_num) y
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, Nat.cast_ofNat] at h
  have hΔζ0 : ∀ y, ‖Laplacian.laplacian ζ y‖ ≤ 2 * Cζ * d ^ (-2 : ℝ) := fun y ↦ by
    have h1 := TauCeti.norm_laplacian_le ζ y
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (hζ2 y) (by norm_num)).trans_eq (by ring))
  have hΔζ1 : ∀ y, ‖fderiv ℝ (Laplacian.laplacian ζ) y‖ ≤ 2 * Cζ * d ^ (-3 : ℝ) := fun y ↦ by
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have hbi (i : Fin 2) : b i = e i := by
      ext j; fin_cases i <;> fin_cases j <;> simp [b, e, EuclideanSpace.basisFun_apply]
    have hΔ_sum : Laplacian.laplacian ζ =
        (fun z ↦ iteratedFDeriv ℝ 2 ζ z ![e 0, e 0]) +
          (fun z ↦ iteratedFDeriv ℝ 2 ζ z ![e 1, e 1]) := by
      funext z
      rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis ζ b) z, Fin.sum_univ_two,
        hbi 0, hbi 1, Pi.add_apply]
    have hterm_deriv (i : Fin 2) :
        HasFDerivAt (fun z ↦ iteratedFDeriv ℝ 2 ζ z ![e i, e i])
          ((ContinuousMultilinearMap.apply ℝ
            (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ ![e i, e i]).comp
            (fderiv ℝ (iteratedFDeriv ℝ 2 ζ) y)) y :=
      (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ ![e i, e i]).hasFDerivAt.comp y
        ((hζ_cd.contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)).hasFDerivAt)
    rw [hΔ_sum, ((hterm_deriv 0).add (hterm_deriv 1)).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hti (i : Fin 2) :
        ‖fderiv ℝ (iteratedFDeriv ℝ 2 ζ) y w ![e i, e i]‖ ≤ Cζ * d ^ (-3 : ℝ) * ‖w‖ := by
      have h3 : ‖iteratedFDeriv ℝ 3 ζ y ![w, e i, e i]‖ ≤ Cζ * d ^ (-3 : ℝ) * ‖w‖ := by
        calc ‖iteratedFDeriv ℝ 3 ζ y ![w, e i, e i]‖
            ≤ ‖iteratedFDeriv ℝ 3 ζ y‖ * ∏ j : Fin 3, ‖(![w, e i, e i] : Fin 3 → _) j‖ :=
              (iteratedFDeriv ℝ 3 ζ y).le_opNorm _
          _ = ‖iteratedFDeriv ℝ 3 ζ y‖ * ‖w‖ := by
              simp [Fin.prod_univ_three, e, PiLp.norm_single]
          _ ≤ (Cζ * d ^ (-3 : ℝ)) * ‖w‖ := by
              have h := hζ_der 3 le_rfl y; rw [Nat.cast_ofNat] at h
              exact mul_le_mul_of_nonneg_right h (norm_nonneg w)
      simpa [iteratedFDeriv_succ_apply_left] using h3
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
    exact (norm_add_le _ _).trans ((add_le_add (hti 0) (hti 1)).trans_eq (by ring))
  obtain ⟨hΔu_sup, hΔu_cd1, hΔu_grad⟩ := laplacian_cutoff_bounds_on_inner hd hCp_pos.le
    hv hζ_cd hv0_pt hv1_pt hv2_pt hζ1 hζ2 hΔζ0 hΔζ1
  have hf_cd1 : ContDiffOn ℝ 1 f Ω' :=
    hΔu_cd1.congr fun y hy ↦ hf_eq_on_Ω y (hΩ'_sub hy)
  have hf_grad : ∀ y ∈ Ω', ‖fderiv ℝ f y‖ ≤ (8 * Cp * Cζ) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ :=
    fun y hy ↦ by
      have hev : f =ᶠ[𝓝 y] Laplacian.laplacian u_aux := by
        filter_upwards [(isOpen_annulusSet 0 R (R + d)).mem_nhds (hΩ'_sub hy)] with z hz
        exact hf_eq_on_Ω z hz
      rw [hev.fderiv_eq]; exact hΔu_grad y hy
  refine ⟨fun x hx ↦ by_contra fun hnot ↦ hx (hf_zero_outside x hnot),
    supNormOn_le Set.univ_nonempty fun x _ ↦ ?_, ?_⟩
  · by_cases hx : x ∈ Ω'
    · rw [hf_eq_on_Ω x (hΩ'_sub hx)]
      exact (hΔu_sup x hx).trans (by gcongr; exact le_max_left _ _)
    · rw [hf_zero_outside x hx, norm_zero]; positivity
  · have hhol := holderSeminormOn_univ_of_eq_zero_outside_annulus hα0 hα1 hc₀ hd hRd
      (by positivity) hf_cont_Ω hf_zero_outside hf_cd1 hf_grad
    have hC_ge : (8 * Cp * Cζ) * K_ann ≤ C := le_max_right _ _
    calc holderSeminormOn α f Set.univ
        ≤ K_ann * ((8 * Cp * Cζ) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖) * R ^ (1 - (α : ℝ)) := hhol
      _ = ((8 * Cp * Cζ) * K_ann) * R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by ring
      _ ≤ C * R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by gcongr

/-- **Lemma 5.2 (`lemma1`, lines 812–816 of `holder1906.tex`)**: Global `L∞` and `C^{0,α}` bounds
for `Δ(v ζ)` extended by zero outside `Ω = annulusSet 0 R (R + d)`, where `ζ` is supported in
`‖x‖ < R + 2 * d / 3` and equals `1` on `‖x‖ ≤ R + d / 3`. -/
theorem cutoff_laplacian_holder_interior {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ Cζ : ℝ} (hc₀ : 0 < c₀) (hCζ : 0 < Cζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d : ℝ}, 0 < d → c₀ * d ≤ R →
      ∀ {v : EuclideanSpace ℝ (Fin 2) → ℝ},
        HarmonicOnNhd v (annulusSet 0 R (R + d)) →
        IntegrableOn v (annulusSet 0 R (R + d)) →
        ∀ {ζ : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ 3 ζ →
          Function.support ζ ⊆ Metric.ball 0 (R + 2 * d / 3) →
          (∀ x ∈ Metric.closedBall 0 (R + d / 3), ζ x = 1) →
          (∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k ζ x‖ ≤ Cζ * d ^ (-(k : ℝ))) →
          let Ω := annulusSet 0 R (R + d)
          let Ω' := annulusSet 0 (R + d / 3) (R + 2 * d / 3)
          let f := Set.indicator Ω (Laplacian.laplacian (fun x ↦ v x * ζ x))
          Function.support f ⊆ Ω' ∧
          supNormOn f Set.univ ≤ C * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖ ∧
          holderSeminormOn α f Set.univ ≤
            C * R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by
  obtain ⟨C, hC, haux⟩ := cutoff_laplacian_holder_aux hα0 hα1 (c_in := 1) (c_out := 0) hc₀ hCζ
  refine ⟨C, hC, fun {R d} hd hRd {v} hv hv_int {ζ} hζ_cd hζ_supp hζ_one hζ_der ↦ ?_⟩
  refine haux hd hRd hv hv_int hζ_cd
    (fun x hx ↦ hζ_one x (Metric.mem_closedBall.mpr (by rwa [dist_zero_right])))
    (fun x hx ↦ by
      by_contra hne
      have hmem := hζ_supp (Function.mem_support.mpr hne)
      rw [Metric.mem_ball, dist_zero_right] at hmem
      linarith)
    hζ_der

/-! ### Lemma 5.5 (`lemma16`): Outer-Cutoff Laplacian Bounds -/

/-- **Lemma 5.5 (`lemma16`, lines 1073–1078 of `holder1906.tex`)**: Global `L∞` and `C^{0,α}`
bounds for `Δ(v ζ)` extended by zero outside `Ω = annulusSet 0 R (R + d)`, where `ζ` vanishes on
`‖x‖ ≤ R + d / 3` and equals `1` on `R + 2 * d / 3 ≤ ‖x‖`. -/
theorem cutoff_laplacian_holder_exterior {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {c₀ Cζ : ℝ} (hc₀ : 0 < c₀) (hCζ : 0 < Cζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R d : ℝ}, 0 < d → c₀ * d ≤ R →
      ∀ {v : EuclideanSpace ℝ (Fin 2) → ℝ},
        HarmonicOnNhd v (annulusSet 0 R (R + d)) →
        IntegrableOn v (annulusSet 0 R (R + d)) →
        ∀ {ζ : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ 3 ζ →
          (∀ x ∈ Metric.closedBall 0 (R + d / 3), ζ x = 0) →
          (∀ x, R + 2 * d / 3 ≤ ‖x‖ → ζ x = 1) →
          (∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k ζ x‖ ≤ Cζ * d ^ (-(k : ℝ))) →
          let Ω := annulusSet 0 R (R + d)
          let Ω' := annulusSet 0 (R + d / 3) (R + 2 * d / 3)
          let f := Set.indicator Ω (Laplacian.laplacian (fun x ↦ v x * ζ x))
          Function.support f ⊆ Ω' ∧
          supNormOn f Set.univ ≤ C * d ^ (-4 : ℝ) * ∫ z in Ω, ‖v z‖ ∧
          holderSeminormOn α f Set.univ ≤
            C * R ^ (1 - (α : ℝ)) * d ^ (-5 : ℝ) * ∫ z in Ω, ‖v z‖ := by
  obtain ⟨C, hC, haux⟩ := cutoff_laplacian_holder_aux hα0 hα1 (c_in := 0) (c_out := 1) hc₀ hCζ
  refine ⟨C, hC, fun {R d} hd hRd {v} hv hv_int {ζ} hζ_cd hζ_zero hζ_one hζ_der ↦ ?_⟩
  exact haux hd hRd hv hv_int hζ_cd
    (fun x hx ↦ hζ_zero x (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))) hζ_one hζ_der

end Papers.arxiv_1906_09110

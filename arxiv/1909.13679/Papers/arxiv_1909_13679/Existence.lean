module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanan A. Wahash, Mohammed S. Abdo, Satish
   K. Panchal, Sandeep P. Bhairat, "Existence of solution for Hilfer fractional differential
   problem with nonlocal boundary condition", arXiv:1909.13679 (v1),
   https://arxiv.org/abs/1909.13679v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1909_13679.OperatorContinuity
public import PaperLib.Dynamics.FixedPoints.MonchFixedPoint

import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Mönch Compactness Condition and Existence of Solutions (Theorem 3.3)

Formalizes Step 4 and the main existence theorem of Section 3 (, lines 816–912)
of Hanan A. Wahash, Mohammed S. Abdo, Satish K. Panchal, and Sandeep P. Bhairat, *Existence of
solution for Hilfer fractional differential problem with nonlocal boundary condition*,
`arXiv:1909.13679v1` (2019), over an arbitrary real Banach space $E$ under standard Lean axioms:

- `monch_condition_nonlocalProfileMap` (Step 4): every subset $V \subseteq \overline{B}(0, R)$
  satisfying $V = \overline{\mathrm{co}}(\{0\} \cup T(V))$ has Kuratowski measure of
  noncompactness $\alpha(V) = 0$;
- `exists_hilferNonlocalFixedPoint`: existence of a fixed point $w \in C([a, b], E)$ of
  `nonlocalProfileMap` under `HilferNonlocalContractionHypotheses` via Mönch's fixed point
  theorem;
- `exists_hilferNonlocalSolution_of_fixedPoint`: lifting a fixed point of `nonlocalProfileMap` to
  a solution $z \in C_{1 - \gamma}^\gamma([a, b]; E) \subseteq C_{1 - \gamma}^{\mu, \nu}([a, b]; E)$
  of the Hilfer fractional nonlocal boundary value problem;
- `exists_hilferNonlocalSolution` (Theorem 3.3 ): existence of a solution under
  `(H1)`–`(H3)` (`HilferNonlocalHypotheses`).
-/

public section

namespace Papers.arxiv_1909_13679

open MeasureTheory Dynamics Filter Set
open scoped Topology Interval Pointwise

/-! ### Mönch Compactness Condition and Theorem 3.3 Existence -/

section MonchAndExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma equicontinuous_iff_metric {α' : Type*} [PseudoMetricSpace α'] {ι : Type*}
    {F : ι → α' → E} :
    Equicontinuous F ↔
      ∀ x₀ : α', ∀ ε > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ → ∀ i, dist (F i x) (F i x₀) < ε := by
  change (∀ x₀, EquicontinuousAt F x₀) ↔ _; simp only [Metric.equicontinuousAt_iff, dist_comm]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma aestronglyMeasurable_sub_rpow_Ioc {u v x η : ℝ} (hvx : v ≤ x) :
    AEStronglyMeasurable (fun s ↦ (x - s) ^ η) (volume.restrict (Ioc u v)) := by
  rcases le_or_gt v u with hvu | huv
  · rw [Ioc_eq_empty_of_le hvu, Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure _
  · rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc : (Ioo u v : Set ℝ) =ᵐ[volume] Ioc u v)]
    exact ((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo u v) ↦
      Or.inl (sub_pos.mpr (hs.2.trans_le hvx)).ne').aestronglyMeasurable measurableSet_Ioo

omit [CompleteSpace E] in
private lemma equicontinuous_closure_convexHull_insert {a b : ℝ}
    {S : Set C(Icc a b, E)} (hS : Equicontinuous (fun w : S ↦ ⇑(w : C(Icc a b, E))))
    (w₀ : C(Icc a b, E)) :
    Equicontinuous (fun w : closure (convexHull ℝ (insert w₀ S)) ↦ ⇑(w : C(Icc a b, E))) := by
  rw [equicontinuous_iff_metric] at hS ⊢; intro x₀ ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hS x₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuous_iff.mp w₀.continuous x₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx ⟨w, hw⟩ ↦ ?_⟩
  let K : Set C(Icc a b, E) := {u | dist (u x) (u x₀) ≤ ε / 2}
  have hK_conv : Convex ℝ K := fun u₁ hu₁ u₂ hu₂ α β hα hβ hαβ ↦ by
    change dist ((α • u₁ + β • u₂) x) ((α • u₁ + β • u₂) x₀) ≤ ε / 2
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, dist_eq_norm]
    rw [show α • u₁ x + β • u₂ x - (α • u₁ x₀ + β • u₂ x₀) =
      α • (u₁ x - u₁ x₀) + β • (u₂ x - u₂ x₀) by module]
    calc ‖α • (u₁ x - u₁ x₀) + β • (u₂ x - u₂ x₀)‖
        ≤ α * dist (u₁ x) (u₁ x₀) + β * dist (u₂ x) (u₂ x₀) :=
          (norm_add_le _ _).trans (add_le_add
            (by rw [norm_smul, Real.norm_of_nonneg hα, dist_eq_norm])
            (by rw [norm_smul, Real.norm_of_nonneg hβ, dist_eq_norm]))
      _ ≤ α * (ε / 2) + β * (ε / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hu₁ hα) (mul_le_mul_of_nonneg_left hu₂ hβ)
      _ = ε / 2 := by rw [← add_mul, hαβ, one_mul]
  have hsub : closure (convexHull ℝ (insert w₀ S)) ⊆ K :=
    closure_minimal (convexHull_min (by
      rintro u (rfl | hu)
      · exact (hδ₂ x (hx.trans_le (min_le_right _ _))).le
      · exact (hδ₁ x (hx.trans_le (min_le_left _ _)) ⟨u, hu⟩).le) hK_conv)
      (isClosed_le ((continuous_eval_const x).dist (continuous_eval_const x₀)) continuous_const)
  exact (hsub hw).trans_lt (half_lt_self hε)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma continuous_kuratowskiMeasure_eval {a b : ℝ} {V : Set C(Icc a b, E)}
    (hV_bdd : Bornology.IsBounded V)
    (hV_eq : Equicontinuous (fun w : V ↦ ⇑(w : C(Icc a b, E)))) :
    Continuous (fun t : Icc a b ↦ kuratowskiMeasure ((fun w : C(Icc a b, E) ↦ w t) '' V)) := by
  rw [Metric.continuous_iff]; intro t₀ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := equicontinuous_iff_metric.mp hV_eq t₀ (ε / 4) (by positivity)
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have hstep : ∀ x y : Icc a b, (∀ w ∈ V, dist (w x) (w y) ≤ ε / 4) →
      kuratowskiMeasure ((fun w : C(Icc a b, E) ↦ w x) '' V) ≤
        kuratowskiMeasure ((fun w : C(Icc a b, E) ↦ w y) '' V) + 3 * (ε / 4) := fun x y hxy ↦ by
    have hy_bdd : Bornology.IsBounded ((fun w : C(Icc a b, E) ↦ w y) '' V) := by
      rcases isBounded_iff_forall_norm_le.mp hV_bdd with ⟨M, hM⟩
      exact isBounded_iff_forall_norm_le.mpr
        ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact (w.norm_coe_le_norm y).trans (hM w hw)⟩
    obtain ⟨d, ⟨hd0, T, hT_cov, hT_diam⟩, hd_lt⟩ :=
      exists_isFiniteDiamCover_lt hy_bdd (by positivity : (0 : ℝ) < ε / 4)
    classical
    let thick : Set E → Set E := fun U ↦ {z : E | ∃ u ∈ U, dist z u ≤ ε / 4}
    refine (kuratowskiMeasure_le_of_isFiniteDiamCover (d := d + 2 * (ε / 4))
      ⟨by linarith, T.image thick, ?_, ?_⟩).trans (by linarith)
    · rintro _ ⟨w, hw, rfl⟩
      rcases Set.mem_iUnion₂.mp (hT_cov ⟨w, hw, rfl⟩) with ⟨U, hUT, hyU⟩
      exact Set.mem_iUnion₂.mpr ⟨thick U, Finset.mem_image_of_mem thick hUT, w y, hyU, hxy w hw⟩
    · intro W hW; rcases Finset.mem_image.mp hW with ⟨U, hUT, rfl⟩
      have hdiam : ∀ z₁ ∈ thick U, ∀ z₂ ∈ thick U, dist z₁ z₂ ≤ d + 2 * (ε / 4) := by
        rintro z₁ ⟨u₁, hu₁, hz₁⟩ z₂ ⟨u₂, hu₂, hz₂⟩
        calc dist z₁ z₂ ≤ dist z₁ u₁ + dist u₁ z₂ := dist_triangle z₁ u₁ z₂
          _ ≤ dist z₁ u₁ + (dist u₁ u₂ + dist u₂ z₂) := add_le_add le_rfl (dist_triangle u₁ u₂ z₂)
          _ ≤ ε / 4 + (d + ε / 4) := add_le_add hz₁ (add_le_add
              ((Metric.dist_le_diam_of_mem (hT_diam U hUT).1 hu₁ hu₂).trans (hT_diam U hUT).2)
              (dist_comm z₂ u₂ ▸ hz₂))
          _ = d + 2 * (ε / 4) := by ring
      exact ⟨Metric.isBounded_iff.mpr ⟨d + 2 * (ε / 4), hdiam⟩,
        Metric.diam_le_of_forall_dist_le (by linarith) hdiam⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hstep t t₀ fun w hw ↦ (hδ t ht ⟨w, hw⟩).le
  have h2 := hstep t₀ t fun w hw ↦ by rw [dist_comm]; exact (hδ t ht ⟨w, hw⟩).le
  constructor <;> linarith

private lemma aestronglyMeasurable_f_comp
    {μ ν a b c d p q x : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ) (hx : x ∈ Ioc a b)
    {z : ℝ → E} (hmz : AEStronglyMeasurable z (volume.restrict (Ioc a x))) :
    AEStronglyMeasurable (fun s ↦ f s (z s)) (volume.restrict (Ioc a x)) := by
  let u := hmz.mk z; have hu : StronglyMeasurable u := hmz.stronglyMeasurable_mk
  refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter ℕ))
    (f := fun n s ↦ f s (hu.approx n s)) (fun n ↦ ?_) ?_
  · refine (Finset.stronglyMeasurable_sum (hu.approx n).range fun y _ ↦
      (h.hf_meas y).indicator ((hu.approx n).measurableSet_fiber y)).aestronglyMeasurable.congr
      (Eventually.of_forall fun s ↦ ?_)
    rw [Finset.sum_apply, Finset.sum_eq_single (hu.approx n s)]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro hnot; exact absurd (SimpleFunc.mem_range_self _ s) hnot
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, hmz.ae_eq_mk] with s hs hzu
    rw [hzu]; exact (h.hf_cont s ⟨hs.1, hs.2.trans hx.2⟩).continuousAt.tendsto.comp
      (hu.tendsto_approx s)

private lemma aestronglyMeasurable_f_cutoff
    {μ ν a b c d p q u v : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ)
    (hau : a ≤ u) (hvb : v ≤ b) (M : ℕ)
    {z : ℝ → E} (hmz : AEStronglyMeasurable (fun s ↦ f s (z s)) (volume.restrict (Ioc u v))) :
    AEStronglyMeasurable (fun s ↦ if ρ s ≤ (M : ℝ) then f s (z s) else 0)
      (volume.restrict (Ioc u v)) := by
  classical
  have hp_pos : 0 < p := lt_trans (one_div_pos.mpr h.hμ₀) h.hp
  have hmeas_ρ := (memLp_rho_Ioc hau hvb hp_pos h.hρ_nonneg h.hρ_int).aestronglyMeasurable
  have hset : MeasurableSet {s | hmeas_ρ.mk ρ s ≤ (M : ℝ)} :=
    hmeas_ρ.stronglyMeasurable_mk.measurable (measurableSet_Iic (a := (M : ℝ)))
  exact (hmz.indicator hset).congr (by
    filter_upwards [hmeas_ρ.ae_eq_mk] with s hsρ
    rw [Set.indicator_apply]; simp only [Set.mem_ofPred_eq, hsρ])

private lemma aestronglyMeasurable_real_cutoff
    {μ ν a b c d p q u v : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ)
    (hau : a ≤ u) (hvb : v ≤ b) (M : ℕ) {K : ℝ → ℝ}
    (hK : AEStronglyMeasurable K (volume.restrict (Ioc u v))) :
    AEStronglyMeasurable (fun s ↦ if ρ s ≤ (M : ℝ) then (0 : ℝ) else K s)
      (volume.restrict (Ioc u v)) := by
  classical
  have hp_pos : 0 < p := lt_trans (one_div_pos.mpr h.hμ₀) h.hp
  have hmeas_ρ := (memLp_rho_Ioc hau hvb hp_pos h.hρ_nonneg h.hρ_int).aestronglyMeasurable
  have hset : MeasurableSet {s | hmeas_ρ.mk ρ s ≤ (M : ℝ)} :=
    hmeas_ρ.stronglyMeasurable_mk.measurable (measurableSet_Iic (a := (M : ℝ)))
  exact (hK.indicator hset.compl).congr (by
    filter_upwards [hmeas_ρ.ae_eq_mk] with s hsρ
    by_cases hm : hmeas_ρ.mk ρ s ≤ (M : ℝ) <;>
      simp [hm, hsρ])

private lemma tendsto_setIntegral_Ioc_zero {a x R : ℝ} {K : ℝ → ℝ}
    (hax : a < x) (hker : IntegrableOn K (Ioc a x)) (hK_nn : ∀ s ∈ Ioc a x, 0 ≤ K s)
    (I : ℝ → Set ℝ) (hI_meas : ∀ δ, MeasurableSet (I δ))
    (hI_sub : ∀ δ ∈ Ioc 0 (x - a), I δ ⊆ Ioc a x)
    (hI_pt : ∀ s ∈ Ioc a x, ∀ᶠ δ in 𝓝[>] 0, s ∉ I δ) :
    Tendsto (fun δ : ℝ ↦ R * ∫ s in I δ, K s) (𝓝[>] 0) (𝓝 0) := by
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc a x)) (l := 𝓝[>] 0)
    (F := fun δ : ℝ ↦ (I δ).indicator K) (f := fun _ : ℝ ↦ (0 : ℝ)) K
    (Eventually.of_forall fun δ ↦ hker.aestronglyMeasurable.indicator (hI_meas δ))
    (by filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hax)] with δ _
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hmem : s ∈ I δ <;> simp [hmem, Real.norm_of_nonneg (hK_nn s hs), hK_nn s hs])
    hker (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
             refine tendsto_const_nhds.congr' ?_
             filter_upwards [hI_pt s hs] with δ hδ using by simp [hδ])
  simp only [integral_zero] at hdct
  have hmul := (tendsto_const_nhds (x := R)).mul (hdct.congr' (by
    filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hax)] with δ hδ
    rw [integral_indicator (hI_meas δ), Measure.restrict_restrict (hI_meas δ),
      inter_eq_left.mpr (hI_sub δ hδ)]))
  rwa [mul_zero] at hmul

private lemma kuratowskiMeasure_rpow_integral_le
    {μ ν a b c d p q x η : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ)
    (hx : x ∈ Ioc a b) (hηq : 0 < η * q + 1)
    {R : ℝ} (hR : 0 ≤ R) {V : Set C(Icc a b, E)} (hVB : V ⊆ Metric.closedBall 0 R)
    (hV_eq : Equicontinuous (fun w : V ↦ ⇑(w : C(Icc a b, E))))
    {W : Set (ℝ → E)} (hW_eq : W = weightedLift (hilferOrderParam μ ν) a b '' V)
    (hW_mem : ∀ z ∈ W, MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b z ∧
      weightedContinuousNorm (1 - hilferOrderParam μ ν) a b z ≤ R)
    (hαW_cont : ContinuousOn
      (fun s ↦ kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W)) (Ioc a b)) :
    kuratowskiMeasure ((fun z ↦ ∫ s in a..x, (x - s) ^ η • f s (z s)) '' W) ≤
      ∫ s in a..x, (x - s) ^ η * ρ s *
        kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W) := by
  set γ := hilferOrderParam μ ν; have hγ₁ := hilferOrderParam_le_one h.hμ₁.le h.hν₁
  obtain ⟨hp_pos, hq_pos, _, _, hqμ_pos, _⟩ := holder_exponent_props h.hμ₀ h.hp h.hq h.hpq
  have hqγ_pos : 0 < (γ - 1) * q + 1 := by
    have hμγ : μ ≤ γ := by dsimp [γ]; rw [hilferOrderParam_def]; nlinarith [h.hμ₁, h.hν₀]
    nlinarith [hq_pos, hμγ, hqμ_pos]
  rcases W.eq_empty_or_nonempty with rfl | hW_ne
  · simp only [Set.image_empty, kuratowskiMeasure_empty]
    exact intervalIntegral.integral_nonneg hx.1.le fun s hs ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
        (h.hρ_nonneg s ⟨hs.1, hs.2.trans hx.2⟩)) (by simp)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let K : ℝ → ℝ := fun s ↦ (x - s) ^ η * (s - a) ^ (γ - 1) * ρ s
  have hker_int : IntegrableOn K (Ioc a x) :=
    integrableOn_rpow_mul_rho h le_rfl hx.1.le le_rfl hx.2 hηq hqγ_pos
  have hK_nn : ∀ s ∈ Ioc a x, 0 ≤ K s := fun s hs ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
      (Real.rpow_nonneg (sub_pos.mpr hs.1).le _))
      (h.hρ_nonneg s (Ioc_subset_Icc_self ⟨hs.1, hs.2.trans hx.2⟩))
  have hlim_left := tendsto_setIntegral_Ioc_zero (R := R) hx.1 hker_int hK_nn
    (fun δ ↦ Ioc a (a + δ)) (fun _ ↦ measurableSet_Ioc)
    (fun _ hδ ↦ Ioc_subset_Ioc_right (by linarith [hδ.2]))
    (fun s hs ↦ by filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.1)] with δ hδ using
      fun hm ↦ not_le.mpr (by linarith [hδ.2]) hm.2)
  have hlim_right := tendsto_setIntegral_Ioc_zero (R := R) hx.1 hker_int hK_nn
    (fun δ ↦ Ioo (x - δ) x) (fun _ ↦ measurableSet_Ioo)
    (fun _ hδ ↦ Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left (by linarith [hδ.2])))
    (fun s hs ↦ by
      by_cases hsx : s = x
      · subst hsx; exact Eventually.of_forall fun _ hm ↦ lt_irrefl _ hm.2
      · filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr (lt_of_le_of_ne hs.2 hsx))] with δ hδ using
          fun hm ↦ not_lt.mpr (by linarith [hδ.2]) hm.1)
  obtain ⟨δ, ⟨hl, hr⟩, hδ_mem⟩ := ((((tendsto_order.mp hlim_left).2 (ε / 8) (by linarith)).and
    ((tendsto_order.mp hlim_right).2 (ε / 8) (by linarith))).and
    (Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hx.1)))).exists
  have hδ_l : R * (∫ s in a..(a + δ), K s) < ε / 8 := by
    rwa [intervalIntegral.integral_of_le (by linarith [hδ_mem.1.le])]
  have hδ_r : R * (∫ s in (x - δ)..x, K s) < ε / 8 := by
    rwa [intervalIntegral.integral_of_le (by linarith [hδ_mem.1.le]), integral_Ioc_eq_integral_Ioo]
  have hδ_pos : δ > 0 := hδ_mem.1; have hδ_small : a + δ < x - δ := by linarith [hδ_mem.2]
  let fM : ℕ → ℝ → E → E := fun M s y ↦ if ρ s ≤ (M : ℝ) then f s y else 0
  have hsub_mid : Ioc (a + δ) (x - δ) ⊆ Ioc a x := Ioc_subset_Ioc (by linarith) (by linarith)
  have hlim_M : Tendsto (fun M : ℕ ↦ R * ∫ s in (a + δ)..(x - δ),
      if ρ s ≤ (M : ℝ) then (0 : ℝ) else K s) atTop (𝓝 0) := by
    have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioc (a + δ) (x - δ))) (l := atTop)
      (F := fun M : ℕ ↦ fun s ↦ if ρ s ≤ (M : ℝ) then (0 : ℝ) else K s)
      (f := fun _ : ℝ ↦ (0 : ℝ)) K
      (Eventually.of_forall fun M ↦ aestronglyMeasurable_real_cutoff h (by linarith)
        (hx.2.trans' (by linarith)) M (hker_int.mono_set hsub_mid).aestronglyMeasurable)
      (Eventually.of_forall fun M ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hm : ρ s ≤ (M : ℝ) <;>
          simp [hm, Real.norm_of_nonneg (hK_nn s (hsub_mid hs)), hK_nn s (hsub_mid hs)])
      (hker_int.mono_set hsub_mid)
      (Eventually.of_forall fun s ↦ by
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (ρ s); refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop M₀] with M hM
        simp [hM₀.le.trans (Nat.cast_le.mpr hM)])
    simp only [← intervalIntegral.integral_of_le hδ_small.le] at hdct
    simpa [intervalIntegral.integral_zero] using (tendsto_const_nhds (x := R)).mul hdct
  obtain ⟨M, hM_lt⟩ := ((tendsto_order.mp hlim_M).2 (ε / 8) (by linarith)).exists
  have hzb : ∀ z ∈ W, ∀ s ∈ Ioc a b, ‖z s‖ ≤ (s - a) ^ (γ - 1) * R := fun z hz s hs ↦ by
    have hsa := sub_pos.mpr hs.1
    have hn := (norm_rpow_smul_le_weightedContinuousNorm (hW_mem z hz).1 hs).trans (hW_mem z hz).2
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hsa.le _)] at hn
    calc ‖z s‖ = (s - a) ^ (γ - 1) * ((s - a) ^ (1 - γ) * ‖z s‖) := by
          rw [← mul_assoc, mul_comm ((s - a) ^ (γ - 1)), rpow_sub_mul_sub_rpow_eq_one hsa, one_mul]
      _ ≤ (s - a) ^ (γ - 1) * R := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hsa.le _)
  have hfz_bd : ∀ z ∈ W, ∀ s ∈ Ioc a b, ‖f s (z s)‖ ≤ R * ((s - a) ^ (γ - 1) * ρ s) :=
    fun z hz s hs ↦ ((h.hf_bound s hs (z s)).trans (mul_le_mul_of_nonneg_left (hzb z hz s hs)
      (h.hρ_nonneg s (Ioc_subset_Icc_self hs)))).trans_eq (by ring)
  have hfM_bd : ∀ s ∈ Icc (a + δ) (x - δ), ∀ z ∈ W,
      ‖fM M s (z s)‖ ≤ (M : ℝ) * (δ ^ (γ - 1) * R) := by
    intro s hs z hz; dsimp only [fM]; split_ifs with hm
    · have hs_ab : s ∈ Ioc a b := ⟨by linarith [hs.1], hs.2.trans (by linarith [hx.2])⟩
      exact (hfz_bd z hz s hs_ab).trans_eq (by ring) |>.trans
        (mul_le_mul hm (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hδ_pos (by linarith [hs.1]) (sub_nonpos.mpr hγ₁)) hR)
          (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs_ab.1).le _) hR) (Nat.cast_nonneg M))
    · simp only [norm_zero]; positivity
  have hmeas_fz : ∀ z ∈ W, AEStronglyMeasurable (fun s ↦ f s (z s)) (volume.restrict (Ioc a x)) :=
    fun z hz ↦ aestronglyMeasurable_f_comp h hx (((hW_mem z hz).1.continuousOn_Ioc.mono
      (Ioc_subset_Ioc_right hx.2)).aestronglyMeasurable measurableSet_Ioc)
  have h_ii : ∀ z ∈ W, IntervalIntegrable (fun s ↦ (x - s) ^ η • f s (z s)) volume a x :=
    fun z hz ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
      refine (hker_int.const_mul R).mono'
        ((aestronglyMeasurable_sub_rpow_Ioc le_rfl).smul (hmeas_fz z hz)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)]
      exact (mul_le_mul_of_nonneg_left (hfz_bd z hz s ⟨hs.1, hs.2.trans hx.2⟩)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)).trans_eq (by ring)
  have hρ_ii : IntervalIntegrable ρ volume (a + δ) (x - δ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_small.le]
    have hp1 : 1 ≤ p := ((div_lt_one hp_pos).mp (by linarith [one_div_pos.mpr hq_pos, h.hpq])).le
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).add
      (h.hρ_int.mono_set (hsub_mid.trans (Ioc_subset_Ioc_right hx.2)))).mono'
      (memLp_rho_Ioc (u := a + δ) (v := x - δ) (by linarith) (hx.2.trans' (by linarith)) hp_pos
        h.hρ_nonneg h.hρ_int).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hρs := h.hρ_nonneg s (Ioc_subset_Icc_self ⟨(hsub_mid hs).1, (hsub_mid hs).2.trans hx.2⟩)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg hρs]
    rcases le_total (ρ s) 1 with hle1 | hge1
    · linarith [Real.rpow_nonneg hρs p]
    · have := Real.rpow_le_rpow_of_exponent_le hge1 hp1; rw [Real.rpow_one] at this; linarith
  have hszufla : kuratowskiMeasure
      ((fun z ↦ ∫ s in (a + δ)..(x - δ), (x - s) ^ η • fM M s (z s)) '' W) ≤
      ∫ s in (a + δ)..(x - δ), |(x - s) ^ η| * ρ s *
        kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W) := by
    refine szufla_kuratowski_integral_le (F := fun u s ↦ (u - s) ^ η) (t := x) hδ_small
      ((continuousOn_const.sub continuousOn_id).rpow_const
        fun (s : ℝ) (hs : s ∈ Icc (a + δ) (x - δ)) ↦
          Or.inl (ne_of_gt (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2]))) ?_ ?_
      (fun s hs ↦ h.hρ_nonneg s ⟨by linarith [hs.1], hs.2.trans (by linarith [hx.2])⟩)
      hρ_ii ?_ (hαW_cont.mono (Icc_subset_Ioc (by linarith) (hx.2.trans' (by linarith)))) ?_
    · intro z hz; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_small.le]
      refine (integrableOn_const (C := (M : ℝ) * (δ ^ (γ - 1) * R))
        (hs := measure_Ioc_lt_top.ne)).mono'
        (aestronglyMeasurable_f_cutoff h (by linarith) (hx.2.trans' (by linarith)) M
          ((hmeas_fz z hz).mono_measure (Measure.restrict_mono hsub_mid le_rfl))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using
        hfM_bd s (Ioc_subset_Icc_self hs) z hz
    · refine isBounded_iff_forall_norm_le.mpr ⟨(M : ℝ) * (δ ^ (γ - 1) * R), ?_⟩
      rintro _ ⟨s, hs, z, hz, rfl⟩; exact hfM_bd s hs z hz
    · refine isBounded_iff_forall_norm_le.mpr ⟨δ ^ (γ - 1) * R, ?_⟩
      rintro _ ⟨s, hs, z, hz, rfl⟩
      exact (hzb z hz s ⟨by linarith [hs.1], hs.2.trans (by linarith [hx.2])⟩).trans
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hδ_pos (by linarith [hs.1]) (sub_nonpos.mpr hγ₁)) hR)
    · intro s hs ε' hε'
      have hs_ab : s ∈ Ioc a b := ⟨by linarith [hs.1], hs.2.trans (by linarith [hx.2])⟩
      have hρs_nn : 0 ≤ ρ s := h.hρ_nonneg s (Ioc_subset_Icc_self hs_ab)
      let η₀ : ℝ := (ε' / 4) / (ρ s + 1)
      have hη₀_pos : 0 < η₀ := by positivity
      have hWs_bdd : Bornology.IsBounded ((fun z : ℝ → E ↦ z s) '' W) :=
        isBounded_iff_forall_norm_le.mpr ⟨(s - a) ^ (γ - 1) * R, by
          rintro _ ⟨z, hz, rfl⟩; exact hzb z hz s hs_ab⟩
      let Bstar : Set E := (fun z : ℝ → E ↦ z s) '' W + Metric.closedBall (0 : E) η₀
      have hB_bdd : Bornology.IsBounded Bstar := hWs_bdd.add Metric.isBounded_closedBall
      obtain ⟨r₁, hr₁_pos, hbig_bdd, hr₁_le⟩ :=
        h.hf_mnc Bstar hB_bdd s hs_ab (ε' / 2) (half_pos hε')
      have hpow_cont : ContinuousAt (fun u : ℝ ↦ (u - a) ^ (γ - 1)) s :=
        (continuousAt_id.sub continuousAt_const).rpow_const (Or.inl (sub_pos.mpr hs_ab.1).ne')
      obtain ⟨r_a, hr_a_pos, hr_a⟩ :=
        Metric.continuousAt_iff.mp hpow_cont ((η₀ / 2) / (R + 1)) (by positivity)
      have hsa_nn : 0 ≤ (s - a) ^ (γ - 1) := Real.rpow_nonneg (sub_pos.mpr hs_ab.1).le _
      obtain ⟨r_b, hr_b_pos, hr_b⟩ := equicontinuous_iff_metric.mp hV_eq
        ⟨s, Ioc_subset_Icc_self hs_ab⟩ ((η₀ / 2) / ((s - a) ^ (γ - 1) + 1)) (by positivity)
      let r : ℝ := min r₁ (min (r_a / 2) (r_b / 2))
      refine ⟨r, by positivity, ?_⟩
      let Sbig := {f u y | (u ∈ Ioc a b ∩ Metric.closedBall s r₁) (y ∈ Bstar)}
      have hsub_set : {fM M u (z u) | (u ∈ Icc (a + δ) (x - δ) ∩ Metric.closedBall s r) (z ∈ W)}
          ⊆ insert 0 Sbig := by
        rintro _ ⟨u, ⟨hu_icc, hu_ball⟩, z, hz, rfl⟩; dsimp only [fM]; split_ifs with hm
        · have hu_ab : u ∈ Ioc a b := ⟨by linarith [hu_icc.1], hu_icc.2.trans (by linarith [hx.2])⟩
          have hu_ball1 : u ∈ Metric.closedBall s r₁ :=
            Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hu_ball).trans (min_le_left _ _))
          have hzu_mem : z u ∈ Bstar := by
            have hzW : z ∈ weightedLift γ a b '' V := hW_eq ▸ hz
            rcases hzW with ⟨w, hwV, rfl⟩
            have hd_ra : dist u s < r_a := (Metric.mem_closedBall.mp hu_ball).trans_lt
              ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_a_pos)))
            have hd_rb : dist (⟨u, Ioc_subset_Icc_self hu_ab⟩ : Icc a b)
                ⟨s, Ioc_subset_Icc_self hs_ab⟩ < r_b := by
              rw [Subtype.dist_eq]
              exact (Metric.mem_closedBall.mp hu_ball).trans_lt
                ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
                  (half_lt_self hr_b_pos)))
            have hpow_diff : |(u - a) ^ (γ - 1) - (s - a) ^ (γ - 1)| < (η₀ / 2) / (R + 1) := by
              simpa [Real.dist_eq] using hr_a hd_ra
            have hw_diff : dist (w ⟨u, Ioc_subset_Icc_self hu_ab⟩)
                (w ⟨s, Ioc_subset_Icc_self hs_ab⟩) < (η₀ / 2) / ((s - a) ^ (γ - 1) + 1) :=
              hr_b ⟨u, Ioc_subset_Icc_self hu_ab⟩ hd_rb ⟨w, hwV⟩
            have hw_norm : ‖w ⟨u, Ioc_subset_Icc_self hu_ab⟩‖ ≤ R := by
              refine (w.norm_coe_le_norm _).trans ?_
              simpa [Metric.mem_closedBall, dist_zero_right] using hVB hwV
            have hsplit : weightedLift γ a b w u - weightedLift γ a b w s =
                ((u - a) ^ (γ - 1) - (s - a) ^ (γ - 1)) • w ⟨u, Ioc_subset_Icc_self hu_ab⟩ +
                (s - a) ^ (γ - 1) •
                  (w ⟨u, Ioc_subset_Icc_self hu_ab⟩ - w ⟨s, Ioc_subset_Icc_self hs_ab⟩) := by
              rw [weightedLift_apply_Ioc w hu_ab, weightedLift_apply_Ioc w hs_ab, sub_smul,
                smul_sub]
              abel
            have hnorm_le : ‖weightedLift γ a b w u - weightedLift γ a b w s‖ ≤ η₀ := by
              have h1 : ‖((u - a) ^ (γ - 1) - (s - a) ^ (γ - 1)) •
                    w ⟨u, Ioc_subset_Icc_self hu_ab⟩‖ ≤ η₀ / 2 := by
                rw [norm_smul, Real.norm_eq_abs]
                calc |(u - a) ^ (γ - 1) - (s - a) ^ (γ - 1)| * ‖w ⟨u, Ioc_subset_Icc_self hu_ab⟩‖
                    ≤ ((η₀ / 2) / (R + 1)) * R := mul_le_mul hpow_diff.le hw_norm
                      (norm_nonneg _) (by positivity)
                  _ = (η₀ / 2) * (R / (R + 1)) := by ring
                  _ ≤ (η₀ / 2) * 1 := mul_le_mul_of_nonneg_left
                      ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
                  _ = η₀ / 2 := mul_one _
              have h2 : ‖(s - a) ^ (γ - 1) •
                    (w ⟨u, Ioc_subset_Icc_self hu_ab⟩ - w ⟨s, Ioc_subset_Icc_self hs_ab⟩)‖ ≤
                    η₀ / 2 := by
                rw [norm_smul, Real.norm_of_nonneg hsa_nn, ← dist_eq_norm]
                calc (s - a) ^ (γ - 1) * dist (w ⟨u, Ioc_subset_Icc_self hu_ab⟩)
                      (w ⟨s, Ioc_subset_Icc_self hs_ab⟩)
                    ≤ (s - a) ^ (γ - 1) * ((η₀ / 2) / ((s - a) ^ (γ - 1) + 1)) :=
                      mul_le_mul_of_nonneg_left hw_diff.le hsa_nn
                  _ = (η₀ / 2) * ((s - a) ^ (γ - 1) / ((s - a) ^ (γ - 1) + 1)) := by ring
                  _ ≤ (η₀ / 2) * 1 := mul_le_mul_of_nonneg_left
                      ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
                  _ = η₀ / 2 := mul_one _
              exact (hsplit ▸ norm_add_le _ _).trans (by linarith)
            refine ⟨weightedLift γ a b w s, ⟨weightedLift γ a b w, hz, rfl⟩,
              weightedLift γ a b w u - weightedLift γ a b w s,
              mem_closedBall_zero_iff.mpr hnorm_le, add_sub_cancel _ _⟩
          exact Or.inr ⟨u, ⟨hu_ab, hu_ball1⟩, z u, hzu_mem, rfl⟩
        · exact Or.inl rfl
      have hins_eq : kuratowskiMeasure (insert (0 : E) Sbig) = kuratowskiMeasure Sbig := by
        rw [Set.insert_eq, kuratowskiMeasure_union (Set.finite_singleton (0 : E)).isBounded
          hbig_bdd, kuratowskiMeasure_singleton, max_eq_right (kuratowskiMeasure_nonneg hbig_bdd)]
      have hB_km : kuratowskiMeasure Bstar ≤
          kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W) + 2 * η₀ :=
        (kuratowskiMeasure_add_le hWs_bdd Metric.isBounded_closedBall).trans
          (add_le_add le_rfl ((kuratowskiMeasure_le_diam Metric.isBounded_closedBall).trans
            (Metric.diam_closedBall hη₀_pos.le)))
      have hη₀_mul : ρ s * (2 * η₀) ≤ ε' / 2 := by
        calc ρ s * (2 * η₀) = (ε' / 2) * (ρ s / (ρ s + 1)) := by dsimp [η₀]; ring
          _ ≤ (ε' / 2) * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
          _ = ε' / 2 := mul_one _
      calc kuratowskiMeasure
            {fM M u (z u) | (u ∈ Icc (a + δ) (x - δ) ∩ Metric.closedBall s r) (z ∈ W)}
          ≤ kuratowskiMeasure (insert (0 : E) Sbig) :=
            kuratowskiMeasure_mono hsub_set
              ((Set.finite_singleton (0 : E)).isBounded.union hbig_bdd)
        _ = kuratowskiMeasure Sbig := hins_eq
        _ ≤ ρ s * kuratowskiMeasure Bstar + ε' / 2 := hr₁_le
        _ ≤ ρ s * (kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W) + 2 * η₀) + ε' / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hB_km hρs_nn) le_rfl
        _ ≤ ρ s * kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W) + ε' := by linarith
  have hint_mono : (∫ s in (a + δ)..(x - δ), |(x - s) ^ η| * ρ s *
      kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W)) ≤
      ∫ s in a..x, (x - s) ^ η * ρ s * kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W) := by
    rw [intervalIntegral.integral_of_le hδ_small.le, intervalIntegral.integral_of_le hx.1.le]
    have hαW_nn : ∀ s ∈ Ioc a x, 0 ≤ kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W) :=
      fun s hs ↦ kuratowskiMeasure_nonneg (isBounded_iff_forall_norm_le.mpr
        ⟨(s - a) ^ (γ - 1) * R, by
          rintro _ ⟨z, hz, rfl⟩; exact hzb z hz s ⟨hs.1, hs.2.trans hx.2⟩⟩)
    have hαW_le : ∀ s ∈ Ioc a x, kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W) ≤
        (2 * R) * (s - a) ^ (γ - 1) := fun s hs ↦ by
      have hdiam : ∀ y₁ ∈ (fun z : ℝ → E ↦ z s) '' W, ∀ y₂ ∈ (fun z : ℝ → E ↦ z s) '' W,
          dist y₁ y₂ ≤ (2 * R) * (s - a) ^ (γ - 1) := by
        rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩; rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans ((add_le_add (hzb z₁ hz₁ s ⟨hs.1, hs.2.trans hx.2⟩)
          (hzb z₂ hz₂ s ⟨hs.1, hs.2.trans hx.2⟩)).trans_eq (by ring))
      exact (kuratowskiMeasure_le_diam
        (Metric.isBounded_iff.mpr ⟨(2 * R) * (s - a) ^ (γ - 1), hdiam⟩)).trans
        (Metric.diam_le_of_forall_dist_le
          (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_pos.mpr hs.1).le _)) hdiam)
    have hfull_int : IntegrableOn (fun s ↦ (x - s) ^ η * ρ s *
        kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W)) (Ioc a x) := by
      refine (hker_int.const_mul (2 * R)).mono'
        (((aestronglyMeasurable_sub_rpow_Ioc le_rfl).mul
          (memLp_rho_Ioc le_rfl hx.2 hp_pos h.hρ_nonneg h.hρ_int).aestronglyMeasurable).mul
          ((hαW_cont.mono (Ioc_subset_Ioc_right hx.2)).aestronglyMeasurable measurableSet_Ioc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hρs := h.hρ_nonneg s (Ioc_subset_Icc_self ⟨hs.1, hs.2.trans hx.2⟩)
      have hks : 0 ≤ (x - s) ^ η := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hks hρs) (hαW_nn s hs))]
      exact (mul_le_mul_of_nonneg_left (hαW_le s hs) (mul_nonneg hks hρs)).trans_eq (by ring)
    have hcongr_abs : (∫ s in Ioc (a + δ) (x - δ),
        |(x - s) ^ η| * ρ s * kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W)) =
        ∫ s in Ioc (a + δ) (x - δ),
          (x - s) ^ η * ρ s * kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W) :=
      setIntegral_congr_fun measurableSet_Ioc fun s (hs : s ∈ Ioc (a + δ) (x - δ)) ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)]
    rw [hcongr_abs]
    exact setIntegral_mono_set hfull_int
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
        (h.hρ_nonneg s (Ioc_subset_Icc_self ⟨hs.1, hs.2.trans hx.2⟩))) (hαW_nn s hs))
      (Eventually.of_forall hsub_mid)
  let g₁ := fun z : ℝ → E ↦ ∫ s in a..x, (x - s) ^ η • f s (z s)
  let g₂ := fun z : ℝ → E ↦ ∫ s in (a + δ)..(x - δ), (x - s) ^ η • fM M s (z s)
  have herr_le : ∀ z ∈ W, ‖g₁ z - g₂ z‖ ≤ 3 * (ε / 8) := fun z hz ↦ by
    have hsub1 : uIcc a (a + δ) ⊆ uIcc a x := by
      rw [uIcc_of_le (by linarith), uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right (by linarith)
    have hsub2 : uIcc (a + δ) x ⊆ uIcc a x := by
      rw [uIcc_of_le (by linarith), uIcc_of_le hx.1.le]; exact Icc_subset_Icc_left (by linarith)
    have hsub3 : uIcc (a + δ) (x - δ) ⊆ uIcc (a + δ) x := by
      rw [uIcc_of_le hδ_small.le, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right (by linarith)
    have hsub4 : uIcc (x - δ) x ⊆ uIcc (a + δ) x := by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left (by linarith)
    have h_ii_M : IntervalIntegrable (fun s ↦ (x - s) ^ η • fM M s (z s))
        volume (a + δ) (x - δ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_small.le]
      refine ((hker_int.mono_set hsub_mid).const_mul R).mono'
        ((aestronglyMeasurable_sub_rpow_Ioc (by linarith : x - δ ≤ x)).smul
          (aestronglyMeasurable_f_cutoff h (by linarith) (hx.2.trans' (by linarith)) M
            ((hmeas_fz z hz).mono_measure (Measure.restrict_mono hsub_mid le_rfl)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)]
      dsimp only [fM]; split_ifs with hm
      · exact (mul_le_mul_of_nonneg_left
          (hfz_bd z hz s ⟨by linarith [hs.1], hs.2.trans (by linarith [hx.2])⟩)
          (Real.rpow_nonneg (by linarith [hs.2]) _)).trans_eq (by ring)
      · simp only [norm_zero, mul_zero]; exact mul_nonneg hR (hK_nn s (hsub_mid hs))
    have hdiff_eq : g₁ z - g₂ z = (∫ s in a..(a + δ), (x - s) ^ η • f s (z s)) +
        (∫ s in (a + δ)..(x - δ), (x - s) ^ η • (f s (z s) - fM M s (z s))) +
        (∫ s in (x - δ)..x, (x - s) ^ η • f s (z s)) := by
      dsimp only [g₁, g₂]
      rw [← intervalIntegral.integral_add_adjacent_intervals
            ((h_ii z hz).mono_set hsub1) ((h_ii z hz).mono_set hsub2),
        ← intervalIntegral.integral_add_adjacent_intervals
          (((h_ii z hz).mono_set hsub2).mono_set hsub3)
          (((h_ii z hz).mono_set hsub2).mono_set hsub4),
        add_sub_assoc, ← sub_add_eq_add_sub, ← add_assoc,
        ← intervalIntegral.integral_sub (((h_ii z hz).mono_set hsub2).mono_set hsub3) h_ii_M]
      congr 2; exact intervalIntegral.integral_congr fun s _ ↦ (smul_sub _ _ _).symm
    have hb1 : ‖∫ s in a..(a + δ), (x - s) ^ η • f s (z s)‖ ≤ ε / 8 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (norm_integral_le_of_norm_le
        ((hker_int.mono_set (Ioc_subset_Ioc_right (by linarith))).const_mul R) ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)]
        exact (mul_le_mul_of_nonneg_left
          (hfz_bd z hz s ⟨hs.1, hs.2.trans (by linarith [hx.2])⟩)
          (Real.rpow_nonneg (by linarith [hs.2]) _)).trans_eq (by ring)
      · rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith)]; exact hδ_l.le
    have hb3 : ‖∫ s in (x - δ)..x, (x - s) ^ η • f s (z s)‖ ≤ ε / 8 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (norm_integral_le_of_norm_le
        ((hker_int.mono_set (Ioc_subset_Ioc_left (by linarith))).const_mul R) ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)]
        exact (mul_le_mul_of_nonneg_left
          (hfz_bd z hz s ⟨by linarith [hs.1], hs.2.trans hx.2⟩)
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)).trans_eq (by ring)
      · rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith)]; exact hδ_r.le
    have hb2 : ‖∫ s in (a + δ)..(x - δ),
        (x - s) ^ η • (f s (z s) - fM M s (z s))‖ ≤ ε / 8 := by
      rw [intervalIntegral.integral_of_le hδ_small.le]
      have hdom : IntegrableOn (fun s ↦ R * (if ρ s ≤ (M : ℝ) then (0 : ℝ) else K s))
          (Ioc (a + δ) (x - δ)) := by
        refine ((hker_int.mono_set hsub_mid).const_mul R).mono'
          ((continuousOn_const.aestronglyMeasurable measurableSet_Ioc).mul
            (aestronglyMeasurable_real_cutoff h (by linarith) (hx.2.trans' (by linarith)) M
              (hker_int.mono_set hsub_mid).aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hm : ρ s ≤ (M : ℝ)
        · simp only [hm, ↓reduceIte, mul_zero, norm_zero]
          exact mul_nonneg hR (hK_nn s (hsub_mid hs))
        · simp only [hm, ↓reduceIte, norm_mul, Real.norm_of_nonneg hR,
            Real.norm_of_nonneg (hK_nn s (hsub_mid hs)), le_refl]
      refine (norm_integral_le_of_norm_le hdom ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)]
        dsimp only [fM]; split_ifs with hm
        · simp
        · rw [sub_zero]
          exact (mul_le_mul_of_nonneg_left
            (hfz_bd z hz s ⟨by linarith [hs.1], hs.2.trans (by linarith [hx.2])⟩)
            (Real.rpow_nonneg (by linarith [hs.2]) _)).trans_eq (by ring)
      · rw [integral_const_mul, ← intervalIntegral.integral_of_le hδ_small.le]; exact hM_lt.le
    rw [hdiff_eq]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  have hg₂_bdd : Bornology.IsBounded (g₂ '' W) := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨((M : ℝ) * (δ ^ (γ - 1) * R)) * ∫ s in (a + δ)..(x - δ), (x - s) ^ η, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only [g₂]; rw [intervalIntegral.integral_of_le hδ_small.le,
      intervalIntegral.integral_of_le hδ_small.le, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((((continuousOn_const.sub continuousOn_id).rpow_const
      fun (s : ℝ) (hs : s ∈ Icc (a + δ) (x - δ)) ↦ Or.inl (ne_of_gt (by
        dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2]))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)]
    exact (mul_le_mul_of_nonneg_left (hfM_bd s (Ioc_subset_Icc_self hs) z hz)
      (Real.rpow_nonneg (by linarith [hs.2]) _)).trans_eq (by ring)
  have hsub_ball : g₁ '' W ⊆ g₂ '' W + Metric.closedBall 0 (3 * (ε / 8)) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨g₂ z, ⟨z, hz, rfl⟩, g₁ z - g₂ z,
      mem_closedBall_zero_iff.mpr (herr_le z hz), add_sub_cancel _ _⟩
  have hball_km : kuratowskiMeasure (Metric.closedBall (0 : E) (3 * (ε / 8))) ≤ 6 * (ε / 8) :=
    (kuratowskiMeasure_le_diam Metric.isBounded_closedBall).trans
      ((Metric.diam_closedBall (by positivity)).trans_eq (by ring))
  calc kuratowskiMeasure (g₁ '' W)
      ≤ kuratowskiMeasure (g₂ '' W + Metric.closedBall 0 (3 * (ε / 8))) :=
        kuratowskiMeasure_mono hsub_ball (hg₂_bdd.add Metric.isBounded_closedBall)
    _ ≤ kuratowskiMeasure (g₂ '' W) + kuratowskiMeasure (Metric.closedBall 0 (3 * (ε / 8))) :=
        kuratowskiMeasure_add_le hg₂_bdd Metric.isBounded_closedBall
    _ ≤ ((∫ s in a..x, (x - s) ^ η * ρ s * kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W)) +
          6 * (ε / 8)) := add_le_add (hszufla.trans hint_mono) hball_km
    _ ≤ (∫ s in a..x, (x - s) ^ η * ρ s * kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W)) + ε := by
        linarith

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma isBounded_finset_sum {ι : Type*} (s : Finset ι) (S : ι → Set E)
    (hS : ∀ i ∈ s, Bornology.IsBounded (S i)) : Bornology.IsBounded (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction with
  | empty => exact Bornology.isBounded_singleton
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hS i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma sum_mem_finset_sum {ι : Type*} (s : Finset ι) (S : ι → Set E)
    (x : ι → E) (hx : ∀ i ∈ s, x i ∈ S i) : (∑ i ∈ s, x i) ∈ ∑ i ∈ s, S i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Set.add_mem_add (hx i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))

omit [NormedSpace ℝ E] in
private lemma isCompact_of_equicontinuous_of_kuratowskiMeasure_eval_eq_zero
    {a b : ℝ} {V : Set C(Icc a b, E)} (hV_closed : IsClosed V)
    (hV_eq : Equicontinuous (fun w : V ↦ ⇑(w : C(Icc a b, E))))
    (hV_pt : ∀ x : Icc a b, Bornology.IsBounded ((fun w : C(Icc a b, E) ↦ w x) '' V) ∧
      kuratowskiMeasure ((fun w : C(Icc a b, E) ↦ w x) '' V) = 0) : IsCompact V := by
  have hclemb : Topology.IsClosedEmbedding
      (ContinuousMap.toUniformOnFunIsCompact (α := Icc a b) (β := E)) :=
    ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, by
      rw [ContinuousMap.range_toUniformOnFunIsCompact]
      exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith⟩
  have hV_comp_cl : IsCompact (closure V) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {S : Set (Icc a b) | IsCompact S}) (fun _ hK ↦ hK) hclemb
      (fun K _ ↦ hV_eq.equicontinuousOn K)
      (fun _ _ x _ ↦ ⟨closure ((fun w : C(Icc a b, E) ↦ w x) '' V),
        (kuratowskiMeasure_eq_zero_iff_isCompact_closure (hV_pt x).1).mp (hV_pt x).2,
        fun _ hw ↦ subset_closure ⟨_, hw, rfl⟩⟩)
  rwa [hV_closed.closure_eq] at hV_comp_cl

/-- **Step 4**: Mönch's compactness condition for `nonlocalProfileMap` on
`Metric.closedBall 0 R` ($R \ge 0$): every subset $V \subseteq \overline{B}(0, R)$ satisfying
$V = \overline{\mathrm{co}}(\{0\} \cup T(V))$ has $\alpha(V) = 0$. -/
theorem monch_condition_nonlocalProfileMap
    {μ ν a b c d p q : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ)
    {R : ℝ} (hR : 0 ≤ R) {V : Set C(Icc a b, E)} (hVB : V ⊆ Metric.closedBall 0 R)
    (hVeq : V = closure (convexHull ℝ (insert 0 (nonlocalProfileMap μ ν a b c d τ lam f '' V)))) :
    kuratowskiMeasure V = 0 := by
  rcases V.eq_empty_or_nonempty with rfl | hV_ne; · exact kuratowskiMeasure_empty
  have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, h.hab.le⟩⟩
  set γ := hilferOrderParam μ ν; set A := nonlocalBoundaryConst μ ν a τ lam
  have hγ₀ := hilferOrderParam_pos h.hμ₀ h.hμ₁.le h.hν₀
  have hγ₁ := hilferOrderParam_le_one h.hμ₁.le h.hν₁
  have hμγ : μ ≤ γ := by dsimp [γ]; rw [hilferOrderParam_def]; nlinarith [h.hμ₁, h.hν₀]
  have h1γμ : 0 < 1 - γ + μ := by linarith [h.hμ₀, hγ₁]
  obtain ⟨hp_pos, hq_pos, _, _, hqμ_pos, _⟩ := holder_exponent_props h.hμ₀ h.hp h.hq h.hpq
  have hqγ_pos : 0 < (γ - 1) * q + 1 := by nlinarith
  have hqμγ_pos : 0 < (1 - γ + μ - 1) * q + 1 := by
    rw [show 1 - γ + μ - 1 = μ - γ by ring]; nlinarith
  have hGμ := (Real.Gamma_pos_of_pos h.hμ₀).le; have hGγ := (Real.Gamma_pos_of_pos hγ₀).le
  have hG1γμ := (Real.Gamma_pos_of_pos h1γμ).le
  have hΛ := (betaLambda_pos h.hμ₀ hμγ h.hp h.hq h.hpq).le
  have hΔ := (betaDelta_pos h.hμ₀ hμγ hγ₁ h.hp h.hq h.hpq).le
  have hV_bdd : Bornology.IsBounded V := Metric.isBounded_closedBall.subset hVB
  have hTV_eq : Equicontinuous
      (fun u : (nonlocalProfileMap μ ν a b c d τ lam f '' V) ↦ ⇑(u : C(Icc a b, E))) := by
    rw [equicontinuous_iff_metric]; intro x₀ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      equicontinuous_iff_metric.mp (equicontinuous_nonlocalProfileMap_image h hR) x₀ ε hε
    refine ⟨δ, hδ_pos, fun x hx ⟨_, ⟨w, hw, rfl⟩⟩ ↦ hδ x hx ⟨w, hVB hw⟩⟩
  have hV_eq : Equicontinuous (fun w : V ↦ ⇑(w : C(Icc a b, E))) := by
    have heq := equicontinuous_iff_metric.mp (equicontinuous_closure_convexHull_insert hTV_eq 0)
    rw [equicontinuous_iff_metric]; intro x₀ ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := heq x₀ ε hε
    refine ⟨δ, hδ_pos, fun x hx ⟨w, hw⟩ ↦ hδ x hx ⟨w, hVeq ▸ hw⟩⟩
  let v : Icc a b → ℝ := fun t ↦ kuratowskiMeasure ((fun w : C(Icc a b, E) ↦ w t) '' V)
  have hv_cont : Continuous v := continuous_kuratowskiMeasure_eval hV_bdd hV_eq
  have hv_bdd_set : ∀ t : Icc a b, Bornology.IsBounded ((fun w : C(Icc a b, E) ↦ w t) '' V) :=
    fun t ↦ isBounded_iff_forall_norm_le.mpr ⟨R, by
      rintro _ ⟨w, hw, rfl⟩
      refine (w.norm_coe_le_norm t).trans ?_
      simpa [Metric.mem_closedBall, dist_zero_right] using hVB hw⟩
  have hv_nn : ∀ t : Icc a b, 0 ≤ v t := fun t ↦ kuratowskiMeasure_nonneg (hv_bdd_set t)
  obtain ⟨t_star, _, ht_star_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hv_cont.continuousOn
  set M_v : ℝ := v t_star; have hM_v_nn : 0 ≤ M_v := hv_nn t_star
  let W : Set (ℝ → E) := weightedLift γ a b '' V
  have hW_mem : ∀ z ∈ W,
      MemWeightedContinuousOn (1 - γ) a b z ∧ weightedContinuousNorm (1 - γ) a b z ≤ R := by
    rintro _ ⟨w, hw, rfl⟩; refine ⟨memWeightedContinuousOn_weightedLift γ a b w, ?_⟩
    rw [norm_weightedLift_eq h.hab]; simpa [Metric.mem_closedBall, dist_zero_right] using hVB hw
  have hW_slice : ∀ s (hs : s ∈ Ioc a b), (fun z : ℝ → E ↦ z s) '' W =
      ((s - a) ^ (γ - 1)) • ((fun w : C(Icc a b, E) ↦ w ⟨s, Ioc_subset_Icc_self hs⟩) '' V) :=
    fun s hs ↦ by
      ext y; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w ⟨s, Ioc_subset_Icc_self hs⟩, ⟨w, hw, rfl⟩, (weightedLift_apply_Ioc w hs).symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨weightedLift γ a b w, ⟨w, hw, rfl⟩, weightedLift_apply_Ioc w hs⟩
  have hαW_eq : ∀ s (hs : s ∈ Ioc a b), kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W) =
      (s - a) ^ (γ - 1) * v ⟨s, Ioc_subset_Icc_self hs⟩ := fun s hs ↦ by
    rw [hW_slice s hs, kuratowskiMeasure_smul _ (hv_bdd_set _),
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.1) _)]
  have hαW_cont : ContinuousOn (fun s ↦ kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W)) (Ioc a b) :=
    ((ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
      fun s (hs : s ∈ Ioc a b) ↦ Or.inl (sub_pos.mpr hs.1).ne').mul
      (hv_cont.comp (Continuous.subtype_mk
        (continuous_const.max (continuous_const.min continuous_id)) _)).continuousOn).congr
      fun s hs ↦ by rw [hαW_eq s hs]; congr 2; exact (clampIcc_of_mem_Ioc h.hab.le hs).symm
  have hv_Ioc_le : ∀ t (ht : t ∈ Ioc a b), v ⟨t, Ioc_subset_Icc_self ht⟩ ≤
      nonlocalContractionBound μ ν a b c d p q τ lam ((∫ s in a..b, ρ s ^ p) ^ (1 / p)) * M_v := by
    intro t ht; have hta := sub_pos.mpr ht.1
    let eval_t : C(Icc a b, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ ⟨t, Ioc_subset_Icc_self ht⟩
    let S₀ := eval_t '' (nonlocalProfileMap μ ν a b c d τ lam f '' V)
    have hev_TV_bdd : Bornology.IsBounded S₀ :=
      (hv_bdd_set ⟨t, Ioc_subset_Icc_self ht⟩).subset (Set.image_mono (calc
        nonlocalProfileMap μ ν a b c d τ lam f '' V
          ⊆ insert 0 (nonlocalProfileMap μ ν a b c d τ lam f '' V) := Set.subset_insert 0 _
        _ ⊆ convexHull ℝ _ := subset_convexHull ℝ _
        _ ⊆ closure _ := subset_closure
        _ = V := hVeq.symm))
    have hv_le_TV : v ⟨t, Ioc_subset_Icc_self ht⟩ ≤ kuratowskiMeasure S₀ := by
      have hsub1 : eval_t '' V ⊆ closure (convexHull ℝ (insert (0 : E) S₀)) := by
        calc eval_t '' V = eval_t '' closure (convexHull ℝ
              (insert 0 (nonlocalProfileMap μ ν a b c d τ lam f '' V))) := by rw [← hVeq]
          _ ⊆ closure (eval_t '' convexHull ℝ
                (insert 0 (nonlocalProfileMap μ ν a b c d τ lam f '' V))) :=
              image_closure_subset_closure_image eval_t.continuous
          _ = closure (convexHull ℝ (insert (0 : E) S₀)) := by
              congr 1; exact (eval_t.toLinearMap.image_convexHull _).trans
                (by rw [Set.image_insert_eq, map_zero]; rfl)
      have hins_bdd' : Bornology.IsBounded (insert (0 : E) S₀) :=
        Set.insert_eq (0 : E) _ ▸ ((Set.finite_singleton (0 : E)).isBounded.union hev_TV_bdd)
      calc v ⟨t, Ioc_subset_Icc_self ht⟩
          ≤ kuratowskiMeasure (closure (convexHull ℝ (insert (0 : E) S₀))) :=
            kuratowskiMeasure_mono hsub1
              (Metric.isBounded_closure_iff.mpr (isBounded_convexHull hins_bdd'))
        _ = kuratowskiMeasure (insert (0 : E) S₀) := by
            rw [kuratowskiMeasure_closure (isBounded_convexHull hins_bdd'),
              kuratowskiMeasure_convexHull hins_bdd']
        _ = kuratowskiMeasure S₀ := by
            rw [Set.insert_eq, kuratowskiMeasure_union (Set.finite_singleton (0 : E)).isBounded
              hev_TV_bdd, kuratowskiMeasure_singleton,
              max_eq_right (kuratowskiMeasure_nonneg hev_TV_bdd)]
    let S_int : ℝ → ℝ → Set E :=
      fun y η' ↦ (fun z ↦ ∫ s in a..y, (y - s) ^ η' • f s (z s)) '' W
    have hS_int_le : ∀ {y η' : ℝ}, y ∈ Ioc a b → 0 < η' * q + 1 →
        Bornology.IsBounded (S_int y η') ∧
        kuratowskiMeasure (S_int y η') ≤
          (∫ s in a..y, (y - s) ^ η' * (s - a) ^ (γ - 1) * ρ s) * M_v := fun {y η'} hy hη'q ↦ by
      have hker_y := integrableOn_rpow_mul_rho h le_rfl hy.1.le le_rfl hy.2 hη'q hqγ_pos
      have hpt_y : ∀ s ∈ Ioc a y,
          (y - s) ^ η' * ρ s * kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W) ≤
            (y - s) ^ η' * (s - a) ^ (γ - 1) * ρ s * M_v := fun s hs ↦ by
        have hs_ab : s ∈ Ioc a b := ⟨hs.1, hs.2.trans hy.2⟩; rw [hαW_eq s hs_ab]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht_star_max trivial)
          (Real.rpow_nonneg (sub_pos.mpr hs.1).le _))
          (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
            (h.hρ_nonneg s (Ioc_subset_Icc_self hs_ab)))).trans_eq (by ring)
      have hint_le :
          (∫ s in a..y, (y - s) ^ η' * ρ s * kuratowskiMeasure ((fun z : ℝ → E ↦ z s) '' W)) ≤
          (∫ s in a..y, (y - s) ^ η' * (s - a) ^ (γ - 1) * ρ s) * M_v := by
        rw [intervalIntegral.integral_of_le hy.1.le, intervalIntegral.integral_of_le hy.1.le,
          ← integral_mul_const]
        refine setIntegral_mono_on_ae ?_ (hker_y.mul_const M_v) measurableSet_Ioc
          (Eventually.of_forall hpt_y)
        refine (hker_y.mul_const M_v).mono'
          (((aestronglyMeasurable_sub_rpow_Ioc le_rfl).mul
            (memLp_rho_Ioc le_rfl hy.2 hp_pos h.hρ_nonneg h.hρ_int).aestronglyMeasurable).mul
            ((hαW_cont.mono (Ioc_subset_Ioc_right hy.2)).aestronglyMeasurable measurableSet_Ioc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs_ab : s ∈ Ioc a b := ⟨hs.1, hs.2.trans hy.2⟩
        rw [Real.norm_of_nonneg (by
          rw [hαW_eq s hs_ab]
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
            (h.hρ_nonneg s (Ioc_subset_Icc_self hs_ab)))
            (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.1).le _) (hv_nn _)))]
        exact hpt_y s hs
      have hbdd_S : Bornology.IsBounded (S_int y η') := by
        refine isBounded_iff_forall_norm_le.mpr
          ⟨R * ∫ s in a..y, (y - s) ^ η' * (s - a) ^ (γ - 1) * ρ s, ?_⟩
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        have hwB := hVB hw; rw [Metric.mem_closedBall, dist_zero_right] at hwB
        exact (norm_subinterval_rpow_smul_le h hwB le_rfl hy.1.le le_rfl hy.2 hη'q).trans_eq rfl
      refine ⟨hbdd_S, ?_⟩
      exact (kuratowskiMeasure_rpow_integral_le h hy hη'q hR hVB hV_eq rfl hW_mem
        hαW_cont).trans hint_le
    let U₁ := ∑ k : Fin m, (lam k * (Real.Gamma μ)⁻¹) • S_int (τ k) (μ - 1)
    let U₂ := (-((Real.Gamma γ)⁻¹ * d * (c + d - A)⁻¹ * (Real.Gamma (1 - γ + μ))⁻¹)) •
      S_int b (1 - γ + μ - 1)
    let U₃ := ((t - a) ^ (1 - γ) * (Real.Gamma μ)⁻¹) • S_int t (μ - 1)
    let U₁_scaled := ((Real.Gamma γ)⁻¹ * (c + d - A)⁻¹) • U₁
    have hsub_sum : eval_t '' (nonlocalProfileMap μ ν a b c d τ lam f '' V) ⊆
        U₁_scaled + U₂ + U₃ := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hT := memWeightedContinuousOn_hilferNonlocalOperator
        (c := c) (d := d) (τ := τ) (lam := lam) h.hμ₀ h.hμ₁ h.hν₀
        (memWeightedContinuousOn_f_weightedLift h w)
      change (nonlocalProfileMap μ ν a b c d τ lam f w) ⟨t, Ioc_subset_Icc_self ht⟩ ∈ _
      rw [nonlocalProfileMap_def, weightedProfile_apply_Ioc hT ht,
        hilferNonlocalOperator_eq_intervalIntegral h.hab.le ht.1.le fun k ↦ (h.hτ k).1.le]
      dsimp only; rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
      have he1 : (t - a) ^ (1 - γ) * ((t - a) ^ (γ - 1) / Real.Gamma γ * (c + d - A)⁻¹) =
          (Real.Gamma γ)⁻¹ * (c + d - A)⁻¹ := by
        rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, rpow_sub_mul_sub_rpow_eq_one hta, one_mul]
      have he2 : (t - a) ^ (1 - γ) * ((t - a) ^ (γ - 1) / Real.Gamma γ * d * (c + d - A)⁻¹ *
          (Real.Gamma (1 - γ + μ))⁻¹) =
          (Real.Gamma γ)⁻¹ * d * (c + d - A)⁻¹ * (Real.Gamma (1 - γ + μ))⁻¹ := by
        rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          rpow_sub_mul_sub_rpow_eq_one hta, one_mul]
      rw [he1, he2, sub_eq_add_neg, ← neg_smul]
      refine Set.add_mem_add (Set.add_mem_add ?_ ?_) ?_
      · exact Set.smul_mem_smul_set (sum_mem_finset_sum Finset.univ _ _ fun k _ ↦
          Set.smul_mem_smul_set ⟨weightedLift γ a b w, ⟨w, hw, rfl⟩, rfl⟩)
      · exact Set.smul_mem_smul_set ⟨weightedLift γ a b w, ⟨w, hw, rfl⟩, rfl⟩
      · exact Set.smul_mem_smul_set ⟨weightedLift γ a b w, ⟨w, hw, rfl⟩, rfl⟩
    have hU₁_bdd := isBounded_finset_sum Finset.univ
      (fun k : Fin m ↦ (lam k * (Real.Gamma μ)⁻¹) • S_int (τ k) (μ - 1)) fun k _ ↦
      isBounded_smul_set _ (hS_int_le (h.hτ k) hqμ_pos).1
    have hU₁s_bdd := isBounded_smul_set ((Real.Gamma γ)⁻¹ * (c + d - A)⁻¹) hU₁_bdd
    have hU₂_bdd := isBounded_smul_set
      (-((Real.Gamma γ)⁻¹ * d * (c + d - A)⁻¹ * (Real.Gamma (1 - γ + μ))⁻¹))
      (hS_int_le ⟨h.hab, le_rfl⟩ hqμγ_pos).1
    have hU₃_bdd := isBounded_smul_set ((t - a) ^ (1 - γ) * (Real.Gamma μ)⁻¹)
      (hS_int_le ht hqμ_pos).1
    have hkm_U₁ : kuratowskiMeasure U₁ ≤
        ∑ k, (|lam k| / Real.Gamma μ) * (betaLambda q μ γ ^ (1 / q) *
          (τ k - a) ^ (γ + μ - 1 - 1 / p) * ((∫ s in a..b, ρ s ^ p) ^ (1 / p)) * M_v) := by
      have hfin_sum : kuratowskiMeasure U₁ ≤
          ∑ k : Fin m, kuratowskiMeasure ((lam k * (Real.Gamma μ)⁻¹) • S_int (τ k) (μ - 1)) := by
        dsimp only [U₁]
        induction (Finset.univ : Finset (Fin m)) using Finset.induction with
        | empty => exact (kuratowskiMeasure_singleton (0 : E)).le
        | insert k s hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk]
          exact (kuratowskiMeasure_add_le (isBounded_smul_set _ (hS_int_le (h.hτ k) hqμ_pos).1)
            (isBounded_finset_sum s (fun j : Fin m ↦ (lam j * (Real.Gamma μ)⁻¹) •
              S_int (τ j) (μ - 1)) fun j _ ↦
              isBounded_smul_set _ (hS_int_le (h.hτ j) hqμ_pos).1)).trans (add_le_add le_rfl ih)
      refine hfin_sum.trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [kuratowskiMeasure_smul _ (hS_int_le (h.hτ k) hqμ_pos).1, abs_mul, abs_inv,
        abs_of_pos (Real.Gamma_pos_of_pos h.hμ₀), ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((hS_int_le (h.hτ k) hqμ_pos).2.trans
        (mul_le_mul_of_nonneg_right (holder_rpow_rho_le_betaLambda h.hμ₀ hμγ h.hp h.hq h.hpq
          (h.hτ k) h.hρ_nonneg h.hρ_int) hM_v_nn)) (by positivity)
    have hkm_U₁s : kuratowskiMeasure U₁_scaled ≤
        (betaLambda q μ γ ^ (1 / q) / (Real.Gamma γ * |c + d - A|)) *
          (∑ k, |lam k| / Real.Gamma μ * (τ k - a) ^ (γ + μ - 1 - 1 / p)) *
          ((∫ s in a..b, ρ s ^ p) ^ (1 / p)) * M_v := by
      rw [kuratowskiMeasure_smul _ hU₁_bdd, abs_mul, abs_inv, abs_inv,
        abs_of_pos (Real.Gamma_pos_of_pos hγ₀)]
      refine (mul_le_mul_of_nonneg_left hkm_U₁ (by positivity)).trans_eq ?_
      symm; rw [mul_assoc (betaLambda q μ γ ^ (1 / q) / (Real.Gamma γ * |c + d - A|)),
        mul_assoc (betaLambda q μ γ ^ (1 / q) / (Real.Gamma γ * |c + d - A|)),
        Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    have hkm_U₂ : kuratowskiMeasure U₂ ≤
        (|d| * betaDelta q μ γ ^ (1 / q) /
          (Real.Gamma γ * |c + d - A| * Real.Gamma (1 - γ + μ))) * (b - a) ^ (μ - 1 / p) *
          ((∫ s in a..b, ρ s ^ p) ^ (1 / p)) * M_v := by
      rw [kuratowskiMeasure_smul _ (hS_int_le ⟨h.hab, le_rfl⟩ hqμγ_pos).1, abs_neg, abs_mul,
        abs_mul, abs_mul, abs_inv, abs_inv, abs_inv, abs_of_pos (Real.Gamma_pos_of_pos hγ₀),
        abs_of_pos (Real.Gamma_pos_of_pos h1γμ)]
      have hS2 : kuratowskiMeasure (S_int b (1 - γ + μ - 1)) ≤
          (∫ s in a..b, (b - s) ^ (μ - γ) * (s - a) ^ (γ - 1) * ρ s) * M_v := by
        have heq_int : (∫ s in a..b, (b - s) ^ (1 - γ + μ - 1) * (s - a) ^ (γ - 1) * ρ s) =
            ∫ s in a..b, (b - s) ^ (μ - γ) * (s - a) ^ (γ - 1) * ρ s :=
          intervalIntegral.integral_congr fun s _ ↦ by rw [show 1 - γ + μ - 1 = μ - γ by ring]
        rw [← heq_int]; exact (hS_int_le ⟨h.hab, le_rfl⟩ hqμγ_pos).2
      refine (mul_le_mul_of_nonneg_left (hS2.trans (mul_le_mul_of_nonneg_right
        (holder_rpow_rho_le_betaDelta h.hμ₀ hμγ hγ₁ h.hab h.hp h.hq h.hpq h.hρ_nonneg h.hρ_int)
        hM_v_nn)) (by positivity)).trans_eq ?_
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    have hkm_U₃ : kuratowskiMeasure U₃ ≤
        (betaLambda q μ γ ^ (1 / q) / Real.Gamma μ) * (b - a) ^ (μ - 1 / p) *
          ((∫ s in a..b, ρ s ^ p) ^ (1 / p)) * M_v := by
      rw [kuratowskiMeasure_smul _ (hS_int_le ht hqμ_pos).1, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hta _), abs_inv, abs_of_pos (Real.Gamma_pos_of_pos h.hμ₀)]
      obtain ⟨_, _, _, _, hpos2, hdiv_exp⟩ := holder_exponent_props h.hμ₀ h.hp h.hq h.hpq
      have hμp_nn : 0 ≤ μ - 1 / p := hdiv_exp ▸ div_nonneg hpos2.le (by linarith [h.hq])
      have ht_pow : (t - a) ^ (1 - γ) * (t - a) ^ (γ + μ - 1 - 1 / p) ≤ (b - a) ^ (μ - 1 / p) := by
        rw [← Real.rpow_add hta, show 1 - γ + (γ + μ - 1 - 1 / p) = μ - 1 / p by ring]
        exact Real.rpow_le_rpow hta.le (sub_le_sub_right ht.2 a) hμp_nn
      have hrhoLp_nn : 0 ≤ (∫ s in a..b, ρ s ^ p) ^ (1 / p) := Real.rpow_nonneg
        (intervalIntegral.integral_nonneg h.hab.le fun s hs ↦
          Real.rpow_nonneg (h.hρ_nonneg s hs) p) _
      calc ((t - a) ^ (1 - γ) * (Real.Gamma μ)⁻¹) * kuratowskiMeasure (S_int t (μ - 1))
          ≤ ((t - a) ^ (1 - γ) * (Real.Gamma μ)⁻¹) * ((betaLambda q μ γ ^ (1 / q) *
              (t - a) ^ (γ + μ - 1 - 1 / p) * ((∫ s in a..b, ρ s ^ p) ^ (1 / p))) * M_v) :=
            mul_le_mul_of_nonneg_left ((hS_int_le ht hqμ_pos).2.trans
              (mul_le_mul_of_nonneg_right (holder_rpow_rho_le_betaLambda
                h.hμ₀ hμγ h.hp h.hq h.hpq ht h.hρ_nonneg h.hρ_int) hM_v_nn)) (by positivity)
        _ = (betaLambda q μ γ ^ (1 / q) / Real.Gamma μ) *
              ((t - a) ^ (1 - γ) * (t - a) ^ (γ + μ - 1 - 1 / p)) *
              ((∫ s in a..b, ρ s ^ p) ^ (1 / p)) * M_v := by rw [div_eq_mul_inv]; ring
        _ ≤ _ := by gcongr
    rw [nonlocalContractionBound_def]; dsimp only
    calc v ⟨t, Ioc_subset_Icc_self ht⟩
        ≤ kuratowskiMeasure (eval_t '' (nonlocalProfileMap μ ν a b c d τ lam f '' V)) := hv_le_TV
      _ ≤ kuratowskiMeasure (U₁_scaled + U₂ + U₃) :=
          kuratowskiMeasure_mono hsub_sum ((hU₁s_bdd.add hU₂_bdd).add hU₃_bdd)
      _ ≤ kuratowskiMeasure U₁_scaled + kuratowskiMeasure U₂ + kuratowskiMeasure U₃ :=
          (kuratowskiMeasure_add_le (hU₁s_bdd.add hU₂_bdd) hU₃_bdd).trans
            (add_le_add (kuratowskiMeasure_add_le hU₁s_bdd hU₂_bdd) le_rfl)
      _ ≤ _ := by linarith [hkm_U₁s, hkm_U₂, hkm_U₃]
  have hv_all_le : ∀ t : Icc a b, v t ≤
      nonlocalContractionBound μ ν a b c d p q τ lam ((∫ s in a..b, ρ s ^ p) ^ (1 / p)) * M_v := by
    intro t; rcases t.2.1.eq_or_lt with ha | hat
    · have ht : t = ⟨a, le_rfl, h.hab.le⟩ := Subtype.ext ha.symm; subst ht
      refine le_of_tendsto ((hv_cont.continuousAt.tendsto).comp (tendsto_clampIcc_nhdsGT h.hab)) ?_
      filter_upwards [Ioc_mem_nhdsGT h.hab] with s hs
      change v (clampIcc h.hab.le s) ≤ _; rw [clampIcc_of_mem_Ioc h.hab.le hs]; exact hv_Ioc_le s hs
    · exact hv_Ioc_le t.1 ⟨hat, t.2.2⟩
  have hM_v_zero : M_v = 0 := by have hle := hv_all_le t_star; nlinarith [h.hG_lt]
  have hv_zero : ∀ t : Icc a b, v t = 0 :=
    fun t ↦ le_antisymm ((hv_all_le t).trans (by simp [hM_v_zero])) (hv_nn t)
  have hV_closed : IsClosed V := by rw [hVeq]; exact isClosed_closure
  exact (kuratowskiMeasure_eq_zero_iff_isCompact_closure hV_bdd).mpr
    (hV_closed.closure_eq.symm ▸ isCompact_of_equicontinuous_of_kuratowskiMeasure_eval_eq_zero
      hV_closed hV_eq fun x ↦ ⟨hv_bdd_set x, hv_zero x⟩)

/-- **Fixed-point existence on $\mathbb{B}_R$**: Under
`HilferNonlocalContractionHypotheses`, the profile map `nonlocalProfileMap` admits a fixed point
$w \in \overline{B}_{C([a, b], E)}(0, R)$ for every $R \ge 0$ via Mönch's fixed point theorem. -/
theorem exists_hilferNonlocalFixedPoint_mem_closedBall
    {μ ν a b c d p q R : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ) (hR : 0 ≤ R) :
    ∃ w ∈ Metric.closedBall (0 : C(Icc a b, E)) R,
      nonlocalProfileMap μ ν a b c d τ lam f w = w :=
  exists_fixedPoint_of_monch
    (B := Metric.closedBall (0 : C(Icc a b, E)) R)
    Metric.isClosed_closedBall Metric.isBounded_closedBall (convex_closedBall 0 R)
    (Metric.mem_closedBall_self hR) (continuousOn_nonlocalProfileMap h hR)
    (nonlocalProfileMap_mapsTo_closedBall h hR)
    (fun _ hVB hVeq ↦ monch_condition_nonlocalProfileMap h hR hVB hVeq)

/-- **Fixed-point existence**: Under `HilferNonlocalContractionHypotheses`,
the profile map `nonlocalProfileMap` admits a fixed point $w \in C([a, b], E)$ via Mönch's fixed
point theorem. -/
theorem exists_hilferNonlocalFixedPoint
    {μ ν a b c d p q : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ) :
    ∃ w : C(Icc a b, E), nonlocalProfileMap μ ν a b c d τ lam f w = w :=
  let ⟨w, _, hw_fp⟩ := exists_hilferNonlocalFixedPoint_mem_closedBall h zero_le_one
  ⟨w, hw_fp⟩

/-- **Lifting a profile fixed point to a Hilfer solution**: Given a fixed point
$w \in C([a, b], E)$ of `nonlocalProfileMap` at which $s \mapsto f(s, (\mathcal{L} w)(s))$ has a
weighted continuous extension to $(a, b']$, Riemann–Liouville differentiability of its integral of
order $1 - \nu(1 - \mu)$ on $(a, b)$, and weighted continuity of its Riemann–Liouville derivative
of order $\nu(1 - \mu)$ on $(a, b]$, the lifted function $z = \mathcal{T}(\mathcal{L} w)$ solves
the Hilfer nonlocal boundary value problem in $C_{1 - \gamma}^\gamma([a, b]; E) \subseteq
C_{1 - \gamma}^{\mu, \nu}([a, b]; E)$. -/
theorem exists_hilferNonlocalSolution_of_fixedPoint
    {μ ν a b c d p q : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ)
    {w : C(Icc a b, E)} (hw_fp : nonlocalProfileMap μ ν a b c d τ lam f w = w)
    (hφ_ext : ∃ b' > b,
      MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b'
        (fun s ↦ f s (weightedLift (hilferOrderParam μ ν) a b w s)))
    (hφ_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (unitalRiemannLiouvilleIntegral (1 - ν * (1 - μ)) a
        (fun s ↦ f s (weightedLift (hilferOrderParam μ ν) a b w s))) t)
    (hφ_deriv_mem : MemWeightedContinuousOn (1 - hilferOrderParam μ ν) a b
      (riemannLiouvilleDerivGeneral (ν * (1 - μ)) a
        (fun s ↦ f s (weightedLift (hilferOrderParam μ ν) a b w s)))) :
    ∃ z : ℝ → E, IsHilferNonlocalSolution μ ν a b c d τ lam f z ∧
      MemWeightedRiemannLiouvilleSpace μ ν a b z ∧
      MemWeightedHilferSpace μ ν a b z := by
  set γ := hilferOrderParam μ ν
  set z := hilferNonlocalOperator μ ν a b c d τ lam f (weightedLift γ a b w)
  have hT_mem := memWeightedContinuousOn_hilferNonlocalOperator
    (c := c) (d := d) (τ := τ) (lam := lam) h.hμ₀ h.hμ₁ h.hν₀
    (memWeightedContinuousOn_f_weightedLift h w)
  have hz_eqOn : EqOn (weightedLift γ a b w) z (Ioc a b) := by
    have hwp := weightedLift_weightedProfile_eqOn hT_mem
    have hprof : weightedProfile γ a b z = w := by rw [nonlocalProfileMap_def] at hw_fp; exact hw_fp
    rwa [hprof] at hwp
  have hz_fp : ∀ t ∈ Ioc a b, hilferNonlocalOperator μ ν a b c d τ lam f z t = z t := fun t ht ↦ by
    have hcongr_int : ∀ y ∈ Icc a b, ∀ α' : ℝ,
        (∫ s in a..y, (y - s) ^ (α' - 1) • f s (z s)) =
          ∫ s in a..y, (y - s) ^ (α' - 1) • f s (weightedLift γ a b w s) := fun y hy α' ↦ by
      rw [intervalIntegral.integral_of_le hy.1, intervalIntegral.integral_of_le hy.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [hz_eqOn ⟨hs.1, hs.2.le.trans hy.2⟩]
    change hilferNonlocalOperator μ ν a b c d τ lam f z t =
      hilferNonlocalOperator μ ν a b c d τ lam f (weightedLift γ a b w) t
    rw [hilferNonlocalOperator_eq_intervalIntegral h.hab.le ht.1.le fun k ↦ (h.hτ k).1.le,
      hilferNonlocalOperator_eq_intervalIntegral h.hab.le ht.1.le fun k ↦ (h.hτ k).1.le]
    simp_rw [hcongr_int (τ _) (Ioc_subset_Icc_self (h.hτ _)),
      hcongr_int b ⟨h.hab.le, le_rfl⟩, hcongr_int t (Ioc_subset_Icc_self ht)]
  obtain ⟨_, hz_rl⟩ := hilferDeriv_hilferNonlocalOperator
    h.hμ₀ h.hμ₁ h.hν₀ h.hν₁ h.hab hφ_ext hφ_diff hφ_deriv_mem
  have hz_hilf : MemWeightedHilferSpace μ ν a b z :=
    weightedRiemannLiouville_subset_weightedHilfer h.hμ₀ h.hμ₁ h.hν₀ h.hν₁ hz_rl
  have hfz : MemWeightedContinuousOn (1 - γ) a b (fun s ↦ f s (z s)) :=
    (memWeightedContinuousOn_f_weightedLift h w).congr fun s hs ↦ by dsimp only; rw [hz_eqOn hs]
  have hdiff_z : ∀ t ∈ Ioo a b,
      DifferentiableAt ℝ (unitalRiemannLiouvilleIntegral (1 - γ) a z) t := by
    intro t ht; obtain ⟨b', hb', hφ_b'⟩ := hφ_ext
    set φ := fun s ↦ f s (weightedLift γ a b w s)
    set z_a := hilferNonlocalInitVal μ ν a b c d τ lam f (weightedLift γ a b w)
    have hdiff_φ := hφ_diff t ht
    rcases h.hν₁.eq_or_lt with rfl | hν_lt
    · have hγ1 : γ = 1 := by dsimp [γ]; rw [hilferOrderParam_def]; ring
      have hγ1' : hilferOrderParam μ 1 = 1 := by rw [hilferOrderParam_def]; ring
      have hev : unitalRiemannLiouvilleIntegral (1 - γ) a z =ᶠ[𝓝 t]
          fun s ↦ z_a + unitalRiemannLiouvilleIntegral (1 - 1 * (1 - μ)) a φ s := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        rw [hγ1, sub_self, unitalRiemannLiouvilleIntegral_zero_order]; dsimp only [z]
        rw [hilferNonlocalOperator_def]; dsimp only [z_a, φ]
        rw [hγ1', sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_smul, one_mul,
          sub_sub_cancel, unitalRiemannLiouvilleIntegral_of_pos h.hμ₀]
      rw [hev.differentiableAt_iff]; exact hdiff_φ.const_add z_a
    · have hγ_lt := hilferOrderParam_lt_one h.hμ₁ hν_lt
      have hev : unitalRiemannLiouvilleIntegral (1 - γ) a z =ᶠ[𝓝 t]
          fun s ↦ z_a + unitalRiemannLiouvilleIntegral (1 - ν * (1 - μ)) a φ s := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, lt_trans ht.2 hb'⟩] with s hs
        rw [unitalRiemannLiouvilleIntegral_of_pos (sub_pos.mpr hγ_lt),
          unitalRiemannLiouvilleIntegral_of_pos (sub_pos.mpr (by nlinarith [h.hμ₀, h.hμ₁, h.hν₀]))]
        exact (riemannLiouvilleIntegral_congr fun u _ ↦
          hilferNonlocalOperator_def μ ν a b c d τ lam f (weightedLift γ a b w) u).trans
          (riemannLiouvilleIntegral_volterra_rhs h.hμ₀ h.hμ₁ h.hν₀ hν_lt z_a hφ_b' ⟨hs.1, hs.2.le⟩)
      rw [hev.differentiableAt_iff]; exact hdiff_φ.const_add z_a
  exact ⟨z, (isHilferNonlocalSolution_iff_fixedPoint
    h.hμ₀ h.hμ₁ h.hν₀ h.hν₁ h.hab h.hτ h.hA hz_rl hdiff_z hfz).mpr hz_fp, hz_rl, hz_hilf⟩

/-- **Theorem 3.3**: Under Hypotheses `(H1)`–`(H3)` (`HilferNonlocalHypotheses`),
the Hilfer fractional nonlocal boundary value problem admits at least one solution
$z \in C_{1 - \gamma}^\gamma([a, b]; E) \subseteq C_{1 - \gamma}^{\mu, \nu}([a, b]; E)$. -/
theorem exists_hilferNonlocalSolution
    {μ ν a b c d p q : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalHypotheses μ ν a b c d p q τ lam f ρ) :
    ∃ z : ℝ → E, IsHilferNonlocalSolution μ ν a b c d τ lam f z ∧
      MemWeightedRiemannLiouvilleSpace μ ν a b z ∧
      MemWeightedHilferSpace μ ν a b z := by
  obtain ⟨w, hw_fp⟩ := exists_hilferNonlocalFixedPoint h.toHilferNonlocalContractionHypotheses
  exact exists_hilferNonlocalSolution_of_fixedPoint
    h.toHilferNonlocalContractionHypotheses hw_fp (h.hf_ext w) (h.hf_diff w) (h.hf_deriv_mem w)

end MonchAndExistence

end Papers.arxiv_1909_13679

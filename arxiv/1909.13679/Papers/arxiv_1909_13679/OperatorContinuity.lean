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

public import Papers.arxiv_1909_13679.ContractionBounds

/-!
# Self-Mapping, Continuity, and Equicontinuity of the Profile Operator (Steps 1–3)

Formalizes Steps 1–3 of Theorem 3.3 (, lines 645–815) of Hanan A. Wahash,
Mohammed S. Abdo, Satish K. Panchal, and Sandeep P. Bhairat, *Existence of solution for Hilfer
fractional differential problem with nonlocal boundary condition*, `arXiv:1909.13679v1` (2019),
over an arbitrary real Banach space $E$ under standard Lean axioms:

- `nonlocalProfileMap_mapsTo_closedBall` (Step 1): `nonlocalProfileMap` maps every closed ball
  `Metric.closedBall 0 R` ($R \ge 0$) in $C([a, b], E)$ into itself;
- `continuousOn_nonlocalProfileMap` (Step 2): `nonlocalProfileMap` is continuous on every closed
  ball `Metric.closedBall 0 R` ($R \ge 0$);
- `equicontinuous_nonlocalProfileMap_image` (Step 3): the image of `Metric.closedBall 0 R`
  ($R \ge 0$) under `nonlocalProfileMap` is equicontinuous on $[a, b]$.
-/

public section

namespace Papers.arxiv_1909_13679

open MeasureTheory Filter Set
open scoped Topology Interval

/-! ### Operator Bounds, Continuity, and Equicontinuity (Steps 1–3) -/

section OperatorSteps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_rpow_mul_lt (C : ℝ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ δ > 0, C * δ ^ α < ε := by
  have hlim : Tendsto (fun δ : ℝ ↦ C * δ ^ α) (𝓝[>] 0) (𝓝 (C * (0 : ℝ) ^ α)) :=
    tendsto_const_nhds.mul
      ((Real.continuous_rpow_const hα.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [Real.zero_rpow hα.ne', mul_zero] at hlim
  obtain ⟨δ, hδ_lt, hδ_pos⟩ := (((tendsto_order.mp hlim).2 ε hε).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ_pos, hδ_lt⟩

private lemma rpow_sub_rpow_le_of_one_le {A B q : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (hq : 1 ≤ q) :
    (A - B) ^ q ≤ A ^ q - B ^ q := by
  rcases hB.eq_or_lt with rfl | hB_pos; · simp [Real.zero_rpow (by linarith : q ≠ 0)]
  rcases hBA.eq_or_lt with rfl | hBA_lt; · simp [Real.zero_rpow (by linarith : q ≠ 0)]
  have hA_pos : 0 < A := hB_pos.trans hBA_lt
  have h1 : ((A - B) / A) ^ q + (B / A) ^ q ≤ 1 := by
    calc ((A - B) / A) ^ q + (B / A) ^ q
        ≤ ((A - B) / A) ^ (1 : ℝ) + (B / A) ^ (1 : ℝ) := add_le_add
          (Real.rpow_le_rpow_of_exponent_ge (div_pos (sub_pos.mpr hBA_lt) hA_pos)
            ((div_le_one hA_pos).mpr (by linarith)) hq)
          (Real.rpow_le_rpow_of_exponent_ge (div_pos hB_pos hA_pos)
            ((div_le_one hA_pos).mpr hBA) hq)
      _ = 1 := by simp [← add_div, sub_add_cancel, div_self hA_pos.ne']
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hA_pos.le q)
  rw [add_mul, one_mul, Real.div_rpow (sub_nonneg.mpr hBA) hA_pos.le,
    Real.div_rpow hB hA_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hA_pos q).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hA_pos q).ne'] at hmul
  linarith

omit [NormedSpace ℝ E] in
private lemma equicontinuous_iff_metric {α' : Type*} [PseudoMetricSpace α'] {ι : Type*}
    {F : ι → α' → E} :
    Equicontinuous F ↔
      ∀ x₀ : α', ∀ ε > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ → ∀ i, dist (F i x) (F i x₀) < ε := by
  change (∀ x₀, EquicontinuousAt F x₀) ↔ _; simp only [Metric.equicontinuousAt_iff, dist_comm]

private lemma abs_sub_le_of_nonneg_le {x y M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M)
    (hy0 : 0 ≤ y) (hyM : y ≤ M) : |x - y| ≤ M :=
  abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

section Complete

variable [CompleteSpace E]

private lemma integrableOn_weighted_diff_rpow
    {μ ν a b c d p q C : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ) (hC : 0 ≤ C)
    (w₁ w₂ : C(Icc a b, E))
    (hbound : ∀ s ∈ Ioc a b, (s - a) ^ (1 - hilferOrderParam μ ν) *
      ‖f s (weightedLift (hilferOrderParam μ ν) a b w₁ s) -
        f s (weightedLift (hilferOrderParam μ ν) a b w₂ s)‖ ≤ C * ρ s) :
    IntegrableOn (fun s ↦ ((s - a) ^ (1 - hilferOrderParam μ ν) *
      ‖f s (weightedLift (hilferOrderParam μ ν) a b w₁ s) -
        f s (weightedLift (hilferOrderParam μ ν) a b w₂ s)‖) ^ p) (Ioc a b) := by
  have hp_pos : 0 < p := lt_trans (one_div_pos.mpr h.hμ₀) h.hp
  have hcont : ContinuousOn (fun s ↦ (s - a) ^ (1 - hilferOrderParam μ ν) *
      ‖f s (weightedLift (hilferOrderParam μ ν) a b w₁ s) -
        f s (weightedLift (hilferOrderParam μ ν) a b w₂ s)‖) (Ioc a b) :=
    ((continuousOn_id.sub continuousOn_const).rpow_const fun s (hs : s ∈ Ioc a b) ↦
      Or.inl (sub_pos.mpr hs.1).ne').mul
      (((memWeightedContinuousOn_f_weightedLift h w₁).continuousOn_Ioc.sub
        (memWeightedContinuousOn_f_weightedLift h w₂).continuousOn_Ioc).norm)
  refine (h.hρ_int.const_mul (C ^ p)).mono'
    ((hcont.rpow_const fun _ _ ↦ Or.inr hp_pos.le).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hscc := Ioc_subset_Icc_self hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg
    (sub_nonneg.mpr hscc.1) _) (norm_nonneg _)) _), ← Real.mul_rpow hC (h.hρ_nonneg s hscc)]
  exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hscc.1) _)
    (norm_nonneg _)) (hbound s hs) hp_pos.le

private lemma norm_nonlocalProfileMap_sub_le
    {μ ν a b c d p q : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ)
    (w₁ w₂ : C(Icc a b, E))
    (hδ_int : IntegrableOn
      (fun s ↦ ((s - a) ^ (1 - hilferOrderParam μ ν) *
        ‖f s (weightedLift (hilferOrderParam μ ν) a b w₁ s) -
          f s (weightedLift (hilferOrderParam μ ν) a b w₂ s)‖) ^ p) (Ioc a b)) :
    ‖nonlocalProfileMap μ ν a b c d τ lam f w₁ - nonlocalProfileMap μ ν a b c d τ lam f w₂‖ ≤
      nonlocalContractionBound μ ν a b c d p q τ lam
        ((∫ s in a..b, ((s - a) ^ (1 - hilferOrderParam μ ν) *
          ‖f s (weightedLift (hilferOrderParam μ ν) a b w₁ s) -
            f s (weightedLift (hilferOrderParam μ ν) a b w₂ s)‖) ^ p) ^ (1 / p)) := by
  set γ := hilferOrderParam μ ν; set A := nonlocalBoundaryConst μ ν a τ lam
  set φ₁ := fun s ↦ f s (weightedLift γ a b w₁ s); set φ₂ := fun s ↦ f s (weightedLift γ a b w₂ s)
  set δρ := fun s ↦ (s - a) ^ (1 - γ) * ‖φ₁ s - φ₂ s‖
  have hγ₀ := hilferOrderParam_pos h.hμ₀ h.hμ₁.le h.hν₀
  have hγ₁ := hilferOrderParam_le_one h.hμ₁.le h.hν₁
  have hμγ : μ ≤ γ := by dsimp [γ]; rw [hilferOrderParam_def]; nlinarith [h.hμ₁, h.hν₀]
  have h1γ_lt := one_sub_hilferParam_lt_one h.hμ₀ h.hμ₁.le h.hν₀
  have h1γμ : 0 < 1 - γ + μ := by linarith [h.hμ₀, hγ₁]
  have hφ₁ := memWeightedContinuousOn_f_weightedLift h w₁
  have hφ₂ := memWeightedContinuousOn_f_weightedLift h w₂
  have hT₁ := memWeightedContinuousOn_hilferNonlocalOperator
    (c := c) (d := d) (τ := τ) (lam := lam) h.hμ₀ h.hμ₁ h.hν₀ hφ₁
  have hT₂ := memWeightedContinuousOn_hilferNonlocalOperator
    (c := c) (d := d) (τ := τ) (lam := lam) h.hμ₀ h.hμ₁ h.hν₀ hφ₂
  have hδ_nn : ∀ s ∈ Icc a b, 0 ≤ δρ s := fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1) _) (norm_nonneg _)
  obtain ⟨_, _, _, _, hpos2, hdiv_exp⟩ := holder_exponent_props h.hμ₀ h.hp h.hq h.hpq
  have hμp_nn : 0 ≤ μ - 1 / p := hdiv_exp ▸ div_nonneg hpos2.le (by linarith [h.hq])
  refine continuousMap_norm_le_of_Ioc h.hab
    (nonlocalContractionBound_nonneg h.hμ₀ h.hμ₁ h.hν₀ h.hν₁ h.hab h.hτ h.hp h.hq h.hpq
      (Real.rpow_nonneg (intervalIntegral.integral_nonneg h.hab.le fun s hs ↦
        Real.rpow_nonneg (hδ_nn s hs) p) _)) _ fun t ht ↦ ?_
  have hta := sub_pos.mpr ht.1
  have hint_diff : ∀ {α' y : ℝ}, 0 < α' → y ∈ Icc a b →
      ‖(∫ s in a..y, (y - s) ^ (α' - 1) • φ₁ s) - ∫ s in a..y, (y - s) ^ (α' - 1) • φ₂ s‖ ≤
        ∫ s in a..y, (y - s) ^ (α' - 1) * (s - a) ^ (γ - 1) * δρ s := fun {α' y} hα' hy ↦ by
    rw [← intervalIntegral.integral_sub
        (intervalIntegrable_rpow_smul_of_memWeightedContinuousOn hα' h1γ_lt hφ₁ hy)
        (intervalIntegrable_rpow_smul_of_memWeightedContinuousOn hα' h1γ_lt hφ₂ hy),
      intervalIntegral.integral_of_le hy.1, intervalIntegral.integral_of_le hy.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioo
      fun s hs ↦ by
        have hsa := sub_pos.mpr hs.1
        rw [← smul_sub, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)]
        calc (y - s) ^ (α' - 1) * ‖φ₁ s - φ₂ s‖
            = (y - s) ^ (α' - 1) * ((s - a) ^ (γ - 1) * (s - a) ^ (1 - γ)) * ‖φ₁ s - φ₂ s‖ := by
              rw [mul_comm ((s - a) ^ (γ - 1)), rpow_sub_mul_sub_rpow_eq_one hsa, mul_one]
          _ = (y - s) ^ (α' - 1) * (s - a) ^ (γ - 1) * δρ s := by dsimp only [δρ]; ring)
  simp only [ContinuousMap.sub_apply, nonlocalProfileMap_def]
  rw [weightedProfile_apply_Ioc hT₁ ht, weightedProfile_apply_Ioc hT₂ ht, ← smul_sub,
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hta.le _),
    hilferNonlocalOperator_eq_intervalIntegral h.hab.le ht.1.le fun k ↦ (h.hτ k).1.le,
    hilferNonlocalOperator_eq_intervalIntegral h.hab.le ht.1.le fun k ↦ (h.hτ k).1.le]
  dsimp only
  have hrearr : ∀ u₁ v₁ w₁ u₂ v₂ w₂ : E,
      (u₁ - v₁ + w₁) - (u₂ - v₂ + w₂) = (u₁ - u₂) - (v₁ - v₂) + (w₁ - w₂) :=
    fun _ _ _ _ _ _ ↦ by abel
  rw [hrearr, ← smul_sub, ← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  have hGμ := (Real.Gamma_pos_of_pos h.hμ₀).le; have hGγ := (Real.Gamma_pos_of_pos hγ₀).le
  have hG1γμ := (Real.Gamma_pos_of_pos h1γμ).le
  have hinner :
      ‖((t - a) ^ (γ - 1) / Real.Gamma γ * (c + d - A)⁻¹) •
          (∑ k, (lam k * (Real.Gamma μ)⁻¹) •
            ((∫ s in a..τ k, (τ k - s) ^ (μ - 1) • φ₁ s) -
              ∫ s in a..τ k, (τ k - s) ^ (μ - 1) • φ₂ s)) -
        ((t - a) ^ (γ - 1) / Real.Gamma γ * d * (c + d - A)⁻¹ * (Real.Gamma (1 - γ + μ))⁻¹) •
          ((∫ s in a..b, (b - s) ^ (1 - γ + μ - 1) • φ₁ s) -
            ∫ s in a..b, (b - s) ^ (1 - γ + μ - 1) • φ₂ s) +
        (Real.Gamma μ)⁻¹ •
          ((∫ s in a..t, (t - s) ^ (μ - 1) • φ₁ s) -
            ∫ s in a..t, (t - s) ^ (μ - 1) • φ₂ s)‖ ≤
      ((t - a) ^ (γ - 1) / Real.Gamma γ * |c + d - A|⁻¹) *
          (∑ k, (|lam k| * (Real.Gamma μ)⁻¹) *
            ∫ s in a..τ k, (τ k - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * δρ s) +
        ((t - a) ^ (γ - 1) / Real.Gamma γ * |d| * |c + d - A|⁻¹ * (Real.Gamma (1 - γ + μ))⁻¹) *
          (∫ s in a..b, (b - s) ^ (μ - γ) * (s - a) ^ (γ - 1) * δρ s) +
        (Real.Gamma μ)⁻¹ *
          ∫ s in a..t, (t - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * δρ s := by
    have hterm1 :
        ‖((t - a) ^ (γ - 1) / Real.Gamma γ * (c + d - A)⁻¹) •
            (∑ k, (lam k * (Real.Gamma μ)⁻¹) •
              ((∫ s in a..τ k, (τ k - s) ^ (μ - 1) • φ₁ s) -
                ∫ s in a..τ k, (τ k - s) ^ (μ - 1) • φ₂ s))‖ ≤
        ((t - a) ^ (γ - 1) / Real.Gamma γ * |c + d - A|⁻¹) *
          (∑ k, (|lam k| * (Real.Gamma μ)⁻¹) *
            ∫ s in a..τ k, (τ k - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * δρ s) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hta _), abs_of_pos (Real.Gamma_pos_of_pos hγ₀), abs_inv]
      refine mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)) (by positivity)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (Real.Gamma_pos_of_pos h.hμ₀)]
      exact mul_le_mul_of_nonneg_left
        (hint_diff h.hμ₀ (Ioc_subset_Icc_self (h.hτ k))) (by positivity)
    have hterm2 :
        ‖((t - a) ^ (γ - 1) / Real.Gamma γ * d * (c + d - A)⁻¹ * (Real.Gamma (1 - γ + μ))⁻¹) •
            ((∫ s in a..b, (b - s) ^ (1 - γ + μ - 1) • φ₁ s) -
              ∫ s in a..b, (b - s) ^ (1 - γ + μ - 1) • φ₂ s)‖ ≤
        (t - a) ^ (γ - 1) / Real.Gamma γ * |d| * |c + d - A|⁻¹ * (Real.Gamma (1 - γ + μ))⁻¹ *
          ∫ s in a..b, (b - s) ^ (μ - γ) * (s - a) ^ (γ - 1) * δρ s := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hta _), abs_of_pos (Real.Gamma_pos_of_pos hγ₀),
        abs_inv, abs_inv, abs_of_pos (Real.Gamma_pos_of_pos h1γμ),
        show μ - γ = 1 - γ + μ - 1 by ring]
      exact mul_le_mul_of_nonneg_left (hint_diff h1γμ ⟨h.hab.le, le_rfl⟩) (by positivity)
    have hterm3 :
        ‖(Real.Gamma μ)⁻¹ •
            ((∫ s in a..t, (t - s) ^ (μ - 1) • φ₁ s) -
              ∫ s in a..t, (t - s) ^ (μ - 1) • φ₂ s)‖ ≤
        (Real.Gamma μ)⁻¹ *
          ∫ s in a..t, (t - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * δρ s := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.Gamma_pos_of_pos h.hμ₀)]
      exact mul_le_mul_of_nonneg_left
        (hint_diff h.hμ₀ (Ioc_subset_Icc_self ht)) (inv_nonneg.mpr hGμ)
    have htri :
        ‖((t - a) ^ (γ - 1) / Real.Gamma γ * (c + d - A)⁻¹) •
            (∑ k, (lam k * (Real.Gamma μ)⁻¹) •
              ((∫ s in a..τ k, (τ k - s) ^ (μ - 1) • φ₁ s) -
                ∫ s in a..τ k, (τ k - s) ^ (μ - 1) • φ₂ s)) -
          ((t - a) ^ (γ - 1) / Real.Gamma γ * d * (c + d - A)⁻¹ * (Real.Gamma (1 - γ + μ))⁻¹) •
            ((∫ s in a..b, (b - s) ^ (1 - γ + μ - 1) • φ₁ s) -
              ∫ s in a..b, (b - s) ^ (1 - γ + μ - 1) • φ₂ s) +
          (Real.Gamma μ)⁻¹ •
            ((∫ s in a..t, (t - s) ^ (μ - 1) • φ₁ s) -
              ∫ s in a..t, (t - s) ^ (μ - 1) • φ₂ s)‖ ≤
        ‖((t - a) ^ (γ - 1) / Real.Gamma γ * (c + d - A)⁻¹) •
            (∑ k, (lam k * (Real.Gamma μ)⁻¹) •
              ((∫ s in a..τ k, (τ k - s) ^ (μ - 1) • φ₁ s) -
                ∫ s in a..τ k, (τ k - s) ^ (μ - 1) • φ₂ s))‖ +
          ‖((t - a) ^ (γ - 1) / Real.Gamma γ * d * (c + d - A)⁻¹ * (Real.Gamma (1 - γ + μ))⁻¹) •
            ((∫ s in a..b, (b - s) ^ (1 - γ + μ - 1) • φ₁ s) -
              ∫ s in a..b, (b - s) ^ (1 - γ + μ - 1) • φ₂ s)‖ +
          ‖(Real.Gamma μ)⁻¹ •
            ((∫ s in a..t, (t - s) ^ (μ - 1) • φ₁ s) -
              ∫ s in a..t, (t - s) ^ (μ - 1) • φ₂ s)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    exact htri.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
  rw [nonlocalContractionBound_def]; dsimp only
  have hmul_inner := mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hta.le (1 - γ))
  rw [mul_add, mul_add] at hmul_inner
  rw [add_mul, add_mul]
  refine hmul_inner.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · have hsum : (∑ k, (|lam k| * (Real.Gamma μ)⁻¹) *
        ∫ s in a..τ k, (τ k - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * δρ s) ≤
        betaLambda q μ γ ^ (1 / q) *
          (∑ k, |lam k| / Real.Gamma μ * (τ k - a) ^ (γ + μ - 1 - 1 / p)) *
          (∫ s in a..b, δρ s ^ p) ^ (1 / p) :=
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (holder_rpow_rho_le_betaLambda h.hμ₀ hμγ h.hp h.hq h.hpq (h.hτ k) hδ_nn hδ_int)
        (by positivity)).trans_eq (by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by
            rw [div_eq_mul_inv]; ring)
    have hpos_c1 : 0 ≤ (t - a) ^ (1 - γ) * ((t - a) ^ (γ - 1) / Real.Gamma γ * |c + d - A|⁻¹) :=
      mul_nonneg (Real.rpow_nonneg hta.le _) (by positivity)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hsum hpos_c1).trans_eq ?_
    simp only [div_eq_mul_inv, mul_inv, ← mul_assoc, rpow_sub_mul_sub_rpow_eq_one hta, one_mul]
    ring
  · have hpos_c2 : 0 ≤ (t - a) ^ (1 - γ) *
        ((t - a) ^ (γ - 1) / Real.Gamma γ * |d| * |c + d - A|⁻¹ * (Real.Gamma (1 - γ + μ))⁻¹) :=
      mul_nonneg (Real.rpow_nonneg hta.le _) (by positivity)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left
      (holder_rpow_rho_le_betaDelta h.hμ₀ hμγ hγ₁ h.hab h.hp h.hq h.hpq hδ_nn hδ_int)
      hpos_c2).trans_eq ?_
    simp only [div_eq_mul_inv, mul_inv, ← mul_assoc, rpow_sub_mul_sub_rpow_eq_one hta, one_mul]
    ring
  · have hΛ := (betaLambda_pos h.hμ₀ hμγ h.hp h.hq h.hpq).le
    have hδLp_nn : 0 ≤ (∫ s in a..b, δρ s ^ p) ^ (1 / p) :=
      Real.rpow_nonneg (intervalIntegral.integral_nonneg h.hab.le fun s hs ↦
        Real.rpow_nonneg (hδ_nn s hs) p) _
    have ht_pow : (t - a) ^ (1 - γ) * (t - a) ^ (γ + μ - 1 - 1 / p) ≤ (b - a) ^ (μ - 1 / p) := by
      rw [← Real.rpow_add hta, show 1 - γ + (γ + μ - 1 - 1 / p) = μ - 1 / p by ring]
      exact Real.rpow_le_rpow hta.le (sub_le_sub_right ht.2 a) hμp_nn
    calc (t - a) ^ (1 - γ) *
          ((Real.Gamma μ)⁻¹ * ∫ s in a..t, (t - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * δρ s)
        ≤ (t - a) ^ (1 - γ) * ((Real.Gamma μ)⁻¹ * (betaLambda q μ γ ^ (1 / q) *
            (t - a) ^ (γ + μ - 1 - 1 / p) * (∫ s in a..b, δρ s ^ p) ^ (1 / p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (holder_rpow_rho_le_betaLambda h.hμ₀ hμγ h.hp h.hq h.hpq ht hδ_nn hδ_int)
            (by positivity)) (Real.rpow_nonneg hta.le _)
      _ = (betaLambda q μ γ ^ (1 / q) / Real.Gamma μ) *
            ((t - a) ^ (1 - γ) * (t - a) ^ (γ + μ - 1 - 1 / p)) *
            (∫ s in a..b, δρ s ^ p) ^ (1 / p) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_pow (by positivity)) hδLp_nn

private lemma nonlocalProfileMap_zero
    {μ ν a b c d p q : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ) :
    nonlocalProfileMap μ ν a b c d τ lam f 0 = 0 := by
  set γ := hilferOrderParam μ ν
  have h0_eq : EqOn (fun s ↦ f s (weightedLift γ a b (0 : C(Icc a b, E)) s))
      (fun _ ↦ (0 : E)) (Ioc a b) := fun s hs ↦ by
    dsimp only; rw [weightedLift_apply_Ioc _ hs, ContinuousMap.zero_apply, smul_zero]
    exact norm_le_zero_iff.mp ((h.hf_bound s hs 0).trans (by simp))
  refine norm_le_zero_iff.mp (continuousMap_norm_le_of_Ioc h.hab le_rfl _ fun t ht ↦ ?_)
  rw [nonlocalProfileMap_def, weightedProfile_apply_Ioc
    (memWeightedContinuousOn_hilferNonlocalOperator
      (c := c) (d := d) (τ := τ) (lam := lam) h.hμ₀ h.hμ₁ h.hν₀
      (memWeightedContinuousOn_f_weightedLift h 0)) ht,
    hilferNonlocalOperator_eq_intervalIntegral h.hab.le ht.1.le fun k ↦ (h.hτ k).1.le]
  dsimp only
  have hiz : ∀ y ∈ Icc a b, ∀ α : ℝ,
      (∫ s in a..y, (y - s) ^ (α - 1) • f s (weightedLift γ a b (0 : C(Icc a b, E)) s)) = 0 :=
    fun y hy α ↦ by
      rw [intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          have h0s := h0_eq ⟨hs.1, hs.2.le.trans hy.2⟩; dsimp only at h0s; rw [h0s, smul_zero]),
        integral_zero]
  rw [Finset.sum_eq_zero fun k _ ↦ by rw [hiz (τ k) (Ioc_subset_Icc_self (h.hτ k)), smul_zero],
    hiz b ⟨h.hab.le, le_rfl⟩, hiz t (Ioc_subset_Icc_self ht)]
  simp

/-- **Step 1**: `nonlocalProfileMap` maps every closed ball
`Metric.closedBall 0 R` ($R \ge 0$) in $C([a, b], E)$ into itself. -/
theorem nonlocalProfileMap_mapsTo_closedBall
    {μ ν a b c d p q : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ) {R : ℝ} (hR : 0 ≤ R) :
    MapsTo (nonlocalProfileMap μ ν a b c d τ lam f)
      (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  set γ := hilferOrderParam μ ν; have hp_pos : 0 < p := lt_trans (one_div_pos.mpr h.hμ₀) h.hp
  intro w hw; rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
  set δρ := fun s ↦ (s - a) ^ (1 - γ) *
    ‖f s (weightedLift γ a b w s) - f s (weightedLift γ a b (0 : C(Icc a b, E)) s)‖
  have hδ_le : ∀ s ∈ Ioc a b, δρ s ≤ R * ρ s := fun s hs ↦ by
    have hsa := sub_pos.mpr hs.1
    have hf0 : f s 0 = 0 := norm_le_zero_iff.mp ((h.hf_bound s hs 0).trans (by simp))
    dsimp only [δρ]; rw [weightedLift_apply_Ioc (0 : C(Icc a b, E)) hs]
    simp only [ContinuousMap.zero_apply, smul_zero, hf0, sub_zero]
    calc (s - a) ^ (1 - γ) * ‖f s (weightedLift γ a b w s)‖
        ≤ (s - a) ^ (1 - γ) * (R * ((s - a) ^ (γ - 1) * ρ s)) :=
          mul_le_mul_of_nonneg_left (norm_rpow_smul_f_weightedLift_le h hw hs)
            (Real.rpow_nonneg hsa.le _)
      _ = R * ((s - a) ^ (1 - γ) * (s - a) ^ (γ - 1)) * ρ s := by ring
      _ = R * ρ s := by rw [rpow_sub_mul_sub_rpow_eq_one hsa, mul_one]
  have hδ_int := integrableOn_weighted_diff_rpow h hR w 0 hδ_le
  have hbound := norm_nonlocalProfileMap_sub_le h w 0 hδ_int
  rw [nonlocalProfileMap_zero h, sub_zero] at hbound
  have hLp_le : (∫ s in a..b, δρ s ^ p) ^ (1 / p) ≤ R * (∫ s in a..b, ρ s ^ p) ^ (1 / p) := by
    have hint_le : (∫ s in a..b, δρ s ^ p) ≤ R ^ p * ∫ s in a..b, ρ s ^ p := by
      rw [intervalIntegral.integral_of_le h.hab.le, intervalIntegral.integral_of_le h.hab.le,
        ← integral_const_mul]
      refine setIntegral_mono_on_ae hδ_int (h.hρ_int.const_mul (R ^ p)) measurableSet_Ioc ?_
      filter_upwards with s hs
      rw [← Real.mul_rpow hR (h.hρ_nonneg s (Ioc_subset_Icc_self hs))]
      exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _)
        (norm_nonneg _)) (hδ_le s hs) hp_pos.le
    calc (∫ s in a..b, δρ s ^ p) ^ (1 / p) ≤ (R ^ p * ∫ s in a..b, ρ s ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (intervalIntegral.integral_nonneg h.hab.le fun s hs ↦
            Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1) _)
              (norm_nonneg _)) _) hint_le (by positivity)
      _ = R * (∫ s in a..b, ρ s ^ p) ^ (1 / p) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hR _) (intervalIntegral.integral_nonneg h.hab.le
            fun s hs ↦ Real.rpow_nonneg (h.hρ_nonneg s hs) p),
            ← Real.rpow_mul hR, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hG_coeff_nn := nonlocalContractionBound_nonneg (c := c) (d := d) (τ := τ) (lam := lam)
    h.hμ₀ h.hμ₁ h.hν₀ h.hν₁ h.hab h.hτ h.hp h.hq h.hpq zero_le_one
  have hG_mul : ∀ x : ℝ, nonlocalContractionBound μ ν a b c d p q τ lam x =
      nonlocalContractionBound μ ν a b c d p q τ lam 1 * x := fun x ↦ by
    simp only [nonlocalContractionBound_def, mul_one]
  calc ‖nonlocalProfileMap μ ν a b c d τ lam f w‖
      ≤ nonlocalContractionBound μ ν a b c d p q τ lam ((∫ s in a..b, δρ s ^ p) ^ (1 / p)) := hbound
    _ ≤ nonlocalContractionBound μ ν a b c d p q τ lam 1 * (R * (∫ s in a..b, ρ s ^ p) ^ (1 / p)) :=
        (hG_mul _).le.trans (mul_le_mul_of_nonneg_left hLp_le hG_coeff_nn)
    _ = nonlocalContractionBound μ ν a b c d p q τ lam ((∫ s in a..b, ρ s ^ p) ^ (1 / p)) * R := by
        rw [hG_mul ((∫ s in a..b, ρ s ^ p) ^ (1 / p))]; ring
    _ ≤ R := (mul_le_mul_of_nonneg_right h.hG_lt.le hR).trans_eq (one_mul R)

/-- **Step 2**: `nonlocalProfileMap` is continuous on `Metric.closedBall 0 R`
for every $R \ge 0$. -/
theorem continuousOn_nonlocalProfileMap
    {μ ν a b c d p q : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (nonlocalProfileMap μ ν a b c d τ lam f) (Metric.closedBall 0 R) := by
  set γ := hilferOrderParam μ ν; have hp_pos : 0 < p := lt_trans (one_div_pos.mpr h.hμ₀) h.hp
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro wₙ w hlim; rw [tendsto_subtype_rng] at hlim; dsimp only [domRestrict, Function.comp_def]
  let δρ : ℕ → ℝ → ℝ := fun n s ↦ (s - a) ^ (1 - γ) *
    ‖f s (weightedLift γ a b (wₙ n) s) - f s (weightedLift γ a b w s)‖
  have hδ_le : ∀ n : ℕ, ∀ s ∈ Ioc a b, δρ n s ≤ (2 * R) * ρ s := fun n s hs ↦ by
    have hsa := sub_pos.mpr hs.1
    have hwn : ‖(wₙ n : C(Icc a b, E))‖ ≤ R := by
      have h1 := Metric.mem_closedBall.mp (wₙ n).2; rwa [dist_zero_right] at h1
    have hw0 : ‖(w : C(Icc a b, E))‖ ≤ R := by
      have h1 := Metric.mem_closedBall.mp w.2; rwa [dist_zero_right] at h1
    calc (s - a) ^ (1 - γ) * ‖f s (weightedLift γ a b (wₙ n) s) - f s (weightedLift γ a b w s)‖
        ≤ (s - a) ^ (1 - γ) * ((2 * R) * ((s - a) ^ (γ - 1) * ρ s)) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
            ((add_le_add (norm_rpow_smul_f_weightedLift_le h hwn hs)
              (norm_rpow_smul_f_weightedLift_le h hw0 hs)).trans_eq (by ring)))
            (Real.rpow_nonneg hsa.le _)
      _ = (2 * R) * ((s - a) ^ (1 - γ) * (s - a) ^ (γ - 1)) * ρ s := by ring
      _ = (2 * R) * ρ s := by rw [rpow_sub_mul_sub_rpow_eq_one hsa, mul_one]
  have hδ_int : ∀ n : ℕ, IntegrableOn (fun s ↦ δρ n s ^ p) (Ioc a b) := fun n ↦
    integrableOn_weighted_diff_rpow h (by positivity) (wₙ n) w (hδ_le n)
  have hint_lim : Tendsto (fun n ↦ (∫ s in a..b, δρ n s ^ p) ^ (1 / p)) atTop (𝓝 0) := by
    have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioc a b)) (l := atTop)
      (F := fun n : ℕ ↦ fun s ↦ δρ n s ^ p) (f := fun _ : ℝ ↦ (0 : ℝ))
      (fun s ↦ (2 * R) ^ p * ρ s ^ p)
      (Eventually.of_forall fun n ↦ (hδ_int n).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hscc := Ioc_subset_Icc_self hs
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg
          (sub_nonneg.mpr hscc.1) _) (norm_nonneg _)) _),
          ← Real.mul_rpow (by positivity) (h.hρ_nonneg s hscc)]
        exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hscc.1) _)
          (norm_nonneg _)) (hδ_le n s hs) hp_pos.le)
      (h.hρ_int.const_mul ((2 * R) ^ p))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hpt_z : Tendsto (fun n ↦ weightedLift γ a b (wₙ n) s) atTop
            (𝓝 (weightedLift γ a b w.1 s)) := by
          simp only [weightedLift_apply_Ioc _ hs]
          exact tendsto_const_nhds.smul
            ((continuous_eval_const
              (⟨s, Ioc_subset_Icc_self hs⟩ : Icc a b)).continuousAt.tendsto.comp
              hlim : Tendsto (fun n ↦ (wₙ n).1 ⟨s, Ioc_subset_Icc_self hs⟩) atTop
                (𝓝 (w.1 ⟨s, Ioc_subset_Icc_self hs⟩)))
        have hpt_δ : Tendsto (fun n ↦ δρ n s) atTop (𝓝 0) := by
          have h0 : (s - a) ^ (1 - γ) * ‖f s (weightedLift γ a b w.1 s) -
              f s (weightedLift γ a b w.1 s)‖ = 0 := by simp
          rw [← h0]; exact tendsto_const_nhds.mul
            (((h.hf_cont s hs).continuousAt.tendsto.comp hpt_z).sub tendsto_const_nhds).norm
        rw [← Real.zero_rpow hp_pos.ne']
        exact ((Real.continuous_rpow_const hp_pos.le).continuousAt.tendsto).comp hpt_δ)
    simp only [← intervalIntegral.integral_of_le h.hab.le, intervalIntegral.integral_zero] at hdct
    rw [← Real.zero_rpow (by positivity : (1 / p) ≠ 0)]
    exact ((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto).comp hdct
  have hG_lim : Tendsto (fun n ↦ nonlocalContractionBound μ ν a b c d p q τ lam
      ((∫ s in a..b, δρ n s ^ p) ^ (1 / p))) atTop (𝓝 0) := by
    have hmul : (fun n ↦ nonlocalContractionBound μ ν a b c d p q τ lam
        ((∫ s in a..b, δρ n s ^ p) ^ (1 / p))) =
        fun n ↦ nonlocalContractionBound μ ν a b c d p q τ lam 1 *
          ((∫ s in a..b, δρ n s ^ p) ^ (1 / p)) := by
      ext n; simp only [nonlocalContractionBound_def, mul_one]
    rw [hmul, ← mul_zero (nonlocalContractionBound μ ν a b c d p q τ lam 1)]
    exact tendsto_const_nhds.mul hint_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_nonlocalProfileMap_sub_le h (wₙ n) w (hδ_int n)) hG_lim

private lemma rpow_sub_rpow_rho_integral_le
    {μ ν a b c d p q u t₁ t₂ : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ)
    (hau : a ≤ u) (hut₁ : u < t₁) (ht₁₂ : t₁ < t₂) (ht₂b : t₂ ≤ b) :
    IntegrableOn (fun s ↦ ((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1)) * ρ s) (Ioc u t₁) ∧
    (∫ s in Ioc u t₁, ((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1)) * ρ s) ≤
      (((μ - 1) * q + 1)⁻¹ ^ (1 / q)) * (t₂ - t₁) ^ (μ - 1 / p) *
        (∫ s in a..b, ρ s ^ p) ^ (1 / p) := by
  obtain ⟨hp_pos, hq_pos, hconj, _, hqμ_pos, hdiv_exp⟩ :=
    holder_exponent_props h.hμ₀ h.hp h.hq h.hpq
  have := hconj.ennrealOfReal
  have h1_int : IntervalIntegrable (fun s ↦ (t₁ - s) ^ ((μ - 1) * q)) volume u t₁ := by
    simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := t₁ - u) (by linarith)).comp_sub_left t₁ |>.symm
  have h2_int : IntervalIntegrable (fun s ↦ (t₂ - s) ^ ((μ - 1) * q)) volume u t₁ :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ by
      rw [uIcc_of_le hut₁.le] at hs
      exact Or.inl (sub_pos.mpr (hs.2.trans_lt ht₁₂)).ne').intervalIntegrable
  have hk_ii : IntervalIntegrable
      (fun s ↦ ((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1)) ^ q) volume u t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hut₁.le] at h1_int h2_int ⊢
    have haes : AEStronglyMeasurable
        (fun s ↦ ((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1)) ^ q) (volume.restrict (Ioc u t₁)) := by
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc : (Ioo u t₁ : Set ℝ) =ᵐ[volume] Ioc u t₁)]
      exact ((((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo u t₁) ↦
        Or.inl (sub_pos.mpr hs.2).ne').sub ((continuousOn_const.sub continuousOn_id).rpow_const
        fun s (hs : s ∈ Ioo u t₁) ↦ Or.inl (sub_pos.mpr (hs.2.trans ht₁₂)).ne')).rpow_const
        fun _ _ ↦ Or.inr hq_pos.le).aestronglyMeasurable measurableSet_Ioo
    refine (h1_int.sub h2_int).mono' haes ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards [Ioo_ae_eq_Ioc] with s hs hm
    have hioo := hs.mpr hm
    have hle_s := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hioo.2) (sub_le_sub_right ht₁₂.le s)
      (by linarith [h.hμ₁] : μ - 1 ≤ 0)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hle_s) _)]
    exact (rpow_sub_rpow_le_of_one_le (Real.rpow_nonneg (sub_pos.mpr (hioo.2.trans ht₁₂)).le _)
      hle_s h.hq.le).trans_eq (by
        rw [← Real.rpow_mul (sub_pos.mpr hioo.2).le,
          ← Real.rpow_mul (sub_pos.mpr (hioo.2.trans ht₁₂)).le]; rfl)
  have hnn : ∀ᵐ s ∂volume.restrict (Ioc u t₁), 0 ≤ (t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1) := by
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards [Ioo_ae_eq_Ioc] with s hs hm
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (hs.mpr hm).2)
      (sub_le_sub_right ht₁₂.le s) (by linarith [h.hμ₁] : μ - 1 ≤ 0))
  have hprod := (memLp_rho_Ioc hau (ht₁₂.le.trans ht₂b) hp_pos h.hρ_nonneg h.hρ_int).integrable_mul
    (memLp_of_nonneg_of_integrableOn_rpow hq_pos hnn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hut₁.le).mp hk_ii))
  refine ⟨IntegrableOn.congr_fun hprod (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc, ?_⟩
  have hhold := holder_subinterval_nonneg hau hut₁.le (ht₁₂.le.trans ht₂b) hconj.lt h.hq h.hpq
    (fun s hs ↦ sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2)
      (sub_le_sub_right ht₁₂.le s) (by linarith [h.hμ₁]))) hk_ii h.hρ_nonneg h.hρ_int
  rw [intervalIntegral.integral_of_le hut₁.le, intervalIntegral.integral_of_le hut₁.le] at hhold
  have hk_int_le : (∫ s in Ioc u t₁, ((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1)) ^ q) ≤
      ((μ - 1) * q + 1)⁻¹ * (t₂ - t₁) ^ ((μ - 1) * q + 1) := by
    have hmono : (∫ s in Ioc u t₁, ((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1)) ^ q) ≤
        ∫ s in u..t₁, ((t₁ - s) ^ ((μ - 1) * q) - (t₂ - s) ^ ((μ - 1) * q)) := by
      rw [intervalIntegral.integral_of_le hut₁.le]
      refine setIntegral_mono_on_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hut₁.le).mp hk_ii)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hut₁.le).mp (h1_int.sub h2_int))
        measurableSet_Ioc ?_
      filter_upwards [Ioo_ae_eq_Ioc] with s hs hm
      have hioo := hs.mpr hm
      exact (rpow_sub_rpow_le_of_one_le (Real.rpow_nonneg (sub_pos.mpr (hioo.2.trans ht₁₂)).le _)
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hioo.2) (sub_le_sub_right ht₁₂.le s)
          (by linarith [h.hμ₁] : μ - 1 ≤ 0)) h.hq.le).trans_eq (by
        rw [← Real.rpow_mul (sub_pos.mpr hioo.2).le,
          ← Real.rpow_mul (sub_pos.mpr (hioo.2.trans ht₁₂)).le])
    rw [intervalIntegral.integral_sub h1_int h2_int,
      intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ ((μ - 1) * q)) t₁,
      intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ ((μ - 1) * q)) t₂,
      sub_self, integral_rpow (r := (μ - 1) * q) (Or.inl (by linarith)),
      integral_rpow (r := (μ - 1) * q) (Or.inl (by linarith)),
      Real.zero_rpow hqμ_pos.ne', sub_zero] at hmono
    have hpow_le := Real.rpow_le_rpow (sub_nonneg.mpr hut₁.le)
      (by linarith : t₁ - u ≤ t₂ - u) hqμ_pos.le
    refine hmono.trans ?_; rw [div_eq_inv_mul, div_eq_inv_mul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hqμ_pos.le)
  have hkr_le : (∫ s in Ioc u t₁, ((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1)) ^ q) ^ (1 / q) ≤
      (((μ - 1) * q + 1)⁻¹ ^ (1 / q)) * (t₂ - t₁) ^ (μ - 1 / p) := by
    calc _ ≤ (((μ - 1) * q + 1)⁻¹ * (t₂ - t₁) ^ ((μ - 1) * q + 1)) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg_of_ae (hnn.mono fun _ hs ↦ Real.rpow_nonneg hs q))
            hk_int_le (by positivity)
      _ = (((μ - 1) * q + 1)⁻¹ ^ (1 / q)) * (t₂ - t₁) ^ (μ - 1 / p) := by
          rw [Real.mul_rpow (inv_nonneg.mpr hqμ_pos.le)
            (Real.rpow_nonneg (sub_nonneg.mpr ht₁₂.le) _),
            ← Real.rpow_mul (sub_nonneg.mpr ht₁₂.le), mul_one_div, hdiv_exp]
  exact hhold.trans (mul_le_mul_of_nonneg_right hkr_le (Real.rpow_nonneg
    (intervalIntegral.integral_nonneg (hau.trans (hut₁.le.trans (ht₁₂.le.trans ht₂b)))
      fun s hs ↦ Real.rpow_nonneg (h.hρ_nonneg s hs) p) _))

private lemma exists_delta_weightedRLIntegral_sub_le
    {μ ν a b c d p q : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ δ > 0, ∀ w ∈ Metric.closedBall (0 : C(Icc a b, E)) R,
      ∀ (t₁ t₂ : ℝ), t₁ ∈ Ioc a b → t₂ ∈ Ioc a b → t₁ ≤ t₂ → t₂ - t₁ < δ →
        ‖(t₂ - a) ^ (1 - hilferOrderParam μ ν) •
            riemannLiouvilleIntegral μ a
              (fun s ↦ f s (weightedLift (hilferOrderParam μ ν) a b w s)) t₂ -
          (t₁ - a) ^ (1 - hilferOrderParam μ ν) •
            riemannLiouvilleIntegral μ a
              (fun s ↦ f s (weightedLift (hilferOrderParam μ ν) a b w s)) t₁‖ ≤ ε / 2 := by
  set γ := hilferOrderParam μ ν; have hγ₁ := hilferOrderParam_le_one h.hμ₁.le h.hν₁
  have hμγ : μ ≤ γ := by dsimp [γ]; rw [hilferOrderParam_def]; nlinarith [h.hμ₁, h.hν₀]
  have h1γ_lt := one_sub_hilferParam_lt_one h.hμ₀ h.hμ₁.le h.hν₀
  obtain ⟨hp_pos, hq_pos, hconj, _, hqμ_pos, hdiv_exp⟩ :=
    holder_exponent_props h.hμ₀ h.hp h.hq h.hpq
  have hμp_pos : 0 < μ - 1 / p := hdiv_exp ▸ div_pos hqμ_pos hq_pos
  have hγp_pos : 0 < γ - 1 / p := lt_of_lt_of_le hμp_pos (by linarith)
  have hqγ_pos : 0 < (γ - 1) * q + 1 := by nlinarith
  have hGμ := (Real.Gamma_pos_of_pos h.hμ₀).le
  have hΛ := (betaLambda_pos h.hμ₀ hμγ h.hp h.hq h.hpq).le
  set rhoLp := (∫ s in a..b, ρ s ^ p) ^ (1 / p)
  have hrhoLp_nn : 0 ≤ rhoLp := Real.rpow_nonneg
    (intervalIntegral.integral_nonneg h.hab.le fun s hs ↦ Real.rpow_nonneg (h.hρ_nonneg s hs) p) _
  set C₀ := (betaLambda q μ γ ^ (1 / q) / Real.Gamma μ) * rhoLp * R
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hΨ_norm : ∀ w ∈ Metric.closedBall (0 : C(Icc a b, E)) R, ∀ t ∈ Ioc a b,
      ‖(t - a) ^ (1 - γ) •
        riemannLiouvilleIntegral μ a (fun s ↦ f s (weightedLift γ a b w s)) t‖ ≤
        C₀ * (t - a) ^ (μ - 1 / p) := fun w hw t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw; have hta := sub_pos.mpr ht.1
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hta.le _),
      riemannLiouvilleIntegral_interval_form μ ht.1.le, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hGμ)]
    have hint := (norm_subinterval_rpow_smul_le h hw le_rfl ht.1.le le_rfl ht.2 hqμ_pos).trans
      (mul_le_mul_of_nonneg_left
        (holder_rpow_rho_le_betaLambda h.hμ₀ hμγ h.hp h.hq h.hpq ht h.hρ_nonneg h.hρ_int) hR)
    calc (t - a) ^ (1 - γ) * ((Real.Gamma μ)⁻¹ * _)
        ≤ (t - a) ^ (1 - γ) * ((Real.Gamma μ)⁻¹ *
            (R * (betaLambda q μ γ ^ (1 / q) * (t - a) ^ (γ + μ - 1 - 1 / p) * rhoLp))) := by
          gcongr
      _ = C₀ * ((t - a) ^ (1 - γ) * (t - a) ^ (γ + μ - 1 - 1 / p)) := by
          dsimp only [C₀]; rw [div_eq_mul_inv]; ring
      _ = C₀ * (t - a) ^ (μ - 1 / p) := by
          rw [← Real.rpow_add hta, show 1 - γ + (γ + μ - 1 - 1 / p) = μ - 1 / p by ring]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ := exists_rpow_mul_lt (2 * C₀) hμp_pos (by linarith : 0 < ε / 4)
  let η : ℝ := min (δ₀ / 4) ((b - a) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith [h.hab])
  let C_η := (Real.Gamma μ)⁻¹ * (b - a) ^ (1 - γ) * (δ₀ / 4) ^ (μ - 1) * R *
    (((γ - 1) * q + 1)⁻¹ ^ (1 / q)) * rhoLp
  have hC_η_nn : 0 ≤ C_η := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (inv_nonneg.mpr hGμ) (Real.rpow_nonneg (sub_pos.mpr h.hab).le _))
    (Real.rpow_nonneg (by linarith : 0 ≤ δ₀ / 4) _)) hR)
    (Real.rpow_nonneg (inv_nonneg.mpr hqγ_pos.le) _)) hrhoLp_nn
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := exists_rpow_mul_lt C_η hγp_pos (by linarith : 0 < ε / 8)
  let η' := min η r₀; have hη'_pos : 0 < η' := lt_min hη_pos hr₀_pos
  have hη'_lt : C_η * η' ^ (γ - 1 / p) < ε / 8 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hη'_pos.le (min_le_right _ _) hγp_pos.le) hC_η_nn).trans_lt hr₀_lt
  obtain ⟨M_ker, hM_ker_pos, hM_ker_ge⟩ : ∃ M_ker > 0,
      (Real.Gamma μ)⁻¹ * R * (betaLambda q μ γ ^ (1 / q)) *
        (max ((δ₀ / 2) ^ (γ + μ - 1 - 1 / p)) ((b - a) ^ (γ + μ - 1 - 1 / p))) * rhoLp ≤ M_ker :=
    ⟨_ + 1, by positivity, le_add_of_nonneg_right zero_le_one⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_pow⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr hγ₁)))
    (ε / (8 * M_ker)) (by positivity)
  let C_mid := (Real.Gamma μ)⁻¹ * (b - a) ^ (1 - γ) * η' ^ (γ - 1) * R *
    (((μ - 1) * q + 1)⁻¹ ^ (1 / q)) * rhoLp
  let C_tail := (Real.Gamma μ)⁻¹ * (b - a) ^ (1 - γ) * (δ₀ / 2) ^ (γ - 1) * R *
    (((μ - 1) * q + 1)⁻¹ ^ (1 / q)) * rhoLp
  have hC_mt_nn : 0 ≤ C_mid + C_tail := add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hGμ)
      (Real.rpow_nonneg (sub_pos.mpr h.hab).le _)) (Real.rpow_nonneg hη'_pos.le _)) hR)
      (Real.rpow_nonneg (inv_nonneg.mpr hqμ_pos.le) _)) hrhoLp_nn)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hGμ)
      (Real.rpow_nonneg (sub_pos.mpr h.hab).le _))
      (Real.rpow_nonneg (by linarith : 0 ≤ δ₀ / 2) _)) hR)
      (Real.rpow_nonneg (inv_nonneg.mpr hqμ_pos.le) _)) hrhoLp_nn)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_lt⟩ :=
    exists_rpow_mul_lt (C_mid + C_tail) hμp_pos (by linarith : 0 < ε / 8)
  refine ⟨min (min (δ₀ / 2) δ₁) δ₂, by positivity, fun w hw t₁ t₂ ht₁ ht₂ ht₁₂ hdiff ↦ ?_⟩
  rcases ht₁₂.eq_or_lt with rfl | hlt; · simp; linarith
  by_cases ht₂_small : t₂ - a ≤ δ₀
  · calc ‖(t₂ - a) ^ (1 - γ) •
            riemannLiouvilleIntegral μ a (fun s ↦ f s (weightedLift γ a b w s)) t₂ -
          (t₁ - a) ^ (1 - γ) •
            riemannLiouvilleIntegral μ a (fun s ↦ f s (weightedLift γ a b w s)) t₁‖
        ≤ ‖(t₂ - a) ^ (1 - γ) •
            riemannLiouvilleIntegral μ a (fun s ↦ f s (weightedLift γ a b w s)) t₂‖ +
          ‖(t₁ - a) ^ (1 - γ) •
            riemannLiouvilleIntegral μ a (fun s ↦ f s (weightedLift γ a b w s)) t₁‖ :=
          norm_sub_le _ _
      _ ≤ C₀ * δ₀ ^ (μ - 1 / p) + C₀ * δ₀ ^ (μ - 1 / p) := add_le_add
        ((hΨ_norm w hw t₂ ht₂).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_pos.mpr ht₂.1).le ht₂_small hμp_pos.le) hC₀_nn))
        ((hΨ_norm w hw t₁ ht₁).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_pos.mpr ht₁.1).le (by linarith) hμp_pos.le) hC₀_nn))
      _ ≤ ε / 2 := by linarith
  push Not at ht₂_small
  have hw' : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hdiff_δ₀ : t₂ - t₁ < δ₀ / 2 := hdiff.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht₁_big : δ₀ / 2 ≤ t₁ - a := by linarith
  have haη_lt : a + η' < t₁ := by
    linarith [show η' ≤ η from min_le_left _ _, show η ≤ δ₀ / 4 from min_le_left _ _]
  have haη_lt_b : a + η' < b := lt_of_lt_of_le haη_lt ht₁.2
  set φ := fun s ↦ f s (weightedLift γ a b w s)
  have hφ := memWeightedContinuousOn_f_weightedLift h w
  have ht₁a := sub_pos.mpr ht₁.1; have ht₂a := sub_pos.mpr ht₂.1
  rw [riemannLiouvilleIntegral_interval_form μ ht₂.1.le,
    riemannLiouvilleIntegral_interval_form μ ht₁.1.le,
    smul_comm ((t₂ - a) ^ (1 - γ)) (Real.Gamma μ)⁻¹,
    smul_comm ((t₁ - a) ^ (1 - γ)) (Real.Gamma μ)⁻¹,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hGμ)]
  have hi₂ : IntervalIntegrable (fun s ↦ (t₂ - s) ^ (μ - 1) • φ s) volume a t₂ :=
    intervalIntegrable_rpow_smul_of_memWeightedContinuousOn
      h.hμ₀ h1γ_lt hφ (Ioc_subset_Icc_self ht₂)
  have hi₁ : IntervalIntegrable (fun s ↦ (t₁ - s) ^ (μ - 1) • φ s) volume a t₁ :=
    intervalIntegrable_rpow_smul_of_memWeightedContinuousOn
      h.hμ₀ h1γ_lt hφ (Ioc_subset_Icc_self ht₁)
  have hsub_left : uIcc a t₁ ⊆ uIcc a t₂ := by
    rw [uIcc_of_le ht₁.1.le, uIcc_of_le ht₂.1.le]; exact Icc_subset_Icc_right hlt.le
  have hsub_right : uIcc t₁ t₂ ⊆ uIcc a t₂ := by
    rw [uIcc_of_le hlt.le, uIcc_of_le ht₂.1.le]; exact Icc_subset_Icc_left ht₁.1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi₂.mono_set hsub_left) (hi₂.mono_set hsub_right),
    smul_add, add_sub_right_comm]
  have h_split_a : (t₂ - a) ^ (1 - γ) • (∫ s in a..t₁, (t₂ - s) ^ (μ - 1) • φ s) -
      (t₁ - a) ^ (1 - γ) • (∫ s in a..t₁, (t₁ - s) ^ (μ - 1) • φ s) =
      ∫ s in a..t₁, ((t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
        (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1)) • φ s := by
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    exact (intervalIntegral.integral_sub
      ((hi₂.mono_set hsub_left).smul ((t₂ - a) ^ (1 - γ)))
      (hi₁.smul ((t₁ - a) ^ (1 - γ)))).symm.trans
      (intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [Pi.smul_apply]; rw [sub_smul, mul_smul, mul_smul])
  have hi_diff : IntervalIntegrable (fun s ↦ ((t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
      (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1)) • φ s) volume a t₁ :=
    (((hi₂.mono_set hsub_left).smul ((t₂ - a) ^ (1 - γ))).sub
      (hi₁.smul ((t₁ - a) ^ (1 - γ)))).congr fun s _ ↦ by
        dsimp only [Pi.smul_apply]; rw [sub_smul, mul_smul, mul_smul]
  have hsub1 : uIcc a (a + η') ⊆ uIcc a t₁ := by
    rw [uIcc_of_le (by linarith : a ≤ a + η'), uIcc_of_le ht₁.1.le]
    exact Icc_subset_Icc_right haη_lt.le
  have hsub2 : uIcc (a + η') t₁ ⊆ uIcc a t₁ := by
    rw [uIcc_of_le haη_lt.le, uIcc_of_le ht₁.1.le]
    exact Icc_subset_Icc_left (by linarith : a ≤ a + η')
  rw [h_split_a, ← intervalIntegral.integral_add_adjacent_intervals
    (hi_diff.mono_set hsub1) (hi_diff.mono_set hsub2)]
  have hexp_γ : ((γ - 1) * q + 1) * (1 / q) = γ - 1 / p := by
    have hm := congrArg (q * ·) h.hpq; rw [mul_add, mul_one_div_cancel hq_pos.ne', mul_one] at hm
    rw [mul_one_div, div_eq_iff hq_pos.ne']; linarith
  have hc1_nn : 0 ≤ (b - a) ^ (1 - γ) * (δ₀ / 4) ^ (μ - 1) * R :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr h.hab).le _)
      (Real.rpow_nonneg (by linarith : 0 ≤ δ₀ / 4) _)) hR
  have hp1_le : (Real.Gamma μ)⁻¹ * ‖∫ s in a..(a + η'), ((t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
      (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1)) • φ s‖ ≤ C_η * η' ^ (γ - 1 / p) := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + η')]
    have hdom1 : IntegrableOn (fun s ↦
        ((b - a) ^ (1 - γ) * (δ₀ / 4) ^ (μ - 1) * R) * ((s - a) ^ (γ - 1) * ρ s))
        (Ioc a (a + η')) :=
      (IntegrableOn.congr_fun
        (integrableOn_rpow_mul_rho h le_rfl (by linarith : a ≤ a + η') le_rfl haη_lt_b.le
          (by norm_num : 0 < (0 : ℝ) * q + 1) hqγ_pos)
        (fun s _ ↦ by simp) measurableSet_Ioc).const_mul _
    have hint1 : ‖∫ s in Ioc a (a + η'), ((t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
        (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1)) • φ s‖ ≤
        ((b - a) ^ (1 - γ) * (δ₀ / 4) ^ (μ - 1) * R) *
          ∫ s in a..(a + η'), (s - a) ^ (γ - 1) * ρ s := by
      rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + η'), ← integral_const_mul]
      refine norm_integral_le_of_norm_le hdom1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hst₁ : δ₀ / 4 ≤ t₁ - s := by
        linarith [hs.2, show η' ≤ η from min_le_left _ _, show η ≤ δ₀ / 4 from min_le_left _ _]
      have hk1 := mul_le_mul
        (Real.rpow_le_rpow ht₂a.le (sub_le_sub_right ht₂.2 a) (sub_nonneg.mpr hγ₁))
        (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < δ₀ / 4)
          (by linarith : δ₀ / 4 ≤ t₂ - s) (by linarith [h.hμ₁] : μ - 1 ≤ 0))
        (Real.rpow_nonneg (by linarith : 0 ≤ t₂ - s) _)
        (Real.rpow_nonneg (sub_pos.mpr h.hab).le _)
      have hk2 := mul_le_mul
        (Real.rpow_le_rpow ht₁a.le (sub_le_sub_right ht₁.2 a) (sub_nonneg.mpr hγ₁))
        (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < δ₀ / 4) hst₁
          (by linarith [h.hμ₁] : μ - 1 ≤ 0))
        (Real.rpow_nonneg (by linarith : 0 ≤ t₁ - s) _)
        (Real.rpow_nonneg (sub_pos.mpr h.hab).le _)
      have habs := abs_sub_le_of_nonneg_le
        (mul_nonneg (Real.rpow_nonneg ht₂a.le _) (Real.rpow_nonneg (by linarith : 0 ≤ t₂ - s) _))
        hk1
        (mul_nonneg (Real.rpow_nonneg ht₁a.le _) (Real.rpow_nonneg (by linarith : 0 ≤ t₁ - s) _))
        hk2
      have hφ_s : ‖φ s‖ ≤ R * ((s - a) ^ (γ - 1) * ρ s) :=
        norm_rpow_smul_f_weightedLift_le h hw' ⟨hs.1, hs.2.trans haη_lt_b.le⟩
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul habs hφ_s (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr h.hab).le _)
          (Real.rpow_nonneg (by linarith : 0 ≤ δ₀ / 4) _))).trans_eq (by ring)
    have hhl := (holder_rpow_single_le le_rfl (by linarith : a ≤ a + η') haη_lt_b.le hconj.lt
      h.hq h.hpq hqγ_pos h.hρ_nonneg h.hρ_int).2
    rw [add_sub_cancel_left, hexp_γ] at hhl
    refine (mul_le_mul_of_nonneg_left (hint1.trans (mul_le_mul_of_nonneg_left hhl hc1_nn))
      (inv_nonneg.mpr hGμ)).trans_eq ?_
    dsimp only [C_η, rhoLp]; ring
  have hc3_nn : 0 ≤ (δ₀ / 2) ^ (γ - 1) * R :=
    mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ δ₀ / 2) _) hR
  have hp3_le : (Real.Gamma μ)⁻¹ *
      ‖∫ s in t₁..t₂, (t₂ - a) ^ (1 - γ) • ((t₂ - s) ^ (μ - 1) • φ s)‖ ≤
      C_tail * (t₂ - t₁) ^ (μ - 1 / p) := by
    rw [intervalIntegral.integral_smul, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht₂a.le _)]
    have hdom3 : IntegrableOn
        (fun s ↦ ((δ₀ / 2) ^ (γ - 1) * R) * ((t₂ - s) ^ (μ - 1) * ρ s)) (Ioc t₁ t₂) :=
      (IntegrableOn.congr_fun
        (integrableOn_rpow_mul_rho h ht₁.1.le hlt.le le_rfl ht₂.2 hqμ_pos
          (by norm_num : 0 < (0 : ℝ) * q + 1))
        (fun s _ ↦ by simp) measurableSet_Ioc).const_mul _
    have hint3 : ‖∫ s in t₁..t₂, (t₂ - s) ^ (μ - 1) • φ s‖ ≤
        ((δ₀ / 2) ^ (γ - 1) * R) * ∫ s in t₁..t₂, (t₂ - s) ^ (μ - 1) * ρ s := by
      refine (norm_subinterval_rpow_smul_le h hw' ht₁.1.le hlt.le le_rfl ht₂.2 hqμ_pos).trans ?_
      rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
        ← integral_const_mul R, ← integral_const_mul ((δ₀ / 2) ^ (γ - 1) * R)]
      have hdom_lhs : IntegrableOn
          (fun s ↦ R * ((t₂ - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * ρ s)) (Ioc t₁ t₂) :=
        (integrableOn_rpow_mul_rho h ht₁.1.le hlt.le le_rfl ht₂.2 hqμ_pos hqγ_pos).const_mul R
      refine setIntegral_mono_on_ae hdom_lhs hdom3 measurableSet_Ioc ?_
      filter_upwards with s hs
      have hpow_γ := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < δ₀ / 2)
        (show δ₀ / 2 ≤ s - a by linarith [hs.1, ht₁_big]) (sub_nonpos.mpr hγ₁)
      have hρs := h.hρ_nonneg s (Ioc_subset_Icc_self ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩)
      calc R * ((t₂ - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * ρ s)
          ≤ R * ((t₂ - s) ^ (μ - 1) * (δ₀ / 2) ^ (γ - 1) * ρ s) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_γ (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)) hρs) hR
        _ = ((δ₀ / 2) ^ (γ - 1) * R) * ((t₂ - s) ^ (μ - 1) * ρ s) := by ring
    have hhr := (holder_rpow_single_le ht₁.1.le hlt.le ht₂.2 hconj.lt h.hq h.hpq hqμ_pos
      h.hρ_nonneg h.hρ_int).1
    rw [mul_one_div, hdiv_exp] at hhr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.rpow_le_rpow ht₂a.le (sub_le_sub_right ht₂.2 a) (sub_nonneg.mpr hγ₁))
      (hint3.trans (mul_le_mul_of_nonneg_left hhr hc3_nn)) (norm_nonneg _)
      (Real.rpow_nonneg (sub_pos.mpr h.hab).le _)) (inv_nonneg.mpr hGμ)).trans_eq ?_
    dsimp only [C_tail, rhoLp, γ]; ring
  have hc2_nn : 0 ≤ (b - a) ^ (1 - γ) * η' ^ (γ - 1) * R :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr h.hab).le _)
      (Real.rpow_nonneg hη'_pos.le _)) hR
  have hp2_le : (Real.Gamma μ)⁻¹ * ‖∫ s in (a + η')..t₁, ((t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
      (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1)) • φ s‖ ≤
      ε / 8 + C_mid * (t₂ - t₁) ^ (μ - 1 / p) := by
    rw [intervalIntegral.integral_of_le haη_lt.le]
    have hpow_diff_lt : |(t₂ - a) ^ (1 - γ) - (t₁ - a) ^ (1 - γ)| < ε / (8 * M_ker) := by
      have hd := hδ₁_pow t₂ ⟨ht₂.1.le, ht₂.2⟩ t₁ ⟨ht₁.1.le, ht₁.2⟩
        (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
            exact hdiff.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      rwa [Real.dist_eq] at hd
    obtain ⟨hi_k2, hhold2⟩ :=
      rpow_sub_rpow_rho_integral_le h (by linarith : a ≤ a + η') haη_lt hlt ht₂.2
    have hi_d1 := (integrableOn_rpow_mul_rho h (by linarith : a ≤ a + η')
      haη_lt.le le_rfl ht₁.2 hqμ_pos hqγ_pos).const_mul
      (|(t₂ - a) ^ (1 - γ) - (t₁ - a) ^ (1 - γ)| * R)
    have hi_d2 := hi_k2.const_mul ((b - a) ^ (1 - γ) * η' ^ (γ - 1) * R)
    have h_nle : ‖∫ s in Ioc (a + η') t₁, ((t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
        (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1)) • φ s‖ ≤
        (|(t₂ - a) ^ (1 - γ) - (t₁ - a) ^ (1 - γ)| * R) *
          (∫ s in Ioc (a + η') t₁, (t₁ - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * ρ s) +
        ((b - a) ^ (1 - γ) * η' ^ (γ - 1) * R) *
          (∫ s in Ioc (a + η') t₁, ((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1)) * ρ s) := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (IntegrableOn.congr_set_ae hi_d1 Ioo_ae_eq_Ioc)
          (IntegrableOn.congr_set_ae hi_d2 Ioo_ae_eq_Ioc)]
      refine norm_integral_le_of_norm_le
        (IntegrableOn.congr_set_ae (hi_d1.add hi_d2) Ioo_ae_eq_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hker_s := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2)
        (sub_le_sub_right hlt.le s) (by linarith [h.hμ₁] : μ - 1 ≤ 0)
      have hker_sa := Real.rpow_le_rpow_of_nonpos hη'_pos
        (show η' ≤ s - a by linarith [hs.1]) (sub_nonpos.mpr hγ₁)
      have habs : |(t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
          (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1)| ≤
          |(t₂ - a) ^ (1 - γ) - (t₁ - a) ^ (1 - γ)| * (t₁ - s) ^ (μ - 1) +
            (b - a) ^ (1 - γ) * ((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1)) := by
        rw [show (t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
            (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1) =
          ((t₂ - a) ^ (1 - γ) - (t₁ - a) ^ (1 - γ)) * (t₂ - s) ^ (μ - 1) -
            (t₁ - a) ^ (1 - γ) * ((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1)) by ring]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr (hs.2.trans hlt)) _)]
          exact mul_le_mul_of_nonneg_left hker_s (abs_nonneg _)
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht₁a _),
            abs_of_nonneg (sub_nonneg.mpr hker_s)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow ht₁a.le (sub_le_sub_right ht₁.2 a) (sub_nonneg.mpr hγ₁))
            (sub_nonneg.mpr hker_s)
      have hρs := h.hρ_nonneg s (Ioc_subset_Icc_self ⟨by linarith [hs.1], hs.2.le.trans ht₁.2⟩)
      have hφ_s : ‖φ s‖ ≤ R * ((s - a) ^ (γ - 1) * ρ s) :=
        norm_rpow_smul_f_weightedLift_le h hw' ⟨by linarith [hs.1], hs.2.le.trans ht₁.2⟩
      rw [norm_smul, Real.norm_eq_abs]
      calc |(t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
              (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1)| * ‖φ s‖ ≤
            (|(t₂ - a) ^ (1 - γ) - (t₁ - a) ^ (1 - γ)| * (t₁ - s) ^ (μ - 1) +
              (b - a) ^ (1 - γ) * ((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1))) *
              (R * ((s - a) ^ (γ - 1) * ρ s)) :=
            mul_le_mul habs hφ_s (norm_nonneg _) ((abs_nonneg _).trans habs)
        _ = (|(t₂ - a) ^ (1 - γ) - (t₁ - a) ^ (1 - γ)| * R) *
              ((t₁ - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * ρ s) +
            ((b - a) ^ (1 - γ) * (s - a) ^ (γ - 1) * R) *
              (((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1)) * ρ s) := by ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hker_sa
              (Real.rpow_nonneg (sub_pos.mpr h.hab).le _)) hR)
            (mul_nonneg (sub_nonneg.mpr hker_s) hρs))
    have hpart1 : (Real.Gamma μ)⁻¹ * ((|(t₂ - a) ^ (1 - γ) - (t₁ - a) ^ (1 - γ)| * R) *
        (∫ s in Ioc (a + η') t₁, (t₁ - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * ρ s)) ≤ ε / 8 := by
      have hsub_t₁ : (∫ s in Ioc (a + η') t₁, (t₁ - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * ρ s) ≤
          ∫ s in a..t₁, (t₁ - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * ρ s := by
        rw [intervalIntegral.integral_of_le ht₁.1.le]
        refine setIntegral_mono_set
          (integrableOn_rpow_mul_rho h le_rfl ht₁.1.le le_rfl ht₁.2 hqμ_pos hqγ_pos) ?_
          (Eventually.of_forall (Ioc_subset_Ioc_left (by linarith : a ≤ a + η')))
        change ∀ᵐ s ∂volume.restrict (Ioc a t₁), _; rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [Ioo_ae_eq_Ioc] with s hs hm
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr (hs.mpr hm).2).le _)
          (Real.rpow_nonneg (sub_pos.mpr (hs.mpr hm).1).le _))
          (h.hρ_nonneg s (Ioc_subset_Icc_self ⟨(hs.mpr hm).1, (hs.mpr hm).2.le.trans ht₁.2⟩))
      have ht₁_pow_max : (t₁ - a) ^ (γ + μ - 1 - 1 / p) ≤
          max ((δ₀ / 2) ^ (γ + μ - 1 - 1 / p)) ((b - a) ^ (γ + μ - 1 - 1 / p)) := by
        rcases le_total 0 (γ + μ - 1 - 1 / p) with hexp_nn | hexp_np
        · exact (Real.rpow_le_rpow ht₁a.le (sub_le_sub_right ht₁.2 a) hexp_nn).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos
            (show (0 : ℝ) < δ₀ / 2 by linarith) ht₁_big hexp_np).trans (le_max_left _ _)
      have hsub_t₁' := hsub_t₁.trans
        ((holder_rpow_rho_le_betaLambda h.hμ₀ hμγ h.hp h.hq h.hpq ht₁ h.hρ_nonneg h.hρ_int).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht₁_pow_max (Real.rpow_nonneg hΛ _)) hrhoLp_nn))
      calc (Real.Gamma μ)⁻¹ * ((|(t₂ - a) ^ (1 - γ) - (t₁ - a) ^ (1 - γ)| * R) *
            (∫ s in Ioc (a + η') t₁, (t₁ - s) ^ (μ - 1) * (s - a) ^ (γ - 1) * ρ s))
          ≤ (Real.Gamma μ)⁻¹ * ((|(t₂ - a) ^ (1 - γ) - (t₁ - a) ^ (1 - γ)| * R) *
              (betaLambda q μ γ ^ (1 / q) * (max ((δ₀ / 2) ^ (γ + μ - 1 - 1 / p))
                ((b - a) ^ (γ + μ - 1 - 1 / p))) * rhoLp)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsub_t₁' (by positivity)) (by positivity)
        _ = |(t₂ - a) ^ (1 - γ) - (t₁ - a) ^ (1 - γ)| *
              ((Real.Gamma μ)⁻¹ * R * (betaLambda q μ γ ^ (1 / q)) *
                (max ((δ₀ / 2) ^ (γ + μ - 1 - 1 / p))
                  ((b - a) ^ (γ + μ - 1 - 1 / p))) * rhoLp) := by ring
        _ ≤ |(t₂ - a) ^ (1 - γ) - (t₁ - a) ^ (1 - γ)| * M_ker :=
            mul_le_mul_of_nonneg_left hM_ker_ge (abs_nonneg _)
        _ ≤ (ε / (8 * M_ker)) * M_ker := mul_le_mul_of_nonneg_right hpow_diff_lt.le hM_ker_pos.le
        _ = ε / 8 := by field_simp [hM_ker_pos.ne']
    have hpart2 : (Real.Gamma μ)⁻¹ * (((b - a) ^ (1 - γ) * η' ^ (γ - 1) * R) *
        (∫ s in Ioc (a + η') t₁, ((t₁ - s) ^ (μ - 1) - (t₂ - s) ^ (μ - 1)) * ρ s)) ≤
        C_mid * (t₂ - t₁) ^ (μ - 1 / p) := by
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hhold2 hc2_nn) (inv_nonneg.mpr hGμ)).trans_eq ?_
      dsimp only [C_mid, rhoLp]; ring
    have hmul_n := mul_le_mul_of_nonneg_left h_nle (inv_nonneg.mpr hGμ)
    rw [mul_add] at hmul_n
    exact hmul_n.trans (add_le_add hpart1 hpart2)
  have hmt_lt : (C_mid + C_tail) * (t₂ - t₁) ^ (μ - 1 / p) < ε / 8 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_pos.mpr hlt).le
      (hdiff.trans_le (min_le_right _ _)).le hμp_pos.le) hC_mt_nn).trans_lt hδ₂_lt
  rw [← intervalIntegral.integral_smul]
  have hnorm3 : ‖((∫ s in a..(a + η'), ((t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
          (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1)) • φ s) +
        ∫ s in (a + η')..t₁, ((t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
          (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1)) • φ s) +
      ∫ s in t₁..t₂, (t₂ - a) ^ (1 - γ) • ((t₂ - s) ^ (μ - 1) • φ s)‖ ≤
      ‖∫ s in a..(a + η'), ((t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
          (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1)) • φ s‖ +
      ‖∫ s in (a + η')..t₁, ((t₂ - a) ^ (1 - γ) * (t₂ - s) ^ (μ - 1) -
          (t₁ - a) ^ (1 - γ) * (t₁ - s) ^ (μ - 1)) • φ s‖ +
      ‖∫ s in t₁..t₂, (t₂ - a) ^ (1 - γ) • ((t₂ - s) ^ (μ - 1) • φ s)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hmul := mul_le_mul_of_nonneg_left hnorm3 (inv_nonneg.mpr hGμ)
  rw [mul_add, mul_add] at hmul
  exact hmul.trans ((add_le_add (add_le_add hp1_le hp2_le) hp3_le).trans
    (by linarith [hη'_lt, hmt_lt]))

/-- **Step 3**: The image of `Metric.closedBall 0 R` under
`nonlocalProfileMap` is equicontinuous on $[a, b]$. -/
theorem equicontinuous_nonlocalProfileMap_image
    {μ ν a b c d p q : ℝ} {m : ℕ} {τ lam : Fin m → ℝ} {f : ℝ → E → E} {ρ : ℝ → ℝ}
    (h : HilferNonlocalContractionHypotheses μ ν a b c d p q τ lam f ρ) {R : ℝ} (hR : 0 ≤ R) :
    Equicontinuous (fun w : Metric.closedBall (0 : C(Icc a b, E)) R ↦
      ⇑(nonlocalProfileMap μ ν a b c d τ lam f w)) := by
  set γ := hilferOrderParam μ ν; have h1γ_lt := one_sub_hilferParam_lt_one h.hμ₀ h.hμ₁.le h.hν₀
  let Ψ : C(Icc a b, E) → ℝ → E := fun w t ↦
    if ht : t ∈ Ioc a b then
      (t - a) ^ (1 - γ) • riemannLiouvilleIntegral μ a (fun s ↦ f s (weightedLift γ a b w s)) t
    else 0
  have hT_eq_Ψ : ∀ (w : C(Icc a b, E)) (y : Icc a b),
      (nonlocalProfileMap μ ν a b c d τ lam f w) y -
        (nonlocalProfileMap μ ν a b c d τ lam f w) ⟨a, le_rfl, h.hab.le⟩ = Ψ w y.1 := fun w y ↦ by
    have hT := memWeightedContinuousOn_hilferNonlocalOperator
      (c := c) (d := d) (τ := τ) (lam := lam) h.hμ₀ h.hμ₁ h.hν₀
      (memWeightedContinuousOn_f_weightedLift h w)
    have hc_eq : ∀ s (hs : s ∈ Ioc a b),
        (nonlocalProfileMap μ ν a b c d τ lam f w) ⟨s, Ioc_subset_Icc_self hs⟩ =
          (Real.Gamma γ)⁻¹ • hilferNonlocalInitVal μ ν a b c d τ lam f (weightedLift γ a b w) +
            Ψ w s := fun s hs ↦ by
      rw [nonlocalProfileMap_def, weightedProfile_apply_Ioc hT hs, hilferNonlocalOperator_def]
      dsimp only [Ψ]; simp only [hs, ↓reduceDIte]
      rw [smul_add, smul_smul, div_eq_mul_inv, ← mul_assoc,
        rpow_sub_mul_sub_rpow_eq_one (sub_pos.mpr hs.1), one_mul]
    have ha_eq : (nonlocalProfileMap μ ν a b c d τ lam f w) ⟨a, le_rfl, h.hab.le⟩ =
        (Real.Gamma γ)⁻¹ • hilferNonlocalInitVal μ ν a b c d τ lam f (weightedLift γ a b w) := by
      have hlim_Ψ : Tendsto (fun s ↦ Ψ w s) (𝓝[>] a) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by
          have h0 : (Real.Gamma (1 - (1 - γ)) / Real.Gamma (1 - (1 - γ) + μ)) *
              weightedContinuousNorm (1 - γ) a b (fun u ↦ f u (weightedLift γ a b w u)) *
              (a - a) ^ μ = 0 := by simp [Real.zero_rpow h.hμ₀.ne']
          rw [← h0]; exact tendsto_const_nhds.mul (((continuous_id.sub continuous_const).rpow_const
            fun _ ↦ Or.inr h.hμ₀.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
        filter_upwards [Ioc_mem_nhdsGT h.hab] with s hs
        dsimp only [Ψ]; simp only [hs, ↓reduceDIte]
        exact (norm_rpow_smul_riemannLiouvilleIntegral_le h.hμ₀ h1γ_lt
          (memWeightedContinuousOn_f_weightedLift h w) hs).trans_eq (mul_right_comm _ _ _)
      refine tendsto_nhds_unique
        (((nonlocalProfileMap μ ν a b c d τ lam f w).continuous.continuousAt.tendsto).comp
          (tendsto_clampIcc_nhdsGT h.hab)) ?_
      have hlim_rhs : Tendsto (fun s ↦
          (Real.Gamma γ)⁻¹ • hilferNonlocalInitVal μ ν a b c d τ lam f (weightedLift γ a b w) +
            Ψ w s) (𝓝[>] a)
          (𝓝 ((Real.Gamma γ)⁻¹ •
            hilferNonlocalInitVal μ ν a b c d τ lam f (weightedLift γ a b w) + 0)) :=
        tendsto_const_nhds.add hlim_Ψ
      rw [add_zero] at hlim_rhs; refine hlim_rhs.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT h.hab] with s hs
      change _ = (nonlocalProfileMap μ ν a b c d τ lam f w) (clampIcc h.hab.le s)
      rw [clampIcc_of_mem_Ioc h.hab.le hs, hc_eq s hs]
    rcases y.2.1.eq_or_lt with ha | hay
    · have hy : y = ⟨a, le_rfl, h.hab.le⟩ := Subtype.ext ha.symm; subst hy; simp [Ψ]
    · rw [hc_eq y.1 ⟨hay, y.2.2⟩, ha_eq]; abel
  rw [equicontinuous_iff_metric]; intro x₀ ε hε
  obtain ⟨δ, hδ_pos, hIoc_raw⟩ := exists_delta_weightedRLIntegral_sub_le h hR hε
  refine ⟨δ, hδ_pos, fun x hx ⟨w, hw⟩ ↦ ?_⟩
  have hΨ_cont : ContinuousOn (Ψ w) (Icc a b) :=
    (((nonlocalProfileMap μ ν a b c d τ lam f w).continuous.comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)).sub
      continuous_const).continuousOn.congr fun t ht ↦
        ((hT_eq_Ψ w (clampIcc h.hab.le t)).trans
          (by rw [clampIcc_of_mem_Icc h.hab.le ht])).symm
  have happrox : ∀ y ∈ Icc a b, ∃ yₙ : ℕ → ℝ, (∀ n, yₙ n ∈ Ioc a b) ∧ Tendsto yₙ atTop (𝓝 y) :=
    fun y hy ↦ by
      refine ⟨fun n ↦ max y (a + (b - a) / (n + 2 : ℝ)), fun n ↦ ?_, ?_⟩
      · have hn_pos : (0 : ℝ) < n + 2 := by positivity
        have hdiv_lt : (b - a) / (n + 2 : ℝ) < b - a :=
          (div_lt_iff₀ hn_pos).mpr (by nlinarith [h.hab])
        exact ⟨lt_max_of_lt_right (by linarith [div_pos (sub_pos.mpr h.hab) hn_pos]),
          max_le hy.2 (by linarith)⟩
      · have hlim0 : Tendsto (fun n : ℕ ↦ a + (b - a) / (n + 2 : ℝ)) atTop (𝓝 (a + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [add_zero] at hlim0
        simpa [max_eq_left hy.1] using (tendsto_const_nhds (x := y)).max hlim0
  obtain ⟨uₙ, huₙ_mem, huₙ_lim⟩ := happrox x.1 x.2
  obtain ⟨vₙ, hvₙ_mem, hvₙ_lim⟩ := happrox x₀.1 x₀.2
  have hev_dist : ∀ᶠ n in atTop, |uₙ n - vₙ n| < δ :=
    (tendsto_order.mp (huₙ_lim.sub hvₙ_lim).abs).2 δ
      (by simpa [Subtype.dist_eq, Real.dist_eq] using hx)
  have hΨ_Icc : ‖Ψ w x.1 - Ψ w x₀.1‖ ≤ ε / 2 := by
    refine le_of_tendsto (((hΨ_cont.continuousWithinAt x.2).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within uₙ huₙ_lim
        (Eventually.of_forall fun n ↦ Ioc_subset_Icc_self (huₙ_mem n)))).sub
      ((hΨ_cont.continuousWithinAt x₀.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within vₙ hvₙ_lim
          (Eventually.of_forall fun n ↦ Ioc_subset_Icc_self (hvₙ_mem n))))).norm ?_
    filter_upwards [hev_dist] with n hn
    rcases le_total (vₙ n) (uₙ n) with hvu | huv
    · dsimp only [Function.comp_def, Ψ]; simp only [huₙ_mem n, hvₙ_mem n, ↓reduceDIte]
      exact hIoc_raw w hw (vₙ n) (uₙ n) (hvₙ_mem n) (huₙ_mem n) hvu
        ((abs_of_nonneg (sub_nonneg.mpr hvu)).symm ▸ hn)
    · dsimp only [Function.comp_def, Ψ]; simp only [huₙ_mem n, hvₙ_mem n, ↓reduceDIte]
      rw [norm_sub_rev]
      exact hIoc_raw w hw (uₙ n) (vₙ n) (huₙ_mem n) (hvₙ_mem n) huv
        ((abs_of_nonneg (sub_nonneg.mpr huv)).symm ▸ (abs_sub_comm (uₙ n) (vₙ n) ▸ hn))
  rw [dist_eq_norm, show (nonlocalProfileMap μ ν a b c d τ lam f w) x -
    (nonlocalProfileMap μ ν a b c d τ lam f w) x₀ = Ψ w x.1 - Ψ w x₀.1 by
    rw [← hT_eq_Ψ w x, ← hT_eq_Ψ w x₀]; abel]
  exact hΨ_Icc.trans_lt (by linarith)

end Complete

end OperatorSteps

end Papers.arxiv_1909_13679

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, "On the Nonlinear Impulsive
Volterra-Fredholm Integrodifferential Equations", arXiv:1908.09545 (staged 2019-08-26 source),
https://arxiv.org/abs/1908.09545. Original paper copyright (c) 2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, formalized, and repaired where noted in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1908_09545.MixedInequality
public import Papers.arxiv_1908_09545.VolterraGronwall

/-!
# Repaired Mixed Volterra–Fredholm Impulsive Grönwall Inequalities

Repaired finite-interval mixed Volterra–Fredholm impulsive Grönwall inequalities and
specializations for Section 5 of Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C.
Sousa, *On the Nonlinear Impulsive Volterra–Fredholm Integrodifferential Equations*
(`main.tex`, lines 399–457, ):

- `mixed_impulsive_gronwall_Icc_of_bound`: repaired mixed Volterra–Fredholm impulsive Grönwall
  inequality for any continuous upper bound `K₂ σ` on `k₂ t σ ς` under the Fredholm smallness
  condition `θ := ∫ t in 0..b, (∫ σ in 0..t, K₂ σ) * volterraImpulseFactor b_ker k₁ β τ t < 1`.
- `mixed_impulsive_gronwall_Icc`: canonical supremum specialization with
  `K₂ σ := fredholmKernelSup k₂ b σ`.
- `impulsive_volterra_gronwall_Icc_of_mixed`: pure Volterra (`k₂ = 0`) specialization.
- `eq_zero_of_mixed_impulsive_gronwall_zero_of_bound` and
  `eq_zero_of_mixed_impulsive_gronwall_zero`: homogeneous (`a ≡ 0`) vanishing corollaries.

## Main declarations

- `Papers.arxiv_1908_09545.mixed_impulsive_gronwall_Icc_of_bound`
- `Papers.arxiv_1908_09545.mixed_impulsive_gronwall_Icc`
- `Papers.arxiv_1908_09545.impulsive_volterra_gronwall_Icc_of_mixed`
- `Papers.arxiv_1908_09545.eq_zero_of_mixed_impulsive_gronwall_zero_of_bound`
- `Papers.arxiv_1908_09545.eq_zero_of_mixed_impulsive_gronwall_zero`

## Source correspondence

-  (Section 5, repaired finite-interval Volterra–Fredholm impulsive Grönwall
  inequality and specializations): `mixed_impulsive_gronwall_Icc_of_bound`,
  `mixed_impulsive_gronwall_Icc`, `impulsive_volterra_gronwall_Icc_of_mixed`,
  `eq_zero_of_mixed_impulsive_gronwall_zero_of_bound`, and
  `eq_zero_of_mixed_impulsive_gronwall_zero`.

## Formalization Notes

In `main.tex` (Section 5, , lines 399–457):
- Under the Fredholm contraction-smallness condition `\int_0^b \Phi(t) E₁(t) dt < 1` where
  `\Phi(t) = \int_0^t K₂(\sigma) d\sigma` and `E₁` is `volterraImpulseFactor`, any nonnegative
  solution `u` satisfies
  `u(t) ≤ (a(t) + \Phi(t) * (\int_0^b a(\varsigma) E₁(\varsigma) d\varsigma / (1 - \theta)))`
  `* E₁(t)` on `[0, b]`, with `not_mixed_impulsive_gronwall_small_kernel` attaining exact equality.
-/

public section

namespace Papers.arxiv_1908_09545

open Filter MeasureTheory Set
open scoped NNReal Topology

section MixedGronwall

private lemma continuousOn_intervalIntegrable_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) : IntervalIntegrable f volume a b :=
  (Set.uIcc_of_le hab ▸ hf).intervalIntegrable

private lemma integrableOn_mul_of_continuousOn {G u : ℝ → ℝ} {a b : ℝ}
    (hG : ContinuousOn G (Set.Icc a b)) (hu : IntegrableOn u (Set.Icc a b)) :
    IntegrableOn (fun σ ↦ G σ * u σ) (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  refine (hu.norm.const_mul (max M 0)).mono'
    ((hG.aestronglyMeasurable measurableSet_Icc).mul hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM σ hσ).trans (le_max_left M 0)) (norm_nonneg _)

private lemma continuousOn_intervalIntegral_kernel_fixed_mul (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ)
    {b : ℝ} (hb : 0 ≤ b)
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hu_int : IntegrableOn u (Set.Icc 0 b))
    (hu_bd : ∃ C : ℝ, ∀ ς ∈ Set.Icc 0 b, ‖u ς‖ ≤ C) :
    ContinuousOn (fun σ ↦ ∫ ς in 0..b, K σ ς * u ς) (Set.Icc 0 b) := by
  rw [Metric.continuousOn_iff]
  intro σ₀ hσ₀ ε hε
  have hcomp : IsCompact (Set.Icc 0 b ×ˢ Set.Icc 0 b) := isCompact_Icc.prod isCompact_Icc
  have hK_unif := hcomp.uniformContinuousOn_of_continuous hK
  obtain ⟨C₀, hC₀⟩ := hu_bd
  let C : ℝ := max C₀ 0
  let denom : ℝ := b * C + 1
  obtain ⟨δ, hδ, hK_δ⟩ := Metric.uniformContinuousOn_iff.mp hK_unif (ε / denom) (by positivity)
  refine ⟨δ, hδ, fun σ hσ hdist ↦ ?_⟩
  have hint_fn : ∀ r ∈ Set.Icc 0 b, IntervalIntegrable (fun ς ↦ K r ς * u ς) volume 0 b :=
    fun r hr ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
      (integrableOn_mul_of_continuousOn
        (hK.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id) fun ς hς ↦ ⟨hr, hς⟩)
        hu_int)
  have hsub : (∫ ς in 0..b, K σ ς * u ς) - ∫ ς in 0..b, K σ₀ ς * u ς =
      ∫ ς in 0..b, (K σ ς - K σ₀ ς) * u ς := by
    simp_rw [sub_mul]
    exact (intervalIntegral.integral_sub (hint_fn σ hσ) (hint_fn σ₀ hσ₀)).symm
  rw [Real.dist_eq, hsub]
  have hbd : ∀ ς ∈ Set.uIoc 0 b, ‖(K σ ς - K σ₀ ς) * u ς‖ ≤ (ε / denom) * C := by
    intro ς hς
    have hς_mem : ς ∈ Set.Icc 0 b := (Set.uIcc_of_le hb) ▸ Set.uIoc_subset_uIcc hς
    have hK_lt : ‖K σ ς - K σ₀ ς‖ < ε / denom := by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      refine hK_δ (σ, ς) ⟨hσ, hς_mem⟩ (σ₀, ς) ⟨hσ₀, hς_mem⟩ ?_
      rw [Prod.dist_eq, dist_self]
      exact max_lt hdist hδ
    rw [norm_mul]
    exact mul_le_mul hK_lt.le ((hC₀ ς hς_mem).trans (le_max_left _ _)) (norm_nonneg _)
      (by positivity)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hb] at hle
  have hlt : (ε / denom) * C * b < ε := by
    rw [mul_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have hlt_d : C * b < denom := by dsimp [denom]; linarith
    nlinarith
  exact hle.trans_lt hlt

private lemma monotoneOn_mul_nonneg {f g : ℝ → ℝ} {s : Set ℝ}
    (hf_nn : ∀ t ∈ s, 0 ≤ f t) (hf_mono : MonotoneOn f s)
    (hg_nn : ∀ t ∈ s, 0 ≤ g t) (hg_mono : MonotoneOn g s) :
    MonotoneOn (fun t ↦ f t * g t) s :=
  fun _ ht₁ _ ht₂ h₁₂ ↦ mul_le_mul (hf_mono ht₁ ht₂ h₁₂) (hg_mono ht₁ ht₂ h₁₂)
    (hg_nn _ ht₁) (hf_nn _ ht₂)

/-- **Repaired mixed Volterra–Fredholm impulsive Grönwall inequality (general upper-bound form).**
Let `K₂` be continuous and nonnegative on `[0, b]` with `k₂ t σ ς ≤ K₂ σ` on `[0, b]^3`, let
`Φ t := ∫ σ in 0..t, K₂ σ`, and let `E₁ t := volterraImpulseFactor b_ker k₁ β τ t`. If
`θ := ∫ t in 0..b, Φ t * E₁ t < 1`, then any nonnegative impulsive piecewise continuous solution
`u` of the mixed Volterra–Fredholm impulsive inequality satisfies
`u t ≤ (a t + Φ t * ((∫ ς in 0..b, a ς * E₁ ς) / (1 - θ))) * E₁ t` on `[0, b]`. -/
theorem mixed_impulsive_gronwall_Icc_of_bound {n : ℕ} {b : ℝ} {τ : Fin n → ℝ}
    {u a : ℝ → ℝ} {b_ker : ℝ → ℝ → ℝ} {k₁ k₂ : ℝ → ℝ → ℝ → ℝ} {β : Fin n → ℝ → ℝ}
    {K₂ : ℝ → ℝ}
    (hb : 0 ≤ b) (hτ_mono : StrictMono τ) (hτ_mem : ∀ j : Fin n, 0 < τ j ∧ τ j < b)
    (hu_pc : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) u)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ u t)
    (ha_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ a t) (ha_mono : MonotoneOn a (Set.Icc 0 b))
    (hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hb_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, 0 ≤ b_ker t σ)
    (hb_mono : ∀ σ ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc 0 b))
    (hk₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hk₁_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₁ t σ ς)
    (hk₁_mono : ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b,
      MonotoneOn (fun t ↦ k₁ t σ ς) (Set.Icc 0 b))
    (hk₂_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hβ_nonneg : ∀ j : Fin n, ∀ t ∈ Set.Icc 0 b, 0 ≤ β j t)
    (hβ_mono : ∀ j : Fin n, MonotoneOn (β j) (Set.Icc 0 b))
    (hK₂_cont : ContinuousOn K₂ (Set.Icc 0 b))
    (hK₂_nonneg : ∀ σ ∈ Set.Icc 0 b, 0 ≤ K₂ σ)
    (hk₂_le : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, k₂ t σ ς ≤ K₂ σ)
    (hθ : (∫ t in 0..b, (∫ σ in 0..t, K₂ σ) *
      volterraImpulseFactor b_ker k₁ β τ t) < 1)
    (hle : ∀ t ∈ Set.Icc 0 b,
      u t ≤ a t + (∫ σ in 0..t, b_ker t σ * u σ) +
        (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) +
        (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς) +
        ∑ j : Fin n with τ j < t, β j t * u (τ j)) :
    ∀ t ∈ Set.Icc 0 b,
      u t ≤ (a t + (∫ σ in 0..t, K₂ σ) *
        ((∫ ς in 0..b, a ς * volterraImpulseFactor b_ker k₁ β τ ς) /
          (1 - ∫ ς in 0..b, (∫ σ in 0..ς, K₂ σ) *
            volterraImpulseFactor b_ker k₁ β τ ς))) *
        volterraImpulseFactor b_ker k₁ β τ t := by
  let Φ : ℝ → ℝ := fun t ↦ ∫ σ in 0..t, K₂ σ
  let E₁ : ℝ → ℝ := volterraImpulseFactor b_ker k₁ β τ
  let I : ℝ := ∫ ς in 0..b, u ς
  have hu_int : IntegrableOn u (Set.Icc 0 b) :=
    hu_pc.integrableOn_Icc ((Set.countable_range τ).mono Set.inter_subset_left)
  have hu_bd : ∃ C : ℝ, ∀ ς ∈ Set.Icc 0 b, ‖u ς‖ ≤ C := hu_pc.exists_bound_norm_Icc
  have hI_nonneg : 0 ≤ I := intervalIntegral.integral_nonneg hb hu_nonneg
  have hΦ_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ Φ t := fun t ht ↦
    intervalIntegral.integral_nonneg ht.1 fun σ hσ ↦
      hK₂_nonneg σ (Set.Icc_subset_Icc_right ht.2 hσ)
  have hΦ_mono : MonotoneOn Φ (Set.Icc 0 b) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    refine intervalIntegral.integral_mono_interval le_rfl ht₁.1 ht₁₂ ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      exact hK₂_nonneg σ ⟨hσ.1.le, hσ.2.trans ht₂.2⟩
    · exact continuousOn_intervalIntegrable_Icc ht₂.1
        (hK₂_cont.mono (Set.Icc_subset_Icc_right ht₂.2))
  have hfred_le : ∀ t ∈ Set.Icc 0 b,
      (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς) ≤ Φ t * I := by
    intro t ht
    have hk₂_slice : ContinuousOn (fun p : ℝ × ℝ ↦ k₂ t p.1 p.2)
        (Set.Icc 0 b ×ˢ Set.Icc 0 b) :=
      hk₂_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
        fun p hp ↦ ⟨ht, hp.1, hp.2⟩
    have hi_lhs : IntervalIntegrable (fun σ ↦ ∫ ς in 0..b, k₂ t σ ς * u ς) volume 0 t :=
      continuousOn_intervalIntegrable_Icc ht.1
        ((continuousOn_intervalIntegral_kernel_fixed_mul (k₂ t) u hb hk₂_slice hu_int hu_bd).mono
          (Set.Icc_subset_Icc_right ht.2))
    have hi_rhs : IntervalIntegrable (fun σ ↦ K₂ σ * I) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hK₂_cont.mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc.mul_const I)
    have hinner : ∀ σ ∈ Set.Icc 0 t,
        (∫ ς in 0..b, k₂ t σ ς * u ς) ≤ K₂ σ * I := by
      intro σ hσ
      have hσ_mem : σ ∈ Set.Icc 0 b := Set.Icc_subset_Icc_right ht.2 hσ
      have hi1 : IntervalIntegrable (fun ς ↦ k₂ t σ ς * u ς) volume 0 b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
          (integrableOn_mul_of_continuousOn
            (hk₂_slice.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
              fun ς hς ↦ ⟨hσ_mem, hς⟩) hu_int)
      have hi2 : IntervalIntegrable (fun ς ↦ K₂ σ * u ς) volume 0 b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
          (hu_int.const_mul (K₂ σ))
      have hmono := intervalIntegral.integral_mono_on hb hi1 hi2 fun ς hς ↦
        mul_le_mul_of_nonneg_right (hk₂_le t ht σ hσ_mem ς hς) (hu_nonneg ς hς)
      rwa [intervalIntegral.integral_const_mul] at hmono
    calc (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς)
        ≤ ∫ σ in 0..t, K₂ σ * I := intervalIntegral.integral_mono_on ht.1 hi_lhs hi_rhs hinner
      _ = Φ t * I := intervalIntegral.integral_mul_const I K₂
  let a_tilde : ℝ → ℝ := fun t ↦ a t + Φ t * I
  have ha_tilde_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ a_tilde t := fun t ht ↦
    add_nonneg (ha_nonneg t ht) (mul_nonneg (hΦ_nonneg t ht) hI_nonneg)
  have ha_tilde_mono : MonotoneOn a_tilde (Set.Icc 0 b) := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦
    add_le_add (ha_mono ht₁ ht₂ ht₁₂)
      (mul_le_mul_of_nonneg_right (hΦ_mono ht₁ ht₂ ht₁₂) hI_nonneg)
  have hle_volterra : ∀ t ∈ Set.Icc 0 b,
      u t ≤ a_tilde t + (∫ σ in 0..t, b_ker t σ * u σ) +
        (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) +
        ∑ j : Fin n with τ j < t, β j t * u (τ j) := by
    intro t ht
    have h1 := hle t ht
    have h2 := hfred_le t ht
    dsimp [a_tilde]
    linarith
  have hvol := impulsive_volterra_gronwall_Icc hτ_mono hτ_mem hu_pc hu_nonneg
    ha_tilde_nonneg ha_tilde_mono hb_cont hb_nonneg hb_mono hk₁_cont hk₁_nonneg hk₁_mono
    hβ_nonneg hβ_mono hle_volterra
  have hE₁_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ E₁ t := fun t ht ↦
    volterraImpulseFactor_nonneg (fun j ↦ hβ_nonneg j t ht)
  have hE₁_mono : MonotoneOn E₁ (Set.Icc 0 b) :=
    volterraImpulseFactor_monotoneOn hb_cont hb_nonneg hb_mono hk₁_cont hk₁_nonneg hk₁_mono
      hβ_nonneg hβ_mono
  have haE_mono : MonotoneOn (fun ς ↦ a ς * E₁ ς) (Set.Icc 0 b) :=
    monotoneOn_mul_nonneg ha_nonneg ha_mono hE₁_nonneg hE₁_mono
  have hΦE_mono : MonotoneOn (fun ς ↦ Φ ς * E₁ ς) (Set.Icc 0 b) :=
    monotoneOn_mul_nonneg hΦ_nonneg hΦ_mono hE₁_nonneg hE₁_mono
  have hi_u : IntervalIntegrable u volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr hu_int
  have hi_aE : IntervalIntegrable (fun ς ↦ a ς * E₁ ς) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
      (haE_mono.integrableOn_isCompact isCompact_Icc)
  have hi_ΦE : IntervalIntegrable (fun ς ↦ Φ ς * E₁ ς) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
      (hΦE_mono.integrableOn_isCompact isCompact_Icc)
  have hI_le : I ≤ (∫ ς in 0..b, a ς * E₁ ς) + I * ∫ ς in 0..b, Φ ς * E₁ ς := by
    have hpt : ∀ ς ∈ Set.Icc 0 b, u ς ≤ a ς * E₁ ς + I * (Φ ς * E₁ ς) := fun ς hς ↦ by
      have hς' := hvol ς hς
      have hEq : a_tilde ς * (∏ j : Fin n with τ j < ς, (1 + β j ς)) *
            Real.exp ((∫ σ in 0..ς, b_ker ς σ) + ∫ σ in 0..ς, ∫ s in 0..σ, k₁ ς σ s) =
          a ς * E₁ ς + I * (Φ ς * E₁ ς) := by
        dsimp [a_tilde, E₁]
        rw [volterraImpulseFactor_def]
        ring
      exact hς'.trans_eq hEq
    have hmono := intervalIntegral.integral_mono_on hb hi_u
      (hi_aE.add (hi_ΦE.const_mul I)) hpt
    rwa [intervalIntegral.integral_add hi_aE (hi_ΦE.const_mul I),
      intervalIntegral.integral_const_mul] at hmono
  have h1θ_pos : 0 < 1 - ∫ ς in 0..b, Φ ς * E₁ ς := sub_pos.mpr hθ
  have hI_bound : I ≤ (∫ ς in 0..b, a ς * E₁ ς) / (1 - ∫ ς in 0..b, Φ ς * E₁ ς) :=
    (le_div_iff₀ h1θ_pos).mpr (by linarith)
  intro t ht
  have hvt := hvol t ht
  have hEq : a_tilde t * (∏ j : Fin n with τ j < t, (1 + β j t)) *
        Real.exp ((∫ σ in 0..t, b_ker t σ) + ∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς) =
      (a t + Φ t * I) * E₁ t := by
    dsimp [a_tilde, E₁]
    rw [volterraImpulseFactor_def]
    ring
  calc u t ≤ (a t + Φ t * I) * E₁ t := hvt.trans_eq hEq
    _ ≤ (a t + Φ t * ((∫ ς in 0..b, a ς * E₁ ς) / (1 - ∫ ς in 0..b, Φ ς * E₁ ς))) * E₁ t :=
        mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hI_bound (hΦ_nonneg t ht)))
          (hE₁_nonneg t ht)

/-- **Repaired mixed Volterra–Fredholm impulsive Grönwall inequality (canonical supremum form).**
Specializes `mixed_impulsive_gronwall_Icc_of_bound` to `K₂ σ := fredholmKernelSup k₂ b σ`. -/
theorem mixed_impulsive_gronwall_Icc {n : ℕ} {b : ℝ} {τ : Fin n → ℝ}
    {u a : ℝ → ℝ} {b_ker : ℝ → ℝ → ℝ} {k₁ k₂ : ℝ → ℝ → ℝ → ℝ} {β : Fin n → ℝ → ℝ}
    (hb : 0 ≤ b) (hτ_mono : StrictMono τ) (hτ_mem : ∀ j : Fin n, 0 < τ j ∧ τ j < b)
    (hu_pc : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) u)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ u t)
    (ha_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ a t) (ha_mono : MonotoneOn a (Set.Icc 0 b))
    (hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hb_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, 0 ≤ b_ker t σ)
    (hb_mono : ∀ σ ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc 0 b))
    (hk₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hk₁_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₁ t σ ς)
    (hk₁_mono : ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b,
      MonotoneOn (fun t ↦ k₁ t σ ς) (Set.Icc 0 b))
    (hk₂_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hk₂_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₂ t σ ς)
    (hk₂_mono : ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b,
      MonotoneOn (fun t ↦ k₂ t σ ς) (Set.Icc 0 b))
    (hβ_nonneg : ∀ j : Fin n, ∀ t ∈ Set.Icc 0 b, 0 ≤ β j t)
    (hβ_mono : ∀ j : Fin n, MonotoneOn (β j) (Set.Icc 0 b))
    (hθ : (∫ t in 0..b, (∫ σ in 0..t, fredholmKernelSup k₂ b σ) *
      volterraImpulseFactor b_ker k₁ β τ t) < 1)
    (hle : ∀ t ∈ Set.Icc 0 b,
      u t ≤ a t + (∫ σ in 0..t, b_ker t σ * u σ) +
        (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) +
        (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς) +
        ∑ j : Fin n with τ j < t, β j t * u (τ j)) :
    ∀ t ∈ Set.Icc 0 b,
      u t ≤ (a t + (∫ σ in 0..t, fredholmKernelSup k₂ b σ) *
        ((∫ ς in 0..b, a ς * volterraImpulseFactor b_ker k₁ β τ ς) /
          (1 - ∫ ς in 0..b, (∫ σ in 0..ς, fredholmKernelSup k₂ b σ) *
            volterraImpulseFactor b_ker k₁ β τ ς))) *
        volterraImpulseFactor b_ker k₁ β τ t := by
  have hK₂_cont : ContinuousOn (fredholmKernelSup k₂ b) (Set.Icc 0 b) :=
    continuousOn_fredholmKernelSup hk₂_cont
  have hK₂_nonneg : ∀ σ ∈ Set.Icc 0 b, 0 ≤ fredholmKernelSup k₂ b σ := fun σ hσ ↦
    fredholmKernelSup_nonneg fun ς hς ↦ hk₂_nonneg b ⟨hb, le_rfl⟩ σ hσ ς hς
  have hk₂_le : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b,
      k₂ t σ ς ≤ fredholmKernelSup k₂ b σ := by
    intro t ht σ hσ ς hς
    have hk_slice : ContinuousOn (k₂ b σ) (Set.Icc 0 b) :=
      hk₂_cont.comp (ContinuousOn.prodMk continuousOn_const
        (ContinuousOn.prodMk continuousOn_const continuousOn_id))
        fun ς' hς' ↦ ⟨⟨hb, le_rfl⟩, hσ, hς'⟩
    exact le_fredholmKernelSup hk_slice (fun ς' hς' ↦ hk₂_mono σ hσ ς' hς') ht hς
  exact mixed_impulsive_gronwall_Icc_of_bound hb hτ_mono hτ_mem hu_pc hu_nonneg
    ha_nonneg ha_mono hb_cont hb_nonneg hb_mono hk₁_cont hk₁_nonneg hk₁_mono hk₂_cont
    hβ_nonneg hβ_mono hK₂_cont hK₂_nonneg hk₂_le hθ hle

/-- **Pure Volterra specialization (`k₂ = 0`) of the repaired mixed inequality.**
Recovers the finite-interval Volterra impulsive Grönwall inequality on `[0, b]` by setting
`k₂ := 0` and `K₂ := 0` in `mixed_impulsive_gronwall_Icc_of_bound`. -/
theorem impulsive_volterra_gronwall_Icc_of_mixed {n : ℕ} {b : ℝ} {τ : Fin n → ℝ}
    {u a : ℝ → ℝ} {b_ker : ℝ → ℝ → ℝ} {k₁ : ℝ → ℝ → ℝ → ℝ} {β : Fin n → ℝ → ℝ}
    (hτ_mono : StrictMono τ) (hτ_mem : ∀ j : Fin n, 0 < τ j ∧ τ j < b)
    (hu_pc : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) u)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ u t)
    (ha_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ a t) (ha_mono : MonotoneOn a (Set.Icc 0 b))
    (hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hb_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, 0 ≤ b_ker t σ)
    (hb_mono : ∀ σ ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc 0 b))
    (hk₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hk₁_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₁ t σ ς)
    (hk₁_mono : ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b,
      MonotoneOn (fun t ↦ k₁ t σ ς) (Set.Icc 0 b))
    (hβ_nonneg : ∀ j : Fin n, ∀ t ∈ Set.Icc 0 b, 0 ≤ β j t)
    (hβ_mono : ∀ j : Fin n, MonotoneOn (β j) (Set.Icc 0 b))
    (hle : ∀ t ∈ Set.Icc 0 b,
      u t ≤ a t + (∫ σ in 0..t, b_ker t σ * u σ) +
        (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) +
        ∑ j : Fin n with τ j < t, β j t * u (τ j)) :
    ∀ t ∈ Set.Icc 0 b,
      u t ≤ a t * (∏ j : Fin n with τ j < t, (1 + β j t)) *
        Real.exp ((∫ σ in 0..t, b_ker t σ) + ∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς) := by
  intro t ht
  have hb : 0 ≤ b := ht.1.trans ht.2
  have hres := mixed_impulsive_gronwall_Icc_of_bound (k₂ := fun _ _ _ ↦ 0) (K₂ := fun _ ↦ 0)
    hb hτ_mono hτ_mem hu_pc hu_nonneg ha_nonneg ha_mono hb_cont hb_nonneg hb_mono
    hk₁_cont hk₁_nonneg hk₁_mono continuousOn_const hβ_nonneg hβ_mono continuousOn_const
    (fun _ _ ↦ le_rfl) (fun _ _ _ _ _ _ ↦ le_rfl) (by simp)
    (fun s hs ↦ by simpa only [zero_mul, intervalIntegral.integral_zero, add_zero] using hle s hs)
    t ht
  simp only [intervalIntegral.integral_zero, zero_mul, add_zero] at hres
  rw [volterraImpulseFactor_def] at hres
  linarith

/-- **Homogeneous vanishing corollary (general upper-bound form).**
When `a ≡ 0` and the Fredholm smallness condition `θ < 1` holds for an upper bound `K₂`, any
nonnegative impulsive piecewise continuous solution `u` vanishes identically on `[0, b]`. -/
theorem eq_zero_of_mixed_impulsive_gronwall_zero_of_bound {n : ℕ} {b : ℝ} {τ : Fin n → ℝ}
    {u : ℝ → ℝ} {b_ker : ℝ → ℝ → ℝ} {k₁ k₂ : ℝ → ℝ → ℝ → ℝ} {β : Fin n → ℝ → ℝ}
    {K₂ : ℝ → ℝ}
    (hb : 0 ≤ b) (hτ_mono : StrictMono τ) (hτ_mem : ∀ j : Fin n, 0 < τ j ∧ τ j < b)
    (hu_pc : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) u)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ u t)
    (hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hb_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, 0 ≤ b_ker t σ)
    (hb_mono : ∀ σ ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc 0 b))
    (hk₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hk₁_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₁ t σ ς)
    (hk₁_mono : ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b,
      MonotoneOn (fun t ↦ k₁ t σ ς) (Set.Icc 0 b))
    (hk₂_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hβ_nonneg : ∀ j : Fin n, ∀ t ∈ Set.Icc 0 b, 0 ≤ β j t)
    (hβ_mono : ∀ j : Fin n, MonotoneOn (β j) (Set.Icc 0 b))
    (hK₂_cont : ContinuousOn K₂ (Set.Icc 0 b))
    (hK₂_nonneg : ∀ σ ∈ Set.Icc 0 b, 0 ≤ K₂ σ)
    (hk₂_le : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, k₂ t σ ς ≤ K₂ σ)
    (hθ : (∫ t in 0..b, (∫ σ in 0..t, K₂ σ) *
      volterraImpulseFactor b_ker k₁ β τ t) < 1)
    (hle : ∀ t ∈ Set.Icc 0 b,
      u t ≤ (∫ σ in 0..t, b_ker t σ * u σ) +
        (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) +
        (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς) +
        ∑ j : Fin n with τ j < t, β j t * u (τ j)) :
    ∀ t ∈ Set.Icc 0 b, u t = 0 := by
  have hres := mixed_impulsive_gronwall_Icc_of_bound (a := fun _ ↦ 0) hb hτ_mono hτ_mem
    hu_pc hu_nonneg (fun _ _ ↦ le_rfl) monotoneOn_const hb_cont hb_nonneg hb_mono
    hk₁_cont hk₁_nonneg hk₁_mono hk₂_cont hβ_nonneg hβ_mono hK₂_cont hK₂_nonneg hk₂_le hθ
    (fun t ht ↦ by simpa only [zero_add] using hle t ht)
  intro t ht
  have hle0 := hres t ht
  simp only [zero_mul, intervalIntegral.integral_zero, zero_div, mul_zero, add_zero] at hle0
  exact le_antisymm hle0 (hu_nonneg t ht)

/-- **Homogeneous vanishing corollary (canonical supremum form).**
When `a ≡ 0` and the Fredholm smallness condition `θ < 1` holds for `fredholmKernelSup k₂ b`,
any nonnegative impulsive piecewise continuous solution `u` vanishes identically on `[0, b]`. -/
theorem eq_zero_of_mixed_impulsive_gronwall_zero {n : ℕ} {b : ℝ} {τ : Fin n → ℝ}
    {u : ℝ → ℝ} {b_ker : ℝ → ℝ → ℝ} {k₁ k₂ : ℝ → ℝ → ℝ → ℝ} {β : Fin n → ℝ → ℝ}
    (hb : 0 ≤ b) (hτ_mono : StrictMono τ) (hτ_mem : ∀ j : Fin n, 0 < τ j ∧ τ j < b)
    (hu_pc : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) u)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ u t)
    (hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hb_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, 0 ≤ b_ker t σ)
    (hb_mono : ∀ σ ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc 0 b))
    (hk₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hk₁_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₁ t σ ς)
    (hk₁_mono : ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b,
      MonotoneOn (fun t ↦ k₁ t σ ς) (Set.Icc 0 b))
    (hk₂_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hk₂_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₂ t σ ς)
    (hk₂_mono : ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b,
      MonotoneOn (fun t ↦ k₂ t σ ς) (Set.Icc 0 b))
    (hβ_nonneg : ∀ j : Fin n, ∀ t ∈ Set.Icc 0 b, 0 ≤ β j t)
    (hβ_mono : ∀ j : Fin n, MonotoneOn (β j) (Set.Icc 0 b))
    (hθ : (∫ t in 0..b, (∫ σ in 0..t, fredholmKernelSup k₂ b σ) *
      volterraImpulseFactor b_ker k₁ β τ t) < 1)
    (hle : ∀ t ∈ Set.Icc 0 b,
      u t ≤ (∫ σ in 0..t, b_ker t σ * u σ) +
        (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) +
        (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς) +
        ∑ j : Fin n with τ j < t, β j t * u (τ j)) :
    ∀ t ∈ Set.Icc 0 b, u t = 0 := by
  have hres := mixed_impulsive_gronwall_Icc (a := fun _ ↦ 0) hb hτ_mono hτ_mem
    hu_pc hu_nonneg (fun _ _ ↦ le_rfl) monotoneOn_const hb_cont hb_nonneg hb_mono
    hk₁_cont hk₁_nonneg hk₁_mono hk₂_cont hk₂_nonneg hk₂_mono hβ_nonneg hβ_mono hθ
    (fun t ht ↦ by simpa only [zero_add] using hle t ht)
  intro t ht
  have hle0 := hres t ht
  simp only [zero_mul, intervalIntegral.integral_zero, zero_div, mul_zero, add_zero] at hle0
  exact le_antisymm hle0 (hu_nonneg t ht)

end MixedGronwall

end Papers.arxiv_1908_09545

end

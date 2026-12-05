module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, "On the Nonlinear Impulsive
Volterra-Fredholm Integrodifferential Equations", arXiv:1908.09545 (staged 2019-08-26 source),
https://arxiv.org/abs/1908.09545. Original paper copyright (c) 2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, formalized, and repaired where noted in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1908_09545.PicardAndImpulsiveCont

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Volterra–Impulse Factor, Fredholm Kernel Supremum, and Counterexamples to Unguarded Theorem 5.1

Definitions and sharpness counterexamples for Section 5 of Pallavi U. Shikhare, Kishor D. Kucche,
and J. Vanterler da C. Sousa, *On the Nonlinear Impulsive Volterra–Fredholm Integrodifferential
Equations* (`main.tex`, lines 399–457, ):

1. **Volterra–impulsive factor and Fredholm kernel supremum**:
   `volterraImpulseFactor` (`_def`, `_zero`, `_const`, `_pos`, `_nonneg`, `_monotoneOn`,
   `_integrableOn_Icc`) and `fredholmKernelSup` (`_def`, `_const`, `_nonneg`, `apply_le_*`,
   `le_*`, `continuousOn_*`).
2. **Counterexamples to the unguarded mixed inequality**:
   `not_mixed_impulsive_gronwall_large_kernel` and `not_mixed_impulsive_gronwall_small_kernel`.

## Main declarations

- `Papers.arxiv_1908_09545.volterraImpulseFactor`, `volterraImpulseFactor_def`,
  `volterraImpulseFactor_zero`, `volterraImpulseFactor_const`, `volterraImpulseFactor_pos`,
  `volterraImpulseFactor_nonneg`, `volterraImpulseFactor_monotoneOn`,
  `volterraImpulseFactor_integrableOn_Icc`
- `Papers.arxiv_1908_09545.fredholmKernelSup`, `fredholmKernelSup_def`,
  `fredholmKernelSup_const`, `fredholmKernelSup_nonneg`, `apply_le_fredholmKernelSup`,
  `le_fredholmKernelSup`, `continuousOn_fredholmKernelSup`
- `Papers.arxiv_1908_09545.not_mixed_impulsive_gronwall_large_kernel`
- `Papers.arxiv_1908_09545.not_mixed_impulsive_gronwall_small_kernel`

## Source correspondence

-  (Section 5, auxiliary growth factor and counterexamples disproving the unguarded
  mixed inequality `\eqref{v2}`): `volterraImpulseFactor`, `fredholmKernelSup`,
  `not_mixed_impulsive_gronwall_large_kernel`, and `not_mixed_impulsive_gronwall_small_kernel`.

## Formalization Notes

In `main.tex` (Section 5, , lines 399–457):
- At line 434, the proof bounds
  `\int_0^\tau \int_0^b k_2(\tau, \sigma, \varsigma) \mathscr{V}(\varsigma) d\varsigma d\sigma`
  by `\int_0^\tau \int_0^b k_2(\tau, \sigma, \varsigma) \mathscr{V}(\sigma) d\varsigma d\sigma`.
  Because `\mathscr{V}` is nondecreasing and `\varsigma` ranges over `[0, b]`,
  `\mathscr{V}(\varsigma) \le \mathscr{V}(\sigma)` fails whenever `\varsigma > \sigma`.
- `not_mixed_impulsive_gronwall_large_kernel` (`k₂ ≡ 2`, `u t = 1 + 10 * t`) and
  `not_mixed_impulsive_gronwall_small_kernel` (`k₂ ≡ 1 / 2`, `u t = 1 + (2 / 3) * t`, attaining
  exact equality in `\eqref{v1}` with `\int_0^1 \int_0^1 k₂ = 1 / 2 < 1`) satisfy all stated
  hypotheses on `[0, 1]` yet violate `\eqref{v2}` at `t = 1`.
-/

public section

namespace Papers.arxiv_1908_09545

open Filter MeasureTheory Set
open scoped NNReal Topology

/-! ### 1. Volterra–impulsive factor and Fredholm kernel supremum -/

section Auxiliary

/-- The Volterra–impulsive growth factor
`(∏_{τ_j < t} (1 + β_j(t))) * exp (∫_0^t b(t, σ) dσ + ∫_0^t ∫_0^σ k₁(t, σ, ς) dς dσ)`. -/
@[expose] noncomputable def volterraImpulseFactor {n : ℕ} (b_ker : ℝ → ℝ → ℝ) (k₁ : ℝ → ℝ → ℝ → ℝ)
    (β : Fin n → ℝ → ℝ) (τ : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∏ j : Fin n with τ j < t, (1 + β j t)) *
    Real.exp ((∫ σ in 0..t, b_ker t σ) + ∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς)

/-- Definitional unfolding of `volterraImpulseFactor`. -/
theorem volterraImpulseFactor_def {n : ℕ} (b_ker : ℝ → ℝ → ℝ) (k₁ : ℝ → ℝ → ℝ → ℝ)
    (β : Fin n → ℝ → ℝ) (τ : Fin n → ℝ) (t : ℝ) :
    volterraImpulseFactor b_ker k₁ β τ t =
      (∏ j : Fin n with τ j < t, (1 + β j t)) *
        Real.exp ((∫ σ in 0..t, b_ker t σ) + ∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς) :=
  rfl

/-- At `t = 0`, `volterraImpulseFactor` equals `1` when all impulse times are positive. -/
theorem volterraImpulseFactor_zero {n : ℕ} (b_ker : ℝ → ℝ → ℝ) (k₁ : ℝ → ℝ → ℝ → ℝ)
    (β : Fin n → ℝ → ℝ) {τ : Fin n → ℝ} (hτ : ∀ j : Fin n, 0 < τ j) :
    volterraImpulseFactor b_ker k₁ β τ 0 = 1 := by
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ τ j < 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ not_lt.mpr (hτ j).le
  simp [volterraImpulseFactor_def, hfilt]

/-- Evaluation of `volterraImpulseFactor` on constant kernels and time-independent impulse
weights. -/
theorem volterraImpulseFactor_const {n : ℕ} (c₁ c₂ : ℝ) (d : Fin n → ℝ) (τ : Fin n → ℝ)
    (t : ℝ) :
    volterraImpulseFactor (fun _ _ ↦ c₁) (fun _ _ _ ↦ c₂) (fun j _ ↦ d j) τ t =
      (∏ j : Fin n with τ j < t, (1 + d j)) * Real.exp (t * c₁ + (t ^ 2 / 2) * c₂) := by
  rw [volterraImpulseFactor_def]
  congr 2
  have h1 : (∫ _ in (0 : ℝ)..t, c₁) = t * c₁ := by simp
  have h2 : (∫ σ in (0 : ℝ)..t, ∫ _ in (0 : ℝ)..σ, c₂) = (t ^ 2 / 2) * c₂ := by
    simp_rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [h1, h2]

/-- Positivity of `volterraImpulseFactor` when impulse weights are nonnegative. -/
theorem volterraImpulseFactor_pos {n : ℕ} {b_ker : ℝ → ℝ → ℝ} {k₁ : ℝ → ℝ → ℝ → ℝ}
    {β : Fin n → ℝ → ℝ} {τ : Fin n → ℝ} {t : ℝ} (hβ : ∀ j : Fin n, 0 ≤ β j t) :
    0 < volterraImpulseFactor b_ker k₁ β τ t := by
  rw [volterraImpulseFactor_def]
  exact mul_pos (Finset.prod_pos fun j _ ↦ by linarith [hβ j]) (Real.exp_pos _)

/-- Nonnegativity of `volterraImpulseFactor` when impulse weights are nonnegative. -/
theorem volterraImpulseFactor_nonneg {n : ℕ} {b_ker : ℝ → ℝ → ℝ} {k₁ : ℝ → ℝ → ℝ → ℝ}
    {β : Fin n → ℝ → ℝ} {τ : Fin n → ℝ} {t : ℝ} (hβ : ∀ j : Fin n, 0 ≤ β j t) :
    0 ≤ volterraImpulseFactor b_ker k₁ β τ t :=
  (volterraImpulseFactor_pos hβ).le

private lemma continuousOn_intervalIntegrable_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) : IntervalIntegrable f volume a b :=
  (Set.uIcc_of_le hab ▸ hf).intervalIntegrable

private lemma continuousOn_intervalIntegral_kernel_volterra (K : ℝ → ℝ → ℝ) {b : ℝ}
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b)) :
    ContinuousOn (fun σ ↦ ∫ ς in 0..σ, K σ ς) (Set.Icc 0 b) := by
  rw [Metric.continuousOn_iff]
  intro σ₀ hσ₀ ε hε
  have hb : 0 ≤ b := hσ₀.1.trans hσ₀.2
  have hcomp : IsCompact (Set.Icc 0 b ×ˢ Set.Icc 0 b) := isCompact_Icc.prod isCompact_Icc
  have hK_unif := hcomp.uniformContinuousOn_of_continuous hK
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hK
  let M : ℝ := max M₀ 0
  let denom₁ : ℝ := b + 1
  obtain ⟨δ₁, hδ₁, hK_δ⟩ := Metric.uniformContinuousOn_iff.mp hK_unif (ε / (2 * denom₁))
    (by positivity)
  let δ₂ : ℝ := ε / (2 * (M + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun σ hσ hdist ↦ ?_⟩
  have hint_fn : ∀ r ∈ Set.Icc 0 b, IntervalIntegrable (fun ς ↦ K r ς) volume 0 b :=
    fun r hr ↦ continuousOn_intervalIntegrable_Icc hb
      (hK.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id) fun ς hς ↦ ⟨hr, hς⟩)
  have hsub_0_σ : Set.uIcc 0 σ ⊆ Set.uIcc 0 b := by
    rw [Set.uIcc_of_le hσ.1, Set.uIcc_of_le hb]; exact Set.Icc_subset_Icc_right hσ.2
  have hsub_0_σ₀ : Set.uIcc 0 σ₀ ⊆ Set.uIcc 0 b := by
    rw [Set.uIcc_of_le hσ₀.1, Set.uIcc_of_le hb]; exact Set.Icc_subset_Icc_right hσ₀.2
  have hsub_σ₀_σ : Set.uIcc σ₀ σ ⊆ Set.uIcc 0 b :=
    Set.uIcc_subset_uIcc (Set.uIcc_of_le hb ▸ hσ₀) (Set.uIcc_of_le hb ▸ hσ)
  have hi_σ := (hint_fn σ hσ).mono_set hsub_0_σ
  have hi_σ₀_0 := (hint_fn σ₀ hσ₀).mono_set hsub_0_σ
  have hi_σ₀ := (hint_fn σ₀ hσ₀).mono_set hsub_0_σ₀
  have hi_σ₀_σ := (hint_fn σ₀ hσ₀).mono_set hsub_σ₀_σ
  have hsplit : (∫ ς in 0..σ, K σ ς) - ∫ ς in 0..σ₀, K σ₀ ς =
      (∫ ς in 0..σ, (K σ ς - K σ₀ ς)) + ∫ ς in σ₀..σ, K σ₀ ς := by
    have h1 : (∫ ς in 0..σ, (K σ ς - K σ₀ ς)) =
        (∫ ς in 0..σ, K σ ς) - ∫ ς in 0..σ, K σ₀ ς :=
      intervalIntegral.integral_sub hi_σ hi_σ₀_0
    have h2 : (∫ ς in 0..σ, K σ₀ ς) - ∫ ς in 0..σ₀, K σ₀ ς = ∫ ς in σ₀..σ, K σ₀ ς := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_σ₀ hi_σ₀_σ]; ring
    linarith
  rw [Real.dist_eq, hsplit]
  have hterm1 : |∫ ς in 0..σ, (K σ ς - K σ₀ ς)| < ε / 2 := by
    have hbd1 : ∀ ς ∈ Set.uIoc 0 σ, ‖K σ ς - K σ₀ ς‖ ≤ ε / (2 * denom₁) := by
      intro ς hς
      have hς_mem : ς ∈ Set.Icc 0 b :=
        (Set.uIcc_of_le hb ▸ hsub_0_σ) (Set.uIoc_subset_uIcc hς)
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      refine (hK_δ (σ, ς) ⟨hσ, hς_mem⟩ (σ₀, ς) ⟨hσ₀, hς_mem⟩ ?_).le
      rw [Prod.dist_eq, dist_self]
      exact max_lt (lt_of_lt_of_le hdist (min_le_left _ _)) hδ₁
    have hle1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd1
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hσ.1] at hle1
    have hcalc : (ε / (2 * denom₁)) * σ ≤ (ε / (2 * denom₁)) * b :=
      mul_le_mul_of_nonneg_left hσ.2 (by positivity)
    have hlt1 : (ε / (2 * denom₁)) * b < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]
      have hlt_d : b < denom₁ := by dsimp [denom₁]; linarith
      nlinarith
    exact hle1.trans_lt (hcalc.trans_lt hlt1)
  have hterm2 : |∫ ς in σ₀..σ, K σ₀ ς| < ε / 2 := by
    have hbd2 : ∀ ς ∈ Set.uIoc σ₀ σ, ‖K σ₀ ς‖ ≤ M := by
      intro ς hς
      have hς_mem : ς ∈ Set.Icc 0 b :=
        (Set.uIcc_of_le hb ▸ hsub_σ₀_σ) (Set.uIoc_subset_uIcc hς)
      exact (hM₀ (σ₀, ς) ⟨hσ₀, hς_mem⟩).trans (le_max_left _ _)
    have hle2 := intervalIntegral.norm_integral_le_of_norm_le_const hbd2
    rw [Real.norm_eq_abs] at hle2
    have hdist_lt : |σ - σ₀| < δ₂ := by
      rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
    have hlt2 : M * |σ - σ₀| < ε / 2 := by
      calc M * |σ - σ₀| ≤ (M + 1) * |σ - σ₀| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (M + 1) * δ₂ := mul_lt_mul_of_pos_left hdist_lt (by positivity)
        _ = ε / 2 := by
            have hM : 0 ≤ M := le_max_right _ _
            dsimp [δ₂]; field_simp
    exact hle2.trans_lt hlt2
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Monotonicity of `volterraImpulseFactor` on `[0, b]` under standard nonnegativity, continuity,
and first-argument monotonicity assumptions. -/
theorem volterraImpulseFactor_monotoneOn {n : ℕ} {b : ℝ} {b_ker : ℝ → ℝ → ℝ}
    {k₁ : ℝ → ℝ → ℝ → ℝ} {β : Fin n → ℝ → ℝ} {τ : Fin n → ℝ}
    (hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hb_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, 0 ≤ b_ker t σ)
    (hb_mono : ∀ σ ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc 0 b))
    (hk₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hk₁_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₁ t σ ς)
    (hk₁_mono : ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b,
      MonotoneOn (fun t ↦ k₁ t σ ς) (Set.Icc 0 b))
    (hβ_nonneg : ∀ j : Fin n, ∀ t ∈ Set.Icc 0 b, 0 ≤ β j t)
    (hβ_mono : ∀ j : Fin n, MonotoneOn (β j) (Set.Icc 0 b)) :
    MonotoneOn (volterraImpulseFactor b_ker k₁ β τ) (Set.Icc 0 b) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rw [volterraImpulseFactor_def, volterraImpulseFactor_def]
  have hprod_le : (∏ j : Fin n with τ j < t₁, (1 + β j t₁)) ≤
      ∏ j : Fin n with τ j < t₂, (1 + β j t₂) := by
    have hsub : (Finset.univ.filter fun j : Fin n ↦ τ j < t₁) ⊆
        Finset.univ.filter fun j : Fin n ↦ τ j < t₂ := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans_le ht₁₂
    exact Finset.prod_mono_of_subset_of_one_le₀ hsub
      (fun j _ ↦ by linarith [hβ_nonneg j t₁ ht₁])
      (fun j _ ↦ by linarith [hβ_mono j ht₁ ht₂ ht₁₂])
      (fun j _ _ ↦ by linarith [hβ_nonneg j t₂ ht₂])
  have hb_slice : ∀ t ∈ Set.Icc 0 b, ContinuousOn (b_ker t) (Set.Icc 0 b) := fun t ht ↦
    hb_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id) fun σ hσ ↦ ⟨ht, hσ⟩
  have hb_int_le : (∫ σ in 0..t₁, b_ker t₁ σ) ≤ ∫ σ in 0..t₂, b_ker t₂ σ := by
    have hi1 : IntervalIntegrable (b_ker t₁) volume 0 t₁ :=
      continuousOn_intervalIntegrable_Icc ht₁.1
        ((hb_slice t₁ ht₁).mono (Set.Icc_subset_Icc_right ht₁.2))
    have hi2_1 : IntervalIntegrable (b_ker t₂) volume 0 t₁ :=
      continuousOn_intervalIntegrable_Icc ht₁.1
        ((hb_slice t₂ ht₂).mono (Set.Icc_subset_Icc_right ht₁.2))
    have hi2_2 : IntervalIntegrable (b_ker t₂) volume 0 t₂ :=
      continuousOn_intervalIntegrable_Icc ht₂.1
        ((hb_slice t₂ ht₂).mono (Set.Icc_subset_Icc_right ht₂.2))
    have h1 := intervalIntegral.integral_mono_on ht₁.1 hi1 hi2_1 fun σ hσ ↦
      hb_mono σ (Set.Icc_subset_Icc_right ht₁.2 hσ) ht₁ ht₂ ht₁₂
    have h2 := intervalIntegral.integral_mono_interval le_rfl ht₁.1 ht₁₂ (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      exact hb_nonneg t₂ ht₂ σ ⟨hσ.1.le, hσ.2.trans ht₂.2⟩) hi2_2
    exact h1.trans h2
  have hk_slice : ∀ t ∈ Set.Icc 0 b,
      ContinuousOn (fun p : ℝ × ℝ ↦ k₁ t p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b) := fun t ht ↦
    hk₁_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
      fun p hp ↦ ⟨ht, hp.1, hp.2⟩
  have hk_inner_cont : ∀ t ∈ Set.Icc 0 b,
      ContinuousOn (fun σ ↦ ∫ ς in 0..σ, k₁ t σ ς) (Set.Icc 0 b) := fun t ht ↦
    continuousOn_intervalIntegral_kernel_volterra (k₁ t) (hk_slice t ht)
  have hk_int_le : (∫ σ in 0..t₁, ∫ ς in 0..σ, k₁ t₁ σ ς) ≤
      ∫ σ in 0..t₂, ∫ ς in 0..σ, k₁ t₂ σ ς := by
    have hi1 : IntervalIntegrable (fun σ ↦ ∫ ς in 0..σ, k₁ t₁ σ ς) volume 0 t₁ :=
      continuousOn_intervalIntegrable_Icc ht₁.1
        ((hk_inner_cont t₁ ht₁).mono (Set.Icc_subset_Icc_right ht₁.2))
    have hi2_1 : IntervalIntegrable (fun σ ↦ ∫ ς in 0..σ, k₁ t₂ σ ς) volume 0 t₁ :=
      continuousOn_intervalIntegrable_Icc ht₁.1
        ((hk_inner_cont t₂ ht₂).mono (Set.Icc_subset_Icc_right ht₁.2))
    have hi2_2 : IntervalIntegrable (fun σ ↦ ∫ ς in 0..σ, k₁ t₂ σ ς) volume 0 t₂ :=
      continuousOn_intervalIntegrable_Icc ht₂.1
        ((hk_inner_cont t₂ ht₂).mono (Set.Icc_subset_Icc_right ht₂.2))
    have h1 : (∫ σ in 0..t₁, ∫ ς in 0..σ, k₁ t₁ σ ς) ≤
        ∫ σ in 0..t₁, ∫ ς in 0..σ, k₁ t₂ σ ς := by
      refine intervalIntegral.integral_mono_on ht₁.1 hi1 hi2_1 fun σ hσ ↦ ?_
      have hσ_mem : σ ∈ Set.Icc 0 b := Set.Icc_subset_Icc_right ht₁.2 hσ
      have hc1 : IntervalIntegrable (fun ς ↦ k₁ t₁ σ ς) volume 0 σ :=
        continuousOn_intervalIntegrable_Icc hσ.1
          ((hk_slice t₁ ht₁).comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
            fun ς hς ↦ ⟨hσ_mem, Set.Icc_subset_Icc_right hσ_mem.2 hς⟩)
      have hc2 : IntervalIntegrable (fun ς ↦ k₁ t₂ σ ς) volume 0 σ :=
        continuousOn_intervalIntegrable_Icc hσ.1
          ((hk_slice t₂ ht₂).comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
            fun ς hς ↦ ⟨hσ_mem, Set.Icc_subset_Icc_right hσ_mem.2 hς⟩)
      refine intervalIntegral.integral_mono_on hσ.1 hc1 hc2 fun ς hς ↦ ?_
      exact hk₁_mono σ hσ_mem ς (Set.Icc_subset_Icc_right hσ_mem.2 hς) ht₁ ht₂ ht₁₂
    have h2 := intervalIntegral.integral_mono_interval le_rfl ht₁.1 ht₁₂ (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      have hσ_mem : σ ∈ Set.Icc 0 b := ⟨hσ.1.le, hσ.2.trans ht₂.2⟩
      exact intervalIntegral.integral_nonneg hσ_mem.1 fun ς hς ↦
        hk₁_nonneg t₂ ht₂ σ hσ_mem ς (Set.Icc_subset_Icc_right hσ_mem.2 hς)) hi2_2
    exact h1.trans h2
  have hexp_le : Real.exp ((∫ σ in 0..t₁, b_ker t₁ σ) + ∫ σ in 0..t₁, ∫ ς in 0..σ, k₁ t₁ σ ς) ≤
      Real.exp ((∫ σ in 0..t₂, b_ker t₂ σ) + ∫ σ in 0..t₂, ∫ ς in 0..σ, k₁ t₂ σ ς) :=
    Real.exp_le_exp.mpr (add_le_add hb_int_le hk_int_le)
  exact mul_le_mul hprod_le hexp_le (Real.exp_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ by linarith [hβ_nonneg j t₂ ht₂])

/-- Integrability of `volterraImpulseFactor` on `[0, b]` via monotonicity. -/
theorem volterraImpulseFactor_integrableOn_Icc {n : ℕ} {b : ℝ} {b_ker : ℝ → ℝ → ℝ}
    {k₁ : ℝ → ℝ → ℝ → ℝ} {β : Fin n → ℝ → ℝ} {τ : Fin n → ℝ}
    (hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hb_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, 0 ≤ b_ker t σ)
    (hb_mono : ∀ σ ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc 0 b))
    (hk₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hk₁_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₁ t σ ς)
    (hk₁_mono : ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b,
      MonotoneOn (fun t ↦ k₁ t σ ς) (Set.Icc 0 b))
    (hβ_nonneg : ∀ j : Fin n, ∀ t ∈ Set.Icc 0 b, 0 ≤ β j t)
    (hβ_mono : ∀ j : Fin n, MonotoneOn (β j) (Set.Icc 0 b)) :
    IntegrableOn (volterraImpulseFactor b_ker k₁ β τ) (Set.Icc 0 b) :=
  (volterraImpulseFactor_monotoneOn hb_cont hb_nonneg hb_mono hk₁_cont hk₁_nonneg hk₁_mono
    hβ_nonneg hβ_mono).integrableOn_isCompact isCompact_Icc

/-- Pointwise supremum in the Fredholm integration variable `ς ∈ [0, b]` of the terminal-time
slice `ς ↦ k₂ b σ ς`. -/
@[expose] noncomputable def fredholmKernelSup (k₂ : ℝ → ℝ → ℝ → ℝ) (b σ : ℝ) : ℝ :=
  sSup ((fun ς ↦ k₂ b σ ς) '' Set.Icc 0 b)

/-- Definitional unfolding of `fredholmKernelSup`. -/
theorem fredholmKernelSup_def (k₂ : ℝ → ℝ → ℝ → ℝ) (b σ : ℝ) :
    fredholmKernelSup k₂ b σ = sSup ((fun ς ↦ k₂ b σ ς) '' Set.Icc 0 b) :=
  rfl

/-- Evaluation of `fredholmKernelSup` on a constant Fredholm kernel when `0 ≤ b`. -/
@[simp]
theorem fredholmKernelSup_const {b : ℝ} (hb : 0 ≤ b) (c σ : ℝ) :
    fredholmKernelSup (fun _ _ _ ↦ c) b σ = c := by
  rw [fredholmKernelSup_def]
  have himg : ((fun _ : ℝ ↦ c) '' Set.Icc 0 b) = {c} :=
    Set.Nonempty.image_const (show (Set.Icc 0 b).Nonempty from ⟨0, le_rfl, hb⟩) c
  rw [himg, csSup_singleton]

/-- Nonnegativity of `fredholmKernelSup` when the terminal slice `k₂ b σ` is nonnegative on
`[0, b]`. -/
theorem fredholmKernelSup_nonneg {k₂ : ℝ → ℝ → ℝ → ℝ} {b σ : ℝ}
    (hk_nonneg : ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₂ b σ ς) :
    0 ≤ fredholmKernelSup k₂ b σ := by
  rw [fredholmKernelSup_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨ς, hς, rfl⟩
  exact hk_nonneg ς hς

/-- Upper bound on the terminal-time slice `k₂ b σ ς` by `fredholmKernelSup k₂ b σ`. -/
theorem apply_le_fredholmKernelSup {k₂ : ℝ → ℝ → ℝ → ℝ} {b σ : ℝ}
    (hk_cont : ContinuousOn (k₂ b σ) (Set.Icc 0 b)) {ς : ℝ} (hς : ς ∈ Set.Icc 0 b) :
    k₂ b σ ς ≤ fredholmKernelSup k₂ b σ := by
  rw [fredholmKernelSup_def]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hk_cont).bddAbove ⟨ς, hς, rfl⟩

/-- Upper bound on `k₂ t σ ς` for all `t, ς ∈ [0, b]` by `fredholmKernelSup k₂ b σ` when `k₂` is
monotone in `t` and continuous at `t = b`. -/
theorem le_fredholmKernelSup {k₂ : ℝ → ℝ → ℝ → ℝ} {b σ : ℝ}
    (hk_cont : ContinuousOn (k₂ b σ) (Set.Icc 0 b))
    (hk_mono : ∀ ς ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ k₂ t σ ς) (Set.Icc 0 b))
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) {ς : ℝ} (hς : ς ∈ Set.Icc 0 b) :
    k₂ t σ ς ≤ fredholmKernelSup k₂ b σ :=
  (hk_mono ς hς ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2).trans
    (apply_le_fredholmKernelSup hk_cont hς)

/-- Continuity of `σ ↦ fredholmKernelSup k₂ b σ` on `[0, b]` when `k₂` is jointly continuous on
`[0, b]^3`. -/
theorem continuousOn_fredholmKernelSup {k₂ : ℝ → ℝ → ℝ → ℝ} {b : ℝ}
    (hk_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b)) :
    ContinuousOn (fredholmKernelSup k₂ b) (Set.Icc 0 b) := by
  by_cases hb : 0 ≤ b
  · have hslice : ContinuousOn (fun p : ℝ × ℝ ↦ k₂ b p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b) :=
      hk_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
        fun p hp ↦ ⟨⟨hb, le_rfl⟩, hp.1, hp.2⟩
    have hcomp : IsCompact (Set.Icc 0 b ×ˢ Set.Icc 0 b) := isCompact_Icc.prod isCompact_Icc
    have hunif := hcomp.uniformContinuousOn_of_continuous hslice
    rw [Metric.continuousOn_iff]
    intro σ₀ hσ₀ ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun σ hσ hdist ↦ ?_⟩
    have hne : ∀ s : ℝ, ((fun ς ↦ k₂ b s ς) '' Set.Icc 0 b).Nonempty := fun s ↦
      ⟨k₂ b s 0, 0, ⟨le_rfl, hb⟩, rfl⟩
    have hbdd : ∀ s ∈ Set.Icc 0 b, BddAbove ((fun ς ↦ k₂ b s ς) '' Set.Icc 0 b) := fun s hs ↦
      (isCompact_Icc.image_of_continuousOn
        (hslice.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
          fun ς hς ↦ ⟨hs, hς⟩)).bddAbove
    have hstep : ∀ s₁ ∈ Set.Icc 0 b, ∀ s₂ ∈ Set.Icc 0 b, dist s₁ s₂ < δ →
        fredholmKernelSup k₂ b s₁ ≤ fredholmKernelSup k₂ b s₂ + ε / 2 := by
      intro s₁ hs₁ s₂ hs₂ hs_dist
      rw [fredholmKernelSup_def, fredholmKernelSup_def]
      refine csSup_le (hne s₁) ?_
      rintro _ ⟨ς, hς, rfl⟩
      have hd : dist (k₂ b s₁ ς) (k₂ b s₂ ς) < ε / 2 := by
        refine hδ_bound (s₁, ς) ⟨hs₁, hς⟩ (s₂, ς) ⟨hs₂, hς⟩ ?_
        rw [Prod.dist_eq, dist_self]
        exact max_lt hs_dist hδ
      rw [Real.dist_eq, abs_lt] at hd
      have hle_sup : k₂ b s₂ ς ≤ sSup ((fun ς ↦ k₂ b s₂ ς) '' Set.Icc 0 b) :=
        le_csSup (hbdd s₂ hs₂) ⟨ς, hς, rfl⟩
      linarith
    have h1 := hstep σ hσ σ₀ hσ₀ hdist
    have h2 := hstep σ₀ hσ₀ σ hσ (by rw [dist_comm]; exact hdist)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hemp : Set.Icc 0 b = ∅ := Set.Icc_eq_empty (not_le.mp hb).not_ge
    rw [hemp]
    exact continuousOn_empty _

end Auxiliary

/-! ### 2. Counterexamples to the unguarded mixed inequality -/

section Counterexamples

private lemma affine_mixed_witness {m c : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) (hle : m ≤ c * (1 + m / 2)) :
    let n : ℕ := 1
    let b : ℝ := 1
    let τ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let u : ℝ → ℝ := fun t ↦ 1 + m * t
    let a : ℝ → ℝ := fun _ ↦ 1
    let b_ker : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let k₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let k₂ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ c
    let β : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    (0 < b) ∧ StrictMono τ ∧ (∀ j : Fin n, 0 < τ j ∧ τ j < b) ∧
      ContinuousOn u (Set.Icc 0 b) ∧ IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) u ∧
      (∀ t ∈ Set.Icc 0 b, 0 ≤ u t) ∧ MonotoneOn u (Set.Icc 0 b) ∧
      ContinuousOn a (Set.Icc 0 b) ∧ (∀ t ∈ Set.Icc 0 b, 0 ≤ a t) ∧
      MonotoneOn a (Set.Icc 0 b) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b) ∧
      (∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, 0 ≤ b_ker t σ) ∧
      (∀ σ ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc 0 b)) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₁ p.1 p.2.1 p.2.2)
        (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b) ∧
      (∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₁ t σ ς) ∧
      (∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ k₁ t σ ς) (Set.Icc 0 b)) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₂ p.1 p.2.1 p.2.2)
        (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b) ∧
      (∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₂ t σ ς) ∧
      (∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ k₂ t σ ς) (Set.Icc 0 b)) ∧
      (∀ j : Fin n, ContinuousOn (β j) (Set.Icc 0 b)) ∧
      (∀ j : Fin n, ∀ t ∈ Set.Icc 0 b, 0 ≤ β j t) ∧
      (∀ j : Fin n, MonotoneOn (β j) (Set.Icc 0 b)) ∧
      (∀ t ∈ Set.Icc 0 b,
        a t + (∫ σ in 0..t, b_ker t σ * u σ) +
          (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) +
          (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς) +
          ∑ j : Fin n with τ j < t, β j t * u (τ j) = 1 + c * (1 + m / 2) * t) ∧
      (∀ t ∈ Set.Icc 0 b,
        u t ≤ a t + (∫ σ in 0..t, b_ker t σ * u σ) +
          (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) +
          (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς) +
          ∑ j : Fin n with τ j < t, β j t * u (τ j)) ∧
      a 1 * (∏ j : Fin n with τ j < 1, (1 + β j 1)) *
        Real.exp ((∫ σ in 0..1, b_ker 1 σ) + (∫ σ in 0..1, ∫ ς in 0..σ, k₁ 1 σ ς) +
          (∫ σ in 0..1, ∫ ς in 0..1, k₂ 1 σ ς)) = Real.exp c := by
  intro n b τ u a b_ker k₁ k₂ β
  have hu_cont : ContinuousOn u (Set.Icc 0 b) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hrhs_eq : ∀ t ∈ Set.Icc 0 b,
      a t + (∫ σ in 0..t, b_ker t σ * u σ) +
        (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) +
        (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς) +
        ∑ j : Fin n with τ j < t, β j t * u (τ j) = 1 + c * (1 + m / 2) * t := by
    intro t _
    have hb0 : (∫ σ in 0..t, b_ker t σ * u σ) = 0 := by simp [b_ker]
    have hk10 : (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) = 0 := by simp [k₁]
    have hsum0 : (∑ j : Fin n with τ j < t, β j t * u (τ j)) = 0 := by simp [β]
    have hinner : (∫ ς in (0 : ℝ)..1, c * (1 + m * ς)) = c * (1 + m / 2) := by
      rw [intervalIntegral.integral_const_mul]
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
      have h2 : IntervalIntegrable (fun ς : ℝ ↦ m * ς) volume 0 1 :=
        (continuous_const.mul continuous_id).continuousOn.intervalIntegrable
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_id]
      ring
    have houter : (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς) = c * (1 + m / 2) * t := by
      dsimp [b, k₂, u]
      simp_rw [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    rw [hb0, hk10, hsum0, houter]
    dsimp [a]
    ring
  refine ⟨by norm_num, fun i j hij ↦ absurd hij (by omega), fun j ↦ by norm_num [τ, b],
    hu_cont, IsImpulsiveContOn.of_continuousOn hu_cont, fun t ht ↦ by dsimp [u]; nlinarith [ht.1],
    fun t₁ _ t₂ _ h₁₂ ↦ by dsimp [u]; nlinarith, continuousOn_const, fun _ _ ↦ zero_le_one,
    monotoneOn_const, continuousOn_const, fun _ _ _ _ ↦ le_rfl, fun _ _ ↦ monotoneOn_const,
    continuousOn_const, fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ monotoneOn_const,
    continuousOn_const, fun _ _ _ _ _ _ ↦ hc, fun _ _ _ _ ↦ monotoneOn_const,
    fun _ ↦ continuousOn_const, fun _ _ _ ↦ le_rfl, fun _ ↦ monotoneOn_const,
    hrhs_eq, ?_, ?_⟩
  · intro t ht
    rw [hrhs_eq t ht]
    dsimp [u]
    nlinarith [ht.1]
  · dsimp [a, β, b_ker, k₁, k₂]
    simp [intervalIntegral.integral_const, smul_eq_mul]

/-- **Counterexample (large Fredholm kernel `k₂ ≡ 2`) to the unguarded mixed inequality.**
All stated continuity, nonnegativity, monotonicity, and impulse-jump hypotheses hold on `[0, 1]`
with `a ≡ 1`, `b_ker ≡ 0`, `k₁ ≡ 0`, `k₂ ≡ 2`, `τ 0 = 1 / 2`, `β 0 ≡ 0`, and `u t = 1 + 10 * t`,
yet `u 1 = 11 > Real.exp 2`. -/
theorem not_mixed_impulsive_gronwall_large_kernel :
    ∃ (n : ℕ) (b : ℝ) (τ : Fin n → ℝ) (u a : ℝ → ℝ)
      (b_ker : ℝ → ℝ → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ → ℝ) (β : Fin n → ℝ → ℝ),
      0 < n ∧ 0 < b ∧ StrictMono τ ∧ (∀ j : Fin n, 0 < τ j ∧ τ j < b) ∧
      ContinuousOn u (Set.Icc 0 b) ∧ IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) u ∧
      (∀ t ∈ Set.Icc 0 b, 0 ≤ u t) ∧ MonotoneOn u (Set.Icc 0 b) ∧
      ContinuousOn a (Set.Icc 0 b) ∧ (∀ t ∈ Set.Icc 0 b, 0 ≤ a t) ∧
      MonotoneOn a (Set.Icc 0 b) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b) ∧
      (∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, 0 ≤ b_ker t σ) ∧
      (∀ σ ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc 0 b)) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₁ p.1 p.2.1 p.2.2)
        (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b) ∧
      (∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₁ t σ ς) ∧
      (∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ k₁ t σ ς) (Set.Icc 0 b)) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₂ p.1 p.2.1 p.2.2)
        (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b) ∧
      (∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₂ t σ ς) ∧
      (∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ k₂ t σ ς) (Set.Icc 0 b)) ∧
      (∀ j : Fin n, ContinuousOn (β j) (Set.Icc 0 b)) ∧
      (∀ j : Fin n, ∀ t ∈ Set.Icc 0 b, 0 ≤ β j t) ∧
      (∀ j : Fin n, MonotoneOn (β j) (Set.Icc 0 b)) ∧
      (∀ t ∈ Set.Icc 0 b,
        u t ≤ a t + (∫ σ in 0..t, b_ker t σ * u σ) +
          (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) +
          (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς) +
          ∑ j : Fin n with τ j < t, β j t * u (τ j)) ∧
      ∃ t ∈ Set.Icc 0 b,
        ¬ (u t ≤ a t * (∏ j : Fin n with τ j < t, (1 + β j t)) *
          Real.exp ((∫ σ in 0..t, b_ker t σ) + (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς) +
            (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς))) := by
  have hw := affine_mixed_witness (m := 10) (c := 2) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hw
  rcases hw with ⟨hb, hτ_m, hτ_mem, hu_c, hu_pc, hu_nn, hu_mo, ha_c, ha_nn, ha_mo,
    hb_c, hb_nn, hb_mo, hk1_c, hk1_nn, hk1_mo, hk2_c, hk2_nn, hk2_mo, hβ_c, hβ_nn, hβ_mo,
    _, hle, hbound⟩
  refine ⟨1, 1, fun _ ↦ 1 / 2, fun t ↦ 1 + 10 * t, fun _ ↦ 1, fun _ _ ↦ 0,
    fun _ _ _ ↦ 0, fun _ _ _ ↦ 2, fun _ _ ↦ 0, one_pos,
    hb, hτ_m, hτ_mem, hu_c, hu_pc, hu_nn, hu_mo, ha_c, ha_nn, ha_mo,
    hb_c, hb_nn, hb_mo, hk1_c, hk1_nn, hk1_mo, hk2_c, hk2_nn, hk2_mo,
    hβ_c, hβ_nn, hβ_mo, hle, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [hbound]
  have hexp2 : Real.exp (2 : ℝ) < 11 := by
    have h1 : Real.exp (1 : ℝ) < 2.7182818286 := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (1 : ℝ) := Real.exp_pos 1
    have hsq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  linarith

/-- **Counterexample (small Fredholm kernel `k₂ ≡ 1 / 2`) to the unguarded mixed inequality.**
All stated continuity, nonnegativity, monotonicity, and impulse-jump hypotheses hold on `[0, 1]`
with `a ≡ 1`, `b_ker ≡ 0`, `k₁ ≡ 0`, `k₂ ≡ 1 / 2` (even with total integral
`∫₀¹ ∫₀¹ k₂ = 1 / 2 < 1` and contraction smallness parameter `< 1`), and `u t = 1 + (2 / 3) * t`
attains exact equality in the mixed integral inequality on `[0, 1]`, yet
`u 1 = 5 / 3 > Real.exp (1 / 2)`. -/
theorem not_mixed_impulsive_gronwall_small_kernel :
    ∃ (n : ℕ) (b : ℝ) (τ : Fin n → ℝ) (u a : ℝ → ℝ)
      (b_ker : ℝ → ℝ → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ → ℝ) (β : Fin n → ℝ → ℝ),
      0 < n ∧ 0 < b ∧ StrictMono τ ∧ (∀ j : Fin n, 0 < τ j ∧ τ j < b) ∧
      ContinuousOn u (Set.Icc 0 b) ∧ IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) u ∧
      (∀ t ∈ Set.Icc 0 b, 0 ≤ u t) ∧ MonotoneOn u (Set.Icc 0 b) ∧
      ContinuousOn a (Set.Icc 0 b) ∧ (∀ t ∈ Set.Icc 0 b, 0 ≤ a t) ∧
      MonotoneOn a (Set.Icc 0 b) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b) ∧
      (∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, 0 ≤ b_ker t σ) ∧
      (∀ σ ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc 0 b)) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₁ p.1 p.2.1 p.2.2)
        (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b) ∧
      (∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₁ t σ ς) ∧
      (∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ k₁ t σ ς) (Set.Icc 0 b)) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k₂ p.1 p.2.1 p.2.2)
        (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b) ∧
      (∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k₂ t σ ς) ∧
      (∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ k₂ t σ ς) (Set.Icc 0 b)) ∧
      (∀ j : Fin n, ContinuousOn (β j) (Set.Icc 0 b)) ∧
      (∀ j : Fin n, ∀ t ∈ Set.Icc 0 b, 0 ≤ β j t) ∧
      (∀ j : Fin n, MonotoneOn (β j) (Set.Icc 0 b)) ∧
      (∫ σ in 0..b, ∫ ς in 0..b, k₂ b σ ς) < 1 ∧
      (∫ t in 0..b, (∫ σ in 0..t, fredholmKernelSup k₂ b σ) *
        volterraImpulseFactor b_ker k₁ β τ t) < 1 ∧
      (∀ t ∈ Set.Icc 0 b,
        u t = a t + (∫ σ in 0..t, b_ker t σ * u σ) +
          (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) +
          (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς) +
          ∑ j : Fin n with τ j < t, β j t * u (τ j)) ∧
      (∀ t ∈ Set.Icc 0 b,
        u t ≤ a t + (∫ σ in 0..t, b_ker t σ * u σ) +
          (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς * u ς) +
          (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς * u ς) +
          ∑ j : Fin n with τ j < t, β j t * u (τ j)) ∧
      ∃ t ∈ Set.Icc 0 b,
        ¬ (u t ≤ a t * (∏ j : Fin n with τ j < t, (1 + β j t)) *
          Real.exp ((∫ σ in 0..t, b_ker t σ) + (∫ σ in 0..t, ∫ ς in 0..σ, k₁ t σ ς) +
            (∫ σ in 0..t, ∫ ς in 0..b, k₂ t σ ς))) := by
  have hw := affine_mixed_witness (m := 2 / 3) (c := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hw
  rcases hw with ⟨hb, hτ_m, hτ_mem, hu_c, hu_pc, hu_nn, hu_mo, ha_c, ha_nn, ha_mo,
    hb_c, hb_nn, hb_mo, hk1_c, hk1_nn, hk1_mo, hk2_c, hk2_nn, hk2_mo, hβ_c, hβ_nn, hβ_mo,
    hrhs_eq, hle, hbound⟩
  refine ⟨1, 1, fun _ ↦ 1 / 2, fun t ↦ 1 + (2 / 3) * t, fun _ ↦ 1, fun _ _ ↦ 0,
    fun _ _ _ ↦ 0, fun _ _ _ ↦ 1 / 2, fun _ _ ↦ 0, one_pos,
    hb, hτ_m, hτ_mem, hu_c, hu_pc, hu_nn, hu_mo, ha_c, ha_nn, ha_mo,
    hb_c, hb_nn, hb_mo, hk1_c, hk1_nn, hk1_mo, hk2_c, hk2_nn, hk2_mo,
    hβ_c, hβ_nn, hβ_mo, ?_, ?_, ?_, hle, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · norm_num
  · have hK : ∀ σ : ℝ, fredholmKernelSup (fun _ _ _ ↦ (1 / 2 : ℝ)) 1 σ = 1 / 2 := fun σ ↦
      fredholmKernelSup_const zero_le_one (1 / 2) σ
    have hE : ∀ t : ℝ,
        volterraImpulseFactor (fun _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ 0)
          (fun (_ : Fin 1) _ ↦ 0) (fun _ ↦ 1 / 2) t = 1 := fun t ↦ by
      rw [volterraImpulseFactor_const (c₁ := 0) (c₂ := 0) (d := fun _ ↦ 0)]
      simp
    simp_rw [hK, hE, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num
  · intro t ht
    rw [hrhs_eq t ht]
    ring
  · rw [hbound]
    have hexp_half : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
      have h1 : Real.exp (1 : ℝ) < 2.7182818286 := Real.exp_one_lt_d9
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos (1 / 2)
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith
    linarith

end Counterexamples

end Papers.arxiv_1908_09545

end

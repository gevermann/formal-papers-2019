module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, "On the Nonlinear Impulsive
Volterra-Fredholm Integrodifferential Equations", arXiv:1908.09545 (staged 2019-08-26 source),
https://arxiv.org/abs/1908.09545. Original paper copyright (c) 2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, formalized, and repaired where noted in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1908_09545.ImpulsiveGronwall

/-!
# Bainov–Hristova Volterra Impulsive Grönwall Inequalities

Formalization of Theorem 2.3 from Section 2 of Pallavi U. Shikhare, Kishor D.
Kucche, and J. Vanterler da C. Sousa, *On the Nonlinear Impulsive Volterra–Fredholm
Integrodifferential Equations* (`main.tex`, lines 164–177):

- `impulsive_volterra_gronwall_Icc`: finite-interval Bainov–Hristova Volterra impulsive Grönwall
  inequality on `[0, b]`.
- `impulsive_volterra_gronwall_Ici`: half-line Bainov–Hristova Volterra impulsive Grönwall
  inequality on `[τ₀, ∞)`.

## Main declarations

- `Papers.arxiv_1908_09545.impulsive_volterra_gronwall_Icc`
- `Papers.arxiv_1908_09545.impulsive_volterra_gronwall_Ici`

## Source correspondence

-  (Section 2, Theorem 2.3): `impulsive_volterra_gronwall_Ici` and finite-interval
  `impulsive_volterra_gronwall_Icc`.

## Formalization Notes

In `main.tex` (Section 2, , lines 164–177):
- As in Lemma 2.2,  omits nonnegativity `0 \le \tilde{\beta}_k` and
  strict monotonicity / divergence to `+\infty` of `(\tau_k)`; both are included explicitly in
  `impulsive_volterra_gronwall_Ici` and `impulsive_volterra_gronwall_Icc`.
- Neither theorem requires piecewise continuity of `a`, as monotonicity of `a` already suffices.
-/

public section

namespace Papers.arxiv_1908_09545

open Filter MeasureTheory Set
open scoped NNReal Topology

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

private lemma impulsive_cutoff_iff {τ : ℕ → ℝ} (hτ_mono : StrictMono τ) {t : ℝ}
    (hex : ∃ k : ℕ, t ≤ τ k) (k : ℕ) : τ k < t ↔ k < Nat.find hex := by
  constructor
  · intro hk; by_contra hnot; push Not at hnot
    exact not_lt_of_ge ((Nat.find_spec hex).trans (hτ_mono.monotone hnot)) hk
  · intro hk; exact lt_of_not_ge (Nat.find_min hex hk)

private lemma impulsive_finsum_eq_fin_sum {τ : ℕ → ℝ} {m : ℕ} {t : ℝ}
    (hk_iff : ∀ k : ℕ, τ k < t ↔ k < m) {s : ℝ} (hs : s ≤ t) (f : ℕ → ℝ) :
    (∑ᶠ k ∈ {k : ℕ | τ k < s}, f k) =
      ∑ j : Fin m with τ j.val < s, f j.val := by
  classical
  let S_fin : Finset ℕ := (Finset.range m).filter (fun k ↦ τ k < s)
  have hset : {k : ℕ | τ k < s} = (S_fin : Set ℕ) := by
    ext k; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, S_fin]
    exact ⟨fun hks ↦ ⟨(hk_iff k).mp (hks.trans_le hs), hks⟩, fun ⟨_, hks⟩ ↦ hks⟩
  rw [hset, finsum_mem_coe_finset]
  have hfilt : S_fin =
      (Finset.univ.filter fun j : Fin m ↦ τ j.val < s).map Fin.valEmbedding := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ,
      true_and, Fin.valEmbedding_apply, S_fin]
    exact ⟨fun ⟨hkm, hks⟩ ↦ ⟨⟨k, hkm⟩, hks, rfl⟩, fun ⟨j, hjs, hjk⟩ ↦ hjk ▸ ⟨j.isLt, hjs⟩⟩
  rw [hfilt, Finset.sum_map]; rfl

private lemma impulsive_finprod_eq_fin_prod {τ : ℕ → ℝ} {m : ℕ} {t : ℝ}
    (hk_iff : ∀ k : ℕ, τ k < t ↔ k < m) (f : ℕ → ℝ) :
    (∏ᶠ k ∈ {k : ℕ | τ k < t}, f k) =
      ∏ j : Fin m with τ j.val < t, f j.val := by
  classical
  let S_fin : Finset ℕ := (Finset.range m).filter (fun k ↦ τ k < t)
  have hset : {k : ℕ | τ k < t} = (S_fin : Set ℕ) := by
    ext k; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, S_fin]
    exact ⟨fun hkt ↦ ⟨(hk_iff k).mp hkt, hkt⟩, fun ⟨_, hkt⟩ ↦ hkt⟩
  rw [hset, finprod_mem_coe_finset]
  have hfilt : S_fin =
      (Finset.univ.filter fun j : Fin m ↦ τ j.val < t).map Fin.valEmbedding := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ,
      true_and, Fin.valEmbedding_apply, S_fin]
    exact ⟨fun ⟨hkm, hkt⟩ ↦ ⟨⟨k, hkm⟩, hkt, rfl⟩, fun ⟨j, hjt, hjk⟩ ↦ hjk ▸ ⟨j.isLt, hjt⟩⟩
  rw [hfilt, Finset.prod_map]; rfl

private lemma continuousOn_intervalIntegral_kernel_mul
    (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ) {a b : ℝ}
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b))
    (hu_int : IntegrableOn u (Set.Icc a b))
    (hu_bd : ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ‖u t‖ ≤ C) :
    ContinuousOn (fun σ ↦ ∫ ς in a..σ, K σ ς * u ς) (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro σ₀ hσ₀ ε hε
  have hab : a ≤ b := hσ₀.1.trans hσ₀.2
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hK_unif := hcomp.uniformContinuousOn_of_continuous hK
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hK
  obtain ⟨C₀, hC₀⟩ := hu_bd
  let M : ℝ := max M₀ 0
  let C : ℝ := max C₀ 0
  let denom₁ : ℝ := (b - a) * C + 1
  obtain ⟨δ₁, hδ₁, hK_δ⟩ := Metric.uniformContinuousOn_iff.mp hK_unif (ε / (2 * denom₁))
    (by positivity)
  let δ₂ : ℝ := ε / (2 * (M * C + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun σ hσ hdist ↦ ?_⟩
  have hint_fn : ∀ r ∈ Set.Icc a b, IntervalIntegrable (fun ς ↦ K r ς * u ς) volume a b :=
    fun r hr ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_of_continuousOn
        (hK.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id) fun ς hς ↦ ⟨hr, hς⟩)
        hu_int)
  have hsub_a_σ : Set.uIcc a σ ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hσ.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hσ.2
  have hsub_a_σ₀ : Set.uIcc a σ₀ ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hσ₀.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hσ₀.2
  have hsub_σ₀_σ : Set.uIcc σ₀ σ ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc (Set.uIcc_of_le hab ▸ hσ₀) (Set.uIcc_of_le hab ▸ hσ)
  have hi_σ := (hint_fn σ hσ).mono_set hsub_a_σ
  have hi_σ₀_a := (hint_fn σ₀ hσ₀).mono_set hsub_a_σ
  have hi_σ₀ := (hint_fn σ₀ hσ₀).mono_set hsub_a_σ₀
  have hi_σ₀_σ := (hint_fn σ₀ hσ₀).mono_set hsub_σ₀_σ
  have hsplit : (∫ ς in a..σ, K σ ς * u ς) - ∫ ς in a..σ₀, K σ₀ ς * u ς =
      (∫ ς in a..σ, (K σ ς - K σ₀ ς) * u ς) + ∫ ς in σ₀..σ, K σ₀ ς * u ς := by
    have h1 : (∫ ς in a..σ, (K σ ς - K σ₀ ς) * u ς) =
        (∫ ς in a..σ, K σ ς * u ς) - ∫ ς in a..σ, K σ₀ ς * u ς := by
      simp_rw [sub_mul]; exact intervalIntegral.integral_sub hi_σ hi_σ₀_a
    have h2 : (∫ ς in a..σ, K σ₀ ς * u ς) - ∫ ς in a..σ₀, K σ₀ ς * u ς =
        ∫ ς in σ₀..σ, K σ₀ ς * u ς := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_σ₀ hi_σ₀_σ]; ring
    linarith
  rw [Real.dist_eq, hsplit]
  have hterm1 : |∫ ς in a..σ, (K σ ς - K σ₀ ς) * u ς| < ε / 2 := by
    have hbd1 : ∀ ς ∈ Set.uIoc a σ, ‖(K σ ς - K σ₀ ς) * u ς‖ ≤ (ε / (2 * denom₁)) * C := by
      intro ς hς
      have hς_mem : ς ∈ Set.Icc a b :=
        (Set.uIcc_of_le hab ▸ hsub_a_σ) (Set.uIoc_subset_uIcc hς)
      have hK_lt : ‖K σ ς - K σ₀ ς‖ < ε / (2 * denom₁) := by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        refine hK_δ (σ, ς) ⟨hσ, hς_mem⟩ (σ₀, ς) ⟨hσ₀, hς_mem⟩ ?_
        rw [Prod.dist_eq, dist_self]
        exact max_lt (lt_of_lt_of_le hdist (min_le_left _ _)) hδ₁
      rw [norm_mul]
      exact mul_le_mul hK_lt.le ((hC₀ ς hς_mem).trans (le_max_left _ _)) (norm_nonneg _)
        (by positivity)
    have hle1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hσ.1)] at hle1
    have hcalc : (ε / (2 * denom₁)) * C * (σ - a) ≤ (ε / (2 * denom₁)) * (C * (b - a)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hσ.2 a) (le_max_right _ _)) (by positivity)
    have hlt1 : (ε / (2 * denom₁)) * (C * (b - a)) < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]
      have hlt_d : C * (b - a) < denom₁ := by dsimp [denom₁]; linarith
      nlinarith
    exact hle1.trans_lt (hcalc.trans_lt hlt1)
  have hterm2 : |∫ ς in σ₀..σ, K σ₀ ς * u ς| < ε / 2 := by
    have hbd2 : ∀ ς ∈ Set.uIoc σ₀ σ, ‖K σ₀ ς * u ς‖ ≤ M * C := by
      intro ς hς
      have hς_mem : ς ∈ Set.Icc a b :=
        (Set.uIcc_of_le hab ▸ hsub_σ₀_σ) (Set.uIoc_subset_uIcc hς)
      rw [norm_mul]
      exact mul_le_mul ((hM₀ (σ₀, ς) ⟨hσ₀, hς_mem⟩).trans (le_max_left _ _))
        ((hC₀ ς hς_mem).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    have hle2 := intervalIntegral.norm_integral_le_of_norm_le_const hbd2
    rw [Real.norm_eq_abs] at hle2
    have hdist_lt : |σ - σ₀| < δ₂ := by
      rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
    have hlt2 : M * C * |σ - σ₀| < ε / 2 := by
      calc M * C * |σ - σ₀| ≤ (M * C + 1) * |σ - σ₀| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (M * C + 1) * δ₂ := mul_lt_mul_of_pos_left hdist_lt (by positivity)
        _ = ε / 2 := by
            have hMC : 0 ≤ M * C := mul_nonneg (le_max_right _ _) (le_max_right _ _)
            dsimp [δ₂]; field_simp
    exact hle2.trans_lt hlt2
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma volterra_majorant_monotoneOn {n : ℕ} {a b : ℝ} {τ : Fin n → ℝ}
    {u a₀ : ℝ → ℝ} {b_ker : ℝ → ℝ → ℝ} {k_ker : ℝ → ℝ → ℝ → ℝ} {β : Fin n → ℝ → ℝ}
    (hτ_mem : ∀ j : Fin n, a < τ j ∧ τ j < b)
    (hu_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ u t) (ha_mono : MonotoneOn a₀ (Set.Icc a b))
    (hb_int : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
      IntervalIntegrable (fun σ ↦ b_ker t σ * u σ) volume a s)
    (hb_nonneg : ∀ t ∈ Set.Icc a b, ∀ σ ∈ Set.Icc a b, 0 ≤ b_ker t σ)
    (hb_mono : ∀ σ ∈ Set.Icc a b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc a b))
    (hk_inner_int : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
      IntervalIntegrable (fun σ ↦ ∫ ς in a..σ, k_ker t σ ς * u ς) volume a s)
    (hk_varsigma_int : ∀ t ∈ Set.Icc a b, ∀ σ ∈ Set.Icc a b,
      IntervalIntegrable (fun ς ↦ k_ker t σ ς * u ς) volume a σ)
    (hk_nonneg : ∀ t ∈ Set.Icc a b, ∀ σ ∈ Set.Icc a b, ∀ ς ∈ Set.Icc a b, 0 ≤ k_ker t σ ς)
    (hk_mono : ∀ σ ∈ Set.Icc a b, ∀ ς ∈ Set.Icc a b,
      MonotoneOn (fun t ↦ k_ker t σ ς) (Set.Icc a b))
    (hβ_nonneg : ∀ j : Fin n, ∀ t ∈ Set.Icc a b, 0 ≤ β j t)
    (hβ_mono : ∀ j : Fin n, MonotoneOn (β j) (Set.Icc a b)) :
    MonotoneOn (fun t ↦ a₀ t + (∫ σ in a..t, b_ker t σ * u σ) +
      (∫ σ in a..t, ∫ ς in a..σ, k_ker t σ ς * u ς) +
      ∑ j : Fin n with τ j < t, β j t * u (τ j)) (Set.Icc a b) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have hb_le : (∫ σ in a..t₁, b_ker t₁ σ * u σ) ≤ ∫ σ in a..t₂, b_ker t₂ σ * u σ := by
    have h1 := intervalIntegral.integral_mono_on ht₁.1 (hb_int t₁ ht₁ t₁ ht₁)
      (hb_int t₂ ht₂ t₁ ht₁) fun σ hσ ↦ mul_le_mul_of_nonneg_right
        (hb_mono σ (Set.Icc_subset_Icc_right ht₁.2 hσ) ht₁ ht₂ ht₁₂)
        (hu_nonneg σ (Set.Icc_subset_Icc_right ht₁.2 hσ))
    have h2 := intervalIntegral.integral_mono_interval le_rfl ht₁.1 ht₁₂ (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      have hσ_mem : σ ∈ Set.Icc a b := ⟨hσ.1.le, hσ.2.trans ht₂.2⟩
      exact mul_nonneg (hb_nonneg t₂ ht₂ σ hσ_mem) (hu_nonneg σ hσ_mem)) (hb_int t₂ ht₂ t₂ ht₂)
    exact h1.trans h2
  have hk_le : (∫ σ in a..t₁, ∫ ς in a..σ, k_ker t₁ σ ς * u ς) ≤
      ∫ σ in a..t₂, ∫ ς in a..σ, k_ker t₂ σ ς * u ς := by
    have h1 : (∫ σ in a..t₁, ∫ ς in a..σ, k_ker t₁ σ ς * u ς) ≤
        ∫ σ in a..t₁, ∫ ς in a..σ, k_ker t₂ σ ς * u ς := by
      refine intervalIntegral.integral_mono_on ht₁.1 (hk_inner_int t₁ ht₁ t₁ ht₁)
        (hk_inner_int t₂ ht₂ t₁ ht₁) fun σ hσ ↦ ?_
      have hσ_mem : σ ∈ Set.Icc a b := Set.Icc_subset_Icc_right ht₁.2 hσ
      refine intervalIntegral.integral_mono_on hσ.1 (hk_varsigma_int t₁ ht₁ σ hσ_mem)
        (hk_varsigma_int t₂ ht₂ σ hσ_mem) fun ς hς ↦ ?_
      have hς_mem : ς ∈ Set.Icc a b := Set.Icc_subset_Icc_right hσ_mem.2 hς
      exact mul_le_mul_of_nonneg_right (hk_mono σ hσ_mem ς hς_mem ht₁ ht₂ ht₁₂)
        (hu_nonneg ς hς_mem)
    have h2 := intervalIntegral.integral_mono_interval le_rfl ht₁.1 ht₁₂ (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      have hσ_mem : σ ∈ Set.Icc a b := ⟨hσ.1.le, hσ.2.trans ht₂.2⟩
      refine intervalIntegral.integral_nonneg hσ_mem.1 fun ς hς ↦ ?_
      have hς_mem : ς ∈ Set.Icc a b := Set.Icc_subset_Icc_right hσ_mem.2 hς
      exact mul_nonneg (hk_nonneg t₂ ht₂ σ hσ_mem ς hς_mem) (hu_nonneg ς hς_mem))
      (hk_inner_int t₂ ht₂ t₂ ht₂)
    exact h1.trans h2
  have hsum_le : (∑ j : Fin n with τ j < t₁, β j t₁ * u (τ j)) ≤
      ∑ j : Fin n with τ j < t₂, β j t₂ * u (τ j) := by
    have hmono_terms : (∑ j : Fin n with τ j < t₁, β j t₁ * u (τ j)) ≤
        ∑ j : Fin n with τ j < t₁, β j t₂ * u (τ j) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hβ_mono j ht₁ ht₂ ht₁₂)
        (hu_nonneg (τ j) ⟨(hτ_mem j).1.le, (hτ_mem j).2.le⟩)
    refine hmono_terms.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.trans_le ht₁₂)
      (fun j _ _ ↦ mul_nonneg (hβ_nonneg j t₂ ht₂)
        (hu_nonneg (τ j) ⟨(hτ_mem j).1.le, (hτ_mem j).2.le⟩)))
  exact add_le_add (add_le_add (add_le_add (ha_mono ht₁ ht₂ ht₁₂) hb_le) hk_le) hsum_le

private lemma impulsive_volterra_gronwall_Icc_aux {n : ℕ} {a b : ℝ} {τ : Fin n → ℝ}
    {u a₀ : ℝ → ℝ} {b_ker : ℝ → ℝ → ℝ} {k_ker : ℝ → ℝ → ℝ → ℝ} {β : Fin n → ℝ → ℝ}
    (hτ_mono : StrictMono τ) (hτ_mem : ∀ j : Fin n, a < τ j ∧ τ j < b)
    (hu_int : IntegrableOn u (Set.Icc a b))
    (hu_bd : ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ‖u t‖ ≤ C)
    (hu_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ u t)
    (ha_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ a₀ t) (ha_mono : MonotoneOn a₀ (Set.Icc a b))
    (hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b))
    (hb_nonneg : ∀ t ∈ Set.Icc a b, ∀ σ ∈ Set.Icc a b, 0 ≤ b_ker t σ)
    (hb_mono : ∀ σ ∈ Set.Icc a b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc a b))
    (hk_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k_ker p.1 p.2.1 p.2.2)
      (Set.Icc a b ×ˢ Set.Icc a b ×ˢ Set.Icc a b))
    (hk_nonneg : ∀ t ∈ Set.Icc a b, ∀ σ ∈ Set.Icc a b, ∀ ς ∈ Set.Icc a b, 0 ≤ k_ker t σ ς)
    (hk_mono : ∀ σ ∈ Set.Icc a b, ∀ ς ∈ Set.Icc a b,
      MonotoneOn (fun t ↦ k_ker t σ ς) (Set.Icc a b))
    (hβ_nonneg : ∀ j : Fin n, ∀ t ∈ Set.Icc a b, 0 ≤ β j t)
    (hβ_mono : ∀ j : Fin n, MonotoneOn (β j) (Set.Icc a b))
    (hle : ∀ t ∈ Set.Icc a b,
      u t ≤ a₀ t + (∫ σ in a..t, b_ker t σ * u σ) +
        (∫ σ in a..t, ∫ ς in a..σ, k_ker t σ ς * u ς) +
        ∑ j : Fin n with τ j < t, β j t * u (τ j)) :
    ∀ t ∈ Set.Icc a b,
      u t ≤ a₀ t * (∏ j : Fin n with τ j < t, (1 + β j t)) *
        Real.exp ((∫ σ in a..t, b_ker t σ) +
          ∫ σ in a..t, ∫ ς in a..σ, k_ker t σ ς) := by
  let V : ℝ → ℝ := fun t ↦
    a₀ t + (∫ σ in a..t, b_ker t σ * u σ) +
      (∫ σ in a..t, ∫ ς in a..σ, k_ker t σ ς * u ς) +
      ∑ j : Fin n with τ j < t, β j t * u (τ j)
  have hk_slice_cont : ∀ t ∈ Set.Icc a b,
      ContinuousOn (fun p : ℝ × ℝ ↦ k_ker t p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b) :=
    fun t ht ↦ hk_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
      fun p hp ↦ ⟨ht, hp.1, hp.2⟩
  have hb_int : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
      IntervalIntegrable (fun σ ↦ b_ker t σ * u σ) volume a s := fun t ht s hs ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (integrableOn_mul_of_continuousOn
        ((hb_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
          fun σ hσ ↦ ⟨ht, hσ⟩).mono (Set.Icc_subset_Icc_right hs.2))
        (hu_int.mono_set (Set.Icc_subset_Icc_right hs.2)))
  have hk_inner_cont : ∀ t ∈ Set.Icc a b,
      ContinuousOn (fun σ ↦ ∫ ς in a..σ, k_ker t σ ς * u ς) (Set.Icc a b) := fun t ht ↦
    continuousOn_intervalIntegral_kernel_mul (k_ker t) u (hk_slice_cont t ht) hu_int hu_bd
  have hk_inner_int : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
      IntervalIntegrable (fun σ ↦ ∫ ς in a..σ, k_ker t σ ς * u ς) volume a s :=
    fun t ht s hs ↦ continuousOn_intervalIntegrable_Icc hs.1
      ((hk_inner_cont t ht).mono (Set.Icc_subset_Icc_right hs.2))
  have hk_varsigma_int : ∀ t ∈ Set.Icc a b, ∀ σ ∈ Set.Icc a b,
      IntervalIntegrable (fun ς ↦ k_ker t σ ς * u ς) volume a σ := fun t ht σ hσ ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
      (integrableOn_mul_of_continuousOn
        ((hk_slice_cont t ht).comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
          fun ς hς ↦ ⟨hσ, Set.Icc_subset_Icc_right hσ.2 hς⟩)
        (hu_int.mono_set (Set.Icc_subset_Icc_right hσ.2)))
  have hV_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ V t := by
    intro t ht
    have h1 : 0 ≤ ∫ σ in a..t, b_ker t σ * u σ :=
      intervalIntegral.integral_nonneg ht.1 fun σ hσ ↦
        mul_nonneg (hb_nonneg t ht σ (Set.Icc_subset_Icc_right ht.2 hσ))
          (hu_nonneg σ (Set.Icc_subset_Icc_right ht.2 hσ))
    have h2 : 0 ≤ ∫ σ in a..t, ∫ ς in a..σ, k_ker t σ ς * u ς :=
      intervalIntegral.integral_nonneg ht.1 fun σ hσ ↦
        intervalIntegral.integral_nonneg hσ.1 fun ς hς ↦
          mul_nonneg (hk_nonneg t ht σ (Set.Icc_subset_Icc_right ht.2 hσ) ς
            (Set.Icc_subset_Icc_right (Set.Icc_subset_Icc_right ht.2 hσ).2 hς))
            (hu_nonneg ς (Set.Icc_subset_Icc_right (Set.Icc_subset_Icc_right ht.2 hσ).2 hς))
    have h3 : 0 ≤ ∑ j : Fin n with τ j < t, β j t * u (τ j) := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hβ_nonneg j t ht) (hu_nonneg (τ j) ⟨(hτ_mem j).1.le, (hτ_mem j).2.le⟩)
    exact add_nonneg (add_nonneg (add_nonneg (ha_nonneg t ht) h1) h2) h3
  have hV_mono : MonotoneOn V (Set.Icc a b) := volterra_majorant_monotoneOn hτ_mem hu_nonneg
    ha_mono hb_int hb_nonneg hb_mono hk_inner_int hk_varsigma_int hk_nonneg hk_mono hβ_nonneg
    hβ_mono
  have hV_int : IntegrableOn V (Set.Icc a b) := hV_mono.integrableOn_isCompact isCompact_Icc
  let g : ℝ → ℝ → ℝ := fun t σ ↦ b_ker t σ + ∫ ς in a..σ, k_ker t σ ς
  have hk_1_cont : ∀ t ∈ Set.Icc a b,
      ContinuousOn (fun σ ↦ ∫ ς in a..σ, k_ker t σ ς) (Set.Icc a b) := fun t ht ↦ by
    simpa only [mul_one] using continuousOn_intervalIntegral_kernel_mul (k_ker t) (fun _ ↦ 1)
      (hk_slice_cont t ht) (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      ⟨1, fun _ _ ↦ by norm_num⟩
  have hg_cont : ∀ t ∈ Set.Icc a b, ContinuousOn (g t) (Set.Icc a b) := fun t ht ↦
    (hb_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
      fun σ hσ ↦ ⟨ht, hσ⟩).add (hk_1_cont t ht)
  have hg_nonneg : ∀ t ∈ Set.Icc a b, ∀ σ ∈ Set.Icc a b, 0 ≤ g t σ := fun t ht σ hσ ↦
    add_nonneg (hb_nonneg t ht σ hσ) (intervalIntegral.integral_nonneg hσ.1 fun ς hς ↦
      hk_nonneg t ht σ hσ ς (Set.Icc_subset_Icc_right hσ.2 hς))
  have hg_mono : ∀ σ ∈ Set.Icc a b, MonotoneOn (fun t ↦ g t σ) (Set.Icc a b) := by
    intro σ hσ t₁ ht₁ t₂ ht₂ ht₁₂
    refine add_le_add (hb_mono σ hσ ht₁ ht₂ ht₁₂) ?_
    have hc1 := (hk_slice_cont t₁ ht₁).comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
      fun ς hς ↦ ⟨hσ, Set.Icc_subset_Icc_right hσ.2 hς⟩
    have hc2 := (hk_slice_cont t₂ ht₂).comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
      fun ς hς ↦ ⟨hσ, Set.Icc_subset_Icc_right hσ.2 hς⟩
    exact intervalIntegral.integral_mono_on hσ.1 (continuousOn_intervalIntegrable_Icc hσ.1 hc1)
      (continuousOn_intervalIntegrable_Icc hσ.1 hc2) fun ς hς ↦
        hk_mono σ hσ ς (Set.Icc_subset_Icc_right hσ.2 hς) ht₁ ht₂ ht₁₂
  have hV_le : ∀ t ∈ Set.Icc a b,
      V t ≤ a₀ t + (∫ σ in a..t, g t σ * V σ) + ∑ j : Fin n with τ j < t, β j t * V (τ j) := by
    intro t ht
    have hsub_t : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    have hb_V_int : IntervalIntegrable (fun σ ↦ b_ker t σ * V σ) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (integrableOn_mul_of_continuousOn
        ((hb_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
          fun σ hσ ↦ ⟨ht, hσ⟩).mono hsub_t) (hV_int.mono_set hsub_t))
    have hk_V_int : IntervalIntegrable (fun σ ↦ (∫ ς in a..σ, k_ker t σ ς) * V σ) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (integrableOn_mul_of_continuousOn
        ((hk_1_cont t ht).mono hsub_t) (hV_int.mono_set hsub_t))
    have hb_step : (∫ σ in a..t, b_ker t σ * u σ) ≤ ∫ σ in a..t, b_ker t σ * V σ :=
      intervalIntegral.integral_mono_on ht.1 (hb_int t ht t ht) hb_V_int fun σ hσ ↦
        mul_le_mul_of_nonneg_left (hle σ (hsub_t hσ)) (hb_nonneg t ht σ (hsub_t hσ))
    have hk_step : (∫ σ in a..t, ∫ ς in a..σ, k_ker t σ ς * u ς) ≤
        ∫ σ in a..t, (∫ ς in a..σ, k_ker t σ ς) * V σ := by
      refine intervalIntegral.integral_mono_on ht.1 (hk_inner_int t ht t ht) hk_V_int fun σ hσ ↦ ?_
      have hσ_mem : σ ∈ Set.Icc a b := hsub_t hσ
      rw [← intervalIntegral.integral_mul_const]
      have hc := (hk_slice_cont t ht).comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
        fun ς hς ↦ ⟨hσ_mem, Set.Icc_subset_Icc_right hσ_mem.2 hς⟩
      have hV_σ_int : IntervalIntegrable (fun ς ↦ k_ker t σ ς * V σ) volume a σ :=
        continuousOn_intervalIntegrable_Icc hσ.1 (hc.mul continuousOn_const)
      refine intervalIntegral.integral_mono_on hσ.1 (hk_varsigma_int t ht σ hσ_mem) hV_σ_int
        fun ς hς ↦ mul_le_mul_of_nonneg_left
          ((hle ς (Set.Icc_subset_Icc_right hσ_mem.2 hς)).trans
            (hV_mono (Set.Icc_subset_Icc_right hσ_mem.2 hς) hσ_mem hς.2))
          (hk_nonneg t ht σ hσ_mem ς (Set.Icc_subset_Icc_right hσ_mem.2 hς))
    have hsum_step : (∑ j : Fin n with τ j < t, β j t * u (τ j)) ≤
        ∑ j : Fin n with τ j < t, β j t * V (τ j) :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hle (τ j) ⟨(hτ_mem j).1.le, (hτ_mem j).2.le⟩) (hβ_nonneg j t ht)
    have hadd_int : (∫ σ in a..t, g t σ * V σ) =
        (∫ σ in a..t, b_ker t σ * V σ) + ∫ σ in a..t, (∫ ς in a..σ, k_ker t σ ς) * V σ := by
      simp_rw [g, add_mul]; exact intervalIntegral.integral_add hb_V_int hk_V_int
    dsimp [V]; rw [hadd_int]; linarith
  have hV_res := impulsive_gronwall_Icc_of_integrableOn hτ_mono hτ_mem hV_int hV_nonneg
    ha_nonneg ha_mono hg_cont hg_nonneg hg_mono hβ_nonneg hβ_mono hV_le
  intro t ht
  have hexp_eq : (∫ σ in a..t, g t σ) =
      (∫ σ in a..t, b_ker t σ) + ∫ σ in a..t, ∫ ς in a..σ, k_ker t σ ς :=
    intervalIntegral.integral_add
      (continuousOn_intervalIntegrable_Icc ht.1 ((hb_cont.comp (ContinuousOn.prodMk
        continuousOn_const continuousOn_id) fun σ hσ ↦ ⟨ht, hσ⟩).mono
        (Set.Icc_subset_Icc_right ht.2)))
      (continuousOn_intervalIntegrable_Icc ht.1 ((hk_1_cont t ht).mono
        (Set.Icc_subset_Icc_right ht.2)))
  exact (hle t ht).trans (by simpa only [hexp_eq] using hV_res t ht)

/-- **Finite-interval Bainov–Hristova Volterra impulsive Grönwall inequality on `[0, b]`.** -/
theorem impulsive_volterra_gronwall_Icc {n : ℕ} {b : ℝ} {τ : Fin n → ℝ}
    {u a : ℝ → ℝ} {b_ker : ℝ → ℝ → ℝ} {k_ker : ℝ → ℝ → ℝ → ℝ} {β : Fin n → ℝ → ℝ}
    (hτ_mono : StrictMono τ) (hτ_mem : ∀ j : Fin n, 0 < τ j ∧ τ j < b)
    (hu_pc : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) u)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ u t)
    (ha_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ a t) (ha_mono : MonotoneOn a (Set.Icc 0 b))
    (hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hb_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, 0 ≤ b_ker t σ)
    (hb_mono : ∀ σ ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ b_ker t σ) (Set.Icc 0 b))
    (hk_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k_ker p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hk_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b, 0 ≤ k_ker t σ ς)
    (hk_mono : ∀ σ ∈ Set.Icc 0 b, ∀ ς ∈ Set.Icc 0 b,
      MonotoneOn (fun t ↦ k_ker t σ ς) (Set.Icc 0 b))
    (hβ_nonneg : ∀ j : Fin n, ∀ t ∈ Set.Icc 0 b, 0 ≤ β j t)
    (hβ_mono : ∀ j : Fin n, MonotoneOn (β j) (Set.Icc 0 b))
    (hle : ∀ t ∈ Set.Icc 0 b,
      u t ≤ a t + (∫ σ in 0..t, b_ker t σ * u σ) +
        (∫ σ in 0..t, ∫ ς in 0..σ, k_ker t σ ς * u ς) +
        ∑ j : Fin n with τ j < t, β j t * u (τ j)) :
    ∀ t ∈ Set.Icc 0 b,
      u t ≤ a t * (∏ j : Fin n with τ j < t, (1 + β j t)) *
        Real.exp ((∫ σ in 0..t, b_ker t σ) +
          ∫ σ in 0..t, ∫ ς in 0..σ, k_ker t σ ς) :=
  impulsive_volterra_gronwall_Icc_aux hτ_mono hτ_mem
    (hu_pc.integrableOn_Icc ((Set.countable_range τ).mono Set.inter_subset_left))
    hu_pc.exists_bound_norm_Icc hu_nonneg ha_nonneg ha_mono hb_cont hb_nonneg hb_mono
    hk_cont hk_nonneg hk_mono hβ_nonneg hβ_mono hle

/-- **Half-line Bainov–Hristova Volterra impulsive Grönwall inequality on `[τ₀, ∞)`.**
Requires nonnegativity of `β j` and `StrictMono τ` with `τ j → ∞`. -/
theorem impulsive_volterra_gronwall_Ici {τ₀ : ℝ} {τ : ℕ → ℝ}
    (hτ₀ : τ₀ < τ 0) (hτ_mono : StrictMono τ) (hτ_top : Filter.Tendsto τ Filter.atTop Filter.atTop)
    {u a : ℝ → ℝ} {b_ker : ℝ → ℝ → ℝ} {k_ker : ℝ → ℝ → ℝ → ℝ} {β : ℕ → ℝ → ℝ}
    (hu_pc : IsImpulsiveContOn (Set.Ici τ₀) (Set.range τ) u)
    (hu_nonneg : ∀ t ∈ Set.Ici τ₀, 0 ≤ u t)
    (ha_nonneg : ∀ t ∈ Set.Ici τ₀, 0 ≤ a t) (ha_mono : MonotoneOn a (Set.Ici τ₀))
    (hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ b_ker p.1 p.2) (Set.Ici τ₀ ×ˢ Set.Ici τ₀))
    (hb_nonneg : ∀ t ∈ Set.Ici τ₀, ∀ σ ∈ Set.Ici τ₀, 0 ≤ b_ker t σ)
    (hb_mono : ∀ σ ∈ Set.Ici τ₀, MonotoneOn (fun t ↦ b_ker t σ) (Set.Ici τ₀))
    (hk_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ k_ker p.1 p.2.1 p.2.2)
      (Set.Ici τ₀ ×ˢ Set.Ici τ₀ ×ˢ Set.Ici τ₀))
    (hk_nonneg : ∀ t ∈ Set.Ici τ₀, ∀ σ ∈ Set.Ici τ₀, ∀ ς ∈ Set.Ici τ₀, 0 ≤ k_ker t σ ς)
    (hk_mono : ∀ σ ∈ Set.Ici τ₀, ∀ ς ∈ Set.Ici τ₀,
      MonotoneOn (fun t ↦ k_ker t σ ς) (Set.Ici τ₀))
    (hβ_nonneg : ∀ j : ℕ, ∀ t ∈ Set.Ici τ₀, 0 ≤ β j t)
    (hβ_mono : ∀ j : ℕ, MonotoneOn (β j) (Set.Ici τ₀))
    (hle : ∀ t ∈ Set.Ici τ₀,
      u t ≤ a t + (∫ σ in τ₀..t, b_ker t σ * u σ) +
        (∫ σ in τ₀..t, ∫ ς in τ₀..σ, k_ker t σ ς * u ς) +
        ∑ᶠ j ∈ {j : ℕ | τ j < t}, β j t * u (τ j)) :
    ∀ t ∈ Set.Ici τ₀,
      u t ≤ a t * (∏ᶠ j ∈ {j : ℕ | τ j < t}, (1 + β j t)) *
        Real.exp ((∫ σ in τ₀..t, b_ker t σ) +
          ∫ σ in τ₀..t, ∫ ς in τ₀..σ, k_ker t σ ς) := by
  classical
  intro t ht
  have hex : ∃ j : ℕ, t ≤ τ j := (Filter.tendsto_atTop.mp hτ_top t).exists
  let m : ℕ := Nat.find hex
  have hk_iff : ∀ j : ℕ, τ j < t ↔ j < m := impulsive_cutoff_iff hτ_mono hex
  let τ' : Fin m → ℝ := fun j ↦ τ j.val
  let β' : Fin m → ℝ → ℝ := fun j ↦ β j.val
  have hτ'_mono : StrictMono τ' := hτ_mono.comp Fin.val_strictMono
  have hτ'_mem : ∀ j : Fin m, τ₀ < τ' j ∧ τ' j < t := fun j ↦
    ⟨hτ₀.trans_le (hτ_mono.monotone (Nat.zero_le j.val)), (hk_iff j.val).mpr j.isLt⟩
  have hsub : Set.Icc τ₀ t ⊆ Set.Ici τ₀ := Set.Icc_subset_Ici_self
  have hle_Icc : ∀ s ∈ Set.Icc τ₀ t,
      u s ≤ a s + (∫ σ in τ₀..s, b_ker s σ * u σ) +
        (∫ σ in τ₀..s, ∫ ς in τ₀..σ, k_ker s σ ς * u ς) +
        ∑ j : Fin m with τ' j < s, β' j s * u (τ' j) := by
    intro s hs
    have h := hle s (hsub hs)
    rwa [impulsive_finsum_eq_fin_sum hk_iff hs.2 (fun j ↦ β j s * u (τ j))] at h
  have hu_pc_Icc := hu_pc.mono hsub
  have hres := impulsive_volterra_gronwall_Icc_aux hτ'_mono hτ'_mem
    (hu_pc_Icc.integrableOn_Icc ((Set.countable_range τ).mono Set.inter_subset_left))
    hu_pc_Icc.exists_bound_norm_Icc
    (fun s hs ↦ hu_nonneg s (hsub hs)) (fun s hs ↦ ha_nonneg s (hsub hs)) (ha_mono.mono hsub)
    (hb_cont.mono (Set.prod_mono hsub hsub)) (fun s hs σ hσ ↦ hb_nonneg s (hsub hs) σ (hsub hσ))
    (fun σ hσ ↦ (hb_mono σ (hsub hσ)).mono hsub)
    (hk_cont.mono (Set.prod_mono hsub (Set.prod_mono hsub hsub)))
    (fun s hs σ hσ ς hς ↦ hk_nonneg s (hsub hs) σ (hsub hσ) ς (hsub hς))
    (fun σ hσ ς hς ↦ (hk_mono σ (hsub hσ) ς (hsub hς)).mono hsub)
    (fun j s hs ↦ hβ_nonneg j.val s (hsub hs)) (fun j ↦ (hβ_mono j.val).mono hsub)
    hle_Icc t ⟨ht, le_rfl⟩
  rwa [← impulsive_finprod_eq_fin_prod hk_iff (fun j ↦ 1 + β j t)] at hres

end Papers.arxiv_1908_09545

end

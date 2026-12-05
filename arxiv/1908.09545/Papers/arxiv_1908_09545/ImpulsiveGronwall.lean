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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bainov–Hristova Impulsive Grönwall Inequalities

Formalization and sharpness analysis of Lemma 2.2 from Section 2 of Pallavi U.
Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, *On the Nonlinear Impulsive
Volterra–Fredholm Integrodifferential Equations* (`main.tex`,
lines 149–162):

- `impulsive_gronwall_integrableOn_Icc` and `impulsive_gronwall_Icc_of_integrableOn`:
  finite-interval Bainov–Hristova impulsive Grönwall bounds for integrable nonnegative
  functions `u`.
- `impulsive_gronwall_Icc` and `impulsive_gronwall_Ici`: finite-interval and half-line impulsive
  Grönwall inequalities for impulsive piecewise continuous functions (`IsImpulsiveContOn`).
- `not_impulsive_gronwall_of_neg_beta`: counterexample showing that nonnegativity `0 ≤ β k t`
  of the impulse weights is mathematically necessary even when `0 < 1 + β k t`.

## Main declarations

- `Papers.arxiv_1908_09545.impulsive_gronwall_integrableOn_Icc`
- `Papers.arxiv_1908_09545.impulsive_gronwall_Icc_of_integrableOn`
- `Papers.arxiv_1908_09545.impulsive_gronwall_Icc`
- `Papers.arxiv_1908_09545.impulsive_gronwall_Ici`
- `Papers.arxiv_1908_09545.not_impulsive_gronwall_of_neg_beta`

## Source correspondence

-  (Section 2, Lemma 2.2): `impulsive_gronwall_Ici`, finite-interval
  `impulsive_gronwall_Icc`, and sharpness witness `not_impulsive_gronwall_of_neg_beta`.

## Formalization Notes

In `main.tex` (Section 2, , lines 149–162):
-  omits nonnegativity of the impulse weights `\tilde{\beta}_k` and strict
  monotonicity / divergence to `+\infty` of `(\tau_k)`; `not_impulsive_gronwall_of_neg_beta`
  exhibits a counterexample when `\beta_0 = -1 / 2 < 0`.
- `impulsive_gronwall_Ici` does not require piecewise continuity of `a` since monotonicity of `a`
  suffices.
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

private lemma le_mul_exp_integral_of_integrableOn_Icc {a b A : ℝ} {G u : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Set.Icc a b)) (hG_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ G t)
    (hu_int : IntegrableOn u (Set.Icc a b))
    (hle : ∀ t ∈ Set.Icc a b, u t ≤ A + ∫ σ in a..t, G σ * u σ) :
    ∀ t ∈ Set.Icc a b, A + ∫ σ in a..t, G σ * u σ ≤ A * Real.exp (∫ σ in a..t, G σ) := by
  intro t ht
  have hat : a ≤ t := ht.1
  have hab : a ≤ b := ht.1.trans ht.2
  have hG_i : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hG_cont.integrableOn_Icc
  have hGu_i : IntervalIntegrable (fun σ ↦ G σ * u σ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_of_continuousOn hG_cont hu_int)
  let K : ℝ → ℝ := fun r ↦ ∫ σ in a..r, G σ
  let I : ℝ → ℝ := fun r ↦ ∫ σ in a..r, G σ * u σ
  let Φ : ℝ → ℝ := fun r ↦ (A + I r) * Real.exp (-K r)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t :=
    ((((LipschitzWith.const A).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hGu_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).mul
      ((hG_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).neg.comp_of_contDiffAt
        fun _ _ ↦ Real.contDiff_exp.contDiffAt)).mono
      (by rw [Set.uIcc_of_le hat, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2)
  have hd_nonpos : ∀ᵐ s ∂volume.restrict (Set.Icc a t), deriv Φ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hG_i.ae_hasDerivAt_integral, hGu_i.ae_hasDerivAt_integral]
      with s hsG hsI hst
    have hsb : s ∈ Set.Icc a b := ⟨hst.1, hst.2.trans ht.2⟩
    have hdΦ : HasDerivAt Φ (G s * (u s - (A + I s)) * Real.exp (-K s)) s :=
      (((hsI (Set.uIcc_of_le hab ▸ hsb) a left_mem_uIcc).const_add A).mul
        (hsG (Set.uIcc_of_le hab ▸ hsb) a left_mem_uIcc).neg.exp).congr_deriv
        (by simp only [K, I, Pi.neg_apply]; ring)
    rw [hdΦ.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hG_nonneg s hsb) (sub_nonpos.mpr (hle s hsb)))
      (Real.exp_nonneg _)
  have hint_le : Φ t - Φ a ≤ 0 := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := a) (b := t)]
    exact intervalIntegral.integral_mono_ae_restrict hat hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_nonpos
  have hΦt_le : Φ t ≤ A := by
    have hΦa : Φ a = A := by simp [Φ, K, I]
    linarith
  have hcancel : Φ t * Real.exp (K t) = A + I t := by
    simp only [Φ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  calc A + I t = Φ t * Real.exp (K t) := hcancel.symm
    _ ≤ A * Real.exp (K t) := mul_le_mul_of_nonneg_right hΦt_le (Real.exp_nonneg _)

private lemma fin_sum_filter_castSucc_eq {n : ℕ} {τ : Fin (n + 1) → ℝ}
    {s : ℝ} (hs : s ≤ τ (Fin.last n)) (f : Fin (n + 1) → ℝ) :
    (∑ k : Fin (n + 1) with τ k < s, f k) =
      ∑ j : Fin n with τ (Fin.castSucc j) < s, f (Fin.castSucc j) := by
  have hfilt : (Finset.univ.filter fun k : Fin (n + 1) ↦ τ k < s) =
      (Finset.univ.filter fun j : Fin n ↦ τ (Fin.castSucc j) < s).map Fin.castSuccEmb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castSuccEmb]
    constructor
    · intro hk
      have hne : k ≠ Fin.last n := by rintro rfl; exact not_lt_of_ge hs hk
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨j, hk, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact hj
  rw [hfilt, Finset.sum_map]; rfl

private lemma fin_prod_filter_castSucc_eq {n : ℕ} {τ : Fin (n + 1) → ℝ}
    {s : ℝ} (hs : s ≤ τ (Fin.last n)) (f : Fin (n + 1) → ℝ) :
    (∏ k : Fin (n + 1) with τ k < s, f k) =
      ∏ j : Fin n with τ (Fin.castSucc j) < s, f (Fin.castSucc j) := by
  have hfilt : (Finset.univ.filter fun k : Fin (n + 1) ↦ τ k < s) =
      (Finset.univ.filter fun j : Fin n ↦ τ (Fin.castSucc j) < s).map Fin.castSuccEmb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castSuccEmb]
    constructor
    · intro hk
      have hne : k ≠ Fin.last n := by rintro rfl; exact not_lt_of_ge hs hk
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨j, hk, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact hj
  rw [hfilt, Finset.prod_map]; rfl

private lemma impulsive_gronwall_integrableOn_Icc_rhs :
    ∀ {n : ℕ} {a b A : ℝ} {τ : Fin n → ℝ} {G u : ℝ → ℝ} {B : Fin n → ℝ},
      StrictMono τ → (∀ k : Fin n, a < τ k ∧ τ k < b) →
      0 ≤ A → ContinuousOn G (Set.Icc a b) → (∀ t ∈ Set.Icc a b, 0 ≤ G t) →
      (∀ k : Fin n, 0 ≤ B k) →
      IntegrableOn u (Set.Icc a b) → (∀ t ∈ Set.Icc a b, 0 ≤ u t) →
      (∀ t ∈ Set.Icc a b,
        u t ≤ A + (∫ σ in a..t, G σ * u σ) + ∑ k : Fin n with τ k < t, B k * u (τ k)) →
      ∀ t ∈ Set.Icc a b,
        A + (∫ σ in a..t, G σ * u σ) + ∑ k : Fin n with τ k < t, B k * u (τ k) ≤
          A * (∏ k : Fin n with τ k < t, (1 + B k)) * Real.exp (∫ σ in a..t, G σ) := by
  intro n
  induction n with
  | zero =>
    intro a b A τ G u B _ _ _ hG_cont hG_nonneg _ hu_int _ hle t ht
    have h0 : ∀ s : ℝ, (Finset.univ.filter fun k : Fin 0 ↦ τ k < s) = ∅ := fun _ ↦
      Finset.filter_eq_empty_iff.mpr fun k _ ↦ Fin.elim0 k
    simp only [h0, Finset.sum_empty, Finset.prod_empty, add_zero, mul_one] at hle ⊢
    exact le_mul_exp_integral_of_integrableOn_Icc hG_cont hG_nonneg hu_int hle t ht
  | succ n ih =>
    intro a b A τ G u B hτ_mono hτ_mem hA hG_cont hG_nonneg hB hu_int hu_nonneg hle t ht
    set τL : ℝ := τ (Fin.last n)
    have haτL : a < τL := (hτ_mem (Fin.last n)).1
    have hτLb : τL < b := (hτ_mem (Fin.last n)).2
    have hsub_left : Set.Icc a τL ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hτLb.le
    have hsub_right : Set.Icc τL b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left haτL.le
    let τ' : Fin n → ℝ := fun j ↦ τ (Fin.castSucc j)
    let B' : Fin n → ℝ := fun j ↦ B (Fin.castSucc j)
    have hτ'_mono : StrictMono τ' := hτ_mono.comp Fin.strictMono_castSucc
    have hτ'_mem : ∀ j : Fin n, a < τ' j ∧ τ' j < τL := fun j ↦
      ⟨(hτ_mem (Fin.castSucc j)).1, hτ_mono (Fin.castSucc_lt_last j)⟩
    have hle_left : ∀ s ∈ Set.Icc a τL,
        u s ≤ A + (∫ σ in a..s, G σ * u σ) + ∑ j : Fin n with τ' j < s, B' j * u (τ' j) := by
      intro s hs
      have hs' := hle s (hsub_left hs)
      rwa [fin_sum_filter_castSucc_eq hs.2] at hs'
    have ih_res := ih hτ'_mono hτ'_mem hA (hG_cont.mono hsub_left)
      (fun s hs ↦ hG_nonneg s (hsub_left hs)) (fun j ↦ hB (Fin.castSucc j))
      (hu_int.mono_set hsub_left) (fun s hs ↦ hu_nonneg s (hsub_left hs)) hle_left
    rcases le_or_gt t τL with httL | hτLt
    · rw [fin_sum_filter_castSucc_eq httL, fin_prod_filter_castSucc_eq httL]
      exact ih_res t ⟨ht.1, httL⟩
    · have hτL_mem_left : τL ∈ Set.Icc a τL := ⟨haτL.le, le_rfl⟩
      have hfilt_all : (Finset.univ.filter fun j : Fin n ↦ τ' j < τL) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hτ_mono (Fin.castSucc_lt_last j)
      let C₀ : ℝ := A + (∫ σ in a..τL, G σ * u σ) + ∑ j : Fin n, B' j * u (τ' j)
      have hC₀_le : C₀ ≤ A * (∏ j : Fin n, (1 + B' j)) * Real.exp (∫ σ in a..τL, G σ) := by
        simpa only [C₀, hfilt_all] using ih_res τL hτL_mem_left
      have hGu_int : IntegrableOn (fun σ ↦ G σ * u σ) (Set.Icc a b) :=
        integrableOn_mul_of_continuousOn hG_cont hu_int
      have hGu_int_left : IntervalIntegrable (fun σ ↦ G σ * u σ) volume a τL :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le haτL.le).mpr (hGu_int.mono_set hsub_left)
      have hC₀_nonneg : 0 ≤ C₀ := by
        have hi : 0 ≤ ∫ σ in a..τL, G σ * u σ :=
          intervalIntegral.integral_nonneg haτL.le fun σ hσ ↦
            mul_nonneg (hG_nonneg σ (hsub_left hσ)) (hu_nonneg σ (hsub_left hσ))
        have hs : 0 ≤ ∑ j : Fin n, B' j * u (τ' j) :=
          Finset.sum_nonneg fun j _ ↦
            mul_nonneg (hB _) (hu_nonneg _ (hsub_left ⟨(hτ'_mem j).1.le, (hτ'_mem j).2.le⟩))
        exact add_nonneg (add_nonneg hA hi) hs
      have hu_τL_le : u τL ≤ C₀ := by
        simpa only [C₀, hfilt_all] using hle_left τL hτL_mem_left
      have h_rhs_right : ∀ s ∈ Set.Icc τL b,
          A + (∫ σ in a..s, G σ * u σ) + ∑ k : Fin (n + 1) with τ k < s, B k * u (τ k) ≤
            (1 + B (Fin.last n)) * C₀ + ∫ σ in τL..s, G σ * u σ := by
        intro s hs
        have hGu_int_right : IntervalIntegrable (fun σ ↦ G σ * u σ) volume τL s :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hGu_int.mono_set (Set.Icc_subset_Icc haτL.le hs.2))
        have hint_split : (∫ σ in a..s, G σ * u σ) =
            (∫ σ in a..τL, G σ * u σ) + ∫ σ in τL..s, G σ * u σ :=
          (intervalIntegral.integral_add_adjacent_intervals hGu_int_left hGu_int_right).symm
        have hsum_split : (∑ k : Fin (n + 1) with τ k < s, B k * u (τ k)) ≤
            (∑ j : Fin n, B' j * u (τ' j)) + B (Fin.last n) * C₀ := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc]
          refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) ?_
          · split_ifs with hj
            · exact le_rfl
            · exact absurd (lt_of_lt_of_le (hτ'_mem j).2 hs.1) hj
          · split_ifs with hlast
            · exact mul_le_mul_of_nonneg_left hu_τL_le (hB (Fin.last n))
            · exact mul_nonneg (hB (Fin.last n)) hC₀_nonneg
        linarith
      have hle_right : ∀ s ∈ Set.Icc τL b,
          u s ≤ (1 + B (Fin.last n)) * C₀ + ∫ σ in τL..s, G σ * u σ :=
        fun s hs ↦ (hle s (hsub_right hs)).trans (h_rhs_right s hs)
      have hbase := le_mul_exp_integral_of_integrableOn_Icc (hG_cont.mono hsub_right)
        (fun s hs ↦ hG_nonneg s (hsub_right hs)) (hu_int.mono_set hsub_right) hle_right t
        ⟨hτLt.le, ht.2⟩
      have hfilt_t : (Finset.univ.filter fun k : Fin (n + 1) ↦ τ k < t) = Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (hτ_mono.monotone (Fin.le_last k)).trans_lt hτLt
      have hprod_t : (∏ k : Fin (n + 1) with τ k < t, (1 + B k)) =
          (∏ j : Fin n, (1 + B' j)) * (1 + B (Fin.last n)) := by
        rw [hfilt_t, Fin.prod_univ_castSucc]
      have hG_split : (∫ σ in a..t, G σ) = (∫ σ in a..τL, G σ) + ∫ σ in τL..t, G σ :=
        (intervalIntegral.integral_add_adjacent_intervals
          (continuousOn_intervalIntegrable_Icc haτL.le (hG_cont.mono hsub_left))
          (continuousOn_intervalIntegrable_Icc hτLt.le
            (hG_cont.mono (Set.Icc_subset_Icc haτL.le ht.2)))).symm
      calc A + (∫ σ in a..t, G σ * u σ) + ∑ k : Fin (n + 1) with τ k < t, B k * u (τ k)
          ≤ (1 + B (Fin.last n)) * C₀ * Real.exp (∫ σ in τL..t, G σ) :=
            (h_rhs_right t ⟨hτLt.le, ht.2⟩).trans hbase
        _ ≤ (1 + B (Fin.last n)) *
              (A * (∏ j : Fin n, (1 + B' j)) * Real.exp (∫ σ in a..τL, G σ)) *
              Real.exp (∫ σ in τL..t, G σ) := by
            have h1B : 0 ≤ 1 + B (Fin.last n) := by linarith [hB (Fin.last n)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hC₀_le h1B) (Real.exp_nonneg _)
        _ = A * ((∏ j : Fin n, (1 + B' j)) * (1 + B (Fin.last n))) *
              (Real.exp (∫ σ in a..τL, G σ) * Real.exp (∫ σ in τL..t, G σ)) := by ring
        _ = A * (∏ k : Fin (n + 1) with τ k < t, (1 + B k)) * Real.exp (∫ σ in a..t, G σ) := by
            rw [← hprod_t, ← Real.exp_add, ← hG_split]

/-- **Finite-interval impulsive Grönwall inequality (`IntegrableOn` form).**
If `u` is integrable and nonnegative on `[a, b]`, `G` is continuous and nonnegative on `[a, b]`,
`A ≥ 0`, `B k ≥ 0`, and `u t ≤ A + (∫ σ in a..t, G σ * u σ) + ∑_{τ_k < t} B_k u(τ_k)` on `[a, b]`
for strictly increasing impulse times `τ_0 < ... < τ_{n-1}` in `(a, b)`, then
`u t ≤ A * (∏_{τ_k < t} (1 + B_k)) * exp (∫ σ in a..t, G σ)` for all `t ∈ [a, b]`. -/
theorem impulsive_gronwall_integrableOn_Icc {n : ℕ} {a b A : ℝ} {τ : Fin n → ℝ}
    {G u : ℝ → ℝ} {B : Fin n → ℝ}
    (hτ_mono : StrictMono τ) (hτ_mem : ∀ k : Fin n, a < τ k ∧ τ k < b)
    (hA : 0 ≤ A) (hG_cont : ContinuousOn G (Set.Icc a b))
    (hG_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ G t) (hB : ∀ k : Fin n, 0 ≤ B k)
    (hu_int : IntegrableOn u (Set.Icc a b)) (hu_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ u t)
    (hle : ∀ t ∈ Set.Icc a b,
      u t ≤ A + (∫ σ in a..t, G σ * u σ) + ∑ k : Fin n with τ k < t, B k * u (τ k)) :
    ∀ t ∈ Set.Icc a b,
      u t ≤ A * (∏ k : Fin n with τ k < t, (1 + B k)) * Real.exp (∫ σ in a..t, G σ) :=
  fun t ht ↦ (hle t ht).trans
    (impulsive_gronwall_integrableOn_Icc_rhs hτ_mono hτ_mem hA hG_cont hG_nonneg hB
      hu_int hu_nonneg hle t ht)

private lemma fin_cutoff_lt_iff {n : ℕ} {τ : Fin n → ℝ} (hτ_mono : StrictMono τ) (t : ℝ)
    (k : Fin n) : τ k < t ↔ k.val < (Finset.univ.filter fun j : Fin n ↦ τ j < t).card := by
  let F : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ τ j < t
  constructor
  · intro hk
    have hsub : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ k.val) ⊆ F := fun j hj ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hτ_mono.monotone hj).trans_lt hk
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j.val ≤ k.val).card = k.val + 1 := by
      have hbij : (Finset.univ.filter fun j : Fin n ↦ j.val ≤ k.val) =
          (Finset.range (k.val + 1)).attach.map
            ⟨fun x ↦ ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) k.isLt⟩,
              fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        exact ⟨fun h ↦ ⟨j.val, Nat.lt_succ_of_le h, rfl⟩,
          fun ⟨_, hx, hxj⟩ ↦ hxj ▸ Nat.le_of_lt_succ hx⟩
      rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hle := hcard ▸ Finset.card_le_card hsub
    exact Nat.lt_of_succ_le hle
  · intro hk
    by_contra hnot; push Not at hnot
    have hsub : F ⊆ Finset.univ.filter fun j : Fin n ↦ j.val < k.val := fun j hj ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hτ_mono.lt_iff_lt.mp (hj.trans_le hnot)
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j.val < k.val).card = k.val := by
      have hbij : (Finset.univ.filter fun j : Fin n ↦ j.val < k.val) =
          (Finset.range k.val).attach.map
            ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans k.isLt⟩,
              fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        exact ⟨fun h ↦ ⟨j.val, h, rfl⟩, fun ⟨_, hx, hxj⟩ ↦ hxj ▸ hx⟩
      rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hle := (Finset.card_le_card hsub).trans_eq hcard
    exact Nat.not_lt.mpr hle hk

/-- **Time-dependent finite-interval impulsive Grönwall inequality (`IntegrableOn` form).**
Reduces time-varying monotone weights `a₀`, `g`, `β_k` at each target time `t ∈ [a, b]` to
`impulsive_gronwall_integrableOn_Icc`. -/
theorem impulsive_gronwall_Icc_of_integrableOn {n : ℕ} {a b : ℝ} {τ : Fin n → ℝ}
    {u a₀ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {β : Fin n → ℝ → ℝ}
    (hτ_mono : StrictMono τ) (hτ_mem : ∀ k : Fin n, a < τ k ∧ τ k < b)
    (hu_int : IntegrableOn u (Set.Icc a b)) (hu_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ u t)
    (ha_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ a₀ t) (ha_mono : MonotoneOn a₀ (Set.Icc a b))
    (hg_cont : ∀ t ∈ Set.Icc a b, ContinuousOn (g t) (Set.Icc a b))
    (hg_nonneg : ∀ t ∈ Set.Icc a b, ∀ σ ∈ Set.Icc a b, 0 ≤ g t σ)
    (hg_mono : ∀ σ ∈ Set.Icc a b, MonotoneOn (fun t ↦ g t σ) (Set.Icc a b))
    (hβ_nonneg : ∀ k : Fin n, ∀ t ∈ Set.Icc a b, 0 ≤ β k t)
    (hβ_mono : ∀ k : Fin n, MonotoneOn (β k) (Set.Icc a b))
    (hle : ∀ t ∈ Set.Icc a b,
      u t ≤ a₀ t + (∫ σ in a..t, g t σ * u σ) + ∑ k : Fin n with τ k < t, β k t * u (τ k)) :
    ∀ t ∈ Set.Icc a b,
      u t ≤ a₀ t * (∏ k : Fin n with τ k < t, (1 + β k t)) * Real.exp (∫ σ in a..t, g t σ) := by
  intro t ht
  have hsub_t : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
  let m : ℕ := (Finset.univ.filter fun k : Fin n ↦ τ k < t).card
  have hm_le : m ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  have hk_iff : ∀ k : Fin n, τ k < t ↔ k.val < m := fin_cutoff_lt_iff hτ_mono t
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hm_le
  let τ' : Fin m → ℝ := fun j ↦ τ (emb j)
  let B' : Fin m → ℝ := fun j ↦ β (emb j) t
  have hτ'_mono : StrictMono τ' := hτ_mono.comp (fun _ _ h ↦ h)
  have hτ'_mem : ∀ j : Fin m, a < τ' j ∧ τ' j < t := fun j ↦
    ⟨(hτ_mem (emb j)).1, (hk_iff (emb j)).mpr j.isLt⟩
  have hle_t : ∀ s ∈ Set.Icc a t,
      u s ≤ a₀ t + (∫ σ in a..s, g t σ * u σ) + ∑ j : Fin m with τ' j < s, B' j * u (τ' j) := by
    intro s hs
    have hs_ab : s ∈ Set.Icc a b := hsub_t hs
    have hsub_s : Set.Icc a s ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hs_ab.2
    have ha_le : a₀ s ≤ a₀ t := ha_mono hs_ab ht hs.2
    have hint_le : (∫ σ in a..s, g s σ * u σ) ≤ ∫ σ in a..s, g t σ * u σ := by
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (integrableOn_mul_of_continuousOn ((hg_cont s hs_ab).mono hsub_s) (hu_int.mono_set hsub_s))
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (integrableOn_mul_of_continuousOn ((hg_cont t ht).mono hsub_s) (hu_int.mono_set hsub_s))
      refine intervalIntegral.integral_mono_on hs.1 hi1 hi2 fun σ hσ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hg_mono σ (hsub_s hσ) hs_ab ht hs.2)
        (hu_nonneg σ (hsub_s hσ))
    have hsum_le : (∑ k : Fin n with τ k < s, β k s * u (τ k)) ≤
        ∑ j : Fin m with τ' j < s, B' j * u (τ' j) := by
      have hfilt_s : (Finset.univ.filter fun k : Fin n ↦ τ k < s) =
          (Finset.univ.filter fun j : Fin m ↦ τ' j < s).map emb := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hks ↦ ⟨⟨k.val, (hk_iff k).mp (hks.trans_le hs.2)⟩, hks, by ext; rfl⟩,
          fun ⟨j, hj, hjk⟩ ↦ hjk ▸ hj⟩
      rw [hfilt_s, Finset.sum_map]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (hβ_mono (emb j) hs_ab ht hs.2)
        (hu_nonneg (τ' j) ⟨(hτ'_mem j).1.le, (hτ'_mem j).2.le.trans ht.2⟩)
    exact (hle s hs_ab).trans (add_le_add (add_le_add ha_le hint_le) hsum_le)
  have hres := impulsive_gronwall_integrableOn_Icc hτ'_mono hτ'_mem (ha_nonneg t ht)
    ((hg_cont t ht).mono hsub_t) (fun s hs ↦ hg_nonneg t ht s (hsub_t hs))
    (fun j ↦ hβ_nonneg (emb j) t ht) (hu_int.mono_set hsub_t)
    (fun s hs ↦ hu_nonneg s (hsub_t hs)) hle_t t ⟨ht.1, le_rfl⟩
  have hprod_eq : (∏ k : Fin n with τ k < t, (1 + β k t)) =
      ∏ j : Fin m with τ' j < t, (1 + B' j) := by
    have hfilt_t : (Finset.univ.filter fun k : Fin n ↦ τ k < t) =
        (Finset.univ.filter fun j : Fin m ↦ τ' j < t).map emb := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hkt ↦ ⟨⟨k.val, (hk_iff k).mp hkt⟩, hkt, by ext; rfl⟩,
        fun ⟨j, hj, hjk⟩ ↦ hjk ▸ hj⟩
    rw [hfilt_t, Finset.prod_map]
  rwa [← hprod_eq] at hres

/-- **Finite-interval Bainov–Hristova impulsive Grönwall inequality on `[0, b]`.**
Applies to any nonnegative impulsive piecewise continuous function `u` on `[0, b]` with finitely
many jump times `0 < τ 0 < ... < τ (n - 1) < b`. -/
theorem impulsive_gronwall_Icc {n : ℕ} {b : ℝ} {τ : Fin n → ℝ}
    {u a : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {β : Fin n → ℝ → ℝ}
    (hτ_mono : StrictMono τ) (hτ_mem : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hu_pc : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) u)
    (hu_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ u t)
    (ha_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ a t) (ha_mono : MonotoneOn a (Set.Icc 0 b))
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b))
    (hg_nonneg : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, 0 ≤ g t σ)
    (hg_mono : ∀ σ ∈ Set.Icc 0 b, MonotoneOn (fun t ↦ g t σ) (Set.Icc 0 b))
    (hβ_nonneg : ∀ k : Fin n, ∀ t ∈ Set.Icc 0 b, 0 ≤ β k t)
    (hβ_mono : ∀ k : Fin n, MonotoneOn (β k) (Set.Icc 0 b))
    (hle : ∀ t ∈ Set.Icc 0 b,
      u t ≤ a t + (∫ σ in 0..t, g t σ * u σ) + ∑ k : Fin n with τ k < t, β k t * u (τ k)) :
    ∀ t ∈ Set.Icc 0 b,
      u t ≤ a t * (∏ k : Fin n with τ k < t, (1 + β k t)) * Real.exp (∫ σ in 0..t, g t σ) := by
  have hu_int : IntegrableOn u (Set.Icc 0 b) :=
    hu_pc.integrableOn_Icc ((Set.countable_range τ).mono Set.inter_subset_left)
  have hg_cont' : ∀ t ∈ Set.Icc 0 b, ContinuousOn (g t) (Set.Icc 0 b) := fun t ht ↦
    hg_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id) (fun σ hσ ↦ ⟨ht, hσ⟩)
  exact impulsive_gronwall_Icc_of_integrableOn hτ_mono hτ_mem hu_int hu_nonneg ha_nonneg
    ha_mono hg_cont' hg_nonneg hg_mono hβ_nonneg hβ_mono hle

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

/-- **Half-line Bainov–Hristova impulsive Grönwall inequality on `[τ₀, ∞)`.**
Requires nonnegativity of the impulse weights `β k` and `StrictMono τ` with `τ k → ∞`. -/
theorem impulsive_gronwall_Ici {τ₀ : ℝ} {τ : ℕ → ℝ}
    (hτ₀ : τ₀ < τ 0) (hτ_mono : StrictMono τ) (hτ_top : Filter.Tendsto τ Filter.atTop Filter.atTop)
    {u a : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {β : ℕ → ℝ → ℝ}
    (hu_pc : IsImpulsiveContOn (Set.Ici τ₀) (Set.range τ) u)
    (hu_nonneg : ∀ t ∈ Set.Ici τ₀, 0 ≤ u t)
    (ha_nonneg : ∀ t ∈ Set.Ici τ₀, 0 ≤ a t) (ha_mono : MonotoneOn a (Set.Ici τ₀))
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Ici τ₀ ×ˢ Set.Ici τ₀))
    (hg_nonneg : ∀ t ∈ Set.Ici τ₀, ∀ σ ∈ Set.Ici τ₀, 0 ≤ g t σ)
    (hg_mono : ∀ σ ∈ Set.Ici τ₀, MonotoneOn (fun t ↦ g t σ) (Set.Ici τ₀))
    (hβ_nonneg : ∀ k : ℕ, ∀ t ∈ Set.Ici τ₀, 0 ≤ β k t)
    (hβ_mono : ∀ k : ℕ, MonotoneOn (β k) (Set.Ici τ₀))
    (hle : ∀ t ∈ Set.Ici τ₀,
      u t ≤ a t + (∫ σ in τ₀..t, g t σ * u σ) +
        ∑ᶠ k ∈ {k : ℕ | τ k < t}, β k t * u (τ k)) :
    ∀ t ∈ Set.Ici τ₀,
      u t ≤ a t * (∏ᶠ k ∈ {k : ℕ | τ k < t}, (1 + β k t)) * Real.exp (∫ σ in τ₀..t, g t σ) := by
  classical
  intro t ht
  have hex : ∃ k : ℕ, t ≤ τ k := (Filter.tendsto_atTop.mp hτ_top t).exists
  let m : ℕ := Nat.find hex
  have hk_iff : ∀ k : ℕ, τ k < t ↔ k < m := impulsive_cutoff_iff hτ_mono hex
  let τ' : Fin m → ℝ := fun j ↦ τ j.val
  let β' : Fin m → ℝ → ℝ := fun j ↦ β j.val
  have hτ'_mono : StrictMono τ' := hτ_mono.comp Fin.val_strictMono
  have hτ'_mem : ∀ j : Fin m, τ₀ < τ' j ∧ τ' j < t := fun j ↦
    ⟨hτ₀.trans_le (hτ_mono.monotone (Nat.zero_le j.val)), (hk_iff j.val).mpr j.isLt⟩
  have hsub : Set.Icc τ₀ t ⊆ Set.Ici τ₀ := Set.Icc_subset_Ici_self
  have hu_int : IntegrableOn u (Set.Icc τ₀ t) :=
    (hu_pc.mono hsub).integrableOn_Icc ((Set.countable_range τ).mono Set.inter_subset_left)
  have hle_Icc : ∀ s ∈ Set.Icc τ₀ t,
      u s ≤ a s + (∫ σ in τ₀..s, g s σ * u σ) +
        ∑ j : Fin m with τ' j < s, β' j s * u (τ' j) := by
    intro s hs
    have h := hle s (hsub hs)
    rwa [impulsive_finsum_eq_fin_sum hk_iff hs.2 (fun k ↦ β k s * u (τ k))] at h
  have hg_cont' : ∀ s ∈ Set.Icc τ₀ t, ContinuousOn (g s) (Set.Icc τ₀ t) := fun s hs ↦
    hg_cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
      (fun σ hσ ↦ ⟨hsub hs, hsub hσ⟩)
  have hres := impulsive_gronwall_Icc_of_integrableOn hτ'_mono hτ'_mem hu_int
    (fun s hs ↦ hu_nonneg s (hsub hs)) (fun s hs ↦ ha_nonneg s (hsub hs)) (ha_mono.mono hsub)
    hg_cont' (fun s hs σ hσ ↦ hg_nonneg s (hsub hs) σ (hsub hσ))
    (fun σ hσ ↦ (hg_mono σ (hsub hσ)).mono hsub)
    (fun j s hs ↦ hβ_nonneg j.val s (hsub hs)) (fun j ↦ (hβ_mono j.val).mono hsub)
    hle_Icc t ⟨ht, le_rfl⟩
  rwa [← impulsive_finprod_eq_fin_prod hk_iff (fun k ↦ 1 + β k t)] at hres

/-- **Sharpness counterexample for omitted nonnegativity `0 ≤ β_k`.**
If `β 0` is allowed to be negative (even with `0 < 1 + β k t`, `u` and `a` nondecreasing and
impulsive piecewise continuous, and all other hypotheses of the half-line impulsive Grönwall
inequality satisfied), the impulsive Grönwall bound fails. -/
theorem not_impulsive_gronwall_of_neg_beta :
    ∃ (τ₀ : ℝ) (τ : ℕ → ℝ) (u a : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (β : ℕ → ℝ → ℝ),
      τ₀ < τ 0 ∧ StrictMono τ ∧ Filter.Tendsto τ Filter.atTop Filter.atTop ∧
      IsImpulsiveContOn (Set.Ici τ₀) (Set.range τ) u ∧
      (∀ t ∈ Set.Ici τ₀, 0 ≤ u t) ∧ MonotoneOn u (Set.Ici τ₀) ∧
      ContinuousOn a (Set.Ici τ₀) ∧ IsImpulsiveContOn (Set.Ici τ₀) (Set.range τ) a ∧
      (∀ t ∈ Set.Ici τ₀, 0 ≤ a t) ∧ MonotoneOn a (Set.Ici τ₀) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Ici τ₀ ×ˢ Set.Ici τ₀) ∧
      (∀ t ∈ Set.Ici τ₀, ∀ σ ∈ Set.Ici τ₀, 0 ≤ g t σ) ∧
      (∀ σ ∈ Set.Ici τ₀, MonotoneOn (fun t ↦ g t σ) (Set.Ici τ₀)) ∧
      (∀ k t, 0 < 1 + β k t) ∧ (∀ k, MonotoneOn (β k) (Set.Ici τ₀)) ∧
      (∀ t ∈ Set.Ici τ₀,
        u t ≤ a t + (∫ σ in τ₀..t, g t σ * u σ) +
          ∑ᶠ k ∈ {k : ℕ | τ k < t}, β k t * u (τ k)) ∧
      ∃ t ∈ Set.Ici τ₀,
        ¬ (u t ≤ a t * (∏ᶠ k ∈ {k : ℕ | τ k < t}, (1 + β k t)) *
          Real.exp (∫ σ in τ₀..t, g t σ)) := by
  let τ₀ : ℝ := 0
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let u : ℝ → ℝ := fun t ↦ if t ≤ 1 then 1 else 3 / 2
  let a : ℝ → ℝ := fun _ ↦ 2
  let g : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let β : ℕ → ℝ → ℝ := fun k _ ↦ if k = 0 then -(1 / 2) else 0
  refine ⟨τ₀, τ, u, a, g, β, ?_, ?_, ?_, ?_, ?_, ?_, continuousOn_const,
    IsImpulsiveContOn.of_continuousOn continuousOn_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [τ₀, τ]; norm_num
  · intro i j hij; dsimp [τ]; exact add_lt_add_left (Nat.cast_lt.mpr hij) 1
  · exact Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  · rw [isImpulsiveContOn_iff]
    constructor
    · intro t _ htS
      have hne1 : t ≠ 1 := fun h ↦ htS ⟨0, by simp [τ, h]⟩
      rcases lt_or_gt_of_ne hne1 with ht1 | ht1
      · have hev : u =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds ht1) fun s (hs : s < 1) ↦ by simp [u, hs.le]
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
      · have hev : u =ᶠ[𝓝 t] fun _ ↦ (3 / 2 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s (hs : 1 < s) ↦ by
            simp [u, not_le_of_gt hs]
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · intro t _ htS
      obtain ⟨k, rfl⟩ := htS
      rcases eq_or_ne k 0 with rfl | hk
      · have hτ0 : τ 0 = 1 := by simp [τ]
        rw [hτ0]
        refine ⟨(continuousWithinAt_const (b := (1 : ℝ))).congr
          (fun s hs ↦ by simp [u, show s ≤ 1 from hs.2]) (by simp [u]), 3 / 2, ?_⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [u, not_le_of_gt hs.2]
      · have hk1 : 1 < τ k := by
          dsimp [τ]; have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
          linarith
        have hev : u =ᶠ[𝓝 (τ k)] fun _ ↦ (3 / 2 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hk1) fun s (hs : 1 < s) ↦ by
            simp [u, not_le_of_gt hs]
        have hcont := continuousAt_const.congr hev.symm
        exact ⟨hcont.continuousWithinAt, 3 / 2, by simpa [u, not_le_of_gt hk1] using
          hcont.continuousWithinAt.tendsto⟩
  · intro t _; dsimp [u]; split_ifs <;> norm_num
  · intro s _ t _ hst; dsimp [u]; split_ifs <;> linarith
  · intro t _; dsimp [a]; norm_num
  · exact monotoneOn_const
  · exact continuousOn_const
  · intro t _ σ _; exact le_rfl
  · intro σ _; exact monotoneOn_const
  · intro k t; dsimp [β]; split_ifs <;> norm_num
  · intro k; exact monotoneOn_const
  · intro t _
    have hint : (∫ σ in τ₀..t, g t σ * u σ) = 0 := by simp [g]
    rw [hint, add_zero]
    by_cases ht1 : t ≤ 1
    · have hset : {k : ℕ | τ k < t} = ∅ := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, τ]
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      rw [hset, finsum_mem_empty]
      dsimp [u, a]; simp [ht1]
    · have hlt1 : 1 < t := lt_of_not_ge ht1
      have hmem0 : (0 : ℕ) ∈ {k : ℕ | τ k < t} := by simpa [τ] using hlt1
      have hsupp : {k : ℕ | τ k < t} ∩ Function.support (fun k ↦ β k t * u (τ k)) ⊆
          ({0} : Finset ℕ) := by
        intro k ⟨_, hsupp⟩
        simp only [Finset.coe_singleton, Set.mem_singleton_iff]
        by_contra hne; simp [β, hne] at hsupp
      have hsub : (↑({0} : Finset ℕ) : Set ℕ) ⊆ {k : ℕ | τ k < t} := by
        intro k hk; rw [Finset.coe_singleton, Set.mem_singleton_iff] at hk; rwa [hk]
      rw [finsum_mem_eq_sum_of_subset _ hsupp hsub, Finset.sum_singleton]
      dsimp [u, a, β, τ]; simp [ht1]; norm_num
  · refine ⟨2, by simp [τ₀], ?_⟩
    have hint : (∫ σ in τ₀..2, g 2 σ) = 0 := by simp [g]
    have hset : {k : ℕ | τ k < 2} = (({0} : Finset ℕ) : Set ℕ) := by
      ext k; simp only [Set.mem_ofPred_eq, Finset.coe_singleton, Set.mem_singleton_iff, τ]
      refine ⟨fun hk ↦ Nat.lt_one_iff.mp ?_, fun h ↦ by subst h; norm_num⟩
      exact_mod_cast (by linarith : (k : ℝ) < 1)
    rw [hint, Real.exp_zero, mul_one, hset, finprod_mem_coe_finset, Finset.prod_singleton]
    dsimp [u, a, β]; norm_num

end Papers.arxiv_1908_09545

end

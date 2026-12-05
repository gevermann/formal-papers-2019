module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, "On the Nonlinear Impulsive
Volterra-Fredholm Integrodifferential Equations", arXiv:1908.09545 (staged 2019-08-26 source),
https://arxiv.org/abs/1908.09545. Original paper copyright (c) 2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, formalized, and repaired where noted in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1908_09545.PicardExistence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

/-!
# Continuous Data Dependence via Picard Operator Theory

Formalization of Section 4 of Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa,
*On the Nonlinear Impulsive Volterra–Fredholm Integrodifferential Equations*
(`main.tex`, lines 318–395):

1. **Continuous data dependence via Picard operator theory**:
   `vfiide_bieleckiNorm_sub_le_of_isMildSolution` and
   `existsUnique_perturbed_and_bieleckiNorm_sub_le`.
2. **Intended-domain non-vacuity witness**:
   `exists_nondegenerate_vfiide_mildSolution_and_dataDependence`.

## Main declarations

- `Papers.arxiv_1908_09545.vfiide_bieleckiNorm_sub_le_of_isMildSolution`
- `Papers.arxiv_1908_09545.existsUnique_perturbed_and_bieleckiNorm_sub_le`
- `Papers.arxiv_1908_09545.exists_nondegenerate_vfiide_mildSolution_and_dataDependence`

## Source correspondence

-  (Section 4, continuous data dependence via Picard operator theory):
  `vfiide_bieleckiNorm_sub_le_of_isMildSolution` and
  `existsUnique_perturbed_and_bieleckiNorm_sub_le`.

## Formalization Notes

In `main.tex` (Section 4, , lines 318–395):
- `(A2)` (line 331) writes `L_{\widehat{F}_j}` in place of `\widehat{F}_j` and omits
  `0 ≤ L_{\hat{I}_k}` in `(A3)`.
- The statement of  omits the contraction hypothesis `L_{\mathcal{T}} < 1` used
  inside its proof (line 364). We provide both `vfiide_bieleckiNorm_sub_le_of_isMildSolution`
  (without `L_{\mathcal{T}} < 1` or Lipschitz bounds on the perturbed data, assuming only
  integrability of the perturbed forcing along `v_star`) and
  `existsUnique_perturbed_and_bieleckiNorm_sub_le` (assuming `(A1)–(A4)` and `L_{\mathcal{T}} < 1`).
-/

public section

namespace Papers.arxiv_1908_09545

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

/-! ### 1. Data dependence via Picard operator theory -/

section DataDependence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma intervalIntegrable_realOperator_vfiideForcing
    (S : StronglyContinuousSemigroup X) (b : ℝ) (G : ℝ → X → X → X → X)
    (F₁ F₂ : ℝ → ℝ → X → X) {w : ℝ → X}
    (hInt : IntegrableOn (vfiideForcing G F₁ F₂ b w) (Set.Icc 0 b))
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    IntervalIntegrable (fun σ ↦ S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b w σ))
      volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (stronglyContinuousSemigroup_integrableOn_realOperator_sub_Icc S hInt ht)

omit [CompleteSpace X] in
private lemma vfiideEval_sub_vfiideEval
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ}
    (τ : Fin n → ℝ) (G₁ G₂ : ℝ → X → X → X → X) (F₁ F₂ F₃ F₄ : ℝ → ℝ → X → X)
    (I₁ I₂ : Fin n → X → X) (w₀ w₁ : X) (u₁ u₂ : ℝ → X) {t : ℝ}
    (hS₁ : IntervalIntegrable
      (fun σ ↦ S.realOperator (t - σ) (vfiideForcing G₁ F₁ F₂ b u₁ σ)) volume 0 t)
    (hS₂ : IntervalIntegrable
      (fun σ ↦ S.realOperator (t - σ) (vfiideForcing G₂ F₃ F₄ b u₂ σ)) volume 0 t) :
    vfiideEval S b τ G₁ F₁ F₂ I₁ w₀ u₁ t - vfiideEval S b τ G₂ F₃ F₄ I₂ w₁ u₂ t =
      S.realOperator t (w₀ - w₁) +
        (∫ σ in (0 : ℝ)..t,
          S.realOperator (t - σ) (vfiideForcing G₁ F₁ F₂ b u₁ σ -
            vfiideForcing G₂ F₃ F₄ b u₂ σ)) +
        ∑ k : Fin n with τ k < t,
          S.realOperator (t - τ k) (I₁ k (u₁ (τ k)) - I₂ k (u₂ (τ k))) := by
  rw [vfiideEval_def, vfiideEval_def]
  have h0 : S.realOperator t w₀ - S.realOperator t w₁ = S.realOperator t (w₀ - w₁) :=
    (map_sub _ _ _).symm
  have hint :
      (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (vfiideForcing G₁ F₁ F₂ b u₁ σ)) -
        (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (vfiideForcing G₂ F₃ F₄ b u₂ σ)) =
        ∫ σ in (0 : ℝ)..t, S.realOperator (t - σ)
          (vfiideForcing G₁ F₁ F₂ b u₁ σ - vfiideForcing G₂ F₃ F₄ b u₂ σ) := by
    rw [← intervalIntegral.integral_sub hS₁ hS₂]
    exact intervalIntegral.integral_congr fun σ _ ↦ (map_sub _ _ _).symm
  have hsum :
      (∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I₁ k (u₁ (τ k)))) -
        (∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I₂ k (u₂ (τ k)))) =
        ∑ k : Fin n with τ k < t,
          S.realOperator (t - τ k) (I₁ k (u₁ (τ k)) - I₂ k (u₂ (τ k))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (map_sub _ _ _).symm
  calc (S.realOperator t w₀ +
          (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (vfiideForcing G₁ F₁ F₂ b u₁ σ)) +
          ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I₁ k (u₁ (τ k)))) -
        (S.realOperator t w₁ +
          (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (vfiideForcing G₂ F₃ F₄ b u₂ σ)) +
          ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I₂ k (u₂ (τ k))))
      = (S.realOperator t w₀ - S.realOperator t w₁) +
          ((∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (vfiideForcing G₁ F₁ F₂ b u₁ σ)) -
            (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (vfiideForcing G₂ F₃ F₄ b u₂ σ))) +
          ((∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I₁ k (u₁ (τ k)))) -
            (∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I₂ k (u₂ (τ k))))) := by abel
    _ = _ := by rw [h0, hint, hsum]

private lemma norm_vfiideEval_sub_vfiideEval_le
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (G G_hat : ℝ → X → X → X → X) (F₁ F₂ F_hat₁ F_hat₂ : ℝ → ℝ → X → X)
    (I I_hat : Fin n → X → X) (w₀ w₀_hat : X) (w : ℝ → X) {M μ η t : ℝ}
    (hb : 0 ≤ b) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hM : ∀ s ∈ Set.Icc 0 b, ‖S.realOperator s‖ ≤ M)
    (hInt : IntegrableOn (vfiideForcing G F₁ F₂ b w) (Set.Icc 0 b))
    (hInt_hat : IntegrableOn (vfiideForcing G_hat F_hat₁ F_hat₂ b w) (Set.Icc 0 b))
    (hμ : ∀ σ ∈ Set.Icc 0 b, ∀ u v₁ v₂ w₁ w₂ : X,
      ‖G σ u v₁ w₁ - G_hat σ u v₂ w₂‖ ≤ μ)
    (hη : ∀ k : Fin n, ∀ u : X, ‖I k u - I_hat k u‖ ≤ η)
    (ht : t ∈ Set.Icc 0 b) :
    ‖vfiideEval S b τ G F₁ F₂ I w₀ w t -
        vfiideEval S b τ G_hat F_hat₁ F_hat₂ I_hat w₀_hat w t‖ ≤
      M * ‖w₀ - w₀_hat‖ + b * M * μ + (n : ℝ) * M * η := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hb⟩)
  have hμ_nn : 0 ≤ μ := (norm_nonneg _).trans (hμ 0 ⟨le_rfl, hb⟩ 0 0 0 0 0)
  have hS := intervalIntegrable_realOperator_vfiideForcing S b G F₁ F₂ hInt ht
  have hS_hat := intervalIntegrable_realOperator_vfiideForcing S b G_hat F_hat₁ F_hat₂ hInt_hat ht
  have hsplit := vfiideEval_sub_vfiideEval S b τ G G_hat F₁ F₂ F_hat₁ F_hat₂ I I_hat w₀ w₀_hat w w
    hS hS_hat
  have hb0 : ‖S.realOperator t (w₀ - w₀_hat)‖ ≤ M * ‖w₀ - w₀_hat‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
  have hb_int :
      ‖∫ σ in (0 : ℝ)..t, S.realOperator (t - σ)
          (vfiideForcing G F₁ F₂ b w σ - vfiideForcing G_hat F_hat₁ F_hat₂ b w σ)‖ ≤
        b * M * μ := by
    have hSubInt : IntervalIntegrable (fun σ ↦ S.realOperator (t - σ)
        (vfiideForcing G F₁ F₂ b w σ - vfiideForcing G_hat F_hat₁ F_hat₂ b w σ))
        volume 0 t := by
      simp_rw [map_sub]; exact hS.sub hS_hat
    have h2 := intervalIntegral.integral_mono_on ht.1 hSubInt.norm
      intervalIntegrable_const fun σ hσ ↦ by
        have hσb : σ ∈ Set.Icc 0 b := Set.Icc_subset_Icc_right ht.2 hσ
        have htσ : t - σ ∈ Set.Icc 0 b := ⟨sub_nonneg.mpr hσ.2, by linarith [hσ.1, ht.2]⟩
        have hdiff_g := hμ σ hσb (w σ) (∫ ς in (0 : ℝ)..σ, F₁ σ ς (w ς))
          (∫ ς in (0 : ℝ)..σ, F_hat₁ σ ς (w ς)) (∫ ς in (0 : ℝ)..b, F₂ σ ς (w ς))
          (∫ ς in (0 : ℝ)..b, F_hat₂ σ ς (w ς))
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hM (t - σ) htσ) hdiff_g (norm_nonneg _) hM_nn)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
    calc _ ≤ t * (M * μ) := (intervalIntegral.norm_integral_le_integral_norm ht.1).trans h2
      _ ≤ b * (M * μ) := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hM_nn hμ_nn)
      _ = b * M * μ := by ring
  have hb_sum :
      ‖∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I k (w (τ k)) - I_hat k (w (τ k)))‖ ≤
        (n : ℝ) * M * η := by
    refine (norm_sum_le _ _).trans ?_
    have hterm :
        (∑ k : Fin n with τ k < t,
            ‖S.realOperator (t - τ k) (I k (w (τ k)) - I_hat k (w (τ k)))‖) ≤
          ∑ _k : Fin n with τ _k < t, M * η := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkt : τ k < t := (Finset.mem_filter.mp hk).2
      have htk_mem : t - τ k ∈ Set.Icc 0 b :=
        ⟨sub_nonneg.mpr hkt.le, by linarith [(hτ k).1, ht.2]⟩
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hM (t - τ k) htk_mem) (hη k (w (τ k))) (norm_nonneg _) hM_nn)
    refine hterm.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hη_nn : 0 ≤ η := (norm_nonneg _).trans (hη ⟨0, hn⟩ 0)
      have hcard : ((Finset.univ.filter fun k : Fin n ↦ τ k < t).card : ℝ) ≤ n := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
      calc _ ≤ (n : ℝ) * (M * η) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hM_nn hη_nn)
        _ = (n : ℝ) * M * η := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hb0 hb_int)) hb_sum)

private lemma dataDependence_rhs_nonneg {n : ℕ} {M d₀ b μ η : ℝ}
    (hM_nn : 0 ≤ M) (hd₀ : 0 ≤ d₀) (hb : 0 ≤ b) (hμ_nn : 0 ≤ μ)
    (hη_pos : 0 < n → 0 ≤ η) : 0 ≤ M * d₀ + b * M * μ + (n : ℝ) * M * η := by
  have h1 : 0 ≤ M * d₀ + b * M * μ :=
    add_nonneg (mul_nonneg hM_nn hd₀) (mul_nonneg (mul_nonneg hb hM_nn) hμ_nn)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h1
  · exact add_nonneg h1 (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hM_nn) (hη_pos hn))

/-- **Continuous data dependence against any mild solution of a perturbed system.**
Assuming the Bielecki contraction hypotheses for `(G, F₁, F₂, I, w₀)`, the proximity bounds
`(A4)` (`μ` and `η`), and any mild solution `v_star` of `(G_hat, F_hat₁, F_hat₂, I_hat, w₀_hat)`
whose forcing is integrable on `[0, b]`, we have
`‖w_star - v_star‖ ≤ (M * ‖w₀ - w₀_hat‖ + b * M * μ + n * M * η) / (1 - L_R)`. -/
theorem vfiide_bieleckiNorm_sub_le_of_isMildSolution
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ)
    (G G_hat : ℝ → X → X → X → X) (F₁ F₂ F_hat₁ F_hat₂ : ℝ → ℝ → X → X)
    (I I_hat : Fin n → X → X) (w₀ w₀_hat : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    {M L_G L_F₁ L_F₂ μ η : ℝ} {L_I : Fin n → ℝ}
    (hb : 0 ≤ b) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hM : ∀ t ∈ Set.Icc 0 b, ‖S.realOperator t‖ ≤ M) (hγ : 0 < γ)
    (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁) (hL_F₂ : 0 ≤ L_F₂) (hL_I : ∀ k : Fin n, 0 ≤ L_I k)
    (hG_lip : ∀ t ∈ Set.Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hF₁_lip : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ u v : X,
      ‖F₁ t σ u - F₁ t σ v‖ ≤ L_F₁ * ‖u - v‖)
    (hF₂_lip : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ u v : X,
      ‖F₂ t σ u - F₂ t σ v‖ ≤ L_F₂ * ‖u - v‖)
    (hI_lip : ∀ k : Fin n, ∀ u v : X, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖)
    (hL_lt : vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I < 1)
    {w_star v_star : ImpulsivePB b τ γ X}
    (hw_sol : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w_star)
    (hv_sol : IsVFIIDEMildSolution S b τ G_hat F_hat₁ F_hat₂ I_hat w₀_hat v_star)
    (hInt_hat : IntegrableOn (vfiideForcing G_hat F_hat₁ F_hat₂ b v_star) (Set.Icc 0 b))
    (hμ : ∀ σ ∈ Set.Icc 0 b, ∀ u v₁ v₂ w₁ w₂ : X,
      ‖G σ u v₁ w₁ - G_hat σ u v₂ w₂‖ ≤ μ)
    (hη : ∀ k : Fin n, ∀ u : X, ‖I k u - I_hat k u‖ ≤ η) :
    ‖w_star - v_star‖ ≤
      (M * ‖w₀ - w₀_hat‖ + b * M * μ + (n : ℝ) * M * η) /
        (1 - vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hb⟩)
  have hμ_nn : 0 ≤ μ := (norm_nonneg _).trans (hμ 0 ⟨le_rfl, hb⟩ 0 0 0 0 0)
  have hρ_nn : 0 ≤ M * ‖w₀ - w₀_hat‖ + b * M * μ + (n : ℝ) * M * η :=
    dataDependence_rhs_nonneg hM_nn (norm_nonneg _) hb hμ_nn
      fun hn ↦ (norm_nonneg _).trans (hη ⟨0, hn⟩ 0)
  have hContr := contractingWith_vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ hM hγ
    hL_G hL_F₁ hL_F₂ hL_I hG_lip hF₁_lip hF₂_lip hI_lip hL_lt
  have hτ_pos : ∀ k : Fin n, 0 < τ k := fun k ↦ (hτ k).1
  have hw_fix : vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ w_star = w_star :=
    (isVFIIDEMildSolution_iff_vfiideOp_eq S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ_pos _).mp hw_sol
  have hv_int : IntegrableOn (vfiideForcing G F₁ F₂ b v_star) (Set.Icc 0 b) :=
    integrableOn_vfiideForcing hG hF₁ hF₂ v_star.toPC
  have hOp_v : ‖vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ v_star - v_star‖ ≤
      M * ‖w₀ - w₀_hat‖ + b * M * μ + (n : ℝ) * M * η := by
    refine ImpulsivePB.norm_le_of_forall_exp_mul hρ_nn fun t ht ↦ ?_
    rw [ImpulsivePB.sub_apply,
      vfiideOp_apply_of_mem _ _ _ _ _ _ _ _ _ _ _ _ _ ht, hv_sol.eq_eval ht]
    have hpt := norm_vfiideEval_sub_vfiideEval_le S b τ G G_hat F₁ F₂ F_hat₁ F_hat₂ I I_hat
      w₀ w₀_hat v_star hb hτ hM hv_int hInt_hat hμ hη ht
    have hexp_le : Real.exp (-γ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) ht.1)
    exact (mul_le_of_le_one_left (norm_nonneg _) hexp_le).trans hpt
  have hdist_tri : ‖w_star - v_star‖ ≤
      vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I * ‖w_star - v_star‖ +
        (M * ‖w₀ - w₀_hat‖ + b * M * μ + (n : ℝ) * M * η) := by
    calc ‖w_star - v_star‖ = dist w_star v_star := (dist_eq_norm _ _).symm
      _ = dist (vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ w_star) v_star := by rw [hw_fix]
      _ ≤ dist (vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ w_star)
            (vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ v_star) +
          dist (vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ v_star) v_star := dist_triangle _ _ _
      _ ≤ vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I * dist w_star v_star +
            (M * ‖w₀ - w₀_hat‖ + b * M * μ + (n : ℝ) * M * η) := by
          refine add_le_add (hContr.dist_le_mul w_star v_star) ?_
          rwa [dist_eq_norm]
      _ = _ := by rw [dist_eq_norm]
  exact (le_div_iff₀ (sub_pos.mpr hL_lt)).2 (by linarith)

/-- **Continuous data dependence via Picard operator theory for two contracting systems.**
Under `(A1)–(A4)` and the contraction condition `L_T < 1` for the perturbed system, both systems
admit unique mild solutions `w_star` and `v_star` in `ImpulsivePB b τ γ X`, both Picard
operators are `IsPicardOperator`s, and
`‖w_star - v_star‖ ≤ (M * ‖w₀ - w₀_hat‖ + b * M * μ + n * M * η) / (1 - L_R)`. -/
theorem existsUnique_perturbed_and_bieleckiNorm_sub_le
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ)
    (G G_hat : ℝ → X → X → X → X) (F₁ F₂ F_hat₁ F_hat₂ : ℝ → ℝ → X → X)
    (I I_hat : Fin n → X → X) (w₀ w₀_hat : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hG_hat : ContinuousOn (fun p : ℝ × X × X × X ↦ G_hat p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF_hat₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F_hat₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF_hat₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F_hat₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    {M L_G L_F₁ L_F₂ L_G_hat L_F_hat₁ L_F_hat₂ μ η : ℝ} {L_I L_I_hat : Fin n → ℝ}
    (hb : 0 ≤ b) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hM : ∀ t ∈ Set.Icc 0 b, ‖S.realOperator t‖ ≤ M) (hγ : 0 < γ)
    (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁) (hL_F₂ : 0 ≤ L_F₂) (hL_I : ∀ k : Fin n, 0 ≤ L_I k)
    (hG_lip : ∀ t ∈ Set.Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hF₁_lip : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ u v : X,
      ‖F₁ t σ u - F₁ t σ v‖ ≤ L_F₁ * ‖u - v‖)
    (hF₂_lip : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ u v : X,
      ‖F₂ t σ u - F₂ t σ v‖ ≤ L_F₂ * ‖u - v‖)
    (hI_lip : ∀ k : Fin n, ∀ u v : X, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖)
    (hL_R_lt : vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I < 1)
    (hL_G_hat : 0 ≤ L_G_hat) (hL_F_hat₁ : 0 ≤ L_F_hat₁) (hL_F_hat₂ : 0 ≤ L_F_hat₂)
    (hL_I_hat : ∀ k : Fin n, 0 ≤ L_I_hat k)
    (hG_hat_lip : ∀ t ∈ Set.Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G_hat t v₁ v₂ v₃ - G_hat t w₁ w₂ w₃‖ ≤ L_G_hat * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hF_hat₁_lip : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ u v : X,
      ‖F_hat₁ t σ u - F_hat₁ t σ v‖ ≤ L_F_hat₁ * ‖u - v‖)
    (hF_hat₂_lip : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ u v : X,
      ‖F_hat₂ t σ u - F_hat₂ t σ v‖ ≤ L_F_hat₂ * ‖u - v‖)
    (hI_hat_lip : ∀ k : Fin n, ∀ u v : X, ‖I_hat k u - I_hat k v‖ ≤ L_I_hat k * ‖u - v‖)
    (hL_T_lt : vfiideContractionConst M L_G_hat L_F_hat₁ L_F_hat₂ b γ L_I_hat < 1)
    (hμ : ∀ σ ∈ Set.Icc 0 b, ∀ u v₁ v₂ w₁ w₂ : X,
      ‖G σ u v₁ w₁ - G_hat σ u v₂ w₂‖ ≤ μ)
    (hη : ∀ k : Fin n, ∀ u : X, ‖I k u - I_hat k u‖ ≤ η) :
    ∃ w_star v_star : ImpulsivePB b τ γ X,
      (∀ w : ImpulsivePB b τ γ X,
        IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w ↔ w = w_star) ∧
      (∀ v : ImpulsivePB b τ γ X,
        IsVFIIDEMildSolution S b τ G_hat F_hat₁ F_hat₂ I_hat w₀_hat v ↔ v = v_star) ∧
      IsPicardOperator (vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂) ∧
      IsPicardOperator (vfiideOp S b τ γ G_hat F_hat₁ F_hat₂ I_hat w₀_hat
        hG_hat hF_hat₁ hF_hat₂) ∧
      ‖w_star - v_star‖ ≤
        (M * ‖w₀ - w₀_hat‖ + b * M * μ + (n : ℝ) * M * η) /
          (1 - vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hb⟩)
  have hμ_nn : 0 ≤ μ := (norm_nonneg _).trans (hμ 0 ⟨le_rfl, hb⟩ 0 0 0 0 0)
  have hρ_nn : 0 ≤ M * ‖w₀ - w₀_hat‖ + b * M * μ + (n : ℝ) * M * η :=
    dataDependence_rhs_nonneg hM_nn (norm_nonneg _) hb hμ_nn
      fun hn ↦ (norm_nonneg _).trans (hη ⟨0, hn⟩ 0)
  have hContr_R := contractingWith_vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ hM hγ
    hL_G hL_F₁ hL_F₂ hL_I hG_lip hF₁_lip hF₂_lip hI_lip hL_R_lt
  have hContr_T := contractingWith_vfiideOp S b τ γ G_hat F_hat₁ F_hat₂ I_hat w₀_hat
    hG_hat hF_hat₁ hF_hat₂ hb hτ hM hγ hL_G_hat hL_F_hat₁ hL_F_hat₂ hL_I_hat
    hG_hat_lip hF_hat₁_lip hF_hat₂_lip hI_hat_lip hL_T_lt
  let R := vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂
  let T := vfiideOp S b τ γ G_hat F_hat₁ F_hat₂ I_hat w₀_hat hG_hat hF_hat₁ hF_hat₂
  have hτ_pos : ∀ k : Fin n, 0 < τ k := fun k ↦ (hτ k).1
  have hρ : ∀ w : ImpulsivePB b τ γ X,
      dist (R w) (T w) ≤ M * ‖w₀ - w₀_hat‖ + b * M * μ + (n : ℝ) * M * η := by
    intro w
    rw [dist_eq_norm]
    refine ImpulsivePB.norm_le_of_forall_exp_mul hρ_nn fun t ht ↦ ?_
    rw [ImpulsivePB.sub_apply,
      vfiideOp_apply_of_mem _ _ _ _ _ _ _ _ _ _ _ _ _ ht,
      vfiideOp_apply_of_mem _ _ _ _ _ _ _ _ _ _ _ _ _ ht]
    have hpt := norm_vfiideEval_sub_vfiideEval_le S b τ G G_hat F₁ F₂ F_hat₁ F_hat₂ I I_hat
      w₀ w₀_hat w hb hτ hM (integrableOn_vfiideForcing hG hF₁ hF₂ w.toPC)
      (integrableOn_vfiideForcing hG_hat hF_hat₁ hF_hat₂ w.toPC) hμ hη ht
    have hexp_le : Real.exp (-γ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) ht.1)
    exact (mul_le_of_le_one_left (norm_nonneg _) hexp_le).trans hpt
  obtain ⟨w_star, hw_fix, hPicard_R, hdist⟩ :=
    contractingWith_existsUnique_fixedPt_and_dist_le hContr_R hContr_T.fixedPoint_isFixedPt hρ
  refine ⟨w_star, hContr_T.fixedPoint T, fun w ↦ ?_, fun v ↦ ?_, hPicard_R,
    IsPicardOperator.of_contractingWith hContr_T, ?_⟩
  · rw [isVFIIDEMildSolution_iff_vfiideOp_eq S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ_pos]
    exact hw_fix w
  · rw [isVFIIDEMildSolution_iff_vfiideOp_eq S b τ γ G_hat F_hat₁ F_hat₂ I_hat w₀_hat
      hG_hat hF_hat₁ hF_hat₂ hb hτ_pos]
    exact ⟨fun hv ↦ hContr_T.fixedPoint_unique hv, fun hv ↦ hv ▸ hContr_T.fixedPoint_isFixedPt⟩
  · rw [dist_eq_norm] at hdist; exact hdist

end DataDependence

/-! ### 2. Intended-domain non-vacuity witness -/

section Witness

/-- Concrete non-degenerate nonlinear impulsive Volterra–Fredholm system on `ℝ` with nontrivial
contraction semigroup `S(t) = exp (-t • id)` satisfying every hypothesis of both
`existsUnique_isVFIIDEMildSolution` and `existsUnique_perturbed_and_bieleckiNorm_sub_le`. -/
theorem exists_nondegenerate_vfiide_mildSolution_and_dataDependence :
    ∃ (S : StronglyContinuousSemigroup ℝ) (b : ℝ) (n : ℕ) (τ : Fin n → ℝ) (γ : ℝ)
      (G G_hat : ℝ → ℝ → ℝ → ℝ → ℝ) (F₁ F₂ F_hat₁ F_hat₂ : ℝ → ℝ → ℝ → ℝ)
      (I I_hat : Fin n → ℝ → ℝ) (w₀ w₀_hat : ℝ)
      (M L_G L_F₁ L_F₂ L_G_hat L_F_hat₁ L_F_hat₂ μ η : ℝ) (L_I L_I_hat : Fin n → ℝ),
      S.realOperator 1 ≠ ContinuousLinearMap.id ℝ ℝ ∧
      0 < b ∧ 0 < n ∧ StrictMono τ ∧ (∀ k : Fin n, 0 < τ k ∧ τ k < b) ∧
      0 < γ ∧ 0 < M ∧ (∀ t ∈ Set.Icc 0 b, ‖S.realOperator t‖ ≤ M) ∧
      0 < L_G ∧ 0 < L_F₁ ∧ 0 < L_F₂ ∧ (∀ k : Fin n, 0 < L_I k) ∧
      0 < L_G_hat ∧ 0 < L_F_hat₁ ∧ 0 < L_F_hat₂ ∧ (∀ k : Fin n, 0 < L_I_hat k) ∧
      w₀ ≠ w₀_hat ∧ 0 < μ ∧ 0 < η ∧
      vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I < 1 ∧
      vfiideContractionConst M L_G_hat L_F_hat₁ L_F_hat₂ b γ L_I_hat < 1 ∧
      ∃ (hG : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.Icc 0 b ×ˢ Set.univ))
        (hF₁ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F₁ p.1 p.2.1 p.2.2)
          (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
        (hF₂ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F₂ p.1 p.2.1 p.2.2)
          (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
        (hb : 0 ≤ b) (hτ : ∀ k : Fin n, 0 < τ k),
        IsPicardOperator
          ((vfiideOp_mapsTo_impulsiveInitialSlice S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ).restrict
            _ _ _) ∧
      ∃ w_star v_star : ImpulsivePB b τ γ ℝ,
        (∀ w : ImpulsivePB b τ γ ℝ,
          IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w ↔ w = w_star) ∧
        (∀ v : ImpulsivePB b τ γ ℝ,
          IsVFIIDEMildSolution S b τ G_hat F_hat₁ F_hat₂ I_hat w₀_hat v ↔ v = v_star) ∧
        ‖w_star - v_star‖ ≤
          (M * ‖w₀ - w₀_hat‖ + b * M * μ + (n : ℝ) * M * η) /
            (1 - vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I) := by
  let A : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  let S : StronglyContinuousSemigroup ℝ := StronglyContinuousSemigroup.ofBounded A
  let b : ℝ := 1
  let τ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let γ : ℝ := 1
  let G : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ u v w ↦ (1 / 16 : ℝ) * (u + Real.sin v + Real.sin w)
  let G_hat : ℝ → ℝ → ℝ → ℝ → ℝ :=
    fun _ u v w ↦ (1 / 16 : ℝ) * (u + (1 / 2 : ℝ) * Real.sin v + (1 / 2 : ℝ) * Real.sin w)
  let F₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ x ↦ (1 / 4 : ℝ) * x
  let F₂ : ℝ → ℝ → ℝ → ℝ := fun _ _ x ↦ (1 / 16 : ℝ) * x
  let F_hat₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ x ↦ (1 / 8 : ℝ) * x
  let F_hat₂ : ℝ → ℝ → ℝ → ℝ := fun _ _ x ↦ (1 / 32 : ℝ) * x
  let I : Fin 1 → ℝ → ℝ := fun _ x ↦ (1 / 16 : ℝ) * Real.sin x
  let I_hat : Fin 1 → ℝ → ℝ := fun _ x ↦ (1 / 32 : ℝ) * Real.sin x
  let w₀ : ℝ := 1
  let w₀_hat : ℝ := 1 / 2
  let M : ℝ := 1
  let L_G : ℝ := 1 / 16
  let L_F₁ : ℝ := 1 / 4
  let L_F₂ : ℝ := 1 / 16
  let L_I : Fin 1 → ℝ := fun _ ↦ 1 / 16
  let L_G_hat : ℝ := 1 / 16
  let L_F_hat₁ : ℝ := 1 / 8
  let L_F_hat₂ : ℝ := 1 / 32
  let L_I_hat : Fin 1 → ℝ := fun _ ↦ 1 / 32
  let μ : ℝ := 3 / 16
  let η : ℝ := 1 / 32
  have hS_ne : S.realOperator 1 ≠ ContinuousLinearMap.id ℝ ℝ := by
    intro h
    have h1 := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) h
    have hval : S.realOperator 1 1 = Real.exp (-1) := by
      have hsmul : (1 : ℝ) • A = (-1 : ℝ) • (1 : ℝ →L[ℝ] ℝ) :=
        ContinuousLinearMap.ext fun x ↦ by simp [A]
      rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg A zero_le_one,
        hsmul, NormedSpace.exp_real_smul_one]
      simp
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simp only [hval, ContinuousLinearMap.id_apply] at h1
    linarith
  have hτ_mem : ∀ k : Fin 1, 0 < τ k ∧ τ k < b := fun _ ↦ by norm_num [τ, b]
  have hτ_mono : StrictMono τ := fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne
  have hM : ∀ t ∈ Set.Icc 0 b, ‖S.realOperator t‖ ≤ M := fun t ht ↦ by
    have hsmul : t • A = (-t) • (1 : ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.ext fun x ↦ by simp [A]
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A ht.1, hsmul]
    exact (TauCeti.norm_exp_smul_one_le ContinuousLinearMap.norm_id_le (-t)).trans
      (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
  have hG : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ) := by
    dsimp [G]; fun_prop
  have hG_hat : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ G_hat p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ) := by
    dsimp [G_hat]; fun_prop
  have hF_cont : ∀ c : ℝ, ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ c * p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ) := fun c ↦ by fun_prop
  have hsin_le : ∀ x y : ℝ, |Real.sin x - Real.sin y| ≤ |x - y| := fun x y ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (Real.hasDerivAt_sin z).hasDerivWithinAt)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one z)
      (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using h
  have hlin_lip : ∀ (c : ℝ), 0 ≤ c → ∀ u v : ℝ, |c * u - c * v| ≤ c * |u - v| :=
    fun c hc u v ↦ by rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  have hsin_lip : ∀ (c : ℝ), 0 ≤ c → ∀ u v : ℝ,
      |c * Real.sin u - c * Real.sin v| ≤ c * |u - v| := fun c hc u v ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hsin_le u v) hc
  have hG_lip : ∀ t ∈ Set.Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : ℝ,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖) := by
    intro _ _ v₁ v₂ v₃ w₁ w₂ w₃
    dsimp [G, L_G]
    rw [show (1 / 16 : ℝ) * (v₁ + Real.sin v₂ + Real.sin v₃) -
        (1 / 16 : ℝ) * (w₁ + Real.sin w₂ + Real.sin w₃) =
        (1 / 16 : ℝ) * ((v₁ - w₁) + (Real.sin v₂ - Real.sin w₂) + (Real.sin v₃ - Real.sin w₃)) by
      ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (hsin_le v₂ w₂)))
        (hsin_le v₃ w₃))) (by norm_num)
  have hG_hat_lip : ∀ t ∈ Set.Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : ℝ,
      ‖G_hat t v₁ v₂ v₃ - G_hat t w₁ w₂ w₃‖ ≤
        L_G_hat * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖) := by
    intro _ _ v₁ v₂ v₃ w₁ w₂ w₃
    dsimp [G_hat, L_G_hat]
    rw [show (1 / 16 : ℝ) * (v₁ + (1 / 2 : ℝ) * Real.sin v₂ + (1 / 2 : ℝ) * Real.sin v₃) -
        (1 / 16 : ℝ) * (w₁ + (1 / 2 : ℝ) * Real.sin w₂ + (1 / 2 : ℝ) * Real.sin w₃) =
        (1 / 16 : ℝ) * ((v₁ - w₁) + (1 / 2 : ℝ) * (Real.sin v₂ - Real.sin w₂) +
          (1 / 2 : ℝ) * (Real.sin v₃ - Real.sin w₃)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    have hhalf : ∀ x y : ℝ, |(1 / 2 : ℝ) * (Real.sin x - Real.sin y)| ≤ |x - y| := fun x y ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [hsin_le x y, abs_nonneg (x - y)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (hhalf v₂ w₂))) (hhalf v₃ w₃)))
      (by norm_num)
  have hsin_half : ∀ x y : ℝ, |Real.sin x - (1 / 2 : ℝ) * Real.sin y| ≤ 3 / 2 := fun x y ↦ by
    have hx := Real.abs_sin_le_one x
    have hy := Real.abs_sin_le_one y
    calc |Real.sin x - (1 / 2 : ℝ) * Real.sin y|
        ≤ |Real.sin x| + |(1 / 2 : ℝ) * Real.sin y| := abs_sub _ _
      _ = |Real.sin x| + (1 / 2 : ℝ) * |Real.sin y| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ 3 / 2 := by linarith
  have hμ : ∀ σ ∈ Set.Icc 0 b, ∀ u v₁ v₂ w₁ w₂ : ℝ,
      ‖G σ u v₁ w₁ - G_hat σ u v₂ w₂‖ ≤ μ := fun _ _ u v₁ v₂ w₁ w₂ ↦ by
    dsimp [G, G_hat, μ]
    rw [show (1 / 16 : ℝ) * (u + Real.sin v₁ + Real.sin w₁) -
        (1 / 16 : ℝ) * (u + (1 / 2 : ℝ) * Real.sin v₂ + (1 / 2 : ℝ) * Real.sin w₂) =
        (1 / 16 : ℝ) * ((Real.sin v₁ - (1 / 2 : ℝ) * Real.sin v₂) +
          (Real.sin w₁ - (1 / 2 : ℝ) * Real.sin w₂)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    linarith [(abs_add_le _ _).trans (add_le_add (hsin_half v₁ v₂) (hsin_half w₁ w₂))]
  have hη : ∀ k : Fin 1, ∀ u : ℝ, ‖I k u - I_hat k u‖ ≤ η := fun _ u ↦ by
    dsimp [I, I_hat, η]
    rw [show (1 / 16 : ℝ) * Real.sin u - (1 / 32 : ℝ) * Real.sin u = (1 / 32 : ℝ) * Real.sin u by
      ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)]
    linarith [Real.abs_sin_le_one u]
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_neg1 : 0 < Real.exp (-1) := Real.exp_pos _
  have hL_R_lt : vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I < 1 := by
    rw [vfiideContractionConst_def]; dsimp [M, L_G, L_F₁, L_F₂, b, γ, L_I]
    norm_num at hexp1 hexp_neg1 ⊢; nlinarith
  have hL_T_lt : vfiideContractionConst M L_G_hat L_F_hat₁ L_F_hat₂ b γ L_I_hat < 1 := by
    rw [vfiideContractionConst_def]; dsimp [M, L_G_hat, L_F_hat₁, L_F_hat₂, b, γ, L_I_hat]
    norm_num at hexp1 hexp_neg1 ⊢; nlinarith
  obtain ⟨hPicard_main, _, _⟩ := existsUnique_isVFIIDEMildSolution S b τ γ G F₁ F₂ I w₀
    hG (hF_cont (1 / 4)) (hF_cont (1 / 16)) zero_le_one hτ_mem hM one_pos
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    hG_lip (fun _ _ _ _ ↦ hlin_lip _ (by norm_num)) (fun _ _ _ _ ↦ hlin_lip _ (by norm_num))
    (fun _ ↦ hsin_lip _ (by norm_num)) hL_R_lt
  obtain ⟨w_star, v_star, hw_iff, hv_iff, _, _, hdist⟩ :=
    existsUnique_perturbed_and_bieleckiNorm_sub_le S b τ γ G G_hat F₁ F₂ F_hat₁ F_hat₂ I I_hat
      w₀ w₀_hat hG (hF_cont (1 / 4)) (hF_cont (1 / 16)) hG_hat (hF_cont (1 / 8)) (hF_cont (1 / 32))
      zero_le_one hτ_mem hM one_pos (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
      hG_lip (fun _ _ _ _ ↦ hlin_lip _ (by norm_num)) (fun _ _ _ _ ↦ hlin_lip _ (by norm_num))
      (fun _ ↦ hsin_lip _ (by norm_num)) hL_R_lt
      (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
      hG_hat_lip (fun _ _ _ _ ↦ hlin_lip _ (by norm_num)) (fun _ _ _ _ ↦ hlin_lip _ (by norm_num))
      (fun _ ↦ hsin_lip _ (by norm_num)) hL_T_lt hμ hη
  refine ⟨S, b, 1, τ, γ, G, G_hat, F₁, F₂, F_hat₁, F_hat₂, I, I_hat, w₀, w₀_hat,
    M, L_G, L_F₁, L_F₂, L_G_hat, L_F_hat₁, L_F_hat₂, μ, η, L_I, L_I_hat,
    hS_ne, one_pos, one_pos, hτ_mono, hτ_mem, one_pos, one_pos, hM,
    by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num,
    by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num,
    by norm_num, by norm_num, by norm_num, hL_R_lt, hL_T_lt,
    hG, hF_cont (1 / 4), hF_cont (1 / 16), zero_le_one, fun k ↦ (hτ_mem k).1, hPicard_main,
    w_star, v_star, hw_iff, hv_iff, hdist⟩

end Witness

end

end Papers.arxiv_1908_09545

end

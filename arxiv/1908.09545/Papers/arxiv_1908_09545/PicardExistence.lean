module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, "On the Nonlinear Impulsive
Volterra-Fredholm Integrodifferential Equations", arXiv:1908.09545 (staged 2019-08-26 source),
https://arxiv.org/abs/1908.09545. Original paper copyright (c) 2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, formalized, and repaired where noted in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1908_09545.MildSolutions

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Existence and Uniqueness of Mild Solutions via Bielecki Contraction

Formalization of Theorem 3.1 from Section 3 of Pallavi U. Shikhare, Kishor D.
Kucche, and J. Vanterler da C. Sousa, *On the Nonlinear Impulsive Volterra–Fredholm
Integrodifferential Equations* (`main.tex`, lines 221–316):

- `vfiideContractionConst` (`_def`, `_nonneg`): the Bielecki-weighted Picard contraction constant
  `L_R`.
- `vfiideOp_dist_le` and `contractingWith_vfiideOp`: Lipschitz contraction estimate for
  `vfiideOp` on `ImpulsivePB b τ γ X` under `(H1)–(H3)` when `vfiideContractionConst < 1`.
- `existsUnique_isVFIIDEMildSolution`, `existsUnique_isVFIIDEMildSolution_of_growthBound`, and
  `exists_bound_and_existsUnique_isVFIIDEMildSolution`: `IsPicardOperator` restriction on the
  closed affine slice `impulsiveInitialSlice b τ γ w₀`, existence and uniqueness in
  `ImpulsivePB b τ γ X`, and pointwise agreement on `[0, b]`.

## Main declarations

- `Papers.arxiv_1908_09545.vfiideContractionConst`, `vfiideContractionConst_def`,
  `vfiideContractionConst_nonneg`
- `Papers.arxiv_1908_09545.vfiideOp_dist_le`, `contractingWith_vfiideOp`
- `Papers.arxiv_1908_09545.existsUnique_isVFIIDEMildSolution`
- `Papers.arxiv_1908_09545.existsUnique_isVFIIDEMildSolution_of_growthBound`
- `Papers.arxiv_1908_09545.exists_bound_and_existsUnique_isVFIIDEMildSolution`

## Source correspondence

-  (Section 3, existence and uniqueness via Banach fixed point / Bielecki norm):
  `vfiideContractionConst`, `vfiideOp_dist_le`, `contractingWith_vfiideOp`, and
  `existsUnique_isVFIIDEMildSolution`.

## Formalization Notes

In `main.tex` (Section 3, lines 221–316):
- The hypotheses `(H1)–(H3)` require strict positivity of Lipschitz constants (`> 0`), whereas
  nonnegativity (`≥ 0`) suffices throughout.
- In the proof of  (line 252), the semigroup bound is written as global
  `‖T(τ)‖ ≤ M` for all `τ ≥ 0`, whereas Theorem  only yields exponential growth;
  all semigroup arguments in `vfiideEval` on `[0, b]` lie in `[0, b]`, so a uniform bound on
  `Set.Icc 0 b` (as supplied by `stronglyContinuousSemigroup_exists_norm_realOperator_le_on_Icc`
  or `StronglyContinuousSemigroup.HasGrowthBound`) suffices. Line 261 also writes a duplicate
  `L_{I_k}` factor that is corrected in line 263.
-/

public section

namespace Papers.arxiv_1908_09545

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

section ExistenceUniqueness

/-- Contraction constant `L_R` for the Bielecki-weighted Picard operator of a VFIIDE on `[0, b]`:
`(M * L_G / γ) * ((1 - exp (-γ * b)) * (1 + L_F₁ / γ) + L_F₂ * b * exp (γ * b)) +
  M * exp (γ * b) * ∑ k, L_I k`. -/
@[expose] def vfiideContractionConst (M L_G L_F₁ L_F₂ b γ : ℝ) {n : ℕ} (L_I : Fin n → ℝ) : ℝ :=
  (M * L_G / γ) *
      ((1 - Real.exp (-γ * b)) * (1 + L_F₁ / γ) + L_F₂ * b * Real.exp (γ * b)) +
    M * Real.exp (γ * b) * ∑ k : Fin n, L_I k

/-- Definitional formula for `vfiideContractionConst`. -/
theorem vfiideContractionConst_def (M L_G L_F₁ L_F₂ b γ : ℝ) {n : ℕ} (L_I : Fin n → ℝ) :
    vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I =
      (M * L_G / γ) *
          ((1 - Real.exp (-γ * b)) * (1 + L_F₁ / γ) + L_F₂ * b * Real.exp (γ * b)) +
        M * Real.exp (γ * b) * ∑ k : Fin n, L_I k :=
  rfl

/-- Nonnegativity of `vfiideContractionConst`. -/
theorem vfiideContractionConst_nonneg {M L_G L_F₁ L_F₂ b γ : ℝ} {n : ℕ} {L_I : Fin n → ℝ}
    (hM : 0 ≤ M) (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁) (hL_F₂ : 0 ≤ L_F₂) (hb : 0 ≤ b)
    (hγ : 0 ≤ γ) (hL_I : ∀ k : Fin n, 0 ≤ L_I k) :
    0 ≤ vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I := by
  rw [vfiideContractionConst_def]
  have h1 : 0 ≤ 1 - Real.exp (-γ * b) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) hb
  have h2 : 0 ≤ 1 + L_F₁ / γ := add_nonneg zero_le_one (div_nonneg hL_F₁ hγ)
  have h3 : 0 ≤ L_F₂ * b * Real.exp (γ * b) :=
    mul_nonneg (mul_nonneg hL_F₂ hb) (Real.exp_nonneg _)
  have h4 : 0 ≤ M * L_G / γ := div_nonneg (mul_nonneg hM hL_G) hγ
  have h5 : 0 ≤ M * Real.exp (γ * b) * ∑ k : Fin n, L_I k :=
    mul_nonneg (mul_nonneg hM (Real.exp_nonneg _)) (Finset.sum_nonneg fun k _ ↦ hL_I k)
  exact add_nonneg (mul_nonneg h4 (add_nonneg (mul_nonneg h1 h2) h3)) h5

private lemma intervalIntegral_exp_mul {γ s : ℝ} (hγ : γ ≠ 0) :
    (∫ x in (0 : ℝ)..s, Real.exp (γ * x)) = (Real.exp (γ * s) - 1) / γ := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.exp (γ * t) / γ) (Real.exp (γ * x)) x :=
    fun x ↦ by
      have hd := ((hasDerivAt_id x).const_mul γ).exp.div_const γ
      simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hγ] using hd
  have hint : IntervalIntegrable (fun x ↦ Real.exp (γ * x)) volume 0 s :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint]
  simp only [mul_zero, Real.exp_zero, sub_div]

private lemma intervalIntegrable_realOperator_vfiideForcing
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (b : ℝ) (G : ℝ → X → X → X → X)
    (F₁ F₂ : ℝ → ℝ → X → X) {w : ℝ → X}
    (hInt : IntegrableOn (vfiideForcing G F₁ F₂ b w) (Set.Icc 0 b))
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    IntervalIntegrable (fun σ ↦ S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b w σ))
      volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (stronglyContinuousSemigroup_integrableOn_realOperator_sub_Icc S hInt ht)

private lemma vfiideEval_sub_vfiideEval
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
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

private lemma norm_integral_lip_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b s γ L : ℝ} {n : ℕ} {τ : Fin n → ℝ} (F : ℝ → X → X)
    (w v : ImpulsivePB b τ γ X)
    (hs : s ∈ Set.Icc 0 b) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hF_w : IntervalIntegrable (fun ς ↦ F ς (w ς)) volume 0 s)
    (hF_v : IntervalIntegrable (fun ς ↦ F ς (v ς)) volume 0 s)
    (hF_lip : ∀ ς ∈ Set.Icc 0 s, ‖F ς (w ς) - F ς (v ς)‖ ≤ L * ‖w ς - v ς‖) :
    ‖(∫ ς in (0 : ℝ)..s, F ς (w ς)) - ∫ ς in (0 : ℝ)..s, F ς (v ς)‖ ≤
      (L / γ) * Real.exp (γ * s) * dist w v := by
  rw [← intervalIntegral.integral_sub hF_w hF_v]
  have h_rhs_int :
      IntervalIntegrable (fun ς ↦ L * dist w v * Real.exp (γ * ς)) volume 0 s :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 s
  have h2 := intervalIntegral.integral_mono_on hs.1 (hF_w.sub hF_v).norm h_rhs_int
    fun ς hς ↦ (hF_lip ς hς).trans (by
      have hςb : ς ∈ Set.Icc 0 b := Set.Icc_subset_Icc_right hs.2 hς
      have hpt : ‖w ς - v ς‖ ≤ Real.exp (γ * ς) * dist w v := by
        rw [dist_eq_norm, ← ImpulsivePB.sub_apply]
        exact (w - v).norm_apply_le_exp_mul_norm hςb
      exact (mul_le_mul_of_nonneg_left hpt hL).trans_eq (by ring))
  rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_mul hγ.ne'] at h2
  have hexp_le : (Real.exp (γ * s) - 1) / γ ≤ Real.exp (γ * s) / γ :=
    div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hγ.le
  have h3 : L * dist w v * ((Real.exp (γ * s) - 1) / γ) ≤
      (L / γ) * Real.exp (γ * s) * dist w v :=
    (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hL dist_nonneg)).trans_eq (by ring)
  exact (intervalIntegral.norm_integral_le_integral_norm hs.1).trans (h2.trans h3)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Bielecki-norm Lipschitz bound for `vfiideOp` under `(H1)–(H3)`. -/
theorem vfiideOp_dist_le (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (γ : ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀ : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    {M L_G L_F₁ L_F₂ : ℝ} {L_I : Fin n → ℝ}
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
    (w v : ImpulsivePB b τ γ X) :
    dist (vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ w)
        (vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ v) ≤
      vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I * dist w v := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hb⟩)
  have hLR_nn : 0 ≤ vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I :=
    vfiideContractionConst_nonneg hM_nn hL_G hL_F₁ hL_F₂ hb hγ.le hL_I
  rw [dist_eq_norm]
  refine ImpulsivePB.norm_le_of_forall_exp_mul
    (mul_nonneg hLR_nn dist_nonneg) fun t ht ↦ ?_
  rw [ImpulsivePB.sub_apply,
    vfiideOp_apply_of_mem _ _ _ _ _ _ _ _ _ _ _ _ _ ht,
    vfiideOp_apply_of_mem _ _ _ _ _ _ _ _ _ _ _ _ _ ht]
  have hw_int : IntegrableOn (vfiideForcing G F₁ F₂ b w) (Set.Icc 0 b) :=
    integrableOn_vfiideForcing hG hF₁ hF₂ w.toPC
  have hv_int : IntegrableOn (vfiideForcing G F₁ F₂ b v) (Set.Icc 0 b) :=
    integrableOn_vfiideForcing hG hF₁ hF₂ v.toPC
  have hS_w := intervalIntegrable_realOperator_vfiideForcing S b G F₁ F₂ hw_int ht
  have hS_v := intervalIntegrable_realOperator_vfiideForcing S b G F₁ F₂ hv_int ht
  have hdiff_eval :
      vfiideEval S b τ G F₁ F₂ I w₀ w t - vfiideEval S b τ G F₁ F₂ I w₀ v t =
        (∫ σ in (0 : ℝ)..t,
          S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b w σ - vfiideForcing G F₁ F₂ b v σ)) +
          ∑ k : Fin n with τ k < t,
            S.realOperator (t - τ k) (I k (w (τ k)) - I k (v (τ k))) := by
    rw [vfiideEval_sub_vfiideEval S b τ G G F₁ F₂ F₁ F₂ I I w₀ w₀ w v hS_w hS_v,
      sub_self, map_zero, zero_add]
  let φ : ℝ → ℝ := fun σ ↦ M * L_G * dist w v *
    (Real.exp (γ * σ) + (L_F₁ / γ) * Real.exp (γ * σ) + (L_F₂ / γ) * Real.exp (γ * b))
  have hφ_cont : Continuous φ := by fun_prop
  have h_integrand : ∀ σ ∈ Set.Icc 0 t,
      ‖S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b w σ - vfiideForcing G F₁ F₂ b v σ)‖ ≤
        φ σ := by
    intro σ hσ
    have hσb : σ ∈ Set.Icc 0 b := Set.Icc_subset_Icc_right ht.2 hσ
    have htσ : t - σ ∈ Set.Icc 0 b := ⟨sub_nonneg.mpr hσ.2, by linarith [hσ.1, ht.2]⟩
    have hF₁_w : IntervalIntegrable (fun ς ↦ F₁ σ ς (w ς)) volume 0 σ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
        ((integrableOn_comp_impulsivePC hF₁ w.toPC hσb).mono_set
          (Set.Icc_subset_Icc_right hσb.2))
    have hF₁_v : IntervalIntegrable (fun ς ↦ F₁ σ ς (v ς)) volume 0 σ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
        ((integrableOn_comp_impulsivePC hF₁ v.toPC hσb).mono_set
          (Set.Icc_subset_Icc_right hσb.2))
    have hF₂_w : IntervalIntegrable (fun ς ↦ F₂ σ ς (w ς)) volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
        (integrableOn_comp_impulsivePC hF₂ w.toPC hσb)
    have hF₂_v : IntervalIntegrable (fun ς ↦ F₂ σ ς (v ς)) volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
        (integrableOn_comp_impulsivePC hF₂ v.toPC hσb)
    have hterm1 : ‖w σ - v σ‖ ≤ Real.exp (γ * σ) * dist w v := by
      rw [dist_eq_norm, ← ImpulsivePB.sub_apply]
      exact (w - v).norm_apply_le_exp_mul_norm hσb
    have hterm2 := norm_integral_lip_le (F₁ σ) w v hσb hγ hL_F₁ hF₁_w hF₁_v
      fun ς hς ↦ hF₁_lip σ hσb ς (Set.Icc_subset_Icc_right hσb.2 hς) (w ς) (v ς)
    have hterm3 := norm_integral_lip_le (F₂ σ) w v (⟨hb, le_rfl⟩ : b ∈ Set.Icc 0 b) hγ hL_F₂
      hF₂_w hF₂_v fun ς hς ↦ hF₂_lip σ hσb ς hς (w ς) (v ς)
    have hforc_bd :
        ‖vfiideForcing G F₁ F₂ b w σ - vfiideForcing G F₁ F₂ b v σ‖ ≤ L_G * dist w v *
          (Real.exp (γ * σ) + (L_F₁ / γ) * Real.exp (γ * σ) +
            (L_F₂ / γ) * Real.exp (γ * b)) := by
      refine (hG_lip σ hσb _ _ _ _ _ _).trans ?_
      have hsum_le : ‖w σ - v σ‖ +
            ‖(∫ ς in (0 : ℝ)..σ, F₁ σ ς (w ς)) - ∫ ς in (0 : ℝ)..σ, F₁ σ ς (v ς)‖ +
            ‖(∫ ς in (0 : ℝ)..b, F₂ σ ς (w ς)) - ∫ ς in (0 : ℝ)..b, F₂ σ ς (v ς)‖ ≤
          dist w v * (Real.exp (γ * σ) + (L_F₁ / γ) * Real.exp (γ * σ) +
            (L_F₂ / γ) * Real.exp (γ * b)) := by linarith
      exact (mul_le_mul_of_nonneg_left hsum_le hL_G).trans_eq (by ring)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul (hM (t - σ) htσ) hforc_bd (norm_nonneg _) hM_nn).trans_eq (by dsimp [φ]; ring))
  have hint_bd :
      ‖∫ σ in (0 : ℝ)..t,
          S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b w σ - vfiideForcing G F₁ F₂ b v σ)‖ ≤
        M * L_G * dist w v *
          ((1 + L_F₁ / γ) * ((Real.exp (γ * t) - 1) / γ) + t * (L_F₂ / γ) * Real.exp (γ * b)) := by
    have hS_diff : IntervalIntegrable
        (fun σ ↦ S.realOperator (t - σ)
          (vfiideForcing G F₁ F₂ b w σ - vfiideForcing G F₁ F₂ b v σ))
        volume 0 t := by
      simp_rw [map_sub]
      exact hS_w.sub hS_v
    have h2 := intervalIntegral.integral_mono_on ht.1 hS_diff.norm
      (hφ_cont.intervalIntegrable 0 t) h_integrand
    have h_int_φ : (∫ σ in (0 : ℝ)..t, φ σ) = M * L_G * dist w v *
        ((1 + L_F₁ / γ) * ((Real.exp (γ * t) - 1) / γ) + t * (L_F₂ / γ) * Real.exp (γ * b)) := by
      have hc1 : IntervalIntegrable (fun σ ↦ Real.exp (γ * σ)) volume 0 t :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
      have hc2 : IntervalIntegrable (fun σ ↦ (L_F₁ / γ) * Real.exp (γ * σ))
          volume 0 t :=
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
      simp only [φ, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_add (hc1.add hc2) intervalIntegrable_const,
        intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, intervalIntegral_exp_mul hγ.ne', sub_zero, smul_eq_mul]
      ring
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans (h2.trans_eq h_int_φ)
  have hsum_bd :
      ‖∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I k (w (τ k)) - I k (v (τ k)))‖ ≤
        M * Real.exp (γ * b) * (∑ k : Fin n, L_I k) * dist w v := by
    refine (norm_sum_le _ _).trans ?_
    have hterm :
        (∑ k : Fin n with τ k < t, ‖S.realOperator (t - τ k) (I k (w (τ k)) - I k (v (τ k)))‖) ≤
          ∑ k : Fin n with τ k < t, M * Real.exp (γ * b) * L_I k * dist w v := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkt : τ k < t := (Finset.mem_filter.mp hk).2
      have hk_mem : τ k ∈ Set.Icc 0 b := ⟨(hτ k).1.le, (hτ k).2.le⟩
      have htk_mem : t - τ k ∈ Set.Icc 0 b :=
        ⟨sub_nonneg.mpr hkt.le, by linarith [(hτ k).1, ht.2]⟩
      have hI_k : ‖I k (w (τ k)) - I k (v (τ k))‖ ≤ L_I k * (Real.exp (γ * τ k) * dist w v) := by
        refine (hI_lip k (w (τ k)) (v (τ k))).trans ?_
        rw [dist_eq_norm, ← ImpulsivePB.sub_apply]
        exact mul_le_mul_of_nonneg_left ((w - v).norm_apply_le_exp_mul_norm hk_mem) (hL_I k)
      have hexp_k : Real.exp (γ * τ k) ≤ Real.exp (γ * b) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hτ k).2.le hγ.le)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      calc ‖S.realOperator (t - τ k)‖ * ‖I k (w (τ k)) - I k (v (τ k))‖
          ≤ M * (L_I k * (Real.exp (γ * τ k) * dist w v)) :=
            mul_le_mul (hM (t - τ k) htk_mem) hI_k (norm_nonneg _) hM_nn
        _ ≤ M * (L_I k * (Real.exp (γ * b) * dist w v)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp_k dist_nonneg) (hL_I k)) hM_nn
        _ = M * Real.exp (γ * b) * L_I k * dist w v := by ring
    refine hterm.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun k _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg hM_nn (Real.exp_nonneg _)) (hL_I k))
        dist_nonneg).trans_eq ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hnorm_total :
      ‖vfiideEval S b τ G F₁ F₂ I w₀ w t - vfiideEval S b τ G F₁ F₂ I w₀ v t‖ ≤
        M * L_G * dist w v *
          ((1 + L_F₁ / γ) * ((Real.exp (γ * t) - 1) / γ) + t * (L_F₂ / γ) * Real.exp (γ * b)) +
          M * Real.exp (γ * b) * (∑ k : Fin n, L_I k) * dist w v := by
    rw [hdiff_eval]; exact (norm_add_le _ _).trans (add_le_add hint_bd hsum_bd)
  have hexp_neg_le_one : Real.exp (-γ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) ht.1)
  have hmul_exp1 : Real.exp (-γ * t) * ((Real.exp (γ * t) - 1) / γ) ≤
      (1 - Real.exp (-γ * b)) / γ := by
    have heq : Real.exp (-γ * t) * ((Real.exp (γ * t) - 1) / γ) = (1 - Real.exp (-γ * t)) / γ := by
      rw [mul_div_assoc', mul_sub, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    rw [heq]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) 1) hγ.le
  have hmul_exp2 : Real.exp (-γ * t) * (t * (L_F₂ / γ) * Real.exp (γ * b)) ≤
      b * (L_F₂ / γ) * Real.exp (γ * b) := by
    have hcoeff : 0 ≤ (L_F₂ / γ) * Real.exp (γ * b) :=
      mul_nonneg (div_nonneg hL_F₂ hγ.le) (Real.exp_nonneg _)
    calc Real.exp (-γ * t) * (t * (L_F₂ / γ) * Real.exp (γ * b))
        ≤ 1 * (t * (L_F₂ / γ) * Real.exp (γ * b)) :=
          mul_le_mul_of_nonneg_right hexp_neg_le_one (by
            rw [mul_assoc]; exact mul_nonneg ht.1 hcoeff)
      _ ≤ b * (L_F₂ / γ) * Real.exp (γ * b) := by
          rw [one_mul, mul_assoc]; exact (mul_le_mul_of_nonneg_right ht.2 hcoeff).trans_eq (by ring)
  have hmul_sum : Real.exp (-γ * t) * (M * Real.exp (γ * b) * (∑ k : Fin n, L_I k) * dist w v) ≤
      M * Real.exp (γ * b) * (∑ k : Fin n, L_I k) * dist w v :=
    mul_le_of_le_one_left (mul_nonneg (mul_nonneg (mul_nonneg hM_nn (Real.exp_nonneg _))
      (Finset.sum_nonneg fun k _ ↦ hL_I k)) dist_nonneg) hexp_neg_le_one
  calc Real.exp (-γ * t) *
        ‖vfiideEval S b τ G F₁ F₂ I w₀ w t - vfiideEval S b τ G F₁ F₂ I w₀ v t‖
      ≤ Real.exp (-γ * t) *
          (M * L_G * dist w v *
            ((1 + L_F₁ / γ) * ((Real.exp (γ * t) - 1) / γ) + t * (L_F₂ / γ) * Real.exp (γ * b)) +
            M * Real.exp (γ * b) * (∑ k : Fin n, L_I k) * dist w v) :=
        mul_le_mul_of_nonneg_left hnorm_total (Real.exp_nonneg _)
    _ = M * L_G * dist w v * ((1 + L_F₁ / γ) * (Real.exp (-γ * t) * ((Real.exp (γ * t) - 1) / γ))
          + Real.exp (-γ * t) * (t * (L_F₂ / γ) * Real.exp (γ * b))) +
          Real.exp (-γ * t) * (M * Real.exp (γ * b) * (∑ k : Fin n, L_I k) * dist w v) := by ring
    _ ≤ M * L_G * dist w v * ((1 + L_F₁ / γ) * ((1 - Real.exp (-γ * b)) / γ) +
          b * (L_F₂ / γ) * Real.exp (γ * b)) +
          M * Real.exp (γ * b) * (∑ k : Fin n, L_I k) * dist w v :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hmul_exp1 (add_nonneg zero_le_one (div_nonneg hL_F₁ hγ.le)))
          hmul_exp2) (mul_nonneg (mul_nonneg hM_nn hL_G) dist_nonneg)) hmul_sum
    _ = vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I * dist w v := by
        rw [vfiideContractionConst_def]; ring

/-- Whenever `vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I < 1`, `vfiideOp` is a
`ContractingWith` operator on `ImpulsivePB b τ γ X`. -/
theorem contractingWith_vfiideOp (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ}
    (τ : Fin n → ℝ) (γ : ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X)
    (I : Fin n → X → X) (w₀ : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    {M L_G L_F₁ L_F₂ : ℝ} {L_I : Fin n → ℝ}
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
    (hL_lt : vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I < 1) :
    ContractingWith
      ⟨vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I,
        vfiideContractionConst_nonneg
          ((norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hb⟩))
          hL_G hL_F₁ hL_F₂ hb hγ.le hL_I⟩
      (vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂) :=
  ⟨NNReal.coe_lt_coe.mp hL_lt,
    lipschitzWith_iff_dist_le_mul.mpr
      (vfiideOp_dist_le S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ hM hγ hL_G hL_F₁ hL_F₂ hL_I
        hG_lip hF₁_lip hF₂_lip hI_lip)⟩

/-- **Existence and uniqueness of mild solutions via Banach fixed point and Bielecki norms.**
Under `(H1)–(H3)` and the contraction condition `L_R < 1`:
1. `vfiideOp` restricts to an `IsPicardOperator` on `impulsiveInitialSlice b τ γ w₀`;
2. there exists a unique `w : ImpulsivePB b τ γ X` satisfying `IsVFIIDEMildSolution`;
3. any two mild solutions `w₁, w₂ : ℝ → X` agree pointwise on `[0, b]`. -/
theorem existsUnique_isVFIIDEMildSolution (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ}
    (τ : Fin n → ℝ) (γ : ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X)
    (I : Fin n → X → X) (w₀ : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    {M L_G L_F₁ L_F₂ : ℝ} {L_I : Fin n → ℝ}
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
    (hL_lt : vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I < 1) :
    IsPicardOperator
        ((vfiideOp_mapsTo_impulsiveInitialSlice S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb
          fun k ↦ (hτ k).1).restrict _ _ _) ∧
      (∃! w : ImpulsivePB b τ γ X, IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w) ∧
      (∀ w₁ w₂ : ℝ → X,
        IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w₁ →
        IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w₂ →
        Set.EqOn w₁ w₂ (Set.Icc 0 b)) := by
  have hContr := contractingWith_vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ hM hγ
    hL_G hL_F₁ hL_F₂ hL_I hG_lip hF₁_lip hF₂_lip hI_lip hL_lt
  have hτ_pos : ∀ k : Fin n, 0 < τ k := fun k ↦ (hτ k).1
  have hτ_nn : ∀ k : Fin n, 0 ≤ τ k := fun k ↦ (hτ k).1.le
  have hm := vfiideOp_mapsTo_impulsiveInitialSlice S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ_pos
  have hPicard : IsPicardOperator (hm.restrict _ _ _) := by
    have : CompleteSpace (impulsiveInitialSlice b τ γ w₀) :=
      (isComplete_impulsiveInitialSlice w₀).completeSpace_coe
    have : Nonempty (impulsiveInitialSlice b τ γ w₀) :=
      (nonempty_impulsiveInitialSlice hb w₀).to_subtype
    have hContr_sub : ContractingWith
        ⟨vfiideContractionConst M L_G L_F₁ L_F₂ b γ L_I,
          vfiideContractionConst_nonneg
            ((norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hb⟩))
            hL_G hL_F₁ hL_F₂ hb hγ.le hL_I⟩
        (hm.restrict _ _ _) :=
      ⟨hContr.1, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ hContr.2.dist_le_mul x.1 y.1⟩
    exact IsPicardOperator.of_contractingWith hContr_sub
  have huniqPB : ∃! w : ImpulsivePB b τ γ X,
      IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w := by
    refine ⟨hContr.fixedPoint _, ?_, fun w hw ↦ ?_⟩
    · dsimp only
      rw [isVFIIDEMildSolution_iff_vfiideOp_eq S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ_pos]
      exact hContr.fixedPoint_isFixedPt
    · dsimp only at hw
      rw [isVFIIDEMildSolution_iff_vfiideOp_eq S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ_pos] at hw
      exact hContr.fixedPoint_unique hw
  refine ⟨hPicard, huniqPB, fun w₁ w₂ hw₁ hw₂ ↦ ?_⟩
  have hp₁ : vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ (hw₁.toImpulsivePB γ) =
      hw₁.toImpulsivePB γ :=
    (isVFIIDEMildSolution_iff_vfiideOp_eq S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ_pos _).mp
      (hw₁.isVFIIDEMildSolution_toImpulsivePB γ hb hτ_nn)
  have hp₂ : vfiideOp S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ (hw₂.toImpulsivePB γ) =
      hw₂.toImpulsivePB γ :=
    (isVFIIDEMildSolution_iff_vfiideOp_eq S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ_pos _).mp
      (hw₂.isVFIIDEMildSolution_toImpulsivePB γ hb hτ_nn)
  have heqPB : hw₁.toImpulsivePB γ = hw₂.toImpulsivePB γ :=
    (hContr.fixedPoint_unique hp₁).trans (hContr.fixedPoint_unique hp₂).symm
  intro t ht
  calc w₁ t = hw₁.toImpulsivePB γ t := (hw₁.toImpulsivePB_eqOn γ ht).symm
    _ = hw₂.toImpulsivePB γ t := by rw [heqPB]
    _ = w₂ t := hw₂.toImpulsivePB_eqOn γ ht

/-- Existence and uniqueness of mild solutions derived directly from an exponential growth bound
`S.HasGrowthBound ω M` with `ω ≥ 0` and contraction constant evaluated at `M * Real.exp (ω * b)`. -/
theorem existsUnique_isVFIIDEMildSolution_of_growthBound
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀ : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    {ω M L_G L_F₁ L_F₂ : ℝ} {L_I : Fin n → ℝ}
    (hω : 0 ≤ ω) (hb_growth : S.HasGrowthBound ω M)
    (hb : 0 ≤ b) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b) (hγ : 0 < γ)
    (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁) (hL_F₂ : 0 ≤ L_F₂) (hL_I : ∀ k : Fin n, 0 ≤ L_I k)
    (hG_lip : ∀ t ∈ Set.Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hF₁_lip : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ u v : X,
      ‖F₁ t σ u - F₁ t σ v‖ ≤ L_F₁ * ‖u - v‖)
    (hF₂_lip : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ u v : X,
      ‖F₂ t σ u - F₂ t σ v‖ ≤ L_F₂ * ‖u - v‖)
    (hI_lip : ∀ k : Fin n, ∀ u v : X, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖)
    (hL_lt : vfiideContractionConst (M * Real.exp (ω * b)) L_G L_F₁ L_F₂ b γ L_I < 1) :
    IsPicardOperator
        ((vfiideOp_mapsTo_impulsiveInitialSlice S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb
          fun k ↦ (hτ k).1).restrict _ _ _) ∧
      (∃! w : ImpulsivePB b τ γ X, IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w) ∧
      (∀ w₁ w₂ : ℝ → X,
        IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w₁ →
        IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w₂ →
        Set.EqOn w₁ w₂ (Set.Icc 0 b)) := by
  have hM_bound : ∀ t ∈ Set.Icc 0 b, ‖S.realOperator t‖ ≤ M * Real.exp (ω * b) := fun t ht ↦
    (hb_growth.bound t ht.1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hω))
        (zero_le_one.trans hb_growth.one_le))
  exact existsUnique_isVFIIDEMildSolution S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂ hb hτ hM_bound hγ
    hL_G hL_F₁ hL_F₂ hL_I hG_lip hF₁_lip hF₂_lip hI_lip hL_lt

/-- Existence of a semigroup norm bound `M ≥ 1` on `[0, b]` (via
`stronglyContinuousSemigroup_exists_norm_realOperator_le_on_Icc`) and an exponential weight `γ > 0`
yielding a unique mild solution in the state-independent Fredholm/impulse case (`L_F₂ = 0`,
`L_I = 0`). -/
theorem exists_bound_and_existsUnique_isVFIIDEMildSolution
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀ : X)
    (hG : ContinuousOn (fun p : ℝ × X × X × X ↦ G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Icc 0 b ×ˢ Set.univ))
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    {L_G L_F₁ : ℝ} (hb : 0 ≤ b) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁)
    (hG_lip : ∀ t ∈ Set.Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hF₁_lip : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ u v : X,
      ‖F₁ t σ u - F₁ t σ v‖ ≤ L_F₁ * ‖u - v‖)
    (hF₂_const : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ u v : X, F₂ t σ u = F₂ t σ v)
    (hI_const : ∀ k : Fin n, ∀ u v : X, I k u = I k v) :
    ∃ (M γ : ℝ), 1 ≤ M ∧ 0 < γ ∧ (∀ t ∈ Set.Icc 0 b, ‖S.realOperator t‖ ≤ M) ∧
      vfiideContractionConst M L_G L_F₁ 0 b γ (fun _ : Fin n ↦ 0) < 1 ∧
      (∃! w : ImpulsivePB b τ γ X, IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w) := by
  obtain ⟨M, hM1, hM⟩ := stronglyContinuousSemigroup_exists_norm_realOperator_le_on_Icc S b hb
  let γ : ℝ := max 1 (2 * M * L_G * (1 + L_F₁) + 1)
  have hγ_ge_one : 1 ≤ γ := le_max_left _ _
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ_ge_one
  have hM_nn : 0 ≤ M := zero_le_one.trans hM1
  have hL_lt : vfiideContractionConst M L_G L_F₁ 0 b γ (fun _ : Fin n ↦ 0) < 1 := by
    rw [vfiideContractionConst_def]
    simp only [zero_mul, add_zero, Finset.sum_const_zero, mul_zero]
    have hexp_le : 1 - Real.exp (-γ * b) ≤ 1 := by linarith [Real.exp_pos (-γ * b)]
    have h1LF_le : 1 + L_F₁ / γ ≤ 1 + L_F₁ := by linarith [div_le_self hL_F₁ hγ_ge_one]
    have hprod_le : (M * L_G / γ) * ((1 - Real.exp (-γ * b)) * (1 + L_F₁ / γ)) ≤
        M * L_G * (1 + L_F₁) / γ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul hexp_le h1LF_le
        (add_nonneg zero_le_one (div_nonneg hL_F₁ hγ_pos.le)) zero_le_one)
        (div_nonneg (mul_nonneg hM_nn hL_G) hγ_pos.le)).trans_eq (by ring)
    have hlt_half : M * L_G * (1 + L_F₁) / γ < 1 := by
      rw [div_lt_one hγ_pos]
      have h2 : 2 * M * L_G * (1 + L_F₁) + 1 ≤ γ := le_max_right _ _
      have hprod_nn : 0 ≤ M * L_G * (1 + L_F₁) :=
        mul_nonneg (mul_nonneg hM_nn hL_G) (by linarith)
      linarith
    exact hprod_le.trans_lt hlt_half
  have hF₂_lip : ∀ t ∈ Set.Icc 0 b, ∀ σ ∈ Set.Icc 0 b, ∀ u v : X,
      ‖F₂ t σ u - F₂ t σ v‖ ≤ 0 * ‖u - v‖ := fun t ht σ hσ u v ↦ by
    rw [hF₂_const t ht σ hσ u v, sub_self, norm_zero, zero_mul]
  have hI_lip : ∀ k : Fin n, ∀ u v : X, ‖I k u - I k v‖ ≤ (0 : ℝ) * ‖u - v‖ := fun k u v ↦ by
    rw [hI_const k u v, sub_self, norm_zero, zero_mul]
  obtain ⟨_, huniq, _⟩ := existsUnique_isVFIIDEMildSolution S b τ γ G F₁ F₂ I w₀ hG hF₁ hF₂
    hb hτ hM hγ_pos hL_G hL_F₁ le_rfl (fun _ ↦ le_rfl) hG_lip hF₁_lip hF₂_lip hI_lip hL_lt
  exact ⟨M, γ, hM1, hγ_pos, hM, hL_lt, huniq⟩

end ExistenceUniqueness

end

end Papers.arxiv_1908_09545

end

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
public import Papers.arxiv_1908_09545.MildSolutions

/-!
# Continuous Data Dependence via Impulsive Grönwall Inequality

Formalization of Theorem 6.1 from Section 6 of Pallavi U. Shikhare, Kishor D.
Kucche, and J. Vanterler da C. Sousa, *On the Nonlinear Impulsive Volterra–Fredholm
Integrodifferential Equations* (`main.tex`, lines 464–526):

- `vfiide_chebyshevNorm_sub_le_of_isMildSolution`: continuous data dependence in the Chebyshev
  norm via `impulsive_gronwall_Icc`, avoiding any Lipschitz assumptions on
  `F₁, F₂, F_hat₁, F_hat₂` or `G_hat`.
- `vfiide_bieleckiNorm_sub_le_of_gronwall`: Bielecki-norm (`0 ≤ γ`) consequence matching the
  exponential factor in .

## Main declarations

- `Papers.arxiv_1908_09545.vfiide_chebyshevNorm_sub_le_of_isMildSolution`
- `Papers.arxiv_1908_09545.vfiide_bieleckiNorm_sub_le_of_gronwall`

## Source correspondence

-  (Section 6, Theorem 6.1, lines 464–526):
  `vfiide_chebyshevNorm_sub_le_of_isMildSolution` and `vfiide_bieleckiNorm_sub_le_of_gronwall`.

## Formalization Notes

In `main.tex` (Section 6, , lines 464–526):
- Splitting `G(σ, w(σ), V₁, V₂) - G_hat(σ, v(σ), V̂₁, V̂₂)` at `(v(σ), V₁, V₂)` yields a direct
  reduction to `impulsive_gronwall_Icc` without needing `(H2)` (lines 484–492).
- Lines 509, 511, and 519 have typographical slips (`∏_{0<τ_k<0}`, a missing opening parenthesis,
  and `PC` written for `PB`), corrected in `vfiide_bieleckiNorm_sub_le_of_gronwall`.
-/

public section

namespace Papers.arxiv_1908_09545

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

section ImpulsiveGronwallDataDependence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma intervalIntegrable_realOperator_sub
    (S : StronglyContinuousSemigroup X) {g : ℝ → X} {b t : ℝ}
    (hg : IntegrableOn g (Set.Icc 0 b)) (ht : t ∈ Set.Icc 0 b) :
    IntervalIntegrable (fun σ ↦ S.realOperator (t - σ) (g σ)) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (stronglyContinuousSemigroup_integrableOn_realOperator_sub_Icc S hg ht)

omit [CompleteSpace X] in
private lemma vfiideEval_sub_vfiideEval
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (G₁ G₂ : ℝ → X → X → X → X) (F₁ F₂ F₃ F₄ : ℝ → ℝ → X → X)
    (I₁ I₂ : Fin n → X → X) (w₀ w₁ : X) (u₁ u₂ : ℝ → X) {t : ℝ}
    (hS₁ : IntervalIntegrable
      (fun σ ↦ S.realOperator (t - σ) (vfiideForcing G₁ F₁ F₂ b u₁ σ)) volume 0 t)
    (hS₂ : IntervalIntegrable
      (fun σ ↦ S.realOperator (t - σ) (vfiideForcing G₂ F₃ F₄ b u₂ σ)) volume 0 t) :
    vfiideEval S b τ G₁ F₁ F₂ I₁ w₀ u₁ t - vfiideEval S b τ G₂ F₃ F₄ I₂ w₁ u₂ t =
      S.realOperator t (w₀ - w₁) +
        (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ)
          (vfiideForcing G₁ F₁ F₂ b u₁ σ - vfiideForcing G₂ F₃ F₄ b u₂ σ)) +
        ∑ k : Fin n with τ k < t,
          S.realOperator (t - τ k) (I₁ k (u₁ (τ k)) - I₂ k (u₂ (τ k))) := by
  rw [vfiideEval_def, vfiideEval_def]
  have hint : (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (vfiideForcing G₁ F₁ F₂ b u₁ σ)) -
      (∫ σ in (0 : ℝ)..t, S.realOperator (t - σ) (vfiideForcing G₂ F₃ F₄ b u₂ σ)) =
      ∫ σ in (0 : ℝ)..t, S.realOperator (t - σ)
        (vfiideForcing G₁ F₁ F₂ b u₁ σ - vfiideForcing G₂ F₃ F₄ b u₂ σ) := by
    rw [← intervalIntegral.integral_sub hS₁ hS₂]
    exact intervalIntegral.integral_congr fun σ _ ↦ (map_sub _ _ _).symm
  have hsum : (∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I₁ k (u₁ (τ k)))) -
      (∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I₂ k (u₂ (τ k)))) =
      ∑ k : Fin n with τ k < t, S.realOperator (t - τ k) (I₁ k (u₁ (τ k)) - I₂ k (u₂ (τ k))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ (map_sub _ _ _).symm
  rw [← hint, ← hsum, map_sub]; abel

private lemma dataDependence_const_nonneg {n : ℕ} {M d₀ b μ η : ℝ}
    (hM_nn : 0 ≤ M) (hd₀ : 0 ≤ d₀) (hb : 0 ≤ b) (hμ_nn : 0 ≤ μ)
    (hη_pos : 0 < n → 0 ≤ η) : 0 ≤ M * d₀ + b * M * μ + (n : ℝ) * M * η := by
  have h1 := add_nonneg (mul_nonneg hM_nn hd₀) (mul_nonneg (mul_nonneg hb hM_nn) hμ_nn)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h1
  · exact add_nonneg h1 (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hM_nn) (hη_pos hn))

/-- **Continuous data dependence in the Chebyshev norm via impulsive Grönwall.**
Splitting `G(σ, w(σ), V₁, V₂) - G_hat(σ, v(σ), V̂₁, V̂₂)` at `(v(σ), V₁, V₂)` yields a direct
reduction to `impulsive_gronwall_Icc`, avoiding any Lipschitz hypotheses on
`F₁, F₂, F_hat₁, F_hat₂` or `G_hat`. -/
theorem vfiide_chebyshevNorm_sub_le_of_isMildSolution
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (G G_hat : ℝ → X → X → X → X) (F₁ F₂ F_hat₁ F_hat₂ : ℝ → ℝ → X → X)
    (I I_hat : Fin n → X → X) (w₀ w₀_hat : X) {M L_G μ η : ℝ} {L_I : Fin n → ℝ}
    (hb : 0 ≤ b) (hτ_mono : StrictMono τ) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hM : ∀ t ∈ Icc 0 b, ‖S.realOperator t‖ ≤ M) (hL_G : 0 ≤ L_G) (hL_I : ∀ k : Fin n, 0 ≤ L_I k)
    (hG_lip : ∀ t ∈ Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hI_lip : ∀ k : Fin n, ∀ u v : X, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖)
    {w v : ℝ → X} (hw_sol : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w)
    (hv_sol : IsVFIIDEMildSolution S b τ G_hat F_hat₁ F_hat₂ I_hat w₀_hat v)
    (hInt : IntegrableOn (vfiideForcing G F₁ F₂ b w) (Icc 0 b))
    (hInt_hat : IntegrableOn (vfiideForcing G_hat F_hat₁ F_hat₂ b v) (Icc 0 b))
    (hμ : ∀ σ ∈ Icc 0 b, ∀ u v₁ v₂ w₁ w₂ : X, ‖G σ u v₁ w₁ - G_hat σ u v₂ w₂‖ ≤ μ)
    (hη : ∀ k : Fin n, ∀ u : X, ‖I k u - I_hat k u‖ ≤ η) :
    ‖hw_sol.toImpulsivePC - hv_sol.toImpulsivePC‖ ≤ (M * ‖w₀ - w₀_hat‖ + b * M * μ +
      (n : ℝ) * M * η) * (∏ k : Fin n, (1 + M * L_I k)) * Real.exp (M * L_G * b) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hb⟩)
  have hμ_nn : 0 ≤ μ := (norm_nonneg _).trans (hμ 0 ⟨le_rfl, hb⟩ 0 0 0 0 0)
  let A : ℝ := M * ‖w₀ - w₀_hat‖ + b * M * μ + (n : ℝ) * M * η
  have hA_nn : 0 ≤ A := dataDependence_const_nonneg hM_nn (norm_nonneg _) hb hμ_nn
    fun hn ↦ (norm_nonneg _).trans (hη ⟨0, hn⟩ 0)
  let u : ℝ → ℝ := fun t ↦ ‖hw_sol.toImpulsivePC t - hv_sol.toImpulsivePC t‖
  have hu_pc : IsImpulsiveContOn (Set.Icc 0 b) (Set.range τ) u := by
    simpa [u] using (hw_sol.toImpulsivePC - hv_sol.toImpulsivePC).isImpulsiveContOn.norm
  have hu_eq : ∀ t ∈ Set.Icc 0 b, u t = ‖w t - v t‖ := fun t ht ↦ by
    simp only [u, hw_sol.toImpulsivePC_eqOn ht, hv_sol.toImpulsivePC_eqOn ht]
  have hu_int : IntegrableOn u (Set.Icc 0 b) :=
    hu_pc.integrableOn_Icc ((Set.countable_range τ).mono Set.inter_subset_left)
  have hle : ∀ t ∈ Set.Icc 0 b, u t ≤ A + (∫ σ in (0 : ℝ)..t, (M * L_G) * u σ) +
      ∑ k : Fin n with τ k < t, (M * L_I k) * u (τ k) := by
    intro t ht; have hSw := intervalIntegrable_realOperator_sub S hInt ht
    have hSv := intervalIntegrable_realOperator_sub S hInt_hat ht
    have hSubInt : IntervalIntegrable (fun σ ↦ S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b w σ
        - vfiideForcing G_hat F_hat₁ F_hat₂ b v σ)) volume 0 t := by
      simp_rw [map_sub]; exact hSw.sub hSv
    have hb0 := (ContinuousLinearMap.le_opNorm (S.realOperator t) (w₀ - w₀_hat)).trans
      (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
    have hforcing_pt : ∀ σ ∈ Set.Icc 0 t, ‖S.realOperator (t - σ)
        (vfiideForcing G F₁ F₂ b w σ - vfiideForcing G_hat F_hat₁ F_hat₂ b v σ)‖ ≤
          M * μ + (M * L_G) * u σ := by
      intro σ hσ; have hσb := Set.Icc_subset_Icc_right ht.2 hσ
      let V₁ := ∫ ς in (0 : ℝ)..σ, F₁ σ ς (w ς); let V₂ := ∫ ς in (0 : ℝ)..b, F₂ σ ς (w ς)
      let Vh₁ := ∫ ς in (0 : ℝ)..σ, F_hat₁ σ ς (v ς); let Vh₂ := ∫ ς in (0 : ℝ)..b, F_hat₂ σ ς (v ς)
      have hG1 : ‖G σ (w σ) V₁ V₂ - G σ (v σ) V₁ V₂‖ ≤ L_G * u σ := by
        simpa [sub_self, norm_zero, add_zero, hu_eq σ hσb] using
          hG_lip σ hσb (w σ) V₁ V₂ (v σ) V₁ V₂
      have hdiff : ‖vfiideForcing G F₁ F₂ b w σ - vfiideForcing G_hat F_hat₁ F_hat₂ b v σ‖ ≤
          μ + L_G * u σ := by
        rw [vfiideForcing_apply, vfiideForcing_apply]
        linarith [norm_sub_le_norm_sub_add_norm_sub (G σ (w σ) V₁ V₂) (G σ (v σ) V₁ V₂)
          (G_hat σ (v σ) Vh₁ Vh₂), hμ σ hσb (v σ) V₁ Vh₁ V₂ Vh₂]
      exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hM (t - σ)
        ⟨sub_nonneg.mpr hσ.2, by linarith [hσ.1, ht.2]⟩) hdiff (norm_nonneg _) hM_nn).trans_eq
        (by ring))
    have hu_t_int := ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hu_int.mono_set (Icc_subset_Icc_right ht.2))).const_mul (M * L_G)
    have hint_bd : ‖∫ σ in (0 : ℝ)..t, S.realOperator (t - σ)
          (vfiideForcing G F₁ F₂ b w σ - vfiideForcing G_hat F_hat₁ F_hat₂ b v σ)‖ ≤
        b * M * μ + ∫ σ in (0 : ℝ)..t, (M * L_G) * u σ := by
      have hmono := intervalIntegral.integral_mono_on ht.1 hSubInt.norm
        (intervalIntegrable_const.add hu_t_int) hforcing_pt
      rw [intervalIntegral.integral_add intervalIntegrable_const hu_t_int,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      exact ((intervalIntegral.norm_integral_le_integral_norm ht.1).trans hmono).trans
        (add_le_add ((mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hM_nn hμ_nn)).trans_eq (by ring))
          le_rfl)
    have hsum_bd : ‖∑ k : Fin n with τ k < t,
          S.realOperator (t - τ k) (I k (w (τ k)) - I_hat k (v (τ k)))‖ ≤
        (n : ℝ) * M * η + ∑ k : Fin n with τ k < t, (M * L_I k) * u (τ k) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : (∑ k : Fin n with τ k < t,
            ‖S.realOperator (t - τ k) (I k (w (τ k)) - I_hat k (v (τ k)))‖) ≤
          ∑ k : Fin n with τ k < t, (M * η + (M * L_I k) * u (τ k)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hI1 : ‖I k (w (τ k)) - I k (v (τ k))‖ ≤ L_I k * u (τ k) := by
          rw [hu_eq (τ k) ⟨(hτ k).1.le, (hτ k).2.le⟩]; exact hI_lip k (w (τ k)) (v (τ k))
        have hIdiff : ‖I k (w (τ k)) - I_hat k (v (τ k))‖ ≤ η + L_I k * u (τ k) := by
          linarith [norm_sub_le_norm_sub_add_norm_sub (I k (w (τ k))) (I k (v (τ k)))
            (I_hat k (v (τ k))), hη k (v (τ k))]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul (hM (t - τ k) ⟨sub_nonneg.mpr (Finset.mem_filter.mp hk).2.le,
            by linarith [(hτ k).1, ht.2]⟩) hIdiff (norm_nonneg _) hM_nn).trans_eq (by ring))
      refine hterm.trans ?_; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      refine add_le_add ?_ le_rfl
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hcard : ((Finset.univ.filter fun k : Fin n ↦ τ k < t).card : ℝ) ≤ n := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
        exact (mul_le_mul_of_nonneg_right hcard (mul_nonneg hM_nn
          ((norm_nonneg _).trans (hη ⟨0, hn⟩ 0)))).trans_eq (by ring)
    have htri : u t ≤ ‖S.realOperator t (w₀ - w₀_hat)‖ + ‖∫ σ in (0 : ℝ)..t, S.realOperator (t - σ)
          (vfiideForcing G F₁ F₂ b w σ - vfiideForcing G_hat F_hat₁ F_hat₂ b v σ)‖ +
        ‖∑ k : Fin n with τ k < t,
          S.realOperator (t - τ k) (I k (w (τ k)) - I_hat k (v (τ k)))‖ := by
      rw [hu_eq t ht, hw_sol.eq_eval ht, hv_sol.eq_eval ht,
        vfiideEval_sub_vfiideEval S b τ G G_hat F₁ F₂ F_hat₁ F_hat₂ I I_hat w₀ w₀_hat w v hSw hSv]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have htot := add_le_add (add_le_add hb0 hint_bd) hsum_bd; dsimp [A]; linarith
  have hgron := impulsive_gronwall_Icc hτ_mono hτ hu_pc (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ hA_nn) monotoneOn_const continuousOn_const (fun _ _ _ _ ↦ mul_nonneg hM_nn hL_G)
    (fun _ _ ↦ monotoneOn_const) (fun k _ _ ↦ mul_nonneg hM_nn (hL_I k))
    (fun _ ↦ monotoneOn_const) hle
  have hprod_nn : 0 ≤ ∏ k : Fin n, (1 + M * L_I k) :=
    Finset.prod_nonneg fun k _ ↦ by linarith [mul_nonneg hM_nn (hL_I k)]
  refine ImpulsivePC.norm_le_of_forall
    (mul_nonneg (mul_nonneg hA_nn hprod_nn) (Real.exp_nonneg _)) fun t ht ↦ ?_
  have hprod_le : (∏ k : Fin n with τ k < t, (1 + M * L_I k)) ≤ ∏ k : Fin n, (1 + M * L_I k) :=
    Finset.prod_mono_of_subset_of_one_le₀ (Finset.filter_subset _ _)
      (fun k _ ↦ by linarith [mul_nonneg hM_nn (hL_I k)]) (fun _ _ ↦ le_rfl)
      (fun k _ _ ↦ by linarith [mul_nonneg hM_nn (hL_I k)])
  have hexp_le : Real.exp (∫ _ in (0 : ℝ)..t, M * L_G) ≤ Real.exp (M * L_G * b) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hM_nn hL_G)).trans_eq (by ring)
  rw [ImpulsivePC.sub_apply]
  exact (hgron t ht).trans (mul_le_mul (mul_le_mul_of_nonneg_left hprod_le hA_nn) hexp_le
    (Real.exp_nonneg _) (mul_nonneg hA_nn hprod_nn))

/-- **Continuous data dependence in the Bielecki norm via impulsive Grönwall.**
Consequence of `vfiide_chebyshevNorm_sub_le_of_isMildSolution` for `0 ≤ γ`, `0 ≤ L_F₁`, and
`0 ≤ L_F₂`. -/
theorem vfiide_bieleckiNorm_sub_le_of_gronwall
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ)
    (G G_hat : ℝ → X → X → X → X) (F₁ F₂ F_hat₁ F_hat₂ : ℝ → ℝ → X → X)
    (I I_hat : Fin n → X → X) (w₀ w₀_hat : X) {M L_G L_F₁ L_F₂ μ η : ℝ} {L_I : Fin n → ℝ}
    (hb : 0 ≤ b) (hτ_mono : StrictMono τ) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hM : ∀ t ∈ Set.Icc 0 b, ‖S.realOperator t‖ ≤ M) (hγ : 0 ≤ γ)
    (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁) (hL_F₂ : 0 ≤ L_F₂) (hL_I : ∀ k : Fin n, 0 ≤ L_I k)
    (hG_lip : ∀ t ∈ Set.Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hI_lip : ∀ k : Fin n, ∀ u v : X, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖)
    {w v : ℝ → X} (hw_sol : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w)
    (hv_sol : IsVFIIDEMildSolution S b τ G_hat F_hat₁ F_hat₂ I_hat w₀_hat v)
    (hInt : IntegrableOn (vfiideForcing G F₁ F₂ b w) (Set.Icc 0 b))
    (hInt_hat : IntegrableOn (vfiideForcing G_hat F_hat₁ F_hat₂ b v) (Set.Icc 0 b))
    (hμ : ∀ σ ∈ Set.Icc 0 b, ∀ u v₁ v₂ w₁ w₂ : X, ‖G σ u v₁ w₁ - G_hat σ u v₂ w₂‖ ≤ μ)
    (hη : ∀ k : Fin n, ∀ u : X, ‖I k u - I_hat k u‖ ≤ η) :
    ‖hw_sol.toImpulsivePB γ - hv_sol.toImpulsivePB γ‖ ≤
      (M * ‖w₀ - w₀_hat‖ + b * M * μ + (n : ℝ) * M * η) *
        (∏ k : Fin n, (1 + M * L_I k)) *
        Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2) + M * L_G * L_F₂ * b ^ 2) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hb⟩)
  have hA_nn := dataDependence_const_nonneg hM_nn (norm_nonneg (w₀ - w₀_hat)) hb
    ((norm_nonneg _).trans (hμ 0 ⟨le_rfl, hb⟩ 0 0 0 0 0))
    fun hn ↦ (norm_nonneg _).trans (hη ⟨0, hn⟩ 0)
  have hprod_nn : 0 ≤ ∏ k : Fin n, (1 + M * L_I k) :=
    Finset.prod_nonneg fun k _ ↦ by linarith [mul_nonneg hM_nn (hL_I k)]
  have htoPC : (hw_sol.toImpulsivePB γ - hv_sol.toImpulsivePB γ).toPC =
      hw_sol.toImpulsivePC - hv_sol.toImpulsivePC := ImpulsivePC.ext_Icc fun t ht ↦ by
    rw [ImpulsivePB.toPC_sub, ImpulsivePC.sub_apply,
      ImpulsivePC.sub_apply, ImpulsivePB.toPC_apply,
      ImpulsivePB.toPC_apply, hw_sol.toImpulsivePB_eqOn γ ht,
      hv_sol.toImpulsivePB_eqOn γ ht, hw_sol.toImpulsivePC_eqOn ht, hv_sol.toImpulsivePC_eqOn ht]
  have hcheb := vfiide_chebyshevNorm_sub_le_of_isMildSolution S b τ G G_hat F₁ F₂ F_hat₁ F_hat₂
    I I_hat w₀ w₀_hat hb hτ_mono hτ hM hL_G hL_I hG_lip hI_lip hw_sol hv_sol hInt hInt_hat hμ hη
  have hexp_le : Real.exp (M * L_G * b) ≤
      Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2) + M * L_G * L_F₂ * b ^ 2) := by
    rw [Real.exp_le_exp]
    have h1 := mul_nonneg (mul_nonneg (mul_nonneg hM_nn hL_G) hL_F₁) (by positivity : 0 ≤ b ^ 2 / 2)
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg hM_nn hL_G) hL_F₂) (sq_nonneg b)
    linarith
  calc ‖hw_sol.toImpulsivePB γ - hv_sol.toImpulsivePB γ‖
      ≤ ‖(hw_sol.toImpulsivePB γ - hv_sol.toImpulsivePB γ).toPC‖ :=
        ImpulsivePB.norm_le_norm_toPC _ hγ
    _ = ‖hw_sol.toImpulsivePC - hv_sol.toImpulsivePC‖ := by rw [htoPC]
    _ ≤ _ := hcheb.trans (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hA_nn hprod_nn))

end ImpulsiveGronwallDataDependence

end

end Papers.arxiv_1908_09545

end

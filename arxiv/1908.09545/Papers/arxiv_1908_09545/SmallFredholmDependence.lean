module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, "On the Nonlinear Impulsive
Volterra-Fredholm Integrodifferential Equations", arXiv:1908.09545 (staged 2019-08-26 source),
https://arxiv.org/abs/1908.09545. Original paper copyright (c) 2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, formalized, and repaired where noted in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1908_09545.ApproxSolutions
public import Papers.arxiv_1908_09545.MixedInequalityBounds

/-!
# Repaired Fredholm-Smallness Continuous Dependence and Uniqueness

Repaired continuous data dependence, pure-Volterra data dependence, and Remark 6.3(i)–(ii)
specializations from Section 6 of Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C.
Sousa, *On the Nonlinear Impulsive Volterra–Fredholm Integrodifferential Equations*
(`main.tex`, lines 536–626):

- `vfiideFredholmSmallness` (`_def`, `_nonneg`, `_zero_fredholm`): Fredholm contraction parameter
  `∫ t in 0..b, (M * L_G * L_F₂ * t) * E₁(t)`.
- `vfiide_approx_sub_le_of_small_fredholm`: repaired `ε`-approximate data dependence bound
  (`Theorem 6.2`, ) under `vfiideFredholmSmallness < 1`.
- `vfiide_volterra_approx_bieleckiNorm_sub_le`: unconditional pure-Volterra (`L_F₂ = 0`)
  `ε`-approximate data dependence bound.
- `vfiide_approx_continuous_dependence_of_small_fredholm` and
  `vfiide_mildSolution_continuous_dependence_of_small_fredholm`: Remark 6.3(i) initial-value
  continuous dependence for exact (`0`-approximate) and mild solutions under Fredholm smallness.
- `vfiide_mildSolution_unique_of_small_fredholm`: Remark 6.3(ii) mild-solution uniqueness under
  Fredholm smallness even when `L_R ≥ 1` for every `γ > 0`.

## Main declarations

- `Papers.arxiv_1908_09545.vfiideFredholmSmallness`, `vfiideFredholmSmallness_def`,
  `vfiideFredholmSmallness_nonneg`, `vfiideFredholmSmallness_zero_fredholm`
- `Papers.arxiv_1908_09545.vfiide_approx_sub_le_of_small_fredholm`
- `Papers.arxiv_1908_09545.vfiide_volterra_approx_bieleckiNorm_sub_le`
- `Papers.arxiv_1908_09545.vfiide_approx_continuous_dependence_of_small_fredholm`
- `Papers.arxiv_1908_09545.vfiide_mildSolution_continuous_dependence_of_small_fredholm`
- `Papers.arxiv_1908_09545.vfiide_mildSolution_unique_of_small_fredholm`

## Source correspondence

- Section 6, Theorem 6.2 (, lines 536–546, repaired):
  `vfiideFredholmSmallness`, `vfiide_approx_sub_le_of_small_fredholm`, and
  `vfiide_volterra_approx_bieleckiNorm_sub_le`.
- Section 6, Remark 6.3(i)–(ii) (lines 611–626):
  `vfiide_approx_continuous_dependence_of_small_fredholm`,
  `vfiide_mildSolution_continuous_dependence_of_small_fredholm`, and
  `vfiide_mildSolution_unique_of_small_fredholm`.

## Formalization Notes

In `main.tex` (Section 6, lines 536–658):
- Because  applies Theorem 5.1, it inherits the requirement
  `vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ < 1` and includes the Fredholm amplification
  factor `1 + M * L_G * L_F₂ * b ^ 2 * E_b / (1 - θ)` in `vfiide_approx_sub_le_of_small_fredholm`.
- In the pure-Volterra case `L_F₂ = 0`, `vfiide_volterra_approx_bieleckiNorm_sub_le` holds
  unconditionally without requiring `L_R < 1`.
-/

public section

namespace Papers.arxiv_1908_09545

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

section RepairedDataDependence

/-- The Fredholm smallness contraction parameter
`∫ t in 0..b, (M * L_G * L_F₂ * t) * E₁(t)`, where `E₁` is the constant-kernel
Volterra–impulsive factor with coefficients `M * L_G`, `M * L_G * L_F₁`, and `M * L_I`. -/
@[expose] def vfiideFredholmSmallness (M L_G L_F₁ L_F₂ b : ℝ) {n : ℕ}
    (L_I : Fin n → ℝ) (τ : Fin n → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..b, (M * L_G * L_F₂ * t) *
    volterraImpulseFactor (fun _ _ ↦ M * L_G) (fun _ _ _ ↦ M * L_G * L_F₁)
      (fun k _ ↦ M * L_I k) τ t

/-- Definitional formula for `vfiideFredholmSmallness`. -/
theorem vfiideFredholmSmallness_def (M L_G L_F₁ L_F₂ b : ℝ) {n : ℕ}
    (L_I : Fin n → ℝ) (τ : Fin n → ℝ) :
    vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ =
      ∫ t in (0 : ℝ)..b, (M * L_G * L_F₂ * t) *
        volterraImpulseFactor (fun _ _ ↦ M * L_G) (fun _ _ _ ↦ M * L_G * L_F₁)
          (fun k _ ↦ M * L_I k) τ t := rfl

/-- Nonnegativity of `vfiideFredholmSmallness`. -/
theorem vfiideFredholmSmallness_nonneg {M L_G L_F₁ L_F₂ b : ℝ} {n : ℕ}
    {L_I : Fin n → ℝ} (τ : Fin n → ℝ) (hM : 0 ≤ M) (hL_G : 0 ≤ L_G) (hL_F₂ : 0 ≤ L_F₂)
    (hb : 0 ≤ b) (hL_I : ∀ k : Fin n, 0 ≤ L_I k) :
    0 ≤ vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ := by
  rw [vfiideFredholmSmallness_def]
  exact intervalIntegral.integral_nonneg hb fun t ht ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM hL_G) hL_F₂) ht.1)
      (volterraImpulseFactor_nonneg fun k ↦ mul_nonneg hM (hL_I k))

/-- Vanishing of `vfiideFredholmSmallness` in the pure-Volterra case `L_F₂ = 0`. -/
@[simp]
theorem vfiideFredholmSmallness_zero_fredholm (M L_G L_F₁ b : ℝ) {n : ℕ}
    (L_I : Fin n → ℝ) (τ : Fin n → ℝ) :
    vfiideFredholmSmallness M L_G L_F₁ 0 b L_I τ = 0 := by
  simp [vfiideFredholmSmallness_def]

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

omit [CompleteSpace X] in
private lemma integrableOn_vfiideForcing_congr {G : ℝ → X → X → X → X}
    {F₁ F₂ : ℝ → ℝ → X → X} {b : ℝ} {u v : ℝ → X}
    (hu : IntegrableOn (vfiideForcing G F₁ F₂ b u) (Icc 0 b))
    (huv : EqOn v u (Icc 0 b)) : IntegrableOn (vfiideForcing G F₁ F₂ b v) (Icc 0 b) :=
  hu.congr_fun (fun _ hσ ↦ vfiideForcing_congr_Icc G F₁ F₂ hσ huv.symm) measurableSet_Icc

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma intervalIntegrable_volterra_inner_pair {b : ℝ} {n : ℕ} {τ : Fin n → ℝ}
    {F₁ : ℝ → ℝ → X → X}
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ Icc 0 b ×ˢ univ))
    (pc₁ pc₂ : ImpulsivePC b τ X) : ∀ σ ∈ Icc 0 b,
      IntervalIntegrable (fun ς ↦ F₁ σ ς (pc₁ ς)) volume 0 σ ∧
      IntervalIntegrable (fun ς ↦ F₁ σ ς (pc₂ ς)) volume 0 σ := fun σ hσ ↦
  ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
    ((integrableOn_comp_impulsivePC hF₁ pc₁ hσ).mono_set (Icc_subset_Icc_right hσ.2)),
  (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
    ((integrableOn_comp_impulsivePC hF₁ pc₂ hσ).mono_set (Icc_subset_Icc_right hσ.2))⟩

omit [CompleteSpace X] in
private lemma norm_fredholm_inner_sub_le_of_lip {b : ℝ} {n : ℕ} {τ : Fin n → ℝ}
    {F₂ : ℝ → ℝ → X → X} {L_F₂ : ℝ} (hb : 0 ≤ b)
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ Icc 0 b ×ˢ univ))
    (hF₂_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : X, ‖F₂ t σ u - F₂ t σ v‖ ≤ L_F₂ * ‖u - v‖)
    (pc₁ pc₂ : ImpulsivePC b τ X) : ∀ σ ∈ Icc 0 b,
      ‖(∫ ς in (0 : ℝ)..b, F₂ σ ς (pc₁ ς)) - ∫ ς in (0 : ℝ)..b, F₂ σ ς (pc₂ ς)‖ ≤
        ∫ ς in (0 : ℝ)..b, L_F₂ * ‖pc₁ ς - pc₂ ς‖ := by
  intro σ hσ
  have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
    (integrableOn_comp_impulsivePC hF₂ pc₁ hσ)
  have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
    (integrableOn_comp_impulsivePC hF₂ pc₂ hσ)
  have hlip_int := ((intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
    ((pc₁ - pc₂).isImpulsiveContOn.norm.integrableOn_Icc
      ((countable_range τ).mono inter_subset_left))).const_mul L_F₂
  rw [← intervalIntegral.integral_sub hi1 hi2]
  exact (intervalIntegral.norm_integral_le_integral_norm hb).trans
    (intervalIntegral.integral_mono_on hb (hi1.sub hi2).norm hlip_int fun ς hς ↦
      hF₂_lip σ hσ ς hς (pc₁ ς) (pc₂ ς))

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma bielecki_sub_le_of_chebyshev {b : ℝ} {n : ℕ} {τ : Fin n → ℝ} {γ C : ℝ}
    {w₁ w₂ : ℝ → X} (hγ : 0 ≤ γ) (pc₁ pc₂ : ImpulsivePC b τ X)
    (pb₁ pb₂ : ImpulsivePB b τ γ X) (h1 : Set.EqOn pc₁ w₁ (Icc 0 b))
    (h2 : Set.EqOn pc₂ w₂ (Icc 0 b)) (hb1 : Set.EqOn pb₁ w₁ (Icc 0 b))
    (hb2 : Set.EqOn pb₂ w₂ (Icc 0 b)) (hcheb : ‖pc₁ - pc₂‖ ≤ C) : ‖pb₁ - pb₂‖ ≤ C := by
  have htoPC : (pb₁ - pb₂).toPC = pc₁ - pc₂ := ImpulsivePC.ext_Icc fun t ht ↦ by
    rw [ImpulsivePB.toPC_sub, ImpulsivePC.sub_apply,
      ImpulsivePC.sub_apply, ImpulsivePB.toPC_apply,
      ImpulsivePB.toPC_apply, hb1 ht, hb2 ht, h1 ht, h2 ht]
  calc ‖pb₁ - pb₂‖ ≤ ‖(pb₁ - pb₂).toPC‖ := ImpulsivePB.norm_le_norm_toPC _ hγ
    _ = ‖pc₁ - pc₂‖ := by rw [htoPC]
    _ ≤ C := hcheb

private lemma approx_close_eval (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ}
    (τ : Fin n → ℝ) (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X)
    (w₀ : X) {ε M : ℝ} {w : ℝ → X} (hτ_mono : StrictMono τ)
    (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b) (hM : ∀ t ∈ Set.Icc 0 b, ‖S.realOperator t‖ ≤ M)
    (hw : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ ε w)
    (hInt : IntegrableOn (vfiideForcing G F₁ F₂ b w) (Set.Icc 0 b)) :
    ∀ t ∈ Set.Icc 0 b,
      ‖hw.toImpulsivePC t - vfiideEval S b τ G F₁ F₂ I w₀ hw.toImpulsivePC t‖ ≤ ε * M * t :=
  fun t ht ↦ by
    rw [hw.toImpulsivePC_eqOn ht,
      vfiideEval_congr_Icc S b (fun k ↦ (hτ k).1.le) G F₁ F₂ I w₀ ht hw.toImpulsivePC_eqOn]
    exact norm_sub_vfiideEval_le_of_isVFIIDEApproxSolution S b τ G F₁ F₂ I w₀ hτ_mono hτ hM
      hw hInt t ht

private lemma vfiide_close_gronwall_pt
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀₁ w₀₂ : X)
    {M L_G L_F₁ L_F₂ ε₁ ε₂ : ℝ} {L_I : Fin n → ℝ}
    (hb : 0 ≤ b) (hτ_mono : StrictMono τ) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hM : ∀ t ∈ Icc 0 b, ‖S.realOperator t‖ ≤ M) (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁)
    (hL_F₂ : 0 ≤ L_F₂) (hL_I : ∀ k : Fin n, 0 ≤ L_I k)
    (hG_lip : ∀ t ∈ Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hF₁_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : X, ‖F₁ t σ u - F₁ t σ v‖ ≤ L_F₁ * ‖u - v‖)
    (hI_lip : ∀ k : Fin n, ∀ u v : X, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (pc₁ pc₂ : ImpulsivePC b τ X)
    (hInt₁ : IntegrableOn (vfiideForcing G F₁ F₂ b pc₁) (Icc 0 b))
    (hInt₂ : IntegrableOn (vfiideForcing G F₁ F₂ b pc₂) (Icc 0 b))
    (hF₁_int : ∀ σ ∈ Icc 0 b,
      IntervalIntegrable (fun ς ↦ F₁ σ ς (pc₁ ς)) volume 0 σ ∧
      IntervalIntegrable (fun ς ↦ F₁ σ ς (pc₂ ς)) volume 0 σ)
    (hF₂_diff : ∀ σ ∈ Icc 0 b,
      ‖(∫ ς in (0 : ℝ)..b, F₂ σ ς (pc₁ ς)) - ∫ ς in (0 : ℝ)..b, F₂ σ ς (pc₂ ς)‖ ≤
        ∫ ς in (0 : ℝ)..b, L_F₂ * ‖pc₁ ς - pc₂ ς‖)
    (hClose₁ : ∀ t ∈ Icc 0 b, ‖pc₁ t - vfiideEval S b τ G F₁ F₂ I w₀₁ pc₁ t‖ ≤ ε₁ * M * t)
    (hClose₂ : ∀ t ∈ Icc 0 b, ‖pc₂ t - vfiideEval S b τ G F₁ F₂ I w₀₂ pc₂ t‖ ≤ ε₂ * M * t)
    (hθ : vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ < 1) :
    let E₁ := volterraImpulseFactor (fun _ _ ↦ M * L_G)
      (fun _ _ _ ↦ M * L_G * L_F₁) (fun k _ ↦ M * L_I k) τ
    ∀ t ∈ Icc 0 b, ‖pc₁ t - pc₂ t‖ ≤ (((ε₁ + ε₂) * M * t + M * ‖w₀₁ - w₀₂‖) +
      (M * L_G * L_F₂ * t) * ((∫ ς in (0 : ℝ)..b, ((ε₁ + ε₂) * M * ς + M * ‖w₀₁ - w₀₂‖) *
        E₁ ς) / (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ))) * E₁ t := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hb⟩)
  let u : ℝ → ℝ := fun t ↦ ‖pc₁ t - pc₂ t‖
  have hu_pc : IsImpulsiveContOn (Icc 0 b) (range τ) u := by
    simpa [u] using (pc₁ - pc₂).isImpulsiveContOn.norm
  have hu_int : IntegrableOn u (Icc 0 b) :=
    hu_pc.integrableOn_Icc ((countable_range τ).mono inter_subset_left)
  let a : ℝ → ℝ := fun t ↦ (ε₁ + ε₂) * M * t + M * ‖w₀₁ - w₀₂‖
  have ha_nn : ∀ t ∈ Icc 0 b, 0 ≤ a t := fun t ht ↦
    add_nonneg (mul_nonneg (mul_nonneg (add_nonneg hε₁ hε₂) hM_nn) ht.1)
      (mul_nonneg hM_nn (norm_nonneg _))
  have ha_mono : MonotoneOn a (Icc 0 b) := fun _ _ _ _ h₁₂ ↦
    add_le_add (mul_le_mul_of_nonneg_left h₁₂ (mul_nonneg (add_nonneg hε₁ hε₂) hM_nn)) le_rfl
  have hle : ∀ t ∈ Icc 0 b, u t ≤ a t + (∫ σ in (0 : ℝ)..t, (M * L_G) * u σ) +
      (∫ σ in (0 : ℝ)..t, ∫ ς in (0 : ℝ)..σ, (M * L_G * L_F₁) * u ς) +
      (∫ σ in (0 : ℝ)..t, ∫ ς in (0 : ℝ)..b, (M * L_G * L_F₂) * u ς) +
      ∑ k : Fin n with τ k < t, (M * L_I k) * u (τ k) := by
    intro t ht; have hS1 := intervalIntegrable_realOperator_sub S hInt₁ ht
    have hS2 := intervalIntegrable_realOperator_sub S hInt₂ ht
    have hSubInt : IntervalIntegrable (fun σ ↦ S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b
        pc₁ σ - vfiideForcing G F₁ F₂ b pc₂ σ)) volume 0 t := by
      simp_rw [map_sub]; exact hS1.sub hS2
    have hb0 := (ContinuousLinearMap.le_opNorm (S.realOperator t) (w₀₁ - w₀₂)).trans
      (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
    have h_inner_mono : MonotoneOn (fun σ ↦ ∫ ς in (0 : ℝ)..σ, (M * L_G * L_F₁) * u ς)
        (Icc 0 b) := fun σ₁ hσ₁ σ₂ hσ₂ h₁₂ ↦
      intervalIntegral.integral_mono_interval le_rfl hσ₁.1 h₁₂
        (ae_restrict_of_forall_mem measurableSet_Ioc fun ς _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg hM_nn hL_G) hL_F₁) (norm_nonneg _))
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hσ₂.1).mpr
          (hu_int.mono_set (Icc_subset_Icc_right hσ₂.2))).const_mul (M * L_G * L_F₁))
    have hforcing_pt : ∀ σ ∈ Icc 0 t,
        ‖S.realOperator (t - σ) (vfiideForcing G F₁ F₂ b pc₁ σ - vfiideForcing G F₁ F₂ b pc₂ σ)‖
          ≤ (M * L_G) * u σ + (∫ ς in (0 : ℝ)..σ, (M * L_G * L_F₁) * u ς) +
            ∫ ς in (0 : ℝ)..b, (M * L_G * L_F₂) * u ς := by
      intro σ hσ; have hσb := Icc_subset_Icc_right ht.2 hσ; obtain ⟨hi1, hi2⟩ := hF₁_int σ hσb
      have h_f1 : M * L_G * ‖(∫ ς in (0 : ℝ)..σ, F₁ σ ς (pc₁ ς)) -
            ∫ ς in (0 : ℝ)..σ, F₁ σ ς (pc₂ ς)‖ ≤ ∫ ς in (0 : ℝ)..σ, (M * L_G * L_F₁) * u ς := by
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have h2 := mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm
          hσ.1).trans (intervalIntegral.integral_mono_on hσ.1 (hi1.sub hi2).norm
            (((intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
              (hu_int.mono_set (Icc_subset_Icc_right hσb.2))).const_mul L_F₁)
            fun ς hς ↦ hF₁_lip σ hσb ς (Icc_subset_Icc_right hσb.2 hς) (pc₁ ς) (pc₂ ς)))
          (mul_nonneg hM_nn hL_G)
        rw [← intervalIntegral.integral_const_mul] at h2
        exact h2.trans_eq (intervalIntegral.integral_congr fun ς _ ↦ by dsimp [u]; ring)
      have h_f2 : M * L_G * ‖(∫ ς in (0 : ℝ)..b, F₂ σ ς (pc₁ ς)) -
            ∫ ς in (0 : ℝ)..b, F₂ σ ς (pc₂ ς)‖ ≤ ∫ ς in (0 : ℝ)..b, (M * L_G * L_F₂) * u ς := by
        have h2 := mul_le_mul_of_nonneg_left (hF₂_diff σ hσb) (mul_nonneg hM_nn hL_G)
        rw [← intervalIntegral.integral_const_mul] at h2
        exact h2.trans_eq (intervalIntegral.integral_congr fun ς _ ↦ by dsimp [u]; ring)
      have hG := hG_lip σ hσb (pc₁ σ) (∫ ς in (0 : ℝ)..σ, F₁ σ ς (pc₁ ς))
        (∫ ς in (0 : ℝ)..b, F₂ σ ς (pc₁ ς)) (pc₂ σ)
        (∫ ς in (0 : ℝ)..σ, F₁ σ ς (pc₂ ς)) (∫ ς in (0 : ℝ)..b, F₂ σ ς (pc₂ ς))
      have hS_norm := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hM (t - σ)
        ⟨sub_nonneg.mpr hσ.2, by linarith [hσ.1, ht.2]⟩) hG (norm_nonneg _) hM_nn)
      dsimp [u]; linarith
    have hi1 := ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hu_int.mono_set (Icc_subset_Icc_right ht.2))).const_mul (M * L_G)
    have hi2_on : IntegrableOn
        (fun σ ↦ ∫ ς in (0 : ℝ)..σ, (M * L_G * L_F₁) * u ς) (Icc 0 t) :=
      (h_inner_mono.mono (Icc_subset_Icc_right ht.2)).integrableOn_isCompact isCompact_Icc
    have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hi2_on
    have hint_bd : ‖∫ σ in (0 : ℝ)..t, S.realOperator (t - σ)
          (vfiideForcing G F₁ F₂ b pc₁ σ - vfiideForcing G F₁ F₂ b pc₂ σ)‖ ≤
        (∫ σ in (0 : ℝ)..t, (M * L_G) * u σ) +
          (∫ σ in (0 : ℝ)..t, ∫ ς in (0 : ℝ)..σ, (M * L_G * L_F₁) * u ς) +
          ∫ σ in (0 : ℝ)..t, ∫ ς in (0 : ℝ)..b, (M * L_G * L_F₂) * u ς := by
      have hmono := intervalIntegral.integral_mono_on ht.1 hSubInt.norm
        ((hi1.add hi2).add intervalIntegrable_const) hforcing_pt
      rw [intervalIntegral.integral_add (hi1.add hi2) intervalIntegrable_const,
        intervalIntegral.integral_add hi1 hi2] at hmono
      exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans hmono
    have hsum_bd : ‖∑ k : Fin n with τ k < t,
          S.realOperator (t - τ k) (I k (pc₁ (τ k)) - I k (pc₂ (τ k)))‖ ≤
        ∑ k : Fin n with τ k < t, (M * L_I k) * u (τ k) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦
        (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hM (t - τ k)
          ⟨sub_nonneg.mpr (Finset.mem_filter.mp hk).2.le, by linarith [(hτ k).1, ht.2]⟩)
          (hI_lip k (pc₁ (τ k)) (pc₂ (τ k))) (norm_nonneg _) hM_nn).trans_eq (by ring)))
    have htri : u t ≤ ‖pc₁ t - vfiideEval S b τ G F₁ F₂ I w₀₁ pc₁ t‖ +
        ‖pc₂ t - vfiideEval S b τ G F₁ F₂ I w₀₂ pc₂ t‖ +
        ‖vfiideEval S b τ G F₁ F₂ I w₀₁ pc₁ t - vfiideEval S b τ G F₁ F₂ I w₀₂ pc₂ t‖ := by
      dsimp [u]; rw [show pc₁ t - pc₂ t = (pc₁ t - vfiideEval S b τ G F₁ F₂ I w₀₁ pc₁ t) -
          (pc₂ t - vfiideEval S b τ G F₁ F₂ I w₀₂ pc₂ t) +
          (vfiideEval S b τ G F₁ F₂ I w₀₁ pc₁ t - vfiideEval S b τ G F₁ F₂ I w₀₂ pc₂ t) by abel]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have heval_tri : ‖vfiideEval S b τ G F₁ F₂ I w₀₁ pc₁ t -
          vfiideEval S b τ G F₁ F₂ I w₀₂ pc₂ t‖ ≤ ‖S.realOperator t (w₀₁ - w₀₂)‖ +
        ‖∫ σ in (0 : ℝ)..t, S.realOperator (t - σ)
          (vfiideForcing G F₁ F₂ b pc₁ σ - vfiideForcing G F₁ F₂ b pc₂ σ)‖ +
        ‖∑ k : Fin n with τ k < t,
          S.realOperator (t - τ k) (I k (pc₁ (τ k)) - I k (pc₂ (τ k)))‖ := by
      rw [vfiideEval_sub_vfiideEval S b τ G G F₁ F₂ F₁ F₂ I I w₀₁ w₀₂ pc₁ pc₂ hS1 hS2]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h1 := hClose₁ t ht; have h2 := hClose₂ t ht; dsimp [a]; linarith
  have hθ' : (∫ t in (0 : ℝ)..b, (∫ σ in (0 : ℝ)..t, M * L_G * L_F₂) *
      volterraImpulseFactor (fun _ _ ↦ M * L_G) (fun _ _ _ ↦ M * L_G * L_F₁)
        (fun k _ ↦ M * L_I k) τ t) < 1 := by
    simpa only [vfiideFredholmSmallness_def, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_comm _ (M * L_G * L_F₂)] using hθ
  have hmixed := mixed_impulsive_gronwall_Icc_of_bound hb hτ_mono hτ hu_pc
    (fun _ _ ↦ norm_nonneg _) ha_nn ha_mono continuousOn_const
    (fun _ _ _ _ ↦ mul_nonneg hM_nn hL_G) (fun _ _ ↦ monotoneOn_const) continuousOn_const
    (fun _ _ _ _ _ _ ↦ mul_nonneg (mul_nonneg hM_nn hL_G) hL_F₁) (fun _ _ _ _ ↦ monotoneOn_const)
    continuousOn_const (fun k _ _ ↦ mul_nonneg hM_nn (hL_I k)) (fun _ ↦ monotoneOn_const)
    continuousOn_const (fun _ _ ↦ mul_nonneg (mul_nonneg hM_nn hL_G) hL_F₂)
    (fun _ _ _ _ _ _ ↦ le_rfl) hθ' hle
  have hden : (∫ ς in (0 : ℝ)..b, (∫ σ in (0 : ℝ)..ς, M * L_G * L_F₂) *
        volterraImpulseFactor (fun _ _ ↦ M * L_G) (fun _ _ _ ↦ M * L_G * L_F₁)
          (fun k _ ↦ M * L_I k) τ ς) = vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ := by
    rw [vfiideFredholmSmallness_def]; refine intervalIntegral.integral_congr fun ς _ ↦ ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm ς (M * L_G * L_F₂)]
  intro E₁ t ht; have ht_res := hmixed t ht
  rw [hden, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t (M * L_G * L_F₂)]
    at ht_res; exact ht_res

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma vfiide_chebyshev_of_gronwall_pt {b : ℝ} {n : ℕ} (τ : Fin n → ℝ) (w₀₁ w₀₂ : X)
    {M L_G L_F₁ L_F₂ ε₁ ε₂ : ℝ} {L_I : Fin n → ℝ} (hb : 0 ≤ b)
    (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b) (hM_nn : 0 ≤ M) (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁)
    (hL_F₂ : 0 ≤ L_F₂) (hL_I : ∀ k : Fin n, 0 ≤ L_I k) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (pc₁ pc₂ : ImpulsivePC b τ X)
    (hθ : vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ < 1)
    (hpt : ∀ t ∈ Icc 0 b, ‖pc₁ t - pc₂ t‖ ≤ (((ε₁ + ε₂) * M * t + M * ‖w₀₁ - w₀₂‖) +
      (M * L_G * L_F₂ * t) * ((∫ ς in (0 : ℝ)..b, ((ε₁ + ε₂) * M * ς + M * ‖w₀₁ - w₀₂‖) *
        volterraImpulseFactor (fun _ _ ↦ M * L_G) (fun _ _ _ ↦ M * L_G * L_F₁)
          (fun k _ ↦ M * L_I k) τ ς) / (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ))) *
      volterraImpulseFactor (fun _ _ ↦ M * L_G) (fun _ _ _ ↦ M * L_G * L_F₁)
        (fun k _ ↦ M * L_I k) τ t) :
    let E_b := (∏ k : Fin n, (1 + M * L_I k)) *
      Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2))
    ‖pc₁ - pc₂‖ ≤ ((ε₁ + ε₂) * M * b + M * ‖w₀₁ - w₀₂‖) * (1 + M * L_G * L_F₂ * b ^ 2 * E_b /
      (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ)) * E_b := by
  let E₁ : ℝ → ℝ := volterraImpulseFactor (fun _ _ ↦ M * L_G)
    (fun _ _ _ ↦ M * L_G * L_F₁) (fun k _ ↦ M * L_I k) τ
  let E_b : ℝ := (∏ k : Fin n, (1 + M * L_I k)) *
    Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2))
  let a : ℝ → ℝ := fun t ↦ (ε₁ + ε₂) * M * t + M * ‖w₀₁ - w₀₂‖
  have ha_nn : ∀ t ∈ Icc 0 b, 0 ≤ a t := fun t ht ↦
    add_nonneg (mul_nonneg (mul_nonneg (add_nonneg hε₁ hε₂) hM_nn) ht.1)
      (mul_nonneg hM_nn (norm_nonneg _))
  have ha_mono : MonotoneOn a (Icc 0 b) := fun _ _ _ _ h₁₂ ↦
    add_le_add (mul_le_mul_of_nonneg_left h₁₂ (mul_nonneg (add_nonneg hε₁ hε₂) hM_nn)) le_rfl
  have hE_b_eq : E₁ b = E_b := by
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ τ k < b) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ ↦ (hτ k).2
    dsimp [E₁, E_b]; rw [volterraImpulseFactor_const, hfilt]; congr 2; ring
  have hE₁_nn : ∀ t ∈ Icc 0 b, 0 ≤ E₁ t := fun _ _ ↦
    volterraImpulseFactor_nonneg fun k ↦ mul_nonneg hM_nn (hL_I k)
  have hE₁_mono : MonotoneOn E₁ (Icc 0 b) := volterraImpulseFactor_monotoneOn
    continuousOn_const (fun _ _ _ _ ↦ mul_nonneg hM_nn hL_G) (fun _ _ ↦ monotoneOn_const)
    continuousOn_const (fun _ _ _ _ _ _ ↦ mul_nonneg (mul_nonneg hM_nn hL_G) hL_F₁)
    (fun _ _ _ _ ↦ monotoneOn_const) (fun k _ _ ↦ mul_nonneg hM_nn (hL_I k))
    (fun _ ↦ monotoneOn_const)
  have hE_b_nn : 0 ≤ E_b := hE_b_eq ▸ hE₁_nn b ⟨hb, le_rfl⟩
  have hint_aE_le : (∫ ς in (0 : ℝ)..b, a ς * E₁ ς) ≤ b * (a b * E_b) := by
    have haE_mono : MonotoneOn (fun ς ↦ a ς * E₁ ς) (Icc 0 b) := fun s hs t ht hst ↦
      mul_le_mul (ha_mono hs ht hst) (hE₁_mono hs ht hst) (hE₁_nn s hs) (ha_nn t ht)
    have haE_int : IntegrableOn (fun ς ↦ a ς * E₁ ς) (Icc 0 b) :=
      haE_mono.integrableOn_isCompact isCompact_Icc
    have hmono := intervalIntegral.integral_mono_on hb
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr haE_int) intervalIntegrable_const
      fun ς hς ↦ mul_le_mul (ha_mono hς ⟨hb, le_rfl⟩ hς.2)
        ((hE₁_mono hς ⟨hb, le_rfl⟩ hς.2).trans_eq hE_b_eq) (hE₁_nn ς hς) (ha_nn b ⟨hb, le_rfl⟩)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono
  have h1θ_pos : 0 < 1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ := sub_pos.mpr hθ
  have hfrac_nn := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM_nn hL_G) hL_F₂)
    (sq_nonneg b)) hE_b_nn) h1θ_pos.le
  refine ImpulsivePC.norm_le_of_forall
    (mul_nonneg (mul_nonneg (ha_nn b ⟨hb, le_rfl⟩) (by linarith)) hE_b_nn) fun t ht ↦ ?_
  rw [ImpulsivePC.sub_apply]
  have hdiv_nn : 0 ≤ (∫ ς in (0 : ℝ)..b, a ς * E₁ ς) /
      (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ) :=
    div_nonneg (intervalIntegral.integral_nonneg hb fun ς hς ↦
      mul_nonneg (ha_nn ς hς) (hE₁_nn ς hς)) h1θ_pos.le
  have hprod_term := mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (mul_nonneg hM_nn hL_G)
    hL_F₂)) (div_le_div_of_nonneg_right hint_aE_le h1θ_pos.le) hdiv_nn
    (mul_nonneg (mul_nonneg (mul_nonneg hM_nn hL_G) hL_F₂) hb)
  have hpre_nn : 0 ≤ a b + (M * L_G * L_F₂ * b) *
      (b * (a b * E_b) / (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ)) := by
    rw [show a b + (M * L_G * L_F₂ * b) * (b * (a b * E_b) /
        (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ)) = a b * (1 + M * L_G * L_F₂ * b ^ 2
        * E_b / (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ)) by ring]
    exact mul_nonneg (ha_nn b ⟨hb, le_rfl⟩) (by linarith)
  calc ‖pc₁ t - pc₂ t‖ ≤ (a t + (M * L_G * L_F₂ * t) * ((∫ ς in (0 : ℝ)..b, a ς * E₁ ς) /
          (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ))) * E₁ t := hpt t ht
    _ ≤ (a b + (M * L_G * L_F₂ * b) * (b * (a b * E_b) /
          (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ))) * E_b := mul_le_mul (add_le_add
          (ha_mono ht ⟨hb, le_rfl⟩ ht.2) hprod_term) ((hE₁_mono ht ⟨hb, le_rfl⟩ ht.2).trans_eq
          hE_b_eq) (hE₁_nn t ht) hpre_nn
    _ = _ := by ring

/-- **Repaired continuous data dependence for `ε`-approximate solutions.**
Under `(H1)–(H3)` and the Fredholm smallness hypothesis `vfiideFredholmSmallness < 1`, any two
`εⱼ`-approximate solutions `w₁, w₂` with integrable forcing on `[0, b]` satisfy the pointwise,
Chebyshev-norm, and (`0 ≤ γ`) Bielecki-norm data dependence estimates. -/
theorem vfiide_approx_sub_le_of_small_fredholm
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀₁ w₀₂ : X)
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ Icc 0 b ×ˢ univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ Icc 0 b ×ˢ univ))
    {M L_G L_F₁ L_F₂ ε₁ ε₂ : ℝ} {L_I : Fin n → ℝ}
    (hb : 0 ≤ b) (hτ_mono : StrictMono τ) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hM : ∀ t ∈ Icc 0 b, ‖S.realOperator t‖ ≤ M) (hγ : 0 ≤ γ)
    (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁) (hL_F₂ : 0 ≤ L_F₂) (hL_I : ∀ k : Fin n, 0 ≤ L_I k)
    (hG_lip : ∀ t ∈ Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hF₁_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : X, ‖F₁ t σ u - F₁ t σ v‖ ≤ L_F₁ * ‖u - v‖)
    (hF₂_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : X, ‖F₂ t σ u - F₂ t σ v‖ ≤ L_F₂ * ‖u - v‖)
    (hI_lip : ∀ k : Fin n, ∀ u v : X, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {w₁ w₂ : ℝ → X}
    (hw₁ : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀₁ ε₁ w₁)
    (hw₂ : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀₂ ε₂ w₂)
    (hInt₁ : IntegrableOn (vfiideForcing G F₁ F₂ b w₁) (Icc 0 b))
    (hInt₂ : IntegrableOn (vfiideForcing G F₁ F₂ b w₂) (Icc 0 b))
    (hθ : vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ < 1) :
    let E₁ := volterraImpulseFactor (fun _ _ ↦ M * L_G)
      (fun _ _ _ ↦ M * L_G * L_F₁) (fun k _ ↦ M * L_I k) τ
    let E_b := (∏ k : Fin n, (1 + M * L_I k)) *
      Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2))
    let C := ((ε₁ + ε₂) * M * b + M * ‖w₀₁ - w₀₂‖) * (1 + M * L_G * L_F₂ * b ^ 2 * E_b /
      (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ)) * E_b
    (∀ t ∈ Icc 0 b, ‖w₁ t - w₂ t‖ ≤ (((ε₁ + ε₂) * M * t + M * ‖w₀₁ - w₀₂‖) +
      (M * L_G * L_F₂ * t) * ((∫ ς in (0 : ℝ)..b, ((ε₁ + ε₂) * M * ς + M * ‖w₀₁ - w₀₂‖) *
        E₁ ς) / (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ))) * E₁ t) ∧
      ‖hw₁.toImpulsivePC - hw₂.toImpulsivePC‖ ≤ C ∧
      ‖hw₁.toImpulsivePB γ - hw₂.toImpulsivePB γ‖ ≤ C := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hb⟩)
  have hpt := vfiide_close_gronwall_pt S b τ G F₁ F₂ I w₀₁ w₀₂ hb hτ_mono hτ hM
    hL_G hL_F₁ hL_F₂ hL_I hG_lip hF₁_lip hI_lip hε₁ hε₂ hw₁.toImpulsivePC hw₂.toImpulsivePC
    (integrableOn_vfiideForcing_congr hInt₁ hw₁.toImpulsivePC_eqOn)
    (integrableOn_vfiideForcing_congr hInt₂ hw₂.toImpulsivePC_eqOn)
    (intervalIntegrable_volterra_inner_pair hF₁ hw₁.toImpulsivePC hw₂.toImpulsivePC)
    (norm_fredholm_inner_sub_le_of_lip hb hF₂ hF₂_lip hw₁.toImpulsivePC hw₂.toImpulsivePC)
    (approx_close_eval S b τ G F₁ F₂ I w₀₁ hτ_mono hτ hM hw₁ hInt₁)
    (approx_close_eval S b τ G F₁ F₂ I w₀₂ hτ_mono hτ hM hw₂ hInt₂) hθ
  have hcheb := vfiide_chebyshev_of_gronwall_pt τ w₀₁ w₀₂ hb hτ hM_nn hL_G hL_F₁ hL_F₂ hL_I
    hε₁ hε₂ hw₁.toImpulsivePC hw₂.toImpulsivePC hθ hpt
  refine ⟨fun t ht ↦ ?_, hcheb, bielecki_sub_le_of_chebyshev hγ hw₁.toImpulsivePC
    hw₂.toImpulsivePC (hw₁.toImpulsivePB γ) (hw₂.toImpulsivePB γ) hw₁.toImpulsivePC_eqOn
    hw₂.toImpulsivePC_eqOn (hw₁.toImpulsivePB_eqOn γ) (hw₂.toImpulsivePB_eqOn γ) hcheb⟩
  have h := hpt t ht; rwa [hw₁.toImpulsivePC_eqOn ht, hw₂.toImpulsivePC_eqOn ht] at h

/-- **Unconditional pure-Volterra `ε`-approximate data dependence.**
When `F₂` is state-independent (`L_F₂ = 0`), no Fredholm smallness hypothesis or Picard contraction
restriction (`L_R < 1`) is needed, and the exact paper bound holds unconditionally. -/
theorem vfiide_volterra_approx_bieleckiNorm_sub_le
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀₁ w₀₂ : X)
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2)
      (Set.Icc 0 b ×ˢ Set.Icc 0 b ×ˢ Set.univ))
    {M L_G L_F₁ ε₁ ε₂ : ℝ} {L_I : Fin n → ℝ}
    (hb : 0 ≤ b) (hτ_mono : StrictMono τ) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hM : ∀ t ∈ Set.Icc 0 b, ‖S.realOperator t‖ ≤ M) (hγ : 0 ≤ γ)
    (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁) (hL_I : ∀ k : Fin n, 0 ≤ L_I k)
    (hG_lip : ∀ t ∈ Set.Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hF₁_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : X, ‖F₁ t σ u - F₁ t σ v‖ ≤ L_F₁ * ‖u - v‖)
    (hF₂_const : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : X, F₂ t σ u = F₂ t σ v)
    (hI_lip : ∀ k : Fin n, ∀ u v : X, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {w₁ w₂ : ℝ → X}
    (hw₁ : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀₁ ε₁ w₁)
    (hw₂ : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀₂ ε₂ w₂)
    (hInt₁ : IntegrableOn (vfiideForcing G F₁ F₂ b w₁) (Icc 0 b))
    (hInt₂ : IntegrableOn (vfiideForcing G F₁ F₂ b w₂) (Icc 0 b)) :
    ‖hw₁.toImpulsivePB γ - hw₂.toImpulsivePB γ‖ ≤
      ((ε₁ + ε₂) * M * (b + (n : ℝ)) + M * ‖w₀₁ - w₀₂‖) * (∏ k : Fin n, (1 + M * L_I k)) *
        Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2)) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hb⟩)
  have hF₂_diff : ∀ σ ∈ Icc 0 b, ‖(∫ ς in (0 : ℝ)..b, F₂ σ ς (hw₁.toImpulsivePC ς)) -
      ∫ ς in (0 : ℝ)..b, F₂ σ ς (hw₂.toImpulsivePC ς)‖ ≤
      ∫ ς in (0 : ℝ)..b, (0 : ℝ) * ‖hw₁.toImpulsivePC ς - hw₂.toImpulsivePC ς‖ := by
    intro σ hσ
    rw [intervalIntegral.integral_congr fun ς hς ↦ hF₂_const σ hσ ς (Set.uIcc_of_le hb ▸ hς) _ _,
      sub_self, norm_zero]
    exact intervalIntegral.integral_nonneg hb fun _ _ ↦ mul_nonneg le_rfl (norm_nonneg _)
  have hθ0 : vfiideFredholmSmallness M L_G L_F₁ 0 b L_I τ < 1 := by
    rw [vfiideFredholmSmallness_zero_fredholm]; exact zero_lt_one
  have hpt := vfiide_close_gronwall_pt S b τ G F₁ F₂ I w₀₁ w₀₂ hb hτ_mono hτ hM
    hL_G hL_F₁ le_rfl hL_I hG_lip hF₁_lip hI_lip hε₁ hε₂ hw₁.toImpulsivePC hw₂.toImpulsivePC
    (integrableOn_vfiideForcing_congr hInt₁ hw₁.toImpulsivePC_eqOn)
    (integrableOn_vfiideForcing_congr hInt₂ hw₂.toImpulsivePC_eqOn)
    (intervalIntegrable_volterra_inner_pair hF₁ hw₁.toImpulsivePC hw₂.toImpulsivePC) hF₂_diff
    (approx_close_eval S b τ G F₁ F₂ I w₀₁ hτ_mono hτ hM hw₁ hInt₁)
    (approx_close_eval S b τ G F₁ F₂ I w₀₂ hτ_mono hτ hM hw₂ hInt₂) hθ0
  have hcheb := vfiide_chebyshev_of_gronwall_pt τ w₀₁ w₀₂ hb hτ hM_nn hL_G hL_F₁ le_rfl hL_I
    hε₁ hε₂ hw₁.toImpulsivePC hw₂.toImpulsivePC hθ0 hpt
  simp only [mul_zero, zero_mul, zero_div, add_zero, mul_one] at hcheb
  have hE_nn : 0 ≤ (∏ k : Fin n, (1 + M * L_I k)) *
      Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2)) :=
    mul_nonneg (Finset.prod_nonneg fun k _ ↦ by linarith [mul_nonneg hM_nn (hL_I k)])
      (Real.exp_nonneg _)
  have hbn : (ε₁ + ε₂) * M * b + M * ‖w₀₁ - w₀₂‖ ≤
      (ε₁ + ε₂) * M * (b + (n : ℝ)) + M * ‖w₀₁ - w₀₂‖ :=
    add_le_add ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg n))
      (mul_nonneg (add_nonneg hε₁ hε₂) hM_nn)).trans_eq (by ring)) le_rfl
  have hbie := bielecki_sub_le_of_chebyshev hγ hw₁.toImpulsivePC hw₂.toImpulsivePC
    (hw₁.toImpulsivePB γ) (hw₂.toImpulsivePB γ) hw₁.toImpulsivePC_eqOn hw₂.toImpulsivePC_eqOn
    (hw₁.toImpulsivePB_eqOn γ) (hw₂.toImpulsivePB_eqOn γ) hcheb
  calc ‖hw₁.toImpulsivePB γ - hw₂.toImpulsivePB γ‖
      ≤ ((ε₁ + ε₂) * M * b + M * ‖w₀₁ - w₀₂‖) * ((∏ k : Fin n, (1 + M * L_I k)) *
          Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2))) := hbie
    _ ≤ ((ε₁ + ε₂) * M * (b + (n : ℝ)) + M * ‖w₀₁ - w₀₂‖) * ((∏ k : Fin n, (1 + M * L_I k)) *
          Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2))) := mul_le_mul_of_nonneg_right
          hbn hE_nn
    _ = _ := by ring

/-- **Continuous initial-value dependence for exact (`0`-approximate) solutions (Remark 6.3(i)).**
Specializes `vfiide_approx_sub_le_of_small_fredholm` to `ε₁ = ε₂ = 0`. -/
theorem vfiide_approx_continuous_dependence_of_small_fredholm
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀₁ w₀₂ : X)
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ Icc 0 b ×ˢ univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ Icc 0 b ×ˢ univ))
    {M L_G L_F₁ L_F₂ : ℝ} {L_I : Fin n → ℝ}
    (hb : 0 ≤ b) (hτ_mono : StrictMono τ) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hM : ∀ t ∈ Icc 0 b, ‖S.realOperator t‖ ≤ M) (hγ : 0 ≤ γ)
    (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁) (hL_F₂ : 0 ≤ L_F₂) (hL_I : ∀ k : Fin n, 0 ≤ L_I k)
    (hG_lip : ∀ t ∈ Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hF₁_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : X, ‖F₁ t σ u - F₁ t σ v‖ ≤ L_F₁ * ‖u - v‖)
    (hF₂_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : X, ‖F₂ t σ u - F₂ t σ v‖ ≤ L_F₂ * ‖u - v‖)
    (hI_lip : ∀ k : Fin n, ∀ u v : X, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖)
    {w₁ w₂ : ℝ → X}
    (hw₁ : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀₁ 0 w₁)
    (hw₂ : IsVFIIDEApproxSolution S b τ G F₁ F₂ I w₀₂ 0 w₂)
    (hInt₁ : IntegrableOn (vfiideForcing G F₁ F₂ b w₁) (Icc 0 b))
    (hInt₂ : IntegrableOn (vfiideForcing G F₁ F₂ b w₂) (Icc 0 b))
    (hθ : vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ < 1) :
    let E_b := (∏ k : Fin n, (1 + M * L_I k)) *
      Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2))
    let C := M * ‖w₀₁ - w₀₂‖ * (1 + M * L_G * L_F₂ * b ^ 2 * E_b /
      (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ)) * E_b
    ‖hw₁.toImpulsivePC - hw₂.toImpulsivePC‖ ≤ C ∧
      ‖hw₁.toImpulsivePB γ - hw₂.toImpulsivePB γ‖ ≤ C := by
  have h := vfiide_approx_sub_le_of_small_fredholm S b τ γ G F₁ F₂ I w₀₁ w₀₂ hF₁ hF₂
    hb hτ_mono hτ hM hγ hL_G hL_F₁ hL_F₂ hL_I hG_lip hF₁_lip hF₂_lip hI_lip le_rfl le_rfl
    hw₁ hw₂ hInt₁ hInt₂ hθ
  simpa only [add_zero, zero_mul, zero_add] using h.2

/-- **Continuous initial-value dependence for mild solutions under Fredholm smallness.**
Directly applies to mild solutions `IsVFIIDEMildSolution` (without requiring differentiability)
whenever `vfiideFredholmSmallness < 1`, even if the Picard contraction constant `L_R ≥ 1` for
all `γ > 0`. -/
theorem vfiide_mildSolution_continuous_dependence_of_small_fredholm
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ) (γ : ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀₁ w₀₂ : X)
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ Icc 0 b ×ˢ univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ Icc 0 b ×ˢ univ))
    {M L_G L_F₁ L_F₂ : ℝ} {L_I : Fin n → ℝ}
    (hb : 0 ≤ b) (hτ_mono : StrictMono τ) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hM : ∀ t ∈ Icc 0 b, ‖S.realOperator t‖ ≤ M) (hγ : 0 ≤ γ)
    (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁) (hL_F₂ : 0 ≤ L_F₂) (hL_I : ∀ k : Fin n, 0 ≤ L_I k)
    (hG_lip : ∀ t ∈ Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hF₁_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : X, ‖F₁ t σ u - F₁ t σ v‖ ≤ L_F₁ * ‖u - v‖)
    (hF₂_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : X, ‖F₂ t σ u - F₂ t σ v‖ ≤ L_F₂ * ‖u - v‖)
    (hI_lip : ∀ k : Fin n, ∀ u v : X, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖)
    {w₁ w₂ : ℝ → X}
    (hw₁ : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀₁ w₁)
    (hw₂ : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀₂ w₂)
    (hInt₁ : IntegrableOn (vfiideForcing G F₁ F₂ b w₁) (Icc 0 b))
    (hInt₂ : IntegrableOn (vfiideForcing G F₁ F₂ b w₂) (Icc 0 b))
    (hθ : vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ < 1) :
    let E₁ := volterraImpulseFactor (fun _ _ ↦ M * L_G)
      (fun _ _ _ ↦ M * L_G * L_F₁) (fun k _ ↦ M * L_I k) τ
    let E_b := (∏ k : Fin n, (1 + M * L_I k)) *
      Real.exp (M * L_G * b + M * L_G * L_F₁ * (b ^ 2 / 2))
    let C := M * ‖w₀₁ - w₀₂‖ * (1 + M * L_G * L_F₂ * b ^ 2 * E_b /
      (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ)) * E_b
    (∀ t ∈ Icc 0 b, ‖w₁ t - w₂ t‖ ≤ (M * ‖w₀₁ - w₀₂‖ + (M * L_G * L_F₂ * t) *
      ((∫ ς in (0 : ℝ)..b, (M * ‖w₀₁ - w₀₂‖) * E₁ ς) /
        (1 - vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ))) * E₁ t) ∧
      ‖hw₁.toImpulsivePC - hw₂.toImpulsivePC‖ ≤ C ∧
      ‖hw₁.toImpulsivePB γ - hw₂.toImpulsivePB γ‖ ≤ C := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hb⟩)
  have hClose : ∀ (w₀ : X) (w : ℝ → X) (hw : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀ w),
      ∀ t ∈ Icc 0 b, ‖hw.toImpulsivePC t - vfiideEval S b τ G F₁ F₂ I w₀ hw.toImpulsivePC t‖
        ≤ (0 : ℝ) * M * t := fun w₀ w hw t ht ↦ by
    rw [hw.toImpulsivePC_eqOn ht,
      vfiideEval_congr_Icc S b (fun k ↦ (hτ k).1.le) G F₁ F₂ I w₀ ht hw.toImpulsivePC_eqOn,
      ← hw.eq_eval ht, sub_self, norm_zero]; simp
  have hpt := vfiide_close_gronwall_pt S b τ G F₁ F₂ I w₀₁ w₀₂ hb hτ_mono hτ hM
    hL_G hL_F₁ hL_F₂ hL_I hG_lip hF₁_lip hI_lip le_rfl le_rfl hw₁.toImpulsivePC hw₂.toImpulsivePC
    (integrableOn_vfiideForcing_congr hInt₁ hw₁.toImpulsivePC_eqOn)
    (integrableOn_vfiideForcing_congr hInt₂ hw₂.toImpulsivePC_eqOn)
    (intervalIntegrable_volterra_inner_pair hF₁ hw₁.toImpulsivePC hw₂.toImpulsivePC)
    (norm_fredholm_inner_sub_le_of_lip hb hF₂ hF₂_lip hw₁.toImpulsivePC hw₂.toImpulsivePC)
    (hClose w₀₁ w₁ hw₁) (hClose w₀₂ w₂ hw₂) hθ
  have hcheb := vfiide_chebyshev_of_gronwall_pt τ w₀₁ w₀₂ hb hτ hM_nn hL_G hL_F₁ hL_F₂ hL_I
    le_rfl le_rfl hw₁.toImpulsivePC hw₂.toImpulsivePC hθ hpt
  simp only [add_zero, zero_mul, zero_add] at hpt hcheb
  refine ⟨fun t ht ↦ ?_, hcheb, bielecki_sub_le_of_chebyshev hγ hw₁.toImpulsivePC
    hw₂.toImpulsivePC (hw₁.toImpulsivePB γ) (hw₂.toImpulsivePB γ) hw₁.toImpulsivePC_eqOn
    hw₂.toImpulsivePC_eqOn (hw₁.toImpulsivePB_eqOn γ) (hw₂.toImpulsivePB_eqOn γ) hcheb⟩
  have h := hpt t ht; rwa [hw₁.toImpulsivePC_eqOn ht, hw₂.toImpulsivePC_eqOn ht] at h

/-- **Uniqueness of mild solutions under Fredholm smallness (Remark 6.3(ii)).**
Whenever `(H1)–(H3)` and `vfiideFredholmSmallness < 1` hold, two mild solutions sharing the same
initial value agree pointwise on `[0, b]`, even when the Picard contraction constant satisfies
`L_R ≥ 1` for every `γ > 0`. -/
theorem vfiide_mildSolution_unique_of_small_fredholm
    (S : StronglyContinuousSemigroup X) (b : ℝ) {n : ℕ} (τ : Fin n → ℝ)
    (G : ℝ → X → X → X → X) (F₁ F₂ : ℝ → ℝ → X → X) (I : Fin n → X → X) (w₀₁ w₀₂ : X)
    (hF₁ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₁ p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ Icc 0 b ×ˢ univ))
    (hF₂ : ContinuousOn (fun p : ℝ × ℝ × X ↦ F₂ p.1 p.2.1 p.2.2) (Icc 0 b ×ˢ Icc 0 b ×ˢ univ))
    {M L_G L_F₁ L_F₂ : ℝ} {L_I : Fin n → ℝ}
    (hb : 0 ≤ b) (hτ_mono : StrictMono τ) (hτ : ∀ k : Fin n, 0 < τ k ∧ τ k < b)
    (hM : ∀ t ∈ Icc 0 b, ‖S.realOperator t‖ ≤ M)
    (hL_G : 0 ≤ L_G) (hL_F₁ : 0 ≤ L_F₁) (hL_F₂ : 0 ≤ L_F₂) (hL_I : ∀ k : Fin n, 0 ≤ L_I k)
    (hG_lip : ∀ t ∈ Icc 0 b, ∀ v₁ v₂ v₃ w₁ w₂ w₃ : X,
      ‖G t v₁ v₂ v₃ - G t w₁ w₂ w₃‖ ≤ L_G * (‖v₁ - w₁‖ + ‖v₂ - w₂‖ + ‖v₃ - w₃‖))
    (hF₁_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : X, ‖F₁ t σ u - F₁ t σ v‖ ≤ L_F₁ * ‖u - v‖)
    (hF₂_lip : ∀ t ∈ Icc 0 b, ∀ σ ∈ Icc 0 b, ∀ u v : X, ‖F₂ t σ u - F₂ t σ v‖ ≤ L_F₂ * ‖u - v‖)
    (hI_lip : ∀ k : Fin n, ∀ u v : X, ‖I k u - I k v‖ ≤ L_I k * ‖u - v‖)
    {w₁ w₂ : ℝ → X}
    (hw₁ : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀₁ w₁)
    (hw₂ : IsVFIIDEMildSolution S b τ G F₁ F₂ I w₀₂ w₂)
    (hInt₁ : IntegrableOn (vfiideForcing G F₁ F₂ b w₁) (Set.Icc 0 b))
    (hInt₂ : IntegrableOn (vfiideForcing G F₁ F₂ b w₂) (Set.Icc 0 b))
    (hθ : vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ < 1) (hw₀ : w₀₁ = w₀₂) :
    Set.EqOn w₁ w₂ (Set.Icc 0 b) := by
  obtain ⟨_, hcheb, _⟩ :=
    vfiide_mildSolution_continuous_dependence_of_small_fredholm S b τ 0 G F₁ F₂ I w₀₁ w₀₂
      hF₁ hF₂ hb hτ_mono hτ hM le_rfl hL_G hL_F₁ hL_F₂ hL_I hG_lip hF₁_lip hF₂_lip hI_lip
      hw₁ hw₂ hInt₁ hInt₂ hθ
  simp only [hw₀, sub_self, norm_zero, mul_zero, zero_mul] at hcheb
  intro t ht
  have hle0 := ((hw₁.toImpulsivePC - hw₂.toImpulsivePC).norm_apply_le_norm t).trans hcheb
  rw [ImpulsivePC.sub_apply, hw₁.toImpulsivePC_eqOn ht, hw₂.toImpulsivePC_eqOn ht] at hle0
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))

end RepairedDataDependence

end

end Papers.arxiv_1908_09545

end

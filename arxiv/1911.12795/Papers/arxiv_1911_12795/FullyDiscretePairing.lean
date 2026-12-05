module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_12795.FullyDiscreteStability
public import Papers.arxiv_1911_12795.SemidiscreteError

import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fully Discrete Error Equation, Trace Bounds, and Clamped Global-to-Broken Pairing

This module formalizes Section 4.2 error-equation and trace-pairing foundations for Danumjaya and
Balaje (`arXiv:1911.12795v1`, `main.tex`, lines 823–876) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Fully discrete error equation (Eq. (4.5))** and single-step energy equality/bound
   (Eq. (4.7)): `fullyDiscrete_error_eq`, `fullyDiscrete_step_energy_error_eq`, and
   `fullyDiscrete_step_energy_error_le`.
2. **Global `H^s` embedding & trace estimates**: `brokenHsOfGlobal_coe_val`,
   `exists_intervalHsTrace_sq_le` (uniform pointwise squared trace bound on `IntervalHs a b s` for
   `j ≤ 3`, `7 / 2 < s`), and `isClamped_timeDeriv_of_isClamped`.
3. **Bilinear pairing of clamped global `H^s` functions against `BrokenHs`**:
   `abs_rosenauBilinear_global_poly_le` proves `|B(σ, v)| ≤ C ‖σ‖_{H^s} ‖v‖_ℰ` uniformly across
   `γ`-quasi-uniform meshes (`3 ≤ β`, `7 / 2 < s`) via `broken_three_term_pairing_sq_le` and
   1D Sobolev / Morrey trace embeddings.

## Main declarations

* `fullyDiscrete_error_eq`, `fullyDiscrete_step_energy_error_eq`,
  `fullyDiscrete_step_energy_error_le`
* `brokenHsOfGlobal_coe_val`, `exists_intervalHsTrace_sq_le`,
  `isClamped_timeDeriv_of_isClamped`
* `abs_rosenauBilinear_global_poly_le`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`, lines 823–876):
  - Eq. (4.5) (lines 830–836): `fullyDiscrete_error_eq`.
  - Eq. (4.7) (lines 869–876): `fullyDiscrete_step_energy_error_eq`,
    `fullyDiscrete_step_energy_error_le`, `abs_rosenauBilinear_global_poly_le`.

## Formalization notes

* Section 4.2 (`main.tex`, lines 837, 892): line 837 prints `\partial_t U^{n+1}` instead of
  `\partial_t u^{n+1}` in `\sigma^{n+1}`; line 892 prints `\|\sigma^{n+1}\|_{\mathcal{E}}^2`
  instead of `\|\sigma^{n+1}\|_{H^s}^2` for `B(\sigma^{n+1}, \theta^{n+1})`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Fully Discrete Error Equation (Eq. (4.5)) and Energy Step (Eq. (4.7)) -/

private lemma setIntegral_lp_sub_mul_fd {a b : ℝ}
    (f₁ f₂ g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∫ y in Ioo a b, (f₁ - f₂ : Lp ℝ 2 (volume.restrict (Ioo a b))) y * g y =
      (∫ y in Ioo a b, f₁ y * g y) - ∫ y in Ioo a b, f₂ y * g y := by
  have hae : (fun y ↦ (f₁ - f₂ : Lp ℝ 2 (volume.restrict (Ioo a b))) y * g y) =ᵐ[
      volume.restrict (Ioo a b)] fun y ↦ f₁ y * g y - f₂ y * g y := by
    filter_upwards [Lp.coeFn_sub f₁ f₂] with y hy
    rw [hy, Pi.sub_apply, sub_mul]
  have hi₁ : IntegrableOn (fun y ↦ f₁ y * g y) (Ioo a b) volume :=
    ((Lp.memLp f₁).integrable_mul (Lp.memLp g)).congr (ae_of_all _ fun _ ↦ rfl)
  have hi₂ : IntegrableOn (fun y ↦ f₂ y * g y) (Ioo a b) volume :=
    ((Lp.memLp f₂).integrable_mul (Lp.memLp g)).congr (ae_of_all _ fun _ ↦ rfl)
  exact (integral_congr_ae hae).trans (integral_sub hi₁ hi₂)

private lemma setIntegral_lp_add_mul_fd {a b : ℝ}
    (f₁ f₂ g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∫ y in Ioo a b, (f₁ + f₂ : Lp ℝ 2 (volume.restrict (Ioo a b))) y * g y =
      (∫ y in Ioo a b, f₁ y * g y) + ∫ y in Ioo a b, f₂ y * g y := by
  have hae : (fun y ↦ (f₁ + f₂ : Lp ℝ 2 (volume.restrict (Ioo a b))) y * g y) =ᵐ[
      volume.restrict (Ioo a b)] fun y ↦ f₁ y * g y + f₂ y * g y := by
    filter_upwards [Lp.coeFn_add f₁ f₂] with y hy
    rw [hy, Pi.add_apply, add_mul]
  have hi₁ : IntegrableOn (fun y ↦ f₁ y * g y) (Ioo a b) volume :=
    ((Lp.memLp f₁).integrable_mul (Lp.memLp g)).congr (ae_of_all _ fun _ ↦ rfl)
  have hi₂ : IntegrableOn (fun y ↦ f₂ y * g y) (Ioo a b) volume :=
    ((Lp.memLp f₂).integrable_mul (Lp.memLp g)).congr (ae_of_all _ fun _ ↦ rfl)
  exact (integral_congr_ae hae).trans (integral_add hi₁ hi₂)

private lemma rosenauBilinear_sub_left_self_fd {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ)
    {s : ℝ} (w v : BrokenHs hx s) :
    rosenauBilinear hx β σ₀ σ₁ (w - v) w =
      (1 / 2 : ℝ) * (rosenauBilinear hx β σ₀ σ₁ w w - rosenauBilinear hx β σ₀ σ₁ v v +
        rosenauBilinear hx β σ₀ σ₁ (w - v) (w - v)) := by
  simp only [map_sub, LinearMap.sub_apply, rosenauBilinear_symm hx β σ₀ σ₁ w v]
  ring

private lemma integrable_lp_two_sq_fd {a b : ℝ} (z : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    Integrable (fun y ↦ (z y) ^ 2) (volume.restrict (Ioo a b)) :=
  ((Lp.memLp z).integrable_mul (Lp.memLp z)).congr (ae_of_all _ fun y ↦ (sq (z y)).symm)

private lemma lp_two_norm_sq_eq_integral_fd {a b : ℝ} (z : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ‖z‖ ^ 2 = ∫ y in Ioo a b, (z y) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq z]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs])

private lemma integral_sub_mul_self_eq_half_fd {a b : ℝ}
    (w v : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∫ y in Ioo a b, (w - v : Lp ℝ 2 (volume.restrict (Ioo a b))) y * w y =
      (1 / 2 : ℝ) * (‖w‖ ^ 2 - ‖v‖ ^ 2 + ‖w - v‖ ^ 2) := by
  have hae : (fun y ↦ (w - v : Lp ℝ 2 (volume.restrict (Ioo a b))) y * w y) =ᵐ[
      volume.restrict (Ioo a b)] fun y ↦
      (1 / 2 : ℝ) * ((w y) ^ 2 - (v y) ^ 2 +
        ((w - v : Lp ℝ 2 (volume.restrict (Ioo a b))) y) ^ 2) := by
    filter_upwards [Lp.coeFn_sub w v] with y hy
    rw [hy, Pi.sub_apply, sub_mul_self_eq_half (w y) (v y)]
  have hsub_int : Integrable (fun y ↦ (w y) ^ 2 - (v y) ^ 2) (volume.restrict (Ioo a b)) :=
    (integrable_lp_two_sq_fd w).sub (integrable_lp_two_sq_fd v)
  rw [integral_congr_ae hae, integral_const_mul,
    integral_add hsub_int (integrable_lp_two_sq_fd (w - v)),
    integral_sub (integrable_lp_two_sq_fd w) (integrable_lp_two_sq_fd v),
    ← lp_two_norm_sq_eq_integral_fd w, ← lp_two_norm_sq_eq_integral_fd v,
    ← lp_two_norm_sq_eq_integral_fd (w - v)]

private lemma setIntegral_smul_lp_mul_fd {a b : ℝ} (c : ℝ)
    (w v : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∫ y in Ioo a b, (c • w : Lp ℝ 2 (volume.restrict (Ioo a b))) y * v y =
      c * ∫ y in Ioo a b, w y * v y := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c w] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **Fully discrete error equation (Eq. (4.5), `main.tex:830–836`)**: subtracting the
fixed-time DG weak formulation at `(u(t_{n+1}), u_t(t_{n+1}))` from the backward Euler DGFEM
identity at `U^{n+1}` and applying Wheeler Galerkin orthogonality to `∂_t u^{n+1}` yields
`(∂_t θ^{n+1}, χ) + B(∂_t θ^{n+1}, χ) = (∂_t η^{n+1}, χ) + (f(U^{n+1})_x - f(u^{n+1})_x, χ) +`
`(σ^{n+1}, χ) + B(σ^{n+1}, χ)` for all `χ ∈ BrokenHsPolySpace hx s k`, where
`σ^{n+1} = u_t(t_{n+1}) - ∂_t u^{n+1}`. -/
theorem fullyDiscrete_error_eq {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) {k : ℕ}
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf_cd : ContDiff ℝ 1 f)
    {Δt : ℝ} {M : ℕ} {t : ℕ → ℝ} {u u_t : ℝ → IntervalHs a b s}
    {U : ℕ → BrokenHsPolySpace hx s k}
    (hbe : IsBackwardEulerSol hx β σ₀ σ₁ f' Δt M U) {n : ℕ} (hn : n < M)
    (hweak : IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t (t (n + 1))))
      (brokenFluxDeriv hx hf_cd (brokenHsOfGlobal hx s (u (t (n + 1)))))) :
    let u_tilde : ℕ → BrokenHsPolySpace hx s k :=
      fun m ↦ wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u (t m))
    let θ : ℕ → BrokenHsPolySpace hx s k := fun m ↦ U m - u_tilde m
    let η : ℕ → BrokenHs hx s := fun m ↦ brokenHsOfGlobal hx s (u (t m)) - (u_tilde m).1
    let σ_b : BrokenHs hx s := brokenHsOfGlobal hx s
      (u_t (t (n + 1)) - backwardDiff Δt (fun m ↦ u (t m)) (n + 1))
    ∀ χ : BrokenHsPolySpace hx s k,
      (∫ y in Ioo a b, (backwardDiff Δt θ (n + 1)).1.1 y * χ.1.1 y) +
          rosenauBilinear hx β σ₀ σ₁ (backwardDiff Δt θ (n + 1)).1 χ.1 =
        (∫ y in Ioo a b, (backwardDiff Δt η (n + 1)).1 y * χ.1.1 y) +
          brokenNonlinDiffPair hx f' (U (n + 1)).1
            (brokenHsOfGlobal hx s (u (t (n + 1)))) χ.1 +
          ((∫ y in Ioo a b, σ_b.1 y * χ.1.1 y) +
            rosenauBilinear hx β σ₀ σ₁ σ_b χ.1) := by
  intro u_tilde θ η σ_b χ
  have hbe_n := (isBackwardEulerSol_iff hx β σ₀ σ₁ f' Δt M U).mp hbe n hn χ
  have hw := (isRosenauWeakSolAt_iff ..).mp hweak χ.1
  have hflux :
      ∫ y in Ioo a b,
          brokenFluxDeriv hx hf_cd (brokenHsOfGlobal hx s (u (t (n + 1)))) y * χ.1.1 y =
        brokenNonlinDerivPair hx f' (brokenHsOfGlobal hx s (u (t (n + 1)))) χ.1 := by
    rw [integral_brokenFluxDeriv_mul_of_gt_half hx hf_cd (by linarith)
        (brokenHsOfGlobal hx s (u (t (n + 1)))) χ.1,
      brokenNonlinDerivPair_def]
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [(hf _).deriv]
  rw [hflux] at hw
  have hdu_def : backwardDiff Δt θ (n + 1) =
      backwardDiff Δt U (n + 1) -
        wheelerProj hx β hσ₀ hσ₁ hs k hcoerc
          (backwardDiff Δt (fun m ↦ u (t m)) (n + 1)) := by
    simp only [backwardDiff_apply, θ, u_tilde, map_smul, map_sub]
    module
  have hdη_def : backwardDiff Δt η (n + 1) =
      brokenHsOfGlobal hx s (backwardDiff Δt (fun m ↦ u (t m)) (n + 1)) -
        (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc
          (backwardDiff Δt (fun m ↦ u (t m)) (n + 1))).1 := by
    simp only [backwardDiff_apply, η, u_tilde, map_smul, map_sub,
      SetLike.val_smul, Submodule.coe_sub]
    module
  have hσ_def : σ_b =
      brokenHsOfGlobal hx s (u_t (t (n + 1))) -
        brokenHsOfGlobal hx s (backwardDiff Δt (fun m ↦ u (t m)) (n + 1)) := by
    dsimp only [σ_b]
    rw [map_sub]
  have hdiff_broken : (backwardDiff Δt θ (n + 1)).1 - backwardDiff Δt η (n + 1) =
      (backwardDiff Δt U (n + 1)).1 -
        (brokenHsOfGlobal hx s (u_t (t (n + 1))) - σ_b) := by
    rw [hdu_def, hdη_def, hσ_def]
    simp only [Submodule.coe_sub]
    abel
  have hdiff_L2 :
      (∫ y in Ioo a b, (backwardDiff Δt θ (n + 1)).1.1 y * χ.1.1 y) -
        (∫ y in Ioo a b, (backwardDiff Δt η (n + 1)).1 y * χ.1.1 y) =
      (∫ y in Ioo a b, (backwardDiff Δt U (n + 1)).1.1 y * χ.1.1 y) -
        (∫ y in Ioo a b, (brokenHsOfGlobal hx s (u_t (t (n + 1)))).1 y * χ.1.1 y) +
        (∫ y in Ioo a b, σ_b.1 y * χ.1.1 y) := by
    have hcoe : (backwardDiff Δt θ (n + 1)).1.1 - (backwardDiff Δt η (n + 1)).1 =
        (backwardDiff Δt U (n + 1)).1.1 -
          (brokenHsOfGlobal hx s (u_t (t (n + 1)))).1 + σ_b.1 := by
      have h1 := congrArg Subtype.val hdiff_broken
      change (backwardDiff Δt θ (n + 1)).1.1 - (backwardDiff Δt η (n + 1)).1 =
        (backwardDiff Δt U (n + 1)).1.1 -
          ((brokenHsOfGlobal hx s (u_t (t (n + 1)))).1 - σ_b.1) at h1
      rw [h1]; abel
    rw [← setIntegral_lp_sub_mul_fd, hcoe, setIntegral_lp_add_mul_fd, setIntegral_lp_sub_mul_fd]
  have hB_gal :
      rosenauBilinear hx β σ₀ σ₁ (backwardDiff Δt η (n + 1)) χ.1 = 0 := by
    rw [hdη_def]
    exact wheelerProj_galerkin_orthogonality hx β hσ₀ hσ₁ hs k hcoerc _ χ
  have hdiff_B :
      rosenauBilinear hx β σ₀ σ₁ (backwardDiff Δt θ (n + 1)).1 χ.1 =
        rosenauBilinear hx β σ₀ σ₁ (backwardDiff Δt U (n + 1)).1 χ.1 -
          rosenauBilinear hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t (t (n + 1)))) χ.1 +
          rosenauBilinear hx β σ₀ σ₁ σ_b χ.1 := by
    have h1 := congrArg (fun z ↦ rosenauBilinear hx β σ₀ σ₁ z χ.1) hdiff_broken
    simp only [map_sub, LinearMap.sub_apply, hB_gal, sub_zero] at h1
    linarith
  rw [brokenNonlinDiffPair_def]
  linarith

/-- **Single-step error equality (Eq. (4.7), `main.tex:869–876`)**: instantiating
Eq. (4.5) with `χ = θ^{n+1}` and multiplying by `Δt` yields
`(θ^{n+1} - θ^n, θ^{n+1}) + B(θ^{n+1} - θ^n, θ^{n+1}) = (η^{n+1} - η^n, θ^{n+1}) +`
`Δt * brokenNonlinDiffPair ... + Δt * ((σ^{n+1}, θ^{n+1}) + B(σ^{n+1}, θ^{n+1}))`. -/
theorem fullyDiscrete_step_energy_error_eq {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) {k : ℕ}
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf_cd : ContDiff ℝ 1 f)
    {Δt : ℝ} (hΔt : 0 < Δt) {M : ℕ} {t : ℕ → ℝ} {u u_t : ℝ → IntervalHs a b s}
    {U : ℕ → BrokenHsPolySpace hx s k}
    (hbe : IsBackwardEulerSol hx β σ₀ σ₁ f' Δt M U) {n : ℕ} (hn : n < M)
    (hweak : IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t (t (n + 1))))
      (brokenFluxDeriv hx hf_cd (brokenHsOfGlobal hx s (u (t (n + 1)))))) :
    let θ : ℕ → BrokenHsPolySpace hx s k :=
      fun m ↦ U m - wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u (t m))
    let η : ℕ → BrokenHs hx s := fun m ↦
      brokenHsOfGlobal hx s (u (t m)) - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u (t m))).1
    let σ_val : IntervalHs a b s :=
      u_t (t (n + 1)) - backwardDiff Δt (fun m ↦ u (t m)) (n + 1)
    let σ_b : BrokenHs hx s := brokenHsOfGlobal hx s σ_val
    (∫ y in Ioo a b, (θ (n + 1) - θ n).1.1 y * (θ (n + 1)).1.1 y) +
        rosenauBilinear hx β σ₀ σ₁ (θ (n + 1) - θ n).1 (θ (n + 1)).1 =
      (∫ y in Ioo a b, (η (n + 1) - η n).1 y * (θ (n + 1)).1.1 y) +
        Δt * brokenNonlinDiffPair hx f' (U (n + 1)).1
          (brokenHsOfGlobal hx s (u (t (n + 1)))) (θ (n + 1)).1 +
        Δt * ((∫ y in Ioo a b, σ_b.1 y * (θ (n + 1)).1.1 y) +
          rosenauBilinear hx β σ₀ σ₁ σ_b (θ (n + 1)).1) := by
  intro θ η σ_val σ_b
  have herr := fullyDiscrete_error_eq hx β σ₀ σ₁ hσ₀ hσ₁ hs hcoerc hf hf_cd hbe hn hweak (θ (n + 1))
  dsimp only at herr
  have hθ_coe : (backwardDiff Δt θ (n + 1)).1.1 =
      Δt⁻¹ • (θ (n + 1) - θ n).1.1 := by
    rw [backwardDiff_apply, Nat.add_sub_cancel, SetLike.val_smul, SetLike.val_smul]
  have hη_coe : (backwardDiff Δt η (n + 1)).1 =
      Δt⁻¹ • (η (n + 1) - η n).1 := by
    rw [backwardDiff_apply, Nat.add_sub_cancel, SetLike.val_smul]
  have hθ_B : rosenauBilinear hx β σ₀ σ₁ (backwardDiff Δt θ (n + 1)).1 (θ (n + 1)).1 =
      Δt⁻¹ * rosenauBilinear hx β σ₀ σ₁ (θ (n + 1) - θ n).1 (θ (n + 1)).1 := by
    rw [backwardDiff_apply, Nat.add_sub_cancel, SetLike.val_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  rw [hθ_coe, hη_coe, setIntegral_smul_lp_mul_fd, setIntegral_smul_lp_mul_fd, hθ_B] at herr
  have hmul := congrArg (Δt * ·) herr
  have hL : Δt * ((Δt⁻¹ * ∫ y in Ioo a b, (θ (n + 1) - θ n).1.1 y * (θ (n + 1)).1.1 y) +
        Δt⁻¹ * rosenauBilinear hx β σ₀ σ₁ (θ (n + 1) - θ n).1 (θ (n + 1)).1) =
      (∫ y in Ioo a b, (θ (n + 1) - θ n).1.1 y * (θ (n + 1)).1.1 y) +
        rosenauBilinear hx β σ₀ σ₁ (θ (n + 1) - θ n).1 (θ (n + 1)).1 := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hΔt.ne', one_mul, one_mul]
  have hR : Δt * ((Δt⁻¹ * ∫ y in Ioo a b, (η (n + 1) - η n).1 y * (θ (n + 1)).1.1 y) +
        brokenNonlinDiffPair hx f' (U (n + 1)).1
          (brokenHsOfGlobal hx s (u (t (n + 1)))) (θ (n + 1)).1 +
        ((∫ y in Ioo a b, σ_b.1 y * (θ (n + 1)).1.1 y) +
          rosenauBilinear hx β σ₀ σ₁ σ_b (θ (n + 1)).1)) =
      (∫ y in Ioo a b, (η (n + 1) - η n).1 y * (θ (n + 1)).1.1 y) +
        Δt * brokenNonlinDiffPair hx f' (U (n + 1)).1
          (brokenHsOfGlobal hx s (u (t (n + 1)))) (θ (n + 1)).1 +
        Δt * ((∫ y in Ioo a b, σ_b.1 y * (θ (n + 1)).1.1 y) +
          rosenauBilinear hx β σ₀ σ₁ σ_b (θ (n + 1)).1) := by
    rw [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hΔt.ne', one_mul]
  rw [hL, hR] at hmul
  exact hmul

/-- **Single-step discrete error-energy inequality**: applying discrete polarization
(`sub_mul_self_eq_half`), symmetry, and coercivity to `fullyDiscrete_step_energy_error_eq` gives
`E(n + 1) - E(n) ≤ 2 (η^{n+1} - η^n, θ^{n+1}) + 2 Δt brokenNonlinDiffPair ... +`
`2 Δt ((σ^{n+1}, θ^{n+1}) + B(σ^{n+1}, θ^{n+1}))` where `E(m) = ‖θ^m‖² + B(θ^m, θ^m)`. -/
theorem fullyDiscrete_step_energy_error_le {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) {k : ℕ}
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf_cd : ContDiff ℝ 1 f)
    {Δt : ℝ} (hΔt : 0 < Δt) {M : ℕ} {t : ℕ → ℝ} {u u_t : ℝ → IntervalHs a b s}
    {U : ℕ → BrokenHsPolySpace hx s k}
    (hbe : IsBackwardEulerSol hx β σ₀ σ₁ f' Δt M U) {n : ℕ} (hn : n < M)
    (hweak : IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t (t (n + 1))))
      (brokenFluxDeriv hx hf_cd (brokenHsOfGlobal hx s (u (t (n + 1)))))) :
    let θ : ℕ → BrokenHsPolySpace hx s k :=
      fun m ↦ U m - wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u (t m))
    let η : ℕ → BrokenHs hx s := fun m ↦
      brokenHsOfGlobal hx s (u (t m)) - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u (t m))).1
    let σ_b : BrokenHs hx s := brokenHsOfGlobal hx s
      (u_t (t (n + 1)) - backwardDiff Δt (fun m ↦ u (t m)) (n + 1))
    let E : ℕ → ℝ := fun m ↦ ‖(θ m).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (θ m).1 (θ m).1
    E (n + 1) - E n ≤
      2 * (∫ y in Ioo a b, (η (n + 1) - η n).1 y * (θ (n + 1)).1.1 y) +
        2 * Δt * brokenNonlinDiffPair hx f' (U (n + 1)).1
          (brokenHsOfGlobal hx s (u (t (n + 1)))) (θ (n + 1)).1 +
        2 * Δt * ((∫ y in Ioo a b, σ_b.1 y * (θ (n + 1)).1.1 y) +
          rosenauBilinear hx β σ₀ σ₁ σ_b (θ (n + 1)).1) := by
  intro θ η σ_b E
  have heq := fullyDiscrete_step_energy_error_eq hx β σ₀ σ₁ hσ₀ hσ₁ hs hcoerc hf hf_cd hΔt hbe hn
    hweak
  dsimp only at heq
  have hθ_coe : (θ (n + 1) - θ n).1.1 = (θ (n + 1)).1.1 - (θ n).1.1 := rfl
  have hθ_b : (θ (n + 1) - θ n).1 = (θ (n + 1)).1 - (θ n).1 := rfl
  rw [hθ_coe, integral_sub_mul_self_eq_half_fd, hθ_b, rosenauBilinear_sub_left_self_fd] at heq
  have hB_nn : 0 ≤ rosenauBilinear hx β σ₀ σ₁ ((θ (n + 1)).1 - (θ n).1)
      ((θ (n + 1)).1 - (θ n).1) := by
    have h1 := hcoerc (θ (n + 1) - θ n)
    have h2 := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le (θ (n + 1) - θ n).1
    have h3 : 0 ≤ rosenauBilinear hx β σ₀ σ₁ (θ (n + 1) - θ n).1 (θ (n + 1) - θ n).1 := by
      linarith
    exact h3
  have hdiff_nn : 0 ≤ ‖(θ (n + 1)).1.1 - (θ n).1.1‖ ^ 2 := sq_nonneg _
  dsimp only [E]
  linarith

/-! ### 2. Global `H^s` Trace Bounds and Clamped Global-to-Broken Pairing -/

/-- The underlying `L²(a, b)` class of `brokenHsOfGlobal hx s w` equals `w.1` (`1 / 2 < s`). -/
theorem brokenHsOfGlobal_coe_val {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 1 / 2 < s) (w : IntervalHs a b s) :
    (brokenHsOfGlobal hx s w).1 = wkpIntervalDeriv a b ⌊s⌋₊ 0 w.1 := by
  have hs0 : 0 ≤ s := by linarith
  rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply]
  apply Lp.ext
  by_cases hN : 0 < N
  · have hab := hx.lt_of_pos hN
    have hcell : ∀ i : Fin N,
        ((brokenHsOfGlobal hx s w).1 : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo (x i.castSucc) (x i.succ))]
        TauCeti.Wkp.value ⌊s⌋₊ w.1 := fun i ↦ by
      have hlt := hx.apply_castSucc_lt_succ i
      have h1 := brokenCell_value_ae_eq hx i (brokenHsOfGlobal hx s w)
      have h_tr := wkpIntervalDeriv_ae_eq_intervalHsTrace hlt hs0 (j := 0)
        (by norm_num; linarith) (brokenCell hx i (brokenHsOfGlobal hx s w))
      have h_glob := ae_restrict_of_ae_restrict_of_subset (cell_subset_Ioo hx i)
        (wkpIntervalDeriv_ae_eq_intervalHsTrace hab hs0 (j := 0) (by norm_num; linarith) w)
      rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at h_tr h_glob
      filter_upwards [h1, h_tr, h_glob, ae_restrict_mem measurableSet_Ioo] with y hy1 hy2 hy3 hyI
      rw [← hy1, hy2, hy3, brokenCell_brokenHsOfGlobal,
        intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
          hlt (hx.isIntervalSubdivision.mem_Icc i.succ).2 hs0 (by norm_num; linarith) w]
      have hcd_y := congrArg Subtype.val (projIcc_of_mem hlt.le (Ioo_subset_Icc_self hyI))
      have hab_y := congrArg Subtype.val
        (projIcc_of_mem hab.le (Ioo_subset_Icc_self (cell_subset_Ioo hx i hyI)))
      exact congrArg (intervalHsTrace hab 0 w) (Subtype.ext (hcd_y.trans hab_y.symm))
    have hunion : ((brokenHsOfGlobal hx s w).1 : ℝ → ℝ) =ᵐ[
        volume.restrict (⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ))]
        TauCeti.Wkp.value ⌊s⌋₊ w.1 := by
      rw [EventuallyEq, ae_restrict_iUnion_iff]; exact hcell
    rwa [Measure.restrict_congr_set (iUnion_cells_ae_eq_Ioo hx)] at hunion
  · have hN0 : N = 0 := by omega
    subst hN0
    have heq : a = b :=
      hx.isIntervalSubdivision.apply_zero.symm.trans hx.isIntervalSubdivision.apply_last
    rw [EventuallyEq, ae_iff]
    exact measure_mono_null (Set.subset_univ _)
      (by rw [Measure.restrict_apply_univ, Ioo_eq_empty_of_le heq.ge, measure_empty])

private lemma norm_wkpIntervalTrace_le {a b : ℝ} (hab : a < b) :
    ∀ (m j : ℕ) (_ : j < m) (w : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m),
      ‖wkpIntervalTrace hab m j w‖ ≤
        ((b - a)⁻¹ + 1) * (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal * ‖w‖
  | 0, _, hj, _ => (Nat.not_lt_zero _ hj).elim
  | m + 1, 0, _, w => by
      rw [wkpIntervalTrace_succ_zero, ContinuousLinearMap.comp_apply, TauCeti.Wkp.firstOrderL_apply]
      have hrep := TauCeti.W1p.norm_intervalRepresentativeL_le hab (TauCeti.Wkp.firstOrder m w)
      have hfo : ‖TauCeti.Wkp.firstOrder m w‖ ≤ ‖w‖ := by
        have hsq : ‖TauCeti.Wkp.firstOrder m w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
            norm_sq_wkp_eq_sum_wkpIntervalDeriv]
          have h0 : TauCeti.W1p.value (TauCeti.Wkp.firstOrder m w) =
              wkpIntervalDeriv a b (m + 1) 0 w := by
            rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_firstOrder]
          have h1 : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m w) =
              wkpIntervalDeriv a b (m + 1) 1 w := by
            rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply,
              wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, wkpIntervalDerivStep_def]
          rw [h0, h1]
          have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1 + 1) := by
            intro l hl
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (f := fun l ↦ ‖wkpIntervalDeriv a b (m + 1) l w‖ ^ 2) (fun _ _ _ ↦ sq_nonneg _)
          rwa [Finset.sum_pair (by omega)] at hsum
        exact le_of_sq_le_sq hsq (norm_nonneg w)
      have hC_nn : 0 ≤ ((b - a)⁻¹ + 1) *
          (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal :=
        mul_nonneg (add_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le) zero_le_one)
          ENNReal.toReal_nonneg
      exact hrep.trans (mul_le_mul_of_nonneg_left hfo hC_nn)
  | m + 1, j + 1, hj, w => by
      rw [wkpIntervalTrace_succ_succ, ContinuousLinearMap.comp_apply]
      have hih := norm_wkpIntervalTrace_le hab m j (Nat.lt_of_succ_lt_succ hj)
        (wkpIntervalDerivStep a b m w)
      have hC_nn : 0 ≤ ((b - a)⁻¹ + 1) *
          (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal :=
        mul_nonneg (add_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le) zero_le_one)
          ENNReal.toReal_nonneg
      exact hih.trans (mul_le_mul_of_nonneg_left (norm_wkpIntervalDerivStep_le a b m w) hC_nn)

/-- Uniform pointwise 1D Sobolev/Morrey trace bound on `IntervalHs a b s` for `j ≤ 3` and
`7 / 2 < s`: `(intervalHsTrace hab j u p)² ≤ C * intervalHsNormSq u`. -/
theorem exists_intervalHsTrace_sq_le {a b s : ℝ} (hab : a < b) (hs : 7 / 2 < s) :
    ∃ C > 0, ∀ {j : ℕ}, j ≤ 3 → ∀ (u : IntervalHs a b s) (p : Icc a b),
      (intervalHsTrace hab j u p) ^ 2 ≤ C * intervalHsNormSq u := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set C_w1p : ℝ := ((b - a)⁻¹ + 1) *
    (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal
  set C_morrey : ℝ := fractionalMorreyConst1D (Int.fract s) * (b - a) ^ (Int.fract s - 1 / 2)
  set C_fr : ℝ := 2 * max ((b - a)⁻¹) (C_morrey ^ 2)
  set C : ℝ := max (C_w1p ^ 2) C_fr
  have hC_pos : 0 < C := by
    have h1 : 0 < (b - a)⁻¹ := inv_pos.mpr hba
    have h2 : 0 < C_fr := by dsimp [C_fr]; positivity
    exact lt_of_lt_of_le h2 (le_max_right _ _)
  refine ⟨C, hC_pos, fun {j} hj u p ↦ ?_⟩
  have hwkp_le : ‖u.1‖ ^ 2 ≤ intervalHsNormSq u := by
    rw [intervalHsNormSq_def]
    have hnn : 0 ≤ if Int.fract s = 0 then (0 : ℝ)
        else (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal := by
      split_ifs <;> positivity
    linarith
  by_cases hj_lt : j < ⌊s⌋₊
  · rw [intervalHsTrace_of_lt hab hj_lt u]
    have hpt : |wkpIntervalTrace hab ⌊s⌋₊ j u.1 p| ≤ C_w1p * ‖u.1‖ :=
      (ContinuousMap.norm_coe_le_norm (wkpIntervalTrace hab ⌊s⌋₊ j u.1) p).trans
        (norm_wkpIntervalTrace_le hab ⌊s⌋₊ j hj_lt u.1)
    have hsq : (wkpIntervalTrace hab ⌊s⌋₊ j u.1 p) ^ 2 ≤ (C_w1p * ‖u.1‖) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpt 2
    calc (wkpIntervalTrace hab ⌊s⌋₊ j u.1 p) ^ 2
        ≤ C_w1p ^ 2 * ‖u.1‖ ^ 2 := by simpa only [mul_pow] using hsq
      _ ≤ C * intervalHsNormSq u :=
          mul_le_mul (le_max_left _ _) hwkp_le (sq_nonneg _) hC_pos.le
  · have h3_le : 3 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hjeq : j = ⌊s⌋₊ := by omega
    have hfl3 : ⌊s⌋₊ = 3 := by omega
    have hs_decomp : (⌊s⌋₊ : ℝ) + Int.fract s = s := by
      have hfl := Int.floor_add_fract s
      have hnat : (⌊s⌋ : ℝ) = (⌊s⌋₊ : ℝ) := by
        exact_mod_cast (Int.natCast_floor_eq_floor (by linarith : 0 ≤ s)).symm
      linarith
    have hfr : 1 / 2 < Int.fract s := by
      have : (⌊s⌋₊ : ℝ) = 3 := by exact_mod_cast hfl3
      linarith
    have hfr0 : Int.fract s ≠ 0 := by linarith
    have hb := (intervalHsTrace_holder_bound hab hfr u).2 p
    set g := wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1
    have hg_sq : ∫ t in Ioo a b, (g t) ^ 2 = ‖g‖ ^ 2 :=
      (lp_two_norm_sq_eq_integral_fd g).symm
    have hg_le : ‖g‖ ^ 2 ≤ ‖u.1‖ ^ 2 := by
      rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
      exact Finset.single_le_sum (f := fun l ↦ ‖wkpIntervalDeriv a b ⌊s⌋₊ l u.1‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have hsl_eq : (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b g).toReal =
        intervalHsNormSq u - ‖u.1‖ ^ 2 := by
      rw [intervalHsNormSq_def]
      simp only [hfr0, ↓reduceIte]
      dsimp [g]; ring
    have hsl_nn : 0 ≤ intervalHsNormSq u - ‖u.1‖ ^ 2 := by linarith
    rw [hg_sq, hsl_eq] at hb
    have hsq_r : (intervalHsTrace hab ⌊s⌋₊ u p) ^ 2 ≤
        2 * ((b - a)⁻¹ ^ (1 / 2 : ℝ) * Real.sqrt (‖g‖ ^ 2)) ^ 2 +
          2 * (C_morrey * Real.sqrt (intervalHsNormSq u - ‖u.1‖ ^ 2)) ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at h2
      nlinarith [sq_nonneg ((b - a)⁻¹ ^ (1 / 2 : ℝ) * Real.sqrt (‖g‖ ^ 2) -
        C_morrey * Real.sqrt (intervalHsNormSq u - ‖u.1‖ ^ 2))]
    have hinv_pow : ((b - a)⁻¹ ^ (1 / 2 : ℝ)) ^ 2 = (b - a)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (inv_nonneg.mpr hba.le)]
      norm_num
    rw [mul_pow, mul_pow, hinv_pow, Real.sq_sqrt (sq_nonneg _), Real.sq_sqrt hsl_nn] at hsq_r
    have h1 : (b - a)⁻¹ * ‖g‖ ^ 2 ≤ max ((b - a)⁻¹) (C_morrey ^ 2) * ‖u.1‖ ^ 2 :=
      mul_le_mul (le_max_left _ _) hg_le (sq_nonneg _) (le_max_of_le_left (inv_nonneg.mpr hba.le))
    have h2 : C_morrey ^ 2 * (intervalHsNormSq u - ‖u.1‖ ^ 2) ≤
        max ((b - a)⁻¹) (C_morrey ^ 2) * (intervalHsNormSq u - ‖u.1‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hsl_nn
    have hfin : 2 * ((b - a)⁻¹ * ‖g‖ ^ 2) +
          2 * (C_morrey ^ 2 * (intervalHsNormSq u - ‖u.1‖ ^ 2)) ≤
        C_fr * intervalHsNormSq u := by
      dsimp [C_fr]; linarith
    rw [hjeq]
    exact hsq_r.trans (hfin.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (intervalHsNormSq_nonneg u)))

/-- Clamped boundary conditions pass to the `H^s`-strong time derivative `u_t` (`7 / 2 < s`). -/
theorem isClamped_timeDeriv_of_isClamped {a b s : ℝ} (hab : a < b) (hs : 7 / 2 < s)
    {u : ℝ → IntervalHs a b s} {u_t : IntervalHs a b s} {τ : ℝ}
    (hu_cl : ∀ r : ℝ, IsClamped hab (u r))
    (hdiff : Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t)) (𝓝[≠] τ) (𝓝 0)) :
    IsClamped hab u_t := by
  obtain ⟨C, _hC_pos, htr⟩ := exists_intervalHsTrace_sq_le hab hs
  have hpt : ∀ (j : ℕ) (_ : j ≤ 1) (p : Icc a b),
      (∀ r : ℝ, intervalHsTrace hab j (u r) p = 0) →
      intervalHsTrace hab j u_t p = 0 := by
    intro j hj p hur
    have hle : ∀ r : ℝ, (intervalHsTrace hab j u_t p) ^ 2 ≤
        C * intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t) := fun r ↦ by
      have h0 : intervalHsTrace hab j ((r - τ)⁻¹ • (u r - u τ)) p = 0 := by
        rw [map_smul, map_sub, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
          hur r, hur τ, sub_zero, smul_zero]
      have hdiff_eq : intervalHsTrace hab j u_t p =
          -intervalHsTrace hab j ((r - τ)⁻¹ • (u r - u τ) - u_t) p := by
        rw [map_sub, ContinuousMap.sub_apply, h0, zero_sub, neg_neg]
      rw [hdiff_eq, neg_sq]
      exact htr (by omega) _ p
    have hlim : Tendsto (fun r ↦ C * intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t))
        (𝓝[≠] τ) (𝓝 0) := by
      simpa only [mul_zero] using hdiff.const_mul C
    have hnonpos : (intervalHsTrace hab j u_t p) ^ 2 ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall hle)
    exact sq_eq_zero_iff.mp (le_antisymm hnonpos (sq_nonneg _))
  rw [isClamped_iff]
  refine ⟨hpt 0 (by omega) _ (fun r ↦ (hu_cl r).val_left),
    hpt 0 (by omega) _ (fun r ↦ (hu_cl r).val_right),
    hpt 1 le_rfl _ (fun r ↦ (hu_cl r).deriv_left),
    hpt 1 le_rfl _ (fun r ↦ (hu_cl r).deriv_right)⟩

private lemma nodeJump_brokenHsOfGlobal_clamped_eq_zero_of_gt_seven_halves
    {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 7 / 2 < s)
    (u : IntervalHs a b s) (hcl : IsClamped (hx.lt_of_pos (NeZero.pos N)) u) :
    (∀ n, nodeJump hx 0 n (brokenHsOfGlobal hx s u) = 0) ∧
    (∀ n, nodeJump hx 1 n (brokenHsOfGlobal hx s u) = 0) := by
  have hab := hx.lt_of_pos (NeZero.pos N)
  have hs0 : 0 ≤ s := by linarith
  have h01 : ∀ (j : ℕ), j ≤ 1 → ∀ n : Fin (N + 1),
      nodeJump hx j n (brokenHsOfGlobal hx s u) = 0 := by
    intro j hj n
    have hj_s : (j : ℝ) + 1 / 2 < s := by
      have : (j : ℝ) ≤ 1 := by exact_mod_cast hj
      linarith
    by_cases hn0 : n.1 = 0
    · have hn_eq : n = 0 := Fin.ext hn0
      subst hn_eq
      rw [nodeJump_zero_node, brokenTraceRight_apply hx j 0 (NeZero.pos N), brokenCellTrace_def,
        LinearMap.comp_apply, brokenCell_brokenHsOfGlobal,
        intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc _).1
          (hx.apply_castSucc_lt_succ _) (hx.isIntervalSubdivision.mem_Icc _).2 hs0 hj_s]
      have hpt : intervalHsTrace hab j u
          ⟨x (⟨(0 : Fin (N + 1)).1, NeZero.pos N⟩ : Fin N).castSucc,
            ⟨(hx.isIntervalSubdivision.mem_Icc _).1.trans
              (left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le).1,
            (left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le).2.trans
              (hx.isIntervalSubdivision.mem_Icc _).2⟩⟩ =
          intervalHsTrace hab j u ⟨a, left_mem_Icc.mpr hab.le⟩ :=
        congrArg (intervalHsTrace hab j u)
          (Subtype.ext (by simp [hx.isIntervalSubdivision.apply_zero]))
      rw [hpt]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · rw [hcl.val_left, neg_zero]
      · rw [hcl.deriv_left, neg_zero]
    · by_cases hnN : n.1 < N
      · exact nodeJump_brokenHsOfGlobal_interior_eq_zero hx hs0 hj_s u n
          (Nat.pos_of_ne_zero hn0) hnN
      · have hn_eq : n = Fin.last N := Fin.ext (by rw [Fin.val_last]; have := n.2; omega)
        subst hn_eq
        rw [nodeJump_last_node, brokenTraceLeft_apply hx j (Fin.last N) (NeZero.pos N),
          brokenCellTrace_def, LinearMap.comp_apply, brokenCell_brokenHsOfGlobal,
          intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc _).1
            (hx.apply_castSucc_lt_succ _) (hx.isIntervalSubdivision.mem_Icc _).2 hs0 hj_s]
        have hN : x (⟨(Fin.last N).1 - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ = b := by
          have heq : (⟨(Fin.last N).1 - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ =
              Fin.last N := Fin.ext (by simp; have := NeZero.pos N; omega)
          rw [heq]; exact hx.isIntervalSubdivision.apply_last
        have hpt : (⟨x (⟨(Fin.last N).1 - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ,
            (hx.isIntervalSubdivision.mem_Icc _).1.trans
              (right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le).1,
            (right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le).2.trans
              (hx.isIntervalSubdivision.mem_Icc _).2⟩ : Icc a b) =
            ⟨b, right_mem_Icc.mpr hab.le⟩ := Subtype.ext hN
        rw [hpt]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
        · exact hcl.val_right
        · exact hcl.deriv_right
  exact ⟨h01 0 (by omega), h01 1 le_rfl⟩

private lemma nodeAvg_brokenHsOfGlobal_eq_trace {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ}
    (hs : 0 ≤ s) {j : ℕ} (hj : (j : ℝ) + 1 / 2 < s) (u : IntervalHs a b s)
    (n : Fin (N + 1)) :
    nodeAvg hx j n (brokenHsOfGlobal hx s u) =
      intervalHsTrace (hx.lt_of_pos (NeZero.pos N)) j u
        ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ := by
  have hab := hx.lt_of_pos (NeZero.pos N)
  have hcell_pt : ∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
      brokenCellTrace hx j i (brokenHsOfGlobal hx s u) p =
        intervalHsTrace hab j u
          ⟨p.1, (hx.isIntervalSubdivision.mem_Icc i.castSucc).1.trans p.2.1,
            p.2.2.trans (hx.isIntervalSubdivision.mem_Icc i.succ).2⟩ := fun i p ↦ by
    rw [brokenCellTrace_def, LinearMap.comp_apply, brokenCell_brokenHsOfGlobal,
      intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
        (hx.apply_castSucc_lt_succ i) (hx.isIntervalSubdivision.mem_Icc i.succ).2 hs hj u p]
  by_cases hn0 : n.1 = 0
  · have hn_eq : n = 0 := Fin.ext hn0
    subst hn_eq
    rw [nodeAvg_zero_node, brokenTraceRight_apply hx j 0 (NeZero.pos N), hcell_pt]
    exact congrArg (intervalHsTrace hab j u) (Subtype.ext rfl)
  · by_cases hnN : n.1 < N
    · rw [nodeAvg_def]
      simp only [hn0, hnN, ↓reduceDIte, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
        brokenTraceLeft_apply, brokenTraceRight_apply, hcell_pt]
      have h1 : (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N).succ = n := Fin.ext (by simp; omega)
      have h2 : (⟨n.1, hnN⟩ : Fin N).castSucc = n := Fin.ext rfl
      have hw1 : intervalHsTrace hab j u ⟨x (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N).succ,
          (hx.isIntervalSubdivision.mem_Icc _).1.trans (right_mem_Icc.mpr
            (hx.apply_castSucc_lt_succ _).le).1,
          (right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le).2.trans
            (hx.isIntervalSubdivision.mem_Icc _).2⟩ =
          intervalHsTrace hab j u ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ :=
        congrArg (intervalHsTrace hab j u) (Subtype.ext (congrArg x h1))
      have hw2 : intervalHsTrace hab j u ⟨x (⟨n.1, hnN⟩ : Fin N).castSucc,
          (hx.isIntervalSubdivision.mem_Icc _).1.trans (left_mem_Icc.mpr
            (hx.apply_castSucc_lt_succ _).le).1,
          (left_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le).2.trans
            (hx.isIntervalSubdivision.mem_Icc _).2⟩ =
          intervalHsTrace hab j u ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩ :=
        congrArg (intervalHsTrace hab j u) (Subtype.ext (congrArg x h2))
      rw [hw1, hw2]; ring
    · have hn_eq : n = Fin.last N := Fin.ext (by rw [Fin.val_last]; have := n.2; omega)
      subst hn_eq
      rw [nodeAvg_last_node, brokenTraceLeft_apply hx j (Fin.last N) (NeZero.pos N), hcell_pt]
      have h1 : (⟨(Fin.last N).1 - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ =
          Fin.last N := Fin.ext (by simp; have := NeZero.pos N; omega)
      exact congrArg (intervalHsTrace hab j u) (Subtype.ext (congrArg x h1))

private lemma sum_nodeLengthScale_le {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) :
    ∑ n : Fin (N + 1), nodeLengthScale hx n ≤ 2 * (b - a) := by
  rw [Fin.sum_univ_succ]
  have h0 : nodeLengthScale hx 0 ≤ b - a := by
    rw [nodeLengthScale_def]
    simp only [Fin.val_zero, ↓reduceDIte]
    rw [← sum_cellWidth_eq_sub hx]
    exact Finset.single_le_sum (fun i _ ↦ (cellWidth_pos hx i).le) (Finset.mem_univ _)
  have hsucc : ∀ i : Fin N, nodeLengthScale hx i.succ ≤ cellWidth hx i := fun i ↦ by
    rw [nodeLengthScale_def]
    have hne0 : (i.succ : Fin (N + 1)).1 ≠ 0 := by simp
    simp only [hne0, ↓reduceDIte]
    split_ifs with hlt
    · exact (min_le_left _ _).trans_eq (congrArg (cellWidth hx) (Fin.ext (by simp)))
    · have hi_eq : N - 1 = i.1 := by have h1 := i.isLt; rw [Fin.val_succ] at hlt; omega
      exact le_of_eq (congrArg (cellWidth hx) (Fin.ext (by simp [hi_eq])))
  have hsum : ∑ i : Fin N, nodeLengthScale hx i.succ ≤ b - a :=
    (Finset.sum_le_sum fun i _ ↦ hsucc i).trans_eq (sum_cellWidth_eq_sub hx)
  linarith

/-- **Mesh-independent global-to-broken bilinear pairing bound**: for any `γ`-quasi-uniform mesh
(`3 ≤ β`, `7 / 2 < s`), clamped `σ : IntervalHs a b s`, and `v : BrokenHs hx s`,
`|B(brokenHsOfGlobal hx s σ, v)| ≤ C * √(intervalHsNormSq σ) * rosenauEnergyNorm hx β σ₀ σ₁ v`
with `C > 0` depending only on `(a, b, γ, β, σ₀, σ₁, s)`. -/
theorem abs_rosenauBilinear_global_poly_le {a b γ β σ₀ σ₁ s : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s) :
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      ∀ (σ : IntervalHs a b s), IsClamped (hx.lt_of_pos (NeZero.pos N)) σ →
      ∀ (v : BrokenHs hx s),
        |rosenauBilinear hx β σ₀ σ₁ (brokenHsOfGlobal hx s σ) v| ≤
          C * Real.sqrt (intervalHsNormSq σ) * rosenauEnergyNorm hx β σ₀ σ₁ v := by
  obtain ⟨C_tr, hCtr_pos, htr⟩ := exists_intervalHsTrace_sq_le hab hs
  have hmax_pos : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set Kβ : ℝ := γ ^ 3 * (max (b - a) 1) ^ (β - 3)
  set C_b : ℝ := 3 * (1 + Kβ / σ₀ + γ / σ₁)
  set C_M : ℝ := 1 + C_tr * (2 * (b - a) ^ 3 + 2 * (b - a))
  set C : ℝ := Real.sqrt (C_b * C_M)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hCb_pos : 0 < C_b := by positivity
  have hCM_pos : 0 < C_M := by positivity
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (mul_pos hCb_pos hCM_pos)
  refine ⟨C, hC_pos, fun {N} _ {x} hx hγ σ hσ_cl v ↦ ?_⟩
  let ρ : BrokenHs hx s := brokenHsOfGlobal hx s σ
  obtain ⟨hρ0, hρ1⟩ := nodeJump_brokenHsOfGlobal_clamped_eq_zero_of_gt_seven_halves hx hs σ hσ_cl
  have hB_simp : rosenauBilinear hx β σ₀ σ₁ ρ v =
      (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i ρ).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) +
      (∑ n : Fin (N + 1), nodeAvg hx 3 n ρ * nodeJump hx 0 n v) -
      (∑ n : Fin (N + 1), nodeAvg hx 2 n ρ * nodeJump hx 1 n v) := by
    rw [rosenauBilinear_apply]
    simp only [ρ, hρ0, hρ1, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  have hpair := broken_three_term_pairing_sq_le hx hγ hβ hσ₀ hσ₁ ρ v hρ0 hρ1
  rw [← hB_simp] at hpair
  have hvol_bd : dgBiharmonicNormSq hx σ₀ σ₁ ρ ≤ intervalHsNormSq σ := by
    rw [dgBiharmonicNormSq_def]
    simp only [ρ, hρ0, hρ1, zero_pow two_ne_zero, mul_zero, add_zero, Finset.sum_const_zero]
    have hcell : ∀ i : Fin N,
        ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i ρ).1 t) ^ 2 ≤
          intervalHsNormSq (brokenCell hx i ρ) := fun i ↦ by
      rw [← lp_two_norm_sq_eq_integral_fd]
      have h1 : ‖wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i ρ).1‖ ^ 2 ≤
          ‖(brokenCell hx i ρ).1‖ ^ 2 := by
        rw [norm_sq_wkp_eq_sum_wkpIntervalDeriv]
        exact Finset.single_le_sum (f := fun l ↦
            ‖wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ l (brokenCell hx i ρ).1‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by
            have : 3 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
            omega))
      have h2 : ‖(brokenCell hx i ρ).1‖ ^ 2 ≤ intervalHsNormSq (brokenCell hx i ρ) := by
        rw [intervalHsNormSq_def]
        have hnn : 0 ≤ if Int.fract s = 0 then (0 : ℝ)
            else (FiniteElement.slobodeckijEnergy1D (Int.fract s)
              (x i.castSucc) (x i.succ)
              (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ ⌊s⌋₊
                (brokenCell hx i ρ).1)).toReal := by
          split_ifs <;> positivity
        linarith
      exact h1.trans h2
    exact (Finset.sum_le_sum fun i _ ↦ hcell i).trans
      (sum_intervalHsNormSq_brokenCell_le hx (by linarith : 1 / 2 < s) σ)
  have havg_bd : ∀ n : Fin (N + 1),
      (nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n ρ) ^ 2 +
        nodeLengthScale hx n * (nodeAvg hx 2 n ρ) ^ 2 ≤
      C_tr * intervalHsNormSq σ * ((nodeLengthScale hx n) ^ 3 + nodeLengthScale hx n) := fun n ↦ by
    have ha3 : (nodeAvg hx 3 n ρ) ^ 2 ≤ C_tr * intervalHsNormSq σ := by
      rw [nodeAvg_brokenHsOfGlobal_eq_trace hx (by linarith) (by norm_num; linarith) σ n]
      exact htr le_rfl σ ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩
    have ha2 : (nodeAvg hx 2 n ρ) ^ 2 ≤ C_tr * intervalHsNormSq σ := by
      rw [nodeAvg_brokenHsOfGlobal_eq_trace hx (by linarith) (by norm_num; linarith) σ n]
      exact htr (by omega) σ ⟨x n, hx.isIntervalSubdivision.mem_Icc n⟩
    have hnl := (nodeLengthScale_pos hx n).le
    calc (nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n ρ) ^ 2 +
          nodeLengthScale hx n * (nodeAvg hx 2 n ρ) ^ 2
        ≤ (nodeLengthScale hx n) ^ 3 * (C_tr * intervalHsNormSq σ) +
            nodeLengthScale hx n * (C_tr * intervalHsNormSq σ) :=
          add_le_add (mul_le_mul_of_nonneg_left ha3 (pow_nonneg hnl 3))
            (mul_le_mul_of_nonneg_left ha2 hnl)
      _ = _ := by ring
  have hsum_len : ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 + nodeLengthScale hx n) ≤
      2 * (b - a) ^ 3 + 2 * (b - a) := by
    have hlen1 := sum_nodeLengthScale_le hx
    have hlen3 : ∑ n : Fin (N + 1), (nodeLengthScale hx n) ^ 3 ≤ 2 * (b - a) ^ 3 := by
      have hpt : ∀ n : Fin (N + 1), (nodeLengthScale hx n) ^ 3 ≤
          (b - a) ^ 2 * nodeLengthScale hx n := fun n ↦ by
        have hpos := nodeLengthScale_pos hx n
        have hle : nodeLengthScale hx n ≤ b - a :=
          (nodeLengthScale_le_meshSize hx n).trans (meshSize_le_sub hx)
        have hsq : (nodeLengthScale hx n) ^ 2 ≤ (b - a) ^ 2 :=
          pow_le_pow_left₀ hpos.le hle 2
        calc (nodeLengthScale hx n) ^ 3 = (nodeLengthScale hx n) ^ 2 * nodeLengthScale hx n := by
              ring
          _ ≤ (b - a) ^ 2 * nodeLengthScale hx n :=
              mul_le_mul_of_nonneg_right hsq hpos.le
      calc ∑ n : Fin (N + 1), (nodeLengthScale hx n) ^ 3
          ≤ ∑ n : Fin (N + 1), (b - a) ^ 2 * nodeLengthScale hx n :=
            Finset.sum_le_sum fun n _ ↦ hpt n
        _ = (b - a) ^ 2 * ∑ n : Fin (N + 1), nodeLengthScale hx n := (Finset.mul_sum ..).symm
        _ ≤ (b - a) ^ 2 * (2 * (b - a)) := mul_le_mul_of_nonneg_left hlen1 (sq_nonneg _)
        _ = 2 * (b - a) ^ 3 := by ring
    rw [Finset.sum_add_distrib]
    linarith
  have hM_bd : dgBiharmonicNormSq hx σ₀ σ₁ ρ +
      ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n ρ) ^ 2 +
        nodeLengthScale hx n * (nodeAvg hx 2 n ρ) ^ 2) ≤ C_M * intervalHsNormSq σ := by
    have hsum_avg : ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n ρ) ^ 2 +
          nodeLengthScale hx n * (nodeAvg hx 2 n ρ) ^ 2) ≤
        C_tr * intervalHsNormSq σ * (2 * (b - a) ^ 3 + 2 * (b - a)) := by
      calc ∑ n : Fin (N + 1), _ ≤
            ∑ n : Fin (N + 1), C_tr * intervalHsNormSq σ *
              ((nodeLengthScale hx n) ^ 3 + nodeLengthScale hx n) :=
            Finset.sum_le_sum fun n _ ↦ havg_bd n
        _ = C_tr * intervalHsNormSq σ *
              ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 + nodeLengthScale hx n) :=
            (Finset.mul_sum ..).symm
        _ ≤ C_tr * intervalHsNormSq σ * (2 * (b - a) ^ 3 + 2 * (b - a)) :=
            mul_le_mul_of_nonneg_left hsum_len
              (mul_nonneg hCtr_pos.le (intervalHsNormSq_nonneg σ))
    calc dgBiharmonicNormSq hx σ₀ σ₁ ρ +
          ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n ρ) ^ 2 +
            nodeLengthScale hx n * (nodeAvg hx 2 n ρ) ^ 2)
        ≤ intervalHsNormSq σ + C_tr * intervalHsNormSq σ * (2 * (b - a) ^ 3 + 2 * (b - a)) :=
          add_le_add hvol_bd hsum_avg
      _ = C_M * intervalHsNormSq σ := by dsimp [C_M]; ring
  have hE_nn := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le v
  have hsq_bd : (rosenauBilinear hx β σ₀ σ₁ ρ v) ^ 2 ≤
      (C * Real.sqrt (intervalHsNormSq σ) * rosenauEnergyNorm hx β σ₀ σ₁ v) ^ 2 := by
    rw [mul_pow, mul_pow, show C ^ 2 = C_b * C_M by
        dsimp [C]; exact Real.sq_sqrt (mul_pos hCb_pos hCM_pos).le,
      Real.sq_sqrt (intervalHsNormSq_nonneg σ), rosenauEnergyNorm_def, Real.sq_sqrt hE_nn]
    calc (rosenauBilinear hx β σ₀ σ₁ ρ v) ^ 2
        ≤ C_b * (dgBiharmonicNormSq hx σ₀ σ₁ ρ +
            ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n ρ) ^ 2 +
              nodeLengthScale hx n * (nodeAvg hx 2 n ρ) ^ 2)) *
            rosenauEnergyNormSq hx β σ₀ σ₁ v := hpair
      _ ≤ C_b * (C_M * intervalHsNormSq σ) * rosenauEnergyNormSq hx β σ₀ σ₁ v := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_bd hCb_pos.le) hE_nn
      _ = C_b * C_M * intervalHsNormSq σ * rosenauEnergyNormSq hx β σ₀ σ₁ v := by ring
  exact le_of_sq_le_sq (by simpa only [sq_abs] using hsq_bd)
    (mul_nonneg (mul_nonneg hC_pos.le (Real.sqrt_nonneg _)) (rosenauEnergyNorm_nonneg hx β σ₀ σ₁ v))

end Papers.arxiv_1911_12795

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

public import Papers.arxiv_1911_12795.Consistency
public import Papers.arxiv_1911_12795.SemidiscreteNonlinError
public import Papers.arxiv_1911_12795.SemidiscreteStability
public import Papers.arxiv_1911_12795.TimeSobolevCalculus
public import Papers.arxiv_1911_12795.WheelerTimeDeriv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Semidiscrete Error Equation, Energy Identity, and Theorem 3.2 Error Estimates

This module formalizes the Section 3.2 semidiscrete DGFEM error equation (Eq. (3.19)),
energy identity (Eq. (3.20)–Eq. (3.21)), and optimal error estimates (`Theorem 3.2`)
of Danumjaya and Balaje (`arXiv:1911.12795v1`, `main.tex`, lines 616–725), replacing the refuted
inverse inequality Lemma 3.2 with the sound broken nonlinear pairing bound
`abs_brokenNonlinDiffPair_error_le`:

1. **Error equation (Eq. (3.19))**: `semidiscrete_error_eq` subtracts the fixed-time DG weak
   formulation from the semidiscrete DGFEM formulation and applies Wheeler Galerkin orthogonality
   to `u_t`.
2. **Differential and integral energy identities (Eq. (3.20)–Eq. (3.21))**:
   `semidiscrete_error_hasDerivAt_energy` and `semidiscrete_error_energy_identity` express the
   time derivative and integral of `‖θ(t)‖² + B(θ(t), θ(t))`.
3. **Semidiscrete error bounds (`Theorem 3.2`)**: `semidiscrete_error_gronwall_le`,
   `semidiscrete_error_of_three_le` (`β ≥ 3`), and `semidiscrete_error_of_five_le` (`β ≥ 5`) prove
   optimal `O(h^{μ - 2})` DG-energy error for all `β ≥ 3`, `O(h^{μ + min 0 (β - 5) / 2})` `L²`
   error for `β ≥ 3`, and optimal `O(h^μ)` `L²` error for `β ≥ 5`.

## Main declarations

* `semidiscrete_error_eq`
* `semidiscrete_error_hasDerivAt_energy`, `semidiscrete_error_energy_identity`
* `semidiscrete_error_gronwall_le`
* `semidiscrete_error_of_three_le`, `semidiscrete_error_of_five_le`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`, lines 616–725):
  - Eq. (3.19) (lines 619–622): `semidiscrete_error_eq`.
  - Eq. (3.20)–Eq. (3.21) (lines 637–653): `semidiscrete_error_hasDerivAt_energy`,
    `semidiscrete_error_energy_identity`.
  - Theorem 3.2 (lines 624–725): `semidiscrete_error_gronwall_le`,
    `semidiscrete_error_of_three_le`, `semidiscrete_error_of_five_le`.

## Formalization notes

* Eq. (3.21) (`main.tex`, lines 651–652): when multiplying the factor `1/2` out of
  `\frac{1}{2}\frac{d}{dt}(\|\theta\|^2 + B(\theta,\theta))` and integrating, Eq. (3.21)
  omits the factor `2` on the right-hand side and prints upper limit `T` instead of `t`;
  `semidiscrete_error_energy_identity` records the exact identity with `2 ∫_0^t`.
* Theorem 3.2 (`main.tex`, lines 633, 683–725): the paper claims optimal `O(h^μ)` `L²` error for
  all `β ≥ 3` by invoking the false inverse inequality Lemma 3.2. Without
  Lemma 3.2, `semidiscrete_error_of_three_le` establishes optimal `O(h^{μ - 2})` DG-energy
  and `O(h^{μ + (β - 5) / 2})` `L²` error for `β ≥ 3` (`O(h^{μ - 1})` at `β = 3`), while
  `semidiscrete_error_of_five_le` recovers optimal `O(h^μ)` `L²` convergence for `β ≥ 5`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Semidiscrete Error Equation (Eq. (3.19)) and Energy Identity (Eqs. (3.20)–(3.21)) -/

private lemma setIntegral_lp_sub_mul {a b : ℝ}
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

private lemma abs_setIntegral_lp_mul_le {a b : ℝ}
    (w v : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    |∫ y in Ioo a b, w y * v y| ≤ ‖w‖ * ‖v‖ := by
  have heq : ∫ y in Ioo a b, w y * v y = @inner ℝ _ _ v w := by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [heq, mul_comm]
  exact abs_real_inner_le_norm v w

private lemma hasDerivAt_wheelerProj_poly {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {γ β σ₀ σ₁ : ℝ} (hγ : IsQuasiUniform hx γ)
    (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) {k : ℕ} (hk : 3 ≤ k)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {u : ℝ → IntervalHs a b s} {u_t : IntervalHs a b s} {t : ℝ}
    (hcl : ∀ τ : ℝ, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u τ))
    (hcl_t : IsClamped (hx.lt_of_pos (NeZero.pos N)) u_t)
    (hdiff : Tendsto (fun τ ↦ intervalHsNormSq ((τ - t)⁻¹ • (u τ - u t) - u_t)) (𝓝[≠] t) (𝓝 0)) :
    HasDerivAt (fun τ ↦ wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u τ))
      (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u_t) t := by
  have hd := hasDerivAt_wheelerProj_of_intervalHs hx hγ hβ hσ₀ hσ₁ hs hk hcoerc hcl hcl_t hdiff
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero] at hd ⊢
  refine hd.congr' (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [slope_def_module, slope_def_module]
  rfl

/-- **Semidiscrete error equation (Eq. (3.19), `main.tex:620–621`)**: subtracting the weak
Rosenau identity at `(u, u_t)` from the semidiscrete DGFEM identity at `(u_h, u_ht)` and applying
Wheeler Galerkin orthogonality to `u_t` gives
`(θ_t, χ) + B(θ_t, χ) = (η_t, χ) + brokenNonlinDiffPair hx f' u_h u_b χ` for every
`χ ∈ BrokenHsPolySpace hx s k`. -/
theorem semidiscrete_error_eq {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) {k : ℕ}
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf_cd : ContDiff ℝ 1 f)
    (u u_t : IntervalHs a b s) (u_h u_ht : BrokenHsPolySpace hx s k)
    (hweak : IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s u_t)
      (brokenFluxDeriv hx hf_cd (brokenHsOfGlobal hx s u)))
    (hsemi : ∀ χ : BrokenHsPolySpace hx s k,
      (∫ y in Ioo a b, u_ht.1.1 y * χ.1.1 y) + rosenauBilinear hx β σ₀ σ₁ u_ht.1 χ.1 =
        brokenNonlinDerivPair hx f' u_h.1 χ.1) :
    let u_tilde_t := wheelerProj hx β hσ₀ hσ₁ hs k hcoerc u_t
    let θ_t : BrokenHsPolySpace hx s k := u_ht - u_tilde_t
    let η_t : BrokenHs hx s := brokenHsOfGlobal hx s u_t - u_tilde_t.1
    ∀ χ : BrokenHsPolySpace hx s k,
      (∫ y in Ioo a b, θ_t.1.1 y * χ.1.1 y) + rosenauBilinear hx β σ₀ σ₁ θ_t.1 χ.1 =
        (∫ y in Ioo a b, η_t.1 y * χ.1.1 y) +
          brokenNonlinDiffPair hx f' u_h.1 (brokenHsOfGlobal hx s u) χ.1 := by
  intro u_tilde_t θ_t η_t χ
  have hw := (isRosenauWeakSolAt_iff ..).mp hweak χ.1
  have hs_χ := hsemi χ
  have hflux : ∫ y in Ioo a b, brokenFluxDeriv hx hf_cd (brokenHsOfGlobal hx s u) y * χ.1.1 y =
      brokenNonlinDerivPair hx f' (brokenHsOfGlobal hx s u) χ.1 := by
    rw [integral_brokenFluxDeriv_mul_of_gt_half hx hf_cd (by linarith) (brokenHsOfGlobal hx s u)
        χ.1,
      brokenNonlinDerivPair_def]
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [(hf _).deriv]
  rw [hflux] at hw
  have hdiff_l2 : (∫ y in Ioo a b, u_ht.1.1 y * χ.1.1 y) -
      ∫ y in Ioo a b, (brokenHsOfGlobal hx s u_t).1 y * χ.1.1 y =
      (∫ y in Ioo a b, θ_t.1.1 y * χ.1.1 y) - ∫ y in Ioo a b, η_t.1 y * χ.1.1 y := by
    have hl : (∫ y in Ioo a b, u_ht.1.1 y * χ.1.1 y) -
        ∫ y in Ioo a b, (brokenHsOfGlobal hx s u_t).1 y * χ.1.1 y =
        ∫ y in Ioo a b, (u_ht.1.1 - (brokenHsOfGlobal hx s u_t).1) y * χ.1.1 y :=
      (setIntegral_lp_sub_mul u_ht.1.1 (brokenHsOfGlobal hx s u_t).1 χ.1.1).symm
    have hr : (∫ y in Ioo a b, θ_t.1.1 y * χ.1.1 y) - ∫ y in Ioo a b, η_t.1 y * χ.1.1 y =
        ∫ y in Ioo a b, (θ_t.1.1 - η_t.1) y * χ.1.1 y :=
      (setIntegral_lp_sub_mul θ_t.1.1 η_t.1 χ.1.1).symm
    have heq : u_ht.1.1 - (brokenHsOfGlobal hx s u_t).1 = θ_t.1.1 - η_t.1 := by
      dsimp only [θ_t, η_t]; simp only [Submodule.coe_sub]; abel
    rw [hl, hr, heq]
  have hdiff_B : rosenauBilinear hx β σ₀ σ₁ u_ht.1 χ.1 -
      rosenauBilinear hx β σ₀ σ₁ (brokenHsOfGlobal hx s u_t) χ.1 =
      rosenauBilinear hx β σ₀ σ₁ θ_t.1 χ.1 := by
    have hgal := wheelerProj_galerkin_orthogonality hx β hσ₀ hσ₁ hs k hcoerc u_t χ
    have heq : u_ht.1 - brokenHsOfGlobal hx s u_t = θ_t.1 - η_t := by
      dsimp only [θ_t, η_t]; simp only [Submodule.coe_sub]; abel
    have hlin : rosenauBilinear hx β σ₀ σ₁ u_ht.1 χ.1 -
        rosenauBilinear hx β σ₀ σ₁ (brokenHsOfGlobal hx s u_t) χ.1 =
        rosenauBilinear hx β σ₀ σ₁ (u_ht.1 - brokenHsOfGlobal hx s u_t) χ.1 := by
      rw [map_sub, LinearMap.sub_apply]
    rw [hlin, heq, map_sub, LinearMap.sub_apply, show η_t =
      brokenHsOfGlobal hx s u_t - u_tilde_t.1 from rfl, hgal, sub_zero]
  rw [brokenNonlinDiffPair_def]
  linarith

/-- **Semidiscrete differential energy identity (Eq. (3.20), `main.tex:639–647`)**:
along any semidiscrete DGFEM trajectory `u_h` and weak solution `(u, u_t)`,
`d/dt (‖θ(t)‖² + B(θ(t), θ(t))) = 2 * ((η_t(t), θ(t)) + (f'(u_h)u_{h,x} - f'(u)u_x, θ(t)))`. -/
theorem semidiscrete_error_hasDerivAt_energy {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {γ β σ₀ σ₁ : ℝ}
    (hγ : IsQuasiUniform hx γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ}
    (hs : 7 / 2 < s) {k : ℕ} (hk : 3 ≤ k)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf_cd : ContDiff ℝ 1 f)
    {T : ℝ} {u u_t : ℝ → IntervalHs a b s}
    (hu_cl : ∀ τ : ℝ, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u τ))
    (hut_cl : ∀ τ ∈ Icc 0 T, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u_t τ))
    (hudiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0))
    (hweak : ∀ τ ∈ Icc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t τ))
      (brokenFluxDeriv hx hf_cd (brokenHsOfGlobal hx s (u τ))))
    {u_h u_ht : ℝ → BrokenHsPolySpace hx s k}
    (hsemi : IsSemidiscreteSol hx β σ₀ σ₁ f' T u_h u_ht) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let θ := fun τ ↦ u_h τ - wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u τ)
    let η_t := fun τ ↦
      brokenHsOfGlobal hx s (u_t τ) - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u_t τ)).1
    HasDerivAt (fun τ ↦ ‖(θ τ).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (θ τ).1 (θ τ).1)
      (2 * ((∫ y in Ioo a b, (η_t t).1 y * (θ t).1.1 y) +
        brokenNonlinDiffPair hx f' (u_h t).1 (brokenHsOfGlobal hx s (u t)) (θ t).1)) t := by
  intro θ η_t
  obtain ⟨huh_d, hsemi_t⟩ := (isSemidiscreteSol_iff ..).mp hsemi t ht
  have hw_d := hasDerivAt_wheelerProj_poly hx hγ hβ hσ₀ hσ₁ hs hk hcoerc hu_cl
    (hut_cl t ht) (hudiff t ht)
  have hθ_d : HasDerivAt θ (u_ht t - wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u_t t)) t :=
    huh_d.sub hw_d
  have hbilin := hasDerivAt_rosenauEnergy_bilinear hx β σ₀ σ₁ hθ_d
  have herr := semidiscrete_error_eq hx β σ₀ σ₁ hσ₀ hσ₁ hs hcoerc hf hf_cd (u t) (u_t t)
    (u_h t) (u_ht t) (hweak t ht) hsemi_t (θ t)
  rwa [herr] at hbilin

private lemma semidiscrete_error_integrable_and_integral {N : ℕ} [NeZero N] {a b γ β σ₀ σ₁ : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)
    (hγ : IsQuasiUniform hx γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ}
    (hs : 7 / 2 < s) {k : ℕ} (hk : 3 ≤ k)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {M_f : ℝ} (hMf : 0 ≤ M_f) {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf_cd : ContDiff ℝ 1 f) (_hf'_bd : ∀ y, |f' y| ≤ M_f)
    {T : ℝ} {u u_t : ℝ → IntervalHs a b s}
    (hu_cl : ∀ τ : ℝ, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u τ))
    (hut_cl : ∀ τ ∈ Icc 0 T, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u_t τ))
    (hudiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0))
    (hu_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u τ)) volume 0 T)
    (hut_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_t τ)) volume 0 T)
    (hweak : ∀ τ ∈ Icc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t τ))
      (brokenFluxDeriv hx hf_cd (brokenHsOfGlobal hx s (u τ))))
    {u_h u_ht : ℝ → BrokenHsPolySpace hx s k}
    (hsemi : IsSemidiscreteSol hx β σ₀ σ₁ f' T u_h u_ht)
    {C_nl C_wt : ℝ} (hCnl_pos : 0 < C_nl)
    (hnl_pt : ∀ τ ∈ Icc 0 T,
      let u_tilde := wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u τ)
      let θ := u_h τ - u_tilde
      |brokenNonlinDiffPair hx f' (u_h τ).1 (brokenHsOfGlobal hx s (u τ)) θ.1| ≤
        C_nl * M_f * (‖θ.1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ θ.1) +
        C_nl * M_f * (meshSize hx) ^ (2 * min ((k : ℝ) + 1) s + min 0 (β - 5)) *
          intervalHsNormSq (u τ))
    (hwt_pt : ∀ τ ∈ Icc 0 T,
      ‖(brokenHsOfGlobal hx s (u_t τ) -
          (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u_t τ)).1).1‖ ^ 2 ≤
        C_wt * (meshSize hx) ^ (2 * min ((k : ℝ) + 1) s) *
          (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))) :
    let μ := min ((k : ℝ) + 1) s
    let h := meshSize hx
    let K := 2 * (1 + 2 * C_nl * M_f)
    let C_ε := max C_wt (2 * C_nl * M_f + 1)
    let θ := fun τ ↦ u_h τ - wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u τ)
    let η_t := fun τ ↦
      brokenHsOfGlobal hx s (u_t τ) - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u_t τ)).1
    let E := fun τ ↦ ‖(θ τ).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (θ τ).1 (θ τ).1
    let E' := fun τ ↦ 2 * ((∫ y in Ioo a b, (η_t τ).1 y * (θ τ).1.1 y) +
      brokenNonlinDiffPair hx f' (u_h τ).1 (brokenHsOfGlobal hx s (u τ)) (θ τ).1)
    (∀ τ ∈ Icc 0 T,
      |E' τ| ≤ K * E τ + C_ε * (h ^ (2 * μ) * (intervalHsNormSq (u τ) +
        intervalHsNormSq (u_t τ)) + h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq (u τ))) ∧
    (∀ t ∈ Icc 0 T, IntervalIntegrable E' volume 0 t ∧ ∫ τ in (0 : ℝ)..t, E' τ = E t - E 0) := by
  intro μ h K C_ε θ η_t E E'
  have hpt : ∀ τ ∈ Icc 0 T,
      |E' τ| ≤ K * E τ + C_ε * (h ^ (2 * μ) * (intervalHsNormSq (u τ) +
        intervalHsNormSq (u_t τ)) + h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq (u τ)) := by
    intro τ hτ
    have hE_lo : ‖(θ τ).1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (θ τ).1 ≤ 2 * E τ := by
      have h1 := hcoerc (θ τ)
      dsimp only [E]
      linarith [sq_nonneg ‖(θ τ).1.1‖]
    have hη_L2 : ‖(η_t τ).1‖ ^ 2 ≤
        C_wt * h ^ (2 * μ) * (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) :=
      hwt_pt τ hτ
    have hpair_η : 2 * |∫ y in Ioo a b, (η_t τ).1 y * (θ τ).1.1 y| ≤
        ‖(η_t τ).1‖ ^ 2 + ‖(θ τ).1.1‖ ^ 2 := by
      have hcs := abs_setIntegral_lp_mul_le (η_t τ).1 (θ τ).1.1
      have hsq : 2 * (‖(η_t τ).1‖ * ‖(θ τ).1.1‖) ≤ ‖(η_t τ).1‖ ^ 2 + ‖(θ τ).1.1‖ ^ 2 := by
        nlinarith [sq_nonneg (‖(η_t τ).1‖ - ‖(θ τ).1.1‖)]
      linarith
    have hnl := hnl_pt τ hτ
    have htri : |E' τ| ≤ 2 * |∫ y in Ioo a b, (η_t τ).1 y * (θ τ).1.1 y| +
        2 * |brokenNonlinDiffPair hx f' (u_h τ).1 (brokenHsOfGlobal hx s (u τ)) (θ τ).1| := by
      dsimp only [E']
      rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) zero_le_two |>.trans_eq (by ring)
    have hcomb : |E' τ| ≤ (1 + 2 * C_nl * M_f) * (‖(θ τ).1.1‖ ^ 2 +
        rosenauEnergyNormSq hx β σ₀ σ₁ (θ τ).1) + C_wt * h ^ (2 * μ) *
        (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) +
        (2 * C_nl * M_f) * h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq (u τ) := by
      have hθ_en_nn := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le (θ τ).1
      linarith
    have hθ_part : (1 + 2 * C_nl * M_f) * (‖(θ τ).1.1‖ ^ 2 +
        rosenauEnergyNormSq hx β σ₀ σ₁ (θ τ).1) ≤ K * E τ := by
      calc (1 + 2 * C_nl * M_f) * (‖(θ τ).1.1‖ ^ 2 + rosenauEnergyNormSq hx β σ₀ σ₁ (θ τ).1)
          ≤ (1 + 2 * C_nl * M_f) * (2 * E τ) :=
            mul_le_mul_of_nonneg_left hE_lo (by positivity)
        _ = K * E τ := by dsimp [K]; ring
    have hh := (meshSize_pos hx).le
    have hp1 : 0 ≤ h ^ (2 * μ) * (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) :=
      mul_nonneg (Real.rpow_nonneg hh _)
        (add_nonneg (intervalHsNormSq_nonneg _) (intervalHsNormSq_nonneg _))
    have hp2 : 0 ≤ h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq (u τ) :=
      mul_nonneg (Real.rpow_nonneg hh _) (intervalHsNormSq_nonneg _)
    have hC1 : C_wt ≤ C_ε := le_max_left _ _
    have hC2 : 2 * C_nl * M_f ≤ C_ε := (by linarith : 2 * C_nl * M_f ≤ 2 * C_nl * M_f + 1).trans
      (le_max_right _ _)
    have hu_part : C_wt * h ^ (2 * μ) * (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) +
        (2 * C_nl * M_f) * h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq (u τ) ≤
        C_ε * (h ^ (2 * μ) * (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) +
          h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq (u τ)) := by
      have h1 := mul_le_mul_of_nonneg_right hC1 hp1
      have h2 := mul_le_mul_of_nonneg_right hC2 hp2
      linarith
    linarith
  refine ⟨hpt, fun t ht ↦ ?_⟩
  have hderiv : ∀ τ ∈ Icc 0 t, HasDerivAt E (E' τ) τ := fun τ hτ ↦
    semidiscrete_error_hasDerivAt_energy hx hγ hβ hσ₀ hσ₁ hs hk hcoerc hf hf_cd hu_cl
      hut_cl hudiff hweak hsemi ⟨hτ.1, hτ.2.trans ht.2⟩
  have hE_cont : ContinuousOn E (Icc 0 t) :=
    fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun τ ↦ K * E τ + C_ε * (h ^ (2 * μ) * (intervalHsNormSq (u τ) +
    intervalHsNormSq (u_t τ)) + h ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq (u τ))
  have hsub : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc
    (mem_uIcc.mpr (Or.inl ⟨le_rfl, ht.1.trans ht.2⟩)) (mem_uIcc.mpr (Or.inl ht))
  have hg_int : IntervalIntegrable g volume 0 t := by
    have hE_int : IntervalIntegrable (fun τ ↦ K * E τ) volume 0 t :=
      (hE_cont.intervalIntegrable_of_Icc ht.1).const_mul K
    have hu_sub := hu_int.mono_set hsub
    have hut_sub := hut_int.mono_set hsub
    exact hE_int.add ((((hu_sub.add hut_sub).const_mul _).add (hu_sub.const_mul _)).const_mul C_ε)
  have hg_bd : ∀ τ ∈ Icc 0 t, ‖E' τ‖ ≤ g τ := fun τ hτ ↦ by
    simpa only [Real.norm_eq_abs] using hpt τ ⟨hτ.1, hτ.2.trans ht.2⟩
  exact intervalIntegrable_of_hasDerivAt_bound ht.1 hderiv hg_int hg_bd

/-- **Semidiscrete integral energy identity (Eq. (3.21), `main.tex:651–652`)**: for
`θ(0) = 0`, integrating Eq. (3.20) over `[0, t]` (`t ∈ [0, T]`) recovers
`‖θ(t)‖² + B(θ(t), θ(t)) = 2 ∫_0^t ((η_t(τ), θ(τ)) + brokenNonlinDiffPair hx f' u_h u_b θ)`. -/
theorem semidiscrete_error_energy_identity {N : ℕ} [NeZero N] {a b γ β σ₀ σ₁ : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)
    (hγ : IsQuasiUniform hx γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ}
    (hs : 7 / 2 < s) {k : ℕ} (hk : 3 ≤ k)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
        rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {M_f : ℝ} (hMf : 0 ≤ M_f) {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf_cd : ContDiff ℝ 1 f) (hf'_bd : ∀ y, |f' y| ≤ M_f)
    {T : ℝ} {u u_t : ℝ → IntervalHs a b s}
    (hu_cl : ∀ τ : ℝ, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u τ))
    (hut_cl : ∀ τ ∈ Icc 0 T, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u_t τ))
    (hudiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0))
    (hu_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u τ)) volume 0 T)
    (hut_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_t τ)) volume 0 T)
    (hweak : ∀ τ ∈ Icc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t τ))
      (brokenFluxDeriv hx hf_cd (brokenHsOfGlobal hx s (u τ))))
    {u_h u_ht : ℝ → BrokenHsPolySpace hx s k}
    (hsemi : IsSemidiscreteSol hx β σ₀ σ₁ f' T u_h u_ht)
    (hinit : u_h 0 = wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let θ := fun τ ↦ u_h τ - wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u τ)
    let η_t := fun τ ↦
      brokenHsOfGlobal hx s (u_t τ) - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u_t τ)).1
    ‖(θ t).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (θ t).1 (θ t).1 =
      2 * ∫ τ in (0 : ℝ)..t, ((∫ y in Ioo a b, (η_t τ).1 y * (θ τ).1.1 y) +
        brokenNonlinDiffPair hx f' (u_h τ).1 (brokenHsOfGlobal hx s (u τ)) (θ τ).1) := by
  intro θ η_t
  have hab := hx.lt_of_pos (NeZero.pos N)
  have hf'_cont : Continuous f' := by
    simpa only [show deriv f = f' from funext fun y ↦ (hf y).deriv] using
      hf_cd.continuous_deriv le_rfl
  obtain ⟨C_nl, hCnl_pos, hnl_all⟩ :=
    abs_brokenNonlinDiffPair_error_le k hk hab hγ.pos hβ hσ₀ hσ₁ hs
  obtain ⟨C_wt, _, hwt_all⟩ :=
    exists_wheeler_timeDeriv_error_le (a := a) (b := b) hk hs hγ.pos hβ hσ₀ hσ₁
  obtain ⟨_, hint_eq⟩ := semidiscrete_error_integrable_and_integral hx hγ hβ hσ₀ hσ₁ hs hk hcoerc
    hMf hf hf_cd hf'_bd hu_cl hut_cl hudiff hu_int hut_int hweak hsemi hCnl_pos
    (fun τ _ ↦ hnl_all hx hγ hcoerc hMf hf hf'_cont hf'_bd (u τ) (hu_cl τ) (u_h τ))
    (fun τ hτ ↦ (hwt_all hx hγ hcoerc (u τ) (u_t τ) (hu_cl τ) (hut_cl τ hτ)).2)
  obtain ⟨_, hint⟩ := hint_eq t ht
  have hθ0 : θ 0 = 0 := sub_eq_zero.mpr hinit
  have hE0 : ‖(θ 0).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (θ 0).1 (θ 0).1 = 0 := by
    simp [hθ0]
  dsimp only at hint
  rw [hE0, sub_zero] at hint
  rw [← hint]
  dsimp only [θ, η_t]
  exact intervalIntegral.integral_const_mul (2 : ℝ) _

/-! ### 2. Semidiscrete Gronwall Bound and Theorem 3.2 -/

private lemma rpow_two_mu_le_min {b a h μ β : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ max (b - a) 1)
    (hβ : 3 ≤ β) :
    h ^ (2 * μ) ≤ (max (b - a) 1) ^ (2 : ℝ) * h ^ (2 * μ + min 0 (β - 5)) := by
  have hmax_ge1 : 1 ≤ max (b - a) 1 := le_max_right _ _
  have hmin_neg : 0 ≤ -min 0 (β - 5) ∧ -min 0 (β - 5) ≤ 2 := by
    rcases le_total (β - 5) 0 with hle | hge
    · rw [min_eq_right hle]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_left hge]; norm_num
  have hs1 : h ^ (2 * μ) = h ^ (-min 0 (β - 5)) * h ^ (2 * μ + min 0 (β - 5)) := by
    rw [← Real.rpow_add hh_pos, add_comm (-min 0 (β - 5)), add_neg_cancel_right]
  rw [hs1]
  have hpow_le : h ^ (-min 0 (β - 5)) ≤ (max (b - a) 1) ^ (2 : ℝ) := calc
    h ^ (-min 0 (β - 5)) ≤ (max (b - a) 1) ^ (-min 0 (β - 5)) :=
      Real.rpow_le_rpow hh_pos.le hh_le hmin_neg.1
    _ ≤ (max (b - a) 1) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hmax_ge1 hmin_neg.2
  exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hh_pos.le _)

private lemma rpow_min_le_two_sub {b a h μ β : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ max (b - a) 1)
    (hβ : 3 ≤ β) :
    h ^ (2 * μ + min 0 (β - 5)) ≤ (max (b - a) 1) ^ (4 : ℝ) * h ^ (2 * (μ - 2)) := by
  have hmax_ge1 : 1 ≤ max (b - a) 1 := le_max_right _ _
  have hgap : 0 ≤ 4 + min 0 (β - 5) ∧ 4 + min 0 (β - 5) ≤ 4 := by
    rcases le_total (β - 5) 0 with hle | hge
    · rw [min_eq_right hle]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_left hge]; norm_num
  have hs1 : h ^ (2 * μ + min 0 (β - 5)) =
      h ^ (4 + min 0 (β - 5)) * h ^ (2 * (μ - 2)) := by
    rw [← Real.rpow_add hh_pos]; congr 1; ring
  rw [hs1]
  have hpow_le : h ^ (4 + min 0 (β - 5)) ≤ (max (b - a) 1) ^ (4 : ℝ) := calc
    h ^ (4 + min 0 (β - 5)) ≤ (max (b - a) 1) ^ (4 + min 0 (β - 5)) :=
      Real.rpow_le_rpow hh_pos.le hh_le hgap.1
    _ ≤ (max (b - a) 1) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hmax_ge1 hgap.2
  exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hh_pos.le _)

/-- Explicit mesh- and solution-independent Gronwall constant for `semidiscrete_error_gronwall_le`,
depending only on `(k, a, b, γ, β, σ₀, σ₁, s, M_f, T)`. -/
def semidiscreteGronwallConst (k : ℕ) (hk : 3 ≤ k)
    {a b γ β σ₀ σ₁ s : ℝ} (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀)
    (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s) (M_f T : ℝ) : ℝ :=
  let C_nl := (abs_brokenNonlinDiffPair_error_le k hk hab hγ_pos hβ hσ₀ hσ₁ hs).choose
  let C_wt := (exists_wheeler_timeDeriv_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁).choose
  let K_val : ℝ := 2 * (1 + 2 * C_nl * M_f)
  let C_ε_val : ℝ := max C_wt (2 * C_nl * M_f + 1)
  let K_h2 := (max (b - a) 1) ^ (2 : ℝ)
  let K_h4 := (max (b - a) 1) ^ (4 : ℝ)
  (2 * Real.exp (K_val * T) * C_ε_val * (K_h2 + 1)) * K_h4

/-- Positivity of `semidiscreteGronwallConst`. -/
theorem semidiscreteGronwallConst_pos (k : ℕ) (hk : 3 ≤ k) {a b γ β σ₀ σ₁ s : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hs : 7 / 2 < s) (M_f T : ℝ) :
    0 < semidiscreteGronwallConst k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f T := by
  dsimp only [semidiscreteGronwallConst]
  set C_nl := (abs_brokenNonlinDiffPair_error_le k hk hab hγ_pos hβ hσ₀ hσ₁ hs).choose
  set C_wt := (exists_wheeler_timeDeriv_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁).choose
  have hCwt :=
    (exists_wheeler_timeDeriv_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁).choose_spec.1
  have hCε : 0 < max C_wt (2 * C_nl * M_f + 1) := lt_of_lt_of_le hCwt (le_max_left _ _)
  have hmax : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKh2 : 0 ≤ (max (b - a) 1) ^ (2 : ℝ) := Real.rpow_nonneg hmax.le _
  have hKh4 : 0 < (max (b - a) 1) ^ (4 : ℝ) := Real.rpow_pos_of_pos hmax _
  positivity

/-- **Semidiscrete projection-error Gronwall bound**: for any `γ`-quasi-uniform mesh (`3 ≤ β`,
`7 / 2 < s`, `3 ≤ k`), coercive `(σ₀, σ₁)`, `|f'| ≤ M_f`, `0 ≤ T`, and initial projection
`u_h 0 = wheelerProj (u 0)`, `θ(t) = u_h(t) - wheelerProj (u t)` satisfies
`‖θ(t)‖² ≤ C h^{2μ + min 0 (β - 5)} ∫_0^T (‖u‖_{H^s}² + ‖u_t‖_{H^s}²)` and
`‖θ(t)‖_ℰ² ≤ C h^{2(μ - 2)} ∫_0^T (‖u‖_{H^s}² + ‖u_t‖_{H^s}²)` for a constant `C > 0`
independent of `N`, `x`, `f`, `u`, and `u_h`. -/
theorem semidiscrete_error_gronwall_le (k : ℕ) (hk : 3 ≤ k) {a b γ β σ₀ σ₁ s M_f T : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s)
    (hMf : 0 ≤ M_f) (hT : 0 ≤ T) {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hγ : IsQuasiUniform hx γ)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤ rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf_cd : ContDiff ℝ 1 f)
    (hf'_bd : ∀ y, |f' y| ≤ M_f) {u u_t : ℝ → IntervalHs a b s}
    (hu_cl : ∀ τ : ℝ, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u τ))
    (hut_cl : ∀ τ ∈ Icc 0 T, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u_t τ))
    (hudiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0))
    (hu_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u τ)) volume 0 T)
    (hut_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_t τ)) volume 0 T)
    (hweak : ∀ τ ∈ Icc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t τ))
      (brokenFluxDeriv hx hf_cd (brokenHsOfGlobal hx s (u τ))))
    {u_h u_ht : ℝ → BrokenHsPolySpace hx s k}
    (hsemi : IsSemidiscreteSol hx β σ₀ σ₁ f' T u_h u_ht)
    (hinit : u_h 0 = wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let μ := min ((k : ℝ) + 1) s
    let C := semidiscreteGronwallConst k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f T
    let θ_t := u_h t - wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u t)
    ‖θ_t.1.1‖ ^ 2 ≤ C * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
      ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) ∧
    rosenauEnergyNormSq hx β σ₀ σ₁ θ_t.1 ≤ C * (meshSize hx) ^ (2 * (μ - 2)) *
      ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by
  intro μ C_tot θ_t
  obtain ⟨hCnl_pos, hnl_all⟩ :=
    (abs_brokenNonlinDiffPair_error_le k hk hab hγ_pos hβ hσ₀ hσ₁ hs).choose_spec
  obtain ⟨hCwt_pos, hwt_all⟩ :=
    (exists_wheeler_timeDeriv_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁).choose_spec
  set C_nl := (abs_brokenNonlinDiffPair_error_le k hk hab hγ_pos hβ hσ₀ hσ₁ hs).choose
  set C_wt := (exists_wheeler_timeDeriv_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁).choose
  set K_val : ℝ := 2 * (1 + 2 * C_nl * M_f)
  set C_ε_val : ℝ := max C_wt (2 * C_nl * M_f + 1)
  have hK_nn : 0 ≤ K_val := by positivity
  have hCε_pos : 0 < C_ε_val := lt_of_lt_of_le hCwt_pos (le_max_left _ _)
  have hmax_pos : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set K_h2 := (max (b - a) 1) ^ (2 : ℝ)
  set K_h4 := (max (b - a) 1) ^ (4 : ℝ)
  have hKh2_nn : 0 ≤ K_h2 := Real.rpow_nonneg hmax_pos.le _
  have hKh4_pos : 0 < K_h4 := Real.rpow_pos_of_pos hmax_pos _
  set C_base : ℝ := 2 * Real.exp (K_val * T) * C_ε_val * (K_h2 + 1)
  have hC_tot_eq : C_tot = C_base * K_h4 := by
    dsimp only [C_tot, semidiscreteGronwallConst]
  have hCbase_pos : 0 < C_base := by positivity
  have hCtot_pos : 0 < C_tot := mul_pos hCbase_pos hKh4_pos
  have hh_pos := meshSize_pos hx
  have hh_le : meshSize hx ≤ max (b - a) 1 := (meshSize_le_sub hx).trans (le_max_left _ _)
  have hf'_cont : Continuous f' := by
    simpa only [show deriv f = f' from funext fun y ↦ (hf y).deriv] using
      hf_cd.continuous_deriv le_rfl
  let θ := fun τ ↦ u_h τ - wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u τ)
  let η_t := fun τ ↦
    brokenHsOfGlobal hx s (u_t τ) - (wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u_t τ)).1
  let E := fun τ ↦ ‖(θ τ).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (θ τ).1 (θ τ).1
  let E' := fun τ ↦ 2 * ((∫ y in Ioo a b, (η_t τ).1 y * (θ τ).1.1 y) +
    brokenNonlinDiffPair hx f' (u_h τ).1 (brokenHsOfGlobal hx s (u τ)) (θ τ).1)
  let ε := fun τ ↦ C_ε_val * ((meshSize hx) ^ (2 * μ) * (intervalHsNormSq (u τ) +
    intervalHsNormSq (u_t τ)) + (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
    intervalHsNormSq (u τ))
  obtain ⟨hpt, _⟩ := semidiscrete_error_integrable_and_integral hx hγ hβ hσ₀ hσ₁ hs hk hcoerc
    hMf hf hf_cd hf'_bd hu_cl hut_cl hudiff hu_int hut_int hweak hsemi hCnl_pos
    (fun τ _ ↦ hnl_all hx hγ hcoerc hMf hf hf'_cont hf'_bd (u τ) (hu_cl τ) (u_h τ))
    (fun τ hτ ↦ (hwt_all hx hγ hcoerc (u τ) (u_t τ) (hu_cl τ) (hut_cl τ hτ)).2)
  have hE_nn : ∀ τ, 0 ≤ E τ := fun τ ↦ by
    have hco := hcoerc (θ τ)
    have hen := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le (θ τ).1
    dsimp only [E]; linarith [sq_nonneg ‖(θ τ).1.1‖]
  have hε_nn : ∀ τ, 0 ≤ ε τ := fun τ ↦ by
    have hp1 : 0 ≤ (meshSize hx) ^ (2 * μ) := Real.rpow_nonneg hh_pos.le _
    have hp2 : 0 ≤ (meshSize hx) ^ (2 * μ + min 0 (β - 5)) := Real.rpow_nonneg hh_pos.le _
    have hu1 := intervalHsNormSq_nonneg (u τ)
    have hu2 := intervalHsNormSq_nonneg (u_t τ)
    dsimp only [ε]; positivity
  have hderiv_t : ∀ τ ∈ Icc 0 t, HasDerivAt E (E' τ) τ := fun τ hτ ↦
    semidiscrete_error_hasDerivAt_energy hx hγ hβ hσ₀ hσ₁ hs hk hcoerc hf hf_cd hu_cl hut_cl
      hudiff hweak hsemi ⟨hτ.1, hτ.2.trans ht.2⟩
  have hε_int_T : IntervalIntegrable ε volume 0 T :=
    ((((hu_int.add hut_int).const_mul _).add (hu_int.const_mul _)).const_mul C_ε_val)
  have hsub_t : uIcc 0 t ⊆ uIcc 0 T :=
    uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨le_rfl, ht.1.trans ht.2⟩)) (mem_uIcc.mpr (Or.inl ht))
  have hε_int_t : IntervalIntegrable ε volume 0 t := hε_int_T.mono_set hsub_t
  let G : ℝ → ℝ := fun τ ↦ Real.exp (-K_val * τ) * E τ
  let G' : ℝ → ℝ := fun τ ↦ Real.exp (-K_val * τ) * (E' τ - K_val * E τ)
  have hG_deriv : ∀ τ ∈ Icc 0 t, HasDerivAt G (G' τ) τ := fun τ hτ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -K_val * r) (-K_val) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-K_val)
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-K_val * r))
        (Real.exp (-K_val * τ) * (-K_val)) τ := hlin.exp
    refine (hexp.mul (hderiv_t τ hτ)).congr_deriv ?_
    dsimp only [G']; ring
  have hG_bd : ∀ τ ∈ Icc 0 t, ‖G' τ‖ ≤ 2 * K_val * E τ + ε τ := fun τ hτ ↦ by
    have hexp_le1 : Real.exp (-K_val * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
    have hexp_nn : 0 ≤ Real.exp (-K_val * τ) := (Real.exp_pos _).le
    have h1 := hpt τ ⟨hτ.1, hτ.2.trans ht.2⟩
    have h2 : |E' τ - K_val * E τ| ≤ 2 * K_val * E τ + ε τ := by
      have htri : |E' τ - K_val * E τ| ≤ |E' τ| + |K_val * E τ| := abs_sub _ _
      have habs_nn : |K_val * E τ| = K_val * E τ := abs_of_nonneg (mul_nonneg hK_nn (hE_nn τ))
      linarith
    rw [Real.norm_eq_abs]
    calc |G' τ| = Real.exp (-K_val * τ) * |E' τ - K_val * E τ| := by
          dsimp only [G']; rw [abs_mul, abs_of_nonneg hexp_nn]
      _ ≤ 1 * (2 * K_val * E τ + ε τ) :=
          mul_le_mul hexp_le1 h2 (abs_nonneg _) zero_le_one
      _ = 2 * K_val * E τ + ε τ := one_mul _
  have hE_cont_t : ContinuousOn E (Icc 0 t) :=
    fun τ hτ ↦ (hderiv_t τ hτ).continuousAt.continuousWithinAt
  have hgG_int : IntervalIntegrable (fun τ ↦ 2 * K_val * E τ + ε τ) volume 0 t :=
    ((hE_cont_t.intervalIntegrable_of_Icc ht.1).const_mul (2 * K_val)).add hε_int_t
  obtain ⟨hG'_int, hG_ftc⟩ := intervalIntegrable_of_hasDerivAt_bound ht.1 hG_deriv hgG_int hG_bd
  have hθ0 : θ 0 = 0 := sub_eq_zero.mpr hinit
  have hG0 : G 0 = 0 := by
    have hE0 : E 0 = 0 := by dsimp only [E]; simp [hθ0]
    dsimp only [G]; rw [hE0, mul_zero]
  have hG'_le : ∀ τ ∈ Icc 0 t, G' τ ≤ ε τ := fun τ hτ ↦ by
    have h1 := (le_abs_self (E' τ)).trans (hpt τ ⟨hτ.1, hτ.2.trans ht.2⟩)
    have hexp_le1 : Real.exp (-K_val * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
    have hexp_nn : 0 ≤ Real.exp (-K_val * τ) := (Real.exp_pos _).le
    have hsub_le : E' τ - K_val * E τ ≤ ε τ := by linarith
    calc G' τ = Real.exp (-K_val * τ) * (E' τ - K_val * E τ) := rfl
      _ ≤ Real.exp (-K_val * τ) * ε τ := mul_le_mul_of_nonneg_left hsub_le hexp_nn
      _ ≤ 1 * ε τ := mul_le_mul_of_nonneg_right hexp_le1 (hε_nn τ)
      _ = ε τ := one_mul _
  have hGt_le : G t ≤ ∫ τ in (0 : ℝ)..T, ε τ := by
    have h1 : G t = ∫ τ in (0 : ℝ)..t, G' τ := by rw [hG_ftc, hG0, sub_zero]
    have h2 : ∫ τ in (0 : ℝ)..t, G' τ ≤ ∫ τ in (0 : ℝ)..t, ε τ :=
      intervalIntegral.integral_mono_on ht.1 hG'_int hε_int_t hG'_le
    have h3 : ∫ τ in (0 : ℝ)..t, ε τ ≤ ∫ τ in (0 : ℝ)..T, ε τ :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ hε_nn) hε_int_T
    exact h1.trans_le (h2.trans h3)
  have hEt_le : E t ≤ Real.exp (K_val * T) * ∫ τ in (0 : ℝ)..T, ε τ := by
    have hid : E t = Real.exp (K_val * t) * G t := by
      dsimp only [G]
      rw [← mul_assoc, ← Real.exp_add, show K_val * t + -K_val * t = 0 by ring, Real.exp_zero,
        one_mul]
    have hIε_nn : 0 ≤ ∫ τ in (0 : ℝ)..T, ε τ :=
      intervalIntegral.integral_nonneg hT fun τ _ ↦ hε_nn τ
    have hexp_mono : Real.exp (K_val * t) ≤ Real.exp (K_val * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_nn)
    rw [hid]
    calc Real.exp (K_val * t) * G t
        ≤ Real.exp (K_val * t) * ∫ τ in (0 : ℝ)..T, ε τ :=
          mul_le_mul_of_nonneg_left hGt_le (Real.exp_pos _).le
      _ ≤ Real.exp (K_val * T) * ∫ τ in (0 : ℝ)..T, ε τ :=
          mul_le_mul_of_nonneg_right hexp_mono hIε_nn
  have hε_bd_int : ∫ τ in (0 : ℝ)..T, ε τ ≤ C_ε_val * (K_h2 + 1) *
      (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
      ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by
    have h2mu := rpow_two_mu_le_min hh_pos hh_le hβ (μ := μ)
    have hpt_bd : ∀ τ ∈ Icc 0 T, ε τ ≤ C_ε_val * (K_h2 + 1) *
        (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
        (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := fun τ _ ↦ by
      have hu_nn := intervalHsNormSq_nonneg (u τ)
      have hut_nn := intervalHsNormSq_nonneg (u_t τ)
      have hp_nn : 0 ≤ (meshSize hx) ^ (2 * μ + min 0 (β - 5)) := Real.rpow_nonneg hh_pos.le _
      have h1 : (meshSize hx) ^ (2 * μ) * (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) ≤
          K_h2 * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
            (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) :=
        mul_le_mul_of_nonneg_right h2mu (add_nonneg hu_nn hut_nn)
      have h2 : (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq (u τ) ≤
          (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
            (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hut_nn) hp_nn
      calc ε τ ≤ C_ε_val * (K_h2 * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
              (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) +
              (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
              (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCε_pos.le
        _ = _ := by ring
    have hrhs_int : IntervalIntegrable (fun τ ↦ C_ε_val * (K_h2 + 1) *
        (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
        (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))) volume 0 T :=
      (hu_int.add hut_int).const_mul _
    refine (intervalIntegral.integral_mono_on hT hε_int_T hrhs_int hpt_bd).trans_eq ?_
    exact intervalIntegral.integral_const_mul _ _
  have hC_base_le : C_base * K_h4 = C_tot := hC_tot_eq.symm
  have hE_base : 2 * E t ≤
      C_base * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
        ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by
    calc 2 * E t ≤ 2 * (Real.exp (K_val * T) * ∫ τ in (0 : ℝ)..T, ε τ) := by linarith [hEt_le]
      _ ≤ 2 * (Real.exp (K_val * T) * (C_ε_val * (K_h2 + 1) *
            (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
            ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)))) := by
          gcongr
      _ = C_base * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
            ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by
          dsimp [C_base]; ring
  have hL2_le : ‖(θ t).1.1‖ ^ 2 ≤ 2 * E t := by
    have hco := hcoerc (θ t)
    have he := rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le (θ t).1
    dsimp only [E]; linarith [sq_nonneg ‖(θ t).1.1‖]
  have hEn_le : rosenauEnergyNormSq hx β σ₀ σ₁ (θ t).1 ≤ 2 * E t := by
    have hco := hcoerc (θ t)
    dsimp only [E]; linarith [sq_nonneg ‖(θ t).1.1‖]
  have hmin_to_2sub := rpow_min_le_two_sub hh_pos hh_le hβ (μ := μ)
  have hI_nn : 0 ≤ ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) :=
    intervalIntegral.integral_nonneg hT fun τ _ ↦
      add_nonneg (intervalHsNormSq_nonneg _) (intervalHsNormSq_nonneg _)
  have hL2_fin : ‖(θ t).1.1‖ ^ 2 ≤ C_tot * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
      ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by
    have hp_nn : 0 ≤ (meshSize hx) ^ (2 * μ + min 0 (β - 5)) := Real.rpow_nonneg hh_pos.le _
    have h1_le_Kh4 : 1 ≤ K_h4 := Real.one_le_rpow (le_max_right _ _) (by norm_num)
    calc ‖(θ t).1.1‖ ^ 2 ≤ 2 * E t := hL2_le
      _ ≤ (C_base * 1) * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
            ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by
          simpa only [mul_one] using hE_base
      _ ≤ (C_base * K_h4) * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
            ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by gcongr
      _ = C_tot * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
            ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by
          rw [hC_base_le]
  have hEn_fin : rosenauEnergyNormSq hx β σ₀ σ₁ (θ t).1 ≤ C_tot * (meshSize hx) ^ (2 * (μ - 2)) *
      ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by
    calc rosenauEnergyNormSq hx β σ₀ σ₁ (θ t).1 ≤ 2 * E t := hEn_le
      _ ≤ C_base * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
            ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := hE_base
      _ ≤ C_base * (K_h4 * (meshSize hx) ^ (2 * (μ - 2))) *
            ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by gcongr
      _ = C_tot * (meshSize hx) ^ (2 * (μ - 2)) *
            ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by
          rw [← hC_base_le]; ring
  exact ⟨hL2_fin, hEn_fin⟩

/-- **Theorem 3.2 (semidiscrete error estimate for `3 ≤ β`)**: under `3 ≤ k`, `7 / 2 < s`,
`a < b`, `0 < γ`, `3 ≤ β`, `0 < σ₀, σ₁`, `0 ≤ M_f`, and `0 < T`, for every `γ`-quasi-uniform
mesh `hx`, coercive bilinear form `hcoerc`, flux `f ∈ C¹(ℝ)` with derivative `f'` bounded by
`|f'| ≤ M_f`, clamped weak solution `(u, u_t)`, and semidiscrete DGFEM trajectory `(u_h, u_ht)`
with `u_h 0 = wheelerProj (u 0)`, the error `e(t) = u(t) - u_h(t)` satisfies:
- `‖e(t)‖_ℰ ≤ C h^{μ - 2} (∫_0^T (‖u‖_{H^s}² + ‖u_t‖_{H^s}²))^{1/2}` (optimal energy rate),
- `‖e(t)‖_{L²} ≤ C h^{μ + min 0 (β - 5) / 2} (∫_0^T (‖u‖_{H^s}² + ‖u_t‖_{H^s}²))^{1/2}`. -/
theorem semidiscrete_error_of_three_le (k : ℕ) (hk : 3 ≤ k) {a b γ β σ₀ σ₁ s M_f T : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s)
    (hMf : 0 ≤ M_f) (hT : 0 < T) :
    let μ := min ((k : ℝ) + 1) s
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
        (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
          rosenauBilinear hx β σ₀ σ₁ v.1 v.1) →
      ∀ {f f' : ℝ → ℝ} (_hf : ∀ y, HasDerivAt f (f' y) y)
        (_hf_cd : ContDiff ℝ 1 f) (_hf'_bd : ∀ y, |f' y| ≤ M_f)
        {u u_t : ℝ → IntervalHs a b s},
        (∀ τ : ℝ, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u τ)) →
        (∀ τ ∈ Icc 0 T, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u_t τ)) →
        (∀ τ ∈ Icc 0 T,
          Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ))
            (𝓝[≠] τ) (𝓝 0)) →
        IntervalIntegrable (fun τ ↦ intervalHsNormSq (u τ)) volume 0 T →
        IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_t τ)) volume 0 T →
        (∀ τ ∈ Icc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t τ))
          (brokenFluxDeriv hx _hf_cd (brokenHsOfGlobal hx s (u τ)))) →
        ∀ {u_h u_ht : ℝ → BrokenHsPolySpace hx s k},
        IsSemidiscreteSol hx β σ₀ σ₁ f' T u_h u_ht →
        u_h 0 = wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u 0) →
        ∀ t ∈ Icc 0 T,
        let e_t := brokenHsOfGlobal hx s (u t) - (u_h t).1
        rosenauEnergyNorm hx β σ₀ σ₁ e_t ≤ C * (meshSize hx) ^ (μ - 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))) ∧
        ‖e_t.1‖ ≤ C * (meshSize hx) ^ (μ + min 0 (β - 5) / 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))) := by
  intro μ
  set C_G := semidiscreteGronwallConst k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f T
  have hCG_pos : 0 < C_G :=
    semidiscreteGronwallConst_pos k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f T
  obtain ⟨C_en, hCen_pos, hen⟩ := exists_wheeler_energy_error_le hk hs hγ_pos hβ hσ₀ hσ₁
  obtain ⟨C_L2, hCL2_pos, hL2⟩ := exists_wheeler_L2_error_le hk hs hγ_pos hβ hσ₀ hσ₁
  set K_sob : ℝ := 2 / T + 2 * T
  set K_h2 : ℝ := (max (b - a) 1) ^ (2 : ℝ)
  set C_en_sq : ℝ := 2 * C_en * K_sob + 2 * C_G
  set C_L2_sq : ℝ := 2 * C_L2 * K_h2 * K_sob + 2 * C_G
  set C : ℝ := max (Real.sqrt C_en_sq) (Real.sqrt C_L2_sq)
  have hCen_sq_pos : 0 < C_en_sq := by positivity
  have hCL2_sq_pos : 0 < C_L2_sq := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.sqrt_pos.mpr hCen_sq_pos) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {N} _ {x} hx hγ hcoerc {f f'} hf hf_cd hf'_bd {u u_t}
      hu_cl hut_cl hudiff hu_int hut_int hweak {u_h u_ht} hsemi hinit t ht ↦ ?_⟩
  intro e_t
  have hh_pos := meshSize_pos hx
  have hh_le : meshSize hx ≤ max (b - a) 1 := (meshSize_le_sub hx).trans (le_max_left _ _)
  set u_tilde_t := wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u t)
  set η_t : BrokenHs hx s := brokenHsOfGlobal hx s (u t) - u_tilde_t.1
  set θ_t : BrokenHsPolySpace hx s k := u_h t - u_tilde_t
  have he_eq : e_t = η_t - θ_t.1 := by
    dsimp [e_t, η_t, θ_t]; abel
  obtain ⟨hθ_L2, hθ_en⟩ := semidiscrete_error_gronwall_le k hk hab hγ_pos hβ hσ₀ hσ₁ hs hMf
    hT.le hx hγ hcoerc hf hf_cd hf'_bd hu_cl hut_cl hudiff hu_int hut_int hweak hsemi hinit ht
  have hu_eval := intervalHsNormSq_eval_le_integral hT hudiff hu_int hut_int ht
  set I_T := ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))
  have hI_nn : 0 ≤ I_T := intervalIntegral.integral_nonneg hT.le fun τ _ ↦
    add_nonneg (intervalHsNormSq_nonneg _) (intervalHsNormSq_nonneg _)
  have hη_en := hen hx hγ hcoerc (u t) (hu_cl t)
  have hη_L2 := hL2 hx hγ hcoerc (u t) (hu_cl t)
  have he_en_sq : rosenauEnergyNormSq hx β σ₀ σ₁ e_t ≤
      C_en_sq * (meshSize hx) ^ (2 * (μ - 2)) * I_T := by
    have hsub := rosenauEnergyNormSq_sub_le hx β hσ₀.le hσ₁.le η_t θ_t.1
    rw [← he_eq] at hsub
    have hpow_nn : 0 ≤ (meshSize hx) ^ (2 * (μ - 2)) := Real.rpow_nonneg hh_pos.le _
    have hη_bd : rosenauEnergyNormSq hx β σ₀ σ₁ η_t ≤
        C_en * (meshSize hx) ^ (2 * (μ - 2)) * (K_sob * I_T) := by
      refine hη_en.trans (mul_le_mul_of_nonneg_left hu_eval (mul_nonneg hCen_pos.le hpow_nn))
    linarith [show 2 * (C_en * (meshSize hx) ^ (2 * (μ - 2)) * (K_sob * I_T)) +
        2 * (C_G * (meshSize hx) ^ (2 * (μ - 2)) * I_T) =
        C_en_sq * (meshSize hx) ^ (2 * (μ - 2)) * I_T by dsimp [C_en_sq]; ring]
  have he_L2_sq : ‖e_t.1‖ ^ 2 ≤
      C_L2_sq * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T := by
    have he1 : e_t.1 = η_t.1 - θ_t.1.1 := congrArg Subtype.val he_eq
    have htri : ‖e_t.1‖ ^ 2 ≤ 2 * ‖η_t.1‖ ^ 2 + 2 * ‖θ_t.1.1‖ ^ 2 := by
      rw [he1]
      have h1 := norm_sub_le η_t.1 θ_t.1.1
      nlinarith [norm_nonneg (η_t.1 - θ_t.1.1), norm_nonneg η_t.1, norm_nonneg θ_t.1.1,
        sq_nonneg (‖η_t.1‖ - ‖θ_t.1.1‖)]
    have h2mu := rpow_two_mu_le_min hh_pos hh_le hβ (μ := μ)
    have hη_bd : ‖η_t.1‖ ^ 2 ≤
        C_L2 * K_h2 * K_sob * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T := by
      calc ‖η_t.1‖ ^ 2 ≤ C_L2 * (meshSize hx) ^ (2 * μ) * intervalHsNormSq (u t) := hη_L2
        _ ≤ C_L2 * (K_h2 * (meshSize hx) ^ (2 * μ + min 0 (β - 5))) * (K_sob * I_T) := by
            have := intervalHsNormSq_nonneg (u t)
            exact mul_le_mul (mul_le_mul_of_nonneg_left h2mu hCL2_pos.le) hu_eval
              (intervalHsNormSq_nonneg _) (by positivity)
        _ = C_L2 * K_h2 * K_sob * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T := by ring
    linarith [show 2 * (C_L2 * K_h2 * K_sob * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T) +
        2 * (C_G * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T) =
        C_L2_sq * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T by dsimp [C_L2_sq]; ring]
  refine ⟨?_, ?_⟩
  · have hpow : (meshSize hx) ^ (2 * (μ - 2)) = ((meshSize hx) ^ (μ - 2)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hh_pos.le]; congr 1; push_cast; ring
    have hr_sq : (Real.sqrt C_en_sq * (meshSize hx) ^ (μ - 2) * Real.sqrt I_T) ^ 2 =
        C_en_sq * (meshSize hx) ^ (2 * (μ - 2)) * I_T := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hCen_sq_pos.le, Real.sq_sqrt hI_nn, ← hpow]
    have hsqrt : rosenauEnergyNorm hx β σ₀ σ₁ e_t ≤
        Real.sqrt C_en_sq * (meshSize hx) ^ (μ - 2) * Real.sqrt I_T := by
      rw [rosenauEnergyNorm_def]
      exact (Real.sqrt_le_sqrt (he_en_sq.trans_eq hr_sq.symm)).trans_eq
        (Real.sqrt_sq (by have := Real.rpow_nonneg hh_pos.le (μ - 2); positivity))
    have hle : Real.sqrt C_en_sq ≤ C := le_max_left _ _
    have hp_nn : 0 ≤ (meshSize hx) ^ (μ - 2) * Real.sqrt I_T :=
      mul_nonneg (Real.rpow_nonneg hh_pos.le _) (Real.sqrt_nonneg _)
    exact hsqrt.trans ((mul_le_mul_of_nonneg_right hle hp_nn).trans_eq (by ring) |>.trans_eq'
      (by ring))
  · have hpow : (meshSize hx) ^ (2 * μ + min 0 (β - 5)) =
        ((meshSize hx) ^ (μ + min 0 (β - 5) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hh_pos.le]; congr 1; push_cast; ring
    have hr_sq : (Real.sqrt C_L2_sq * (meshSize hx) ^ (μ + min 0 (β - 5) / 2) *
          Real.sqrt I_T) ^ 2 =
        C_L2_sq * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hCL2_sq_pos.le, Real.sq_sqrt hI_nn, ← hpow]
    have hsqrt : ‖e_t.1‖ ≤
        Real.sqrt C_L2_sq * (meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T :=
      le_of_sq_le_sq (he_L2_sq.trans_eq hr_sq.symm)
        (by have := Real.rpow_nonneg hh_pos.le (μ + min 0 (β - 5) / 2); positivity)
    have hle : Real.sqrt C_L2_sq ≤ C := le_max_right _ _
    have hp_nn : 0 ≤ (meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T :=
      mul_nonneg (Real.rpow_nonneg hh_pos.le _) (Real.sqrt_nonneg _)
    exact hsqrt.trans ((mul_le_mul_of_nonneg_right hle hp_nn).trans_eq (by ring) |>.trans_eq'
      (by ring))

/-- **Theorem 3.2 (optimal `O(h^{μ - 2})` energy and optimal `O(h^μ)` `L²` estimates for `5 ≤ β`)**:
when the penalty exponent satisfies `5 ≤ β`, `min 0 (β - 5) = 0` and both the DG energy error and
the `L²(a, b)` error achieve their full optimal orders `h^{μ - 2}` and `h^μ`. -/
theorem semidiscrete_error_of_five_le (k : ℕ) (hk : 3 ≤ k) {a b γ β σ₀ σ₁ s M_f T : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 5 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s)
    (hMf : 0 ≤ M_f) (hT : 0 < T) :
    let μ := min ((k : ℝ) + 1) s
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
        (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
          rosenauBilinear hx β σ₀ σ₁ v.1 v.1) →
      ∀ {f f' : ℝ → ℝ} (_hf : ∀ y, HasDerivAt f (f' y) y)
        (_hf_cd : ContDiff ℝ 1 f) (_hf'_bd : ∀ y, |f' y| ≤ M_f)
        {u u_t : ℝ → IntervalHs a b s},
        (∀ τ : ℝ, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u τ)) →
        (∀ τ ∈ Icc 0 T, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u_t τ)) →
        (∀ τ ∈ Icc 0 T,
          Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ))
            (𝓝[≠] τ) (𝓝 0)) →
        IntervalIntegrable (fun τ ↦ intervalHsNormSq (u τ)) volume 0 T →
        IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_t τ)) volume 0 T →
        (∀ τ ∈ Icc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t τ))
          (brokenFluxDeriv hx _hf_cd (brokenHsOfGlobal hx s (u τ)))) →
        ∀ {u_h u_ht : ℝ → BrokenHsPolySpace hx s k},
        IsSemidiscreteSol hx β σ₀ σ₁ f' T u_h u_ht →
        u_h 0 = wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u 0) →
        ∀ t ∈ Icc 0 T,
        let e_t := brokenHsOfGlobal hx s (u t) - (u_h t).1
        rosenauEnergyNorm hx β σ₀ σ₁ e_t ≤ C * (meshSize hx) ^ (μ - 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))) ∧
        ‖e_t.1‖ ≤ C * (meshSize hx) ^ μ *
          Real.sqrt (∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))) := by
  intro μ
  obtain ⟨C, hC_pos, h3⟩ := semidiscrete_error_of_three_le k hk hab hγ_pos (β := β)
    (by linarith : (3 : ℝ) ≤ β) hσ₀ hσ₁ hs hMf hT
  have hmin0 : min (0 : ℝ) (β - 5) = 0 := min_eq_left (by linarith)
  refine ⟨C, hC_pos, fun {N} _ {x} hx hγ hcoerc {f f'} hf hf_cd hf'_bd {u u_t}
      hu_cl hut_cl hudiff hu_int hut_int hweak {u_h u_ht} hsemi hinit t ht ↦ ?_⟩
  have hres := h3 hx hγ hcoerc hf hf_cd hf'_bd hu_cl hut_cl hudiff hu_int hut_int hweak
    hsemi hinit t ht
  simpa only [hmin0, zero_div, add_zero] using hres

end Papers.arxiv_1911_12795

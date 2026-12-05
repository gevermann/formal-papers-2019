module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Stokes, Josh Izaac, Nathan Killoran,
   Giuseppe Carleo, "Quantum Natural Gradient", arXiv:1909.02108,
   https://arxiv.org/abs/1909.02108, DOI: https://doi.org/10.22331/q-2020-05-25-269. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1909_02108.InformationGeometry
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Quantum Natural Gradient Optimization and Reparametrization Invariance

This module formalizes the optimization framework of James Stokes, Josh Izaac, Nathan Killoran,
and Giuseppe Carleo, *Quantum Natural Gradient* (`arXiv:1909.02108`), Sections 1 and 2.2:

## Main definitions

* `Papers.arxiv_1909_02108.qngStep`: the Quantum Natural Gradient update
  `θ_{t+1} = θ_t - η g⁺(θ_t) ∇ℒ(θ_t)` built on `Matrix.covariancePseudoInverse`
  (Section 2.2, Eq. (13)).

## Main results

* `Papers.arxiv_1909_02108.vanilla_gd_argmin_iff`: exact proximal `ℓ₂` rewriting of vanilla
  gradient descent (Section 1, Eq. (1)).
* `Papers.arxiv_1909_02108.isGlobalMin_qngObjective_iff`: equivalence between the proximal
  Fubini-Study minimization problem (Section 2.2, Eq. (10)) and the linear system
  `g(θ_t)(θ_{t+1} - θ_t) = -η ∇ℒ(θ_t)` (Eq. (12)) for any positive semidefinite `g`.
* `Papers.arxiv_1909_02108.grad_energyLoss_mem_range_fubiniStudyMetric`: unconditional
  consistency `∇ℒ(θ) ∈ range(g(θ))` for any Hermitian `H` and normalized differentiable `ψ_θ`,
  even when `g(θ)` is singular.
* `Papers.arxiv_1909_02108.qngStep_energyLoss_isGlobalMin`,
  `Papers.arxiv_1909_02108.qngStep_min_norm`,
  `Papers.arxiv_1909_02108.qng_continuous_time_limit`: the Moore-Penrose pseudoinverse update
  (Eq. (13)) unconditionally solves Eq. (12), globally minimizes Eq. (10), minimizes step norm,
  and has continuous-time limit `g(θ) θ̇ = -∇ℒ(θ)` as `η → 0`.
* `Papers.arxiv_1909_02108.qng_reparametrization_invariance`,
  `Papers.arxiv_1909_02108.qngStep_reparametrization_covariant`: exact reparametrization
  invariance of the QNG descent direction (Section 1, bullet 1).
-/

public section

namespace Papers.arxiv_1909_02108

open scoped RealInnerProductSpace InnerProductSpace Matrix Topology
open Filter

/-! ### Helper lemmas for `Matrix.toEuclideanLin` -/

section MatrixLinHelpers

/-- Applying `Matrix.toEuclideanLin 1` is the identity. -/
theorem toEuclideanLin_one_apply {R P : Type*} [Fintype P] [DecidableEq P] [RCLike R]
    (v : EuclideanSpace R P) :
    (Matrix.toEuclideanLin (1 : Matrix P P R)) v = v := by
  ext i
  simp

/-- `Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v)`. -/
theorem toEuclideanLin_mul_apply {R P Q S : Type*} [Fintype Q] [Fintype S]
    [DecidableEq Q] [DecidableEq S] [RCLike R]
    (A : Matrix P Q R) (B : Matrix Q S R) (v : EuclideanSpace R S) :
    (Matrix.toEuclideanLin (A * B)) v =
      (Matrix.toEuclideanLin A) ((Matrix.toEuclideanLin B) v) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

end MatrixLinHelpers

/-! ### Section 1 Eq. (1) & Section 2.2 Eqs. (9)–(13): Proximal QNG and Pseudoinverse -/

section ProximalQNG

variable {P ι : Type*} [Fintype P] [DecidableEq P]

/-- For symmetric `g : Matrix P P ℝ`, `Matrix.toEuclideanLin g` is self-adjoint. -/
private theorem toEuclideanLin_adjoint_of_isHermitian {g : Matrix P P ℝ} (hg : g.IsHermitian) :
    (Matrix.toEuclideanLin g).adjoint = Matrix.toEuclideanLin g := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hg.eq]

/-- Quadratic identity for the proximal objective `qngObjective`: for symmetric `g`,
expanding `qngObjective g η θt gradL (θ* + u)` around any point `θ*`. -/
theorem qngObjective_add_sub {g : Matrix P P ℝ} (hg : g.IsHermitian) {η : ℝ} (hη : η ≠ 0)
    (θt gradL θstar u : EuclideanSpace ℝ P) :
    qngObjective g η θt gradL (θstar + u) - qngObjective g η θt gradL θstar =
      ⟪u, gradL + η⁻¹ • (Matrix.toEuclideanLin g) (θstar - θt)⟫_ℝ +
        (1 / (2 * η)) * ⟪u, (Matrix.toEuclideanLin g) u⟫_ℝ := by
  have hadj := toEuclideanLin_adjoint_of_isHermitian hg
  have hsym : ⟪θstar - θt, (Matrix.toEuclideanLin g) u⟫_ℝ =
      ⟪u, (Matrix.toEuclideanLin g) (θstar - θt)⟫_ℝ := by
    calc
      ⟪θstar - θt, (Matrix.toEuclideanLin g) u⟫_ℝ
          = ⟪(Matrix.toEuclideanLin g).adjoint (θstar - θt), u⟫_ℝ :=
            (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(Matrix.toEuclideanLin g) (θstar - θt), u⟫_ℝ := by rw [hadj]
      _ = ⟪u, (Matrix.toEuclideanLin g) (θstar - θt)⟫_ℝ := real_inner_comm _ _
  have hsub : θstar + u - θt = (θstar - θt) + u := by abel
  simp only [qngObjective_eq, hsub, map_add, inner_add_left, inner_add_right, inner_smul_right,
    hsym]
  field_simp [hη]
  ring

/-- Section 1, Eq. (1): Vanilla gradient descent `θ_{t+1} = θ_t - η ∇ℒ(θ_t)` is the unique
global minimizer of the `ℓ₂`-proximal quadratic objective
`θ ↦ ⟨θ - θ_t, v⟩ + (1 / (2η)) ‖θ - θ_t‖²` for `η > 0`. -/
theorem vanilla_gd_argmin_iff {η : ℝ} (hη : 0 < η) (θt v θ : EuclideanSpace ℝ P) :
    (∀ φ : EuclideanSpace ℝ P,
      qngObjective (1 : Matrix P P ℝ) η θt v θ ≤ qngObjective (1 : Matrix P P ℝ) η θt v φ) ↔
      θ = θt - η • v := by
  have h1 : (1 : Matrix P P ℝ).IsHermitian := Matrix.isHermitian_one
  have hdiff : ∀ φ : EuclideanSpace ℝ P,
      qngObjective (1 : Matrix P P ℝ) η θt v φ -
        qngObjective (1 : Matrix P P ℝ) η θt v (θt - η • v) =
        (1 / (2 * η)) * ‖φ - (θt - η • v)‖ ^ 2 := fun φ ↦ by
    have h := qngObjective_add_sub h1 hη.ne' θt v (θt - η • v) (φ - (θt - η • v))
    rw [add_sub_cancel, toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h
    rw [h]
    have hzero : v + η⁻¹ • (θt - η • v - θt) = 0 := by
      rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hη.ne', one_smul,
        add_neg_cancel]
    rw [hzero, inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
  constructor
  · intro hmin
    have hle := hmin (θt - η • v)
    have hsq : (1 / (2 * η)) * ‖θ - (θt - η • v)‖ ^ 2 ≤ 0 := by
      have := hdiff θ
      linarith
    have hpos : (0 : ℝ) < 1 / (2 * η) := by positivity
    have hnorm0 : ‖θ - (θt - η • v)‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm : ‖θ - (θt - η • v)‖ = 0 := by nlinarith [norm_nonneg (θ - (θt - η • v))]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl φ
    have hpos : (0 : ℝ) ≤ (1 / (2 * η)) * ‖φ - (θt - η • v)‖ ^ 2 := by positivity
    linarith [hdiff φ]

/-- Section 2.2, Eqs. (10)–(12): For any positive semidefinite symmetric matrix `g` and
step size `η > 0`, a parameter vector `θ*` globally minimizes `qngObjective g η θt gradL` if
and only if it solves the first-order optimality linear system `g (θ* - θt) = -η gradL`. -/
theorem isGlobalMin_qngObjective_iff {g : Matrix P P ℝ} (hg : g.PosSemidef) {η : ℝ} (hη : 0 < η)
    (θt gradL θstar : EuclideanSpace ℝ P) :
    (∀ θ : EuclideanSpace ℝ P,
      qngObjective g η θt gradL θstar ≤ qngObjective g η θt gradL θ) ↔
      (Matrix.toEuclideanLin g) (θstar - θt) = -(η • gradL) := by
  have hgH : g.IsHermitian := hg.isHermitian
  have hquad_nonneg : ∀ u : EuclideanSpace ℝ P,
      0 ≤ ⟪u, (Matrix.toEuclideanLin g) u⟫_ℝ := fun u ↦ by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hg).2 u.ofLp
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, star_trivial, dotProduct_comm] using h
  constructor
  · intro hmin
    let r : EuclideanSpace ℝ P := gradL + η⁻¹ • (Matrix.toEuclideanLin g) (θstar - θt)
    have hr_inner : ∀ u : EuclideanSpace ℝ P, ⟪u, r⟫_ℝ = 0 := fun u ↦ by
      set a : ℝ := (1 / (2 * η)) * ⟪u, (Matrix.toEuclideanLin g) u⟫_ℝ
      set b : ℝ := ⟪u, r⟫_ℝ
      have ha : 0 ≤ a := mul_nonneg (by positivity) (hquad_nonneg u)
      have hpoly : ∀ t : ℝ, 0 ≤ t * b + t ^ 2 * a := fun t ↦ by
        have h := qngObjective_add_sub hgH hη.ne' θt gradL θstar (t • u)
        have hle := hmin (θstar + t • u)
        have h1 : ⟪t • u, r⟫_ℝ = t * b := by rw [inner_smul_left]; simp [b]
        have h2 : (1 / (2 * η)) * ⟪t • u, (Matrix.toEuclideanLin g) (t • u)⟫_ℝ = t ^ 2 * a := by
          rw [map_smul, inner_smul_left, inner_smul_right]
          simp only [conj_trivial, a]
          ring
        linarith
      by_contra hb
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · have h1 := hpoly (-b)
        rw [← ha0] at h1
        nlinarith [sq_pos_of_ne_zero hb]
      · have h1 := hpoly (-b / (2 * a))
        have hcalc : (-b / (2 * a)) * b + (-b / (2 * a)) ^ 2 * a = -(b ^ 2) / (4 * a) := by
          field_simp [ha_pos.ne']
          ring
        rw [hcalc] at h1
        have hneg : -(b ^ 2) / (4 * a) < 0 := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * a)]
          nlinarith [sq_pos_of_ne_zero hb]
        linarith
    have hr0 : r = 0 := inner_self_eq_zero.mp (hr_inner r)
    have hsm : η • r = 0 := by rw [hr0, smul_zero]
    simp only [r, smul_add, smul_smul, mul_inv_cancel₀ hη.ne', one_smul] at hsm
    exact eq_neg_of_add_eq_zero_right hsm
  · intro hlin θ
    have h := qngObjective_add_sub hgH hη.ne' θt gradL θstar (θ - θstar)
    rw [add_sub_cancel, hlin, smul_neg, smul_smul, inv_mul_cancel₀ hη.ne', one_smul,
      add_neg_cancel, inner_zero_right, zero_add] at h
    have hpos : 0 ≤ (1 / (2 * η)) * ⟪θ - θstar, (Matrix.toEuclideanLin g) (θ - θstar)⟫_ℝ :=
      mul_nonneg (by positivity) (hquad_nonneg (θ - θstar))
    linarith

/-- Fréchet derivative of the variational energy loss `ℒ(θ) = (1/2) ⟨ψ_θ, H ψ_θ⟩` for
Hermitian `H` (Section 2.2, Eq. (9) & Appendix A.2, Eq. (43)). -/
theorem hasFDerivAt_energyLoss {P' : Type*} [Finite P'] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℝ P' → EuclideanSpace ℂ ι} {θ : EuclideanSpace ℝ P'}
    (hψ : DifferentiableAt ℝ ψ θ) :
    HasFDerivAt (energyLoss H ψ)
      ((1 / 2 : ℝ) • Complex.reCLM.comp
        (fderiv ℝ (fun φ ↦ ⟪ψ φ, (Matrix.toEuclideanLin H) (ψ φ)⟫_ℂ) θ)) θ := by
  have : Fintype P' := Fintype.ofFinite P'
  let hH_clm : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap.restrictScalars ℝ
  have hHψ : DifferentiableAt ℝ (fun φ ↦ (Matrix.toEuclideanLin H) (ψ φ)) θ :=
    hH_clm.differentiableAt.comp θ hψ
  have hinn : DifferentiableAt ℝ (fun φ ↦ ⟪ψ φ, (Matrix.toEuclideanLin H) (ψ φ)⟫_ℂ) θ :=
    (hasFDerivAt_complexInner hψ.hasFDerivAt hHψ.hasFDerivAt).differentiableAt
  have hre : HasFDerivAt (fun φ ↦ (⟪ψ φ, (Matrix.toEuclideanLin H) (ψ φ)⟫_ℂ).re)
      (Complex.reCLM.comp (fderiv ℝ (fun φ ↦ ⟪ψ φ, (Matrix.toEuclideanLin H) (ψ φ)⟫_ℂ) θ)) θ :=
    Complex.reCLM.hasFDerivAt.comp θ hinn.hasFDerivAt
  have hfun : energyLoss H ψ =
      fun φ ↦ (1 / 2 : ℝ) * (⟪ψ φ, (Matrix.toEuclideanLin H) (ψ φ)⟫_ℂ).re := by
    ext φ; exact energyLoss_eq_half_re_inner H ψ φ
  rw [hfun]
  have _ := hH
  exact hre.const_smul (1 / 2 : ℝ)

/-- Directional derivative of `energyLoss H ψ` for Hermitian `H`:
`Dℒ(θ)(v) = Re ⟨Dψ(θ)(v), H ψ_θ⟩`. -/
theorem fderiv_energyLoss_apply {P' : Type*} [Finite P'] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℝ P' → EuclideanSpace ℂ ι} {θ : EuclideanSpace ℝ P'}
    (hψ : DifferentiableAt ℝ ψ θ) (v : EuclideanSpace ℝ P') :
    fderiv ℝ (energyLoss H ψ) θ v =
      (⟪fderiv ℝ ψ θ v, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ).re := by
  have : Fintype P' := Fintype.ofFinite P'
  have hadj : (Matrix.toEuclideanLin H).adjoint = Matrix.toEuclideanLin H := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
  let hH_clm : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap.restrictScalars ℝ
  have hHψ : HasFDerivAt (fun φ ↦ (Matrix.toEuclideanLin H) (ψ φ))
      (hH_clm.comp (fderiv ℝ ψ θ)) θ :=
    hH_clm.hasFDerivAt.comp θ hψ.hasFDerivAt
  have hinn := fderiv_complexInner_apply hψ hHψ.differentiableAt v
  rw [(hasFDerivAt_energyLoss hH hψ).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, smul_eq_mul,
    hinn, hHψ.fderiv]
  change (1 / 2 : ℝ) * (⟪fderiv ℝ ψ θ v, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ +
    ⟪ψ θ, (Matrix.toEuclideanLin H) (fderiv ℝ ψ θ v)⟫_ℂ).re = _
  have hsym : ⟪ψ θ, (Matrix.toEuclideanLin H) (fderiv ℝ ψ θ v)⟫_ℂ =
      starRingEnd ℂ ⟪fderiv ℝ ψ θ v, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ := by
    calc
      ⟪ψ θ, (Matrix.toEuclideanLin H) (fderiv ℝ ψ θ v)⟫_ℂ
          = ⟪(Matrix.toEuclideanLin H).adjoint (ψ θ), fderiv ℝ ψ θ v⟫_ℂ :=
            (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(Matrix.toEuclideanLin H) (ψ θ), fderiv ℝ ψ θ v⟫_ℂ := by rw [hadj]
      _ = starRingEnd ℂ ⟪fderiv ℝ ψ θ v, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ :=
            (inner_conj_symm _ _).symm
  rw [Complex.add_re, hsym, Complex.conj_re]
  ring

/-- Partial derivative formula for the variational energy loss (Appendix A.2, Eq. (43)):
`∂_i ℒ(θ) = (1/2) Re (⟨∂_i ψ_θ, H ψ_θ⟩ + ⟨ψ_θ, H ∂_i ψ_θ⟩)`. -/
theorem coordDeriv_energyLoss {P' : Type*} [Finite P'] [DecidableEq P'] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℝ P' → EuclideanSpace ℂ ι} {θ : EuclideanSpace ℝ P'}
    (hψ : DifferentiableAt ℝ ψ θ) (i : P') :
    coordDeriv (energyLoss H ψ) i θ =
      (1 / 2 : ℝ) *
        (⟪coordDeriv ψ i θ, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ +
          ⟪ψ θ, (Matrix.toEuclideanLin H) (coordDeriv ψ i θ)⟫_ℂ).re := by
  have hadj : (Matrix.toEuclideanLin H).adjoint = Matrix.toEuclideanLin H := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
  rw [coordDeriv_eq_fderiv, fderiv_energyLoss_apply hH hψ, ← coordDeriv_eq_fderiv]
  have hsym : ⟪ψ θ, (Matrix.toEuclideanLin H) (coordDeriv ψ i θ)⟫_ℂ =
      starRingEnd ℂ ⟪coordDeriv ψ i θ, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ := by
    calc
      ⟪ψ θ, (Matrix.toEuclideanLin H) (coordDeriv ψ i θ)⟫_ℂ
          = ⟪(Matrix.toEuclideanLin H).adjoint (ψ θ), coordDeriv ψ i θ⟫_ℂ :=
            (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(Matrix.toEuclideanLin H) (ψ θ), coordDeriv ψ i θ⟫_ℂ := by rw [hadj]
      _ = starRingEnd ℂ ⟪coordDeriv ψ i θ, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ :=
            (inner_conj_symm _ _).symm
  rw [Complex.add_re, hsym, Complex.conj_re]
  ring

/-- Simplified partial derivative of `energyLoss`: `∂_i ℒ(θ) = Re ⟨∂_i ψ_θ, H ψ_θ⟩`. -/
theorem coordDeriv_energyLoss_eq_re {P' : Type*} [Finite P'] [DecidableEq P']
    [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℝ P' → EuclideanSpace ℂ ι} {θ : EuclideanSpace ℝ P'}
    (hψ : DifferentiableAt ℝ ψ θ) (i : P') :
    coordDeriv (energyLoss H ψ) i θ =
      (⟪coordDeriv ψ i θ, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ).re := by
  rw [coordDeriv_eq_fderiv, fderiv_energyLoss_apply hH hψ, ← coordDeriv_eq_fderiv]

/-- Unconditional range-consistency theorem for Section 2.2, Eqs. (12)–(13):
for any Hermitian Hamiltonian `H` and any differentiable normalized family `ψ_θ`, the energy
gradient `∇ℒ(θ)` automatically lies in `range(g(θ))` — even when `g(θ)` is singular.
Every vector `w ∈ ker(g(θ))` moves `ψ_θ` purely along a global phase `i α ψ_θ`, leaving
`⟨ψ_θ, H ψ_θ⟩` stationary. -/
theorem grad_energyLoss_mem_range_fubiniStudyMetric [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℝ P → EuclideanSpace ℂ ι} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θ, ‖ψ φ‖ = 1) (hψ : DifferentiableAt ℝ ψ θ) :
    gradient (energyLoss H ψ) θ ∈
      LinearMap.range (Matrix.toEuclideanLin (fubiniStudyMetric ψ θ)) := by
  classical
  let g := fubiniStudyMetric ψ θ
  let T := Matrix.toEuclideanLin g
  have hadj : T.adjoint = T := toEuclideanLin_adjoint_of_isHermitian
    (fubiniStudyMetric_isHermitian ψ θ)
  have hker_eq : LinearMap.ker T = (LinearMap.range T)ᗮ := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    constructor
    · intro hw u hu
      rcases hu with ⟨v, rfl⟩
      rw [← LinearMap.adjoint_inner_right, hadj, hw, inner_zero_right]
    · intro hw
      have h0 : ⟪T w, T w⟫_ℝ = 0 := by
        rw [← LinearMap.adjoint_inner_left, hadj]
        exact hw (T (T w)) ⟨T w, rfl⟩
      exact inner_self_eq_zero.mp h0
  rw [← Submodule.orthogonal_orthogonal (K := LinearMap.range T), ← hker_eq,
    Submodule.mem_orthogonal]
  intro w hw
  have hTw : T w = 0 := LinearMap.mem_ker.mp hw
  have hquad0 : ⟪w, T w⟫_ℝ = 0 := by rw [hTw, inner_zero_right]
  have hnorm_sq := fubiniStudyMetric_quadForm_eq_norm_sq hnorm.self_of_nhds w
  have hproj0 : ‖fderiv ℝ ψ θ w - ⟪ψ θ, fderiv ℝ ψ θ w⟫_ℂ • ψ θ‖ = 0 := by
    have hsq : ‖fderiv ℝ ψ θ w - ⟪ψ θ, fderiv ℝ ψ θ w⟫_ℂ • ψ θ‖ ^ 2 = 0 := by
      rw [← hnorm_sq]; exact hquad0
    exact sq_eq_zero_iff.mp hsq
  have hDf : fderiv ℝ ψ θ w = ⟪ψ θ, fderiv ℝ ψ θ w⟫_ℂ • ψ θ :=
    sub_eq_zero.mp (norm_eq_zero.mp hproj0)
  have hre0 : (⟪ψ θ, fderiv ℝ ψ θ w⟫_ℂ).re = 0 := re_inner_fderiv_eq_zero hnorm hψ w
  have him0 : (⟪ψ θ, (Matrix.toEuclideanLin H) (ψ θ)⟫_ℂ).im = 0 :=
    inner_hermitian_im_eq_zero hH (ψ θ)
  have hdiffL : DifferentiableAt ℝ (energyLoss H ψ) θ :=
    (hasFDerivAt_energyLoss hH hψ).differentiableAt
  rw [inner_gradient_eq_fderiv hdiffL w, fderiv_energyLoss_apply hH hψ w, hDf,
    inner_smul_left]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hre0, him0, zero_mul, mul_zero,
    sub_self]

/-- The Quantum Natural Gradient parameter update via the Moore-Penrose pseudoinverse
`g⁺(θ_t)` (Section 2.2, Eq. (13)): `θ_{t+1} = θ_t - η g⁺(θ_t) ∇ℒ(θ_t)`,
implemented via `Matrix.covariancePseudoInverse` from `TauCeti`. -/
noncomputable def qngStep (g : Matrix P P ℝ) (η : ℝ)
    (θt gradL : EuclideanSpace ℝ P) : EuclideanSpace ℝ P :=
  θt - η • (Matrix.toEuclideanLin g.covariancePseudoInverse) gradL

/-- Explicit formula for `qngStep`. -/
theorem qngStep_eq (g : Matrix P P ℝ) (η : ℝ) (θt gradL : EuclideanSpace ℝ P) :
    qngStep g η θt gradL = θt - η • (Matrix.toEuclideanLin g.covariancePseudoInverse) gradL := by
  rfl

/-- For positive semidefinite `g` and `gradL ∈ range(g)`, `qngStep` solves the linear system
`g (θ_{t+1} - θ_t) = -η gradL` (Section 2.2, Eqs. (12)–(13)). -/
theorem qngStep_solves_linearSystem {g : Matrix P P ℝ} (hg : g.PosSemidef) (η : ℝ)
    (θt gradL : EuclideanSpace ℝ P)
    (hmem : gradL ∈ LinearMap.range (Matrix.toEuclideanLin g)) :
    (Matrix.toEuclideanLin g) (qngStep g η θt gradL - θt) = -(η • gradL) := by
  rw [qngStep_eq, sub_sub_cancel_left, map_neg, map_smul, ← toEuclideanLin_mul_apply,
    Matrix.toEuclideanLin_mul_covariancePseudoInverse hg,
    ContinuousLinearMap.coe_coe, (Submodule.starProjection_eq_self_iff).mpr hmem]

/-- For positive semidefinite `g`, `η > 0`, and `gradL ∈ range(g)`, `qngStep` globally
minimizes the proximal QNG objective `qngObjective g η θt gradL` (Section 2.2, Eqs. (10)–(13)). -/
theorem qngStep_isGlobalMin {g : Matrix P P ℝ} (hg : g.PosSemidef) {η : ℝ} (hη : 0 < η)
    (θt gradL : EuclideanSpace ℝ P)
    (hmem : gradL ∈ LinearMap.range (Matrix.toEuclideanLin g))
    (θ : EuclideanSpace ℝ P) :
    qngObjective g η θt gradL (qngStep g η θt gradL) ≤ qngObjective g η θt gradL θ :=
  (isGlobalMin_qngObjective_iff hg hη θt gradL (qngStep g η θt gradL)).mpr
    (qngStep_solves_linearSystem hg η θt gradL hmem) θ

/-- Unconditional optimality of the QNG pseudoinverse update (Section 2.2, Eqs. (9)–(13))
for any Hermitian Hamiltonian `H` and differentiable normalized family `ψ_θ`, without requiring
invertibility of the Fubini-Study metric tensor `g(θ_t)`. -/
theorem qngStep_energyLoss_solves_linearSystem [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℝ P → EuclideanSpace ℂ ι} {θt : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θt, ‖ψ φ‖ = 1) (hψ : DifferentiableAt ℝ ψ θt) (η : ℝ) :
    (Matrix.toEuclideanLin (fubiniStudyMetric ψ θt))
      (qngStep (fubiniStudyMetric ψ θt) η θt (gradient (energyLoss H ψ) θt) - θt) =
      -(η • gradient (energyLoss H ψ) θt) :=
  qngStep_solves_linearSystem (fubiniStudyMetric_posSemidef hnorm.self_of_nhds) η θt _
    (grad_energyLoss_mem_range_fubiniStudyMetric hH hnorm hψ)

/-- Unconditional global minimization of the QNG proximal subproblem (Eq. (10)) by the
pseudoinverse update (Eq. (13)) for variational quantum energy loss `ℒ(θ)` (Eq. (9)). -/
theorem qngStep_energyLoss_isGlobalMin [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℝ P → EuclideanSpace ℂ ι} {θt : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θt, ‖ψ φ‖ = 1) (hψ : DifferentiableAt ℝ ψ θt)
    {η : ℝ} (hη : 0 < η) (θ : EuclideanSpace ℝ P) :
    qngObjective (fubiniStudyMetric ψ θt) η θt (gradient (energyLoss H ψ) θt)
      (qngStep (fubiniStudyMetric ψ θt) η θt (gradient (energyLoss H ψ) θt)) ≤
      qngObjective (fubiniStudyMetric ψ θt) η θt (gradient (energyLoss H ψ) θt) θ :=
  qngStep_isGlobalMin (fubiniStudyMetric_posSemidef hnorm.self_of_nhds) hη θt _
    (grad_energyLoss_mem_range_fubiniStudyMetric hH hnorm hψ) θ

/-- Minimum-norm characterization of `qngStep`: among all solutions `θ` to the QNG linear
system `g (θ - θt) = -η gradL`, `qngStep g η θt gradL` minimizes the Euclidean step length
`‖θ - θt‖`. -/
theorem qngStep_min_norm {g : Matrix P P ℝ} (hg : g.PosSemidef) (η : ℝ)
    (θt gradL θ : EuclideanSpace ℝ P)
    (hθ : (Matrix.toEuclideanLin g) (θ - θt) = -(η • gradL)) :
    ‖qngStep g η θt gradL - θt‖ ≤ ‖θ - θt‖ := by
  by_cases hη : η = 0
  · rw [qngStep_eq, hη, zero_smul, sub_zero, sub_self, norm_zero]
    exact norm_nonneg _
  · have hmem : gradL ∈ LinearMap.range (Matrix.toEuclideanLin g) := by
      refine ⟨(-η⁻¹) • (θ - θt), ?_⟩
      rw [map_smul, hθ, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hη, neg_one_smul, neg_neg]
    let dstar := qngStep g η θt gradL - θt
    let u := (θ - θt) - dstar
    have hu_ker : (Matrix.toEuclideanLin g) u = 0 := by
      simp only [u, map_sub, hθ, dstar, qngStep_solves_linearSystem hg η θt gradL hmem, sub_self]
    have hd_range : dstar ∈ LinearMap.range (Matrix.toEuclideanLin g) := by
      have hcov : g.covariancePseudoInverse = g * (g.covariancePseudoInverse *
          g.covariancePseudoInverse) := by
        calc
          g.covariancePseudoInverse
              = g.covariancePseudoInverse * g * g.covariancePseudoInverse :=
                (Matrix.covariancePseudoInverse_mul_self_mul g).symm
          _ = g * g.covariancePseudoInverse * g.covariancePseudoInverse := by
                rw [(Matrix.commute_covariancePseudoInverse g).eq]
          _ = g * (g.covariancePseudoInverse * g.covariancePseudoInverse) := by
                rw [Matrix.mul_assoc]
      refine ⟨-(η • (Matrix.toEuclideanLin
          (g.covariancePseudoInverse * g.covariancePseudoInverse)) gradL), ?_⟩
      rw [map_neg, map_smul, ← toEuclideanLin_mul_apply, ← hcov]
      simp [dstar, qngStep_eq]
    have horth : ⟪dstar, u⟫_ℝ = 0 := by
      rcases hd_range with ⟨v, hv⟩
      rw [← hv, ← LinearMap.adjoint_inner_right,
        toEuclideanLin_adjoint_of_isHermitian hg.isHermitian, hu_ker, inner_zero_right]
    have hsplit : θ - θt = dstar + u := by simp [u]
    have hpyth : ‖θ - θt‖ ^ 2 = ‖dstar‖ ^ 2 + ‖u‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real, horth]
      ring
    have hsq : ‖dstar‖ ^ 2 ≤ ‖θ - θt‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
    nlinarith [norm_nonneg dstar, norm_nonneg (θ - θt)]

/-- When `g` is positive definite (non-degenerate), `qngStep` reduces to exact inverse
preconditioning `θ_t - η g⁻¹ ∇ℒ(θ_t)`. -/
theorem qngStep_eq_inv_of_posDef {g : Matrix P P ℝ} (hg : g.PosDef) (η : ℝ)
    (θt gradL : EuclideanSpace ℝ P) :
    qngStep g η θt gradL = θt - η • (Matrix.toEuclideanLin g⁻¹) gradL := by
  rw [qngStep_eq, Matrix.covariancePseudoInverse_of_posDef hg]

/-- Continuous-time step-size limit of the discrete QNG update (Section 2.2, line 137):
for every nonzero step size `η ≠ 0`, the finite-difference velocity
`(θ_{t+1} - θ_t) / η` satisfies the exact continuous-time equation `g(θ_t) θ̇ = -∇ℒ(θ_t)`,
and hence converges as `η → 0` to `-g⁺(θ_t) ∇ℒ(θ_t)`. -/
theorem qng_continuous_time_limit {g : Matrix P P ℝ} (hg : g.PosSemidef)
    (θt gradL : EuclideanSpace ℝ P)
    (hmem : gradL ∈ LinearMap.range (Matrix.toEuclideanLin g)) :
    (∀ η : ℝ, η ≠ 0 →
      (Matrix.toEuclideanLin g) (η⁻¹ • (qngStep g η θt gradL - θt)) = -gradL) ∧
    Tendsto (fun η : ℝ ↦ η⁻¹ • (qngStep g η θt gradL - θt)) (nhdsWithin 0 {0}ᶜ)
      (𝓝 (-(Matrix.toEuclideanLin g.covariancePseudoInverse) gradL)) := by
  have hconst : ∀ η : ℝ, η ≠ 0 →
      η⁻¹ • (qngStep g η θt gradL - θt) =
        -(Matrix.toEuclideanLin g.covariancePseudoInverse) gradL := fun η hη ↦ by
    rw [qngStep_eq, sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hη, one_smul]
  refine ⟨fun η hη ↦ ?_, ?_⟩
  · rw [map_smul, qngStep_solves_linearSystem hg η θt gradL hmem, smul_neg, smul_smul,
      inv_mul_cancel₀ hη, one_smul]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hconst η hη).symm

end ProximalQNG

/-! ### Section 1, Bullet 1: Reparametrization Invariance of QNG -/

section ReparametrizationInvariance

variable {P P' H : Type*} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Chain rule for Euclidean gradients: under a differentiable map
`φ : EuclideanSpace ℝ P' → EuclideanSpace ℝ P` with Jacobian matrix `J`
(`Matrix.toEuclideanLin J = fderiv ℝ φ θ'`), `∇(ℒ ∘ φ)(θ') = Jᵀ ∇ℒ(φ(θ'))`. -/
theorem gradient_comp {ℒ : EuclideanSpace ℝ P → ℝ}
    {φ : EuclideanSpace ℝ P' → EuclideanSpace ℝ P} {θ' : EuclideanSpace ℝ P'}
    (hℒ : DifferentiableAt ℝ ℒ (φ θ')) (hφ : DifferentiableAt ℝ φ θ')
    (J : Matrix P P' ℝ)
    (hJ : ∀ v', (Matrix.toEuclideanLin J) v' = fderiv ℝ φ θ' v') :
    gradient (ℒ ∘ φ) θ' = (Matrix.toEuclideanLin Jᵀ) (gradient ℒ (φ θ')) := by
  apply ext_inner_right ℝ
  intro v'
  have hcomp : DifferentiableAt ℝ (ℒ ∘ φ) θ' := hℒ.comp θ' hφ
  rw [real_inner_comm, inner_gradient_eq_fderiv hcomp v', fderiv_comp θ' hℒ hφ,
    ContinuousLinearMap.comp_apply, ← hJ v', ← inner_gradient_eq_fderiv hℒ]
  have hadj : (Matrix.toEuclideanLin J).adjoint = Matrix.toEuclideanLin Jᵀ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rfl
  rw [← hadj, LinearMap.adjoint_inner_left, real_inner_comm]

omit [DecidableEq P] in
private theorem jacobian_eq_of_toEuclideanLin
    {φ : EuclideanSpace ℝ P' → EuclideanSpace ℝ P} {θ' : EuclideanSpace ℝ P'}
    (J : Matrix P P' ℝ)
    (hJ : ∀ v', (Matrix.toEuclideanLin J) v' = fderiv ℝ φ θ' v') :
    J = Matrix.of fun k i ↦ (coordDeriv φ i θ').ofLp k := by
  ext k i
  have hv := hJ (EuclideanSpace.single i (1 : ℝ))
  have hki := congrArg (fun x : EuclideanSpace ℝ P ↦ x.ofLp k) hv
  rw [← coordDeriv_eq_fderiv] at hki
  rw [Matrix.of_apply, ← hki, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  simp

/-- Exact reparametrization invariance of the QNG linear system (Section 1, bullet 1):
under a smooth local reparametrization `φ` with injective `Jᵀ`, a tangent step `v'` solves
the reparametrized QNG equation `g_{ψ ∘ φ}(θ') v' = -η ∇(ℒ ∘ φ)(θ')` if and only if its
pushforward `J v' = Dφ(θ')(v')` solves the original QNG equation
`g_ψ(φ(θ')) (J v') = -η ∇ℒ(φ(θ'))`. -/
theorem qng_reparametrization_invariance
    {ψ : EuclideanSpace ℝ P → H} {ℒ : EuclideanSpace ℝ P → ℝ}
    {φ : EuclideanSpace ℝ P' → EuclideanSpace ℝ P} {θ' : EuclideanSpace ℝ P'}
    (hψ : DifferentiableAt ℝ ψ (φ θ')) (hℒ : DifferentiableAt ℝ ℒ (φ θ'))
    (hφ : DifferentiableAt ℝ φ θ')
    (J : Matrix P P' ℝ) (hJ : ∀ v', (Matrix.toEuclideanLin J) v' = fderiv ℝ φ θ' v')
    (hJ_inj : Function.Injective (Matrix.toEuclideanLin Jᵀ))
    (η : ℝ) (v' : EuclideanSpace ℝ P') :
    (Matrix.toEuclideanLin (fubiniStudyMetric (ψ ∘ φ) θ')) v' =
        -(η • gradient (ℒ ∘ φ) θ') ↔
      (Matrix.toEuclideanLin (fubiniStudyMetric ψ (φ θ'))) (fderiv ℝ φ θ' v') =
        -(η • gradient ℒ (φ θ')) := by
  have hJ_eq := jacobian_eq_of_toEuclideanLin J hJ
  have hmetric : fubiniStudyMetric (ψ ∘ φ) θ' = Jᵀ * fubiniStudyMetric ψ (φ θ') * J := by
    have hm := fubiniStudyMetric_comp hψ hφ
    simpa only [← hJ_eq] using hm
  have hgrad := gradient_comp hℒ hφ J hJ
  have hmul : (Matrix.toEuclideanLin (Jᵀ * fubiniStudyMetric ψ (φ θ') * J)) v' =
      (Matrix.toEuclideanLin Jᵀ)
        ((Matrix.toEuclideanLin (fubiniStudyMetric ψ (φ θ'))) (fderiv ℝ φ θ' v')) := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hJ v']
  rw [hmetric, hgrad, hmul, ← map_smul, ← map_neg]
  exact hJ_inj.eq_iff

/-- Exact pushforward covariance of the QNG step (Section 1, bullet 1) in the non-degenerate
case: for an invertible square Jacobian `J` (`IsUnit J.det`) and positive definite
`g_ψ(φ(θ'))`, the pushforward of the reparametrized QNG displacement equals the original QNG
displacement: `Dφ(θ')(θ'_{t+1} - θ'_t) = θ_{t+1} - θ_t`. -/
theorem qngStep_reparametrization_covariant
    {ψ : EuclideanSpace ℝ P → H} {ℒ : EuclideanSpace ℝ P → ℝ}
    {φ : EuclideanSpace ℝ P → EuclideanSpace ℝ P} {θ' : EuclideanSpace ℝ P}
    (hψ : DifferentiableAt ℝ ψ (φ θ')) (hℒ : DifferentiableAt ℝ ℒ (φ θ'))
    (hφ : DifferentiableAt ℝ φ θ')
    (J : Matrix P P ℝ) (hJ : ∀ v', (Matrix.toEuclideanLin J) v' = fderiv ℝ φ θ' v')
    (hJ_unit : IsUnit J.det)
    (hg_pd : (fubiniStudyMetric ψ (φ θ')).PosDef) (η : ℝ) :
    fderiv ℝ φ θ'
      (qngStep (fubiniStudyMetric (ψ ∘ φ) θ') η θ' (gradient (ℒ ∘ φ) θ') - θ') =
      qngStep (fubiniStudyMetric ψ (φ θ')) η (φ θ') (gradient ℒ (φ θ')) - φ θ' := by
  have hJ_eq := jacobian_eq_of_toEuclideanLin J hJ
  have hmetric : fubiniStudyMetric (ψ ∘ φ) θ' = Jᵀ * fubiniStudyMetric ψ (φ θ') * J := by
    have hm := fubiniStudyMetric_comp hψ hφ
    simpa only [← hJ_eq] using hm
  have hJT_unit : IsUnit Jᵀ.det := by simpa [Matrix.det_transpose] using hJ_unit
  have hJT_inj : Function.Injective (Matrix.toEuclideanLin Jᵀ) := by
    intro x y hxy
    have hinv := congrArg (Matrix.toEuclideanLin Jᵀ⁻¹) hxy
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      Matrix.nonsing_inv_mul _ hJT_unit, toEuclideanLin_one_apply, toEuclideanLin_one_apply] at hinv
    exact hinv
  have hJ_inj : Function.Injective (Matrix.toEuclideanLin J) := by
    intro x y hxy
    have hinv := congrArg (Matrix.toEuclideanLin J⁻¹) hxy
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      Matrix.nonsing_inv_mul _ hJ_unit, toEuclideanLin_one_apply, toEuclideanLin_one_apply] at hinv
    exact hinv
  have hg'_pd : (fubiniStudyMetric (ψ ∘ φ) θ').PosDef := by
    rw [hmetric, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hg_pd.isHermitian.eq, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_assoc]
    · have hJx : J.mulVec x ≠ 0 := by
        intro h0
        apply hx
        have hlin : (Matrix.toEuclideanLin J) (WithLp.toLp 2 x) = (Matrix.toEuclideanLin J) 0 := by
          ext i; simp [Matrix.toLpLin_apply, h0]
        exact congrArg WithLp.ofLp (hJ_inj hlin)
      have hdot : dotProduct (star x) ((Jᵀ * fubiniStudyMetric ψ (φ θ') * J).mulVec x) =
          dotProduct (star (J.mulVec x)) ((fubiniStudyMetric ψ (φ θ')).mulVec (J.mulVec x)) := by
        simp only [star_trivial]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
      rw [hdot]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hg_pd).2 hJx
  have hg_unit : IsUnit (fubiniStudyMetric ψ (φ θ')).det := IsUnit.mk0 _ hg_pd.det_pos.ne'
  have hg'_unit : IsUnit (fubiniStudyMetric (ψ ∘ φ) θ').det := IsUnit.mk0 _ hg'_pd.det_pos.ne'
  have hmem' : gradient (ℒ ∘ φ) θ' ∈
      LinearMap.range (Matrix.toEuclideanLin (fubiniStudyMetric (ψ ∘ φ) θ')) := by
    refine ⟨(Matrix.toEuclideanLin (fubiniStudyMetric (ψ ∘ φ) θ')⁻¹) (gradient (ℒ ∘ φ) θ'), ?_⟩
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hg'_unit, toEuclideanLin_one_apply]
  have hmem : gradient ℒ (φ θ') ∈
      LinearMap.range (Matrix.toEuclideanLin (fubiniStudyMetric ψ (φ θ'))) := by
    refine ⟨(Matrix.toEuclideanLin (fubiniStudyMetric ψ (φ θ'))⁻¹) (gradient ℒ (φ θ')), ?_⟩
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hg_unit, toEuclideanLin_one_apply]
  have hsol' := qngStep_solves_linearSystem hg'_pd.posSemidef η θ' _ hmem'
  have hpush := (qng_reparametrization_invariance hψ hℒ hφ J hJ hJT_inj η _).mp hsol'
  have hsol := qngStep_solves_linearSystem hg_pd.posSemidef η (φ θ') _ hmem
  have hgeq : (Matrix.toEuclideanLin (fubiniStudyMetric ψ (φ θ')))
      (fderiv ℝ φ θ' (qngStep (fubiniStudyMetric (ψ ∘ φ) θ') η θ' (gradient (ℒ ∘ φ) θ') - θ')) =
      (Matrix.toEuclideanLin (fubiniStudyMetric ψ (φ θ')))
        (qngStep (fubiniStudyMetric ψ (φ θ')) η (φ θ') (gradient ℒ (φ θ')) - φ θ') :=
    hpush.trans hsol.symm
  have hginv := congrArg (Matrix.toEuclideanLin (fubiniStudyMetric ψ (φ θ'))⁻¹) hgeq
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul _ hg_unit, toEuclideanLin_one_apply, toEuclideanLin_one_apply] at hginv
  exact hginv

end ReparametrizationInvariance

end Papers.arxiv_1909_02108

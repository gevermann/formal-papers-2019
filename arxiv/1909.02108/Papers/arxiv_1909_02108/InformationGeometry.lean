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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_1909_02108.Defs
public import Papers.arxiv_1909_02108.Metrics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Quantum Geometric Tensor, Berry Curvature, and Fisher Reduction (`arXiv:1909.02108`)

This module formalizes the Quantum Geometric Tensor, Fubini-Study line element, Berry curvature,
and classical Fisher information reduction from Section 2.1, Appendix A.1, and Appendix A.4 of
James Stokes, Josh Izaac, Nathan Killoran, and Giuseppe Carleo, *Quantum Natural Gradient*
(`arXiv:1909.02108`).

## Main results

* `Papers.arxiv_1909_02108.inner_add_inner_coordDeriv_eq_zero`,
  `Papers.arxiv_1909_02108.second_order_norm_identity`: first- and second-order normalization
  identities (App. A.1, Eqs. (29)–(30), (34)).
* `Papers.arxiv_1909_02108.qgt_isHermitian`, `Papers.arxiv_1909_02108.qgt_posSemidef`,
  `Papers.arxiv_1909_02108.fubiniStudyMetric_posSemidef`,
  `Papers.arxiv_1909_02108.qgt_phase_invariant`, `Papers.arxiv_1909_02108.qgt_comp`:
  Hermiticity, positive semidefiniteness, local phase invariance, and pullback law of `G_{ij}`
  and `g_{ij}`.
* `Papers.arxiv_1909_02108.arccos_sq_sub_one_sub_sq_bound`,
  `Papers.arxiv_1909_02108.fidelity_sq_taylor_expansion`,
  `Papers.arxiv_1909_02108.fubiniStudyDistVec_sq_taylor_expansion`,
  `Papers.arxiv_1909_02108.fubiniStudyDist_sq_taylor_expansion`: quadratic Taylor expansion
  `d²(P_{ψ_θ}, P_{ψ_{θ+h}}) = ∑ g_{ij}(θ) h_i h_j + o(‖h‖²)` (§2.1 Eq. (6), App. A.1).
* `Papers.arxiv_1909_02108.berryConnection_im_eq_zero`,
  `Papers.arxiv_1909_02108.im_qgt_eq_neg_half_berryCurvature`: Berry connection reality and
  `Im[G_{ij}(θ)] = -(1/2)(∂_i A_j(θ) - ∂_j A_i(θ))` (App. A.1, Eqs. (36)–(37)).
* `Papers.arxiv_1909_02108.qsampleState`,
  `Papers.arxiv_1909_02108.berryConnection_qsampleState_eq_zero`,
  `Papers.arxiv_1909_02108.qgt_qsampleState_eq_quarter_fisherInfo`,
  `Papers.arxiv_1909_02108.fisherRaoDist_sq_taylor_expansion`: quantum-sample reduction
  `G_{ij}(θ) = (1/4) I_{ij}(θ)` and Fisher-Rao line element (§2.1 Eqs. (3), (8), App. A.4).
* `Papers.arxiv_1909_02108.blochState`, `Papers.arxiv_1909_02108.im_qgt_blochState_ne_zero`:
  non-degenerate Bloch-sphere witness showing nonzero `Im[G_{01}]` beyond classical states.
-/

public section

namespace Papers.arxiv_1909_02108

open scoped RealInnerProductSpace InnerProductSpace Topology ComplexOrder
open Filter Asymptotics

/-! ### Appendix A.1: Normalization identities and QGT structural properties -/

section QuantumGeometricTensor

variable {P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- First-order normalization identity (Appendix A.1, Eq. (29)):
if `‖ψ_φ‖ = 1` near `θ` and `ψ` is differentiable at `θ`, then
`⟨ψ_θ, ∂_i ψ_θ⟩ + ⟨∂_i ψ_θ, ψ_θ⟩ = 0`. -/
theorem inner_add_inner_coordDeriv_eq_zero [Finite P] [DecidableEq P]
    {ψ : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θ, ‖ψ φ‖ = 1) (hdiff : DifferentiableAt ℝ ψ θ) (i : P) :
    ⟪ψ θ, coordDeriv ψ i θ⟫_ℂ + ⟪coordDeriv ψ i θ, ψ θ⟫_ℂ = 0 := by
  have : Fintype P := Fintype.ofFinite P
  have hev : (fun φ ↦ ⟪ψ φ, ψ φ⟫_ℂ) =ᶠ[𝓝 θ] (fun _ ↦ (1 : ℂ)) :=
    hnorm.mono fun φ hφ ↦ by
      dsimp only
      rw [inner_self_eq_norm_sq_to_K, hφ]
      simp
  have h1 : coordDeriv (fun φ ↦ ⟪ψ φ, ψ φ⟫_ℂ) i θ = 0 := by
    rw [coordDeriv_eq_fderiv, hev.fderiv_eq]
    simp
  rw [coordDeriv_complexInner hdiff hdiff i] at h1
  linear_combination h1

/-- First-order normalization identity in real-part form (Appendix A.1, Eq. (34)):
`Re[⟨ψ_θ, ∂_i ψ_θ⟩] = 0`. -/
theorem re_inner_coordDeriv_eq_zero [Finite P] [DecidableEq P]
    {ψ : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θ, ‖ψ φ‖ = 1) (hdiff : DifferentiableAt ℝ ψ θ) (i : P) :
    (⟪ψ θ, coordDeriv ψ i θ⟫_ℂ).re = 0 := by
  have h := congrArg Complex.re (inner_add_inner_coordDeriv_eq_zero hnorm hdiff i)
  rw [Complex.add_re, Complex.zero_re, ← inner_conj_symm (coordDeriv ψ i θ) (ψ θ),
    Complex.conj_re] at h
  linarith

/-- Directional form of the first-order normalization identity:
`Re[⟨ψ_θ, Dψ_θ(v)⟩] = 0` for every tangent vector `v`. -/
theorem re_inner_fderiv_eq_zero [Finite P]
    {ψ : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θ, ‖ψ φ‖ = 1) (hdiff : DifferentiableAt ℝ ψ θ)
    (v : EuclideanSpace ℝ P) :
    (⟪ψ θ, fderiv ℝ ψ θ v⟫_ℂ).re = 0 := by
  classical
  have : Fintype P := Fintype.ofFinite P
  rw [fderiv_apply_eq_sum_coordDeriv, inner_sum, Complex.re_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Complex.coe_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    re_inner_coordDeriv_eq_zero hnorm hdiff i]
  ring

/-- Second-order normalization identity (Appendix A.1, Eq. (30)):
`⟨ψ_θ, ∂_i ∂_j ψ_θ⟩ + ⟨∂_i ∂_j ψ_θ, ψ_θ⟩ + ⟨∂_i ψ_θ, ∂_j ψ_θ⟩ + ⟨∂_j ψ_θ, ∂_i ψ_θ⟩ = 0`. -/
theorem second_order_norm_identity [Fintype P] [DecidableEq P]
    {ψ : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θ, ‖ψ φ‖ = 1) (hC2 : ContDiffAt ℝ 2 ψ θ) (i j : P) :
    ⟪ψ θ, coordDeriv₂ ψ i j θ⟫_ℂ + ⟪coordDeriv₂ ψ i j θ, ψ θ⟫_ℂ +
      ⟪coordDeriv ψ i θ, coordDeriv ψ j θ⟫_ℂ +
      ⟪coordDeriv ψ j θ, coordDeriv ψ i θ⟫_ℂ = 0 := by
  have hev_C2 : ∀ᶠ φ in 𝓝 θ, ContDiffAt ℝ 2 ψ φ := hC2.eventually (by simp)
  have hev_norm : ∀ᶠ φ in 𝓝 θ, ∀ᶠ φ' in 𝓝 φ, ‖ψ φ'‖ = 1 :=
    eventually_eventually_nhds.mpr hnorm
  have hev_zero :
      (fun φ ↦ ⟪ψ φ, coordDeriv ψ j φ⟫_ℂ + ⟪coordDeriv ψ j φ, ψ φ⟫_ℂ) =ᶠ[𝓝 θ] (fun _ ↦ (0 : ℂ)) :=
    (hev_norm.and hev_C2).mono fun φ ⟨hφn, hφc⟩ ↦
      inner_add_inner_coordDeriv_eq_zero hφn (hφc.differentiableAt (by norm_num)) j
  have hderiv_zero :
      coordDeriv (fun φ ↦ ⟪ψ φ, coordDeriv ψ j φ⟫_ℂ + ⟪coordDeriv ψ j φ, ψ φ⟫_ℂ) i θ = 0 := by
    rw [coordDeriv_eq_fderiv, hev_zero.fderiv_eq]
    simp
  have hdiff_ψ : DifferentiableAt ℝ ψ θ := hC2.differentiableAt (by norm_num)
  have hdiff_dj : DifferentiableAt ℝ (coordDeriv ψ j) θ :=
    differentiableAt_coordDeriv hC2 j
  have h1 : DifferentiableAt ℝ (fun φ ↦ ⟪ψ φ, coordDeriv ψ j φ⟫_ℂ) θ :=
    (hasFDerivAt_complexInner hdiff_ψ.hasFDerivAt hdiff_dj.hasFDerivAt).differentiableAt
  have h2 : DifferentiableAt ℝ (fun φ ↦ ⟪coordDeriv ψ j φ, ψ φ⟫_ℂ) θ :=
    (hasFDerivAt_complexInner hdiff_dj.hasFDerivAt hdiff_ψ.hasFDerivAt).differentiableAt
  rw [coordDeriv_add i h1 h2, coordDeriv_complexInner hdiff_ψ hdiff_dj i,
    coordDeriv_complexInner hdiff_dj hdiff_ψ i, ← coordDeriv₂_eq_coordDeriv] at hderiv_zero
  linear_combination hderiv_zero

/-- The Quantum Geometric Tensor `G(θ)` is Hermitian (`Gᴴ = G`). -/
theorem qgt_isHermitian [DecidableEq P]
    (ψ : EuclideanSpace ℝ P → H) (θ : EuclideanSpace ℝ P) :
    (qgt ψ θ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, qgt_apply, star_sub, star_mul', Complex.star_def,
    inner_conj_symm]
  ring

/-- Quadratic form identity for the QGT: for any `w : P → ℂ` and unit `ψ_θ`,
`∑_{i,j} conj(w_i) G_{ij}(θ) w_j = ‖v - ⟨ψ_θ, v⟩ ψ_θ‖²` where `v = ∑_j w_j ∂_j ψ_θ`. -/
theorem qgt_quadForm_eq_norm_sq [Fintype P] [DecidableEq P]
    {ψ : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P} (hψ : ‖ψ θ‖ = 1) (w : P → ℂ) :
    dotProduct (star w) ((qgt ψ θ).mulVec w) =
      ((‖(∑ j : P, w j • coordDeriv ψ j θ) -
        ⟪ψ θ, ∑ j : P, w j • coordDeriv ψ j θ⟫_ℂ • ψ θ‖ ^ 2 : ℝ) : ℂ) := by
  set v : H := ∑ j : P, w j • coordDeriv ψ j θ
  have hvv : ⟪v, v⟫_ℂ = ∑ i : P, ∑ j : P, star (w i) * w j *
      ⟪coordDeriv ψ i θ, coordDeriv ψ j θ⟫_ℂ := by
    simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hψv : ⟪v, ψ θ⟫_ℂ * ⟪ψ θ, v⟫_ℂ =
      ∑ i : P, ∑ j : P, star (w i) * w j *
        (⟪coordDeriv ψ i θ, ψ θ⟫_ℂ * ⟪ψ θ, coordDeriv ψ j θ⟫_ℂ) := by
    simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.star_def]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlhs : dotProduct (star w) ((qgt ψ θ).mulVec w) =
      ⟪v, v⟫_ℂ - ⟪v, ψ θ⟫_ℂ * ⟪ψ θ, v⟫_ℂ := by
    rw [hvv, hψv]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, qgt_apply]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlhs]
  have hrhs : ((‖v - ⟪ψ θ, v⟫_ℂ • ψ θ‖ ^ 2 : ℝ) : ℂ) =
      ⟪v - ⟪ψ θ, v⟫_ℂ • ψ θ, v - ⟪ψ θ, v⟫_ℂ • ψ θ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hrhs]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K (ψ θ), hψ, ← inner_conj_symm (ψ θ) v]
  push_cast
  ring

/-- The Quantum Geometric Tensor `G(θ)` is positive semidefinite for any unit state `‖ψ_θ‖ = 1`. -/
theorem qgt_posSemidef [Finite P] [DecidableEq P]
    {ψ : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P} (hψ : ‖ψ θ‖ = 1) :
    (qgt ψ θ).PosSemidef := by
  have : Fintype P := Fintype.ofFinite P
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨qgt_isHermitian ψ θ, fun w ↦ ?_⟩
  rw [qgt_quadForm_eq_norm_sq hψ w, Complex.nonneg_iff]
  exact ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _, by rw [Complex.ofReal_im]⟩

/-- The Fubini-Study metric tensor `g(θ) = Re[G(θ)]` is symmetric (`g.IsHermitian`). -/
theorem fubiniStudyMetric_isHermitian [DecidableEq P]
    (ψ : EuclideanSpace ℝ P → H) (θ : EuclideanSpace ℝ P) :
    (fubiniStudyMetric ψ θ).IsHermitian := by
  ext i j
  have hH := congrArg (fun M ↦ (M i j).re) (qgt_isHermitian ψ θ).eq
  simpa only [Matrix.conjTranspose_apply, fubiniStudyMetric_apply, star_trivial,
    Complex.star_def, Complex.conj_re] using hH

/-- Real quadratic form identity for the Fubini-Study metric tensor `g(θ)`:
`⟨w, g(θ) w⟩ = ‖v - ⟨ψ_θ, v⟩ ψ_θ‖²` where `v = Dψ_θ(w)`. -/
theorem fubiniStudyMetric_quadForm_eq_norm_sq [Fintype P] [DecidableEq P]
    {ψ : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P} (hψ : ‖ψ θ‖ = 1)
    (w : EuclideanSpace ℝ P) :
    ⟪w, (Matrix.toEuclideanLin (fubiniStudyMetric ψ θ)) w⟫_ℝ =
      ‖fderiv ℝ ψ θ w - ⟪ψ θ, fderiv ℝ ψ θ w⟫_ℂ • ψ θ‖ ^ 2 := by
  let wC : P → ℂ := fun i ↦ (w.ofLp i : ℂ)
  have hcomplex := qgt_quadForm_eq_norm_sq hψ wC
  have hv : ∑ j : P, wC j • coordDeriv ψ j θ = fderiv ℝ ψ θ w := by
    rw [fderiv_apply_eq_sum_coordDeriv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Complex.coe_smul (w.ofLp j) (coordDeriv ψ j θ)
  rw [hv] at hcomplex
  have hre := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re] at hre
  rw [← hre, PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp,
    RCLike.inner_apply, conj_trivial, fubiniStudyMetric_apply, Pi.star_apply, wC,
    Complex.star_def, Complex.conj_ofReal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The Fubini-Study metric tensor `g(θ) = Re[G(θ)]` is positive semidefinite for any unit state
`‖ψ_θ‖ = 1` (§2.1, §2.2). -/
theorem fubiniStudyMetric_posSemidef [Finite P] [DecidableEq P]
    {ψ : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P} (hψ : ‖ψ θ‖ = 1) :
    (fubiniStudyMetric ψ θ).PosSemidef := by
  have : Fintype P := Fintype.ofFinite P
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fubiniStudyMetric_isHermitian ψ θ, fun w ↦ ?_⟩
  let wE : EuclideanSpace ℝ P := WithLp.toLp 2 w
  have hq := fubiniStudyMetric_quadForm_eq_norm_sq hψ wE
  have hdot : dotProduct (star w) ((fubiniStudyMetric ψ θ).mulVec w) =
      ⟪wE, (Matrix.toEuclideanLin (fubiniStudyMetric ψ θ)) wE⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp only [dotProduct, Matrix.mulVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, wE,
      RCLike.inner_apply, conj_trivial, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdot, hq]
  exact sq_nonneg _

/-- Local `U(1)` gauge invariance of the Quantum Geometric Tensor: multiplying a unit family
`ψ_θ` by a differentiable local phase `exp(i α(θ))` leaves `G_{ij}(θ)` unchanged. -/
theorem qgt_phase_invariant [Finite P] [DecidableEq P]
    {ψ : EuclideanSpace ℝ P → H} {α : EuclideanSpace ℝ P → ℝ} {θ : EuclideanSpace ℝ P}
    (hψ_norm : ‖ψ θ‖ = 1) (hψ : DifferentiableAt ℝ ψ θ) (hα : DifferentiableAt ℝ α θ) :
    qgt (fun φ ↦ Complex.exp (Complex.I * (α φ : ℂ)) • ψ φ) θ = qgt ψ θ := by
  have : Fintype P := Fintype.ofFinite P
  let e : EuclideanSpace ℝ P → ℂ := fun φ ↦ Complex.exp (Complex.I * (α φ : ℂ))
  have he_fderiv : HasFDerivAt e
      ((ContinuousLinearMap.mul ℝ ℂ (e θ)).comp
        ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
          (Complex.ofRealCLM.comp (fderiv ℝ α θ)))) θ := by
    have h1 : HasFDerivAt (fun φ ↦ Complex.I * (α φ : ℂ))
        ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
          (Complex.ofRealCLM.comp (fderiv ℝ α θ))) θ :=
      (ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.comp θ
        (Complex.ofRealCLM.hasFDerivAt.comp θ hα.hasFDerivAt)
    have hce : HasFDerivAt Complex.exp (ContinuousLinearMap.mul ℝ ℂ (e θ))
        (Complex.I * (α θ : ℂ)) := by
      have hc := (Complex.hasDerivAt_exp (Complex.I * (α θ : ℂ))).hasFDerivAt.restrictScalars ℝ
      convert hc using 1
      ext z
      simp [e, mul_comm]
    exact hce.comp θ h1
  have he_deriv : ∀ i : P, coordDeriv e i θ =
      (Complex.I * ((coordDeriv α i θ : ℝ) : ℂ)) * e θ := fun i ↦ by
    rw [coordDeriv_eq_fderiv, he_fderiv.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply',
      Complex.ofRealCLM_apply, ← coordDeriv_eq_fderiv]
    ring
  have he_norm : ‖e θ‖ = 1 := by
    simp only [e, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im]
    norm_num
  have hee : (starRingEnd ℂ) (e θ) * e θ = 1 := by
    rw [Complex.conj_mul', he_norm]
    simp
  have hee2 : ((starRingEnd ℂ) (e θ) * e θ) * ((starRingEnd ℂ) (e θ) * e θ) = 1 := by
    rw [hee, one_mul]
  have hprod : ∀ i : P,
      coordDeriv (fun φ ↦ e φ • ψ φ) i θ =
        (Complex.I * ((coordDeriv α i θ : ℝ) : ℂ) * e θ) • ψ θ + e θ • coordDeriv ψ i θ :=
    fun i ↦ by
      have hsm := he_fderiv.fun_smul hψ.hasFDerivAt
      rw [coordDeriv_eq_fderiv, hsm.fderiv]
      have hi := he_deriv i
      rw [coordDeriv_eq_fderiv, he_fderiv.fderiv] at hi
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, hi, coordDeriv_eq_fderiv]
      rw [add_comm]
  change qgt (fun φ ↦ e φ • ψ φ) θ = qgt ψ θ
  ext i j
  rw [qgt_apply, qgt_apply, hprod i, hprod j]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hψ1 : ⟪ψ θ, ψ θ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ_norm]; simp
  rw [hψ1]
  linear_combination
    Complex.I ^ 2 * ((coordDeriv α i θ : ℝ) : ℂ) * ((coordDeriv α j θ : ℝ) : ℂ) * hee2 -
    Complex.I ^ 2 * ((coordDeriv α i θ : ℝ) : ℂ) * ((coordDeriv α j θ : ℝ) : ℂ) * hee +
    Complex.I * ((coordDeriv α j θ : ℝ) : ℂ) * ⟪coordDeriv ψ i θ, ψ θ⟫_ℂ * hee -
    Complex.I * ((coordDeriv α j θ : ℝ) : ℂ) * ⟪coordDeriv ψ i θ, ψ θ⟫_ℂ * hee2 -
    Complex.I * ((coordDeriv α i θ : ℝ) : ℂ) * ⟪ψ θ, coordDeriv ψ j θ⟫_ℂ * hee +
    Complex.I * ((coordDeriv α i θ : ℝ) : ℂ) * ⟪ψ θ, coordDeriv ψ j θ⟫_ℂ * hee2 +
    ⟪coordDeriv ψ i θ, coordDeriv ψ j θ⟫_ℂ * hee -
    ⟪coordDeriv ψ i θ, ψ θ⟫_ℂ * ⟪ψ θ, coordDeriv ψ j θ⟫_ℂ * hee2

/-- Reparametrization / pullback transformation law of the Quantum Geometric Tensor:
under a differentiable map `φ : ℝ^{P'} → ℝ^P` with Jacobian matrix
`J_{k,i} = ∂_i φ_k(θ')`, `G_{ψ ∘ φ}(θ') = Jᵀ G_ψ(φ(θ')) J` (§1, bullet 1). -/
theorem qgt_comp [Fintype P] [DecidableEq P] {P' : Type*} [Finite P'] [DecidableEq P']
    {ψ : EuclideanSpace ℝ P → H} {φ : EuclideanSpace ℝ P' → EuclideanSpace ℝ P}
    {θ' : EuclideanSpace ℝ P'}
    (hψ : DifferentiableAt ℝ ψ (φ θ')) (hφ : DifferentiableAt ℝ φ θ') :
    let J : Matrix P P' ℝ := Matrix.of fun k i ↦ (coordDeriv φ i θ').ofLp k
    qgt (ψ ∘ φ) θ' =
      (J.map Complex.ofReal).transpose * qgt ψ (φ θ') * J.map Complex.ofReal := by
  have : Fintype P' := Fintype.ofFinite P'
  intro J
  have hchain : ∀ i : P',
      coordDeriv (ψ ∘ φ) i θ' = ∑ k : P, (J k i : ℂ) • coordDeriv ψ k (φ θ') := fun i ↦ by
    have hc := (hψ.hasFDerivAt.comp θ' hφ.hasFDerivAt).fderiv
    rw [coordDeriv_eq_fderiv, hc, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_coordDeriv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [J, coordDeriv_eq_fderiv, Complex.coe_smul]
  ext i j
  simp only [qgt_apply, hchain i, hchain j, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Function.comp_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hrhs :
      ∑ l : P, ∑ k : P,
        (J k i : ℂ) * (⟪coordDeriv ψ k (φ θ'), coordDeriv ψ l (φ θ')⟫_ℂ -
          ⟪coordDeriv ψ k (φ θ'), ψ (φ θ')⟫_ℂ * ⟪ψ (φ θ'), coordDeriv ψ l (φ θ')⟫_ℂ) *
          (J l j : ℂ) =
      ∑ k : P, ∑ l : P,
        ((J k i : ℂ) * ((J l j : ℂ) * ⟪coordDeriv ψ k (φ θ'), coordDeriv ψ l (φ θ')⟫_ℂ) -
          (J k i : ℂ) * ⟪coordDeriv ψ k (φ θ'), ψ (φ θ')⟫_ℂ *
            ((J l j : ℂ) * ⟪ψ (φ θ'), coordDeriv ψ l (φ θ')⟫_ℂ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hrhs]
  simp_rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Reparametrization / pullback transformation law of the Fubini-Study metric tensor:
`g_{ψ ∘ φ}(θ') = Jᵀ g_ψ(φ(θ')) J` (§1, bullet 1). -/
theorem fubiniStudyMetric_comp [Fintype P] [DecidableEq P]
    {P' : Type*} [Finite P'] [DecidableEq P']
    {ψ : EuclideanSpace ℝ P → H} {φ : EuclideanSpace ℝ P' → EuclideanSpace ℝ P}
    {θ' : EuclideanSpace ℝ P'}
    (hψ : DifferentiableAt ℝ ψ (φ θ')) (hφ : DifferentiableAt ℝ φ θ') :
    let J : Matrix P P' ℝ := Matrix.of fun k i ↦ (coordDeriv φ i θ').ofLp k
    fubiniStudyMetric (ψ ∘ φ) θ' = J.transpose * fubiniStudyMetric ψ (φ θ') * J := by
  have : Fintype P' := Fintype.ofFinite P'
  intro J
  have hq := qgt_comp hψ hφ
  ext i j
  have hij := congrArg (fun M ↦ (M i j).re) hq
  rw [fubiniStudyMetric_apply, hij]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    fubiniStudyMetric_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [J]

/-! ### Appendix A.1: Quadratic Taylor expansion of fidelity and Fubini-Study distance -/

/-- Explicit elementary bound for the arccos-squared approximation (Appendix A.1, Eq. (33)):
for all `r ∈ [0, 1]`,
`0 ≤ arccos(r)² - (1 - r²) ≤ (π⁴ / 48) (1 - r²)²`. -/
theorem arccos_sq_sub_one_sub_sq_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ Real.arccos r ^ 2 - (1 - r ^ 2) ∧
      Real.arccos r ^ 2 - (1 - r ^ 2) ≤ (Real.pi ^ 4 / 48) * (1 - r ^ 2) ^ 2 := by
  set α := Real.arccos r
  have hα0 : 0 ≤ α := Real.arccos_nonneg r
  have hα_le : α ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hr0
  have hsin : Real.sin α = Real.sqrt (1 - r ^ 2) := Real.sin_arccos r
  have hsin_sq : Real.sin α ^ 2 = 1 - r ^ 2 := by
    rw [hsin, Real.sq_sqrt (by nlinarith)]
  rw [← hsin_sq]
  have hsin_le_α : Real.sin α ≤ α := Real.sin_le hα0
  have hsin_nonneg : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
  constructor
  · nlinarith
  · have hdiff_le : α - Real.sin α ≤ α ^ 3 / 6 := by
      let g : ℝ → ℝ := fun t ↦ t ^ 3 / 6 - (t - Real.sin t)
      have hderiv : ∀ t ≥ 0, 0 ≤ deriv g t := fun t _ ↦ by
        have hd : HasDerivAt g (t ^ 2 / 2 - (1 - Real.cos t)) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (3 * t ^ 2 / 6) t :=
            (hasDerivAt_pow 3 t).div_const 6
          have h2 : HasDerivAt (fun s : ℝ ↦ s - Real.sin s) (1 - Real.cos t) t :=
            (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
          convert h1.sub h2 using 1
          ring
        rw [hd.deriv]
        have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
        linarith
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (by fun_prop) (by fun_prop) (fun t ht ↦ hderiv t (interior_subset ht))
      have hg0 : g 0 = 0 := by simp [g]
      have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hα0 hα0
      rw [hg0] at hle
      dsimp [g] at hle
      linarith
    have hjordan : 2 / Real.pi * α ≤ Real.sin α := Real.mul_le_sin hα0 hα_le
    have hα_bound : α ≤ Real.pi / 2 * Real.sin α := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have := mul_le_mul_of_nonneg_left hjordan (le_of_lt (div_pos hpi two_pos))
      calc
        α = Real.pi / 2 * (2 / Real.pi * α) := by field_simp
        _ ≤ Real.pi / 2 * Real.sin α := this
    have hprod : α ^ 2 - Real.sin α ^ 2 ≤ α ^ 4 / 3 := by
      have hfac : α ^ 2 - Real.sin α ^ 2 = (α - Real.sin α) * (α + Real.sin α) := by ring
      rw [hfac]
      have h1 : α - Real.sin α ≤ α ^ 3 / 6 := hdiff_le
      have h2 : α + Real.sin α ≤ 2 * α := by linarith
      have h4 : 0 ≤ α + Real.sin α := by linarith
      calc
        (α - Real.sin α) * (α + Real.sin α) ≤ (α ^ 3 / 6) * (2 * α) :=
          mul_le_mul h1 h2 h4 (by positivity)
        _ = α ^ 4 / 3 := by ring
    have hpow4 : α ^ 4 ≤ (Real.pi / 2 * Real.sin α) ^ 4 :=
      pow_le_pow_left₀ hα0 hα_bound 4
    calc
      α ^ 2 - Real.sin α ^ 2 ≤ α ^ 4 / 3 := hprod
      _ ≤ (Real.pi / 2 * Real.sin α) ^ 4 / 3 := by linarith
      _ = (Real.pi ^ 4 / 48) * (Real.sin α ^ 2) ^ 2 := by ring

/-- Asymptotic form of Appendix A.1, Eq. (33):
`arccos(r)² - (1 - r²) = O((1 - r²)²)` as `r → 1` within `[0, 1]`. -/
theorem arccos_sq_isBigO :
    (fun r : ℝ ↦ Real.arccos r ^ 2 - (1 - r ^ 2)) =O[𝓝[Set.Icc (0 : ℝ) 1] 1]
      (fun r : ℝ ↦ (1 - r ^ 2) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.pi ^ 4 / 48, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r ⟨hr0, hr1⟩
  have hb := arccos_sq_sub_one_sub_sq_bound hr0 hr1
  rw [Real.norm_of_nonneg hb.1, Real.norm_of_nonneg (sq_nonneg _)]
  exact hb.2

/-- Quadratic Taylor expansion of quantum state fidelity (Appendix A.1, Eq. (32)):
for a `C²` family of unit states `ψ_φ`, as `h → 0`,
`|⟨ψ_θ, ψ_{θ+h}⟩|² = 1 - ∑_{i,j} g_{ij}(θ) h_i h_j + o(‖h‖²)`. -/
theorem fidelity_sq_taylor_expansion [Fintype P] [DecidableEq P]
    {ψ : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θ, ‖ψ φ‖ = 1) (hC2 : ContDiffAt ℝ 2 ψ θ) :
    (fun h : EuclideanSpace ℝ P ↦
      ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ^ 2 -
        (1 - ∑ i : P, ∑ j : P, fubiniStudyMetric ψ θ i j * h.ofLp i * h.ofLp j)) =o[𝓝 0]
      (fun h : EuclideanSpace ℝ P ↦ ‖h‖ ^ 2) := by
  let f : EuclideanSpace ℝ P → ℝ := fun φ ↦ ‖⟪ψ θ, ψ φ⟫_ℂ‖ ^ 2
  have hf_eq : ∀ φ, f φ = (⟪ψ θ, ψ φ⟫_ℂ * ⟪ψ φ, ψ θ⟫_ℂ).re := fun φ ↦ by
    simp only [f, ← inner_conj_symm (ψ φ) (ψ θ), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hf_fn : f = fun φ ↦ (⟪ψ θ, ψ φ⟫_ℂ * ⟪ψ φ, ψ θ⟫_ℂ).re := funext hf_eq
  have hf_C2 : ContDiffAt ℝ 2 f θ := by
    have h1 : ContDiffAt ℝ 2 (fun φ ↦ ⟪ψ θ, ψ φ⟫_ℂ) θ :=
      contDiffAt_complexInner contDiffAt_const hC2
    have h2 : ContDiffAt ℝ 2 (fun φ ↦ ⟪ψ φ, ψ θ⟫_ℂ) θ :=
      contDiffAt_complexInner hC2 contDiffAt_const
    have h3 : ContDiffAt ℝ 2 (fun φ ↦ (⟪ψ θ, ψ φ⟫_ℂ * ⟪ψ φ, ψ θ⟫_ℂ).re) θ :=
      Complex.reCLM.contDiff.contDiffAt.comp θ (h1.mul h2)
    rwa [← hf_fn] at h3
  have hθ_norm : ‖ψ θ‖ = 1 := hnorm.self_of_nhds
  have hfθ : f θ = 1 := by
    simp [f, inner_self_eq_norm_sq_to_K, hθ_norm]
  have hdiff_ψ : DifferentiableAt ℝ ψ θ := hC2.differentiableAt (by norm_num)
  have hgrad_zero : fderiv ℝ f θ = 0 := by
    have h1 : DifferentiableAt ℝ (fun φ ↦ ⟪ψ θ, ψ φ⟫_ℂ) θ :=
      (hasFDerivAt_complexInner (hasFDerivAt_const _ θ) hdiff_ψ.hasFDerivAt).differentiableAt
    have h2 : DifferentiableAt ℝ (fun φ ↦ ⟪ψ φ, ψ θ⟫_ℂ) θ :=
      (hasFDerivAt_complexInner hdiff_ψ.hasFDerivAt (hasFDerivAt_const _ θ)).differentiableAt
    have hprod : HasFDerivAt (fun φ ↦ (⟪ψ θ, ψ φ⟫_ℂ * ⟪ψ φ, ψ θ⟫_ℂ).re)
        (Complex.reCLM.comp
          (⟪ψ θ, ψ θ⟫_ℂ • fderiv ℝ (fun φ ↦ ⟪ψ φ, ψ θ⟫_ℂ) θ +
            ⟪ψ θ, ψ θ⟫_ℂ • fderiv ℝ (fun φ ↦ ⟪ψ θ, ψ φ⟫_ℂ) θ)) θ :=
      Complex.reCLM.hasFDerivAt.comp θ (h1.hasFDerivAt.fun_mul h2.hasFDerivAt)
    ext v
    rw [hf_fn, hprod.fderiv]
    have h1v := fderiv_complexInner_apply (differentiableAt_const (ψ θ)) hdiff_ψ v
    have h2v := fderiv_complexInner_apply hdiff_ψ (differentiableAt_const (ψ θ)) v
    simp only [fderiv_const_apply, zero_apply, inner_zero_left, inner_zero_right, zero_add,
      add_zero] at h1v h2v
    change (⟪ψ θ, ψ θ⟫_ℂ * fderiv ℝ (fun φ ↦ ⟪ψ φ, ψ θ⟫_ℂ) θ v +
      ⟪ψ θ, ψ θ⟫_ℂ * fderiv ℝ (fun φ ↦ ⟪ψ θ, ψ φ⟫_ℂ) θ v).re = 0
    have hψ1 : ⟪ψ θ, ψ θ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hθ_norm]; simp
    rw [h1v, h2v, hψ1, one_mul, one_mul, Complex.add_re,
      ← inner_conj_symm (fderiv ℝ ψ θ v) (ψ θ), Complex.conj_re]
    have hre := re_inner_fderiv_eq_zero hnorm hdiff_ψ v
    linarith
  have hhess : ∀ i j : P,
      fderiv ℝ (fderiv ℝ f) θ (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) = -2 * fubiniStudyMetric ψ θ i j := fun i j ↦ by
    rw [← coordDeriv₂_eq_fderiv_fderiv hf_C2 i j]
    have hev_C2 : ∀ᶠ φ in 𝓝 θ, ContDiffAt ℝ 2 ψ φ := hC2.eventually (by simp)
    have hev_dj : coordDeriv f j =ᶠ[𝓝 θ]
        fun φ ↦ (⟪ψ θ, coordDeriv ψ j φ⟫_ℂ * ⟪ψ φ, ψ θ⟫_ℂ +
          ⟪ψ θ, ψ φ⟫_ℂ * ⟪coordDeriv ψ j φ, ψ θ⟫_ℂ).re := by
      filter_upwards [hev_C2] with φ hφC2
      have hφd : DifferentiableAt ℝ ψ φ := hφC2.differentiableAt (by norm_num)
      have h1 : DifferentiableAt ℝ (fun y ↦ ⟪ψ θ, ψ y⟫_ℂ) φ :=
        (hasFDerivAt_complexInner (hasFDerivAt_const _ φ) hφd.hasFDerivAt).differentiableAt
      have h2 : DifferentiableAt ℝ (fun y ↦ ⟪ψ y, ψ θ⟫_ℂ) φ :=
        (hasFDerivAt_complexInner hφd.hasFDerivAt (hasFDerivAt_const _ φ)).differentiableAt
      have hre : HasFDerivAt (fun y ↦ (⟪ψ θ, ψ y⟫_ℂ * ⟪ψ y, ψ θ⟫_ℂ).re)
          (Complex.reCLM.comp
            (⟪ψ θ, ψ φ⟫_ℂ • fderiv ℝ (fun y ↦ ⟪ψ y, ψ θ⟫_ℂ) φ +
              ⟪ψ φ, ψ θ⟫_ℂ • fderiv ℝ (fun y ↦ ⟪ψ θ, ψ y⟫_ℂ) φ)) φ :=
        Complex.reCLM.hasFDerivAt.comp φ (h1.hasFDerivAt.fun_mul h2.hasFDerivAt)
      rw [coordDeriv_eq_fderiv, hf_fn, hre.fderiv]
      have h1v := fderiv_complexInner_apply (differentiableAt_const (ψ θ)) hφd
        (EuclideanSpace.single j (1 : ℝ))
      have h2v := fderiv_complexInner_apply hφd (differentiableAt_const (ψ θ))
        (EuclideanSpace.single j (1 : ℝ))
      simp only [fderiv_const_apply, zero_apply, inner_zero_left, inner_zero_right, zero_add,
        add_zero] at h1v h2v
      change (⟪ψ θ, ψ φ⟫_ℂ * fderiv ℝ (fun y ↦ ⟪ψ y, ψ θ⟫_ℂ) φ (EuclideanSpace.single j (1 : ℝ)) +
        ⟪ψ φ, ψ θ⟫_ℂ * fderiv ℝ (fun y ↦ ⟪ψ θ, ψ y⟫_ℂ) φ (EuclideanSpace.single j (1 : ℝ))).re = _
      rw [h1v, h2v]
      simp only [coordDeriv_eq_fderiv, mul_comm, add_comm]
    rw [coordDeriv₂_eq_coordDeriv, coordDeriv_eq_fderiv, hev_dj.fderiv_eq]
    have hdiff_dj : DifferentiableAt ℝ (coordDeriv ψ j) θ :=
      differentiableAt_coordDeriv hC2 j
    have hd_a : DifferentiableAt ℝ (fun φ ↦ ⟪ψ θ, coordDeriv ψ j φ⟫_ℂ) θ :=
      (hasFDerivAt_complexInner (hasFDerivAt_const _ θ) hdiff_dj.hasFDerivAt).differentiableAt
    have hd_b : DifferentiableAt ℝ (fun φ ↦ ⟪ψ φ, ψ θ⟫_ℂ) θ :=
      (hasFDerivAt_complexInner hdiff_ψ.hasFDerivAt (hasFDerivAt_const _ θ)).differentiableAt
    have hd_c : DifferentiableAt ℝ (fun φ ↦ ⟪ψ θ, ψ φ⟫_ℂ) θ :=
      (hasFDerivAt_complexInner (hasFDerivAt_const _ θ) hdiff_ψ.hasFDerivAt).differentiableAt
    have hd_d : DifferentiableAt ℝ (fun φ ↦ ⟪coordDeriv ψ j φ, ψ θ⟫_ℂ) θ :=
      (hasFDerivAt_complexInner hdiff_dj.hasFDerivAt (hasFDerivAt_const _ θ)).differentiableAt
    have hsum_d := (hd_a.hasFDerivAt.fun_mul hd_b.hasFDerivAt).fun_add
      (hd_c.hasFDerivAt.fun_mul hd_d.hasFDerivAt)
    have hre_d : HasFDerivAt
        (fun φ ↦ (⟪ψ θ, coordDeriv ψ j φ⟫_ℂ * ⟪ψ φ, ψ θ⟫_ℂ +
          ⟪ψ θ, ψ φ⟫_ℂ * ⟪coordDeriv ψ j φ, ψ θ⟫_ℂ).re)
        (Complex.reCLM.comp _) θ :=
      Complex.reCLM.hasFDerivAt.comp θ hsum_d
    rw [hre_d.fderiv]
    have ha_v := fderiv_complexInner_apply (differentiableAt_const (ψ θ)) hdiff_dj
      (EuclideanSpace.single i (1 : ℝ))
    have hb_v := fderiv_complexInner_apply hdiff_ψ (differentiableAt_const (ψ θ))
      (EuclideanSpace.single i (1 : ℝ))
    have hc_v := fderiv_complexInner_apply (differentiableAt_const (ψ θ)) hdiff_ψ
      (EuclideanSpace.single i (1 : ℝ))
    have hd_v := fderiv_complexInner_apply hdiff_dj (differentiableAt_const (ψ θ))
      (EuclideanSpace.single i (1 : ℝ))
    simp only [fderiv_const_apply, zero_apply, inner_zero_left, inner_zero_right, zero_add,
      add_zero] at ha_v hb_v hc_v hd_v
    change (⟪ψ θ, coordDeriv ψ j θ⟫_ℂ * fderiv ℝ (fun φ ↦ ⟪ψ φ, ψ θ⟫_ℂ) θ
        (EuclideanSpace.single i (1 : ℝ)) +
      ⟪ψ θ, ψ θ⟫_ℂ * fderiv ℝ (fun φ ↦ ⟪ψ θ, coordDeriv ψ j φ⟫_ℂ) θ
        (EuclideanSpace.single i (1 : ℝ)) +
      (⟪ψ θ, ψ θ⟫_ℂ * fderiv ℝ (fun φ ↦ ⟪coordDeriv ψ j φ, ψ θ⟫_ℂ) θ
        (EuclideanSpace.single i (1 : ℝ)) +
      ⟪coordDeriv ψ j θ, ψ θ⟫_ℂ * fderiv ℝ (fun φ ↦ ⟪ψ θ, ψ φ⟫_ℂ) θ
        (EuclideanSpace.single i (1 : ℝ)))).re = -2 * fubiniStudyMetric ψ θ i j
    have hψ1 : ⟪ψ θ, ψ θ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hθ_norm]; simp
    rw [ha_v, hb_v, hc_v, hd_v, hψ1]
    simp only [one_mul, ← coordDeriv_eq_fderiv, ← coordDeriv₂_eq_coordDeriv]
    have hsec := congrArg Complex.re (second_order_norm_identity hnorm hC2 i j)
    simp only [Complex.add_re, Complex.zero_re] at hsec
    have hre_i := re_inner_coordDeriv_eq_zero hnorm hdiff_ψ i
    have hre_j := re_inner_coordDeriv_eq_zero hnorm hdiff_ψ j
    have hconj_i : ⟪coordDeriv ψ i θ, ψ θ⟫_ℂ = (starRingEnd ℂ) ⟪ψ θ, coordDeriv ψ i θ⟫_ℂ :=
      (inner_conj_symm _ _).symm
    have hconj_j : ⟪coordDeriv ψ j θ, ψ θ⟫_ℂ = (starRingEnd ℂ) ⟪ψ θ, coordDeriv ψ j θ⟫_ℂ :=
      (inner_conj_symm _ _).symm
    have hconj_ij : (⟪coordDeriv ψ j θ, coordDeriv ψ i θ⟫_ℂ).re =
        (⟪coordDeriv ψ i θ, coordDeriv ψ j θ⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [fubiniStudyMetric_apply, qgt_apply]
    simp only [Complex.add_re, Complex.sub_re, hconj_i, hconj_j,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, hre_i, hre_j] at hsec ⊢
    linarith [hsec, hconj_ij]
  have hsym_g : ∀ i j : P, fubiniStudyMetric ψ θ j i = fubiniStudyMetric ψ θ i j := fun i j ↦ by
    have hH := congrArg (fun M ↦ M i j) (fubiniStudyMetric_isHermitian ψ θ).eq
    simpa [Matrix.conjTranspose_apply] using hH
  have hquad : ∀ h : EuclideanSpace ℝ P,
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) θ h h =
        -(∑ i : P, ∑ j : P, fubiniStudyMetric ψ θ i j * h.ofLp i * h.ofLp j) := fun h ↦ by
    have hh : h = ∑ i : P, h.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hh]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hhess]
    rw [Finset.mul_sum]
    simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym_g i j]
    ring
  have ht := isLittleO_taylor_two hf_C2
  refine ht.congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [hfθ, hgrad_zero, zero_apply, add_zero, hquad h]
  simp only [f]
  ring

/-- Infinitesimal Fubini-Study squared line element on any complex Hilbert space `H`
(§2.1 Eq. (6), Appendix A.1 Eq. (35)):
`d²(P_{ψ_θ}, P_{ψ_{θ+h}}) = ∑_{i,j} g_{ij}(θ) h_i h_j + o(‖h‖²)` as `h → 0`. -/
theorem fubiniStudyDistVec_sq_taylor_expansion [Fintype P] [DecidableEq P]
    {ψ : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θ, ‖ψ φ‖ = 1) (hC2 : ContDiffAt ℝ 2 ψ θ) :
    (fun h : EuclideanSpace ℝ P ↦
      fubiniStudyDistVec (ψ θ) (ψ (θ + h)) ^ 2 -
        ∑ i : P, ∑ j : P, fubiniStudyMetric ψ θ i j * h.ofLp i * h.ofLp j) =o[𝓝 0]
      (fun h : EuclideanSpace ℝ P ↦ ‖h‖ ^ 2) := by
  let Q : EuclideanSpace ℝ P → ℝ :=
    fun h ↦ ∑ i : P, ∑ j : P, fubiniStudyMetric ψ θ i j * h.ofLp i * h.ofLp j
  have hfid := fidelity_sq_taylor_expansion hnorm hC2
  have h1 : (fun h ↦ (1 - ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ^ 2) - Q h) =o[𝓝 0] (fun h ↦ ‖h‖ ^ 2) := by
    refine (hfid.neg_left).congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    dsimp [Q]
    ring
  have hQ_bigO : Q =O[𝓝 0] (fun h : EuclideanSpace ℝ P ↦ ‖h‖ ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨∑ i : P, ∑ j : P, |fubiniStudyMetric ψ θ i j|, Eventually.of_forall fun h ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    calc
      |Q h| ≤ ∑ i : P, ∑ j : P, |fubiniStudyMetric ψ θ i j * h.ofLp i * h.ofLp j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : P, ∑ j : P, |fubiniStudyMetric ψ θ i j| * ‖h‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hi : |h.ofLp i| ≤ ‖h‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i
        have hj : |h.ofLp j| ≤ ‖h‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h j
        rw [abs_mul, abs_mul, sq]
        calc
          |fubiniStudyMetric ψ θ i j| * |h.ofLp i| * |h.ofLp j|
              ≤ |fubiniStudyMetric ψ θ i j| * ‖h‖ * ‖h‖ := by gcongr
          _ = |fubiniStudyMetric ψ θ i j| * (‖h‖ * ‖h‖) := by ring
      _ = (∑ i : P, ∑ j : P, |fubiniStudyMetric ψ θ i j|) * ‖h‖ ^ 2 := by
        simp_rw [← Finset.sum_mul]
  have hdiff_bigO :
      (fun h ↦ 1 - ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ^ 2) =O[𝓝 0]
        (fun h : EuclideanSpace ℝ P ↦ ‖h‖ ^ 2) :=
    (h1.isBigO.add hQ_bigO).congr' (Eventually.of_forall fun h ↦ by ring) EventuallyEq.rfl
  have hsq_littleO :
      (fun h ↦ (1 - ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ^ 2) ^ 2) =o[𝓝 0]
        (fun h : EuclideanSpace ℝ P ↦ ‖h‖ ^ 2) := by
    have hmul : (fun h ↦ (1 - ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ^ 2) ^ 2) =O[𝓝 0]
        (fun h : EuclideanSpace ℝ P ↦ ‖h‖ ^ 2 * ‖h‖ ^ 2) := by
      simpa [sq] using hdiff_bigO.mul hdiff_bigO
    have hnorm_o : (fun h : EuclideanSpace ℝ P ↦ ‖h‖ ^ 2 * ‖h‖ ^ 2) =o[𝓝 0]
        (fun h : EuclideanSpace ℝ P ↦ ‖h‖ ^ 2) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      rw [Metric.eventually_nhds_iff]
      refine ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, fun h hh ↦ ?_⟩
      rw [dist_zero_right] at hh
      have hsq : ‖h‖ ^ 2 ≤ c := by
        have h1' : ‖h‖ ^ 2 < (Real.sqrt c) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg h]) hh
        rw [Real.sq_sqrt hc.le] at h1'
        exact h1'.le
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg ‖h‖]
    exact hmul.trans_isLittleO hnorm_o
  have hnorm_shift : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ P), ‖ψ (θ + h)‖ = 1 := by
    have hcont : ContinuousAt (fun h : EuclideanSpace ℝ P ↦ θ + h) 0 :=
      continuousAt_const.add continuousAt_id
    have htend : Tendsto (fun h : EuclideanSpace ℝ P ↦ θ + h) (𝓝 0) (𝓝 θ) := by
      simpa using hcont.tendsto
    exact htend.eventually hnorm
  have hθ_norm : ‖ψ θ‖ = 1 := hnorm.self_of_nhds
  have hrem_bigO :
      (fun h ↦ fubiniStudyDistVec (ψ θ) (ψ (θ + h)) ^ 2 - (1 - ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ^ 2)) =O[𝓝 0]
        (fun h ↦ (1 - ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ^ 2) ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.pi ^ 4 / 48, ?_⟩
    filter_upwards [hnorm_shift] with h hh
    have hle : ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ≤ 1 := by
      simpa [hθ_norm, hh] using norm_inner_le_norm (𝕜 := ℂ) (ψ θ) (ψ (θ + h))
    have hb := arccos_sq_sub_one_sub_sq_bound (norm_nonneg _) hle
    rw [fubiniStudyDistVec_eq_arccos, Real.norm_of_nonneg hb.1, Real.norm_of_nonneg (sq_nonneg _)]
    exact hb.2
  have hrem_o :
      (fun h ↦ fubiniStudyDistVec (ψ θ) (ψ (θ + h)) ^ 2 - (1 - ‖⟪ψ θ, ψ (θ + h)⟫_ℂ‖ ^ 2)) =o[𝓝 0]
        (fun h : EuclideanSpace ℝ P ↦ ‖h‖ ^ 2) :=
    hrem_bigO.trans_isLittleO hsq_littleO
  exact (hrem_o.add h1).congr' (Eventually.of_forall fun h ↦ by ring) EventuallyEq.rfl

/-- Infinitesimal Fubini-Study squared line element on `PureState ι` (§2.1 Eq. (6), App. A.1):
`d²(P_{ψ_θ}, P_{ψ_{θ+h}}) = ∑_{i,j} g_{ij}(θ) h_i h_j + o(‖h‖²)` as `h → 0`. -/
theorem fubiniStudyDist_sq_taylor_expansion [Fintype P] [DecidableEq P]
    {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℝ P → EuclideanSpace ℂ ι} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ φ, ‖ψ φ‖ = 1) (hC2 : ContDiffAt ℝ 2 ψ θ) :
    (fun h : EuclideanSpace ℝ P ↦
      fubiniStudyDist (PureState.ofUnit (ψ θ) (hnorm θ))
          (PureState.ofUnit (ψ (θ + h)) (hnorm (θ + h))) ^ 2 -
        ∑ i : P, ∑ j : P, fubiniStudyMetric ψ θ i j * h.ofLp i * h.ofLp j) =o[𝓝 0]
      (fun h : EuclideanSpace ℝ P ↦ ‖h‖ ^ 2) := by
  have h := fubiniStudyDistVec_sq_taylor_expansion (Eventually.of_forall hnorm) hC2
  refine h.congr' (Eventually.of_forall fun v ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [fubiniStudyDist_ofUnit]

/-- The Berry connection `A_i(θ) = i ⟨ψ_θ, ∂_i ψ_θ⟩` is real-valued for a normalized family
(Appendix A.1, Eq. (37)). -/
theorem berryConnection_im_eq_zero [Finite P] [DecidableEq P]
    {ψ : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θ, ‖ψ φ‖ = 1) (hdiff : DifferentiableAt ℝ ψ θ) (i : P) :
    (berryConnection ψ θ i).im = 0 := by
  rw [berryConnection_eq, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  exact re_inner_coordDeriv_eq_zero hnorm hdiff i

/-- Imaginary part of the Quantum Geometric Tensor equals minus one-half the Berry curvature
(Appendix A.1, Eq. (36)):
`Im[G_{ij}(θ)] = -(1/2) (∂_i A_j(θ) - ∂_j A_i(θ))`. -/
theorem im_qgt_eq_neg_half_berryCurvature [Fintype P] [DecidableEq P]
    {ψ : EuclideanSpace ℝ P → H} {θ : EuclideanSpace ℝ P}
    (hnorm : ∀ᶠ φ in 𝓝 θ, ‖ψ φ‖ = 1) (hC2 : ContDiffAt ℝ 2 ψ θ) (i j : P) :
    ((qgt ψ θ i j).im : ℂ) =
      -(1 / 2 : ℂ) * (coordDeriv (fun φ ↦ berryConnection ψ φ j) i θ -
        coordDeriv (fun φ ↦ berryConnection ψ φ i) j θ) := by
  have hdiff_ψ : DifferentiableAt ℝ ψ θ := hC2.differentiableAt (by norm_num)
  have hderiv_A : ∀ k l : P,
      coordDeriv (fun φ ↦ berryConnection ψ φ l) k θ =
        Complex.I * (⟪coordDeriv ψ k θ, coordDeriv ψ l θ⟫_ℂ +
          ⟪ψ θ, coordDeriv₂ ψ k l θ⟫_ℂ) := fun k l ↦ by
    have hdl : DifferentiableAt ℝ (coordDeriv ψ l) θ := differentiableAt_coordDeriv hC2 l
    have hd_in : DifferentiableAt ℝ (fun φ ↦ ⟪ψ φ, coordDeriv ψ l φ⟫_ℂ) θ :=
      (hasFDerivAt_complexInner hdiff_ψ.hasFDerivAt hdl.hasFDerivAt).differentiableAt
    have hmul : HasFDerivAt (fun φ ↦ Complex.I * ⟪ψ φ, coordDeriv ψ l φ⟫_ℂ)
        ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
          (fderiv ℝ (fun φ ↦ ⟪ψ φ, coordDeriv ψ l φ⟫_ℂ) θ)) θ :=
      (ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.comp θ hd_in.hasFDerivAt
    have hfn : (fun φ ↦ berryConnection ψ φ l) =
        (fun φ ↦ Complex.I * ⟪ψ φ, coordDeriv ψ l φ⟫_ℂ) :=
      funext fun φ ↦ berryConnection_eq ψ φ l
    rw [hfn, coordDeriv_eq_fderiv, hmul.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply']
    have hin := coordDeriv_complexInner hdiff_ψ hdl k
    rw [coordDeriv_eq_fderiv] at hin
    rw [hin, coordDeriv₂_eq_coordDeriv]
  rw [hderiv_A i j, hderiv_A j i, coordDeriv₂_comm hC2 i j]
  have him_prod : (⟪coordDeriv ψ i θ, ψ θ⟫_ℂ * ⟪ψ θ, coordDeriv ψ j θ⟫_ℂ).im = 0 := by
    have hre_i := re_inner_coordDeriv_eq_zero hnorm hdiff_ψ i
    have hre_j := re_inner_coordDeriv_eq_zero hnorm hdiff_ψ j
    have hconj_i : (⟪coordDeriv ψ i θ, ψ θ⟫_ℂ).re = 0 := by
      rw [← inner_conj_symm, Complex.conj_re, hre_i]
    rw [Complex.mul_im, hconj_i, hre_j]
    ring
  rw [qgt_apply, Complex.sub_im, him_prod, sub_zero]
  have hconj_re : (⟪coordDeriv ψ j θ, coordDeriv ψ i θ⟫_ℂ).re =
      (⟪coordDeriv ψ i θ, coordDeriv ψ j θ⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have hconj_im : (⟪coordDeriv ψ j θ, coordDeriv ψ i θ⟫_ℂ).im =
      -(⟪coordDeriv ψ i θ, coordDeriv ψ j θ⟫_ℂ).im := by
    rw [← inner_conj_symm, Complex.conj_im]
  apply Complex.ext
  · simp [hconj_re, hconj_im]
    ring
  · simp [hconj_re, hconj_im]

end QuantumGeometricTensor

/-! ### Appendix A.4 & §2.1 Eq. (3), (8): Relationship with Classical Fisher Information -/

private theorem inner_sum_smul_basis {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H) (c d : ι → ℂ) :
    ⟪∑ x : ι, c x • b x, ∑ y : ι, d y • b y⟫_ℂ = ∑ x : ι, (starRingEnd ℂ) (c x) * d x := by
  classical
  rw [sum_inner]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [inner_smul_left, inner_sum, Finset.sum_eq_single x]
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 x]
    simp
  · intro y _ hyx
    rw [inner_smul_right, b.orthonormal.2 hyx.symm, mul_zero]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

section ClassicalFisherBridge

variable {ι P H : Type*} [Fintype ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real-amplitude quantum-sample state `ψ_θ = ∑_x √(p_θ(x)) |x⟩` with respect to an
orthonormal basis `b = {|x⟩}` of `H` (§2.1 Eq. (8), Appendix A.4 Eq. (56)). -/
noncomputable def qsampleState (b : OrthonormalBasis ι ℂ H)
    (p : EuclideanSpace ℝ P → ι → ℝ) (θ : EuclideanSpace ℝ P) : H :=
  ∑ x : ι, (Real.sqrt (p θ x) : ℂ) • b x

/-- Normalization of `qsampleState` for probability vectors (§2.1, App. A.4). -/
theorem norm_qsampleState_eq_one (b : OrthonormalBasis ι ℂ H)
    {p : EuclideanSpace ℝ P → ι → ℝ} {θ : EuclideanSpace ℝ P}
    (hp_nonneg : ∀ x, 0 ≤ p θ x) (hp_sum : ∑ x : ι, p θ x = 1) :
    ‖qsampleState b p θ‖ = 1 := by
  have hsq : ‖qsampleState b p θ‖ ^ 2 = 1 := by
    have h1 : ((‖qsampleState b p θ‖ ^ 2 : ℝ) : ℂ) =
        ⟪qsampleState b p θ, qsampleState b p θ⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h2 : ⟪qsampleState b p θ, qsampleState b p θ⟫_ℂ = 1 := by
      simp only [qsampleState]
      rw [inner_sum_smul_basis b]
      have hterm : ∀ x : ι, (starRingEnd ℂ) (Real.sqrt (p θ x) : ℂ) * (Real.sqrt (p θ x) : ℂ) =
          (p θ x : ℂ) := fun x ↦ by
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nonneg x)]
      simp_rw [hterm, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
    have hre := congrArg Complex.re (h1.trans h2)
    simpa only [Complex.ofReal_re, Complex.one_re] using hre
  nlinarith [norm_nonneg (qsampleState b p θ)]

/-- Partial derivative of `qsampleState` (Appendix A.4, Eq. (57)):
`∂_i ψ_θ = (1/2) ∑_x (∂_i p_θ(x) / √(p_θ(x))) |x⟩`. -/
theorem coordDeriv_qsampleState [Finite P] [DecidableEq P] (b : OrthonormalBasis ι ℂ H)
    {p : EuclideanSpace ℝ P → ι → ℝ} {θ : EuclideanSpace ℝ P}
    (hp_pos : ∀ x, 0 < p θ x)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun φ ↦ p φ x) θ) (i : P) :
    coordDeriv (qsampleState b p) i θ =
      (1 / 2 : ℂ) • ∑ x : ι,
        ((coordDeriv (fun φ ↦ p φ x) i θ / Real.sqrt (p θ x) : ℝ) : ℂ) • b x := by
  have : Fintype P := Fintype.ofFinite P
  have hterm : ∀ x : ι,
      HasFDerivAt (fun φ ↦ (Real.sqrt (p φ x) : ℂ) • b x)
        (((Complex.ofRealCLM.smulRight (b x)).comp
          (((1 / (2 * Real.sqrt (p θ x)) : ℝ) • fderiv ℝ (fun φ ↦ p φ x) θ)))) θ := fun x ↦ by
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (p θ x))) (p θ x) :=
      Real.hasDerivAt_sqrt (hp_pos x).ne'
    have hcomp : HasFDerivAt (fun φ ↦ Real.sqrt (p φ x))
        ((1 / (2 * Real.sqrt (p θ x)) : ℝ) • fderiv ℝ (fun φ ↦ p φ x) θ) θ :=
      hsqrt.comp_hasFDerivAt θ (hp_diff x).hasFDerivAt
    exact ((Complex.ofRealCLM.smulRight (b x)).hasFDerivAt).comp θ hcomp
  have hsum : HasFDerivAt (qsampleState b p)
      (∑ x : ι, (Complex.ofRealCLM.smulRight (b x)).comp
        ((1 / (2 * Real.sqrt (p θ x)) : ℝ) • fderiv ℝ (fun φ ↦ p φ x) θ)) θ :=
    HasFDerivAt.fun_sum fun x _ ↦ hterm x
  rw [coordDeriv_eq_fderiv, hsum.fderiv, sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply, smul_eq_mul, smul_smul,
    coordDeriv_eq_fderiv]
  congr 1
  push_cast
  ring

/-- Vanishing of the Berry connection for the real-amplitude quantum-sample state
(Appendix A.4, Eqs. (58)–(62)): `⟨ψ_θ, ∂_i ψ_θ⟩ = 0` and `A_i(θ) = 0`. -/
theorem inner_qsampleState_coordDeriv_eq_zero [Finite P] [DecidableEq P]
    (b : OrthonormalBasis ι ℂ H)
    {p : EuclideanSpace ℝ P → ι → ℝ} {θ : EuclideanSpace ℝ P}
    (hp_pos : ∀ x, 0 < p θ x)
    (hp_sum : ∀ᶠ φ in 𝓝 θ, ∑ x : ι, p φ x = 1)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun φ ↦ p φ x) θ) (i : P) :
    ⟪qsampleState b p θ, coordDeriv (qsampleState b p) i θ⟫_ℂ = 0 := by
  have : Fintype P := Fintype.ofFinite P
  rw [coordDeriv_qsampleState b hp_pos hp_diff i]
  simp only [qsampleState, inner_smul_right]
  rw [inner_sum_smul_basis b]
  have hterm : ∀ x : ι,
      (starRingEnd ℂ) (Real.sqrt (p θ x) : ℂ) *
        ((coordDeriv (fun φ ↦ p φ x) i θ / Real.sqrt (p θ x) : ℝ) : ℂ) =
        ((coordDeriv (fun φ ↦ p φ x) i θ : ℝ) : ℂ) := fun x ↦ by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    have hsq_ne : Real.sqrt (p θ x) ≠ 0 := (Real.sqrt_pos.mpr (hp_pos x)).ne'
    field_simp [hsq_ne]
  simp_rw [hterm, ← Complex.ofReal_sum]
  have hsum_zero : ∑ x : ι, coordDeriv (fun φ ↦ p φ x) i θ = 0 := by
    rw [← coordDeriv_sum Finset.univ i (fun x _ ↦ hp_diff x)]
    have heq : (fun φ ↦ ∑ x : ι, p φ x) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) := hp_sum
    rw [coordDeriv_eq_fderiv, heq.fderiv_eq]
    simp
  rw [hsum_zero, Complex.ofReal_zero, mul_zero]

/-- Vanishing Berry connection for `qsampleState` (Appendix A.4). -/
theorem berryConnection_qsampleState_eq_zero [Finite P] [DecidableEq P]
    (b : OrthonormalBasis ι ℂ H)
    {p : EuclideanSpace ℝ P → ι → ℝ} {θ : EuclideanSpace ℝ P}
    (hp_pos : ∀ x, 0 < p θ x)
    (hp_sum : ∀ᶠ φ in 𝓝 θ, ∑ x : ι, p φ x = 1)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun φ ↦ p φ x) θ) (i : P) :
    berryConnection (qsampleState b p) θ i = 0 := by
  rw [berryConnection_eq, inner_qsampleState_coordDeriv_eq_zero b hp_pos hp_sum hp_diff i,
    mul_zero]

/-- Helper: `∂_i (log p_θ(x)) = ∂_i p_θ(x) / p_θ(x)` when `p_θ(x) > 0`. -/
theorem coordDeriv_log_eq_div {α : Type*} [Finite P] [DecidableEq P]
    {p : EuclideanSpace ℝ P → α → ℝ} {θ : EuclideanSpace ℝ P} {x : α}
    (hx : 0 < p θ x) (hdiff : DifferentiableAt ℝ (fun φ ↦ p φ x) θ) (i : P) :
    coordDeriv (fun φ ↦ Real.log (p φ x)) i θ = coordDeriv (fun φ ↦ p φ x) i θ / p θ x := by
  have : Fintype P := Fintype.ofFinite P
  have hlog : HasDerivAt Real.log (p θ x)⁻¹ (p θ x) := Real.hasDerivAt_log hx.ne'
  have hcomp : HasFDerivAt (fun φ ↦ Real.log (p φ x))
      ((p θ x)⁻¹ • fderiv ℝ (fun φ ↦ p φ x) θ) θ := by
    simpa [Function.comp_def] using hlog.comp_hasFDerivAt θ hdiff.hasFDerivAt
  rw [coordDeriv_eq_fderiv, hcomp.fderiv, smul_apply, smul_eq_mul,
    inv_mul_eq_div, coordDeriv_eq_fderiv]

/-- Main quantum-to-classical reduction (§2.1 Eq. (8), Appendix A.4 Eqs. (63)–(67)):
for `ψ_θ = ∑_x √(p_θ(x)) |x⟩`, `G_{ij}(θ) = (1/4) I_{ij}(θ)`. -/
theorem qgt_qsampleState_eq_quarter_fisherInfo [Finite P] [DecidableEq P]
    (b : OrthonormalBasis ι ℂ H)
    {p : EuclideanSpace ℝ P → ι → ℝ} {θ : EuclideanSpace ℝ P}
    (hp_pos : ∀ x, 0 < p θ x)
    (hp_sum : ∀ᶠ φ in 𝓝 θ, ∑ x : ι, p φ x = 1)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun φ ↦ p φ x) θ) (i j : P) :
    qgt (qsampleState b p) θ i j = ((1 / 4 : ℝ) * fisherInfoMatrix p θ i j : ℂ) := by
  rw [qgt_apply]
  have hberry_j := inner_qsampleState_coordDeriv_eq_zero b hp_pos hp_sum hp_diff j
  rw [hberry_j, mul_zero, sub_zero]
  rw [coordDeriv_qsampleState b hp_pos hp_diff i, coordDeriv_qsampleState b hp_pos hp_diff j]
  rw [inner_smul_left, inner_smul_right, inner_sum_smul_basis b]
  have hterm : ∀ x : ι,
      (starRingEnd ℂ) ((coordDeriv (fun φ ↦ p φ x) i θ / Real.sqrt (p θ x) : ℝ) : ℂ) *
        ((coordDeriv (fun φ ↦ p φ x) j θ / Real.sqrt (p θ x) : ℝ) : ℂ) =
        ((p θ x * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ *
          coordDeriv (fun φ ↦ Real.log (p φ x)) j θ : ℝ) : ℂ) := fun x ↦ by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [coordDeriv_log_eq_div (hp_pos x) (hp_diff x) i,
      coordDeriv_log_eq_div (hp_pos x) (hp_diff x) j]
    have hsq : Real.sqrt (p θ x) * Real.sqrt (p θ x) = p θ x :=
      Real.mul_self_sqrt (hp_pos x).le
    have hp_ne : p θ x ≠ 0 := (hp_pos x).ne'
    calc
      coordDeriv (fun φ ↦ p φ x) i θ / Real.sqrt (p θ x) *
          (coordDeriv (fun φ ↦ p φ x) j θ / Real.sqrt (p θ x))
          = (coordDeriv (fun φ ↦ p φ x) i θ * coordDeriv (fun φ ↦ p φ x) j θ) /
              (Real.sqrt (p θ x) * Real.sqrt (p θ x)) := by ring
      _ = (coordDeriv (fun φ ↦ p φ x) i θ * coordDeriv (fun φ ↦ p φ x) j θ) / p θ x := by
            rw [hsq]
      _ = p θ x * (coordDeriv (fun φ ↦ p φ x) i θ / p θ x) *
            (coordDeriv (fun φ ↦ p φ x) j θ / p θ x) := by field_simp [hp_ne]
  have hsum :
      ∑ x : ι,
        (starRingEnd ℂ) ((coordDeriv (fun φ ↦ p φ x) i θ / Real.sqrt (p θ x) : ℝ) : ℂ) *
          ((coordDeriv (fun φ ↦ p φ x) j θ / Real.sqrt (p θ x) : ℝ) : ℂ) =
        ((fisherInfoMatrix p θ i j : ℝ) : ℂ) := by
    rw [fisherInfoMatrix_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hterm x
  rw [hsum]
  simp only [map_div₀, map_one, map_ofNat]
  push_cast
  ring

/-- The Fubini-Study metric of `qsampleState` equals `(1/4) I(θ)`. -/
theorem fubiniStudyMetric_qsampleState_eq_quarter_fisherInfo [Finite P] [DecidableEq P]
    (b : OrthonormalBasis ι ℂ H)
    {p : EuclideanSpace ℝ P → ι → ℝ} {θ : EuclideanSpace ℝ P}
    (hp_pos : ∀ x, 0 < p θ x)
    (hp_sum : ∀ᶠ φ in 𝓝 θ, ∑ x : ι, p φ x = 1)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun φ ↦ p φ x) θ) :
    fubiniStudyMetric (qsampleState b p) θ = (1 / 4 : ℝ) • fisherInfoMatrix p θ := by
  ext i j
  rw [fubiniStudyMetric_apply, qgt_qsampleState_eq_quarter_fisherInfo b hp_pos hp_sum hp_diff i j]
  simp

/-- The classical Fisher Information Matrix `I(θ)` is symmetric. -/
theorem fisherInfoMatrix_isHermitian [DecidableEq P]
    (p : EuclideanSpace ℝ P → ι → ℝ) (θ : EuclideanSpace ℝ P) :
    (fisherInfoMatrix p θ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, fisherInfoMatrix_apply, star_trivial]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- The classical Fisher Information Matrix `I(θ)` is positive semidefinite for any nonnegative
distribution `p_θ` (§2.1: "a Riemannian metric tensor (with possible degeneracies)"). -/
theorem fisherInfoMatrix_posSemidef [Finite P] [DecidableEq P]
    {p : EuclideanSpace ℝ P → ι → ℝ} {θ : EuclideanSpace ℝ P}
    (hp : ∀ x, 0 ≤ p θ x) :
    (fisherInfoMatrix p θ).PosSemidef := by
  have : Fintype P := Fintype.ofFinite P
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fisherInfoMatrix_isHermitian p θ, fun w ↦ ?_⟩
  have hsum : dotProduct (star w) ((fisherInfoMatrix p θ).mulVec w) =
      ∑ x : ι, p θ x * (∑ i : P, w i * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, fisherInfoMatrix_apply, star_trivial, sq]
    have h2 : ∑ i : P, ∑ j : P, w i *
        ((∑ x : ι, p θ x * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ *
          coordDeriv (fun φ ↦ Real.log (p φ x)) j θ) * w j) =
        ∑ x : ι, ∑ i : P, ∑ j : P,
          p θ x * (w i * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ) *
            (w j * coordDeriv (fun φ ↦ Real.log (p φ x)) j θ) := by
      have ha : ∀ i : P, ∑ j : P, w i *
          ((∑ x : ι, p θ x * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ *
            coordDeriv (fun φ ↦ Real.log (p φ x)) j θ) * w j) =
          ∑ x : ι, ∑ j : P,
            p θ x * (w i * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ) *
              (w j * coordDeriv (fun φ ↦ Real.log (p φ x)) j θ) := fun i ↦ by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [ha]
      exact Finset.sum_comm
    calc
      ∑ i : P, w i * ∑ j : P, (∑ x : ι, p θ x * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ *
          coordDeriv (fun φ ↦ Real.log (p φ x)) j θ) * w j
          = ∑ i : P, ∑ j : P, w i * ((∑ x : ι, p θ x * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ *
              coordDeriv (fun φ ↦ Real.log (p φ x)) j θ) * w j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ x : ι, ∑ i : P, ∑ j : P,
            p θ x * (w i * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ) *
              (w j * coordDeriv (fun φ ↦ Real.log (p φ x)) j θ) := h2
      _ = ∑ x : ι, p θ x * ((∑ i : P, w i * coordDeriv (fun φ ↦ Real.log (p φ x)) i θ) *
            (∑ j : P, w j * coordDeriv (fun φ ↦ Real.log (p φ x)) j θ)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
  rw [hsum]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x) (sq_nonneg _)

/-- Infinitesimal squared Fisher-Rao line element (§2.1, Eq. (3)):
for a `C²` parametric family of strictly positive probability distributions `p_φ`,
`d²(p_θ, p_{θ+h}) = (1/4) ∑_{i,j} I_{ij}(θ) h_i h_j + o(‖h‖²)` as `h → 0`. -/
theorem fisherRaoDist_sq_taylor_expansion [Fintype P] [DecidableEq P]
    {p : EuclideanSpace ℝ P → ProbabilitySimplex ι} {θ : EuclideanSpace ℝ P}
    (hp_pos : ∀ x, 0 < (p θ).val x)
    (hp_C2 : ∀ x, ContDiffAt ℝ 2 (fun φ ↦ (p φ).val x) θ) :
    (fun h : EuclideanSpace ℝ P ↦
      fisherRaoDist (p θ) (p (θ + h)) ^ 2 -
        (1 / 4 : ℝ) * ∑ i : P, ∑ j : P,
          fisherInfoMatrix (fun φ ↦ (p φ).val) θ i j * h.ofLp i * h.ofLp j) =o[𝓝 0]
      (fun h : EuclideanSpace ℝ P ↦ ‖h‖ ^ 2) := by
  classical
  let b := EuclideanSpace.basisFun ι ℂ
  let ψ : EuclideanSpace ℝ P → EuclideanSpace ℂ ι := qsampleState b (fun φ ↦ (p φ).val)
  have hψ_norm : ∀ φ, ‖ψ φ‖ = 1 := fun φ ↦
    norm_qsampleState_eq_one b (p φ).nonneg (p φ).sum_eq_one
  have hψ_C2 : ContDiffAt ℝ 2 ψ θ := by
    refine ContDiffAt.sum fun x _ ↦ ?_
    have hsq : ContDiffAt ℝ 2 (fun φ ↦ Real.sqrt ((p φ).val x)) θ :=
      (Real.contDiffAt_sqrt (hp_pos x).ne').comp θ (hp_C2 x)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp θ hsq).smul contDiffAt_const
  have hfs := fubiniStudyDistVec_sq_taylor_expansion (Eventually.of_forall hψ_norm) hψ_C2
  have hmetric := fubiniStudyMetric_qsampleState_eq_quarter_fisherInfo b hp_pos
    (Eventually.of_forall fun φ ↦ (p φ).sum_eq_one)
    (fun x ↦ (hp_C2 x).differentiableAt (by norm_num))
  have hdist : ∀ φ, fubiniStudyDistVec (ψ θ) (ψ φ) = fisherRaoDist (p θ) (p φ) := fun φ ↦ by
    rw [fubiniStudyDistVec_eq_arccos, fisherRaoDist_eq_arccos]
    simp only [ψ, qsampleState]
    have hinner : ⟪∑ x : ι, (Real.sqrt ((p θ).val x) : ℂ) • b x,
        ∑ y : ι, (Real.sqrt ((p φ).val y) : ℂ) • b y⟫_ℂ =
        ((∑ x : ι, Real.sqrt ((p θ).val x) * Real.sqrt ((p φ).val x) : ℝ) : ℂ) := by
      rw [inner_sum_smul_basis b, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Complex.conj_ofReal, Complex.ofReal_mul]
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (sum_sqrt_mul_sqrt_mem_Icc (p θ) (p φ)).1]
  refine hfs.congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [hdist (θ + h), hmetric]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end ClassicalFisherBridge

/-! ### Concrete Bloch-sphere witness (non-vacuity and genuine complex phase, §2.1) -/

section BlochWitness

/-- The two-parameter Bloch-sphere pure state family
`ψ(θ₀, θ₁) = (cos θ₀, exp(i θ₁) sin θ₀) ∈ ℂ²`, witnessing genuine quantum geometry with
nonzero Berry connection and nonzero `Im[G_{01}]` (§2.1, line 112). -/
noncomputable def blochState (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦
    if b then Complex.exp (Complex.I * (θ.ofLp 1 : ℂ)) * (Real.sin (θ.ofLp 0) : ℂ)
    else (Real.cos (θ.ofLp 0) : ℂ)

/-- `blochState θ` is a unit vector for all `θ ∈ ℝ²`. -/
theorem norm_blochState_eq_one (θ : EuclideanSpace ℝ (Fin 2)) : ‖blochState θ‖ = 1 := by
  have hsq : ‖blochState θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_bool, blochState, ↓reduceIte, Bool.false_eq_true,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hexp : ‖Complex.exp (Complex.I * (θ.ofLp 1 : ℂ))‖ = 1 := by
      simp [Complex.norm_exp]
    rw [hexp, one_mul, sq_abs, add_comm, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (blochState θ)]

/-- `blochState` is `C²`. -/
theorem contDiff_blochState : ContDiff ℝ 2 blochState := by
  have h0 : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ.ofLp 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hfalse : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (Real.cos (θ.ofLp 0) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp h0)
  have htrue : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (θ.ofLp 1 : ℂ)) * (Real.sin (θ.ofLp 0) : ℂ)) := by
    have he : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * (θ.ofLp 1 : ℂ))) :=
      (ContDiff.restrict_scalars (𝕜' := ℂ) ℝ Complex.contDiff_exp).comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h1))
    exact he.mul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp h0))
  have hpi : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      fun b : Bool ↦ if b then Complex.exp (Complex.I * (θ.ofLp 1 : ℂ)) * (Real.sin (θ.ofLp 0) : ℂ)
        else (Real.cos (θ.ofLp 0) : ℂ)) := by
    refine contDiff_pi.mpr fun b ↦ ?_
    cases b
    · exact hfalse
    · exact htrue
  exact (WithLp.linearEquiv 2 ℝ (Bool → ℂ)).toContinuousLinearEquiv.symm.contDiff.comp hpi

private theorem blochState_coordDeriv_apply (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (b : Bool) :
    (coordDeriv blochState i θ).ofLp b =
      deriv (fun t : ℝ ↦ (blochState (θ + t • EuclideanSpace.single i (1 : ℝ))).ofLp b) 0 := by
  have hzero : θ + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = θ := by simp
  have hproj : HasFDerivAt (fun ψ : EuclideanSpace ℂ Bool ↦ ψ.ofLp b)
      ((EuclideanSpace.proj (𝕜 := ℂ) b).restrictScalars ℝ) (blochState θ) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) b).restrictScalars ℝ).hasFDerivAt
  have hf : HasFDerivAt blochState (fderiv ℝ blochState θ) θ :=
    (contDiff_blochState.differentiable (by norm_num) θ).hasFDerivAt
  have hcomp_f : HasFDerivAt (fun φ ↦ (blochState φ).ofLp b)
      (((EuclideanSpace.proj (𝕜 := ℂ) b).restrictScalars ℝ).comp (fderiv ℝ blochState θ)) θ :=
    hproj.comp θ hf
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add θ
  have hcomp := (hzero ▸ hcomp_f).comp_hasDerivAt 0 hline
  have hd : HasDerivAt (fun t : ℝ ↦ (blochState (θ + t • EuclideanSpace.single i (1 : ℝ))).ofLp b)
      ((fderiv ℝ blochState θ (EuclideanSpace.single i (1 : ℝ))).ofLp b) 0 := by
    simpa [Function.comp_def, hzero] using hcomp
  rw [coordDeriv_eq_fderiv, ← hd.deriv]

/-- Partial derivative of `blochState` with respect to `θ₀`. -/
theorem coordDeriv_blochState_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv blochState 0 θ = WithLp.toLp 2 fun b ↦
      if b then Complex.exp (Complex.I * (θ.ofLp 1 : ℂ)) * (Real.cos (θ.ofLp 0) : ℂ)
      else -(Real.sin (θ.ofLp 0) : ℂ) := by
  ext b
  rw [blochState_coordDeriv_apply]
  have h01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by
    simp [EuclideanSpace.single]
  have h00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1 := by
    simp [EuclideanSpace.single]
  cases b
  · simp only [blochState, Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, h00, mul_one, WithLp.ofLp_toLp]
    have hadd : HasDerivAt (fun t : ℝ ↦ θ.ofLp 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (θ.ofLp 0)
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (θ.ofLp 0 + t)) (-Real.sin (θ.ofLp 0)) 0 := by
      have h1 : HasDerivAt Real.cos (-Real.sin (θ.ofLp 0 + 0)) (θ.ofLp 0 + 0) :=
        Real.hasDerivAt_cos _
      have h2 := h1.comp 0 hadd
      rw [add_zero, mul_one] at h2
      exact h2
    have h2 : HasDerivAt (fun t : ℝ ↦ (Real.cos (θ.ofLp 0 + t) : ℂ))
        (-(Real.sin (θ.ofLp 0) : ℂ)) 0 := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hcos
      rw [Complex.ofRealCLM_apply, Complex.ofReal_neg] at h
      exact h
    exact h2.deriv
  · simp only [blochState, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, h01, h00, mul_zero, add_zero, mul_one, WithLp.ofLp_toLp]
    have hadd : HasDerivAt (fun t : ℝ ↦ θ.ofLp 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (θ.ofLp 0)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (θ.ofLp 0 + t)) (Real.cos (θ.ofLp 0)) 0 := by
      have h1 : HasDerivAt Real.sin (Real.cos (θ.ofLp 0 + 0)) (θ.ofLp 0 + 0) :=
        Real.hasDerivAt_sin _
      have h2 := h1.comp 0 hadd
      rw [add_zero, mul_one] at h2
      exact h2
    have h2 : HasDerivAt (fun t : ℝ ↦ (Real.sin (θ.ofLp 0 + t) : ℂ))
        (Real.cos (θ.ofLp 0) : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsin
    exact (h2.const_mul (Complex.exp (Complex.I * (θ.ofLp 1 : ℂ)))).deriv

/-- Partial derivative of `blochState` with respect to `θ₁`. -/
theorem coordDeriv_blochState_one (θ : EuclideanSpace ℝ (Fin 2)) :
    coordDeriv blochState 1 θ = WithLp.toLp 2 fun b ↦
      if b then Complex.I * Complex.exp (Complex.I * (θ.ofLp 1 : ℂ)) * (Real.sin (θ.ofLp 0) : ℂ)
      else 0 := by
  ext b
  rw [blochState_coordDeriv_apply]
  have h10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0 := by
    simp [EuclideanSpace.single]
  have h11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1 := by
    simp [EuclideanSpace.single]
  cases b
  · simp only [blochState, Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, h10, mul_zero, add_zero, WithLp.ofLp_toLp]
    exact deriv_const 0 _
  · simp only [blochState, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, h10, h11, mul_zero, add_zero, mul_one, WithLp.ofLp_toLp]
    have ha : HasDerivAt (fun t : ℝ ↦ θ.ofLp 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (θ.ofLp 1)
    have hc : HasDerivAt (fun t : ℝ ↦ ((θ.ofLp 1 + t : ℝ) : ℂ)) 1 0 := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ha
      rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at h
      exact h
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((θ.ofLp 1 + t : ℝ) : ℂ)) Complex.I 0 := by
      have h := hc.const_mul Complex.I
      rw [mul_one] at h
      exact h
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((θ.ofLp 1 + t : ℝ) : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (θ.ofLp 1 : ℂ))) 0 := by
      have h0 : Complex.I * ((θ.ofLp 1 + (0 : ℝ) : ℝ) : ℂ) = Complex.I * (θ.ofLp 1 : ℂ) := by
        simp
      have hce0 : HasFDerivAt Complex.exp
          (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (Complex.I * (θ.ofLp 1 : ℂ))))
          (Complex.I * (θ.ofLp 1 : ℂ)) := by
        have hc :=
          (Complex.hasDerivAt_exp (Complex.I * (θ.ofLp 1 : ℂ))).hasFDerivAt.restrictScalars ℝ
        convert hc using 1
        ext z
        simp [mul_comm]
      have hce : HasFDerivAt Complex.exp
          (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (Complex.I * (θ.ofLp 1 : ℂ))))
          (Complex.I * ((θ.ofLp 1 + (0 : ℝ) : ℝ) : ℂ)) :=
        h0.symm ▸ hce0
      have hcomp := hce.comp_hasDerivAt 0 h1
      have hmul : (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (Complex.I * (θ.ofLp 1 : ℂ))))
          Complex.I = Complex.I * Complex.exp (Complex.I * (θ.ofLp 1 : ℂ)) := by
        simp [mul_comm]
      rw [hmul] at hcomp
      exact hcomp
    exact (h2.mul_const (Real.sin (θ.ofLp 0) : ℂ)).deriv

/-- Exact QGT off-diagonal entry on the Bloch sphere:
`G_{01}(θ) = i cos(θ₀) sin(θ₀)`. -/
theorem qgt_blochState_zero_one (θ : EuclideanSpace ℝ (Fin 2)) :
    qgt blochState θ 0 1 = Complex.I * ((Real.cos (θ.ofLp 0) * Real.sin (θ.ofLp 0) : ℝ) : ℂ) := by
  rw [qgt_apply, coordDeriv_blochState_zero, coordDeriv_blochState_one]
  have hexp : (starRingEnd ℂ) (Complex.exp (Complex.I * (θ.ofLp 1 : ℂ))) *
      Complex.exp (Complex.I * (θ.ofLp 1 : ℂ)) = 1 := by
    have hnorm : ‖Complex.exp (Complex.I * (θ.ofLp 1 : ℂ))‖ = 1 := by simp [Complex.norm_exp]
    rw [Complex.conj_mul', hnorm]
    simp
  have h1 : ⟪WithLp.toLp 2 (fun b : Bool ↦
        if b then Complex.exp (Complex.I * (θ.ofLp 1 : ℂ)) * (Real.cos (θ.ofLp 0) : ℂ)
        else -(Real.sin (θ.ofLp 0) : ℂ)),
      WithLp.toLp 2 (fun b : Bool ↦
        if b then Complex.I * Complex.exp (Complex.I * (θ.ofLp 1 : ℂ)) * (Real.sin (θ.ofLp 0) : ℂ)
        else 0)⟫_ℂ =
      Complex.I * ((Real.cos (θ.ofLp 0) * Real.sin (θ.ofLp 0) : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fintype.sum_bool, Pi.star_apply, ↓reduceIte,
      Bool.false_eq_true, Complex.star_def, map_mul, Complex.conj_ofReal, zero_mul, add_zero]
    rw [Complex.ofReal_mul]
    linear_combination Complex.I * (Real.cos (θ.ofLp 0) : ℂ) * (Real.sin (θ.ofLp 0) : ℂ) * hexp
  have h2 : ⟪WithLp.toLp 2 (fun b : Bool ↦
        if b then Complex.exp (Complex.I * (θ.ofLp 1 : ℂ)) * (Real.cos (θ.ofLp 0) : ℂ)
        else -(Real.sin (θ.ofLp 0) : ℂ)),
      blochState θ⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [blochState, dotProduct, Fintype.sum_bool, Pi.star_apply, ↓reduceIte,
      Bool.false_eq_true, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
    linear_combination (Real.cos (θ.ofLp 0) : ℂ) * (Real.sin (θ.ofLp 0) : ℂ) * hexp
  rw [h1, h2, zero_mul, sub_zero]

/-- Non-vacuity witness for genuine complex phases (§2.1, line 112): at `θ = (π/4, 0)`, the
Bloch-sphere QGT has strictly positive imaginary part `Im[G_{01}] = 1/2 ≠ 0`, unlike any
real-amplitude classical quantum-sample family. -/
theorem im_qgt_blochState_ne_zero :
    ∃ θ : EuclideanSpace ℝ (Fin 2), (qgt blochState θ 0 1).im ≠ 0 := by
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 4, 0]
  refine ⟨θ, ?_⟩
  rw [qgt_blochState_zero_one]
  simp only [θ, Matrix.cons_val_zero, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) := by positivity
  exact hpos.ne'

end BlochWitness

end Papers.arxiv_1909_02108

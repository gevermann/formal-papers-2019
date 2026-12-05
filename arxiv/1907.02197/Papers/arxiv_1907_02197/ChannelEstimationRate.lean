module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orikumhi Igbafe, Jeongwan Kang, Henk
   Wymeersch, Sunwoo Kim, "Location-aware Beam Alignment for mmWave Communications",
   arXiv:1907.02197 (v1), https://arxiv.org/abs/1907.02197. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1907_02197.FisherInformation
public import Papers.arxiv_1907_02197.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Channel Covariance Propagation and Estimated-Channel Downlink Rate

Formalization of Section IV.C (`(54)`–`(60)`) of Igbafe, Kang, Wymeersch, and Kim,
"Location-aware Beam Alignment for mmWave Communications" (`arXiv:1907.02197v1`).

## Main declarations

- Channel vectorization Jacobian: `channelJacobianCol_phi`, `channelJacobianCol_theta`,
  `channelJacobianCol_alpha`, `channelJacobian`, and exact derivatives
  `hasDerivAt_vec_channelMatrix_phi`, `hasDerivAt_vec_channelMatrix_theta`,
  `hasDerivAt_vec_channelMatrix_alpha`.
- Repaired channel covariance propagation: `channelCovariance` (`T * Σ_θ * Tᴴ`),
  `channelCovariance_isHermitian`, `channelCovariance_posSemidef`, `posSemidef_map_ofReal`, and
  `paperChannelCovariance_not_hermitian_counterexample`.
- Channel error matrix and estimated-channel rate: `channelErrorMat`, `channelGainVec`,
  `estimatedChannelRate`, `estimatedChannelRateOfTrue`, `integral_quadGain_error_eq`,
  `estimatedChannelRate_nonneg`, `estimatedChannelRateOfTrue_eq_estimatedChannelRate`,
  `estimatedChannelRate_zero_cov`, and `estimatedChannelRate_le_downlinkRate`.
- Section IV.A/IV.C literal statement-discrepancy counterexamples: `vec_channelMatrix_unscaled_ne`,
  `paperJacobianCols_erratum_counterexample`, `paperCovarianceSq_rate_discrepancy`.

## Source correspondence & formalization notes

- Section IV.C (`mainSingleColumn.tex:1481-1527`): Jacobian transformation of parameter error
  covariance and estimated-channel downlink rate (with Remark 3 lossless limit at `covH = 0`).
- Eqs. `(38)`, `(39)`, and `(55)` (`1362, 1369, 1490`) omit `√(N_t N_r)` (and `(38)`/`(39)` omit
  `α_m`) and transpose/conjugate `a_r(θ_m)` (`vec_channelMatrix_unscaled_ne`).
- Eq. `(54)` (`1481`) prints `T Σ_θ Tᵀ` instead of `T Σ_θ Tᴴ`, which fails Hermiticity and
  positive semidefiniteness for complex `T` (`paperChannelCovariance_not_hermitian_counterexample`).
- Eqs. `(57)`–`(59)` (`1504-1506`) omit `√(N_t N_r)` from `(2)` and misplace conjugation on `ã_t` /
  `ã_r` (`paperJacobianCols_erratum_counterexample`).
- Eq. `(60)` (`1525-1527`) writes `E ~ CN(0, Σ_H²)` instead of `E ~ CN(0, Σ_H)` (`(35)`,
  `1328-1332`), altering the estimated-channel rate (`paperCovarianceSq_rate_discrepancy`).
-/

public section

namespace Papers.arxiv_1907_02197

open Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

noncomputable section

/-! ### Section 1: Channel Vectorization Jacobian `T = ∂(vec H)/∂θ` -/

/-- Column of the channel vectorization Jacobian corresponding to departure angle `φ m`. -/
def channelJacobianCol_phi (N_t N_r : ℕ) {M : ℕ} (φ θ α : Fin M → ℝ) (m : Fin M) :
    Fin N_t × Fin N_r → ℂ :=
  (-((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) * (α m : ℂ) * Complex.I * Real.pi *
      Real.sin (φ m)) •
    kronSteeringPhiDeriv N_t N_r (φ m) (θ m)

/-- Definitional formula for `channelJacobianCol_phi`. -/
lemma channelJacobianCol_phi_def (N_t N_r : ℕ) {M : ℕ} (φ θ α : Fin M → ℝ) (m : Fin M) :
    channelJacobianCol_phi N_t N_r φ θ α m =
      (-((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) * (α m : ℂ) * Complex.I * Real.pi *
          Real.sin (φ m)) •
        kronSteeringPhiDeriv N_t N_r (φ m) (θ m) := by rfl

/-- Entrywise evaluation of `channelJacobianCol_phi`. -/
@[simp] theorem channelJacobianCol_phi_apply (N_t N_r : ℕ) {M : ℕ} (φ θ α : Fin M → ℝ)
    (m : Fin M) (p : Fin N_t × Fin N_r) :
    channelJacobianCol_phi N_t N_r φ θ α m p =
      (-((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) * (α m : ℂ) * Complex.I * Real.pi *
          Real.sin (φ m)) *
        kronSteeringPhiDeriv N_t N_r (φ m) (θ m) p := by rfl

/-- Column of the channel vectorization Jacobian corresponding to arrival angle `θ m`. -/
def channelJacobianCol_theta (N_t N_r : ℕ) {M : ℕ} (φ θ α : Fin M → ℝ) (m : Fin M) :
    Fin N_t × Fin N_r → ℂ :=
  (((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) * (α m : ℂ) * Complex.I * Real.pi *
      Real.sin (θ m)) •
    kronSteeringThetaDeriv N_t N_r (φ m) (θ m)

/-- Definitional formula for `channelJacobianCol_theta`. -/
lemma channelJacobianCol_theta_def (N_t N_r : ℕ) {M : ℕ} (φ θ α : Fin M → ℝ) (m : Fin M) :
    channelJacobianCol_theta N_t N_r φ θ α m =
      (((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) * (α m : ℂ) * Complex.I * Real.pi *
          Real.sin (θ m)) •
        kronSteeringThetaDeriv N_t N_r (φ m) (θ m) := by rfl

/-- Entrywise evaluation of `channelJacobianCol_theta`. -/
@[simp] theorem channelJacobianCol_theta_apply (N_t N_r : ℕ) {M : ℕ} (φ θ α : Fin M → ℝ)
    (m : Fin M) (p : Fin N_t × Fin N_r) :
    channelJacobianCol_theta N_t N_r φ θ α m p =
      (((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) * (α m : ℂ) * Complex.I * Real.pi *
          Real.sin (θ m)) *
        kronSteeringThetaDeriv N_t N_r (φ m) (θ m) p := by rfl

/-- Column of the channel vectorization Jacobian corresponding to path gain `α m`. -/
def channelJacobianCol_alpha (N_t N_r : ℕ) {M : ℕ} (φ θ : Fin M → ℝ) (m : Fin M) :
    Fin N_t × Fin N_r → ℂ :=
  ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) • kronSteering N_t N_r (φ m) (θ m)

/-- Definitional formula for `channelJacobianCol_alpha`. -/
lemma channelJacobianCol_alpha_def (N_t N_r : ℕ) {M : ℕ} (φ θ : Fin M → ℝ) (m : Fin M) :
    channelJacobianCol_alpha N_t N_r φ θ m =
      ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) • kronSteering N_t N_r (φ m) (θ m) := by rfl

/-- Entrywise evaluation of `channelJacobianCol_alpha`. -/
@[simp] theorem channelJacobianCol_alpha_apply (N_t N_r : ℕ) {M : ℕ} (φ θ : Fin M → ℝ)
    (m : Fin M) (p : Fin N_t × Fin N_r) :
    channelJacobianCol_alpha N_t N_r φ θ m p =
      ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) * kronSteering N_t N_r (φ m) (θ m) p := by rfl

/-- Full channel Jacobian matrix `T = ∂(vec H)/∂θ` with columns indexed by `Fin M × Fin 3`. -/
def channelJacobian (N_t N_r : ℕ) {M : ℕ} (φ θ α : Fin M → ℝ) :
    Matrix (Fin N_t × Fin N_r) (Fin M × Fin 3) ℂ :=
  Matrix.of fun r p ↦
    if p.2 = 0 then channelJacobianCol_phi N_t N_r φ θ α p.1 r
    else if p.2 = 1 then channelJacobianCol_theta N_t N_r φ θ α p.1 r
    else channelJacobianCol_alpha N_t N_r φ θ p.1 r

/-- Definitional formula for `channelJacobian`. -/
lemma channelJacobian_def (N_t N_r : ℕ) {M : ℕ} (φ θ α : Fin M → ℝ) :
    channelJacobian N_t N_r φ θ α = Matrix.of fun r p ↦
      if p.2 = 0 then channelJacobianCol_phi N_t N_r φ θ α p.1 r
      else if p.2 = 1 then channelJacobianCol_theta N_t N_r φ θ α p.1 r
      else channelJacobianCol_alpha N_t N_r φ θ p.1 r := by rfl

/-- Entry evaluation of `channelJacobian` at a departure-angle column `(m, 0)`. -/
@[simp] theorem channelJacobian_zero (N_t N_r : ℕ) {M : ℕ} (φ θ α : Fin M → ℝ)
    (r : Fin N_t × Fin N_r) (m : Fin M) :
    channelJacobian N_t N_r φ θ α r (m, 0) = channelJacobianCol_phi N_t N_r φ θ α m r := by rfl

/-- Entry evaluation of `channelJacobian` at an arrival-angle column `(m, 1)`. -/
@[simp] theorem channelJacobian_one (N_t N_r : ℕ) {M : ℕ} (φ θ α : Fin M → ℝ)
    (r : Fin N_t × Fin N_r) (m : Fin M) :
    channelJacobian N_t N_r φ θ α r (m, 1) = channelJacobianCol_theta N_t N_r φ θ α m r := by
  simp [channelJacobian_def]

/-- Entry evaluation of `channelJacobian` at a path-gain column `(m, 2)`. -/
@[simp] theorem channelJacobian_two (N_t N_r : ℕ) {M : ℕ} (φ θ α : Fin M → ℝ)
    (r : Fin N_t × Fin N_r) (m : Fin M) :
    channelJacobian N_t N_r φ θ α r (m, 2) = channelJacobianCol_alpha N_t N_r φ θ m r := by
  simp [channelJacobian_def]

private lemma hasDerivAt_kronSum_aux {N_t N_r M : ℕ} (c : ℂ) (α : Fin M → ℝ) (m : Fin M)
    {f : Fin M → ℝ → Fin N_t × Fin N_r → ℂ} {f' : Fin N_t × Fin N_r → ℂ} {t₀ : ℝ}
    (hf : HasDerivAt (f m) f' t₀) (hconst : ∀ k ≠ m, ∀ x, f k x = f k t₀) :
    HasDerivAt (fun x ↦ c • ∑ k : Fin M, (α k : ℂ) • f k x)
      ((c * (α m : ℂ)) • f') t₀ := by
  classical
  have hterm : ∀ k : Fin M, HasDerivAt (fun x ↦ (α k : ℂ) • f k x)
      (if k = m then (α m : ℂ) • f' else 0) t₀ := fun k ↦ by
    by_cases hk : k = m
    · subst hk; simp only [↓reduceIte]; exact hf.const_smul (α k : ℂ)
    · simp only [hk, ↓reduceIte]
      exact (hasDerivAt_const t₀ ((α k : ℂ) • f k t₀)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp only; rw [hconst k hk x])
  have hfull := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k).const_smul c
  refine hfull.congr_deriv ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul]

/-- Exact partial derivative of `vec H` with respect to departure angle `φ m`. -/
theorem hasDerivAt_vec_channelMatrix_phi (N_t N_r M : ℕ) (φ θ α : Fin M → ℝ) (m : Fin M) :
    HasDerivAt
      (fun x ↦ Matrix.vec (channelMatrix N_t N_r M (fun k ↦ (α k : ℂ)) θ
        (Function.update φ m x)))
      (channelJacobianCol_phi N_t N_r φ θ α m) (φ m) := by
  have h := hasDerivAt_kronSum_aux ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) α m
    (f := fun k x ↦ kronSteering N_t N_r (Function.update φ m x k) (θ k))
    (by simpa only [Function.update_self] using hasDerivAt_kronSteering_phi N_t N_r (φ m) (θ m))
    (fun k hk x ↦ by simp [Function.update_of_ne hk])
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · rw [vec_channelMatrix_eq_sum_kronSteering]
  · rw [channelJacobianCol_phi_def, smul_smul]; congr 1; ring

/-- Exact partial derivative of `vec H` with respect to arrival angle `θ m`. -/
theorem hasDerivAt_vec_channelMatrix_theta (N_t N_r M : ℕ) (φ θ α : Fin M → ℝ) (m : Fin M) :
    HasDerivAt
      (fun x ↦ Matrix.vec (channelMatrix N_t N_r M (fun k ↦ (α k : ℂ))
        (Function.update θ m x) φ))
      (channelJacobianCol_theta N_t N_r φ θ α m) (θ m) := by
  have h := hasDerivAt_kronSum_aux ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) α m
    (f := fun k x ↦ kronSteering N_t N_r (φ k) (Function.update θ m x k))
    (by simpa only [Function.update_self] using hasDerivAt_kronSteering_theta N_t N_r (φ m) (θ m))
    (fun k hk x ↦ by simp [Function.update_of_ne hk])
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · rw [vec_channelMatrix_eq_sum_kronSteering]
  · rw [channelJacobianCol_theta_def, smul_smul]; congr 1; ring

/-- Exact partial derivative of `vec H` with respect to path gain `α m`. -/
theorem hasDerivAt_vec_channelMatrix_alpha (N_t N_r M : ℕ) (φ θ α : Fin M → ℝ) (m : Fin M) :
    HasDerivAt
      (fun x ↦ Matrix.vec (channelMatrix N_t N_r M
        (fun k ↦ ((Function.update α m x k : ℝ) : ℂ)) θ φ))
      (channelJacobianCol_alpha N_t N_r φ θ m) (α m) := by
  classical
  have hterm : ∀ k : Fin M, HasDerivAt
      (fun x ↦ ((Function.update α m x k : ℝ) : ℂ) • kronSteering N_t N_r (φ k) (θ k))
      (if k = m then kronSteering N_t N_r (φ m) (θ m) else 0) (α m) := fun k ↦ by
    by_cases hk : k = m
    · subst hk; simp only [Function.update_self, ↓reduceIte]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := α k)).smul_const
        (kronSteering N_t N_r (φ k) (θ k))
    · simp only [Function.update_of_ne hk, hk, ↓reduceIte]; exact hasDerivAt_const (α m) _
  have hfull := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k).const_smul
    ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ)
  refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · rw [vec_channelMatrix_eq_sum_kronSteering, Pi.smul_apply]
  · simp [channelJacobianCol_alpha_def]

/-- Relation between `channelJacobianCol_phi` and `obsMeanDerivPhi` under `measurementDesign`. -/
theorem measurementDesign_mulVec_channelJacobianCol_phi {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) (s : ℂ)
    (φ θ α : Fin M → ℝ) (m : Fin M) :
    s • (measurementDesign U V *ᵥ channelJacobianCol_phi N_t N_r φ θ α m) =
      obsMeanDerivPhi U V (s * ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ)) φ θ α m := by
  rw [channelJacobianCol_phi_def, obsMeanDerivPhi_def, Matrix.mulVec_smul, smul_smul]
  congr 1; ring

/-- Relation between `channelJacobianCol_theta` and `obsMeanDerivTheta`. -/
theorem measurementDesign_mulVec_channelJacobianCol_theta {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) (s : ℂ)
    (φ θ α : Fin M → ℝ) (m : Fin M) :
    s • (measurementDesign U V *ᵥ channelJacobianCol_theta N_t N_r φ θ α m) =
      obsMeanDerivTheta U V (s * ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ)) φ θ α m := by
  rw [channelJacobianCol_theta_def, obsMeanDerivTheta_def, Matrix.mulVec_smul, smul_smul]
  congr 1; ring

/-- Relation between `channelJacobianCol_alpha` and `obsMeanDerivAlpha`. -/
theorem measurementDesign_mulVec_channelJacobianCol_alpha {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) (s : ℂ)
    (φ θ : Fin M → ℝ) (m : Fin M) :
    s • (measurementDesign U V *ᵥ channelJacobianCol_alpha N_t N_r φ θ m) =
      obsMeanDerivAlpha U V (s * ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ)) φ θ m := by
  rw [channelJacobianCol_alpha_def, obsMeanDerivAlpha_def, Matrix.mulVec_smul, smul_smul]

/-! ### Section 2: Channel Covariance Propagation `(54)` -/

/-- Repaired channel error covariance propagation `Σ_H = T Σ_θ Tᴴ`. -/
def channelCovariance {N_t N_r : ℕ} {ι : Type*} [Fintype ι]
    (T : Matrix (Fin N_t × Fin N_r) ι ℂ) (covθ : Matrix ι ι ℂ) :
    Matrix (Fin N_t × Fin N_r) (Fin N_t × Fin N_r) ℂ :=
  T * covθ * Tᴴ

/-- Definitional formula for `channelCovariance`. -/
lemma channelCovariance_def {N_t N_r : ℕ} {ι : Type*} [Fintype ι]
    (T : Matrix (Fin N_t × Fin N_r) ι ℂ) (covθ : Matrix ι ι ℂ) :
    channelCovariance T covθ = T * covθ * Tᴴ := by rfl

/-- Entrywise evaluation of `channelCovariance`. -/
@[simp] theorem channelCovariance_apply {N_t N_r : ℕ} {ι : Type*} [Fintype ι]
    (T : Matrix (Fin N_t × Fin N_r) ι ℂ) (covθ : Matrix ι ι ℂ) (i j : Fin N_t × Fin N_r) :
    channelCovariance T covθ i j = (T * covθ * Tᴴ) i j := by rfl

/-- `channelCovariance T covθ` is Hermitian whenever `covθ` is Hermitian. -/
theorem channelCovariance_isHermitian {N_t N_r : ℕ} {ι : Type*} [Fintype ι]
    (T : Matrix (Fin N_t × Fin N_r) ι ℂ) {covθ : Matrix ι ι ℂ} (hcov : covθ.IsHermitian) :
    (channelCovariance T covθ).IsHermitian := by
  rw [Matrix.IsHermitian, channelCovariance_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hcov.eq, Matrix.mul_assoc]

/-- `channelCovariance T covθ` is Hermitian positive semidefinite whenever `covθ.PosSemidef`. -/
theorem channelCovariance_posSemidef {N_t N_r : ℕ} {ι : Type*} [Fintype ι]
    (T : Matrix (Fin N_t × Fin N_r) ι ℂ) {covθ : Matrix ι ι ℂ} (hcov : covθ.PosSemidef) :
    (channelCovariance T covθ).PosSemidef :=
  hcov.mul_mul_conjTranspose_same T

/-- Lifting a real positive semidefinite matrix (such as an inverse real FIM) into `ℂ`
preserves positive semidefiniteness. -/
theorem posSemidef_map_ofReal {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    (M.map Complex.ofReal).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun hM.isHermitian.eq i) j)
  · let s : Finset ι := x.support
    let u : ι →₀ ℝ := x.mapRange Complex.re Complex.zero_re
    let v : ι →₀ ℝ := x.mapRange Complex.im Complex.zero_im
    have hus : u.support ⊆ s := Finsupp.support_mapRange
    have hvs : v.support ⊆ s := Finsupp.support_mapRange
    have hquad_u : (u.sum fun i ui ↦ u.sum fun j uj ↦ star ui * M i j * uj) =
        ∑ i ∈ s, ∑ j ∈ s, u i * M i j * u j := by
      rw [Finsupp.sum_of_support_subset _ hus _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_of_support_subset _ hus _ (fun _ _ ↦ by simp)]
      simp only [star_trivial]
    have hquad_v : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * M i j * vj) =
        ∑ i ∈ s, ∑ j ∈ s, v i * M i j * v j := by
      rw [Finsupp.sum_of_support_subset _ hvs _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_of_support_subset _ hvs _ (fun _ _ ↦ by simp)]
      simp only [star_trivial]
    have hquad_x :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (M.map Complex.ofReal) i j * xj) =
          ∑ i ∈ s, ∑ j ∈ s, star (x i) * ((M i j : ℝ) : ℂ) * x j := by
      simp [Finsupp.sum, s, Matrix.map_apply]
    have hsplit :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (M.map Complex.ofReal) i j * xj) =
          (((u.sum fun i ui ↦ u.sum fun j uj ↦ star ui * M i j * uj) +
            (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * M i j * vj) : ℝ) : ℂ) := by
      rw [hquad_x, hquad_u, hquad_v]
      apply Complex.ext
      · simp only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          ← Finset.sum_add_distrib, u, v, Finsupp.mapRange_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · have him : (∑ i ∈ s, ∑ j ∈ s, star (x i) * ((M i j : ℝ) : ℂ) * x j).im =
            ∑ i ∈ s, ∑ j ∈ s, M i j * (u i * v j - v i * u j) := by
          simp only [Complex.im_sum, Complex.mul_im, Complex.mul_re, Complex.star_def,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
            u, v, Finsupp.mapRange_apply]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hsym : ∑ i ∈ s, ∑ j ∈ s, M i j * (u i * v j) =
            ∑ i ∈ s, ∑ j ∈ s, M i j * (v i * u j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have hji : M j i = M i j := by
            have := congrFun (congrFun hM.isHermitian.eq i) j
            simpa only [Matrix.conjTranspose_apply, star_trivial] using this
          rw [hji]; ring
        rw [him, Complex.ofReal_im]
        simp_rw [mul_sub, Finset.sum_sub_distrib, hsym, sub_self]
    rw [hsplit, Complex.nonneg_iff]
    exact ⟨add_nonneg (hM.2 u) (hM.2 v), rfl⟩

/-- Counterexample showing `T * covθ * Tᵀ` fails Hermiticity and positive semidefiniteness even
for `covθ = 1` and a `1 × 1` complex Jacobian `T`. -/
theorem paperChannelCovariance_not_hermitian_counterexample :
    ∃ (T : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ) (covθ : Matrix (Fin 1) (Fin 1) ℂ),
      covθ.PosDef ∧ ¬ (T * covθ * Tᵀ).IsHermitian ∧ ¬ (T * covθ * Tᵀ).PosSemidef := by
  let T : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ := fun _ _ ↦ 1 + Complex.I
  have hnotH : ¬ (T * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Tᵀ).IsHermitian := by
    intro h
    rw [Matrix.mul_one] at h
    have h00 := congrFun (congrFun h.eq (0, 0)) (0, 0)
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h00
    dsimp only [T] at h00
    have him := congrArg Complex.im h00
    norm_num [Complex.star_def] at him
  exact ⟨T, 1, Matrix.PosDef.one, hnotH, fun h ↦ hnotH h.isHermitian⟩

/-! ### Section 3: Channel Error Matrix and Estimated-Channel Downlink Rate `(60)` -/

/-- Inverse of column vectorization `Matrix.vec`, reconstructing an `N_r × N_t` error matrix
from a flattened error vector on `Fin N_t × Fin N_r`. -/
def channelErrorMat {N_t N_r : ℕ} (e : Fin N_t × Fin N_r → ℂ) : Matrix (Fin N_r) (Fin N_t) ℂ :=
  fun i j ↦ e (j, i)

/-- Definitional formula for `channelErrorMat`. -/
lemma channelErrorMat_def {N_t N_r : ℕ} (e : Fin N_t × Fin N_r → ℂ) :
    channelErrorMat e = fun i j ↦ e (j, i) := by rfl

/-- Entrywise evaluation of `channelErrorMat`. -/
@[simp] theorem channelErrorMat_apply {N_t N_r : ℕ} (e : Fin N_t × Fin N_r → ℂ)
    (i : Fin N_r) (j : Fin N_t) : channelErrorMat e i j = e (j, i) := by rfl

/-- Vectorizing `channelErrorMat e` recovers `e`. -/
@[simp] theorem vec_channelErrorMat {N_t N_r : ℕ} (e : Fin N_t × Fin N_r → ℂ) :
    Matrix.vec (channelErrorMat e) = e := by
  funext ⟨j, i⟩; rfl

/-- Reconstructing from `Matrix.vec H` recovers `H`. -/
@[simp] theorem channelErrorMat_vec {N_t N_r : ℕ} (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    channelErrorMat (Matrix.vec H) = H := by
  ext i j; rfl

/-- Linearity of `channelErrorMat` under subtraction. -/
theorem channelErrorMat_sub {N_t N_r : ℕ} (e₁ e₂ : Fin N_t × Fin N_r → ℂ) :
    channelErrorMat (e₁ - e₂) = channelErrorMat e₁ - channelErrorMat e₂ := by
  ext i j; rfl

/-- Vectorized beamforming weight `w(j, i) = v_j* u_i` satisfying `wᴴ e = uᴴ E v`. -/
def channelGainVec {N_t N_r : ℕ} (u : EuclideanSpace ℂ (Fin N_r))
    (v : EuclideanSpace ℂ (Fin N_t)) : Fin N_t × Fin N_r → ℂ :=
  fun p ↦ star (v.ofLp p.1) * u.ofLp p.2

/-- Definitional formula for `channelGainVec`. -/
lemma channelGainVec_def {N_t N_r : ℕ} (u : EuclideanSpace ℂ (Fin N_r))
    (v : EuclideanSpace ℂ (Fin N_t)) :
    channelGainVec u v = fun p ↦ star (v.ofLp p.1) * u.ofLp p.2 := by rfl

/-- Entrywise evaluation of `channelGainVec`. -/
@[simp] theorem channelGainVec_apply {N_t N_r : ℕ} (u : EuclideanSpace ℂ (Fin N_r))
    (v : EuclideanSpace ℂ (Fin N_t)) (p : Fin N_t × Fin N_r) :
    channelGainVec u v p = star (v.ofLp p.1) * u.ofLp p.2 := by rfl

private lemma star_channelGainVec_dotProduct {N_t N_r : ℕ} (u : EuclideanSpace ℂ (Fin N_r))
    (v : EuclideanSpace ℂ (Fin N_t)) (e : Fin N_t × Fin N_r → ℂ) :
    star (channelGainVec u v) ⬝ᵥ e = star u.ofLp ⬝ᵥ (channelErrorMat e *ᵥ v.ofLp) := by
  simp only [dotProduct, Fintype.sum_prod_type, channelGainVec_apply, Pi.star_apply,
    star_mul', star_star, Matrix.mulVec, channelErrorMat_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Estimated-channel downlink achievable rate using centered channel error `E ~ CN(0, covH)`. -/
def estimatedChannelRate {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H_hat : Matrix (Fin N_r) (Fin N_t) ℂ)
    (covH : Matrix (Fin N_t × Fin N_r) (Fin N_t × Fin N_r) ℂ)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) : ℝ :=
  Real.logb 2 (1 + E_s * ‖star u.ofLp ⬝ᵥ (H_hat *ᵥ v.ofLp)‖ ^ 2 /
    (σ_sq + E_s * ∫ e : Fin N_t × Fin N_r → ℂ,
      ‖star u.ofLp ⬝ᵥ (channelErrorMat e *ᵥ v.ofLp)‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 covH))

/-- Definitional formula for `estimatedChannelRate`. -/
lemma estimatedChannelRate_def {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H_hat : Matrix (Fin N_r) (Fin N_t) ℂ)
    (covH : Matrix (Fin N_t × Fin N_r) (Fin N_t × Fin N_r) ℂ)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) :
    estimatedChannelRate E_s σ_sq H_hat covH u v =
      Real.logb 2 (1 + E_s * ‖star u.ofLp ⬝ᵥ (H_hat *ᵥ v.ofLp)‖ ^ 2 /
        (σ_sq + E_s * ∫ e : Fin N_t × Fin N_r → ℂ,
          ‖star u.ofLp ⬝ᵥ (channelErrorMat e *ᵥ v.ofLp)‖ ^ 2
            ∂TauCeti.Probability.properComplexGaussianMeasure 0 covH)) := by rfl

/-- Equivalent estimated-channel rate integrating `|uᴴ (H_hat' - H) v|²` for
`vec H_hat' ~ CN(vec H, covH)`. -/
def estimatedChannelRateOfTrue {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H H_hat : Matrix (Fin N_r) (Fin N_t) ℂ)
    (covH : Matrix (Fin N_t × Fin N_r) (Fin N_t × Fin N_r) ℂ)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) : ℝ :=
  Real.logb 2 (1 + E_s * ‖star u.ofLp ⬝ᵥ (H_hat *ᵥ v.ofLp)‖ ^ 2 /
    (σ_sq + E_s * ∫ h_hat : Fin N_t × Fin N_r → ℂ,
      ‖star u.ofLp ⬝ᵥ ((channelErrorMat h_hat - H) *ᵥ v.ofLp)‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure (Matrix.vec H) covH))

/-- Definitional formula for `estimatedChannelRateOfTrue`. -/
lemma estimatedChannelRateOfTrue_def {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H H_hat : Matrix (Fin N_r) (Fin N_t) ℂ)
    (covH : Matrix (Fin N_t × Fin N_r) (Fin N_t × Fin N_r) ℂ)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) :
    estimatedChannelRateOfTrue E_s σ_sq H H_hat covH u v =
      Real.logb 2 (1 + E_s * ‖star u.ofLp ⬝ᵥ (H_hat *ᵥ v.ofLp)‖ ^ 2 /
        (σ_sq + E_s * ∫ h_hat : Fin N_t × Fin N_r → ℂ,
          ‖star u.ofLp ⬝ᵥ ((channelErrorMat h_hat - H) *ᵥ v.ofLp)‖ ^ 2
            ∂TauCeti.Probability.properComplexGaussianMeasure (Matrix.vec H) covH)) := by rfl

private lemma integral_quadGain_sub_eq {N_t N_r : ℕ} (m : Fin N_t × Fin N_r → ℂ)
    {covH : Matrix (Fin N_t × Fin N_r) (Fin N_t × Fin N_r) ℂ} (hcov : covH.PosSemidef)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) :
    ∫ x : Fin N_t × Fin N_r → ℂ,
        ‖star u.ofLp ⬝ᵥ (channelErrorMat (x - m) *ᵥ v.ofLp)‖ ^ 2
          ∂TauCeti.Probability.properComplexGaussianMeasure m covH =
      (star (channelGainVec u v) ⬝ᵥ (covH *ᵥ channelGainVec u v)).re := by
  let w := channelGainVec u v
  let μ := TauCeti.Probability.properComplexGaussianMeasure m covH
  have hf : ∀ p q : Fin N_t × Fin N_r,
      Integrable (fun x ↦ star (w p) * w q * ((x p - m p) * star (x q - m q))) μ := fun p q ↦
    (TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure m covH p q).const_mul
      _
  have hint_term : ∀ p q : Fin N_t × Fin N_r,
      ∫ x, Complex.reCLM (star (w p) * w q * ((x p - m p) * star (x q - m q))) ∂μ =
        (star (w p) * w q * covH p q).re := fun p q ↦ by
    rw [Complex.reCLM.integral_comp_comm (hf p q), Complex.reCLM_apply, integral_const_mul,
      TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure m hcov p q]
  have hexpand :
      (fun x : Fin N_t × Fin N_r → ℂ ↦
          ‖star u.ofLp ⬝ᵥ (channelErrorMat (x - m) *ᵥ v.ofLp)‖ ^ 2) =
        fun x : Fin N_t × Fin N_r → ℂ ↦ ∑ p : Fin N_t × Fin N_r, ∑ q : Fin N_t × Fin N_r,
          Complex.reCLM (star (w p) * w q * ((x p - m p) * star (x q - m q))) := by
    funext x
    rw [← star_channelGainVec_dotProduct u v (x - m), ← Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
    simp only [Complex.reCLM_apply, dotProduct, Complex.star_def, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum, Complex.re_sum, Pi.star_apply, Pi.sub_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [starRingEnd_self_apply, w]
    congr 1; ring
  have hint_inner : ∀ p : Fin N_t × Fin N_r,
      Integrable (fun x ↦ ∑ q : Fin N_t × Fin N_r,
        Complex.reCLM (star (w p) * w q * ((x p - m p) * star (x q - m q)))) μ := fun p ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun q _ ↦
      Complex.reCLM.integrable_comp (hf p q)
  have houter := MeasureTheory.integral_finsetSum Finset.univ fun p _ ↦ hint_inner p
  have hinner (p : Fin N_t × Fin N_r) :
      (∫ x, ∑ q : Fin N_t × Fin N_r,
          Complex.reCLM (star (w p) * w q * ((x p - m p) * star (x q - m q))) ∂μ) =
        ∑ q : Fin N_t × Fin N_r, (star (w p) * w q * covH p q).re :=
    (MeasureTheory.integral_finsetSum Finset.univ fun q _ ↦
      Complex.reCLM.integrable_comp (hf p q)).trans
      (Finset.sum_congr rfl fun q _ ↦ hint_term p q)
  rw [hexpand, houter, Finset.sum_congr rfl fun p _ ↦ hinner p]
  simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1; ring

/-- Exact closed form for the expected beamforming error variance `𝔼[|uᴴ E v|²]` when
`E ~ CN(0, covH)` and `covH.PosSemidef`. -/
theorem integral_quadGain_error_eq {N_t N_r : ℕ}
    {covH : Matrix (Fin N_t × Fin N_r) (Fin N_t × Fin N_r) ℂ} (hcov : covH.PosSemidef)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) :
    ∫ e : Fin N_t × Fin N_r → ℂ,
        ‖star u.ofLp ⬝ᵥ (channelErrorMat e *ᵥ v.ofLp)‖ ^ 2
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 covH =
      (star (channelGainVec u v) ⬝ᵥ (covH *ᵥ channelGainVec u v)).re := by
  simpa using integral_quadGain_sub_eq 0 hcov u v

/-- The closed-form channel-error variance is always nonnegative when `covH.PosSemidef`. -/
theorem quadGain_error_nonneg {N_t N_r : ℕ}
    {covH : Matrix (Fin N_t × Fin N_r) (Fin N_t × Fin N_r) ℂ} (hcov : covH.PosSemidef)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) :
    0 ≤ (star (channelGainVec u v) ⬝ᵥ (covH *ᵥ channelGainVec u v)).re :=
  (Complex.nonneg_iff.mp (hcov.dotProduct_mulVec_nonneg (channelGainVec u v))).1

/-- Closed-form denominator formula for `estimatedChannelRate` when `covH.PosSemidef`. -/
theorem estimatedChannelRate_closedForm {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H_hat : Matrix (Fin N_r) (Fin N_t) ℂ)
    {covH : Matrix (Fin N_t × Fin N_r) (Fin N_t × Fin N_r) ℂ} (hcov : covH.PosSemidef)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) :
    estimatedChannelRate E_s σ_sq H_hat covH u v =
      Real.logb 2 (1 + E_s * ‖star u.ofLp ⬝ᵥ (H_hat *ᵥ v.ofLp)‖ ^ 2 /
        (σ_sq + E_s * (star (channelGainVec u v) ⬝ᵥ (covH *ᵥ channelGainVec u v)).re)) := by
  rw [estimatedChannelRate_def, integral_quadGain_error_eq hcov]

/-- `estimatedChannelRate` is nonnegative whenever `0 ≤ E_s` and `0 < σ_sq`. -/
theorem estimatedChannelRate_nonneg {N_t N_r : ℕ} {E_s σ_sq : ℝ} (hE : 0 ≤ E_s) (hσ : 0 < σ_sq)
    (H_hat : Matrix (Fin N_r) (Fin N_t) ℂ)
    (covH : Matrix (Fin N_t × Fin N_r) (Fin N_t × Fin N_r) ℂ)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) :
    0 ≤ estimatedChannelRate E_s σ_sq H_hat covH u v := by
  rw [estimatedChannelRate_def]
  apply Real.logb_nonneg (by norm_num)
  have hint : 0 ≤ ∫ e : Fin N_t × Fin N_r → ℂ,
      ‖star u.ofLp ⬝ᵥ (channelErrorMat e *ᵥ v.ofLp)‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 covH :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hden : 0 < σ_sq + E_s * ∫ e : Fin N_t × Fin N_r → ℂ,
      ‖star u.ofLp ⬝ᵥ (channelErrorMat e *ᵥ v.ofLp)‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 covH := by positivity
  have hfrac : 0 ≤ E_s * ‖star u.ofLp ⬝ᵥ (H_hat *ᵥ v.ofLp)‖ ^ 2 /
      (σ_sq + E_s * ∫ e : Fin N_t × Fin N_r → ℂ,
        ‖star u.ofLp ⬝ᵥ (channelErrorMat e *ᵥ v.ofLp)‖ ^ 2
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 covH) :=
    div_nonneg (by positivity) hden.le
  linarith

/-- Equivalence of `estimatedChannelRateOfTrue` and `estimatedChannelRate` for PSD `covH`. -/
theorem estimatedChannelRateOfTrue_eq_estimatedChannelRate {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H H_hat : Matrix (Fin N_r) (Fin N_t) ℂ)
    {covH : Matrix (Fin N_t × Fin N_r) (Fin N_t × Fin N_r) ℂ} (hcov : covH.PosSemidef)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) :
    estimatedChannelRateOfTrue E_s σ_sq H H_hat covH u v =
      estimatedChannelRate E_s σ_sq H_hat covH u v := by
  rw [estimatedChannelRateOfTrue_def, estimatedChannelRate_def]
  have heq :
      (fun h_hat : Fin N_t × Fin N_r → ℂ ↦
          ‖star u.ofLp ⬝ᵥ ((channelErrorMat h_hat - H) *ᵥ v.ofLp)‖ ^ 2) =
        fun h_hat ↦
          ‖star u.ofLp ⬝ᵥ (channelErrorMat (h_hat - Matrix.vec H) *ᵥ v.ofLp)‖ ^ 2 := by
    funext h_hat
    rw [channelErrorMat_sub, channelErrorMat_vec]
  rw [heq, integral_quadGain_sub_eq (Matrix.vec H) hcov u v, integral_quadGain_error_eq hcov u v]

/-- Channel estimation error cannot increase the downlink achievable rate when `H_hat = H`. -/
theorem estimatedChannelRate_le_downlinkRate {N_t N_r : ℕ} {E_s σ_sq : ℝ}
    (hE : 0 ≤ E_s) (hσ : 0 < σ_sq) (H : Matrix (Fin N_r) (Fin N_t) ℂ)
    {covH : Matrix (Fin N_t × Fin N_r) (Fin N_t × Fin N_r) ℂ} (hcov : covH.PosSemidef)
    (u : EuclideanSpace ℂ (Fin N_r)) (v : EuclideanSpace ℂ (Fin N_t)) :
    estimatedChannelRate E_s σ_sq H covH u v ≤ downlinkRate E_s σ_sq H u v := by
  rw [estimatedChannelRate_closedForm E_s σ_sq H hcov u v, downlinkRate_def]
  have hvar : 0 ≤ (star (channelGainVec u v) ⬝ᵥ (covH *ᵥ channelGainVec u v)).re :=
    quadGain_error_nonneg hcov u v
  have hden : σ_sq ≤
      σ_sq + E_s * (star (channelGainVec u v) ⬝ᵥ (covH *ᵥ channelGainVec u v)).re := by
    linarith [mul_nonneg hE hvar]
  have harg1 : 0 < 1 + E_s * ‖star u.ofLp ⬝ᵥ (H *ᵥ v.ofLp)‖ ^ 2 /
      (σ_sq + E_s * (star (channelGainVec u v) ⬝ᵥ (covH *ᵥ channelGainVec u v)).re) := by
    have hpos : 0 < σ_sq +
        E_s * (star (channelGainVec u v) ⬝ᵥ (covH *ᵥ channelGainVec u v)).re := by positivity
    positivity
  have hfrac : E_s * ‖star u.ofLp ⬝ᵥ (H *ᵥ v.ofLp)‖ ^ 2 /
      (σ_sq + E_s * (star (channelGainVec u v) ⬝ᵥ (covH *ᵥ channelGainVec u v)).re) ≤
      E_s * ‖star u.ofLp ⬝ᵥ (H *ᵥ v.ofLp)‖ ^ 2 / σ_sq :=
    div_le_div_of_nonneg_left (by positivity) hσ hden
  exact Real.logb_le_logb_of_le (by norm_num) harg1 (by linarith)

/-- Remark 3 lossless limit: when the channel error covariance vanishes (`covH = 0`),
`estimatedChannelRate` equals the exact `downlinkRate`. -/
theorem estimatedChannelRate_zero_cov {N_t N_r : ℕ} (E_s σ_sq : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (u : EuclideanSpace ℂ (Fin N_r))
    (v : EuclideanSpace ℂ (Fin N_t)) :
    estimatedChannelRate E_s σ_sq H 0 u v = downlinkRate E_s σ_sq H u v := by
  rw [estimatedChannelRate_closedForm E_s σ_sq H Matrix.PosSemidef.zero u v, downlinkRate_def]
  simp

private lemma star_inv_sqrt2 :
    star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]

private lemma exp_neg_I_pi_div_two :
    Complex.exp (-Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ)) = -Complex.I := by
  rw [show -Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  simp

private lemma steeringVec_two_pi_div_three_zero :
    (steeringVec 2 (Real.pi / 3)).ofLp 0 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  simp [steeringVec_apply]

private lemma steeringVec_two_pi_div_three_one :
    (steeringVec 2 (Real.pi / 3)).ofLp 1 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (-Complex.I) := by
  simp only [steeringVec_apply, Nat.cast_ofNat, Fin.val_one, Nat.cast_one, mul_one,
    Real.cos_pi_div_three]
  rw [exp_neg_I_pi_div_two]

private lemma steeringDerivVec_two_pi_div_three_zero :
    steeringDerivVec 2 (Real.pi / 3) 0 = 0 := by
  simp [steeringDerivVec_apply]

private lemma steeringDerivVec_two_pi_div_three_one :
    steeringDerivVec 2 (Real.pi / 3) 1 = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (-Complex.I) := by
  simp only [steeringDerivVec_apply, Nat.cast_ofNat, Fin.val_one, Nat.cast_one, mul_one,
    Real.cos_pi_div_three]
  rw [exp_neg_I_pi_div_two]

/-- Counterexample showing the literal formulas `(38)` (`1362`), `(39)` (`1369`), and `(55)`
(`1490`), which omit `√(N_t N_r)` (and `α_m` in `(38)`/`(39)`) and conjugate `a_r(θ_m)`,
disagree with `vec (channelMatrix ...)` and `measurementDesign *ᵥ vec H` for `N_t = N_r = 2`. -/
theorem vec_channelMatrix_unscaled_ne :
    let φ : Fin 1 → ℝ := ![Real.pi / 3]
    let θ : Fin 1 → ℝ := ![Real.pi / 3]
    let α : Fin 1 → ℂ := ![2]
    let h57_unscaled := ∑ m : Fin 1, α m • kronSteering 2 2 (φ m) (θ m)
    let h57_literal := ∑ m : Fin 1, α m • fun p : Fin 2 × Fin 2 ↦
      star ((steeringVec 2 (φ m)).ofLp p.1) * star ((steeringVec 2 (θ m)).ofLp p.2)
    let h57_scaled_conj := ((Real.sqrt ((2 * 2 : ℕ) : ℝ) : ℝ) : ℂ) • h57_literal
    let m38 := ∑ m : Fin 1,
      measurementDesign (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        fun p : Fin 2 × Fin 2 ↦
          star ((steeringVec 2 (φ m)).ofLp p.1) * star ((steeringVec 2 (θ m)).ofLp p.2)
    let m38_kron := ∑ m : Fin 1,
      measurementDesign (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        kronSteering 2 2 (φ m) (θ m)
    Matrix.vec (channelMatrix 2 2 1 α θ φ) ≠ h57_unscaled ∧
      Matrix.vec (channelMatrix 2 2 1 α θ φ) ≠ h57_literal ∧
      Matrix.vec (channelMatrix 2 2 1 α θ φ) ≠ h57_scaled_conj ∧
      measurementDesign (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          Matrix.vec (channelMatrix 2 2 1 α θ φ) ≠ m38 ∧
      measurementDesign (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          Matrix.vec (channelMatrix 2 2 1 α θ φ) ≠ m38_kron := by
  dsimp only
  have hsqrt4 : ((Real.sqrt ((2 * 2 : ℕ) : ℝ) : ℝ) : ℂ) = 2 := by
    rw [show ((2 * 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hsqrt2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
    norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hmd : measurementDesign (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [measurementDesign_def, Matrix.transpose_one, Matrix.conjTranspose_one,
      Matrix.one_kronecker_one]
  have h00 : Matrix.vec (channelMatrix 2 2 1 ![2] ![Real.pi / 3] ![Real.pi / 3]) (0, 0) = 2 := by
    rw [vec_channelMatrix_eq_sum_kronSteering, Fin.sum_univ_one]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, kronSteering_apply,
      steeringVec_two_pi_div_three_zero, star_inv_sqrt2, hsqrt4]
    rw [hsqrt2]; norm_num
  have h01 : Matrix.vec (channelMatrix 2 2 1 ![2] ![Real.pi / 3] ![Real.pi / 3]) (0, 1) =
      -(2 * Complex.I) := by
    rw [vec_channelMatrix_eq_sum_kronSteering, Fin.sum_univ_one]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, kronSteering_apply,
      steeringVec_two_pi_div_three_zero, steeringVec_two_pi_div_three_one, star_inv_sqrt2, hsqrt4]
    calc
      _ = (2 * 2) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (-Complex.I) := by
            ring
      _ = -(2 * Complex.I) := by rw [hsqrt2]; norm_num
  have hu00 : (∑ m : Fin 1, (![2] m : ℂ) • kronSteering 2 2
      (![Real.pi / 3] m) (![Real.pi / 3] m)) (0, 0) = 1 := by
    simp only [Finset.sum_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, kronSteering_apply, steeringVec_two_pi_div_three_zero, star_inv_sqrt2]
    rw [hsqrt2]; norm_num
  have hl00 : (∑ m : Fin 1, (![2] m : ℂ) • fun p : Fin 2 × Fin 2 ↦
      star ((steeringVec 2 (![Real.pi / 3] m)).ofLp p.1) *
        star ((steeringVec 2 (![Real.pi / 3] m)).ofLp p.2)) (0, 0) = 1 := by
    simp only [Finset.sum_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, steeringVec_two_pi_div_three_zero, star_inv_sqrt2]
    rw [hsqrt2]; norm_num
  have hsc01 : (((Real.sqrt ((2 * 2 : ℕ) : ℝ) : ℝ) : ℂ) • ∑ m : Fin 1, (![2] m : ℂ) •
      fun p : Fin 2 × Fin 2 ↦ star ((steeringVec 2 (![Real.pi / 3] m)).ofLp p.1) *
        star ((steeringVec 2 (![Real.pi / 3] m)).ofLp p.2)) (0, 1) = 2 * Complex.I := by
    rw [Pi.smul_apply, Finset.sum_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_zero, hsqrt4]
    dsimp only
    rw [steeringVec_two_pi_div_three_zero, steeringVec_two_pi_div_three_one, star_mul',
      star_neg, star_inv_sqrt2, show star Complex.I = -Complex.I by simp, neg_neg]
    calc
      _ = (2 * 2) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * Complex.I := by
            ring
      _ = 2 * Complex.I := by rw [hsqrt2]; norm_num
  have hm00 : (∑ m : Fin 1, measurementDesign (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ fun p : Fin 2 × Fin 2 ↦
        star ((steeringVec 2 (![Real.pi / 3] m)).ofLp p.1) *
          star ((steeringVec 2 (![Real.pi / 3] m)).ofLp p.2)) (0, 0) = 1 / 2 := by
    rw [hmd, Fin.sum_univ_one, Matrix.one_mulVec]
    dsimp only
    simp only [Matrix.cons_val_zero, steeringVec_two_pi_div_three_zero, star_inv_sqrt2, hsqrt2]
  have hmk00 : (∑ m : Fin 1, measurementDesign (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        kronSteering 2 2 (![Real.pi / 3] m) (![Real.pi / 3] m)) (0, 0) = 1 / 2 := by
    rw [hmd, Fin.sum_univ_one, Matrix.one_mulVec]
    simp only [Matrix.cons_val_zero, kronSteering_apply, steeringVec_two_pi_div_three_zero,
      star_inv_sqrt2, hsqrt2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro heq; have h := congrFun heq (0, 0); rw [h00, hu00] at h; norm_num at h
  · intro heq; have h := congrFun heq (0, 0); rw [h00, hl00] at h; norm_num at h
  · intro heq; have h := congrFun heq (0, 1); rw [h01, hsc01] at h
    have him := congrArg Complex.im h; norm_num at him
  · intro heq; have h := congrFun heq (0, 0); rw [hm00, hmd, Matrix.one_mulVec, h00] at h
    norm_num at h
  · intro heq; have h := congrFun heq (0, 0); rw [hmk00, hmd, Matrix.one_mulVec, h00] at h
    norm_num at h

/-- Counterexample showing the literal Jacobian columns `(57)`–`(59)` (`1504-1506`), which omit
`√(N_t N_r)` and misplace conjugation on `ã_t` / `ã_r`, disagree with `channelJacobianCol_phi`,
`channelJacobianCol_theta`, and `channelJacobianCol_alpha` at `N_t = N_r = 2`,
`φ = θ = ![π / 3]`, `α = ![1]`. -/
theorem paperJacobianCols_erratum_counterexample :
    let φ : Fin 1 → ℝ := ![Real.pi / 3]
    let θ : Fin 1 → ℝ := ![Real.pi / 3]
    let α : Fin 1 → ℝ := ![1]
    let paperColPhi : Fin 2 × Fin 2 → ℂ := fun p ↦
      (-(α 0 : ℂ) * Complex.I * Real.pi * Real.sin (φ 0)) *
        (steeringDerivVec 2 (φ 0) p.1 * (steeringVec 2 (θ 0)).ofLp p.2)
    let paperColTheta : Fin 2 × Fin 2 → ℂ := fun p ↦
      ((α 0 : ℂ) * Complex.I * Real.pi * Real.sin (θ 0)) *
        (star ((steeringVec 2 (φ 0)).ofLp p.1) * star (steeringDerivVec 2 (θ 0) p.2))
    let paperColAlpha : Fin 2 × Fin 2 → ℂ := kronSteering 2 2 (φ 0) (θ 0)
    paperColPhi ≠ channelJacobianCol_phi 2 2 φ θ α 0 ∧
      paperColTheta ≠ channelJacobianCol_theta 2 2 φ θ α 0 ∧
      paperColAlpha ≠ channelJacobianCol_alpha 2 2 φ θ 0 := by
  dsimp only
  have hsqrt4 : ((Real.sqrt ((2 * 2 : ℕ) : ℝ) : ℝ) : ℂ) = 2 := by
    rw [show ((2 * 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hsqrt2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
    norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsin : (Real.sin (Real.pi / 3) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [Real.sin_pi_div_three]
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h := congrFun heq (1, 0)
    simp only [Matrix.cons_val_zero, Complex.ofReal_one, one_mul, neg_mul,
      steeringDerivVec_two_pi_div_three_one, steeringVec_two_pi_div_three_zero,
      channelJacobianCol_phi_apply, kronSteeringPhiDeriv_apply, hsqrt4, hsin,
      star_mul', star_neg, star_inv_sqrt2, Complex.star_def, Complex.conj_I, neg_neg] at h
    have hl : (-(Complex.I * Real.pi * ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * -Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)))) * 2 =
        -((Real.pi * (Real.sqrt 3 / 2) : ℝ) : ℂ) := by
      calc
        _ = (Complex.I ^ 2) * (Real.pi : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
              ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * 2) := by ring
        _ = -((Real.pi * (Real.sqrt 3 / 2) : ℝ) : ℂ) := by
          rw [Complex.I_sq, hsqrt2]; push_cast; ring
    have hr : (-(2 * 1 * Complex.I * Real.pi * ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)))) * 2 =
        ((2 * (Real.pi * (Real.sqrt 3 / 2)) : ℝ) : ℂ) := by
      calc
        _ = (-2) * (Complex.I ^ 2) * (Real.pi : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
              ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * 2) := by ring
        _ = ((2 * (Real.pi * (Real.sqrt 3 / 2)) : ℝ) : ℂ) := by
          rw [Complex.I_sq, hsqrt2]; push_cast; ring
    have h2 := congrArg (fun z : ℂ ↦ z * 2) h
    rw [hl, hr] at h2
    have hre := congrArg Complex.re h2
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    have hpos : 0 < Real.pi * (Real.sqrt 3 / 2) := by positivity
    linarith
  · intro heq
    have h := congrFun heq (0, 1)
    simp only [Matrix.cons_val_zero, Complex.ofReal_one, one_mul,
      steeringVec_two_pi_div_three_zero, steeringDerivVec_two_pi_div_three_one,
      channelJacobianCol_theta_apply, kronSteeringThetaDeriv_apply, hsqrt4, hsin,
      star_mul', star_neg, star_inv_sqrt2, Complex.star_def, Complex.conj_I, neg_neg] at h
    have hre := congrArg Complex.re (congrArg (fun z : ℂ ↦ z * 2) h)
    have hl : (Complex.I * Real.pi * ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I)) * 2).re =
        -(Real.pi * (Real.sqrt 3 / 2)) := by
      have hid : Complex.I * Real.pi * ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I)) * 2 =
          -((Real.pi * (Real.sqrt 3 / 2) : ℝ) : ℂ) := by
        calc
          _ = (Complex.I ^ 2) * (Real.pi : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
                ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * 2) := by ring
          _ = -((Real.pi * (Real.sqrt 3 / 2) : ℝ) : ℂ) := by
            rw [Complex.I_sq, hsqrt2]; push_cast; ring
      rw [hid, Complex.neg_re, Complex.ofReal_re]
    have hr : (2 * Complex.I * Real.pi * ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * -Complex.I)) * 2).re =
        2 * (Real.pi * (Real.sqrt 3 / 2)) := by
      have hid : 2 * Complex.I * Real.pi * ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * -Complex.I)) * 2 =
          ((2 * (Real.pi * (Real.sqrt 3 / 2)) : ℝ) : ℂ) := by
        calc
          _ = (-2) * (Complex.I ^ 2) * (Real.pi : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
                ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * 2) := by ring
          _ = ((2 * (Real.pi * (Real.sqrt 3 / 2)) : ℝ) : ℂ) := by
            rw [Complex.I_sq, hsqrt2]; push_cast; ring
      rw [hid, Complex.ofReal_re]
    have hpos : 0 < Real.pi * (Real.sqrt 3 / 2) := by positivity
    linarith
  · intro heq
    have h := congrFun heq (0, 0)
    simp only [kronSteering_apply, Matrix.cons_val_zero, steeringVec_two_pi_div_three_zero,
      star_inv_sqrt2, channelJacobianCol_alpha_apply, hsqrt4] at h
    rw [hsqrt2] at h
    norm_num at h

/-- Discrepancy witness showing that `Σ_H ^ 2` printed in `(60)` (`1527`) alters the
estimated-channel downlink rate relative to `Σ_H` from `(35)` (`1332`). -/
theorem paperCovarianceSq_rate_discrepancy :
    let H : Matrix (Fin 1) (Fin 1) ℂ := 1
    let covH : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := (2 : ℂ) • 1
    let u : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
    let v : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
    estimatedChannelRate 1 1 H (covH ^ 2) u v < estimatedChannelRate 1 1 H covH u v := by
  dsimp only
  let H : Matrix (Fin 1) (Fin 1) ℂ := 1
  let covH : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := (2 : ℂ) • 1
  let u : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  let v : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  have hcov1 : covH.PosSemidef := by
    have h := (Matrix.PosDef.one (R := ℂ) (n := Fin 1 × Fin 1)).posSemidef.smul
      (show (0 : ℝ) ≤ 2 by norm_num)
    rwa [show (2 : ℝ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) = covH by
      ext i j; simp [covH, Matrix.smul_apply, Complex.real_smul]] at h
  have hcov2 : (covH ^ 2).PosSemidef := by
    have hsq : covH ^ 2 = (4 : ℝ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) := by
      ext i j
      simp only [covH, sq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_ofNat]
      ring
    rw [hsq]
    exact (Matrix.PosDef.one (R := ℂ) (n := Fin 1 × Fin 1)).posSemidef.smul
      (show (0 : ℝ) ≤ 4 by norm_num)
  rw [estimatedChannelRate_closedForm 1 1 H hcov2 u v,
    estimatedChannelRate_closedForm 1 1 H hcov1 u v]
  have hnum : ‖star u.ofLp ⬝ᵥ (H *ᵥ v.ofLp)‖ ^ 2 = 1 := by
    simp [u, v, H, dotProduct]
  have hq1 : (star (channelGainVec u v) ⬝ᵥ (covH *ᵥ channelGainVec u v)).re = 2 := by
    dsimp [covH]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [u, v, dotProduct]
  have hq2 : (star (channelGainVec u v) ⬝ᵥ ((covH ^ 2) *ᵥ channelGainVec u v)).re = 4 := by
    have hsq : covH ^ 2 = (4 : ℂ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) := by
      simp [covH, sq, smul_smul]; norm_num
    rw [hsq, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [u, v, dotProduct]
  rw [hnum, hq1, hq2]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

end

end Papers.arxiv_1907_02197

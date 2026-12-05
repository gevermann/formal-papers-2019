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

public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import PaperLib.InformationTheory.FisherInformation.Score.ProperComplexGaussian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_1907_02197.KroneckerAndLikelihood

import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Fisher Information Matrix and Cramér–Rao Bound

Formalization of Section IV.B (`(42)`–`(45)`) and Appendix B Hessian derivations of Igbafe,
Kang, Wymeersch, and Kim, "Location-aware Beam Alignment for mmWave Communications"
(`arXiv:1907.02197v1`). Kronecker-trace FIM entry formulas `(48)`–`(53)` and literal-formula
refutations live in `Papers/arxiv_1907_02197/FisherInformationEntries.lean`.

## Main declarations

- Steering and observation mean derivatives: `steeringDerivVec`, `hasDerivAt_steeringVec_apply`,
  `kronSteeringPhiDeriv`, `kronSteeringThetaDeriv`, `obsMean`, `hasDerivAt_obsMean_phi`,
  `hasDerivAt_obsMean_theta`, `hasDerivAt_obsMean_alpha`.
- Log-likelihood derivatives, Hessian expectation, score operator, and multivariate CRB:
  `hasDerivAt_logLikelihood_curve`, `secondDerivLogLikelihood`,
  `fisherEntry_eq_neg_expected_second_deriv`, `appendixB_mixed_deriv_sign_erratum`,
  `obsMeanParam`, `obsMeanParamDeriv`, `complexGaussianScoreOp`,
  `hasLinearScoreOpAt_obsLikelihoodMeasure`, `fisherMatrix_complexGaussianScoreOp`,
  `beamFisherMatrix`, `cramerRao_obsLikelihoodMeasure_of_cov`, `cramerRao_obsLikelihoodMeasure`,
  `cramerRao_obsLikelihoodMeasure_of_eventually_unbiased`,
  `cramerRao_beamFisherMatrix_posDef_witness`.

## Source correspondence & formalization notes

- Section IV.B (`mainSingleColumn.tex:1392-1413`) and Appendix B (`1811-2062`): CRB `(42)`,
  log-likelihood Hessian `(43)`–`(45)` and `(68)`–`(95)`.
- Appendix B `(72)` (`eq:dmdtxprime`, `1844`) and `(79)`–`(80)` (`eq:dmdr`, `eq:dmprimdr`,
  `1903, 1908`) misplace conjugation on `ã_t`/`ã_r`; `(78)` (`eq:dsqfxdtdr`, `1898`) writes `+`
  for `-` before `(∂mᴴ/∂θ_m)(∂m/∂φ_m)` (`appendixB_mixed_deriv_sign_erratum`).
-/

public section

namespace Papers.arxiv_1907_02197

open Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix Topology

noncomputable section

/-! ### Section 1: Steering Derivative Vectors and Exact Derivatives -/

/-- Steering derivative vector `ã(θ)` with `k`-th entry `(√N)⁻¹ k exp (-I π k cos θ)`. -/
def steeringDerivVec (N : ℕ) (θ : ℝ) : Fin N → ℂ := fun k ↦
  ((Real.sqrt N : ℝ)⁻¹ : ℂ) * (k : ℂ) *
    Complex.exp (-Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.cos θ : ℂ))

/-- Definitional formula for `steeringDerivVec`. -/
lemma steeringDerivVec_def (N : ℕ) (θ : ℝ) : steeringDerivVec N θ = fun k : Fin N ↦
    ((Real.sqrt N : ℝ)⁻¹ : ℂ) * (k : ℂ) *
      Complex.exp (-Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.cos θ : ℂ)) := by rfl

/-- Entrywise evaluation of `steeringDerivVec`. -/
@[simp] theorem steeringDerivVec_apply (N : ℕ) (θ : ℝ) (k : Fin N) :
    steeringDerivVec N θ k = ((Real.sqrt N : ℝ)⁻¹ : ℂ) * (k : ℂ) *
      Complex.exp (-Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.cos θ : ℂ)) := by rfl

/-- Exact derivative of the `k`-th entry of `steeringVec N` with respect to `θ`. -/
theorem hasDerivAt_steeringVec_apply (N : ℕ) (θ : ℝ) (k : Fin N) :
    HasDerivAt (fun x ↦ (steeringVec N x).ofLp k)
      (Complex.I * Real.pi * Real.sin θ * steeringDerivVec N θ k) θ := by
  have hcos : HasDerivAt (fun x : ℝ ↦ (Real.cos x : ℂ)) (-(Real.sin θ : ℂ)) θ := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)
  have harg : HasDerivAt (fun x : ℝ ↦ -Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.cos x : ℂ))
      (Complex.I * (Real.pi : ℂ) * (k : ℂ) * (Real.sin θ : ℂ)) θ := by
    convert hcos.const_mul (-Complex.I * (Real.pi : ℂ) * (k : ℂ)) using 1; ring
  have hfull := ((Complex.hasDerivAt_exp _).comp θ harg).const_mul ((Real.sqrt N : ℝ)⁻¹ : ℂ)
  refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [steeringVec_apply]
  · simp only [steeringDerivVec_apply]; ring

/-- Exact derivative of the conjugate `k`-th entry `star ((steeringVec N x).ofLp k)`. -/
theorem hasDerivAt_star_steeringVec_apply (N : ℕ) (θ : ℝ) (k : Fin N) :
    HasDerivAt (fun x ↦ star ((steeringVec N x).ofLp k))
      (-Complex.I * Real.pi * Real.sin θ * star (steeringDerivVec N θ k)) θ := by
  have hc := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_steeringVec_apply N θ k)
  refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [RCLike.star_def]
  · change star (Complex.I * Real.pi * Real.sin θ * steeringDerivVec N θ k) = _
    simp only [map_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]

/-- Kronecker product of two coordinate vectors `u : ι₁ → R` and `v : ι₂ → R` on `ι₁ × ι₂`. -/
def kronVec {ι₁ ι₂ R : Type*} [Mul R] (u : ι₁ → R) (v : ι₂ → R) : ι₁ × ι₂ → R :=
  fun p ↦ u p.1 * v p.2

/-- Definitional formula for `kronVec`. -/
lemma kronVec_def {ι₁ ι₂ R : Type*} [Mul R] (u : ι₁ → R) (v : ι₂ → R) :
    kronVec u v = fun p ↦ u p.1 * v p.2 := by rfl

/-- Entrywise evaluation of `kronVec`. -/
@[simp] theorem kronVec_apply {ι₁ ι₂ R : Type*} [Mul R] (u : ι₁ → R) (v : ι₂ → R)
    (p : ι₁ × ι₂) : kronVec u v p = u p.1 * v p.2 := by rfl

/-- Repaired steering derivative Kronecker vector `ã_t(φ)* ⊗ a_r(θ)` for `∂/∂φ`. -/
def kronSteeringPhiDeriv (N_t N_r : ℕ) (φ θ : ℝ) : Fin N_t × Fin N_r → ℂ :=
  fun p ↦ star (steeringDerivVec N_t φ p.1) * (steeringVec N_r θ).ofLp p.2

/-- Definitional formula for `kronSteeringPhiDeriv`. -/
lemma kronSteeringPhiDeriv_def (N_t N_r : ℕ) (φ θ : ℝ) : kronSteeringPhiDeriv N_t N_r φ θ =
    fun p ↦ star (steeringDerivVec N_t φ p.1) * (steeringVec N_r θ).ofLp p.2 := by rfl

/-- Entrywise evaluation of `kronSteeringPhiDeriv`. -/
@[simp] theorem kronSteeringPhiDeriv_apply (N_t N_r : ℕ) (φ θ : ℝ) (p : Fin N_t × Fin N_r) :
    kronSteeringPhiDeriv N_t N_r φ θ p =
      star (steeringDerivVec N_t φ p.1) * (steeringVec N_r θ).ofLp p.2 := by rfl

/-- Repaired steering derivative Kronecker vector `a_t(φ)* ⊗ ã_r(θ)` for `∂/∂θ`. -/
def kronSteeringThetaDeriv (N_t N_r : ℕ) (φ θ : ℝ) : Fin N_t × Fin N_r → ℂ :=
  fun p ↦ star ((steeringVec N_t φ).ofLp p.1) * steeringDerivVec N_r θ p.2

/-- Definitional formula for `kronSteeringThetaDeriv`. -/
lemma kronSteeringThetaDeriv_def (N_t N_r : ℕ) (φ θ : ℝ) : kronSteeringThetaDeriv N_t N_r φ θ =
    fun p ↦ star ((steeringVec N_t φ).ofLp p.1) * steeringDerivVec N_r θ p.2 := by rfl

/-- Entrywise evaluation of `kronSteeringThetaDeriv`. -/
@[simp] theorem kronSteeringThetaDeriv_apply (N_t N_r : ℕ) (φ θ : ℝ) (p : Fin N_t × Fin N_r) :
    kronSteeringThetaDeriv N_t N_r φ θ p =
      star ((steeringVec N_t φ).ofLp p.1) * steeringDerivVec N_r θ p.2 := by rfl

/-- Exact derivative of `kronSteering N_t N_r · θ` with respect to `φ`. -/
theorem hasDerivAt_kronSteering_phi (N_t N_r : ℕ) (φ θ : ℝ) :
    HasDerivAt (fun x ↦ kronSteering N_t N_r x θ)
      ((-Complex.I * Real.pi * Real.sin φ) • kronSteeringPhiDeriv N_t N_r φ θ) φ := by
  rw [hasDerivAt_pi]; intro p
  have hd :=
    (hasDerivAt_star_steeringVec_apply N_t φ p.1).mul_const ((steeringVec N_r θ).ofLp p.2)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [kronSteering_apply]
  · simp only [Pi.smul_apply, smul_eq_mul, kronSteeringPhiDeriv_apply]; ring

/-- Exact derivative of `kronSteering N_t N_r φ ·` with respect to `θ`. -/
theorem hasDerivAt_kronSteering_theta (N_t N_r : ℕ) (φ θ : ℝ) :
    HasDerivAt (fun x ↦ kronSteering N_t N_r φ x)
      ((Complex.I * Real.pi * Real.sin θ) • kronSteeringThetaDeriv N_t N_r φ θ) θ := by
  rw [hasDerivAt_pi]; intro p
  have hd :=
    (hasDerivAt_steeringVec_apply N_r θ p.2).const_mul (star ((steeringVec N_t φ).ofLp p.1))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [kronSteering_apply]
  · simp only [Pi.smul_apply, smul_eq_mul, kronSteeringThetaDeriv_apply]; ring

/-! ### Section 2: Observation Mean `obsMean` and Partial Derivatives -/

/-- Observation mean `m = scale • ∑_m α_m (A *ᵥ kronSteering N_t N_r (φ m) (θ m))`. -/
def obsMean {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {M : ℕ} (φ θ α : Fin M → ℝ) :
    Fin Q × Fin P → ℂ :=
  scale • ∑ m : Fin M, (α m : ℂ) • (measurementDesign U V *ᵥ kronSteering N_t N_r (φ m) (θ m))

/-- Definitional formula for `obsMean`. -/
lemma obsMean_def {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {M : ℕ} (φ θ α : Fin M → ℝ) :
    obsMean U V scale φ θ α = scale • ∑ m : Fin M,
      (α m : ℂ) • (measurementDesign U V *ᵥ kronSteering N_t N_r (φ m) (θ m)) := by rfl

/-- Entrywise evaluation of `obsMean`. -/
@[simp] theorem obsMean_apply {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {M : ℕ} (φ θ α : Fin M → ℝ)
    (p : Fin Q × Fin P) : obsMean U V scale φ θ α p = scale * ∑ m : Fin M,
      (α m : ℂ) * (measurementDesign U V *ᵥ kronSteering N_t N_r (φ m) (θ m)) p := by
  simp [obsMean_def, Finset.sum_apply]

/-- When `scale = s * √(N_t N_r)`, `obsMean` matches `s • vec (Uᴴ H V)`. -/
theorem obsMean_eq_smul_vec_measurementMatrix {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) (s : ℂ)
    (φ θ α : Fin M → ℝ) :
    obsMean U V (s * ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ)) φ θ α = s • Matrix.vec
      (measurementMatrix U (channelMatrix N_t N_r M (fun m ↦ (α m : ℂ)) θ φ) V) := by
  rw [vec_measurementMatrix_channelMatrix, obsMean_def, smul_smul]

/-- Partial derivative of `obsMean` with respect to departure angle `φ m`. -/
def obsMeanDerivPhi {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {M : ℕ} (φ θ α : Fin M → ℝ) (m : Fin M) :
    Fin Q × Fin P → ℂ :=
  (-scale * (α m : ℂ) * Complex.I * Real.pi * Real.sin (φ m)) •
    (measurementDesign U V *ᵥ kronSteeringPhiDeriv N_t N_r (φ m) (θ m))

/-- Definitional formula for `obsMeanDerivPhi`. -/
lemma obsMeanDerivPhi_def {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {M : ℕ} (φ θ α : Fin M → ℝ) (m : Fin M) :
    obsMeanDerivPhi U V scale φ θ α m =
      (-scale * (α m : ℂ) * Complex.I * Real.pi * Real.sin (φ m)) •
        (measurementDesign U V *ᵥ kronSteeringPhiDeriv N_t N_r (φ m) (θ m)) := by rfl

/-- Entrywise evaluation of `obsMeanDerivPhi`. -/
@[simp] theorem obsMeanDerivPhi_apply {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {M : ℕ} (φ θ α : Fin M → ℝ) (m : Fin M)
    (p : Fin Q × Fin P) : obsMeanDerivPhi U V scale φ θ α m p =
      (-scale * (α m : ℂ) * Complex.I * Real.pi * Real.sin (φ m)) *
        (measurementDesign U V *ᵥ kronSteeringPhiDeriv N_t N_r (φ m) (θ m)) p := by rfl

/-- Partial derivative of `obsMean` with respect to arrival angle `θ m`. -/
def obsMeanDerivTheta {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {M : ℕ} (φ θ α : Fin M → ℝ) (m : Fin M) :
    Fin Q × Fin P → ℂ :=
  (scale * (α m : ℂ) * Complex.I * Real.pi * Real.sin (θ m)) •
    (measurementDesign U V *ᵥ kronSteeringThetaDeriv N_t N_r (φ m) (θ m))

/-- Definitional formula for `obsMeanDerivTheta`. -/
lemma obsMeanDerivTheta_def {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {M : ℕ} (φ θ α : Fin M → ℝ) (m : Fin M) :
    obsMeanDerivTheta U V scale φ θ α m =
      (scale * (α m : ℂ) * Complex.I * Real.pi * Real.sin (θ m)) •
        (measurementDesign U V *ᵥ kronSteeringThetaDeriv N_t N_r (φ m) (θ m)) := by rfl

/-- Entrywise evaluation of `obsMeanDerivTheta`. -/
@[simp] theorem obsMeanDerivTheta_apply {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {M : ℕ} (φ θ α : Fin M → ℝ) (m : Fin M)
    (p : Fin Q × Fin P) : obsMeanDerivTheta U V scale φ θ α m p =
      (scale * (α m : ℂ) * Complex.I * Real.pi * Real.sin (θ m)) *
        (measurementDesign U V *ᵥ kronSteeringThetaDeriv N_t N_r (φ m) (θ m)) p := by rfl

/-- Partial derivative of `obsMean` with respect to path gain `α m`. -/
def obsMeanDerivAlpha {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {M : ℕ} (φ θ : Fin M → ℝ) (m : Fin M) :
    Fin Q × Fin P → ℂ :=
  scale • (measurementDesign U V *ᵥ kronSteering N_t N_r (φ m) (θ m))

/-- Definitional formula for `obsMeanDerivAlpha`. -/
lemma obsMeanDerivAlpha_def {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {M : ℕ} (φ θ : Fin M → ℝ) (m : Fin M) :
    obsMeanDerivAlpha U V scale φ θ m =
      scale • (measurementDesign U V *ᵥ kronSteering N_t N_r (φ m) (θ m)) := by rfl

/-- Entrywise evaluation of `obsMeanDerivAlpha`. -/
@[simp] theorem obsMeanDerivAlpha_apply {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {M : ℕ} (φ θ : Fin M → ℝ) (m : Fin M)
    (p : Fin Q × Fin P) : obsMeanDerivAlpha U V scale φ θ m p =
      scale * (measurementDesign U V *ᵥ kronSteering N_t N_r (φ m) (θ m)) p := by rfl

private lemma hasDerivAt_obsMean_aux {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (α : Fin M → ℝ) (m : Fin M)
    {f : Fin M → ℝ → Fin N_t × Fin N_r → ℂ} {f' : Fin N_t × Fin N_r → ℂ} {t₀ : ℝ}
    (hf : HasDerivAt (f m) f' t₀) (hconst : ∀ k ≠ m, ∀ x, f k x = f k t₀) :
    HasDerivAt (fun x ↦ scale • ∑ k : Fin M, (α k : ℂ) • (measurementDesign U V *ᵥ f k x))
      ((scale * (α m : ℂ)) • (measurementDesign U V *ᵥ f')) t₀ := by
  classical
  let A := (Matrix.mulVecLin (measurementDesign U V)).toContinuousLinearMap.restrictScalars ℝ
  have hterm : ∀ k : Fin M, HasDerivAt
      (fun x ↦ (α k : ℂ) • (measurementDesign U V *ᵥ f k x))
      (if k = m then (α m : ℂ) • (measurementDesign U V *ᵥ f') else 0) t₀ := fun k ↦ by
    by_cases hk : k = m
    · subst hk; simp only [↓reduceIte]
      exact (A.hasFDerivAt.comp_hasDerivAt t₀ hf).const_smul (α k : ℂ)
    · simp only [hk, ↓reduceIte]
      exact (hasDerivAt_const t₀
        ((α k : ℂ) • (measurementDesign U V *ᵥ f k t₀))).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp only; rw [hconst k hk x])
  have hfull := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k).const_smul scale
  refine hfull.congr_deriv ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul]

/-- Exact partial derivative of `obsMean` with respect to `φ m`. -/
theorem hasDerivAt_obsMean_phi {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (φ θ α : Fin M → ℝ) (m : Fin M) :
    HasDerivAt (fun x ↦ obsMean U V scale (Function.update φ m x) θ α)
      (obsMeanDerivPhi U V scale φ θ α m) (φ m) := by
  have h := hasDerivAt_obsMean_aux U V scale α m
    (f := fun k x ↦ kronSteering N_t N_r (Function.update φ m x k) (θ k))
    (by simpa only [Function.update_self] using hasDerivAt_kronSteering_phi N_t N_r (φ m) (θ m))
    (fun k hk x ↦ by simp [Function.update_of_ne hk])
  refine (h.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [obsMean_def])).congr_deriv ?_
  rw [obsMeanDerivPhi_def, Matrix.mulVec_smul, smul_smul]; congr 1; ring

/-- Exact partial derivative of `obsMean` with respect to `θ m`. -/
theorem hasDerivAt_obsMean_theta {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (φ θ α : Fin M → ℝ) (m : Fin M) :
    HasDerivAt (fun x ↦ obsMean U V scale φ (Function.update θ m x) α)
      (obsMeanDerivTheta U V scale φ θ α m) (θ m) := by
  have h := hasDerivAt_obsMean_aux U V scale α m
    (f := fun k x ↦ kronSteering N_t N_r (φ k) (Function.update θ m x k))
    (by simpa only [Function.update_self] using hasDerivAt_kronSteering_theta N_t N_r (φ m) (θ m))
    (fun k hk x ↦ by simp [Function.update_of_ne hk])
  refine (h.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [obsMean_def])).congr_deriv ?_
  rw [obsMeanDerivTheta_def, Matrix.mulVec_smul, smul_smul]; congr 1; ring

/-- Exact partial derivative of `obsMean` with respect to `α m`. -/
theorem hasDerivAt_obsMean_alpha {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (φ θ α : Fin M → ℝ) (m : Fin M) :
    HasDerivAt (fun x ↦ obsMean U V scale φ θ (Function.update α m x))
      (obsMeanDerivAlpha U V scale φ θ m) (α m) := by
  classical
  have hterm : ∀ k : Fin M, HasDerivAt
      (fun x ↦ ((Function.update α m x k : ℝ) : ℂ) •
        (measurementDesign U V *ᵥ kronSteering N_t N_r (φ k) (θ k)))
      (if k = m then (measurementDesign U V *ᵥ kronSteering N_t N_r (φ m) (θ m)) else 0)
      (α m) := fun k ↦ by
    by_cases hk : k = m
    · subst hk; simp only [Function.update_self, ↓reduceIte]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := α k)).smul_const
        (measurementDesign U V *ᵥ kronSteering N_t N_r (φ k) (θ k))
    · simp only [Function.update_of_ne hk, hk, ↓reduceIte]; exact hasDerivAt_const (α m) _
  have hfull := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k).const_smul scale
  refine (hfull.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [obsMean_def])).congr_deriv ?_
  simp [obsMeanDerivAlpha_def]

/-! ### Section 3: Log-Likelihood Derivatives, Hessian, Score Operator, and CRB -/

/-- Hermitian inner-product real-part identity `2 * Re (uᴴ v) = uᴴ v + vᴴ u`. -/
theorem two_re_star_dotProduct_eq_add {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ((2 * (star u ⬝ᵥ v).re : ℝ) : ℂ) = star u ⬝ᵥ v + star v ⬝ᵥ u := by
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.add_re, dotProduct, Complex.re_sum, Pi.star_apply,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [Complex.ofReal_im, Complex.add_im, dotProduct, Complex.im_sum, Pi.star_apply,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      ← Finset.sum_add_distrib]
    exact (Finset.sum_eq_zero fun i _ ↦ by ring).symm

private lemma hasDerivAt_conj_sub {P Q : ℕ} (y : Fin Q × Fin P → ℂ)
    {m : ℝ → Fin Q × Fin P → ℂ} {m' : Fin Q × Fin P → ℂ} {t : ℝ}
    (hm : HasDerivAt m m' t) (p : Fin Q × Fin P) :
    HasDerivAt (fun x ↦ star (y p - m x p)) (star (-m' p)) t := by
  have hsub :=
    ((hasDerivAt_const t (y p)).fun_sub (hasDerivAt_pi.mp hm p)).congr_deriv (zero_sub _)
  refine ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hsub).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [RCLike.star_def])).congr_deriv rfl

/-- First derivative of the complex Gaussian log-likelihood along a mean curve `m`. -/
theorem hasDerivAt_logLikelihood_curve {P Q : ℕ} {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {m : ℝ → Fin Q × Fin P → ℂ} {m' : Fin Q × Fin P → ℂ} {t : ℝ}
    (hm : HasDerivAt m m' t) (y : Fin Q × Fin P → ℂ) :
    HasDerivAt (fun x ↦ logLikelihood P Q σ_sq (m x) y)
      ((2 / σ_sq) * (star (y - m t) ⬝ᵥ m').re) t := by
  have hcoord : ∀ p : Fin Q × Fin P,
      HasDerivAt (fun x ↦ (star (y p - m x p) * (y p - m x p)).re)
        (-2 * (star (y p - m t p) * m' p).re) t := fun p ↦ by
    have hsub :=
      ((hasDerivAt_const t (y p)).fun_sub (hasDerivAt_pi.mp hm p)).congr_deriv (zero_sub _)
    have hre :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_conj_sub y hm p).mul hsub)
    refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    change (star (-m' p) * (y p - m t p) + star (y p - m t p) * (-m' p)).re = _
    simp only [map_neg, neg_mul, mul_neg, Complex.add_re, Complex.neg_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hcoord p
  have hsc := (hasDerivAt_const t (-((P * Q : ℕ) : ℝ) * Real.log (Real.pi * σ_sq))).fun_sub
    (hsum.const_mul (1 / σ_sq))
  refine (hsc.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · rw [logLikelihood_eq hσ]; simp [dotProduct, Complex.re_sum]
  · simp only [zero_sub, dotProduct, Complex.re_sum, Pi.star_apply, Pi.sub_apply,
      ← Finset.mul_sum]; ring

/-- Second partial derivative expression for the isotropic complex Gaussian log-likelihood. -/
def secondDerivLogLikelihood {P Q : ℕ} (σ_sq : ℝ) (m m₁ m₂ m₁₂ y : Fin Q × Fin P → ℂ) : ℝ :=
  -(2 / σ_sq) * (star m₁ ⬝ᵥ m₂).re + (2 / σ_sq) * (star (y - m) ⬝ᵥ m₁₂).re

/-- Definitional formula for `secondDerivLogLikelihood`. -/
lemma secondDerivLogLikelihood_def {P Q : ℕ} (σ_sq : ℝ) (m m₁ m₂ m₁₂ y : Fin Q × Fin P → ℂ) :
    secondDerivLogLikelihood σ_sq m m₁ m₂ m₁₂ y =
      -(2 / σ_sq) * (star m₁ ⬝ᵥ m₂).re + (2 / σ_sq) * (star (y - m) ⬝ᵥ m₁₂).re := by rfl

/-- Exact second derivative of the log-likelihood along a second differentiable direction. -/
theorem hasDerivAt_firstDerivLogLikelihood {P Q : ℕ} (σ_sq : ℝ)
    {m m₁ : ℝ → Fin Q × Fin P → ℂ} {m₂ m₁₂ : Fin Q × Fin P → ℂ} {t₂ : ℝ}
    (hm : HasDerivAt m m₂ t₂) (hm₁ : HasDerivAt m₁ m₁₂ t₂) (y : Fin Q × Fin P → ℂ) :
    HasDerivAt (fun x ↦ (2 / σ_sq) * (star (y - m x) ⬝ᵥ m₁ x).re)
      (secondDerivLogLikelihood σ_sq (m t₂) (m₁ t₂) m₂ m₁₂ y) t₂ := by
  have hcoord : ∀ p : Fin Q × Fin P,
      HasDerivAt (fun x ↦ (star (y p - m x p) * m₁ x p).re)
        (-(star (m₁ t₂ p) * m₂ p).re + (star (y p - m t₂ p) * m₁₂ p).re) t₂ := fun p ↦ by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₂
      ((hasDerivAt_conj_sub y hm p).mul (hasDerivAt_pi.mp hm₁ p))
    refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    change (star (-m₂ p) * m₁ t₂ p + star (y p - m t₂ p) * m₁₂ p).re = _
    simp only [map_neg, neg_mul, Complex.add_re, Complex.neg_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hfull := (HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hcoord p).const_mul (2 / σ_sq)
  refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [dotProduct, Complex.re_sum]
  · simp only [secondDerivLogLikelihood_def, dotProduct, Complex.re_sum, Pi.star_apply,
      Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring

/-- Negative expected second derivative equals `(2 / σ_sq) * Re (m₁ᴴ m₂)`. -/
theorem fisherEntry_eq_neg_expected_second_deriv {P Q : ℕ} (σ_sq : ℝ)
    (m m₁ m₂ m₁₂ : Fin Q × Fin P → ℂ) :
    -∫ y, secondDerivLogLikelihood σ_sq m m₁ m₂ m₁₂ y ∂obsLikelihoodMeasure P Q σ_sq m =
      (2 / σ_sq) * (star m₁ ⬝ᵥ m₂).re := by
  let L : (Fin Q × Fin P → ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (star z ⬝ᵥ m₁₂).re
      map_add' := fun x y ↦ by simp [dotProduct, star_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        have h : ∀ i, (star (r • x i) * m₁₂ i).re = r * (star (x i) * m₁₂ i).re := fun i ↦ by
          rw [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc,
            Complex.re_ofReal_mul]
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Pi.smul_apply, RingHom.id_apply,
          smul_eq_mul]
        rw [Finset.sum_congr rfl fun i _ ↦ h i, ← Finset.mul_sum] }
  have hint_id :
      Integrable (fun y : Fin Q × Fin P → ℂ ↦ y) (obsLikelihoodMeasure P Q σ_sq m) := by
    rw [obsLikelihoodMeasure_def]
    exact (ProbabilityTheory.IsGaussian.memLp_id _ 2 (by simp)).integrable one_le_two
  have hint_sub : Integrable (fun y ↦ y - m) (obsLikelihoodMeasure P Q σ_sq m) :=
    hint_id.sub (integrable_const m)
  have hzero : ∫ y, L (y - m) ∂obsLikelihoodMeasure P Q σ_sq m = 0 := by
    rw [L.integral_comp_comm hint_sub, integral_sub hint_id (integrable_const m),
      integral_id_obsLikelihoodMeasure, integral_const, probReal_univ, one_smul, sub_self,
      map_zero]
  have hL2 : ∫ y, (2 / σ_sq) * L (y - m) ∂obsLikelihoodMeasure P Q σ_sq m = 0 := by
    rw [integral_const_mul, hzero, mul_zero]
  have hsplit :
      ∫ y, secondDerivLogLikelihood σ_sq m m₁ m₂ m₁₂ y ∂obsLikelihoodMeasure P Q σ_sq m =
        ∫ y, (-(2 / σ_sq) * (star m₁ ⬝ᵥ m₂).re + (2 / σ_sq) * L (y - m))
          ∂obsLikelihoodMeasure P Q σ_sq m := by rfl
  rw [hsplit, integral_add (integrable_const _) ((L.integrable_comp hint_sub).const_mul _),
    hL2, add_zero, integral_const, probReal_univ, one_smul]
  ring

private lemma sqrt2_inv_sq :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
  norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Counterexample showing `-(m₁ᴴ m₂) + (m₂ᴴ m₁)` differs from `-2 Re (m₁ᴴ m₂)` for
complex directional derivatives. -/
theorem appendixB_mixed_deriv_sign_erratum :
    ∃ (U : Matrix (Fin 2) (Fin 1) ℂ) (V : Matrix (Fin 2) (Fin 1) ℂ) (scale : ℂ)
      (φ θ α : Fin 1 → ℝ),
      let m₁ := obsMeanDerivPhi U V scale φ θ α 0;
      let m₂ := obsMeanDerivTheta U V scale φ θ α 0;
      -(star m₁ ⬝ᵥ m₂) + (star m₂ ⬝ᵥ m₁) ≠ ((-2 * (star m₁ ⬝ᵥ m₂).re : ℝ) : ℂ) := by
  let U : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i.1 = 0 then 0 else 1
  refine ⟨U, U, 1, ![Real.pi / 2], ![Real.pi / 2], ![1], ?_⟩
  dsimp only
  have hsq : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
    rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv,
      sqrt2_inv_sq]
  have h1 : obsMeanDerivPhi U U 1 ![Real.pi / 2] ![Real.pi / 2] ![1] 0 (0, 0) =
      -(Complex.I * Real.pi / 2) := by
    simp only [U, obsMeanDerivPhi_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero,
      measurementDesign_apply, Matrix.of_apply, Matrix.cons_val_zero, kronSteeringPhiDeriv_apply,
      steeringDerivVec_apply, steeringVec_apply, Real.cos_pi_div_two, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, Real.sin_pi_div_two, Complex.ofReal_one, Nat.cast_one, one_mul,
      mul_one, zero_mul, star_zero, star_one, zero_add, neg_mul, Nat.cast_ofNat]
    rw [hsq]; ring
  have h2 : obsMeanDerivTheta U U 1 ![Real.pi / 2] ![Real.pi / 2] ![1] 0 (0, 0) =
      Complex.I * Real.pi / 2 := by
    simp only [U, obsMeanDerivTheta_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero,
      measurementDesign_apply, Matrix.of_apply, Matrix.cons_val_zero, kronSteeringThetaDeriv_apply,
      steeringDerivVec_apply, steeringVec_apply, Real.cos_pi_div_two, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, Real.sin_pi_div_two, Complex.ofReal_one, Nat.cast_one, one_mul,
      mul_one, zero_mul, star_zero, star_one, zero_add, Nat.cast_ofNat]
    rw [hsq]; ring
  have hst : star (Complex.I * (Real.pi : ℂ) / 2) = -(Complex.I * Real.pi / 2) := by
    simp [div_eq_mul_inv]
  have h12 : star (obsMeanDerivPhi U U 1 ![Real.pi / 2] ![Real.pi / 2] ![1] 0) ⬝ᵥ
      obsMeanDerivTheta U U 1 ![Real.pi / 2] ![Real.pi / 2] ![1] 0 =
      -((Real.pi : ℂ) ^ 2 / 4) := by
    simp only [dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, Pi.star_apply, h1, h2, star_neg, hst, neg_neg]
    ring_nf; rw [Complex.I_sq]; ring
  have h21 : star (obsMeanDerivTheta U U 1 ![Real.pi / 2] ![Real.pi / 2] ![1] 0) ⬝ᵥ
      obsMeanDerivPhi U U 1 ![Real.pi / 2] ![Real.pi / 2] ![1] 0 =
      -((Real.pi : ℂ) ^ 2 / 4) := by
    simp only [dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, Pi.star_apply, h1, h2, hst]
    ring_nf; rw [Complex.I_sq]; ring
  have hre0 : (-((Real.pi : ℂ) ^ 2 / 4)).re = -(Real.pi ^ 2 / 4) := by norm_cast
  rw [h12, h21, hre0]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [neg_neg, add_neg_cancel, Complex.zero_re, Complex.ofReal_re] at hre
  nlinarith [Real.pi_pos]

/-- Departure angle coordinates extracted from `η : Fin M × Fin 3 → ℝ`. -/
def paramPhi {M : ℕ} (η : Fin M × Fin 3 → ℝ) (m : Fin M) : ℝ := η (m, 0)

/-- Definitional formula for `paramPhi`. -/
lemma paramPhi_def {M : ℕ} (η : Fin M × Fin 3 → ℝ) : paramPhi η = fun m ↦ η (m, 0) := by rfl

/-- Evaluation of `paramPhi`. -/
@[simp] theorem paramPhi_apply {M : ℕ} (η : Fin M × Fin 3 → ℝ) (m : Fin M) :
    paramPhi η m = η (m, 0) := by rfl

/-- Arrival angle coordinates extracted from `η : Fin M × Fin 3 → ℝ`. -/
def paramTheta {M : ℕ} (η : Fin M × Fin 3 → ℝ) (m : Fin M) : ℝ := η (m, 1)

/-- Definitional formula for `paramTheta`. -/
lemma paramTheta_def {M : ℕ} (η : Fin M × Fin 3 → ℝ) : paramTheta η = fun m ↦ η (m, 1) := by rfl

/-- Evaluation of `paramTheta`. -/
@[simp] theorem paramTheta_apply {M : ℕ} (η : Fin M × Fin 3 → ℝ) (m : Fin M) :
    paramTheta η m = η (m, 1) := by rfl

/-- Path gain coordinates extracted from `η : Fin M × Fin 3 → ℝ`. -/
def paramAlpha {M : ℕ} (η : Fin M × Fin 3 → ℝ) (m : Fin M) : ℝ := η (m, 2)

/-- Definitional formula for `paramAlpha`. -/
lemma paramAlpha_def {M : ℕ} (η : Fin M × Fin 3 → ℝ) : paramAlpha η = fun m ↦ η (m, 2) := by rfl

/-- Evaluation of `paramAlpha`. -/
@[simp] theorem paramAlpha_apply {M : ℕ} (η : Fin M × Fin 3 → ℝ) (m : Fin M) :
    paramAlpha η m = η (m, 2) := by rfl

/-- Observation mean `obsMean` viewed as a function of `η : Fin M × Fin 3 → ℝ`. -/
def obsMeanParam {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (η : Fin M × Fin 3 → ℝ) :
    Fin Q × Fin P → ℂ :=
  obsMean U V scale (paramPhi η) (paramTheta η) (paramAlpha η)

/-- Definitional formula for `obsMeanParam`. -/
lemma obsMeanParam_def {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (η : Fin M × Fin 3 → ℝ) :
    obsMeanParam U V scale η =
      obsMean U V scale (paramPhi η) (paramTheta η) (paramAlpha η) := by rfl

/-- Entrywise evaluation of `obsMeanParam`. -/
@[simp] theorem obsMeanParam_apply {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (η : Fin M × Fin 3 → ℝ) (q : Fin Q × Fin P) :
    obsMeanParam U V scale η q =
      obsMean U V scale (paramPhi η) (paramTheta η) (paramAlpha η) q := by rfl

/-- Partial derivative of `obsMeanParam` along coordinate `p : Fin M × Fin 3`. -/
def obsMeanParamDeriv {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (η : Fin M × Fin 3 → ℝ)
    (p : Fin M × Fin 3) : Fin Q × Fin P → ℂ :=
  if p.2 = 0 then obsMeanDerivPhi U V scale (paramPhi η) (paramTheta η) (paramAlpha η) p.1
  else if p.2 = 1 then obsMeanDerivTheta U V scale (paramPhi η) (paramTheta η) (paramAlpha η) p.1
  else obsMeanDerivAlpha U V scale (paramPhi η) (paramTheta η) p.1

/-- Definitional formula for `obsMeanParamDeriv`. -/
lemma obsMeanParamDeriv_def {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (η : Fin M × Fin 3 → ℝ)
    (p : Fin M × Fin 3) : obsMeanParamDeriv U V scale η p =
      if p.2 = 0 then obsMeanDerivPhi U V scale (paramPhi η) (paramTheta η) (paramAlpha η) p.1
      else if p.2 = 1 then
        obsMeanDerivTheta U V scale (paramPhi η) (paramTheta η) (paramAlpha η) p.1
      else obsMeanDerivAlpha U V scale (paramPhi η) (paramTheta η) p.1 := by rfl

/-- Evaluation of `obsMeanParamDeriv` at `(m, 0)` (departure angle `φ m`). -/
@[simp] theorem obsMeanParamDeriv_zero {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (η : Fin M × Fin 3 → ℝ) (m : Fin M) :
    obsMeanParamDeriv U V scale η (m, 0) =
      obsMeanDerivPhi U V scale (paramPhi η) (paramTheta η) (paramAlpha η) m := by rfl

/-- Evaluation of `obsMeanParamDeriv` at `(m, 1)` (arrival angle `θ m`). -/
@[simp] theorem obsMeanParamDeriv_one {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (η : Fin M × Fin 3 → ℝ) (m : Fin M) :
    obsMeanParamDeriv U V scale η (m, 1) =
      obsMeanDerivTheta U V scale (paramPhi η) (paramTheta η) (paramAlpha η) m := by
  simp [obsMeanParamDeriv_def]

/-- Evaluation of `obsMeanParamDeriv` at `(m, 2)` (path gain `α m`). -/
@[simp] theorem obsMeanParamDeriv_two {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (η : Fin M × Fin 3 → ℝ) (m : Fin M) :
    obsMeanParamDeriv U V scale η (m, 2) =
      obsMeanDerivAlpha U V scale (paramPhi η) (paramTheta η) m := by
  simp [obsMeanParamDeriv_def]

private lemma hasDerivAt_affine (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 :=
  (((hasDerivAt_id 0).mul_const b).const_add a).congr_deriv (one_mul b)

private lemma hasDerivAt_kronSteering_line {N_t N_r : ℕ} (φ₀ φ' θ₀ θ' : ℝ) :
    HasDerivAt (fun t : ℝ ↦ kronSteering N_t N_r (φ₀ + t * φ') (θ₀ + t * θ'))
      (((φ' : ℂ) * (-Complex.I * Real.pi * Real.sin φ₀)) •
          kronSteeringPhiDeriv N_t N_r φ₀ θ₀ +
        ((θ' : ℂ) * (Complex.I * Real.pi * Real.sin θ₀)) •
          kronSteeringThetaDeriv N_t N_r φ₀ θ₀) 0 := by
  rw [hasDerivAt_pi]; intro p
  have hg1 : HasDerivAt (fun x ↦ star ((steeringVec N_t x).ofLp p.1))
      (-Complex.I * Real.pi * Real.sin φ₀ * star (steeringDerivVec N_t φ₀ p.1))
      (φ₀ + 0 * φ') := by
    simpa only [zero_mul, add_zero] using hasDerivAt_star_steeringVec_apply N_t φ₀ p.1
  have hg2 : HasDerivAt (fun x ↦ (steeringVec N_r x).ofLp p.2)
      (Complex.I * Real.pi * Real.sin θ₀ * steeringDerivVec N_r θ₀ p.2) (θ₀ + 0 * θ') := by
    simpa only [zero_mul, add_zero] using hasDerivAt_steeringVec_apply N_r θ₀ p.2
  have hmul := (hg1.scomp 0 (hasDerivAt_affine φ₀ φ')).mul (hg2.scomp 0 (hasDerivAt_affine θ₀ θ'))
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [kronSteering_apply]
  · simp only [Function.comp_apply, zero_mul, add_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.real_smul, kronSteeringPhiDeriv_apply,
      kronSteeringThetaDeriv_apply]; ring

/-- Vector-valued directional derivative of `obsMeanParam` along line `t ↦ η + t • v` at `0`. -/
theorem hasDerivAt_obsMeanParam_line_vec {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ)
    (η v : Fin M × Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ obsMeanParam U V scale (η + t • v))
      (∑ p : Fin M × Fin 3, (v p : ℂ) • obsMeanParamDeriv U V scale η p) 0 := by
  let A := (Matrix.mulVecLin (measurementDesign U V)).toContinuousLinearMap.restrictScalars ℝ
  have hterm : ∀ m : Fin M, HasDerivAt
      (fun t : ℝ ↦ ((η (m, 2) + t * v (m, 2) : ℝ) : ℂ) • (measurementDesign U V *ᵥ
        kronSteering N_t N_r (η (m, 0) + t * v (m, 0)) (η (m, 1) + t * v (m, 1))))
      ((v (m, 0) : ℂ) •
          ((-(η (m, 2) : ℂ) * Complex.I * Real.pi * Real.sin (η (m, 0))) •
            (measurementDesign U V *ᵥ kronSteeringPhiDeriv N_t N_r (η (m, 0)) (η (m, 1)))) +
        (v (m, 1) : ℂ) •
          (((η (m, 2) : ℂ) * Complex.I * Real.pi * Real.sin (η (m, 1))) •
            (measurementDesign U V *ᵥ kronSteeringThetaDeriv N_t N_r (η (m, 0)) (η (m, 1)))) +
        (v (m, 2) : ℂ) •
          (measurementDesign U V *ᵥ kronSteering N_t N_r (η (m, 0)) (η (m, 1)))) 0 := fun m ↦ by
    have hα : HasDerivAt (fun t : ℝ ↦ ((η (m, 2) + t * v (m, 2) : ℝ) : ℂ)) (v (m, 2) : ℂ) 0 := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_affine (η (m, 2)) (v (m, 2)))
    have hkron := A.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_kronSteering_line (N_t := N_t)
      (N_r := N_r) (η (m, 0)) (v (m, 0)) (η (m, 1)) (v (m, 1)))
    refine ((hα.smul hkron).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      ?_
    change ((η (m, 2) + 0 * v (m, 2) : ℝ) : ℂ) • (measurementDesign U V *ᵥ _) +
      (v (m, 2) : ℂ) • (measurementDesign U V *ᵥ _) = _
    simp only [zero_mul, add_zero, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl <;> congr 1 <;> ring
  have hfull := (HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ hterm m).const_smul scale
  refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [obsMeanParam_def, obsMean_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · rw [Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Fin.sum_univ_three, obsMeanParamDeriv_zero, obsMeanParamDeriv_one,
      obsMeanParamDeriv_two, obsMeanDerivPhi_def, obsMeanDerivTheta_def, obsMeanDerivAlpha_def,
      paramPhi_apply, paramTheta_apply, paramAlpha_apply, smul_add, smul_smul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> congr 1 <;> ring

/-- Coordinatewise directional derivative of `obsMeanParam` along `t ↦ η + t • v` at `0`. -/
theorem hasDerivAt_obsMeanParam_line {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (η v : Fin M × Fin 3 → ℝ)
    (q : Fin Q × Fin P) :
    HasDerivAt (fun t : ℝ ↦ obsMeanParam U V scale (η + t • v) q)
      ((∑ p : Fin M × Fin 3, (v p : ℂ) • obsMeanParamDeriv U V scale η p) q) 0 :=
  hasDerivAt_pi.mp (hasDerivAt_obsMeanParam_line_vec U V scale η v) q

private lemma obsLikelihoodMeasure_sq_eq {P Q : ℕ} (σ : ℝ) (m : Fin Q × Fin P → ℂ) :
    obsLikelihoodMeasure P Q (σ ^ 2) m = TauCeti.Probability.properComplexGaussianMeasure m
      ((σ ^ 2 : ℂ) • (1 : Matrix (Fin Q × Fin P) (Fin Q × Fin P) ℂ)) := by
  rw [obsLikelihoodMeasure_def, obsCovariance_def, Complex.ofReal_pow]

/-- Square-integrability of the complex Gaussian directional score under
`obsLikelihoodMeasure`. -/
theorem memLp_complexGaussianScoreFun {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (σ : ℝ)
    (η v : Fin M × Fin 3 → ℝ) :
    MemLp (InformationTheory.properComplexGaussianScoreFun (obsMeanParam U V scale η)
        (∑ p : Fin M × Fin 3, (v p : ℂ) • obsMeanParamDeriv U V scale η p) σ)
      2 (obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η)) := by
  rw [obsLikelihoodMeasure_sq_eq]
  exact InformationTheory.memLp_properComplexGaussianScoreFun _ _ σ

/-- Continuous linear score operator `S : (Fin M × Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 (obsLikelihoodMeasure)`
for the complex Gaussian observation family around `η`. -/
def complexGaussianScoreOp {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (σ : ℝ) (η : Fin M × Fin 3 → ℝ) :
    (Fin M × Fin 3 → ℝ) →L[ℝ]
      Lp ℝ 2 (obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (memLp_complexGaussianScoreFun U V scale σ η v).toLp _
      map_add' := fun v₁ v₂ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_complexGaussianScoreFun U V scale σ η (v₁ + v₂)).coeFn_toLp,
          (memLp_complexGaussianScoreFun U V scale σ η v₁).coeFn_toLp,
          (memLp_complexGaussianScoreFun U V scale σ η v₂).coeFn_toLp,
          Lp.coeFn_add ((memLp_complexGaussianScoreFun U V scale σ η v₁).toLp _)
            ((memLp_complexGaussianScoreFun U V scale σ η v₂).toLp _)]
          with y hy hy₁ hy₂ hadd
        rw [hy, hadd, Pi.add_apply, hy₁, hy₂]
        simp only [InformationTheory.properComplexGaussianScoreFun_apply, Pi.add_apply,
          Complex.ofReal_add, add_smul, Finset.sum_add_distrib, Finset.sum_apply, star_add,
          add_mul, Complex.add_re, mul_add]
      map_smul' := fun c v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_complexGaussianScoreFun U V scale σ η (c • v)).coeFn_toLp,
          (memLp_complexGaussianScoreFun U V scale σ η v).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_complexGaussianScoreFun U V scale σ η v).toLp _)]
          with y hy hyv hsmul
        dsimp only [RingHom.id_apply]; rw [hy, hsmul, Pi.smul_apply, smul_eq_mul, hyv]
        simp only [InformationTheory.properComplexGaussianScoreFun_apply, Pi.smul_apply,
          smul_eq_mul, Complex.ofReal_mul, mul_smul, ← Finset.smul_sum, Finset.sum_apply]
        have hterm : ∀ x,
            (star ((c : ℂ) * ∑ p, (v p : ℂ) * obsMeanParamDeriv U V scale η p x) *
              (y x - obsMeanParam U V scale η x)).re =
              c * (star (∑ p, (v p : ℂ) * obsMeanParamDeriv U V scale η p x) *
                (y x - obsMeanParam U V scale η x)).re := fun x ↦ by
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
        simp_rw [hterm, ← Finset.mul_sum]; ring }

/-- Almost-everywhere evaluation of `complexGaussianScoreOp`. -/
theorem coeFn_complexGaussianScoreOp {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (σ : ℝ)
    (η v : Fin M × Fin 3 → ℝ) :
    (complexGaussianScoreOp U V scale σ η v : (Fin Q × Fin P → ℂ) → ℝ) =ᵐ[
      obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η)]
      InformationTheory.properComplexGaussianScoreFun (obsMeanParam U V scale η)
        (∑ p : Fin M × Fin 3, (v p : ℂ) • obsMeanParamDeriv U V scale η p) σ :=
  (memLp_complexGaussianScoreFun U V scale σ η v).coeFn_toLp

private lemma dqmRemainderSq_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₂ Q₁ Q₂ : Measure Ω} {t : ℝ} {u₁ : Lp ℝ 2 P₁} {u₂ : Lp ℝ 2 P₂}
    (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (hu : (u₁ : Ω → ℝ) =ᵐ[P₁] u₂) :
    MeasureTheory.dqmRemainderSq P₁ Q₁ t u₁ = MeasureTheory.dqmRemainderSq P₂ Q₂ t u₂ := by
  cases hP; cases hQ; rw [Lp.ext_iff.mpr hu]

private lemma hasDirectionalScoreAt_of_hasScoreAt_zero {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    {P : E → Measure Ω} {η v : E} {u₀ : Lp ℝ 2 (P (η + (0 : ℝ) • v))} {u : Lp ℝ 2 (P η)}
    (h : InformationTheory.HasScoreAt (fun t : ℝ ↦ P (η + t • v)) 0 u₀)
    (hu : (u₀ : Ω → ℝ) =ᵐ[P (η + (0 : ℝ) • v)] u) :
    InformationTheory.HasDirectionalScoreAt P η v u := by
  have hP0 : P (η + (0 : ℝ) • v) = P η := by simp
  rw [InformationTheory.hasScoreAt_iff] at h
  rw [InformationTheory.hasDirectionalScoreAt_iff]
  refine ⟨hP0 ▸ h.1, by simpa only [zero_add] using h.2.1, h.2.2.congr' ?_⟩
  filter_upwards with t
  rw [dqmRemainderSq_congr_ae hP0 (by simp : P (η + (0 + t) • v) = P (η + t • v)) hu]

private lemma ae_eq_of_measure_eq {Ω : Type*} [MeasurableSpace Ω] {μ₁ μ₂ : Measure Ω}
    (hμ : μ₁ = μ₂) {f g : Ω → ℝ} (h : f =ᵐ[μ₂] g) : f =ᵐ[μ₁] g := hμ ▸ h

/-- Directional quadratic-mean differentiability and linear score operator theorem for
`obsLikelihoodMeasure` when `σ ≠ 0`. -/
theorem hasLinearScoreOpAt_obsLikelihoodMeasure {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) {σ : ℝ}
    (hσ : σ ≠ 0) (η : Fin M × Fin 3 → ℝ) :
    InformationTheory.HasLinearScoreOpAt
      (fun η' ↦ obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η')) η
      (complexGaussianScoreOp U V scale σ η) := by
  rw [InformationTheory.hasLinearScoreOpAt_iff]; intro v
  have hη0 : obsMeanParam U V scale (η + (0 : ℝ) • v) = obsMeanParam U V scale η := by simp
  let m' := ∑ p : Fin M × Fin 3, (v p : ℂ) • obsMeanParamDeriv U V scale η p
  have hraw := InformationTheory.hasScoreAt_properComplexGaussianMeasure_isotropic
    (hasDerivAt_obsMeanParam_line U V scale η v) hσ
  have hmem₀ : MemLp
      (InformationTheory.properComplexGaussianScoreFun
        (obsMeanParam U V scale (η + (0 : ℝ) • v)) m' σ) 2
      (obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale (η + (0 : ℝ) • v))) := by
    rw [obsLikelihoodMeasure_sq_eq]
    exact InformationTheory.memLp_properComplexGaussianScoreFun _ _ σ
  let u₀ := hmem₀.toLp _
  have hfam :
      (fun t : ℝ ↦ TauCeti.Probability.properComplexGaussianMeasure
          (obsMeanParam U V scale (η + t • v))
          ((σ ^ 2 : ℂ) • (1 : Matrix (Fin Q × Fin P) (Fin Q × Fin P) ℂ))) =ᶠ[𝓝 0]
        fun t : ℝ ↦ obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale (η + t • v)) :=
    Eventually.of_forall fun t ↦ (obsLikelihoodMeasure_sq_eq σ _).symm
  have hu₁ : (InformationTheory.properComplexGaussianScore
        (obsMeanParam U V scale (η + (0 : ℝ) • v)) m' σ : (Fin Q × Fin P → ℂ) → ℝ) =ᵐ[
      TauCeti.Probability.properComplexGaussianMeasure
        (obsMeanParam U V scale (η + (0 : ℝ) • v))
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin Q × Fin P) (Fin Q × Fin P) ℂ))] u₀ := by
    refine (InformationTheory.coeFn_properComplexGaussianScore _ _ _).trans ?_
    rw [← obsLikelihoodMeasure_sq_eq]
    filter_upwards [hmem₀.coeFn_toLp] with y hy
    rw [← InformationTheory.properComplexGaussianScoreFun_apply, ← hy]
  refine hasDirectionalScoreAt_of_hasScoreAt_zero (hraw.congr_nhds hfam hu₁) ?_
  refine hmem₀.coeFn_toLp.trans ?_
  refine (EventuallyEq.of_eq (congrArg
    (fun x ↦ InformationTheory.properComplexGaussianScoreFun x m' σ) hη0)).trans ?_
  exact ae_eq_of_measure_eq (congrArg (obsLikelihoodMeasure P Q (σ ^ 2)) hη0)
    (coeFn_complexGaussianScoreOp U V scale σ η v).symm

theorem integral_re_star_dotProduct_mul_re_star_dotProduct {P Q : ℕ} {σ_sq : ℝ}
    (hσ : 0 ≤ σ_sq) (m u v : Fin Q × Fin P → ℂ) :
    ∫ y, (star u ⬝ᵥ (y - m)).re * (star v ⬝ᵥ (y - m)).re
        ∂obsLikelihoodMeasure P Q σ_sq m =
      (σ_sq / 2) * (star u ⬝ᵥ v).re := by
  let μ := obsLikelihoodMeasure P Q σ_sq m
  have hmem : ∀ (w : Fin Q × Fin P → ℂ) (p : Fin Q × Fin P),
      MemLp (fun y : Fin Q × Fin P → ℂ ↦ (star (w p) * (y p - m p)).re) 2 μ := fun w p ↦ by
    have hy : MemLp (fun y : Fin Q × Fin P → ℂ ↦ y p) 2 μ := by
      dsimp only [μ]; rw [obsLikelihoodMeasure_def]
      exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m _ p 2 (by simp)
    exact Complex.reCLM.comp_memLp' ((hy.sub (memLp_const (m p))).const_mul (star (w p)))
  have hint_term : ∀ p q : Fin Q × Fin P,
      ∫ y, (star (u p) * (y p - m p)).re * (star (v q) * (y q - m q)).re ∂μ =
        if p = q then (σ_sq / 2) * (star (u p) * v p).re else 0 := fun p q ↦ by
    have hsplit :
        (fun y : Fin Q × Fin P → ℂ ↦
            (star (u p) * (y p - m p)).re * (star (v q) * (y q - m q)).re) =
          fun y : Fin Q × Fin P → ℂ ↦
            (1 / 2 : ℝ) * Complex.reCLM (star (u p) * star (v q) * ((y p - m p) * (y q - m q))) +
              (1 / 2 : ℝ) *
                Complex.reCLM (star (u p) * v q * ((y p - m p) * star (y q - m q))) := by
      funext y
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hi1 : Integrable (fun y ↦ star (u p) * star (v q) * ((y p - m p) * (y q - m q))) μ := by
      dsimp only [μ]; rw [obsLikelihoodMeasure_def]
      exact (TauCeti.Probability.integrable_mul_sub_properComplexGaussianMeasure
        m _ p q).const_mul _
    have hi2 : Integrable (fun y ↦ star (u p) * v q * ((y p - m p) * star (y q - m q))) μ :=
      (integrable_mul_conj_sub_obsLikelihoodMeasure P Q σ_sq m p q).const_mul _
    rw [hsplit, integral_add ((Complex.reCLM.integrable_comp hi1).const_mul _)
        ((Complex.reCLM.integrable_comp hi2).const_mul _),
      integral_const_mul, integral_const_mul, Complex.reCLM.integral_comp_comm hi1,
      Complex.reCLM.integral_comp_comm hi2, Complex.reCLM_apply, Complex.reCLM_apply,
      integral_const_mul, integral_const_mul, integral_mul_sub_obsLikelihoodMeasure hσ,
      integral_mul_conj_sub_obsLikelihoodMeasure hσ]
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    · simp [hpq]
  have hexpand :
      (fun y : Fin Q × Fin P → ℂ ↦ (star u ⬝ᵥ (y - m)).re * (star v ⬝ᵥ (y - m)).re) =
        fun y : Fin Q × Fin P → ℂ ↦ ∑ p : Fin Q × Fin P, ∑ q : Fin Q × Fin P,
          (star (u p) * (y p - m p)).re * (star (v q) * (y q - m q)).re := by
    funext y
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Pi.sub_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hint_inner : ∀ p : Fin Q × Fin P,
      Integrable (fun y ↦ ∑ q : Fin Q × Fin P,
        (star (u p) * (y p - m p)).re * (star (v q) * (y q - m q)).re) μ := fun p ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun q _ ↦ (hmem u p).integrable_mul (hmem v q)
  have houter := MeasureTheory.integral_finsetSum Finset.univ fun p _ ↦ hint_inner p
  have hinner (p : Fin Q × Fin P) :
      (∫ y, ∑ q : Fin Q × Fin P, (star (u p) * (y p - m p)).re * (star (v q) * (y q - m q)).re
          ∂μ) =
        ∑ q : Fin Q × Fin P, if p = q then (σ_sq / 2) * (star (u p) * v p).re else 0 :=
    (MeasureTheory.integral_finsetSum Finset.univ
      fun q _ ↦ (hmem u p).integrable_mul (hmem v q)).trans
      (Finset.sum_congr rfl fun q _ ↦ hint_term p q)
  rw [hexpand, houter, Finset.sum_congr rfl fun p _ ↦ hinner p]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, dotProduct,
    Complex.re_sum, Pi.star_apply]

/-- Combined parameter Fisher information matrix `J_θ` defined via `(2 / σ_sq) * Re (∂mᴴ ∂m)`. -/
def beamFisherMatrix {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (σ_sq : ℝ) (η : Fin M × Fin 3 → ℝ) :
    Matrix (Fin M × Fin 3) (Fin M × Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (2 / σ_sq) * (star (obsMeanParamDeriv U V scale η i) ⬝ᵥ obsMeanParamDeriv U V scale η j).re

/-- Definitional formula for `beamFisherMatrix`. -/
lemma beamFisherMatrix_def {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (σ_sq : ℝ) (η : Fin M × Fin 3 → ℝ) :
    beamFisherMatrix U V scale σ_sq η = Matrix.of fun i j ↦ (2 / σ_sq) *
      (star (obsMeanParamDeriv U V scale η i) ⬝ᵥ obsMeanParamDeriv U V scale η j).re := by rfl

/-- Entrywise evaluation of `beamFisherMatrix`. -/
@[simp] theorem beamFisherMatrix_apply {N_t N_r P Q M : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (σ_sq : ℝ) (η : Fin M × Fin 3 → ℝ)
    (i j : Fin M × Fin 3) : beamFisherMatrix U V scale σ_sq η i j = (2 / σ_sq) *
      (star (obsMeanParamDeriv U V scale η i) ⬝ᵥ obsMeanParamDeriv U V scale η j).re := by rfl

/-- Exact entry formula for `fisherMatrix (complexGaussianScoreOp ...)`: it equals
`(2 / σ ^ 2) * Re ((∂m/∂η_i)ᴴ (∂m/∂η_j))`, matching `-𝔼[∂²L/(∂η_i ∂η_j)]`. -/
theorem fisherMatrix_complexGaussianScoreOp {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (σ : ℝ)
    (η : Fin M × Fin 3 → ℝ) (i j : Fin M × Fin 3) :
    InformationTheory.fisherMatrix (complexGaussianScoreOp U V scale σ η) i j =
      (2 / σ ^ 2) *
        (star (obsMeanParamDeriv U V scale η i) ⬝ᵥ obsMeanParamDeriv U V scale η j).re := by
  let μ := obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η)
  rw [InformationTheory.fisherMatrix_apply_eq_integral]
  have hi := coeFn_complexGaussianScoreOp U V scale σ η (Pi.single i 1)
  have hj := coeFn_complexGaussianScoreOp U V scale σ η (Pi.single j 1)
  have hsingle : ∀ k : Fin M × Fin 3,
      (∑ p : Fin M × Fin 3, (((Pi.single k (1 : ℝ) : Fin M × Fin 3 → ℝ) p : ℝ) : ℂ) •
          obsMeanParamDeriv U V scale η p) = obsMeanParamDeriv U V scale η k := fun k ↦
    (Finset.sum_eq_single k (fun b _ hbk ↦ by simp [Pi.single_eq_of_ne hbk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans (by simp)
  rw [hsingle i] at hi; rw [hsingle j] at hj
  have hcongr :
      ∫ y, (complexGaussianScoreOp U V scale σ η (Pi.single i 1)) y *
          (complexGaussianScoreOp U V scale σ η (Pi.single j 1)) y ∂μ =
        (2 / σ ^ 2) * (2 / σ ^ 2) *
          ∫ y, (star (obsMeanParamDeriv U V scale η i) ⬝ᵥ (y - obsMeanParam U V scale η)).re *
            (star (obsMeanParamDeriv U V scale η j) ⬝ᵥ (y - obsMeanParam U V scale η)).re
            ∂μ := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hi, hj] with y hyi hyj
    rw [hyi, hyj]
    simp only [InformationTheory.properComplexGaussianScoreFun_apply, dotProduct, Complex.re_sum,
      Pi.star_apply, Pi.sub_apply]; ring
  rw [hcongr, integral_re_star_dotProduct_mul_re_star_dotProduct (sq_nonneg σ)]
  by_cases hσ : σ = 0 <;> [simp [hσ]; field_simp [hσ]]

/-- Matrix equality `fisherMatrix (complexGaussianScoreOp ...) = beamFisherMatrix ...`. -/
theorem fisherMatrix_complexGaussianScoreOp_eq_beamFisherMatrix {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) (scale : ℂ) (σ : ℝ)
    (η : Fin M × Fin 3 → ℝ) :
    InformationTheory.fisherMatrix (complexGaussianScoreOp U V scale σ η) =
      beamFisherMatrix U V scale (σ ^ 2) η := by
  ext i j; exact fisherMatrix_complexGaussianScoreOp U V scale σ η i j

/-- Multivariate Cramér–Rao bound in terms of score-covariance Jacobian `J`. -/
theorem cramerRao_obsLikelihoodMeasure_of_cov {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (scale : ℂ) (σ : ℝ) (η : Fin M × Fin 3 → ℝ)
    (hS : (beamFisherMatrix U V scale (σ ^ 2) η).PosDef)
    {κ : Type*} [Fintype κ] {T : (Fin Q × Fin P → ℂ) → (κ → ℝ)}
    (hT : ∀ a : κ, MemLp (fun y ↦ T y a) 2
      (obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η)))
    {J : Matrix κ (Fin M × Fin 3) ℝ}
    (hcov : ∀ (v : Fin M × Fin 3 → ℝ) (w : κ → ℝ),
      w ⬝ᵥ (J *ᵥ v) = ∫ y, (w ⬝ᵥ (T y - fun a ↦
        ∫ z, T z a ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η))) *
        (complexGaussianScoreOp U V scale σ η v) y
        ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η))
    (w : κ → ℝ) :
    w ⬝ᵥ ((J * (beamFisherMatrix U V scale (σ ^ 2) η)⁻¹ * Jᵀ) *ᵥ w) ≤
      ∫ y, (w ⬝ᵥ (T y - fun a ↦
        ∫ z, T z a ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η))) ^ 2
        ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η) := by
  rw [← fisherMatrix_complexGaussianScoreOp_eq_beamFisherMatrix U V scale σ η] at hS ⊢
  exact InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral hS hT hcov w

/-- Multivariate Cramér–Rao lower bound `(42)` for any unbiased estimator `T` under
`obsLikelihoodMeasure`: for `σ ≠ 0` and positive-definite `beamFisherMatrix`, every linear
functional `w ⬝ᵥ T` has mean squared error bounded below by
`w ⬝ᵥ ((beamFisherMatrix U V scale (σ ^ 2) η)⁻¹ *ᵥ w)`. -/
theorem cramerRao_obsLikelihoodMeasure {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (scale : ℂ) {σ : ℝ} (hσ : σ ≠ 0) (η : Fin M × Fin 3 → ℝ)
    (hS : (beamFisherMatrix U V scale (σ ^ 2) η).PosDef)
    {T : (Fin Q × Fin P → ℂ) → (Fin M × Fin 3 → ℝ)}
    (hT_meas : Measurable T)
    (hT_lp : ∀ (v : Fin M × Fin 3 → ℝ) (a : Fin M × Fin 3), ∀ᶠ t : ℝ in 𝓝 0,
      MemLp (fun y ↦ T y a) 2
        (obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale (η + t • v))))
    (hT_cont : ∀ (v w : Fin M × Fin 3 → ℝ), ContinuousAt
      (fun t : ℝ ↦ ∫ y, (w ⬝ᵥ T y) ^ 2
        ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale (η + t • v))) 0)
    (hunb_val : ∀ a : Fin M × Fin 3,
      ∫ y, T y a ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η) = η a)
    (hunb_deriv : ∀ (v : Fin M × Fin 3 → ℝ) (a : Fin M × Fin 3),
      HasDerivAt (fun t : ℝ ↦
        ∫ y, T y a ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale (η + t • v)))
        (v a) 0)
    (w : Fin M × Fin 3 → ℝ) :
    w ⬝ᵥ ((beamFisherMatrix U V scale (σ ^ 2) η)⁻¹ *ᵥ w) ≤
      ∫ y, (w ⬝ᵥ (T y - η)) ^ 2
        ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η) := by
  let Pfam : (Fin M × Fin 3 → ℝ) → Measure (Fin Q × Fin P → ℂ) :=
    fun η' ↦ obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η')
  let S := complexGaussianScoreOp U V scale σ η
  have hscore : InformationTheory.HasLinearScoreOpAt Pfam η S :=
    hasLinearScoreOpAt_obsLikelihoodMeasure U V scale hσ η
  have hT_mem : ∀ a : Fin M × Fin 3, MemLp (fun y ↦ T y a) 2 (Pfam η) := fun a ↦ by
    simpa [Pfam] using (hT_lp 0 a).self_of_nhds
  have hcov : ∀ (v w' : Fin M × Fin 3 → ℝ),
      w' ⬝ᵥ ((1 : Matrix (Fin M × Fin 3) (Fin M × Fin 3) ℝ) *ᵥ v) =
        ∫ y, (w' ⬝ᵥ (T y - fun a ↦ ∫ z, T z a ∂Pfam η)) * (S v) y ∂Pfam η := by
    intro v w'
    have hdir_raw := InformationTheory.hasLinearScoreOpAt_iff.mp hscore v
    have hη0 : Pfam (η + (0 : ℝ) • v) = Pfam η := by simp [Pfam]
    have hSv0_mem : MemLp (fun y ↦ (S v) y) 2 (Pfam (η + (0 : ℝ) • v)) := by
      rw [hη0]; exact Lp.memLp (S v)
    let Sv0 : Lp ℝ 2 (Pfam (η + (0 : ℝ) • v)) := hSv0_mem.toLp _
    have hSv0_ae : (Sv0 : (Fin Q × Fin P → ℂ) → ℝ) =ᵐ[Pfam (η + (0 : ℝ) • v)] (S v) :=
      hSv0_mem.coeFn_toLp
    have hSv0_ae' : (Sv0 : (Fin Q × Fin P → ℂ) → ℝ) =ᵐ[Pfam η] (S v) :=
      ae_eq_of_measure_eq hη0.symm hSv0_ae
    have hdir : InformationTheory.HasScoreAt (fun t : ℝ ↦ Pfam (η + t • v)) 0 Sv0 := by
      rw [InformationTheory.hasScoreAt_iff]
      have hsub := InformationTheory.hasDirectionalScoreAt_iff.mp hdir_raw
      refine ⟨hη0.symm ▸ hsub.1, ?_, ?_⟩
      · simpa only [zero_add] using hsub.2.1
      · refine hsub.2.2.congr' ?_
        filter_upwards with t
        rw [zero_add, dqmRemainderSq_congr_ae hη0.symm rfl hSv0_ae'.symm]
    let Tw : (Fin Q × Fin P → ℂ) → ℝ := fun y ↦ w' ⬝ᵥ T y
    have hTw_meas : Measurable Tw := by
      refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
      exact measurable_const.mul ((measurable_pi_apply a).comp hT_meas)
    have hTw_lp_ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ a : Fin M × Fin 3,
        MemLp (fun y ↦ T y a) 2 (Pfam (η + t • v)) :=
      Filter.eventually_all.mpr fun a ↦ hT_lp v a
    have hTw_lp : ∀ᶠ t : ℝ in 𝓝 0, MemLp Tw 2 (Pfam (η + t • v)) := by
      filter_upwards [hTw_lp_ev] with t ht
      have hsum : ∀ s : Finset (Fin M × Fin 3),
          MemLp (fun y ↦ ∑ a ∈ s, w' a * T y a) 2 (Pfam (η + t • v)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            have hadd : MemLp (fun y ↦ w' a * T y a + ∑ b ∈ s, w' b * T y b) 2
                (Pfam (η + t • v)) := ((ht a).const_mul (w' a)).add ih
            simpa only [Finset.sum_insert ha] using hadd
      simpa [Tw, dotProduct] using hsum Finset.univ
    have hev_lin :
        (fun t : ℝ ↦ ∫ y, Tw y ∂Pfam (η + t • v)) =ᶠ[𝓝 0]
          fun t : ℝ ↦ ∑ a : Fin M × Fin 3, w' a * ∫ y, T y a ∂Pfam (η + t • v) := by
      filter_upwards [hTw_lp_ev] with t ht
      have hint : ∀ a ∈ (Finset.univ : Finset (Fin M × Fin 3)),
          Integrable (fun y ↦ w' a * T y a) (Pfam (η + t • v)) := fun a _ ↦
        ((ht a).const_mul (w' a)).integrable one_le_two
      simp_rw [Tw, dotProduct]
      rw [MeasureTheory.integral_finsetSum Finset.univ hint]
      refine Finset.sum_congr rfl fun a _ ↦ MeasureTheory.integral_const_mul (w' a) _
    have hderiv_lin : HasDerivAt (fun t : ℝ ↦ ∫ y, Tw y ∂Pfam (η + t • v)) (w' ⬝ᵥ v) 0 := by
      have hfin : ∀ a ∈ (Finset.univ : Finset (Fin M × Fin 3)),
          HasDerivAt (fun t : ℝ ↦ w' a * ∫ y, T y a ∂Pfam (η + t • v)) (w' a * v a) 0 :=
        fun a _ ↦ (hunb_deriv v a).const_mul (w' a)
      simpa [dotProduct] using (HasDerivAt.fun_sum hfin).congr_of_eventuallyEq hev_lin
    have hderiv_score := InformationTheory.HasScoreAt.hasDerivAt_of_integral_eventuallyEq
      hdir hTw_meas hTw_lp (hT_cont v w') (EventuallyEq.refl (𝓝 0) _)
    rw [Matrix.one_mulVec, hderiv_lin.unique hderiv_score]
    have hmean_eq : (∫ y, Tw y ∂Pfam (η + (0 : ℝ) • v)) = w' ⬝ᵥ fun a ↦ ∫ z, T z a ∂Pfam η := by
      rw [hη0]
      have hint0 : ∀ a ∈ (Finset.univ : Finset (Fin M × Fin 3)),
          Integrable (fun y ↦ w' a * T y a) (Pfam η) := fun a _ ↦
        ((hT_mem a).const_mul (w' a)).integrable one_le_two
      simp_rw [Tw, dotProduct]
      rw [MeasureTheory.integral_finsetSum Finset.univ hint0]
      refine Finset.sum_congr rfl fun a _ ↦ MeasureTheory.integral_const_mul (w' a) _
    have hcongr_int :
        (∫ x, (Tw x - ∫ y, Tw y ∂Pfam (η + (0 : ℝ) • v)) * Sv0 x ∂Pfam (η + (0 : ℝ) • v)) =
          ∫ y, (w' ⬝ᵥ (T y - fun a ↦ ∫ z, T z a ∂Pfam η)) * (S v) y ∂Pfam η := by
      rw [hmean_eq]
      have hstep :
          (∫ x, (Tw x - w' ⬝ᵥ fun a ↦ ∫ z, T z a ∂Pfam η) * Sv0 x ∂Pfam (η + (0 : ℝ) • v)) =
            ∫ x, (Tw x - w' ⬝ᵥ fun a ↦ ∫ z, T z a ∂Pfam η) * (S v) x ∂Pfam (η + (0 : ℝ) • v) := by
        refine integral_congr_ae ?_
        filter_upwards [hSv0_ae] with y hy
        rw [hy]
      rw [hstep, hη0]
      refine integral_congr_ae ?_
      filter_upwards with y
      simp only [Tw, dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib, mul_sub]
    exact hcongr_int
  have hcr := cramerRao_obsLikelihoodMeasure_of_cov U V scale σ η hS hT_mem hcov w
  have hunb_eq : (fun a ↦ ∫ z, T z a ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η)) =
      η := funext hunb_val
  simpa [Pfam, hunb_eq] using hcr

/-- Neighborhood-unbiased variant of `cramerRao_obsLikelihoodMeasure`: if `𝔼_{η'}[T] = η'` on a
neighborhood of `η`, then `w ⬝ᵥ ((beamFisherMatrix U V scale (σ ^ 2) η)⁻¹ *ᵥ w) ≤
∫ y, (w ⬝ᵥ (T y - η)) ^ 2 ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η)`. -/
theorem cramerRao_obsLikelihoodMeasure_of_eventually_unbiased {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (scale : ℂ) {σ : ℝ} (hσ : σ ≠ 0) (η : Fin M × Fin 3 → ℝ)
    (hS : (beamFisherMatrix U V scale (σ ^ 2) η).PosDef)
    {T : (Fin Q × Fin P → ℂ) → (Fin M × Fin 3 → ℝ)}
    (hT_meas : Measurable T)
    (hT_lp : ∀ (v : Fin M × Fin 3 → ℝ) (a : Fin M × Fin 3), ∀ᶠ t : ℝ in 𝓝 0,
      MemLp (fun y ↦ T y a) 2
        (obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale (η + t • v))))
    (hT_cont : ∀ (v w : Fin M × Fin 3 → ℝ), ContinuousAt
      (fun t : ℝ ↦ ∫ y, (w ⬝ᵥ T y) ^ 2
        ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale (η + t • v))) 0)
    (hunb : ∀ᶠ η' : Fin M × Fin 3 → ℝ in 𝓝 η, ∀ a : Fin M × Fin 3,
      ∫ y, T y a ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η') = η' a)
    (w : Fin M × Fin 3 → ℝ) :
    w ⬝ᵥ ((beamFisherMatrix U V scale (σ ^ 2) η)⁻¹ *ᵥ w) ≤
      ∫ y, (w ⬝ᵥ (T y - η)) ^ 2
        ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale η) := by
  refine cramerRao_obsLikelihoodMeasure U V scale hσ η hS hT_meas hT_lp hT_cont
    (hunb.self_of_nhds) (fun v a ↦ ?_) w
  have hline :
      (fun t : ℝ ↦
        ∫ y, T y a ∂obsLikelihoodMeasure P Q (σ ^ 2) (obsMeanParam U V scale (η + t • v))) =ᶠ[𝓝 0]
      fun t : ℝ ↦ η a + t * v a := by
    have hcont_line : ContinuousAt (fun t : ℝ ↦ η + t • v) 0 :=
      continuousAt_const.add ((continuous_id.continuousAt).smul continuousAt_const)
    have h0 : η + (0 : ℝ) • v = η := by simp
    filter_upwards [hcont_line.eventually (h0 ▸ hunb)] with t ht
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ht a
  have hd : HasDerivAt (fun t : ℝ ↦ η a + t * v a) (v a) 0 :=
    (((hasDerivAt_id 0).mul_const (v a)).const_add (η a)).congr_deriv (one_mul (v a))
  exact hd.congr_of_eventuallyEq hline

end

end Papers.arxiv_1907_02197


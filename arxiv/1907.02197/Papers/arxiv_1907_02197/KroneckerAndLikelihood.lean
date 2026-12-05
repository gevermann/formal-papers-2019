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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_1907_02197.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Kronecker Identities, Channel Vectorization, and Complex Gaussian Log-Likelihood

This module formalizes Section IV.A (Likelihood Function), Lemma 1, and the channel
vectorization formulas of Igbafe, Kang, Wymeersch, and Kim, "Location-aware Beam Alignment for
mmWave Communications" (`arXiv:1907.02197v1`).

## Main declarations

- `Papers.arxiv_1907_02197.quadForm_eq_trace_mul_vecMulVec`,
  `Papers.arxiv_1907_02197.quadForm_eq_trace_vecMulVec_mul`,
  `Papers.arxiv_1907_02197.kronecker_mul_kronecker`: cyclic trace and mixed-product Kronecker
  identities from Lemma 1.
- `Papers.arxiv_1907_02197.lemma1_middle_literal_false`: `2 × 2` counterexample showing that the
  literal middle expression `tr(A xᴴ y) = tr((xᴴ y) A)` in Lemma 1 does not equal `xᴴ A y`.
- `Papers.arxiv_1907_02197.measurementMatrix`, `Papers.arxiv_1907_02197.measurementDesign`,
  `Papers.arxiv_1907_02197.vec_measurementMatrix`: measurement matrix `Uᴴ H V`, Kronecker design
  `Vᵀ ⊗ₖ Uᴴ`, and vectorization identity `vec (Uᴴ H V) = (Vᵀ ⊗ₖ Uᴴ) *ᵥ vec H`.
- `Papers.arxiv_1907_02197.vec_vecMulVec_eq`, `Papers.arxiv_1907_02197.kronSteering`,
  `Papers.arxiv_1907_02197.vec_channelMatrix`,
  `Papers.arxiv_1907_02197.vec_channelMatrix_eq_sum_kronSteering`: vectorization of
  `channelMatrix` into `a_t(φ_m)* ⊗ a_r(θ_m)`.
- `Papers.arxiv_1907_02197.obsCovariance`, `Papers.arxiv_1907_02197.obsLikelihoodMeasure`,
  `Papers.arxiv_1907_02197.logLikelihood`, `Papers.arxiv_1907_02197.logLikelihood_eq`:
  isotropic complex Gaussian noise covariance `σ² I`, probability measure, first and second
  moments, and exact log-likelihood formula.

## Source correspondence

- `mainSingleColumn.tex` (`arXiv:1907.02197v1`):
  - Section IV.A, eqs. `(36)`–`(39)` (`mainSingleColumn.tex:1342-1370`):
    `measurementMatrix`, `measurementDesign`, `vec_measurementMatrix`, `kronSteering`,
    `vec_channelMatrix`, `vec_channelMatrix_eq_sum_kronSteering`,
    `vec_measurementMatrix_channelMatrix`.
  - Section IV.A, eqs. `(40)`–`(41)` (`log likelihood`, `eq:loglikelihood`,
    `mainSingleColumn.tex:1375-1382`): `obsCovariance`, `obsLikelihoodMeasure`, `logLikelihood`,
    `logLikelihood_eq`.
  - Section IV.B, Lemma 1 (`eq:lemma1`, eqs. `(46)`–`(47)`, `mainSingleColumn.tex:1416-1423`):
    `quadForm_eq_trace_mul_vecMulVec`, `quadForm_eq_trace_vecMulVec_mul`,
    `lemma1_middle_literal_false`, `kronecker_mul_kronecker`.
  - Section IV.C, eq. `(55)` (`mainSingleColumn.tex:1488-1491`):
    `vec_channelMatrix_eq_sum_kronSteering`.

## Formalization notes

- Lemma 1 (`mainSingleColumn.tex:1420`, eq. `(46)`) prints `xᴴ A y = tr(A xᴴ y) = tr(A y xᴴ)`.
  Interpreted literally with the scalar inner product `xᴴ y`, `tr((xᴴ y) A) = (xᴴ y) tr(A) ≠ xᴴ A y`
  in dimension `2` (`lemma1_middle_literal_false`), even for positive-definite `A` and unit
  `x = y` (`lemma1_middle_literal_counterexample`). The sharp cyclic-trace repair is
  `tr(vecMulVec x* (A y))` (`quadForm_eq_trace_vecMulVec_mul`,
  `quadForm_eq_trace_replicateRow_mul`).
- Eq. `(38)` (`mainSingleColumn.tex:1361-1362`), eq. `(39)` (`eq:mean`, `1369`), and eq. `(56)`
  (`1490`) contain three minor notation typos: the unnumbered middle row (`1361`) of `(38)`
  places a stray `∑_m` outside `(Vᵀ ⊗ Uᴴ) vec H`, `(38)`/`(39)`/`(56)` write `a_rᴴ(θ_m)` (`1 × N_r`
  row) instead of column `a_r(θ_m)`, and `(38)`/`(39)`/`(56)` omit the scalar normalization
  `√(N_t N_r)` from `(2)` (and `(38)`/`(39)` omit `α_m`). The exact identities are
  `vec_channelMatrix_eq_sum_kronSteering` and `vec_measurementMatrix_channelMatrix`.
-/

public section

namespace Papers.arxiv_1907_02197

open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix

noncomputable section

/-! ### Lemma 1: Trace and Kronecker Product Identities -/

/-- Cyclic trace identity for Hermitian quadratic forms: `xᴴ A y = tr (A (y xᴴ))`. -/
theorem quadForm_eq_trace_mul_vecMulVec {n R : Type*} [Fintype n] [CommSemiring R] [Star R]
    (A : Matrix n n R) (x y : n → R) :
    star x ⬝ᵥ (A *ᵥ y) = (A * Matrix.vecMulVec y (star x)).trace := by
  rw [Matrix.trace_mul_comm, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm y,
    Matrix.dotProduct_mulVec]

/-- Trace of the outer product of `star x` and `A *ᵥ y` recovers `xᴴ A y`, giving a sharp
rank-one outer-product repair for the misordered middle expression in Lemma 1. -/
theorem quadForm_eq_trace_vecMulVec_mul {n R : Type*} [Fintype n] [CommSemiring R] [Star R]
    (A : Matrix n n R) (x y : n → R) :
    star x ⬝ᵥ (A *ᵥ y) = (Matrix.vecMulVec (star x) (A *ᵥ y)).trace :=
  (Matrix.trace_vecMulVec (star x) (A *ᵥ y)).symm

/-- Trace of the `1 × 1` matrix `xᴴ A y` equals the scalar quadratic form `star x ⬝ᵥ (A *ᵥ y)`. -/
theorem quadForm_eq_trace_replicateRow_mul {n R : Type*} [Fintype n] [CommSemiring R] [Star R]
    (A : Matrix n n R) (x y : n → R) :
    star x ⬝ᵥ (A *ᵥ y) =
      (Matrix.replicateRow (Fin 1) (star x) * (A * Matrix.replicateCol (Fin 1) y)).trace := by
  rw [Matrix.trace_fin_one, Matrix.mul_apply]
  simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum]

/-- Concrete `2 × 2` counterexample showing that the literal middle expression `tr((xᴴ y) A)`
in Lemma 1 can differ from `xᴴ A y`, even for positive-definite Hermitian `A` and unit `x = y`. -/
theorem lemma1_middle_literal_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ),
      A.PosDef ∧ star x ⬝ᵥ x = 1 ∧ x = y ∧
        ((star x ⬝ᵥ y) • A).trace ≠ star x ⬝ᵥ (A *ᵥ y) := by
  let d : Fin 2 → ℂ := ![2, 1]
  have hd : ∀ i, 0 < d i := by
    intro i; fin_cases i <;> simp [d]
  have hpd : (Matrix.diagonal d).PosDef := Matrix.posDef_diagonal_iff.mpr hd
  have hA : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal d := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d]
  refine ⟨!![2, 0; 0, 1], ![0, 1], ![0, 1], hA ▸ hpd, ?_, rfl, ?_⟩ <;>
    simp [dotProduct, Matrix.mulVec, Matrix.trace_fin_two]

/-- Refutation of the literal middle identity `tr((xᴴ y) A) = xᴴ A y` from Lemma 1 in
dimension `2`. -/
theorem lemma1_middle_literal_false :
    ¬ ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ),
      ((star x ⬝ᵥ y) • A).trace = star x ⬝ᵥ (A *ᵥ y) := by
  push Not
  rcases lemma1_middle_literal_counterexample with ⟨A, x, y, _, _, _, hne⟩
  exact ⟨A, x, y, hne⟩

/-- Mixed-product property of the Kronecker product:
`(A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D)`. -/
theorem kronecker_mul_kronecker {l m n l' m' n' R : Type*} [Fintype m] [Fintype m']
    [CommSemiring R] (A : Matrix l m R) (B : Matrix l' m' R)
    (C : Matrix m n R) (D : Matrix m' n' R) :
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

/-! ### Vectorization and Observation Mean Model -/

/-- Noiseless observation matrix `Uᴴ H V ∈ Matrix (Fin P) (Fin Q) ℂ` obtained by measuring `P`
receive combiners `U` against `Q` transmit precoders `V`. -/
def measurementMatrix {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) :
    Matrix (Fin P) (Fin Q) ℂ :=
  Uᴴ * H * V

/-- Definitional formula for `measurementMatrix`. -/
lemma measurementMatrix_def {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) :
    measurementMatrix U H V = Uᴴ * H * V := by rfl

/-- Entrywise evaluation of `measurementMatrix`. -/
@[simp]
theorem measurementMatrix_apply {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (p : Fin P) (q : Fin Q) :
    measurementMatrix U H V p q = (Uᴴ * H * V) p q := by rfl

/-- Each `(p, q)` entry of `measurementMatrix U H V` is the quadratic gain `u_pᴴ H v_q`. -/
theorem measurementMatrix_eq_dotProduct {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (p : Fin P) (q : Fin Q) :
    measurementMatrix U H V p q = star (fun i ↦ U i p) ⬝ᵥ (H *ᵥ fun j ↦ V j q) := by
  simp only [measurementMatrix_def, Matrix.mul_apply, dotProduct, Matrix.mulVec,
    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply]
  ring

/-- Kronecker measurement design matrix `A = Vᵀ ⊗ₖ Uᴴ` acting on `vec H`. -/
def measurementDesign {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) :
    Matrix (Fin Q × Fin P) (Fin N_t × Fin N_r) ℂ :=
  Vᵀ ⊗ₖ Uᴴ

/-- Definitional formula for `measurementDesign`. -/
lemma measurementDesign_def {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) :
    measurementDesign U V = Vᵀ ⊗ₖ Uᴴ := by rfl

/-- Entrywise evaluation of `measurementDesign`. -/
@[simp]
theorem measurementDesign_apply {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (V : Matrix (Fin N_t) (Fin Q) ℂ) (qp : Fin Q × Fin P) (ji : Fin N_t × Fin N_r) :
    measurementDesign U V qp ji = V ji.1 qp.1 * star (U ji.2 qp.2) := by
  simp [measurementDesign_def]

/-- Column-major vectorization identity `vec (Uᴴ H V) = (Vᵀ ⊗ₖ Uᴴ) *ᵥ vec H`. -/
theorem vec_measurementMatrix {N_t N_r P Q : ℕ} (U : Matrix (Fin N_r) (Fin P) ℂ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ) :
    Matrix.vec (measurementMatrix U H V) = measurementDesign U V *ᵥ Matrix.vec H := by
  rw [measurementMatrix_def, measurementDesign_def, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_transpose]

/-- Over a commutative semigroup, `vec (vecMulVec a b)` equals `(j, i) ↦ b j * a i`, matching
the Kronecker product `b ⊗ a` of column vectors (rather than `b ⊗ aᴴ`). -/
theorem vec_vecMulVec_eq {m n R : Type*} [CommSemigroup R] (a : m → R) (b : n → R) :
    Matrix.vec (Matrix.vecMulVec a b) = fun p : n × m ↦ b p.1 * a p.2 := by
  funext p
  exact mul_comm (a p.2) (b p.1)

/-- Vectorization of `channelMatrix` expands linearly over the `M` propagation paths. -/
theorem vec_channelMatrix (N_t N_r M : ℕ) (α : Fin M → ℂ) (θ φ : Fin M → ℝ) :
    Matrix.vec (channelMatrix N_t N_r M α θ φ) =
      ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) •
        ∑ m : Fin M, α m •
          Matrix.vec (Matrix.vecMulVec (steeringVec N_r (θ m)).ofLp
            (star (steeringVec N_t (φ m)).ofLp)) := by
  rw [channelMatrix_def, Matrix.vec_smul, Matrix.vec_sum]
  simp_rw [Matrix.vec_smul]

/-- Kronecker steering vector `a_t(φ)* ⊗ a_r(θ)` indexed by `Fin N_t × Fin N_r`. -/
def kronSteering (N_t N_r : ℕ) (φ θ : ℝ) : Fin N_t × Fin N_r → ℂ :=
  fun p ↦ star ((steeringVec N_t φ).ofLp p.1) * (steeringVec N_r θ).ofLp p.2

/-- Definitional formula for `kronSteering`. -/
lemma kronSteering_def (N_t N_r : ℕ) (φ θ : ℝ) :
    kronSteering N_t N_r φ θ =
      fun p ↦ star ((steeringVec N_t φ).ofLp p.1) * (steeringVec N_r θ).ofLp p.2 := by
  rfl

/-- Entrywise evaluation of `kronSteering`. -/
@[simp]
theorem kronSteering_apply (N_t N_r : ℕ) (φ θ : ℝ) (p : Fin N_t × Fin N_r) :
    kronSteering N_t N_r φ θ p =
      star ((steeringVec N_t φ).ofLp p.1) * (steeringVec N_r θ).ofLp p.2 := by
  rfl

/-- `kronSteering N_t N_r φ θ` agrees entrywise with the single-column Kronecker product
`replicateCol (Fin 1) (a_t(φ)*) ⊗ₖ replicateCol (Fin 1) (a_r(θ))`. -/
theorem kronSteering_eq_kronecker_replicateCol (N_t N_r : ℕ) (φ θ : ℝ)
    (p : Fin N_t × Fin N_r) :
    kronSteering N_t N_r φ θ p =
      (Matrix.replicateCol (Fin 1) (star (steeringVec N_t φ).ofLp) ⊗ₖ
        Matrix.replicateCol (Fin 1) (steeringVec N_r θ).ofLp) p (0, 0) := by
  simp [kronSteering_apply]

/-- Vectorizing the outer product `a_r(θ) a_t(φ)ᴴ` yields `a_t(φ)* ⊗ a_r(θ)`
(`kronSteering N_t N_r φ θ`), rather than `a_t(φ)* ⊗ a_r(θ)ᴴ`. -/
theorem vec_vecMulVec_steering (N_t N_r : ℕ) (φ θ : ℝ) :
    Matrix.vec (Matrix.vecMulVec (steeringVec N_r θ).ofLp
      (star (steeringVec N_t φ).ofLp)) =
      kronSteering N_t N_r φ θ := by
  rw [vec_vecMulVec_eq, kronSteering_def]
  funext p
  rfl

/-- Channel vectorization formula `vec H = √(N_t N_r) ∑_m α_m (a_t(φ_m)* ⊗ a_r(θ_m))`. -/
theorem vec_channelMatrix_eq_sum_kronSteering (N_t N_r M : ℕ) (α : Fin M → ℂ)
    (θ φ : Fin M → ℝ) :
    Matrix.vec (channelMatrix N_t N_r M α θ φ) =
      ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) •
        ∑ m : Fin M, α m • kronSteering N_t N_r (φ m) (θ m) := by
  rw [vec_channelMatrix]
  simp_rw [vec_vecMulVec_steering]

/-- Mean observation vector `vec (Uᴴ H V)` expanded across the `M` propagation paths. -/
theorem vec_measurementMatrix_channelMatrix {N_t N_r P Q M : ℕ}
    (U : Matrix (Fin N_r) (Fin P) ℂ) (V : Matrix (Fin N_t) (Fin Q) ℂ)
    (α : Fin M → ℂ) (θ φ : Fin M → ℝ) :
    Matrix.vec (measurementMatrix U (channelMatrix N_t N_r M α θ φ) V) =
      ((Real.sqrt ((N_t * N_r : ℕ) : ℝ) : ℝ) : ℂ) •
        ∑ m : Fin M, α m •
          (measurementDesign U V *ᵥ kronSteering N_t N_r (φ m) (θ m)) := by
  rw [vec_measurementMatrix, vec_channelMatrix_eq_sum_kronSteering,
    Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul]

/-! ### Complex Gaussian Observation Model and Log-Likelihood -/

/-- Isotropic complex Gaussian noise covariance matrix `σ² I_{PQ}` on `Fin Q × Fin P`. -/
def obsCovariance (P Q : ℕ) (σ_sq : ℝ) : Matrix (Fin Q × Fin P) (Fin Q × Fin P) ℂ :=
  ((σ_sq : ℂ)) • (1 : Matrix (Fin Q × Fin P) (Fin Q × Fin P) ℂ)

/-- Definitional formula for `obsCovariance`. -/
lemma obsCovariance_def (P Q : ℕ) (σ_sq : ℝ) :
    obsCovariance P Q σ_sq =
      ((σ_sq : ℂ)) • (1 : Matrix (Fin Q × Fin P) (Fin Q × Fin P) ℂ) := by rfl

/-- Entrywise evaluation of `obsCovariance`. -/
@[simp]
theorem obsCovariance_apply (P Q : ℕ) (σ_sq : ℝ) (i j : Fin Q × Fin P) :
    obsCovariance P Q σ_sq i j = if i = j then (σ_sq : ℂ) else 0 := by
  simp [obsCovariance_def, Matrix.one_apply]

/-- `obsCovariance` is Hermitian positive semidefinite whenever `0 ≤ σ_sq`. -/
theorem obsCovariance_posSemidef {P Q : ℕ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    (obsCovariance P Q σ_sq).PosSemidef := by
  have heq : obsCovariance P Q σ_sq = Matrix.diagonal fun _ ↦ (σ_sq : ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [heq]
  exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.zero_le_real.mpr hσ

/-- `obsCovariance` is Hermitian positive definite whenever `0 < σ_sq`. -/
theorem obsCovariance_posDef {P Q : ℕ} {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    (obsCovariance P Q σ_sq).PosDef := by
  have heq : obsCovariance P Q σ_sq = Matrix.diagonal fun _ ↦ (σ_sq : ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [heq]
  exact Matrix.PosDef.diagonal fun _ ↦ (Complex.real_lt_real (x := 0) (y := σ_sq)).mpr
    (by simpa using hσ)

/-- Inverse of the isotropic covariance matrix `σ² I_{PQ}` when `σ_sq ≠ 0`. -/
theorem obsCovariance_inv {P Q : ℕ} {σ_sq : ℝ} (hσ : σ_sq ≠ 0) :
    (obsCovariance P Q σ_sq)⁻¹ =
      ((σ_sq⁻¹ : ℂ)) • (1 : Matrix (Fin Q × Fin P) (Fin Q × Fin P) ℂ) := by
  apply Matrix.inv_eq_left_inv
  rw [obsCovariance_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have hmul : (σ_sq⁻¹ : ℂ) * (σ_sq : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hσ, Complex.ofReal_one]
  rw [hmul, one_smul]

/-- Determinant of the isotropic covariance matrix `σ² I_{PQ}` equals `(σ²) ^ (P * Q)`. -/
theorem obsCovariance_det (P Q : ℕ) (σ_sq : ℝ) :
    (obsCovariance P Q σ_sq).det = (σ_sq : ℂ) ^ (P * Q) := by
  rw [obsCovariance_def, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

/-- Proper complex Gaussian observation law `CN(m, σ² I_{PQ})` on `Fin Q × Fin P → ℂ`. -/
def obsLikelihoodMeasure (P Q : ℕ) (σ_sq : ℝ) (m : Fin Q × Fin P → ℂ) :
    MeasureTheory.Measure (Fin Q × Fin P → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure m (obsCovariance P Q σ_sq)

/-- Definitional formula for `obsLikelihoodMeasure`. -/
lemma obsLikelihoodMeasure_def (P Q : ℕ) (σ_sq : ℝ) (m : Fin Q × Fin P → ℂ) :
    obsLikelihoodMeasure P Q σ_sq m =
      TauCeti.Probability.properComplexGaussianMeasure m (obsCovariance P Q σ_sq) := by
  rfl

instance isProbabilityMeasure_obsLikelihoodMeasure (P Q : ℕ) (σ_sq : ℝ)
    (m : Fin Q × Fin P → ℂ) :
    MeasureTheory.IsProbabilityMeasure (obsLikelihoodMeasure P Q σ_sq m) := by
  rw [obsLikelihoodMeasure_def]
  infer_instance

/-- Density representation of `obsLikelihoodMeasure` relative to complex product Lebesgue measure
when `0 < σ_sq`. -/
theorem obsLikelihoodMeasure_eq_withDensity {P Q : ℕ} {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (m : Fin Q × Fin P → ℂ) :
    obsLikelihoodMeasure P Q σ_sq m =
      MeasureTheory.volume.withDensity
        (TauCeti.Probability.properComplexGaussianPDF m (obsCovariance P Q σ_sq)) := by
  rw [obsLikelihoodMeasure_def]
  exact TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity m
    (obsCovariance_posDef hσ)

/-- Expected value of the observation vector under `obsLikelihoodMeasure` equals the mean `m`. -/
theorem integral_id_obsLikelihoodMeasure (P Q : ℕ) (σ_sq : ℝ) (m : Fin Q × Fin P → ℂ) :
    ∫ y, y ∂obsLikelihoodMeasure P Q σ_sq m = m := by
  rw [obsLikelihoodMeasure_def, TauCeti.Probability.integral_id_properComplexGaussianMeasure]

/-- Centered coordinate covariance products `(y_i - m_i) * star (y_j - m_j)` are integrable
under `obsLikelihoodMeasure`. -/
theorem integrable_mul_conj_sub_obsLikelihoodMeasure (P Q : ℕ) (σ_sq : ℝ)
    (m : Fin Q × Fin P → ℂ) (i j : Fin Q × Fin P) :
    MeasureTheory.Integrable (fun y ↦ (y i - m i) * star (y j - m j))
      (obsLikelihoodMeasure P Q σ_sq m) := by
  rw [obsLikelihoodMeasure_def]
  exact TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure m
    (obsCovariance P Q σ_sq) i j

/-- Noise second-moment identity under `obsLikelihoodMeasure` for `0 ≤ σ_sq`:
`𝔼[(y_i - m_i) * star (y_j - m_j)] = σ² δ_{ij}`. -/
theorem integral_mul_conj_sub_obsLikelihoodMeasure {P Q : ℕ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
    (m : Fin Q × Fin P → ℂ) (i j : Fin Q × Fin P) :
    ∫ y, (y i - m i) * star (y j - m j) ∂obsLikelihoodMeasure P Q σ_sq m =
      if i = j then (σ_sq : ℂ) else 0 := by
  rw [obsLikelihoodMeasure_def,
    TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure m
      (obsCovariance_posSemidef hσ) i j,
    obsCovariance_apply]

/-- Vanishing complex pseudocovariance under `obsLikelihoodMeasure` for `0 ≤ σ_sq`. -/
theorem integral_mul_sub_obsLikelihoodMeasure {P Q : ℕ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
    (m : Fin Q × Fin P → ℂ) (i j : Fin Q × Fin P) :
    ∫ y, (y i - m i) * (y j - m j) ∂obsLikelihoodMeasure P Q σ_sq m = 0 := by
  rw [obsLikelihoodMeasure_def,
    TauCeti.Probability.integral_mul_sub_properComplexGaussianMeasure m
      (obsCovariance_posSemidef hσ) i j]

/-- Real part of the Hermitian squared norm `star v ⬝ᵥ v` equals `∑ i, ‖v i‖ ^ 2`. -/
theorem star_dotProduct_self_re_eq_sum_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, RCLike.mul_conj]
  norm_cast

/-- Complex Gaussian log-likelihood `L(y) = ln f(y | m, σ² I_{PQ})` evaluated via
`TauCeti.Probability.properComplexGaussianPDFReal`. -/
def logLikelihood (P Q : ℕ) (σ_sq : ℝ) (m y : Fin Q × Fin P → ℂ) : ℝ :=
  Real.log (TauCeti.Probability.properComplexGaussianPDFReal m (obsCovariance P Q σ_sq) y)

/-- Definitional formula for `logLikelihood`. -/
lemma logLikelihood_def (P Q : ℕ) (σ_sq : ℝ) (m y : Fin Q × Fin P → ℂ) :
    logLikelihood P Q σ_sq m y =
      Real.log
        (TauCeti.Probability.properComplexGaussianPDFReal m (obsCovariance P Q σ_sq) y) := by
  rfl

/-- Exponentiating `logLikelihood` recovers the complex Gaussian PDF when `0 < σ_sq`. -/
theorem exp_logLikelihood_eq_pdf {P Q : ℕ} {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (m y : Fin Q × Fin P → ℂ) :
    Real.exp (logLikelihood P Q σ_sq m y) =
      TauCeti.Probability.properComplexGaussianPDFReal m (obsCovariance P Q σ_sq) y := by
  rw [logLikelihood_def]
  exact Real.exp_log
    (TauCeti.Probability.properComplexGaussianPDFReal_pos m y (obsCovariance_posDef hσ))

/-- Exact complex Gaussian log-likelihood identity for `0 < σ_sq`:
`L(y) = -P Q ln (π σ²) - (1 / σ²) Re ((y - m)ᴴ (y - m))`. -/
theorem logLikelihood_eq {P Q : ℕ} {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (m y : Fin Q × Fin P → ℂ) :
    logLikelihood P Q σ_sq m y =
      -((P * Q : ℕ) : ℝ) * Real.log (Real.pi * σ_sq) -
        (1 / σ_sq) * (star (y - m) ⬝ᵥ (y - m)).re := by
  have hpos := obsCovariance_posDef (P := P) (Q := Q) hσ
  rw [logLikelihood_def,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef m y hpos,
    obsCovariance_inv hσ.ne', obsCovariance_det]
  have hquad :
      (star (y - m) ⬝ᵥ
          ((((σ_sq⁻¹ : ℂ)) • (1 : Matrix (Fin Q × Fin P) (Fin Q × Fin P) ℂ)) *ᵥ
            (y - m))).re =
        (1 / σ_sq) * (star (y - m) ⬝ᵥ (y - m)).re := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, one_div]
  have hdet :
      Real.pi ^ Fintype.card (Fin Q × Fin P) * ((σ_sq : ℂ) ^ (P * Q)).re =
        (Real.pi * σ_sq) ^ (P * Q) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm Q P,
      ← Complex.ofReal_pow, Complex.ofReal_re, mul_pow]
  rw [hquad, hdet, Real.log_div (Real.exp_pos _).ne' (by positivity),
    Real.log_exp, Real.log_pow]
  ring

/-- Complex Gaussian log-likelihood expanded in terms of coordinate squared residuals. -/
theorem logLikelihood_eq_sum_norm_sq {P Q : ℕ} {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (m y : Fin Q × Fin P → ℂ) :
    logLikelihood P Q σ_sq m y =
      -((P * Q : ℕ) : ℝ) * Real.log (Real.pi * σ_sq) -
        (1 / σ_sq) * ∑ p : Fin Q × Fin P, ‖y p - m p‖ ^ 2 := by
  rw [logLikelihood_eq hσ, star_dotProduct_self_re_eq_sum_norm_sq]
  rfl

end

end Papers.arxiv_1907_02197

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

public import CslibFrontier.Foundations.Quantum.Clifford
public import Papers.arxiv_1909_02108.CircuitQGT
public import Papers.arxiv_1909_02108.ImaginaryTimeAndCurvature

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Pauli Rotation Layers, Commuting Observables, Parameter Shift, and Circuit Witness

This module formalizes Section 2.6 and the mathematical components of Section 3 of James Stokes,
Josh Izaac, Nathan Killoran, and Giuseppe Carleo, *Quantum Natural Gradient*
(`arXiv:1909.02108`):

## Main definitions

* `Papers.arxiv_1909_02108.PauliAxis`, `Papers.arxiv_1909_02108.pauliRot`: single-qubit
  Pauli matrices (built on `Cslib.Quantum.{pauliX, pauliY, pauliZ}`) and rotation gates
  `R_P(θ) = exp(-i (θ/2) P)` (Section 2.6, Eq. (26)).
* `Papers.arxiv_1909_02108.tensorProd`, `Papers.arxiv_1909_02108.singleQubitOp`,
  `Papers.arxiv_1909_02108.pauliLayer`, `Papers.arxiv_1909_02108.pauliGenerator`,
  `Papers.arxiv_1909_02108.pauliObservableSet`: `n`-qubit tensor-product Pauli rotation layers,
  generators `K_i = (1/2) I ⊗ P_{l,i} ⊗ I`, and commuting observable set `S_l`
  (Section 2.6, Eqs. (25)–(28)).
* `Papers.arxiv_1909_02108.pauliLayerDiagUnitary`: explicit Clifford basis-change unitary
  rotating `S_l` simultaneously into the Pauli-Z computational basis (Section 3, step 3a).
* `Papers.arxiv_1909_02108.controlledZ2`, `Papers.arxiv_1909_02108.twoQubitCZCircuit`:
  concrete 2-qubit 2-layer controlled-Z variational circuit ansatz (Section 3).

## Main results

* `Papers.arxiv_1909_02108.pauliRot_eq_cos_sub_sin`,
  `Papers.arxiv_1909_02108.pauliRot_mem_unitaryGroup`,
  `Papers.arxiv_1909_02108.matCoordDeriv_pauliLayer`,
  `Papers.arxiv_1909_02108.pauliGenerator_comm`,
  `Papers.arxiv_1909_02108.pauliGenerator_mul_self`: closed-form Pauli rotations, unitarity,
  and exact generator differentiation (Section 2.6, Eqs. (25)–(27)).
* `Papers.arxiv_1909_02108.pauliObservableSet_isHermitian`,
  `Papers.arxiv_1909_02108.pauliObservableSet_comm`,
  `Papers.arxiv_1909_02108.pauliObservableSet_card`: Hermiticity, mutual commutativity, and
  exact cardinality `|S_l| = n (n + 1) / 2` (Section 2.6, Eq. (28)).
* `Papers.arxiv_1909_02108.pauliLayerDiagUnitary_conj_obs1`,
  `Papers.arxiv_1909_02108.pauliLayerDiagUnitary_conj_obs2`: simultaneous diagonalization of
  `S_l` into the Pauli-Z basis (Section 3, step 3a).
* `Papers.arxiv_1909_02108.parameter_shift_rule`: exact analytic gradient via the
  parameter-shift rule (Section 3, line 274).
* `Papers.arxiv_1909_02108.twoQubitZZ_groundState_energy`,
  `Papers.arxiv_1909_02108.twoQubitCZCircuit_witness`: exact ground-state energy `-1` for
  `Z₁ Z₂` and concrete non-vacuity witness for the layered circuit QGT (Section 3, line 277).
-/

public section

namespace Papers.arxiv_1909_02108

open scoped InnerProductSpace Matrix

/-! ### Section 2.6: Pauli Rotation Layers and Commuting Observables `S_l` -/

section PauliLayers

/-- Single-qubit Pauli axes `{σ_x, σ_y, σ_z}` (§2.6, line 232). -/
inductive PauliAxis : Type
  | X
  | Y
  | Z
  deriving DecidableEq

/-- Canonical `2 × 2` Pauli matrix for each `PauliAxis`, directly reusing
`Cslib.Quantum.{pauliX, pauliY, pauliZ}`. -/
noncomputable def PauliAxis.matrix : PauliAxis → Matrix Bool Bool ℂ
  | .X => Cslib.Quantum.pauliX
  | .Y => Cslib.Quantum.pauliY
  | .Z => Cslib.Quantum.pauliZ

/-- Every Pauli matrix is Hermitian. -/
theorem PauliAxis.isHermitian (P : PauliAxis) : P.matrix.IsHermitian := by
  cases P
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact Cslib.Quantum.pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

/-- Every Pauli matrix is involutive: `P² = 1` (§2.6, line 238). -/
theorem PauliAxis.mul_self (P : PauliAxis) : P.matrix * P.matrix = 1 := by
  cases P
  · exact Cslib.Quantum.pauliX_mul_self
  · exact Cslib.Quantum.pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

/-- Every Pauli matrix is unitary. -/
theorem PauliAxis.mem_unitaryGroup (P : PauliAxis) : P.matrix ∈ Matrix.unitaryGroup Bool ℂ := by
  cases P
  · exact Cslib.Quantum.pauliX_mem_unitaryGroup
  · exact Cslib.Quantum.pauliY_mem_unitaryGroup
  · exact Cslib.Quantum.pauliZ_mem_unitaryGroup

/-- Every Pauli matrix is traceless: `tr(P) = 0`. -/
theorem PauliAxis.trace_eq_zero (P : PauliAxis) : P.matrix.trace = 0 := by
  cases P <;> simp [PauliAxis.matrix, Matrix.trace, Cslib.Quantum.pauliX_apply,
    Cslib.Quantum.pauliY_apply, Cslib.Quantum.pauliZ_apply]

/-- Single-qubit Pauli rotation gate `R_P(θ) = exp(-i (θ/2) P)` (§2.6, Eq. (26)). -/
noncomputable def pauliRot (P : PauliAxis) (θ : ℝ) : Matrix Bool Bool ℂ :=
  NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • P.matrix)

/-- Closed-form Euler formula for any single-qubit Pauli rotation:
`R_P(θ) = cos(θ/2) I - i sin(θ/2) P`. -/
theorem pauliRot_eq_cos_sub_sin (P : PauliAxis) (θ : ℝ) :
    pauliRot P θ =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • P.matrix := by
  let e := Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
  let A : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool := e P.matrix
  have hA2 : A * A = 1 := by
    rw [← map_mul, P.mul_self, map_one]
  let B : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool := (-Complex.I) • A
  let g : ℝ → (EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) :=
    fun t ↦ (Real.cos t : ℂ) • (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) +
      (Complex.I * (Real.sin t : ℂ)) • A
  let f : ℝ → (EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) :=
    fun t ↦ NormedSpace.exp (t • B) * g t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B))
        (NormedSpace.exp (t • B) * B) t := hasDerivAt_exp_smul_const B t
    have hcos : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ)) (-(Real.sin t : ℂ)) t := by
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
      exact hc.congr_deriv (Complex.ofReal_neg _)
    have hsin : HasDerivAt (fun u : ℝ ↦ Complex.I * (Real.sin u : ℂ))
        (Complex.I * (Real.cos t : ℂ)) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)).const_mul Complex.I
    have h2 : HasDerivAt g
        ((-(Real.sin t : ℂ)) • (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) +
          (Complex.I * (Real.cos t : ℂ)) • A) t :=
      (hcos.smul_const (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool)).fun_add
        (hsin.smul_const A)
    have hprod := h1.mul h2
    convert hprod using 1
    symm
    rw [mul_assoc, ← mul_add]
    suffices h0 : B * g t +
        ((-(Real.sin t : ℂ)) • (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) +
          (Complex.I * (Real.cos t : ℂ)) • A) = 0 by
      rw [h0, mul_zero]
    simp only [B, g, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, hA2, smul_smul]
    have hI2 : Complex.I * (Real.sin t : ℂ) * (-Complex.I) = (Real.sin t : ℂ) := by
      linear_combination -(Real.sin t : ℂ) * Complex.I_mul_I
    have hIc : (Real.cos t : ℂ) * (-Complex.I) = -(Complex.I * (Real.cos t : ℂ)) := by ring
    rw [hI2, hIc, neg_smul, neg_smul]
    abel
  have hf_const : ∀ t : ℝ, f t = 1 := fun t ↦ by
    have hc := is_const_of_deriv_eq_zero (fun u ↦ (hf_deriv u).differentiableAt)
      (fun u ↦ (hf_deriv u).deriv) t 0
    have hf0 : f 0 = 1 := by simp [f, g, NormedSpace.exp_zero]
    exact hc.trans hf0
  have hright : g (θ / 2) *
      ((Real.cos (θ / 2) : ℂ) • (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • A) = 1 := by
    dsimp only [g]
    rw [mul_sub, add_mul, add_mul]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hA2, smul_smul]
    have h1 : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) =
        ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, sq]
    have h2 : (Complex.I * (Real.sin (θ / 2) : ℂ)) * (Complex.I * (Real.sin (θ / 2) : ℂ)) =
        -((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, sq]
      linear_combination (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_mul_I
    have h3 : (Real.cos (θ / 2) : ℂ) * (Complex.I * (Real.sin (θ / 2) : ℂ)) =
        (Complex.I * (Real.sin (θ / 2) : ℂ)) * (Real.cos (θ / 2) : ℂ) := by ring
    have htrig : ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) + ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    rw [h1, h2, h3, neg_smul, sub_add_eq_sub_sub, sub_neg_eq_add, add_sub_cancel_right,
      ← add_smul, htrig, one_smul]
  have hexp_clm : NormedSpace.exp ((θ / 2) • B) =
      (Real.cos (θ / 2) : ℂ) • (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • A := by
    calc
      NormedSpace.exp ((θ / 2) • B)
          = NormedSpace.exp ((θ / 2) • B) * 1 := (mul_one _).symm
      _ = NormedSpace.exp ((θ / 2) • B) *
            (g (θ / 2) *
              ((Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • A)) := by
            rw [hright]
      _ = f (θ / 2) * ((Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • A) := by
            rw [← mul_assoc]
      _ = (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • A := by
            rw [hf_const (θ / 2), one_mul]
  apply (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)).injective
  change (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)) (pauliRot P θ) =
    (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ))
      ((Real.cos (θ / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • P.matrix)
  rw [pauliRot, toEuclideanCLM_exp, map_smul, map_sub, map_smul, map_smul, map_one]
  have hsmul : (-Complex.I * ((θ / 2 : ℝ) : ℂ)) •
      (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)) P.matrix = (θ / 2) • B := by
    change (-Complex.I * ((θ / 2 : ℝ) : ℂ)) • A = (θ / 2 : ℝ) • ((-Complex.I) • A)
    rw [← algebraMap_smul ℂ (θ / 2), smul_smul]
    congr 1
    rw [Complex.coe_algebraMap]
    ring
  rw [hsmul]
  exact hexp_clm

/-- Every Pauli rotation `R_P(θ)` is unitary. -/
theorem pauliRot_mem_unitaryGroup (P : PauliAxis) (θ : ℝ) :
    pauliRot P θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, pauliRot_eq_cos_sub_sin]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, P.isHermitian.eq, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, P.mul_self,
    smul_smul]
  have h1 : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) =
      ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, sq]
  have h2 : (-Complex.I * (Real.sin (θ / 2) : ℂ)) * (Complex.I * (Real.sin (θ / 2) : ℂ)) =
      ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, sq]
    linear_combination -(Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_mul_I
  have h3 : (-Complex.I * (Real.sin (θ / 2) : ℂ)) * (Real.cos (θ / 2) : ℂ) =
      -((Real.cos (θ / 2) : ℂ) * (Complex.I * (Real.sin (θ / 2) : ℂ))) := by ring
  have htrig : ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) + ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_add, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  rw [h1, h2, h3, neg_smul]
  have hcomb :
      ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
          ((Real.cos (θ / 2) : ℂ) * (Complex.I * (Real.sin (θ / 2) : ℂ))) • P.matrix -
          (-(((Real.cos (θ / 2) : ℂ) * (Complex.I * (Real.sin (θ / 2) : ℂ))) • P.matrix) -
            ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) • 1) =
        (((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) + ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ)) • 1 := by
    rw [add_smul]; abel
  rw [hcomb, htrig, one_smul]

/-- Exact derivative of each entry of `pauliRot P θ`:
`(d/dθ) R_P(θ) = (-i (1/2) P) R_P(θ)`. -/
theorem hasDerivAt_pauliRot_apply (P : PauliAxis) (θ : ℝ) (a b : Bool) :
    HasDerivAt (fun φ : ℝ ↦ pauliRot P φ a b)
      ((((-Complex.I) • ((1 / 2 : ℂ) • P.matrix)) * pauliRot P θ) a b) θ := by
  have hfn : (fun φ : ℝ ↦ pauliRot P φ a b) = fun φ ↦
      (Real.cos (φ / 2) : ℂ) * (1 : Matrix Bool Bool ℂ) a b -
        (Complex.I * (Real.sin (φ / 2) : ℂ)) * P.matrix a b := by
    ext φ; rw [pauliRot_eq_cos_sub_sin]; simp
  rw [hfn]
  have hhalf : HasDerivAt (fun φ : ℝ ↦ φ / 2) (1 / 2 : ℝ) θ := by
    simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
  have hcos : HasDerivAt (fun φ : ℝ ↦ (Real.cos (φ / 2) : ℂ))
      (((-(Real.sin (θ / 2)) * (1 / 2) : ℝ) : ℂ)) θ := by
    have hc := (Real.hasDerivAt_cos (θ / 2)).comp θ hhalf
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hc
  have hsin : HasDerivAt (fun φ : ℝ ↦ Complex.I * (Real.sin (φ / 2) : ℂ))
      (Complex.I * (((Real.cos (θ / 2) * (1 / 2) : ℝ) : ℂ))) θ := by
    have hs := (Real.hasDerivAt_sin (θ / 2)).comp θ hhalf
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hs).const_mul Complex.I
  have htot := (hcos.mul_const ((1 : Matrix Bool Bool ℂ) a b)).fun_sub
    (hsin.mul_const (P.matrix a b))
  convert htot using 1
  rw [pauliRot_eq_cos_sub_sin]
  simp only [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, P.mul_self,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination
    (1 / 2 : ℂ) * (Real.sin (θ / 2) : ℂ) * (1 : Matrix Bool Bool ℂ) a b * Complex.I_mul_I

/-- `n`-qubit tensor product `⨂_{k=1}^n A_k` acting on computational basis states
`Fin n → Bool`. -/
def tensorProd {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ ∏ k : Fin n, A k (x k) (y k)

/-- Entry formula for `tensorProd`. -/
theorem tensorProd_apply {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    tensorProd A x y = ∏ k : Fin n, A k (x k) (y k) := by
  rfl

/-- Tensor product of identities is the `n`-qubit identity matrix. -/
theorem tensorProd_one (n : ℕ) :
    tensorProd (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  rw [tensorProd_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ k : Fin n, x k ≠ y k := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Tensor product is multiplicative: `(⨂ A_k) (⨂ B_k) = ⨂ (A_k B_k)`. -/
theorem tensorProd_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorProd A * tensorProd B = tensorProd fun k ↦ A k * B k := by
  ext x y
  rw [Matrix.mul_apply, tensorProd_apply]
  simp only [tensorProd_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun k z ↦ A k (x k) z * B k z (y k))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.prod_mul_distrib]

/-- Conjugate transpose of a tensor product is the tensor product of conjugate transposes. -/
theorem tensorProd_conjTranspose {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (tensorProd A)ᴴ = tensorProd fun k ↦ (A k)ᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, tensorProd_apply, Complex.star_def, map_prod]

/-- Tensor product of Hermitian matrices is Hermitian. -/
theorem tensorProd_isHermitian {n : ℕ} {A : Fin n → Matrix Bool Bool ℂ}
    (hA : ∀ k, (A k).IsHermitian) : (tensorProd A).IsHermitian := by
  rw [Matrix.IsHermitian, tensorProd_conjTranspose]
  congr 1; funext k; exact (hA k).eq

/-- Tensor product of unitary matrices is unitary. -/
theorem tensorProd_mem_unitaryGroup {n : ℕ} {A : Fin n → Matrix Bool Bool ℂ}
    (hA : ∀ k, A k ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorProd A ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorProd_conjTranspose,
    tensorProd_mul]
  have h1 : (fun k ↦ A k * (A k)ᴴ) = fun _ ↦ (1 : Matrix Bool Bool ℂ) := by
    ext k a b
    exact congrArg (fun M : Matrix Bool Bool ℂ ↦ M a b) (Matrix.mem_unitaryGroup_iff.mp (hA k))
  rw [h1, tensorProd_one]

/-- Trace of a tensor product equals the product of traces: `tr(⨂ A_k) = ∏ tr(A_k)`. -/
theorem trace_tensorProd {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (tensorProd A).trace = ∏ k : Fin n, (A k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorProd_apply]
  exact (Fintype.prod_sum (fun k b ↦ A k b b)).symm

/-- Single-qubit operator `I^{[1,k)} ⊗ M ⊗ I^{(k,n]}` acting on qubit `k` of an `n`-qubit
register (§2.6, Eq. (27)). -/
def singleQubitOp (n : ℕ) (k : Fin n) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorProd fun j ↦ if j = k then M else 1

/-- Two operators on the same qubit multiply inside `singleQubitOp`. -/
theorem singleQubitOp_mul_same (n : ℕ) (k : Fin n) (M N : Matrix Bool Bool ℂ) :
    singleQubitOp n k M * singleQubitOp n k N = singleQubitOp n k (M * N) := by
  rw [singleQubitOp, singleQubitOp, singleQubitOp, tensorProd_mul]
  congr 1; ext j
  split_ifs <;> simp

/-- Operators on distinct qubits `i ≠ j` commute. -/
theorem singleQubitOp_comm (n : ℕ) {i j : Fin n} (hij : i ≠ j) (M N : Matrix Bool Bool ℂ) :
    singleQubitOp n i M * singleQubitOp n j N = singleQubitOp n j N * singleQubitOp n i M := by
  rw [singleQubitOp, singleQubitOp, tensorProd_mul, tensorProd_mul]
  congr 1; ext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · simp [hki, hkj]

/-- `singleQubitOp` preserves Hermiticity. -/
theorem singleQubitOp_isHermitian (n : ℕ) (k : Fin n) {M : Matrix Bool Bool ℂ}
    (hM : M.IsHermitian) : (singleQubitOp n k M).IsHermitian :=
  tensorProd_isHermitian fun j ↦ by split_ifs; exacts [hM, Matrix.isHermitian_one]

/-- `singleQubitOp` preserves unitarity. -/
theorem singleQubitOp_mem_unitaryGroup (n : ℕ) (k : Fin n) {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    singleQubitOp n k M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  tensorProd_mem_unitaryGroup fun j ↦ by split_ifs; exacts [hM, Submonoid.one_mem _]

/-- Section 2.6, Eq. (25): tensor-product Pauli rotation layer
`V_l(θ_l) = ⨂_{k=1}^n R_{P_{l,k}}(θ_{l,k})`. -/
noncomputable def pauliLayer (n : ℕ) (axes : Fin n → PauliAxis)
    (θ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorProd fun k ↦ pauliRot (axes k) (θ.ofLp k)

/-- Every Pauli rotation layer is unitary. -/
theorem pauliLayer_mem_unitaryGroup (n : ℕ) (axes : Fin n → PauliAxis)
    (θ : EuclideanSpace ℝ (Fin n)) :
    pauliLayer n axes θ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  tensorProd_mem_unitaryGroup fun k ↦ pauliRot_mem_unitaryGroup (axes k) (θ.ofLp k)

/-- Section 2.6, Eq. (27): generator `K_i = (1/2) I^{[1,i)} ⊗ P_{l,i} ⊗ I^{(i,n]}` of a Pauli
rotation layer. -/
noncomputable def pauliGenerator (n : ℕ) (axes : Fin n → PauliAxis) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • singleQubitOp n i (axes i).matrix

/-- Each Pauli layer generator `K_i` is Hermitian. -/
theorem pauliGenerator_isHermitian (n : ℕ) (axes : Fin n → PauliAxis) (i : Fin n) :
    (pauliGenerator n axes i).IsHermitian := by
  rw [pauliGenerator, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    (singleQubitOp_isHermitian n i (axes i).isHermitian).eq]
  simp

/-- All Pauli layer generators commute: `[K_i, K_j] = 0` (§2.6, line 237). -/
theorem pauliGenerator_comm (n : ℕ) (axes : Fin n → PauliAxis) (i j : Fin n) :
    pauliGenerator n axes i * pauliGenerator n axes j =
      pauliGenerator n axes j * pauliGenerator n axes i := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [pauliGenerator, Matrix.smul_mul, Matrix.mul_smul, singleQubitOp_comm n hij]

/-- Squaring a Pauli generator yields `(1/4) I`: `K_i² = (1/4) I` (§2.6, line 238). -/
theorem pauliGenerator_mul_self (n : ℕ) (axes : Fin n → PauliAxis) (i : Fin n) :
    pauliGenerator n axes i * pauliGenerator n axes i = (1 / 4 : ℂ) • 1 := by
  rw [pauliGenerator, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    singleQubitOp_mul_same, (axes i).mul_self]
  have h1 : singleQubitOp n i (1 : Matrix Bool Bool ℂ) = 1 := by
    rw [singleQubitOp]
    convert tensorProd_one n using 1
    congr 1; funext j; split_ifs <;> rfl
  rw [h1]
  congr 1
  norm_num

/-- Entrywise differentiability of `pauliLayer n axes`. -/
theorem pauliLayer_entry_diff (n : ℕ) (axes : Fin n → PauliAxis)
    (θ : EuclideanSpace ℝ (Fin n)) (x y : Fin n → Bool) :
    DifferentiableAt ℝ (fun φ ↦ pauliLayer n axes φ x y) θ := by
  have hfn : (fun φ ↦ pauliLayer n axes φ x y) =
      fun φ ↦ ∏ k : Fin n, pauliRot (axes k) (φ.ofLp k) (x k) (y k) := rfl
  rw [hfn]
  have hfac : ∀ k : Fin n,
      DifferentiableAt ℝ (fun φ : EuclideanSpace ℝ (Fin n) ↦
        pauliRot (axes k) (φ.ofLp k) (x k) (y k)) θ := fun k ↦ by
    have hd := (hasDerivAt_pauliRot_apply (axes k) (θ.ofLp k) (x k) (y k)).differentiableAt
    exact hd.comp θ (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  suffices h : ∀ s : Finset (Fin n),
      DifferentiableAt ℝ (fun φ : EuclideanSpace ℝ (Fin n) ↦
        ∏ k ∈ s, pauliRot (axes k) (φ.ofLp k) (x k) (y k)) θ from h Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simpa only [Finset.prod_cons] using (hfac a).fun_mul ih

/-- Section 2.6, Eq. (27): exact partial derivative of a Pauli rotation layer:
`∂_i V_l(θ_l) = (-i K_i) V_l(θ_l)`. -/
theorem matCoordDeriv_pauliLayer (n : ℕ) (axes : Fin n → PauliAxis)
    (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matCoordDeriv (pauliLayer n axes) i θ =
      ((-Complex.I) • pauliGenerator n axes i) * pauliLayer n axes θ := by
  ext x y
  rw [matCoordDeriv_apply, coordDeriv_eq_fderiv]
  have hcurve : HasDerivAt (fun t : ℝ ↦ θ + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) θ).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))
    simpa only [id_eq, zero_add, one_smul] using h
  have hF0 : HasFDerivAt (fun φ ↦ pauliLayer n axes φ x y)
      (fderiv ℝ (fun φ ↦ pauliLayer n axes φ x y) θ)
      ((fun t : ℝ ↦ θ + t • EuclideanSpace.single i (1 : ℝ)) 0) := by
    dsimp only
    rw [zero_smul, add_zero]
    exact (pauliLayer_entry_diff n axes θ x y).hasFDerivAt
  have hcomp := hF0.comp_hasDerivAt 0 hcurve
  have hval : ((fun φ ↦ pauliLayer n axes φ x y) ∘
        fun t : ℝ ↦ θ + t • EuclideanSpace.single i (1 : ℝ)) =
      fun t ↦ (∏ k ∈ Finset.univ.erase i, pauliRot (axes k) (θ.ofLp k) (x k) (y k)) *
        pauliRot (axes i) (θ.ofLp i + t) (x i) (y i) := by
    ext t
    simp only [Function.comp_def, pauliLayer, tensorProd_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      simp [hki]
    · simp
  have hshift : HasDerivAt (fun t : ℝ ↦ pauliRot (axes i) (θ.ofLp i + t) (x i) (y i))
      ((((-Complex.I) • ((1 / 2 : ℂ) • (axes i).matrix)) * pauliRot (axes i) (θ.ofLp i))
        (x i) (y i)) 0 := by
    have ht : HasDerivAt (fun t : ℝ ↦ θ.ofLp i + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (θ.ofLp i)
    have hd0 : HasDerivAt (fun φ : ℝ ↦ pauliRot (axes i) φ (x i) (y i))
        ((((-Complex.I) • ((1 / 2 : ℂ) • (axes i).matrix)) * pauliRot (axes i) (θ.ofLp i))
          (x i) (y i)) (θ.ofLp i + 0) := by
      rw [add_zero]
      exact hasDerivAt_pauliRot_apply (axes i) (θ.ofLp i) (x i) (y i)
    simpa only [Function.comp_def, one_smul] using hd0.scomp 0 ht
  have hd_prod := hshift.const_mul
    (∏ k ∈ Finset.univ.erase i, pauliRot (axes k) (θ.ofLp k) (x k) (y k))
  rw [hval] at hcomp
  rw [hcomp.unique hd_prod]
  have hrhs : ((-Complex.I) • pauliGenerator n axes i) * pauliLayer n axes θ =
      tensorProd fun k ↦ if k = i then
        ((-Complex.I) • ((1 / 2 : ℂ) • (axes i).matrix)) * pauliRot (axes i) (θ.ofLp i)
      else pauliRot (axes k) (θ.ofLp k) := by
    rw [pauliGenerator, pauliLayer, Matrix.smul_mul, Matrix.smul_mul, singleQubitOp,
      tensorProd_mul]
    ext a b
    simp only [Matrix.smul_apply, tensorProd_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hlhs_erase :
        ∏ k ∈ Finset.univ.erase i,
          ((if k = i then (axes i).matrix else 1) * pauliRot (axes k) (θ.ofLp k)) (a k) (b k) =
        ∏ k ∈ Finset.univ.erase i, pauliRot (axes k) (θ.ofLp k) (a k) (b k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      simp [hki]
    have hrhs_erase :
        ∏ k ∈ Finset.univ.erase i,
          (if k = i then ((-Complex.I) • ((1 / 2 : ℂ) • (axes i).matrix)) *
            pauliRot (axes i) (θ.ofLp i) else pauliRot (axes k) (θ.ofLp k)) (a k) (b k) =
        ∏ k ∈ Finset.univ.erase i, pauliRot (axes k) (θ.ofLp k) (a k) (b k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      simp [hki]
    rw [hlhs_erase, hrhs_erase]
    simp only [↓reduceIte, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hrhs, tensorProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  simp [hki]

/-- Single-qubit Pauli observable `P_{l,i}` on `n` qubits (§2.6, Eq. (28)). -/
noncomputable def pauliObs1 (n : ℕ) (axes : Fin n → PauliAxis) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  singleQubitOp n i (axes i).matrix

/-- Two-qubit Pauli observable `P_{l,i} P_{l,j}` on `n` qubits (§2.6, Eq. (28)). -/
noncomputable def pauliObs2 (n : ℕ) (axes : Fin n → PauliAxis) (i j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliObs1 n axes i * pauliObs1 n axes j

/-- Subset-indexed Pauli string `⨂_{k ∈ S} P_{l,k}` (internal helper for cardinality). -/
private noncomputable def pauliSubsetObs (n : ℕ) (axes : Fin n → PauliAxis) (S : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorProd fun k ↦ if k ∈ S then (axes k).matrix else 1

private theorem pauliSubsetObs_mul (n : ℕ) (axes : Fin n → PauliAxis)
    (S T : Finset (Fin n)) :
    pauliSubsetObs n axes S * pauliSubsetObs n axes T =
      pauliSubsetObs n axes (symmDiff S T) := by
  rw [pauliSubsetObs, pauliSubsetObs, pauliSubsetObs, tensorProd_mul]
  congr 1; ext k
  by_cases hS : k ∈ S <;> by_cases hT : k ∈ T
  · simp [hS, hT, Finset.mem_symmDiff, (axes k).mul_self]
  · simp [hS, hT, Finset.mem_symmDiff]
  · simp [hS, hT, Finset.mem_symmDiff]
  · simp [hS, hT, Finset.mem_symmDiff]

private theorem pauliSubsetObs_injective (n : ℕ) (axes : Fin n → PauliAxis) :
    Function.Injective (pauliSubsetObs n axes) := by
  intro S T hST
  by_contra hne
  have hsd_ne : (symmDiff S T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hne (symmDiff_eq_bot.mp he)
  rcases hsd_ne with ⟨k₀, hk₀⟩
  have htr_same : (pauliSubsetObs n axes S * pauliSubsetObs n axes S).trace = (2 : ℂ) ^ n := by
    rw [pauliSubsetObs_mul, symmDiff_self, pauliSubsetObs, trace_tensorProd]
    have h1 : ∀ k : Fin n,
        ((if k ∈ (⊥ : Finset (Fin n)) then (axes k).matrix else 1)).trace = 2 := by
      intro k; simp [Matrix.trace]
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htr_diff : (pauliSubsetObs n axes S * pauliSubsetObs n axes T).trace = 0 := by
    rw [pauliSubsetObs_mul, pauliSubsetObs, trace_tensorProd]
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    simp [hk₀, (axes k₀).trace_eq_zero]
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have heq : (pauliSubsetObs n axes S * pauliSubsetObs n axes S).trace =
      (pauliSubsetObs n axes S * pauliSubsetObs n axes T).trace := by rw [hST]
  rw [htr_same, htr_diff] at heq
  exact h2n heq

/-- Section 2.6, Eq. (28): the set `S_l` of Hermitian Pauli observables required to evaluate
the `l`-th block of the QGT:
`S_l = { P_{l,i} | 1 ≤ i ≤ n } ∪ { P_{l,i} P_{l,j} | 1 ≤ i < j ≤ n }`. -/
noncomputable def pauliObservableSet (n : ℕ) (axes : Fin n → PauliAxis) :
    Finset (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  classical
  exact (Finset.univ.image (pauliObs1 n axes)) ∪
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
      fun p ↦ pauliObs2 n axes p.1 p.2)

/-- Every observable in `S_l` is Hermitian (§2.6, line 221). -/
theorem pauliObservableSet_isHermitian (n : ℕ) (axes : Fin n → PauliAxis)
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : A ∈ pauliObservableSet n axes) :
    A.IsHermitian := by
  classical
  simp only [pauliObservableSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hA
  rcases hA with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
  · exact singleQubitOp_isHermitian n i (axes i).isHermitian
  · dsimp only at hij ⊢
    rw [pauliObs2, pauliObs1, pauliObs1, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      (singleQubitOp_isHermitian n i (axes i).isHermitian).eq,
      (singleQubitOp_isHermitian n j (axes j).isHermitian).eq]
    exact singleQubitOp_comm n (ne_of_lt hij).symm _ _

/-- Every pair of observables in `S_l` commutes (§2.6, line 242). -/
theorem pauliObservableSet_comm (n : ℕ) (axes : Fin n → PauliAxis)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : A ∈ pauliObservableSet n axes) (hB : B ∈ pauliObservableSet n axes) :
    A * B = B * A := by
  classical
  have h1_eq : ∀ i, pauliObs1 n axes i = pauliSubsetObs n axes {i} := fun i ↦ by
    rw [pauliObs1, singleQubitOp, pauliSubsetObs]
    congr 1; funext k
    by_cases hki : k = i <;> simp [hki]
  have h2_eq : ∀ i j, i < j → pauliObs2 n axes i j = pauliSubsetObs n axes {i, j} :=
    fun i j hij ↦ by
      rw [pauliObs2, h1_eq, h1_eq, pauliSubsetObs_mul]
      congr 1
      ext k
      have hne : i ≠ j := ne_of_lt hij
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [Finset.mem_symmDiff, hki, hkj, hne, Ne.symm hne]
  have hmem_sub : ∀ M ∈ pauliObservableSet n axes,
      ∃ S : Finset (Fin n), M = pauliSubsetObs n axes S := by
    intro M hM
    simp only [pauliObservableSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hM
    rcases hM with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · exact ⟨{i}, h1_eq i⟩
    · exact ⟨{i, j}, h2_eq i j hij⟩
  rcases hmem_sub A hA with ⟨S, rfl⟩
  rcases hmem_sub B hB with ⟨T, rfl⟩
  rw [pauliSubsetObs_mul, pauliSubsetObs_mul, symmDiff_comm]

/-- Section 2.6, line 242: exact cardinality `|S_l| = n (n + 1) / 2`. -/
theorem pauliObservableSet_card (n : ℕ) (axes : Fin n → PauliAxis) :
    (pauliObservableSet n axes).card = n * (n + 1) / 2 := by
  classical
  have h1_eq : ∀ i, pauliObs1 n axes i = pauliSubsetObs n axes {i} := fun i ↦ by
    rw [pauliObs1, singleQubitOp, pauliSubsetObs]
    congr 1; funext k
    by_cases hki : k = i <;> simp [hki]
  have h2_eq : ∀ i j, i < j → pauliObs2 n axes i j = pauliSubsetObs n axes {i, j} :=
    fun i j hij ↦ by
      rw [pauliObs2, h1_eq, h1_eq, pauliSubsetObs_mul]
      congr 1; ext k
      have hne : i ≠ j := ne_of_lt hij
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [Finset.mem_symmDiff, hki, hkj, hne, Ne.symm hne]
  let S1 : Finset (Finset (Fin n)) := Finset.univ.image fun i : Fin n ↦ ({i} : Finset (Fin n))
  let S2 : Finset (Finset (Fin n)) :=
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
      fun p ↦ ({p.1, p.2} : Finset (Fin n))
  have hset_eq : pauliObservableSet n axes = (S1 ∪ S2).image (pauliSubsetObs n axes) := by
    ext M
    simp only [pauliObservableSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, S1, S2]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩)
      · exact ⟨{i}, Or.inl ⟨i, rfl⟩, (h1_eq i).symm⟩
      · exact ⟨{i, j}, Or.inr ⟨⟨i, j⟩, hij, rfl⟩, (h2_eq i j hij).symm⟩
    · rintro ⟨S, (⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, h1_eq i⟩
      · exact Or.inr ⟨⟨i, j⟩, hij, h2_eq i j hij⟩
  rw [hset_eq, Finset.card_image_of_injective _ (pauliSubsetObs_injective n axes)]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [S1, S2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hS1 hS2
    rcases hS1 with ⟨i, rfl⟩
    rcases hS2 with ⟨⟨a, b⟩, hab, hpair⟩
    have hc1 : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
    have hc2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hab)
    rw [hpair] at hc2
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hc1 : S1.card = n := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  have hc2 : S2.card = n.choose 2 := by
    have hS2_eq : S2 = Finset.powersetCard 2 (Finset.univ : Finset (Fin n)) := by
      ext S
      simp only [S2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · rintro ⟨⟨a, b⟩, hab, rfl⟩
        exact Finset.card_pair (ne_of_lt hab)
      · intro hcard
        rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨⟨a, b⟩, hlt, rfl⟩
        · exact ⟨⟨b, a⟩, hgt, Finset.pair_comm b a⟩
    rw [hS2_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hc1, hc2, Nat.choose_two_right]
  have h2 : n + n * (n - 1) / 2 = (2 * n + n * (n - 1)) / 2 := by omega
  rw [h2]
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    have hm : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hm]
    ring

/-! ### Section 3: Simultaneous Diagonalization, Parameter Shift, `Z₁ Z₂`, and Circuit Witness -/

/-- Single-qubit Clifford unitary rotating a Pauli axis `P ∈ {X, Y, Z}` into `Z`:
`U_Z = I`, `U_X = H`, `U_Y = H Sᴴ` (§3, step 3a, line 269). -/
noncomputable def pauliToZUnitary : PauliAxis → Matrix Bool Bool ℂ
  | .Z => 1
  | .X => ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun b c ↦ if b && c then -1 else 1
  | .Y => ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun b c ↦
      if b then (if c then Complex.I else 1) else (if c then -Complex.I else 1)

/-- Each `pauliToZUnitary P` is unitary. -/
theorem pauliToZUnitary_mem_unitaryGroup (P : PauliAxis) :
    pauliToZUnitary P ∈ Matrix.unitaryGroup Bool ℂ := by
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hconj_s2 : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  rw [Matrix.mem_unitaryGroup_iff]
  cases P
  · ext a b
    simp only [pauliToZUnitary, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.sum_bool, star_mul', Complex.star_def, hconj_s2]
    cases a <;> cases b <;> simp only [Bool.and_true, Bool.and_false, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, map_one, map_neg, mul_one, mul_neg, neg_mul, neg_neg]
    · linear_combination 2 * hsq2
    · ring
    · ring
    · linear_combination 2 * hsq2
  · ext a b
    simp only [pauliToZUnitary, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.sum_bool, star_mul', Complex.star_def, hconj_s2]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, map_one,
      map_neg, Complex.conj_I, mul_one, mul_neg, neg_mul, neg_neg]
    · linear_combination 2 * hsq2 - ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * hI
    · linear_combination ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * hI
    · linear_combination ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * hI
    · linear_combination 2 * hsq2 - ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * hI
  · simp [pauliToZUnitary]

/-- Each `pauliToZUnitary P` conjugates `P` to `Cslib.Quantum.pauliZ`:
`U_P P U_Pᴴ = Z`. -/
theorem pauliToZUnitary_conj (P : PauliAxis) :
    pauliToZUnitary P * P.matrix * (pauliToZUnitary P)ᴴ = Cslib.Quantum.pauliZ := by
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hconj_s2 : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases P
  · ext a b
    simp only [pauliToZUnitary, PauliAxis.matrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_bool, star_mul',
      Complex.star_def, hconj_s2, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply]
    cases a <;> cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.and_true,
      Bool.and_false, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, map_one, map_neg,
      mul_zero, add_zero, mul_one, mul_neg, neg_mul]
    · linear_combination 2 * hsq2
    · ring
    · ring
    · linear_combination -2 * hsq2
  · ext a b
    simp only [pauliToZUnitary, PauliAxis.matrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_bool, star_mul',
      Complex.star_def, hconj_s2, Cslib.Quantum.pauliY_apply, Cslib.Quantum.pauliZ_apply]
    cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, map_one,
      map_neg, Complex.conj_I, mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_mul, neg_neg]
    · linear_combination 2 * hsq2 - 2 * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * hI
    · ring
    · ring
    · linear_combination -2 * hsq2 + 2 * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * hI
  · simp [pauliToZUnitary, PauliAxis.matrix]

/-- Section 3, step 3a (line 269): `n`-qubit basis-change unitary rotating the entire commuting
layer observable set `S_l` simultaneously into the Pauli-Z computational basis. -/
noncomputable def pauliLayerDiagUnitary (n : ℕ) (axes : Fin n → PauliAxis) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorProd fun k ↦ pauliToZUnitary (axes k)

/-- `pauliLayerDiagUnitary n axes` is unitary. -/
theorem pauliLayerDiagUnitary_mem_unitaryGroup (n : ℕ) (axes : Fin n → PauliAxis) :
    pauliLayerDiagUnitary n axes ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  tensorProd_mem_unitaryGroup fun k ↦ pauliToZUnitary_mem_unitaryGroup (axes k)

/-- Simultaneous diagonalization of single-qubit observables `P_{l,i} ∈ S_l` into Pauli-Z
(§3, step 3a): `U_l P_{l,i} U_lᴴ = Z_i`. -/
theorem pauliLayerDiagUnitary_conj_obs1 (n : ℕ) (axes : Fin n → PauliAxis) (i : Fin n) :
    pauliLayerDiagUnitary n axes * pauliObs1 n axes i * (pauliLayerDiagUnitary n axes)ᴴ =
      singleQubitOp n i Cslib.Quantum.pauliZ := by
  rw [pauliLayerDiagUnitary, pauliObs1, singleQubitOp, singleQubitOp, tensorProd_conjTranspose,
    tensorProd_mul, tensorProd_mul]
  congr 1; funext k
  split_ifs with hki
  · subst hki; exact pauliToZUnitary_conj (axes k)
  · rw [Matrix.mul_one]
    exact Matrix.mem_unitaryGroup_iff.mp (pauliToZUnitary_mem_unitaryGroup (axes k))

/-- Simultaneous diagonalization of two-qubit observables `P_{l,i} P_{l,j} ∈ S_l` into
`Z_i Z_j` (§3, step 3a): `U_l (P_{l,i} P_{l,j}) U_lᴴ = Z_i Z_j`. -/
theorem pauliLayerDiagUnitary_conj_obs2 (n : ℕ) (axes : Fin n → PauliAxis) (i j : Fin n) :
    pauliLayerDiagUnitary n axes * pauliObs2 n axes i j * (pauliLayerDiagUnitary n axes)ᴴ =
      singleQubitOp n i Cslib.Quantum.pauliZ * singleQubitOp n j Cslib.Quantum.pauliZ := by
  let U := pauliLayerDiagUnitary n axes
  have hUU : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (pauliLayerDiagUnitary_mem_unitaryGroup n axes)
  calc
    U * pauliObs2 n axes i j * Uᴴ
        = U * (pauliObs1 n axes i * (Uᴴ * U) * pauliObs1 n axes j) * Uᴴ := by
          rw [hUU, Matrix.mul_one, pauliObs2]
    _ = (U * pauliObs1 n axes i * Uᴴ) * (U * pauliObs1 n axes j * Uᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = singleQubitOp n i Cslib.Quantum.pauliZ * singleQubitOp n j Cslib.Quantum.pauliZ := by
          rw [pauliLayerDiagUnitary_conj_obs1, pauliLayerDiagUnitary_conj_obs1]

/-- Section 3 (line 274): exact parameter-shift rule for any gate generated by a Hermitian
involution `G`: for
`f(θ) = Re ⟨(cos(θ/2) I - i sin(θ/2) G) ψ₀, H (cos(θ/2) I - i sin(θ/2) G) ψ₀⟩`,
`f'(θ) = (1/2) (f(θ + π/2) - f(θ - π/2))`. -/
theorem parameter_shift_rule {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (θ : ℝ) :
    let rot : ℝ → EuclideanSpace ℂ ι := fun φ ↦
      (Real.cos (φ / 2) : ℂ) • ψ₀ -
        (Complex.I * (Real.sin (φ / 2) : ℂ)) • (Matrix.toEuclideanLin G) ψ₀
    let f : ℝ → ℝ := fun φ ↦ (⟪rot φ, (Matrix.toEuclideanLin H) (rot φ)⟫_ℂ).re
    HasDerivAt f ((1 / 2 : ℝ) * (f (θ + Real.pi / 2) - f (θ - Real.pi / 2))) θ := by
  intro rot f
  set u := ψ₀
  set v := (Matrix.toEuclideanLin G) ψ₀
  set α : ℝ := (⟪u, (Matrix.toEuclideanLin H) u⟫_ℂ).re
  set β : ℝ := (⟪v, (Matrix.toEuclideanLin H) v⟫_ℂ).re
  set γ : ℝ := (Complex.I * ⟪v, (Matrix.toEuclideanLin H) u⟫_ℂ -
    Complex.I * ⟪u, (Matrix.toEuclideanLin H) v⟫_ℂ).re
  have hf_trig : ∀ φ : ℝ, f φ = (α + β) / 2 + ((α - β) / 2) * Real.cos φ +
      (γ / 2) * Real.sin φ := fun φ ↦ by
    have hc2 : Real.cos (φ / 2) ^ 2 = (1 + Real.cos φ) / 2 := by
      have h := Real.cos_two_mul (φ / 2)
      have h2 : 2 * (φ / 2) = φ := by ring
      rw [h2] at h; linarith
    have hs2 : Real.sin (φ / 2) ^ 2 = (1 - Real.cos φ) / 2 := by
      have h := Real.cos_sq_add_sin_sq (φ / 2)
      linarith
    have hcs : 2 * Real.sin (φ / 2) * Real.cos (φ / 2) = Real.sin φ := by
      have h := Real.sin_two_mul (φ / 2)
      have h2 : 2 * (φ / 2) = φ := by ring
      rw [h2] at h; linarith
    have hcomplex : ⟪rot φ, (Matrix.toEuclideanLin H) (rot φ)⟫_ℂ =
        ((Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) * ⟪u, (Matrix.toEuclideanLin H) u⟫_ℂ +
          ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) * ⟪v, (Matrix.toEuclideanLin H) v⟫_ℂ +
          ((Real.sin (φ / 2) * Real.cos (φ / 2) : ℝ) : ℂ) *
            (Complex.I * ⟪v, (Matrix.toEuclideanLin H) u⟫_ℂ -
              Complex.I * ⟪u, (Matrix.toEuclideanLin H) v⟫_ℂ) := by
      simp only [rot, map_sub, map_smul, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_mul]
      linear_combination
        -(Real.sin (φ / 2) : ℂ) ^ 2 * ⟪v, (Matrix.toEuclideanLin H) v⟫_ℂ * Complex.I_mul_I
    have hre : f φ = Real.cos (φ / 2) ^ 2 * α + Real.sin (φ / 2) ^ 2 * β +
        Real.sin (φ / 2) * Real.cos (φ / 2) * γ := by
      change (⟪rot φ, (Matrix.toEuclideanLin H) (rot φ)⟫_ℂ).re = _
      rw [hcomplex]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, α, β, γ]
    have hcs' : Real.sin (φ / 2) * Real.cos (φ / 2) = Real.sin φ / 2 := by linarith
    rw [hre, hc2, hs2, hcs']
    ring
  have hfn : f = fun φ ↦ (α + β) / 2 + ((α - β) / 2) * Real.cos φ + (γ / 2) * Real.sin φ :=
    funext hf_trig
  rw [hfn]
  have hd : HasDerivAt
      (fun φ ↦ (α + β) / 2 + ((α - β) / 2) * Real.cos φ + (γ / 2) * Real.sin φ)
      (-((α - β) / 2) * Real.sin θ + (γ / 2) * Real.cos θ) θ := by
    have h1 := ((Real.hasDerivAt_cos θ).const_mul ((α - β) / 2)).const_add ((α + β) / 2)
    have h2 := (Real.hasDerivAt_sin θ).const_mul (γ / 2)
    convert h1.fun_add h2 using 1
    ring
  convert hd using 1
  dsimp only
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two]
  ring

/-- Section 3 (line 277): the two-Pauli target Hamiltonian `Z₁ Z₂` on `n ≥ 2` qubits is
Hermitian and has exact ground-state energy `-1`. -/
theorem twoQubitZZ_groundState_energy {n : ℕ} (hn : 2 ≤ n) :
    let q0 : Fin n := ⟨0, by omega⟩
    let q1 : Fin n := ⟨1, by omega⟩
    let HZZ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      singleQubitOp n q0 Cslib.Quantum.pauliZ * singleQubitOp n q1 Cslib.Quantum.pauliZ
    HZZ.IsHermitian ∧
    (∀ ψ : EuclideanSpace ℂ (Fin n → Bool), ‖ψ‖ = 1 →
      -1 ≤ (⟪ψ, (Matrix.toEuclideanLin HZZ) ψ⟫_ℂ).re) ∧
    (∃ ψ : EuclideanSpace ℂ (Fin n → Bool), ‖ψ‖ = 1 ∧
      (⟪ψ, (Matrix.toEuclideanLin HZZ) ψ⟫_ℂ).re = -1) := by
  intro q0 q1 HZZ
  have hq_ne : q0 ≠ q1 := by
    intro h; have := congrArg Fin.val h; simp [q0, q1] at this
  have hH_herm : HZZ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      (singleQubitOp_isHermitian n q0 Cslib.Quantum.pauliZ_isHermitian).eq,
      (singleQubitOp_isHermitian n q1 Cslib.Quantum.pauliZ_isHermitian).eq]
    exact singleQubitOp_comm n hq_ne.symm _ _
  have hH_diag : ∀ x y : Fin n → Bool, HZZ x y =
      if x = y then ((if x q0 then (-1 : ℂ) else 1) * (if x q1 then (-1 : ℂ) else 1)) else 0 := by
    intro x y
    simp only [HZZ, singleQubitOp, tensorProd_mul, tensorProd_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have hterm : ∀ k : Fin n,
          ((if k = q0 then Cslib.Quantum.pauliZ else 1) *
            (if k = q1 then Cslib.Quantum.pauliZ else 1)) (x k) (x k) =
          if k = q0 then (if x q0 then -1 else 1)
          else if k = q1 then (if x q1 then -1 else 1) else 1 := fun k ↦ by
        by_cases hk0 : k = q0
        · subst hk0; simp [hq_ne, Cslib.Quantum.pauliZ_apply]
        · by_cases hk1 : k = q1
          · subst hk1; simp [Ne.symm hq_ne, Cslib.Quantum.pauliZ_apply]
          · simp [hk0, hk1]
      simp_rw [hterm]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q0)]
      have hq1_mem : q1 ∈ Finset.univ.erase q0 :=
        Finset.mem_erase.mpr ⟨hq_ne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase q0) _ hq1_mem]
      simp only [↓reduceIte, Ne.symm hq_ne]
      have hrest : ∏ k ∈ (Finset.univ.erase q0).erase q1,
          (if k = q0 then (if x q0 then (-1 : ℂ) else 1)
            else if k = q1 then (if x q1 then -1 else 1) else 1) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hk1 : k ≠ q1 := Finset.ne_of_mem_erase hk
        have hk0 : k ≠ q0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [hk0, hk1]
      rw [hrest, mul_one]
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ k : Fin n, x k ≠ y k := by
        by_contra h; push Not at h; exact hxy (funext h)
      rcases hex with ⟨k, hk⟩
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      by_cases hk0 : k = q0
      · subst hk0; simp [hq_ne, Cslib.Quantum.pauliZ_apply, hk]
      · by_cases hk1 : k = q1
        · subst hk1; simp [Ne.symm hq_ne, Cslib.Quantum.pauliZ_apply, hk]
        · simp [hk0, hk1, hk]
  have hinner_eq : ∀ ψ : EuclideanSpace ℂ (Fin n → Bool),
      (⟪ψ, (Matrix.toEuclideanLin HZZ) ψ⟫_ℂ).re =
        ∑ x : Fin n → Bool,
          ((if x q0 then (-1 : ℝ) else 1) * (if x q1 then (-1 : ℝ) else 1)) * ‖ψ.ofLp x‖ ^ 2 := by
    intro ψ
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, Pi.star_apply]
    have hrow : ∀ x : Fin n → Bool,
        (∑ y : Fin n → Bool, HZZ x y * ψ.ofLp y) * star (ψ.ofLp x) =
          (((if x q0 then (-1 : ℝ) else 1) * (if x q1 then (-1 : ℝ) else 1) *
            ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) :=
      fun x ↦ by
        rw [Finset.sum_eq_single x]
        · rw [hH_diag x x]
          simp only [↓reduceIte]
          have hnorm : ψ.ofLp x * star (ψ.ofLp x) = ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
          have hsign : ((if x q0 then (-1 : ℂ) else 1) * (if x q1 then (-1 : ℂ) else 1)) =
              (((if x q0 then (-1 : ℝ) else 1) * (if x q1 then (-1 : ℝ) else 1) : ℝ) : ℂ) := by
            cases x q0 <;> cases x q1 <;> norm_num
          rw [hsign, mul_assoc, hnorm, ← Complex.ofReal_mul]
        · intro y _ hyx
          rw [hH_diag x y]
          simp only [hyx.symm, ↓reduceIte, zero_mul]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
    simp_rw [hrow]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  refine ⟨hH_herm, ?_, ?_⟩
  · intro ψ hψ
    rw [hinner_eq ψ]
    have hsum_norm : ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
      have hsq : ‖ψ‖ ^ 2 = ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [← hsq, hψ, one_pow]
    calc
      (-1 : ℝ) = ∑ x : Fin n → Bool, (-1 : ℝ) * ‖ψ.ofLp x‖ ^ 2 := by
            rw [← Finset.mul_sum, hsum_norm, mul_one]
      _ ≤ ∑ x : Fin n → Bool,
            ((if x q0 then (-1 : ℝ) else 1) * (if x q1 then (-1 : ℝ) else 1)) * ‖ψ.ofLp x‖ ^ 2 := by
            refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            cases x q0 <;> cases x q1 <;> norm_num
  · let x0 : Fin n → Bool := fun k ↦ k = q1
    refine ⟨EuclideanSpace.single x0 (1 : ℂ), by simp, ?_⟩
    rw [hinner_eq]
    rw [Finset.sum_eq_single x0]
    · simp [x0, q0, q1, hq_ne]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ x0)).elim

/-- Two-qubit controlled-Z entangling gate `CZ` on `Fin 2 → Bool` (§3, line 277). -/
def controlledZ2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x 0 && x 1 then -1 else 1

/-- `controlledZ2` is unitary. -/
theorem controlledZ2_mem_unitaryGroup :
    controlledZ2 ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  simp only [controlledZ2, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Pi.star_apply, Complex.star_def]
    cases x 0 <;> cases x 1 <;> simp
  · simp [hxy]

/-- Concrete 2-qubit 2-layer ansatz of Section 3 (line 277): fixed initial layer
`R_y(π/4) ⊗ R_y(π/4)`, parametric Pauli rotation layer `V₀(θ₀) = R_X(θ_{0,0}) ⊗ R_Y(θ_{0,1})`,
controlled-Z entangling layer `CZ`, and second Pauli layer
`V₁(θ₁) = R_Z(θ_{1,0}) ⊗ R_X(θ_{1,1})`. -/
noncomputable def twoQubitCZCircuit : LayeredCircuit (Fin 2 → Bool) 2 where
  layerDim _ := 2
  W l := if l = 0 then tensorProd fun _ ↦ pauliRot .Y (Real.pi / 4) else controlledZ2
  hW l := by
    split_ifs
    · exact tensorProd_mem_unitaryGroup fun _ ↦ pauliRot_mem_unitaryGroup .Y (Real.pi / 4)
    · exact controlledZ2_mem_unitaryGroup
  V l := if l = 0 then pauliLayer 2 ![.X, .Y] else pauliLayer 2 ![.Z, .X]
  hV l θl := by
    split_ifs <;> exact pauliLayer_mem_unitaryGroup 2 _ θl

/-- Each layer of `twoQubitCZCircuit` has 2 variational parameters. -/
theorem twoQubitCZCircuit_layerDim (l : Fin 2) : twoQubitCZCircuit.layerDim l = 2 := by
  rfl

/-- Non-vacuity witness for Sections 2.4–2.6 and Section 3: on `twoQubitCZCircuit` with
`|00⟩`, the observable set `S₀` has exact cardinality `2 * 3 / 2 = 3`, and at `θ = 0` the
`(0, 0)` diagonal Fubini-Study metric entry is strictly positive (`g^{(0)}_{00} = 1/8 > 0`). -/
theorem twoQubitCZCircuit_witness :
    (pauliObservableSet 2 ![PauliAxis.X, PauliAxis.Y]).card = 3 ∧
    fubiniStudyMetric
      (fullCircuitState twoQubitCZCircuit
        (EuclideanSpace.single (fun _ : Fin 2 ↦ false) (1 : ℂ)))
      0 ⟨0, ⟨0, by rw [twoQubitCZCircuit_layerDim]; omega⟩⟩
      ⟨0, ⟨0, by rw [twoQubitCZCircuit_layerDim]; omega⟩⟩ = 1 / 8 := by
  refine ⟨by rw [pauliObservableSet_card], ?_⟩
  let ψ₀ : EuclideanSpace ℂ (Fin 2 → Bool) :=
    EuclideanSpace.single (fun _ : Fin 2 ↦ false) (1 : ℂ)
  have hV_diff : ∀ k : Fin 2, ∀ r s : Fin 2 → Bool,
      DifferentiableAt ℝ (fun φ ↦ twoQubitCZCircuit.V k φ r s)
        (layerSlice twoQubitCZCircuit k 0) := fun k r s ↦ by
    dsimp only [twoQubitCZCircuit]
    split_ifs <;> exact pauliLayer_entry_diff 2 _ _ r s
  let i0 : Fin (twoQubitCZCircuit.layerDim 0) := ⟨0, by rw [twoQubitCZCircuit_layerDim]; omega⟩
  let K0 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := pauliGenerator 2 ![.X, .Y] 0
  have hK0_herm : K0.IsHermitian := pauliGenerator_isHermitian 2 ![.X, .Y] 0
  have hK0_deriv : matCoordDeriv (twoQubitCZCircuit.V 0) i0 (layerSlice twoQubitCZCircuit 0 0) =
      ((-Complex.I) • K0) * twoQubitCZCircuit.V 0 (layerSlice twoQubitCZCircuit 0 0) :=
    matCoordDeriv_pauliLayer 2 ![.X, .Y] _ 0
  rw [fubiniStudyMetric_layer_diag twoQubitCZCircuit ψ₀ hV_diff 0 i0 K0 hK0_herm hK0_deriv]
  have hK0_sq : K0 * K0 = (1 / 4 : ℂ) • 1 := pauliGenerator_mul_self 2 ![.X, .Y] 0
  have hψ_norm : ‖layerState twoQubitCZCircuit ψ₀ 0 0‖ = 1 :=
    norm_layerState_eq_one twoQubitCZCircuit (by simp [ψ₀]) 0 0
  have hterm1 : (⟪layerState twoQubitCZCircuit ψ₀ 0 0,
      (Matrix.toEuclideanLin (K0 * K0)) (layerState twoQubitCZCircuit ψ₀ 0 0)⟫_ℂ).re = 1 / 4 := by
    rw [hK0_sq, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hψ_norm]
    norm_num
  have hterm2 : (⟪layerState twoQubitCZCircuit ψ₀ 0 0,
      (Matrix.toEuclideanLin K0) (layerState twoQubitCZCircuit ψ₀ 0 0)⟫_ℂ).re =
      Real.sqrt 2 / 4 := by
    let U0 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
      tensorProd fun _ : Fin 2 ↦ pauliRot .Y (Real.pi / 4)
    have hV0_zero : pauliLayer 2 ![.X, .Y] 0 = 1 := by
      dsimp only [pauliLayer]
      have hrot : ∀ k : Fin 2,
          pauliRot (![PauliAxis.X, PauliAxis.Y] k) ((0 : EuclideanSpace ℝ (Fin 2)).ofLp k) = 1 :=
        fun k ↦ by
          change pauliRot (![PauliAxis.X, PauliAxis.Y] k) 0 = 1
          rw [pauliRot_eq_cos_sub_sin]
          simp
      simp_rw [hrot]
      exact tensorProd_one 2
    have hstate : layerState twoQubitCZCircuit ψ₀ 0 0 = (Matrix.toEuclideanLin U0) ψ₀ := by
      have h0 := layerState_zero twoQubitCZCircuit ψ₀ 0 (by decide : 0 < 2)
      change layerState twoQubitCZCircuit ψ₀ 0 ⟨0, by decide⟩ = _
      rw [h0]
      apply congrArg (fun M ↦ (Matrix.toEuclideanLin M) ψ₀)
      change twoQubitCZCircuit.V 0 (layerSlice twoQubitCZCircuit 0 0) * twoQubitCZCircuit.W 0 = U0
      rw [map_zero]
      change pauliLayer 2 ![PauliAxis.X, PauliAxis.Y] (0 : EuclideanSpace ℝ (Fin 2)) * U0 = U0
      rw [hV0_zero, Matrix.one_mul]
    rw [hstate]
    have hpull : ⟪(Matrix.toEuclideanLin U0) ψ₀,
        (Matrix.toEuclideanLin K0) ((Matrix.toEuclideanLin U0) ψ₀)⟫_ℂ =
        (U0ᴴ * K0 * U0) (fun _ ↦ false) (fun _ ↦ false) := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [ψ₀, dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        Pi.star_apply]
      rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ false)]
      · have h1 : (EuclideanSpace.single (fun _ : Fin 2 ↦ false) (1 : ℂ)).ofLp
            (fun _ : Fin 2 ↦ false) = 1 := by simp
        rw [h1, star_one, mul_one]
        rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ false)]
        · rw [h1, mul_one]
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hpull]
    have hmat : U0ᴴ * K0 * U0 =
        (1 / 2 : ℂ) • tensorProd fun k : Fin 2 ↦
          if k = 0 then (pauliRot .Y (Real.pi / 4))ᴴ * Cslib.Quantum.pauliX *
            pauliRot .Y (Real.pi / 4)
          else 1 := by
      dsimp only [K0, U0]
      rw [pauliGenerator, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [singleQubitOp, tensorProd_conjTranspose, tensorProd_mul, tensorProd_mul]
      congr 1; funext k
      by_cases hk : k = 0
      · subst hk; simp [PauliAxis.matrix]
      · simp only [hk, ↓reduceIte, Matrix.mul_one]
        exact Matrix.mem_unitaryGroup_iff'.mp (pauliRot_mem_unitaryGroup .Y (Real.pi / 4))
    rw [hmat, Matrix.smul_apply, tensorProd_apply, Fin.prod_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.isValue, ↓reduceIte, h10, Matrix.one_apply_eq, mul_one, smul_eq_mul]
    have h1q : ((pauliRot .Y (Real.pi / 4))ᴴ * Cslib.Quantum.pauliX *
        pauliRot .Y (Real.pi / 4)) false false = (Real.sin (Real.pi / 4) : ℂ) := by
      rw [pauliRot_eq_cos_sub_sin]
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        PauliAxis.matrix, Cslib.Quantum.pauliY_isHermitian.eq, star_mul', Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.sum_bool, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
        Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        mul_zero, add_zero, mul_one]
      have hsin2 : 2 * Real.sin (Real.pi / 4 / 2) * Real.cos (Real.pi / 4 / 2) =
          Real.sin (Real.pi / 4) := by
        have h := Real.sin_two_mul (Real.pi / 4 / 2)
        have h2 : 2 * (Real.pi / 4 / 2) = Real.pi / 4 := by ring
        rw [h2] at h; linarith
      have hsin2c : (2 : ℂ) * (Real.sin (Real.pi / 4 / 2) : ℂ) *
          (Real.cos (Real.pi / 4 / 2) : ℂ) = (Real.sin (Real.pi / 4) : ℂ) := by
        exact_mod_cast hsin2
      linear_combination
        hsin2c -
          2 * (Real.sin (Real.pi / 4 / 2) : ℂ) * (Real.cos (Real.pi / 4 / 2) : ℂ) *
            Complex.I_mul_I
    rw [h1q, Real.sin_pi_div_four]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hterm1, hterm2]
  have hsq : (Real.sqrt 2 / 4) ^ 2 = 1 / 8 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

end PauliLayers

end Papers.arxiv_1909_02108

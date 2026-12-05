module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, "Forging
   quantum data: classically defeating an IQP-based quantum test", arXiv:1912.05547,
   https://arxiv.org/abs/1912.05547, DOI: https://doi.org/10.22331/q-2023-09-11-1107. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_1912_05547.QuadraticResidueCode

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# X-programs, IQP Hamiltonians, and the quantum strategy (Section 2, Fact 2.1)

This module formalizes binary `X`-programs, their embedded submatrices `P_x` and `P_{d, e}`,
the commuting Pauli-`X` Hamiltonian
`H_P = ∑_i ∏_j X^{P_{ij}}` (Eq. `eq:hamiltonian`, `main.tex:170-172`), its Hadamard
diagonalization, the unitary IQP evolution `exp (i θ H_P) |0^n⟩` and its computational-basis
measurement distribution `iqpMeasurementPMF`, and proves **Fact 2.1 (Quantum strategy)**
(`main.tex:210-226`): when `P_s` is a generator matrix for a binary quadratic residue code up
to row permutation, measuring `exp (i H_P π / 8) |0^n⟩` in the `Z` basis yields a bitstring
`x` orthogonal to `s` over `ZMod 2` with probability exactly `cos (π / 8) ^ 2` (`≈ 0.8535...`).
-/

public section

namespace Papers.arxiv_1912_05547

open Matrix Cslib.Quantum Cslib.BitString
open scoped ENNReal

/-! ### Converting between `ZMod 2` and `Bool` (`Cslib.BitString`) -/

/-- Convert a scalar in `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (a : ZMod 2) : Bool :=
  decide (a = 1)

/-- Convert a `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Coordinatewise conversion from `ι → ZMod 2` to `ι → Bool`. -/
def zmod2VecToBool {ι : Type*} (v : ι → ZMod 2) : ι → Bool :=
  fun i ↦ zmod2ToBool (v i)

/-- Coordinatewise conversion from `ι → Bool` to `ι → ZMod 2`. -/
def boolVecToZMod2 {ι : Type*} (v : ι → Bool) : ι → ZMod 2 :=
  fun i ↦ boolToZMod2 (v i)

@[simp]
theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by rfl

@[simp]
theorem zmod2ToBool_one : zmod2ToBool 1 = true := by rfl

@[simp]
theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl

@[simp]
theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl

@[simp]
theorem boolToZMod2_zmod2ToBool (a : ZMod 2) : boolToZMod2 (zmod2ToBool a) = a := by
  fin_cases a <;> rfl

@[simp]
theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

@[simp]
theorem boolVecToZMod2_zmod2VecToBool {ι : Type*} (v : ι → ZMod 2) :
    boolVecToZMod2 (zmod2VecToBool v) = v :=
  funext fun i ↦ boolToZMod2_zmod2ToBool (v i)

@[simp]
theorem zmod2VecToBool_boolVecToZMod2 {ι : Type*} (v : ι → Bool) :
    zmod2VecToBool (boolVecToZMod2 v) = v :=
  funext fun i ↦ zmod2ToBool_boolToZMod2 (v i)

/-- The canonical bijection between `ι → ZMod 2` and `ι → Bool`. -/
def vecZMod2EquivBool (ι : Type*) : (ι → ZMod 2) ≃ (ι → Bool) where
  toFun := zmod2VecToBool
  invFun := boolVecToZMod2
  left_inv := boolVecToZMod2_zmod2VecToBool
  right_inv := zmod2VecToBool_boolVecToZMod2

theorem zmod2ToBool_add (a b : ZMod 2) : zmod2ToBool (a + b) = zmod2ToBool a + zmod2ToBool b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem zmod2ToBool_mul (a b : ZMod 2) : zmod2ToBool (a * b) = zmod2ToBool a * zmod2ToBool b := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2ToBool_eq_false_iff (a : ZMod 2) : zmod2ToBool a = false ↔ a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

theorem zmod2ToBool_eq_true_iff (a : ZMod 2) : zmod2ToBool a = true ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

theorem zmod2ToBool_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    zmod2ToBool (u ⬝ᵥ v) = zmod2VecToBool u ⬝ᵥ zmod2VecToBool v := by
  classical
  simp only [dotProduct]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zmod2ToBool_zero]
    rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, zmod2ToBool_add, zmod2ToBool_mul, ih]
    rfl

theorem boolToZMod2_dotProduct {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    boolToZMod2 (a ⬝ᵥ b) = boolVecToZMod2 a ⬝ᵥ boolVecToZMod2 b := by
  have h := zmod2ToBool_dotProduct (boolVecToZMod2 a) (boolVecToZMod2 b)
  rw [zmod2VecToBool_boolVecToZMod2, zmod2VecToBool_boolVecToZMod2] at h
  rw [← h, boolToZMod2_zmod2ToBool]

/-! ### Embedded submatrices `P_x` and `P_{d, e}` -/

/-- The submatrix `P_x` obtained by retaining only the rows of `P` not orthogonal to `x`
over `ZMod 2` (`main.tex:189-191`). -/
def submatrixByVec {ρ ι : Type*} [Fintype ι] (P : Matrix ρ ι (ZMod 2)) (x : ι → ZMod 2) :
    Matrix {r : ρ // P r ⬝ᵥ x = 1} ι (ZMod 2) :=
  fun r j ↦ P r.1 j

/-- The submatrix `P_{d, e}` obtained by retaining only the rows of `P` not orthogonal to `d`
and not orthogonal to `e` over `ZMod 2` (`main.tex:231-233`). -/
def submatrixByTwoVecs {ρ ι : Type*} [Fintype ι] (P : Matrix ρ ι (ZMod 2))
    (d e : ι → ZMod 2) :
    Matrix {r : ρ // P r ⬝ᵥ d = 1 ∧ P r ⬝ᵥ e = 1} ι (ZMod 2) :=
  fun r j ↦ P r.1 j

/-- An `X`-program `P` embeds a binary quadratic residue code at secret vector `s` if `P_s` is
a generator matrix for a binary QR code up to row permutation (`main.tex:213-216`). -/
def HasEmbeddedQRCode {ρ ι : Type*} [Fintype ι]
    (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2) : Prop :=
  IsQRCodeMatrix (submatrixByVec P s)

/-- An `X`-program `P` has a unique embedded binary quadratic residue code submatrix at `s`
(`main.tex:357-360`). -/
def HasUniqueEmbeddedQRCode {ρ ι : Type*} [Fintype ι]
    (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2) : Prop :=
  HasEmbeddedQRCode P s ∧ ∀ s', HasEmbeddedQRCode P s' → s' = s

@[simp]
theorem submatrixByVec_apply {ρ ι : Type*} [Fintype ι] (P : Matrix ρ ι (ZMod 2))
    (x : ι → ZMod 2) (r : {r : ρ // P r ⬝ᵥ x = 1}) (j : ι) :
    submatrixByVec P x r j = P r.1 j := by rfl

theorem submatrixByVec_row {ρ ι : Type*} [Fintype ι] (P : Matrix ρ ι (ZMod 2))
    (x : ι → ZMod 2) (r : {r : ρ // P r ⬝ᵥ x = 1}) :
    (submatrixByVec P x).row r = P.row r.1 := by rfl

@[simp]
theorem submatrixByTwoVecs_apply {ρ ι : Type*} [Fintype ι] (P : Matrix ρ ι (ZMod 2))
    (d e : ι → ZMod 2) (r : {r : ρ // P r ⬝ᵥ d = 1 ∧ P r ⬝ᵥ e = 1}) (j : ι) :
    submatrixByTwoVecs P d e r j = P r.1 j := by rfl

theorem submatrixByVec_mulVec_apply {ρ ι : Type*} [Fintype ι] (P : Matrix ρ ι (ZMod 2))
    (x d : ι → ZMod 2) (r : {r : ρ // P r ⬝ᵥ x = 1}) :
    (submatrixByVec P x *ᵥ d) r = P r.1 ⬝ᵥ d := by rfl

/-- Semantic characterization of `HasEmbeddedQRCode`. -/
theorem hasEmbeddedQRCode_iff {ρ ι : Type*} [Fintype ι]
    (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2) :
    HasEmbeddedQRCode P s ↔ IsQRCodeMatrix (submatrixByVec P s) := Iff.rfl

/-- Semantic characterization of `HasUniqueEmbeddedQRCode`. -/
theorem hasUniqueEmbeddedQRCode_iff {ρ ι : Type*} [Fintype ι]
    (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2) :
    HasUniqueEmbeddedQRCode P s ↔ HasEmbeddedQRCode P s ∧ ∀ s', HasEmbeddedQRCode P s' → s' = s :=
  Iff.rfl

/-! ### The `X`-program Hamiltonian and `n`-qubit Hadamard diagonalization -/

/-- The `n`-qubit Walsh–Hadamard matrix `H^{⊗ n}` with entries `2^{-n/2} (-1)^{y · z}`. -/
noncomputable def hadamardMatrix (ι : Type*) [Fintype ι] :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  fun y z ↦ (((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) * (signVal (y ⬝ᵥ z) : ℂ)

section Quantum

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

/-- The `X`-program Hamiltonian `H_P = ∑_i ∏_j X^{P_{ij}}` (Eq. `eq:hamiltonian`,
`main.tex:170-172`), built directly from `Cslib.Quantum.pauliXPow`. -/
def xProgramHamiltonian (P : Matrix ρ ι (ZMod 2)) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  ∑ r : ρ, pauliXPow (zmod2VecToBool (P r))

/-- The `X`-program Hamiltonian `H_P` is Hermitian. -/
theorem xProgramHamiltonian_isHermitian (P : Matrix ρ ι (ZMod 2)) :
    (xProgramHamiltonian P).IsHermitian := by
  classical
  rw [Matrix.IsHermitian, xProgramHamiltonian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun r _ ↦ pauliXPow_isHermitian _

/-- The Walsh–Hadamard matrix is Hermitian. -/
theorem hadamardMatrix_isHermitian : (hadamardMatrix ι).IsHermitian := by
  ext y z
  simp only [conjTranspose_apply, hadamardMatrix, star_mul', Complex.star_def,
    Complex.conj_ofReal, dotProduct_comm z y]

private lemma inv_sqrt_two_pow_mul_self (n : ℕ) :
    (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      ((2 : ℂ) ^ n)⁻¹ := by
  have hsq : ((Real.sqrt (2 ^ n))⁻¹ : ℝ) * ((Real.sqrt (2 ^ n))⁻¹ : ℝ) = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hsqc : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast hsq
  simpa only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] using hsqc

variable [DecidableEq ι]

/-- The Walsh–Hadamard matrix is an involution (`H^{⊗ n} H^{⊗ n} = I`). -/
theorem hadamardMatrix_mul_self : hadamardMatrix ι * hadamardMatrix ι = 1 := by
  ext y z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ w : ι → Bool, hadamardMatrix ι y w * hadamardMatrix ι w z =
        ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
          ((∑ w : ι → Bool, signVal (y ⬝ᵥ w) * signVal (z ⬝ᵥ w) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [hadamardMatrix, dotProduct_comm w z]
    calc
      (((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) * (signVal (y ⬝ᵥ w) : ℂ) *
          ((((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) * (signVal (z ⬝ᵥ w) : ℂ))
          = ((((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ)) *
              ((signVal (y ⬝ᵥ w) : ℂ) * (signVal (z ⬝ᵥ w) : ℂ)) := by ring
      _ = ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
            ((signVal (y ⬝ᵥ w) : ℂ) * (signVal (z ⬝ᵥ w) : ℂ)) := by
            rw [inv_sqrt_two_pow_mul_self]
      _ = _ := by ring
  rw [hsum, sum_signVal_dotProduct_mul_signVal_dotProduct]
  have hpos : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
  split_ifs with h
  · push_cast
    exact inv_mul_cancel₀ hpos
  · simp

/-- The Walsh–Hadamard matrix is invertible, with inverse equal to itself. -/
theorem isUnit_hadamardMatrix : IsUnit (hadamardMatrix ι) :=
  isUnit_iff_exists_inv.mpr ⟨hadamardMatrix ι, hadamardMatrix_mul_self⟩

/-- The matrix inverse of `hadamardMatrix ι` is `hadamardMatrix ι`. -/
theorem hadamardMatrix_inv : (hadamardMatrix ι)⁻¹ = hadamardMatrix ι :=
  Matrix.inv_eq_right_inv hadamardMatrix_mul_self

/-- Conjugating a Pauli-`X` string by `H^{⊗ n}` produces the corresponding Pauli-`Z` string. -/
theorem hadamardMatrix_conj_pauliXPow (a : ι → Bool) :
    hadamardMatrix ι * pauliXPow a * hadamardMatrix ι = pauliZPow a := by
  ext y z
  rw [Matrix.mul_assoc, Matrix.mul_apply, pauliZPow_apply]
  have hXmul (w : ι → Bool) :
      (pauliXPow a * hadamardMatrix ι) w z = hadamardMatrix ι (w + a) z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (w + a) (fun u _ hu ↦ by
      rw [pauliXPow_apply, ite_eq_right (fun h ↦ hu h), zero_mul]) (by simp)]
    rw [pauliXPow_apply, ite_eq_left rfl, one_mul]
  simp_rw [hXmul]
  have hsum :
      ∑ w : ι → Bool, hadamardMatrix ι y w * hadamardMatrix ι (w + a) z =
        ((2 : ℂ) ^ Fintype.card ι)⁻¹ * (signVal (a ⬝ᵥ z) : ℂ) *
          ((∑ w : ι → Bool, signVal (y ⬝ᵥ w) * signVal (z ⬝ᵥ w) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hdot : signVal ((w + a) ⬝ᵥ z) = signVal (z ⬝ᵥ w) * signVal (a ⬝ᵥ z) := by
      rw [add_dotProduct, dotProduct_comm w z]
      exact signVal_xor (z ⬝ᵥ w) (a ⬝ᵥ z)
    simp only [hadamardMatrix, hdot, Complex.ofReal_mul]
    calc
      (((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) * (signVal (y ⬝ᵥ w) : ℂ) *
          ((((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
            ((signVal (z ⬝ᵥ w) : ℂ) * (signVal (a ⬝ᵥ z) : ℂ)))
          = ((((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ)) *
              (signVal (a ⬝ᵥ z) : ℂ) *
              ((signVal (y ⬝ᵥ w) : ℂ) * (signVal (z ⬝ᵥ w) : ℂ)) := by ring
      _ = ((2 : ℂ) ^ Fintype.card ι)⁻¹ * (signVal (a ⬝ᵥ z) : ℂ) *
            ((signVal (y ⬝ᵥ w) : ℂ) * (signVal (z ⬝ᵥ w) : ℂ)) := by
            rw [inv_sqrt_two_pow_mul_self]
      _ = _ := by ring
  rw [hsum, sum_signVal_dotProduct_mul_signVal_dotProduct]
  have hpos : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
  split_ifs with h
  · push_cast
    field_simp [hpos]
  · simp

/-- Conjugating a Pauli-`Z` string by `H^{⊗ n}` produces the corresponding Pauli-`X` string. -/
theorem hadamardMatrix_conj_pauliZPow (a : ι → Bool) :
    hadamardMatrix ι * pauliZPow a * hadamardMatrix ι = pauliXPow a := by
  calc
    hadamardMatrix ι * pauliZPow a * hadamardMatrix ι
        = hadamardMatrix ι * (hadamardMatrix ι * pauliXPow a * hadamardMatrix ι) *
            hadamardMatrix ι := by rw [hadamardMatrix_conj_pauliXPow]
    _ = (hadamardMatrix ι * hadamardMatrix ι) * pauliXPow a *
          (hadamardMatrix ι * hadamardMatrix ι) := by simp only [Matrix.mul_assoc]
    _ = pauliXPow a := by rw [hadamardMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- The eigenvalue `λ_P(d) = ∑_r (-1)^{P_r · d}` of `H_P` on the Hadamard basis state `H^{⊗ n} |d⟩`.
-/
def xProgramEigenvalue (P : Matrix ρ ι (ZMod 2)) (d : ι → Bool) : ℝ :=
  ∑ r : ρ, signVal (zmod2VecToBool (P r) ⬝ᵥ d)

/-- `H^{⊗ n} H_P H^{⊗ n}` is diagonal with entries `xProgramEigenvalue P d`. -/
theorem hadamardMatrix_conj_xProgramHamiltonian (P : Matrix ρ ι (ZMod 2)) :
    hadamardMatrix ι * xProgramHamiltonian P * hadamardMatrix ι =
      diagonal fun d ↦ (xProgramEigenvalue P d : ℂ) := by
  rw [xProgramHamiltonian, Matrix.mul_sum, Matrix.sum_mul]
  have hterm :
      ∑ r : ρ, hadamardMatrix ι * pauliXPow (zmod2VecToBool (P r)) * hadamardMatrix ι =
        ∑ r : ρ, pauliZPow (zmod2VecToBool (P r)) :=
    Finset.sum_congr rfl fun r _ ↦ hadamardMatrix_conj_pauliXPow _
  rw [hterm]
  ext y z
  simp only [Matrix.sum_apply, pauliZPow_apply, diagonal_apply, xProgramEigenvalue]
  split_ifs with h
  · subst h
    push_cast
    rfl
  · simp

/-! ### Unitary IQP evolution, state vector, and Born-rule `PMF` -/

/-- The unitary evolution operator `exp (i θ H_P)` of an `X`-program `P` at action `θ`. -/
noncomputable def iqpUnitary (P : Matrix ρ ι (ZMod 2)) (θ : ℝ) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • xProgramHamiltonian P)

/-- The `n`-qubit IQP state `exp (i θ H_P) |0^{⊗ n}⟩`. -/
noncomputable def iqpState (P : Matrix ρ ι (ZMod 2)) (θ : ℝ) : (ι → Bool) → ℂ :=
  iqpUnitary P θ *ᵥ Pi.single (0 : ι → Bool) (1 : ℂ)

private lemma exp_pi_apply {m : Type*} (v : m → ℂ) (d : m) :
    NormedSpace.exp v d = Complex.exp (v d) := by
  rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
  have hsum : Summable (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ • v ^ n)) := by
    rw [Pi.summable]
    intro i
    have hi : Summable (fun n : ℕ ↦ v i ^ n / (n.factorial : ℂ)) :=
      NormedSpace.expSeries_div_summable (v i)
    refine hi.congr fun n ↦ ?_
    simp only [Pi.smul_apply, Pi.pow_apply, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast,
      div_eq_inv_mul, mul_comm]
  have heval := hsum.hasSum.map (Pi.evalAddMonoidHom (fun _ : m ↦ ℂ) d) (continuous_apply d)
  simpa only [Function.comp_apply, Pi.evalAddMonoidHom_apply, Pi.smul_apply, Pi.pow_apply] using
    heval.tsum_eq.symm

/-- Exact diagonalization of `exp (i θ H_P)` in the Walsh–Hadamard basis. -/
theorem iqpUnitary_eq_hadamard_conj (P : Matrix ρ ι (ZMod 2)) (θ : ℝ) :
    iqpUnitary P θ =
      hadamardMatrix ι *
        diagonal (fun d ↦ Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ))) *
        hadamardMatrix ι := by
  have hconj_H :
      (Complex.I * (θ : ℂ)) • xProgramHamiltonian P =
        hadamardMatrix ι *
          diagonal (fun d ↦ Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ)) *
          (hadamardMatrix ι)⁻¹ := by
    rw [hadamardMatrix_inv]
    have hdiag :
        diagonal (fun d ↦ Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ)) =
          (Complex.I * (θ : ℂ)) •
            (hadamardMatrix ι * xProgramHamiltonian P * hadamardMatrix ι) := by
      rw [hadamardMatrix_conj_xProgramHamiltonian]
      ext y z
      simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      xProgramHamiltonian P
          = (hadamardMatrix ι * hadamardMatrix ι) * xProgramHamiltonian P *
              (hadamardMatrix ι * hadamardMatrix ι) := by
            rw [hadamardMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]
      _ = hadamardMatrix ι * (hadamardMatrix ι * xProgramHamiltonian P * hadamardMatrix ι) *
            hadamardMatrix ι := by simp only [Matrix.mul_assoc]
  rw [iqpUnitary, hconj_H, Matrix.exp_conj _ _ isUnit_hadamardMatrix, Matrix.exp_diagonal,
    hadamardMatrix_inv]
  have hpi :
      NormedSpace.exp (fun d : ι → Bool ↦ Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ)) =
        fun d ↦ Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ)) :=
    funext fun d ↦ exp_pi_apply _ d
  rw [hpi]

/-- Exact amplitude of `H^{⊗ n} |ψ⟩` in the Hadamard basis. -/
theorem hadamardMatrix_mulVec_iqpState (P : Matrix ρ ι (ZMod 2)) (θ : ℝ) (d : ι → Bool) :
    (hadamardMatrix ι *ᵥ iqpState P θ) d =
      (((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ)) := by
  have hmul : hadamardMatrix ι *ᵥ iqpState P θ =
      (diagonal (fun w ↦ Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P w : ℂ))) *
        hadamardMatrix ι) *ᵥ Pi.single (0 : ι → Bool) (1 : ℂ) := by
    rw [iqpState, Matrix.mulVec_mulVec, iqpUnitary_eq_hadamard_conj]
    simp only [← Matrix.mul_assoc, hadamardMatrix_mul_self, Matrix.one_mul]
  rw [hmul, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec_single_one]
  have h0 : signVal (0 : Bool) = 1 := signVal_false
  have hcol : hadamardMatrix ι d 0 = (((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
    simp [hadamardMatrix, h0]
  rw [Matrix.col_apply, hcol, mul_comm]

/-- The squared amplitudes of `iqpState P θ` sum to `1` (Born rule normalization). -/
theorem sum_normSq_iqpState (P : Matrix ρ ι (ZMod 2)) (θ : ℝ) :
    ∑ x : ι → Bool, Complex.normSq (iqpState P θ x) = 1 := by
  let φ : (ι → Bool) → ℂ := hadamardMatrix ι *ᵥ iqpState P θ
  have hψ : iqpState P θ = hadamardMatrix ι *ᵥ φ := by
    simp only [φ, Matrix.mulVec_mulVec, hadamardMatrix_mul_self, Matrix.one_mulVec]
  have hHstar (x d : ι → Bool) : star (hadamardMatrix ι x d) = hadamardMatrix ι d x := by
    have := congrFun (congrFun hadamardMatrix_isHermitian d) x
    simpa [conjTranspose_apply] using this
  have hcomplex :
      ((∑ x : ι → Bool, Complex.normSq (iqpState P θ x) : ℝ) : ℂ) =
        ∑ d : ι → Bool, star (φ d) * φ d := by
    calc
      ((∑ x : ι → Bool, Complex.normSq (iqpState P θ x) : ℝ) : ℂ)
          = ∑ x : ι → Bool, star (iqpState P θ x) * iqpState P θ x := by
            push_cast
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
      _ = ∑ x : ι → Bool, ∑ d₁ : ι → Bool, ∑ d₂ : ι → Bool,
            star (φ d₁) * φ d₂ * (hadamardMatrix ι d₁ x * hadamardMatrix ι x d₂) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hψ]
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
            rw [hHstar]
            ring
      _ = ∑ d₁ : ι → Bool, ∑ d₂ : ι → Bool,
            star (φ d₁) * φ d₂ *
              ∑ x : ι → Bool, hadamardMatrix ι d₁ x * hadamardMatrix ι x d₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₂ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ d : ι → Bool, star (φ d) * φ d := by
            refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
            have hmul (d₂ : ι → Bool) :
                ∑ x : ι → Bool, hadamardMatrix ι d₁ x * hadamardMatrix ι x d₂ =
                  if d₁ = d₂ then 1 else 0 := by
              have := congrFun (congrFun hadamardMatrix_mul_self d₁) d₂
              simpa [Matrix.mul_apply, Matrix.one_apply] using this
            simp only [hmul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte]
  have hrhs : ∑ d : ι → Bool, star (φ d) * φ d = (1 : ℂ) := by
    have hterm (d : ι → Bool) : star (φ d) * φ d = ((2 : ℂ) ^ Fintype.card ι)⁻¹ := by
      have hφd := hadamardMatrix_mulVec_iqpState P θ d
      change star ((hadamardMatrix ι *ᵥ iqpState P θ) d) * (hadamardMatrix ι *ᵥ iqpState P θ) d = _
      rw [hφd, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hexp :
          starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ))) *
            Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ)) = 1 := by
        have harg :
            Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ) =
              ((θ * xProgramEigenvalue P d : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, mul_comm, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
        norm_num
      calc
        (((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
            starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ))) *
            ((((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ)))
            = ((((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
                (((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ)) *
              (starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ))) *
                Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ))) := by ring
        _ = ((2 : ℂ) ^ Fintype.card ι)⁻¹ := by
              rw [inv_sqrt_two_pow_mul_self, hexp, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul]
    have hpos : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    exact mul_inv_cancel₀ hpos
  rw [hrhs] at hcomplex
  exact_mod_cast hcomplex

/-- The computational-basis (`Z`-basis) measurement distribution of `exp (i θ H_P) |0^{⊗ n}⟩`. -/
noncomputable def iqpMeasurementPMF (P : Matrix ρ ι (ZMod 2)) (θ : ℝ) : PMF (ι → Bool) :=
  ⟨fun x ↦ ENNReal.ofReal (Complex.normSq (iqpState P θ x)), by
    have hsum : ∑ x : ι → Bool, ENNReal.ofReal (Complex.normSq (iqpState P θ x)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ Complex.normSq_nonneg _),
        sum_normSq_iqpState, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

@[simp]
theorem iqpMeasurementPMF_apply (P : Matrix ρ ι (ZMod 2)) (θ : ℝ) (x : ι → Bool) :
    iqpMeasurementPMF P θ x = ENNReal.ofReal (Complex.normSq (iqpState P θ x)) := by rfl

/-! ### General Shepherd–Bremner bias formula and Fact 2.1 (Quantum strategy) -/

omit [DecidableEq ι] in
/-- Eigenvalue difference along a shift by `s`: rows orthogonal to `s` cancel, leaving
`2 (|P_s| - 2 wt(P_s d))`. -/
theorem xProgramEigenvalue_sub_shift (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2) (d : ι → Bool) :
    xProgramEigenvalue P d - xProgramEigenvalue P (d + zmod2VecToBool s) =
      2 * ((Fintype.card {r : ρ // P r ⬝ᵥ s = 1} : ℝ) -
        2 * (hammingNorm (submatrixByVec P s *ᵥ boolVecToZMod2 d) : ℝ)) := by
  classical
  simp only [xProgramEigenvalue, ← Finset.sum_sub_distrib]
  have hterm (r : ρ) :
      signVal (zmod2VecToBool (P r) ⬝ᵥ d) -
          signVal (zmod2VecToBool (P r) ⬝ᵥ (d + zmod2VecToBool s)) =
        if P r ⬝ᵥ s = 1 then 2 * signVal (zmod2VecToBool (P r) ⬝ᵥ d) else 0 := by
    have hdot :
        zmod2VecToBool (P r) ⬝ᵥ (d + zmod2VecToBool s) =
          ((zmod2VecToBool (P r) ⬝ᵥ d) ^^ (zmod2ToBool (P r ⬝ᵥ s))) := by
      rw [dotProduct_add, zmod2ToBool_dotProduct]
      rfl
    rw [hdot, signVal_xor]
    have hval : P r ⬝ᵥ s = 0 ∨ P r ⬝ᵥ s = 1 := by
      generalize P r ⬝ᵥ s = a
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hval with h0 | h1
    · simp [h0, signVal_false]
    · simp [h1, signVal_true]
      ring
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  have hsub :
      ∑ r ∈ Finset.univ.filter (fun r : ρ ↦ P r ⬝ᵥ s = 1),
          signVal (zmod2VecToBool (P r) ⬝ᵥ d) =
        ∑ r : {r : ρ // P r ⬝ᵥ s = 1}, signVal (zmod2VecToBool (P r.1) ⬝ᵥ d) :=
    Finset.sum_subtype (Finset.univ.filter fun r : ρ ↦ P r ⬝ᵥ s = 1)
      (fun _ ↦ by simp) (fun r ↦ signVal (zmod2VecToBool (P r) ⬝ᵥ d))
  rw [hsub]
  have hbit (r : {r : ρ // P r ⬝ᵥ s = 1}) :
      signVal (zmod2VecToBool (P r.1) ⬝ᵥ d) =
        1 - 2 * (if (submatrixByVec P s *ᵥ boolVecToZMod2 d) r ≠ 0 then (1 : ℝ) else 0) := by
    rw [signVal_eq_one_sub_two_mul_bitVal]
    congr 2
    have hconv : zmod2VecToBool (P r.1) ⬝ᵥ d =
        zmod2ToBool ((submatrixByVec P s *ᵥ boolVecToZMod2 d) r) := by
      rw [submatrixByVec_mulVec_apply, zmod2ToBool_dotProduct, zmod2VecToBool_boolVecToZMod2]
    rw [hconv]
    rcases zmod2_eq_zero_or_one ((submatrixByVec P s *ᵥ boolVecToZMod2 d) r) with h0 | h1
    · simp [h0, bitVal_false]
    · simp [h1, bitVal_true]
  simp_rw [hbit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum]
  congr 2
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> simp

/-- General Shepherd–Bremner expectation identity for `⟨ψ | Z^s | ψ⟩`:
`∑_x (-1)^{x · s} |ψ(x)|² = 2^{-n} ∑_d cos(2 θ (|P_s| - 2 wt(P_s d)))`. -/
theorem sum_signVal_mul_normSq_iqpState (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2) (θ : ℝ) :
    ∑ x : ι → Bool, signVal (x ⬝ᵥ zmod2VecToBool s) * Complex.normSq (iqpState P θ x) =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ d : ι → Bool,
          Real.cos (2 * θ * ((Fintype.card {r : ρ // P r ⬝ᵥ s = 1} : ℝ) -
            2 * (hammingNorm (submatrixByVec P s *ᵥ boolVecToZMod2 d) : ℝ))) := by
  let a : ι → Bool := zmod2VecToBool s
  let φ : (ι → Bool) → ℂ := hadamardMatrix ι *ᵥ iqpState P θ
  have hψ : iqpState P θ = hadamardMatrix ι *ᵥ φ := by
    simp only [φ, Matrix.mulVec_mulVec, hadamardMatrix_mul_self, Matrix.one_mulVec]
  have hHstar (x d : ι → Bool) : star (hadamardMatrix ι x d) = hadamardMatrix ι d x := by
    have := congrFun (congrFun hadamardMatrix_isHermitian d) x
    simpa [conjTranspose_apply] using this
  have hHZH (d₁ d₂ : ι → Bool) :
      (hadamardMatrix ι * pauliZPow a * hadamardMatrix ι) d₁ d₂ =
        ∑ x : ι → Bool,
          hadamardMatrix ι d₁ x * (signVal (a ⬝ᵥ x) : ℂ) * hadamardMatrix ι x d₂ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [Matrix.mul_apply, Finset.sum_eq_single x (fun u _ hu ↦ by
      rw [pauliZPow_apply, ite_eq_right hu, mul_zero]) (by simp)]
    rw [pauliZPow_apply, ite_eq_left rfl]
  have hcomplex :
      ((∑ x : ι → Bool, signVal (x ⬝ᵥ a) * Complex.normSq (iqpState P θ x) : ℝ) : ℂ) =
        ∑ d : ι → Bool, star (φ d) * φ (d + a) := by
    calc
      ((∑ x : ι → Bool, signVal (x ⬝ᵥ a) * Complex.normSq (iqpState P θ x) : ℝ) : ℂ)
          = ∑ x : ι → Bool, (signVal (a ⬝ᵥ x) : ℂ) * (star (iqpState P θ x) * iqpState P θ x) := by
            push_cast
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [dotProduct_comm x a, Complex.star_def, mul_comm (starRingEnd ℂ _),
              Complex.mul_conj]
      _ = ∑ x : ι → Bool, ∑ d₁ : ι → Bool, ∑ d₂ : ι → Bool,
            star (φ d₁) * φ d₂ *
              (hadamardMatrix ι d₁ x * (signVal (a ⬝ᵥ x) : ℂ) * hadamardMatrix ι x d₂) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hψ]
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
            rw [hHstar]
            ring
      _ = ∑ d₁ : ι → Bool, ∑ d₂ : ι → Bool,
            star (φ d₁) * φ d₂ *
              (hadamardMatrix ι * pauliZPow a * hadamardMatrix ι) d₁ d₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
            rw [hHZH, Finset.mul_sum]
      _ = ∑ d : ι → Bool, star (φ d) * φ (d + a) := by
            refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
            simp only [hadamardMatrix_conj_pauliZPow, pauliXPow_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hre := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re] at hre
  rw [hre, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hφ₁ := hadamardMatrix_mulVec_iqpState P θ d
  have hφ₂ := hadamardMatrix_mulVec_iqpState P θ (d + a)
  change (star ((hadamardMatrix ι *ᵥ iqpState P θ) d) *
      (hadamardMatrix ι *ᵥ iqpState P θ) (d + a)).re = _
  rw [hφ₁, hφ₂, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hexp_conj :
      starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ))) =
        Complex.exp (-(Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hprod :
      (((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
          starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ))) *
          ((((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P (d + a) : ℂ))) =
        ((((2 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) *
          Complex.exp (((θ * (xProgramEigenvalue P (d + a) - xProgramEigenvalue P d) : ℝ) : ℂ) *
            Complex.I) := by
    rw [hexp_conj]
    calc
      (((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ))) *
          ((((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P (d + a) : ℂ)))
          = ((((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (2 ^ Fintype.card ι))⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (-(Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ))) *
              Complex.exp (Complex.I * (θ : ℂ) * (xProgramEigenvalue P (d + a) : ℂ))) := by ring
      _ = ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
            Complex.exp (-(Complex.I * (θ : ℂ) * (xProgramEigenvalue P d : ℂ)) +
              Complex.I * (θ : ℂ) * (xProgramEigenvalue P (d + a) : ℂ)) := by
            rw [inv_sqrt_two_pow_mul_self, ← Complex.exp_add]
      _ = _ := by
            push_cast
            congr 2
            ring
  rw [hprod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]
  have hcos :
      Real.cos (θ * (xProgramEigenvalue P (d + a) - xProgramEigenvalue P d)) =
        Real.cos (θ * (xProgramEigenvalue P d - xProgramEigenvalue P (d + a))) := by
    rw [← Real.cos_neg]
    congr 1
    ring
  rw [hcos, xProgramEigenvalue_sub_shift P s d]
  congr 2
  ring

/-- General orthogonality probability formula for an `X`-program `P` at action `θ`. -/
theorem sum_normSq_iqpState_orth (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2) (θ : ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : ι → Bool ↦ boolVecToZMod2 x ⬝ᵥ s = 0),
        Complex.normSq (iqpState P θ x) =
      1 / 2 + (2 * (2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ d : ι → Bool,
          Real.cos (2 * θ * ((Fintype.card {r : ρ // P r ⬝ᵥ s = 1} : ℝ) -
            2 * (hammingNorm (submatrixByVec P s *ᵥ boolVecToZMod2 d) : ℝ))) := by
  have htot := sum_normSq_iqpState P θ
  have hbias := sum_signVal_mul_normSq_iqpState P s θ
  have hsplit :
      ∑ x ∈ Finset.univ.filter (fun x : ι → Bool ↦ boolVecToZMod2 x ⬝ᵥ s = 0),
          Complex.normSq (iqpState P θ x) =
        (∑ x : ι → Bool, Complex.normSq (iqpState P θ x) +
          ∑ x : ι → Bool, signVal (x ⬝ᵥ zmod2VecToBool s) * Complex.normSq (iqpState P θ x)) /
          2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hdot : x ⬝ᵥ zmod2VecToBool s = zmod2ToBool (boolVecToZMod2 x ⬝ᵥ s) := by
      rw [zmod2ToBool_dotProduct, zmod2VecToBool_boolVecToZMod2]
    rw [hdot]
    have hcases : boolVecToZMod2 x ⬝ᵥ s = 0 ∨ boolVecToZMod2 x ⬝ᵥ s = 1 := by
      generalize boolVecToZMod2 x ⬝ᵥ s = u
      fin_cases u
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with h0 | h1
    · simp [h0, signVal_false]
    · simp [h1, signVal_true]
  rw [hsplit, htot, hbias]
  ring

private lemma cos_pi_div_four_mul_of_mod_eight_and_mod_four {q w : ℕ}
    (hq : q % 8 = 7) (hw : w % 4 = 0 ∨ w % 4 = 3) :
    Real.cos (2 * (Real.pi / 8) * ((q : ℝ) - 2 * (w : ℝ))) = Real.cos (Real.pi / 4) := by
  have hq_eq : (q : ℝ) = 8 * ((q / 8 : ℕ) : ℝ) + 7 := by
    exact_mod_cast (show q = 8 * (q / 8) + 7 by omega)
  rcases hw with hw0 | hw3
  · have hw_eq : (w : ℝ) = 4 * ((w / 4 : ℕ) : ℝ) := by
      exact_mod_cast (show w = 4 * (w / 4) by omega)
    let k : ℤ := (q / 8 : ℕ) - (w / 4 : ℕ) + 1
    have harg :
        2 * (Real.pi / 8) * ((q : ℝ) - 2 * (w : ℝ)) = -(Real.pi / 4) + k * (2 * Real.pi) := by
      rw [hq_eq, hw_eq]
      simp only [k, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  · have hw_eq : (w : ℝ) = 4 * ((w / 4 : ℕ) : ℝ) + 3 := by
      exact_mod_cast (show w = 4 * (w / 4) + 3 by omega)
    let k : ℤ := (q / 8 : ℕ) - (w / 4 : ℕ)
    have harg :
        2 * (Real.pi / 8) * ((q : ℝ) - 2 * (w : ℝ)) = Real.pi / 4 + k * (2 * Real.pi) := by
      rw [hq_eq, hw_eq]
      simp only [k, Int.cast_sub, Int.cast_natCast]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]

/-- **Fact 2.1 (Quantum strategy)** (`main.tex:210-226`): for any `X`-program `P` with an
embedded quadratic residue code submatrix `P_s`, measuring `exp (i H_P π / 8) |0^{⊗ n}⟩` in the
`Z` basis yields a bitstring orthogonal to `s` with probability `cos (π / 8) ^ 2`. -/
theorem quantum_strategy_prob (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (hQR : HasEmbeddedQRCode P s) :
    ∑ x ∈ Finset.univ.filter (fun x : ι → Bool ↦ boolVecToZMod2 x ⬝ᵥ s = 0),
        Complex.normSq (iqpState P (Real.pi / 8) x) = Real.cos (Real.pi / 8) ^ 2 := by
  rw [sum_normSq_iqpState_orth]
  have hq8 : Fintype.card {r : ρ // P r ⬝ᵥ s = 1} % 8 = 7 :=
    card_mod_eight_of_isQRCodeMatrix hQR
  have hterm (d : ι → Bool) :
      Real.cos (2 * (Real.pi / 8) * ((Fintype.card {r : ρ // P r ⬝ᵥ s = 1} : ℝ) -
        2 * (hammingNorm (submatrixByVec P s *ᵥ boolVecToZMod2 d) : ℝ))) =
      Real.cos (Real.pi / 4) :=
    cos_pi_div_four_mul_of_mod_eight_and_mod_four hq8 (hammingNorm_mulVec_mod_four hQR _)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul]
  rw [Real.cos_pi_div_four, Real.cos_sq_pi_div_eight]
  have hpos : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
  push_cast
  field_simp [hpos]
  ring

/-- **Fact 2.1 (Quantum strategy, `PMF` form)** (`main.tex:210-226`): the probability under
`iqpMeasurementPMF P (π / 8)` of sampling a bitstring `x` orthogonal to `s` is `cos (π / 8) ^ 2`.
-/
theorem quantum_strategy_pmf_prob (P : Matrix ρ ι (ZMod 2)) (s : ι → ZMod 2)
    (hQR : HasEmbeddedQRCode P s) :
    (iqpMeasurementPMF P (Real.pi / 8)).toOuterMeasure
        {x : ι → Bool | boolVecToZMod2 x ⬝ᵥ s = 0} =
      ENNReal.ofReal (Real.cos (Real.pi / 8) ^ 2) := by
  rw [PMF.toOuterMeasure_apply_fintype, ← quantum_strategy_prob P s hQR,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _), Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : boolVecToZMod2 x ⬝ᵥ s = 0
  · simp [Set.indicator_of_mem, hx]
  · simp [Set.indicator_of_notMem, hx]

/-- Numerical verification of Eq. (2.2) (`cos (π / 8) ^ 2 ≈ 0.85...`) and its strict gap above
the classical `3 / 4` strategy (`main.tex:221`). -/
theorem cos_pi_div_eight_sq_bounds :
    (3 / 4 : ℝ) < Real.cos (Real.pi / 8) ^ 2 ∧
      (85 / 100 : ℝ) < Real.cos (Real.pi / 8) ^ 2 ∧
      Real.cos (Real.pi / 8) ^ 2 < (86 / 100 : ℝ) := by
  rw [Real.cos_sq_pi_div_eight]
  have h1 : (14 / 10 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt 2 < (144 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨by linarith, by linarith, by linarith⟩

end Quantum

end Papers.arxiv_1912_05547

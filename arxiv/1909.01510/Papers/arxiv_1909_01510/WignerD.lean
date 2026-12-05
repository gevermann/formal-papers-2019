module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuohui Zhang, "Intertwining Operator for
   $Sp(4,\mathbb{R})$ and Orthogonal Polynomials", arXiv:1909.01510 (arXiv:1909.01510v1),
   https://arxiv.org/abs/1909.01510v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Basic

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Wigner $D$-Matrices, $\mathfrak{u}(2)$ Regular Actions, and $V^j \otimes V^1$ Clebsch-Gordan

This module formalizes Appendix A and the Pauli conjugation identities of Zhuohui Zhang,
*Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials* (`arXiv:1909.01510v1`).

## Main declarations

* Pauli matrices and $\mathfrak{u}(2)$ generators: `pauliSigma`, `u2Gen`, `u2OneParam`, `u2Euler`,
  `u2Euler_coe_apply`, `u2_comm1_lie`, `u2_comm1_group`, `u2_comm2_lie`, `u2_comm2_group`.
* Spin-charge weights and $U(2)$ irreps: `IsSpinCharge`, `IsWeight`, `weightFinset`, `wignerNormC`,
  `u2Irrep`, `u2Irrep_isUnitary`, `wignerSmallD`, `wignerD`, `wignerD_u2Euler`,
  `wignerD_u2Euler_theta_zero`.

## Source correspondence

* `Sp4.tex` (`arXiv:1909.01510v1`):
  - Appendix A (, lines 1866-1944): `pauliSigma`, `u2Gen`, `u2Euler`, `u2Irrep`, `wignerSmallD`,
    `wignerD`.
  - Section 6.2 (`lines 1175-1208`): `u2_comm1_lie`, `u2_comm1_group`,
    `u2_comm2_lie`, `u2_comm2_group`, and
    `u2OneParam_one_neg_three_pi_div_two_eq_u2Euler`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_01510

open Complex Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator Nat

/-! ### 1. Pauli Matrices, $\mathfrak{u}(2)$ Generators, and Euler Angles -/

section PauliAndU2

/-- The four Pauli matrices $\sigma_0, \sigma_1, \sigma_2, \sigma_3 \in M_2(\mathbb{C})$. -/
def pauliSigma (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k with
  | 0 => Matrix.of ![![1, 0], ![0, 1]]
  | 1 => Matrix.of ![![0, 1], ![1, 0]]
  | 2 => Matrix.of ![![0, -I], ![I, 0]]
  | 3 => Matrix.of ![![1, 0], ![0, -1]]

/-- Definitional expansion of `pauliSigma`. -/
theorem pauliSigma_def (k : Fin 4) :
    pauliSigma k = match k with
      | 0 => Matrix.of ![![1, 0], ![0, 1]]
      | 1 => Matrix.of ![![0, 1], ![1, 0]]
      | 2 => Matrix.of ![![0, -I], ![I, 0]]
      | 3 => Matrix.of ![![1, 0], ![0, -1]] := (rfl)

@[simp, grind =] theorem pauliSigma_zero : pauliSigma 0 = Matrix.of ![![1, 0], ![0, 1]] := (rfl)
@[simp, grind =] theorem pauliSigma_one : pauliSigma 1 = Matrix.of ![![0, 1], ![1, 0]] := (rfl)
@[simp, grind =] theorem pauliSigma_two : pauliSigma 2 = Matrix.of ![![0, -I], ![I, 0]] := (rfl)
@[simp, grind =] theorem pauliSigma_three : pauliSigma 3 = Matrix.of ![![1, 0], ![0, -1]] := (rfl)

/-- The $\mathfrak{u}(2)$ Lie algebra generators $\gamma_k = \frac{i}{2}\sigma_k$. -/
def u2Gen (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (I / 2) • pauliSigma k

/-- Definitional expansion of `u2Gen`. -/
theorem u2Gen_def (k : Fin 4) : u2Gen k = (I / 2) • pauliSigma k := (rfl)

@[simp, grind =] theorem u2Gen_apply (k : Fin 4) (i j : Fin 2) :
    u2Gen k i j = (I / 2) * pauliSigma k i j := (rfl)

private lemma pauliSigma_sq (k : Fin 4) : pauliSigma k ^ 2 = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every $\mathfrak{u}(2)$ generator $\gamma_k$ is skew-Hermitian: $\gamma_k^* = -\gamma_k$. -/
theorem u2Gen_conjTranspose (k : Fin 4) : (u2Gen k)ᴴ = -u2Gen k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [u2Gen_def, star_div₀] <;> ring

/-- $\gamma_0$ commutes with every generator $\gamma_k$. -/
theorem u2Gen_comm_zero (k : Fin 4) : u2Gen 0 * u2Gen k - u2Gen k * u2Gen 0 = 0 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Commutation relation $[\gamma_1, \gamma_2] = -\gamma_3$. -/
theorem u2Gen_comm_one_two : u2Gen 1 * u2Gen 2 - u2Gen 2 * u2Gen 1 = -u2Gen 3 := by
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [hI3] <;> ring

/-- Commutation relation $[\gamma_2, \gamma_3] = -\gamma_1$. -/
theorem u2Gen_comm_two_three : u2Gen 2 * u2Gen 3 - u2Gen 3 * u2Gen 2 = -u2Gen 1 := by
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [hI3] <;> ring

/-- Commutation relation $[\gamma_3, \gamma_1] = -\gamma_2$. -/
theorem u2Gen_comm_three_one : u2Gen 3 * u2Gen 1 - u2Gen 1 * u2Gen 3 = -u2Gen 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The exponential of any real multiple of a skew-Hermitian matrix is unitary. -/
theorem exp_mem_unitaryGroup_of_skewHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : Xᴴ = -X) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • X) ∈ Matrix.unitaryGroup n ℂ := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  have hmem : (t : ℂ) • X ∈ skewAdjoint (Matrix n n ℂ) := by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, hX]; simp
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hmem

/-- One-parameter subgroup $t \mapsto \exp(t \gamma_k)$ in $U(2)$. -/
def u2OneParam (k : Fin 4) (t : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨NormedSpace.exp ((t : ℂ) • u2Gen k),
    exp_mem_unitaryGroup_of_skewHermitian (u2Gen_conjTranspose k) t⟩

/-- Definitional expansion of `u2OneParam`. -/
theorem u2OneParam_def (k : Fin 4) (t : ℝ) :
    u2OneParam k t = ⟨NormedSpace.exp ((t : ℂ) • u2Gen k),
      exp_mem_unitaryGroup_of_skewHermitian (u2Gen_conjTranspose k) t⟩ := (rfl)

@[simp, grind =] theorem u2OneParam_coe (k : Fin 4) (t : ℝ) :
    (u2OneParam k t : Matrix (Fin 2) (Fin 2) ℂ) = NormedSpace.exp ((t : ℂ) • u2Gen k) := (rfl)

@[simp, grind =] theorem u2OneParam_zero (k : Fin 4) : u2OneParam k 0 = 1 := by
  ext i j; simp

theorem u2OneParam_add (k : Fin 4) (s t : ℝ) :
    u2OneParam k (s + t) = u2OneParam k s * u2OneParam k t := by
  let _ : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := TauCeti.normedAlgebraRatOfReal
  apply Subtype.ext
  simp only [Matrix.UnitaryGroup.mul_val, u2OneParam_coe, Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute ((s : ℂ) • u2Gen k) ((t : ℂ) • u2Gen k)
    ((Commute.refl (u2Gen k)).smul_left _ |>.smul_right _)

@[simp, grind =] theorem u2OneParam_neg (k : Fin 4) (t : ℝ) :
    u2OneParam k (-t) = (u2OneParam k t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← u2OneParam_add, neg_add_cancel, u2OneParam_zero]

private lemma exp_smul_of_sq_eq_neg_one (J : Matrix (Fin 2) (Fin 2) ℂ) (hJ : J ^ 2 = -1)
    (r : ℝ) :
    NormedSpace.exp ((r : ℂ) • J) = (Real.cos r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Real.sin r : ℂ) • J := by
  let _ : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := TauCeti.normedAlgebraRatOfReal
  simp only [Complex.coe_smul]
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
    NormedSpace.exp ((-s) • J) * (Real.cos s • 1 + Real.sin s • J)
  have hderiv : ∀ s : ℝ, HasDerivAt F 0 s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • J))
        (NormedSpace.exp ((-s) • J) * (-J)) s := by
      have hg := (hasDerivAt_exp_smul_const J (-s)).scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def, smul_neg, mul_neg] using hg
    have h2 : HasDerivAt (fun u : ℝ => Real.cos u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sin u • J)
        ((-Real.sin s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.cos s • J) s :=
      ((Real.hasDerivAt_cos s).smul_const 1).add ((Real.hasDerivAt_sin s).smul_const J)
    refine (h1.mul h2).congr_deriv ?_
    have hJ2 : J * J = -1 := by rw [← pow_two, hJ]
    simp only [mul_add, mul_smul_comm, mul_one, neg_mul, mul_neg, smul_neg]
    rw [mul_assoc _ J J, hJ2, mul_neg, mul_one, smul_neg, neg_neg]
    simp only [neg_smul]; abel
  have hconst : F r = F 0 :=
    is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) r 0
  have hleft : NormedSpace.exp (r • J) * NormedSpace.exp ((-r) • J) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl J).smul_left _ |>.smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hF : NormedSpace.exp (r • J) * F r = NormedSpace.exp (r • J) := by
    rw [hconst, show F 0 = 1 by simp [F], mul_one]
  dsimp [F] at hF
  rw [← mul_assoc, hleft, one_mul] at hF
  exact hF.symm

private lemma u2OneParam_eq_cos_sin (k : Fin 4) (t : ℝ) :
    (u2OneParam k t : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos (t / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Real.sin (t / 2) : ℂ) • (I • pauliSigma k) := by
  have hJ : (I • pauliSigma k) ^ 2 = -1 := by
    rw [smul_pow, pauliSigma_sq k, I_sq, neg_one_smul]
  have harg : (t : ℂ) • u2Gen k = ((t / 2 : ℝ) : ℂ) • (I • pauliSigma k) := by
    rw [u2Gen_def, smul_smul, smul_smul]; congr 1; push_cast; ring
  rw [u2OneParam_coe, harg, exp_smul_of_sq_eq_neg_one _ hJ (t / 2)]

/-- Explicit $2 \times 2$ entries of `u2OneParam 0 t`. -/
theorem u2OneParam_zero_coe (t : ℝ) :
    (u2OneParam 0 t : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![cexp (I * (t : ℂ) / 2), 0], ![0, cexp (I * (t : ℂ) / 2)]] := by
  rw [u2OneParam_eq_cos_sin]
  have hexp : (Real.cos (t / 2) : ℂ) + (Real.sin (t / 2) : ℂ) * I = cexp (I * (t : ℂ) / 2) := by
    rw [show I * (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    push_cast; rfl
  ext i j; fin_cases i <;> fin_cases j <;> simp [← hexp]

/-- Explicit $2 \times 2$ entries of `u2OneParam 1 t`. -/
theorem u2OneParam_one_coe (t : ℝ) :
    (u2OneParam 1 t : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(Real.cos (t / 2) : ℂ), I * (Real.sin (t / 2) : ℂ)],
        ![I * (Real.sin (t / 2) : ℂ), (Real.cos (t / 2) : ℂ)]] := by
  rw [u2OneParam_eq_cos_sin]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Explicit $2 \times 2$ entries of `u2OneParam 2 t`. -/
theorem u2OneParam_two_coe (t : ℝ) :
    (u2OneParam 2 t : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(Real.cos (t / 2) : ℂ), (Real.sin (t / 2) : ℂ)],
        ![-(Real.sin (t / 2) : ℂ), (Real.cos (t / 2) : ℂ)]] := by
  rw [u2OneParam_eq_cos_sin]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Explicit $2 \times 2$ entries of `u2OneParam 3 t`. -/
theorem u2OneParam_three_coe (t : ℝ) :
    (u2OneParam 3 t : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![cexp (I * (t : ℂ) / 2), 0], ![0, cexp (-(I * (t : ℂ) / 2))]] := by
  rw [u2OneParam_eq_cos_sin]
  have hp : (Real.cos (t / 2) : ℂ) + (Real.sin (t / 2) : ℂ) * I = cexp (I * (t : ℂ) / 2) := by
    rw [show I * (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    push_cast; rfl
  have hm : (Real.cos (t / 2) : ℂ) - (Real.sin (t / 2) : ℂ) * I =
      cexp (-(I * (t : ℂ) / 2)) := by
    rw [show -(I * (t : ℂ) / 2) = ((-(t / 2) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [← hp, ← hm, sub_eq_add_neg]

/-- Euler-angle parametrization $e^{-\zeta \gamma_0} e^{-\psi \gamma_3} e^{-\theta \gamma_2}
e^{-\phi \gamma_3}$ of $U(2)$. -/
def u2Euler (ζ ψ θ phi : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  u2OneParam 0 (-ζ) * u2OneParam 3 (-ψ) * u2OneParam 2 (-θ) * u2OneParam 3 (-phi)

/-- Definitional expansion of `u2Euler`. -/
theorem u2Euler_def (ζ ψ θ phi : ℝ) :
    u2Euler ζ ψ θ phi =
      u2OneParam 0 (-ζ) * u2OneParam 3 (-ψ) * u2OneParam 2 (-θ) * u2OneParam 3 (-phi) := (rfl)

/-- Explicit $2 \times 2$ entries of `u2Euler ζ ψ θ phi`. -/
@[simp, grind =] theorem u2Euler_coe_apply (ζ ψ θ phi : ℝ) :
    (u2Euler ζ ψ θ phi : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of
        ![![cexp ((I / 2) * (-(ζ : ℂ) - phi - ψ)) * (Real.cos (θ / 2) : ℂ),
            -cexp ((I / 2) * (-(ζ : ℂ) + phi - ψ)) * (Real.sin (θ / 2) : ℂ)],
          ![cexp ((I / 2) * (-(ζ : ℂ) - phi + ψ)) * (Real.sin (θ / 2) : ℂ),
            cexp ((I / 2) * (-(ζ : ℂ) + phi + ψ)) * (Real.cos (θ / 2) : ℂ)]] := by
  rw [u2Euler_def]
  simp only [Matrix.UnitaryGroup.mul_val, u2OneParam_zero_coe, u2OneParam_three_coe,
    u2OneParam_two_coe]
  ext i j
  simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
  · simp only [Complex.ofReal_neg, mul_zero, zero_mul, add_zero, neg_div, Real.cos_neg]
    rw [show ∀ a b c t : ℂ, a * b * t * c = (a * b * c) * t by intros; ring,
      ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
  · simp only [Complex.ofReal_neg, mul_neg, mul_zero, zero_mul, add_zero, zero_add, neg_div,
      neg_mul, Real.sin_neg]
    rw [show ∀ a b c t : ℂ, -(a * b * t * c) = -((a * b * c) * t) by intros; ring,
      ← Complex.exp_add, ← Complex.exp_add]; congr 3; ring
  · simp only [Complex.ofReal_neg, mul_neg, mul_zero, zero_mul, add_zero, zero_add, neg_div,
      Real.sin_neg, neg_neg]
    rw [show ∀ a b c t : ℂ, a * b * t * c = (a * b * c) * t by intros; ring,
      ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
  · simp only [Complex.ofReal_neg, mul_zero, zero_mul, zero_add, neg_div, Real.cos_neg]
    rw [show ∀ a b c t : ℂ, a * b * t * c = (a * b * c) * t by intros; ring,
      ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring

/-- Determinant of `u2Euler ζ ψ θ phi`. -/
theorem det_u2Euler (ζ ψ θ phi : ℝ) :
    (u2Euler ζ ψ θ phi : Matrix (Fin 2) (Fin 2) ℂ).det = cexp (-(I * (ζ : ℂ))) := by
  rw [u2Euler_coe_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : cexp (I / 2 * (-(ζ : ℂ) - phi - ψ)) * (Real.cos (θ / 2) : ℂ) *
      (cexp (I / 2 * (-(ζ : ℂ) + phi + ψ)) * (Real.cos (θ / 2) : ℂ)) =
      cexp (-(I * (ζ : ℂ))) * (Real.cos (θ / 2) : ℂ) ^ 2 := by
    rw [show ∀ a b t : ℂ, a * t * (b * t) = (a * b) * t ^ 2 by intros; ring,
      ← Complex.exp_add]; congr 2; ring
  have h2 : (-cexp (I / 2 * (-(ζ : ℂ) + phi - ψ)) * (Real.sin (θ / 2) : ℂ)) *
      (cexp (I / 2 * (-(ζ : ℂ) - phi + ψ)) * (Real.sin (θ / 2) : ℂ)) =
      -(cexp (-(I * (ζ : ℂ))) * (Real.sin (θ / 2) : ℂ) ^ 2) := by
    rw [show ∀ a b t : ℂ, (-a * t) * (b * t) = -(a * b * t ^ 2) by intros; ring,
      ← Complex.exp_add]
    exact congrArg (fun z : ℂ => -(cexp z * (Real.sin (θ / 2) : ℂ) ^ 2)) (by ring)
  rw [h1, h2, sub_neg_eq_add, ← mul_add, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_add, Real.cos_sq_add_sin_sq, Complex.ofReal_one, mul_one]

/-- Lie algebra conjugation identity :
$\mathrm{Ad}(e^{-\frac{3\pi}{2}\gamma_1})\gamma_3 = \gamma_2$. -/
theorem u2_comm1_lie :
    (u2OneParam 1 (-3 * Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) * u2Gen 3 *
      (u2OneParam 1 (3 * Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = u2Gen 2 := by
  have hc1 : Real.cos ((-3 * Real.pi / 2) / 2) = -Real.sqrt 2 / 2 := by
    rw [show (-3 * Real.pi / 2) / 2 = -(Real.pi - Real.pi / 4) by ring, Real.cos_neg,
      Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  have hs1 : Real.sin ((-3 * Real.pi / 2) / 2) = -Real.sqrt 2 / 2 := by
    rw [show (-3 * Real.pi / 2) / 2 = -(Real.pi - Real.pi / 4) by ring, Real.sin_neg,
      Real.sin_pi_sub, Real.sin_pi_div_four]; ring
  have hc2 : Real.cos ((3 * Real.pi / 2) / 2) = -Real.sqrt 2 / 2 := by
    rw [show (3 * Real.pi / 2) / 2 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]; ring
  have hs2 : Real.sin ((3 * Real.pi / 2) / 2) = Real.sqrt 2 / 2 := by
    rw [show (3 * Real.pi / 2) / 2 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  rw [u2OneParam_one_coe, u2OneParam_one_coe, hc1, hs1, hc2, hs2]
  ext i j; simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, u2Gen, pauliSigma,
      Matrix.smul_apply, smul_eq_mul]; push_cast; ring_nf;
      (repeat' rw [hI3]); (repeat' rw [Complex.I_sq]); (repeat' rw [hsq]); ring)

/-- Group conjugation identity :
$e^{-\frac{3\pi}{2}\gamma_1} e^{\alpha \gamma_3} e^{\frac{3\pi}{2}\gamma_1} =
e^{\alpha \gamma_2}$. -/
theorem u2_comm1_group (α : ℝ) :
    u2OneParam 1 (-3 * Real.pi / 2) * u2OneParam 3 α * u2OneParam 1 (3 * Real.pi / 2) =
      u2OneParam 2 α := by
  apply Subtype.ext
  let u : Matrix (Fin 2) (Fin 2) ℂ := u2OneParam 1 (-3 * Real.pi / 2)
  have huinv : u⁻¹ = (u2OneParam 1 (3 * Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul : u * (u2OneParam 1 (3 * Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      have h := congrArg Subtype.val (u2OneParam_add 1 (-3 * Real.pi / 2) (3 * Real.pi / 2))
      rw [show (-3 * Real.pi / 2) + 3 * Real.pi / 2 = 0 by ring, u2OneParam_zero] at h
      exact h.symm
    exact Matrix.inv_eq_right_inv hmul
  have hisu : IsUnit u := (Matrix.isUnit_iff_isUnit_det u).mpr (Matrix.UnitaryGroup.det_isUnit _)
  have hconj := Matrix.exp_conj u ((α : ℂ) • u2Gen 3) hisu
  dsimp only [u] at hconj huinv
  rw [huinv, Matrix.mul_smul, Matrix.smul_mul, u2_comm1_lie] at hconj
  exact hconj.symm

/-- Lie algebra conjugation identity :
$\mathrm{Ad}(e^{\frac{\pi}{2}\gamma_3})\gamma_2 = \gamma_1$. -/
theorem u2_comm2_lie :
    (u2OneParam 3 (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) * u2Gen 2 *
      (u2OneParam 3 (-Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = u2Gen 1 := by
  have hep : cexp (I * ((Real.pi / 2 : ℝ) : ℂ) / 2) =
      (Real.sqrt 2 / 2 : ℂ) + I * (Real.sqrt 2 / 2 : ℂ) := by
    rw [show I * ((Real.pi / 2 : ℝ) : ℂ) / 2 = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]; push_cast; ring
  have hem : cexp (-(I * ((Real.pi / 2 : ℝ) : ℂ) / 2)) =
      (Real.sqrt 2 / 2 : ℂ) - I * (Real.sqrt 2 / 2 : ℂ) := by
    rw [show -(I * ((Real.pi / 2 : ℝ) : ℂ) / 2) = ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : I ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  rw [u2OneParam_three_coe, show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring,
    u2OneParam_three_coe]
  simp only [Complex.ofReal_neg, mul_neg, neg_div, neg_neg, hep, hem]
  ext i j; simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, u2Gen, pauliSigma,
      Matrix.smul_apply, smul_eq_mul] <;>
    ring_nf <;>
    ((repeat' rw [hI4]); (repeat' rw [hI3]); (repeat' rw [Complex.I_sq]); (repeat' rw [hsq]); ring)

/-- Group conjugation identity :
$e^{\frac{\pi}{2}\gamma_3} e^{\alpha \gamma_2} e^{-\frac{\pi}{2}\gamma_3} = e^{\alpha \gamma_1}$. -/
theorem u2_comm2_group (α : ℝ) :
    u2OneParam 3 (Real.pi / 2) * u2OneParam 2 α * u2OneParam 3 (-Real.pi / 2) =
      u2OneParam 1 α := by
  apply Subtype.ext
  let u : Matrix (Fin 2) (Fin 2) ℂ := u2OneParam 3 (Real.pi / 2)
  have huinv : u⁻¹ = (u2OneParam 3 (-Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul : u * (u2OneParam 3 (-Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      have h := congrArg Subtype.val (u2OneParam_add 3 (Real.pi / 2) (-Real.pi / 2))
      rw [show Real.pi / 2 + -Real.pi / 2 = 0 by ring, u2OneParam_zero] at h
      exact h.symm
    exact Matrix.inv_eq_right_inv hmul
  have hisu : IsUnit u := (Matrix.isUnit_iff_isUnit_det u).mpr (Matrix.UnitaryGroup.det_isUnit _)
  have hconj := Matrix.exp_conj u ((α : ℂ) • u2Gen 2) hisu
  dsimp only [u] at hconj huinv
  rw [huinv, Matrix.mul_smul, Matrix.smul_mul, u2_comm2_lie] at hconj
  exact hconj.symm

/-- Euler-angle decomposition of $e^{-\frac{3\pi}{2}\gamma_1}$. -/
theorem u2OneParam_one_neg_three_pi_div_two_eq_u2Euler :
    u2OneParam 1 (-3 * Real.pi / 2) =
      u2Euler 0 (-Real.pi / 2) (3 * Real.pi / 2) (Real.pi / 2) := by
  have h := (u2_comm2_group (-3 * Real.pi / 2)).symm
  rw [u2Euler_def, neg_zero, u2OneParam_zero, one_mul,
    show -(-Real.pi / 2) = Real.pi / 2 by ring,
    show -(3 * Real.pi / 2) = -3 * Real.pi / 2 by ring,
    show -(Real.pi / 2) = -Real.pi / 2 by ring]
  exact h

end PauliAndU2

/-! ### 2. Half-Integer Spin-Charge, Weights, $U(2)$ Irreps, and Wigner $D$-Functions -/

section SpinChargeAndWeights

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by split_ifs; rfl

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by split_ifs; rfl

/-- Spin-charge admissibility $(j, n) \in \frac{1}{2}\mathbb{Z}_{\ge 0} \times
\frac{1}{2}\mathbb{Z}$ with $j + n \in \mathbb{Z}$. -/
def IsSpinCharge (j n : ℚ) : Prop :=
  (∃ d : ℕ, j = (d : ℚ) / 2) ∧ (∃ s : ℤ, j + n = (s : ℚ))

/-- Definitional characterization of `IsSpinCharge`. -/
theorem isSpinCharge_def (j n : ℚ) :
    IsSpinCharge j n = ((∃ d : ℕ, j = (d : ℚ) / 2) ∧ (∃ s : ℤ, j + n = (s : ℚ))) := (rfl)

@[simp, grind =] theorem isSpinCharge_iff (j n : ℚ) :
    IsSpinCharge j n ↔ (∃ d : ℕ, j = (d : ℚ) / 2) ∧ (∃ s : ℤ, j + n = (s : ℚ)) :=
  Iff.rfl

/-- Weight admissibility $m \in \{-j, -j+1, \dots, j\}$. -/
def IsWeight (j m : ℚ) : Prop :=
  -j ≤ m ∧ m ≤ j ∧ ∃ p : ℕ, j - m = (p : ℚ)

/-- Definitional characterization of `IsWeight`. -/
theorem isWeight_def (j m : ℚ) :
    IsWeight j m = (-j ≤ m ∧ m ≤ j ∧ ∃ p : ℕ, j - m = (p : ℚ)) := (rfl)

@[simp, grind =] theorem isWeight_iff (j m : ℚ) :
    IsWeight j m ↔ -j ≤ m ∧ m ≤ j ∧ ∃ p : ℕ, j - m = (p : ℚ) :=
  Iff.rfl

private lemma two_mul_eq_nat_iff (j : ℚ) :
    (0 ≤ j ∧ (2 * j).den = 1) ↔ ∃ d : ℕ, j = (d : ℚ) / 2 := by
  constructor
  · rintro ⟨hj0, hden⟩
    have hnum : 2 * j = ((2 * j).num : ℚ) := by
      simpa [hden] using (Rat.num_div_den (2 * j)).symm
    have hnn : 0 ≤ (2 * j).num := by
      exact_mod_cast show (0 : ℚ) ≤ ((2 * j).num : ℚ) by linarith
    refine ⟨(2 * j).num.toNat, ?_⟩
    have hcast : ((2 * j).num : ℚ) = ((2 * j).num.toNat : ℚ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm
    linarith
  · rintro ⟨d, rfl⟩
    refine ⟨by positivity, ?_⟩
    rw [show (2 : ℚ) * ((d : ℚ) / 2) = (d : ℚ) by ring]; exact Rat.den_natCast d

private lemma int_add_den_one_iff (q : ℚ) : (q.den = 1) ↔ ∃ s : ℤ, q = (s : ℚ) := by
  constructor
  · intro h; refine ⟨q.num, ?_⟩; simpa [h] using (Rat.num_div_den q).symm
  · rintro ⟨s, rfl⟩; exact Rat.den_intCast s

/-- The finite set $\{-j, -j+1, \dots, j\}$ of weights of spin $j$, or $\emptyset$ if
$2j \notin \mathbb{N}$. -/
def weightFinset (j : ℚ) : Finset ℚ :=
  if 0 ≤ j ∧ (2 * j).den = 1 then
    Finset.image (fun p : ℕ => j - (p : ℚ)) (Finset.range ((2 * j).num.toNat + 1))
  else ∅

/-- Definitional expansion of `weightFinset`. -/
theorem weightFinset_def (j : ℚ) :
    weightFinset j =
      if 0 ≤ j ∧ (2 * j).den = 1 then
        Finset.image (fun p : ℕ => j - (p : ℚ)) (Finset.range ((2 * j).num.toNat + 1))
      else ∅ := (rfl)

private lemma two_mul_toNat_of_half {j : ℚ} {d : ℕ} (hj : j = (d : ℚ) / 2) :
    (2 * j).num.toNat = d := by
  rw [hj, show (2 : ℚ) * ((d : ℚ) / 2) = (d : ℚ) by ring, Rat.num_natCast]
  exact Int.toNat_natCast d

theorem mem_weightFinset_iff {j m : ℚ} (hj : ∃ d : ℕ, j = (d : ℚ) / 2) :
    m ∈ weightFinset j ↔ IsWeight j m := by
  obtain ⟨d, rfl⟩ := hj
  have hcond : 0 ≤ (d : ℚ) / 2 ∧ (2 * ((d : ℚ) / 2)).den = 1 :=
    (two_mul_eq_nat_iff _).mpr ⟨d, rfl⟩
  rw [weightFinset_def, ite_true_eq hcond, two_mul_toNat_of_half rfl, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpd : (p : ℚ) ≤ (d : ℚ) := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hp)
    exact ⟨by linarith, by linarith, ⟨p, by ring⟩⟩
  · rintro ⟨hm1, hm2, p, hjm⟩
    refine ⟨p, mem_range.mpr (Nat.lt_succ_iff.mpr ?_), by linarith⟩
    exact_mod_cast show (p : ℚ) ≤ (d : ℚ) by linarith

theorem card_weightFinset {j : ℚ} {d : ℕ} (hj : j = (d : ℚ) / 2) :
    (weightFinset j).card = d + 1 := by
  have hcond : 0 ≤ j ∧ (2 * j).den = 1 := (two_mul_eq_nat_iff j).mpr ⟨d, hj⟩
  rw [weightFinset_def, ite_true_eq hcond, two_mul_toNat_of_half hj]
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab; exact_mod_cast show (a : ℚ) = (b : ℚ) by linarith

@[simp, grind =] theorem neg_mem_weightFinset_iff (j m : ℚ) :
    -m ∈ weightFinset j ↔ m ∈ weightFinset j := by
  by_cases h : 0 ≤ j ∧ (2 * j).den = 1
  · obtain ⟨d, hd⟩ := (two_mul_eq_nat_iff j).mp h
    rw [mem_weightFinset_iff ⟨d, hd⟩, mem_weightFinset_iff ⟨d, hd⟩, isWeight_iff, isWeight_iff]
    constructor <;> rintro ⟨h1, h2, p, hjm⟩ <;>
    · have hpd : p ≤ d := by exact_mod_cast show (p : ℚ) ≤ (d : ℚ) by rw [← hjm, hd]; linarith
      refine ⟨by linarith, by linarith, ⟨d - p, ?_⟩⟩
      rw [Nat.cast_sub hpd]; linarith
  · simp [weightFinset_def, h]

private lemma floor_rat_eq_of_nat {q : ℚ} {n : ℕ} (hq : q = (n : ℚ)) :
    Int.toNat ⌊q⌋ = n := by
  rw [hq, Int.floor_natCast, Int.toNat_natCast]

/-- Normalization factor $c^j_m = \sqrt{(j+m)!(j-m)!}$. -/
def wignerNormC (j m : ℚ) : ℝ :=
  Real.sqrt (((Int.toNat ⌊j + m⌋)! * (Int.toNat ⌊j - m⌋)! : ℕ) : ℝ)

/-- Definitional expansion of `wignerNormC`. -/
theorem wignerNormC_def (j m : ℚ) :
    wignerNormC j m = Real.sqrt (((Int.toNat ⌊j + m⌋)! * (Int.toNat ⌊j - m⌋)! : ℕ) : ℝ) :=
  (rfl)

theorem wignerNormC_pos (j m : ℚ) : 0 < wignerNormC j m :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))

@[simp, grind =] theorem wignerNormC_neg (j m : ℚ) :
    wignerNormC j (-m) = wignerNormC j m := by
  simp only [wignerNormC_def, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]

end SpinChargeAndWeights

section U2IrrepAndWignerD

private def basisCoeff (d p : ℕ) : ℝ := Real.sqrt ((p ! * (d - p)! : ℕ) : ℝ)

private lemma basisCoeff_pos (d p : ℕ) : 0 < basisCoeff d p :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))

private def monomDeg (d p : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 p + Finsupp.single 1 (d - p)

private lemma monomDeg_degree {d p : ℕ} (hp : p ≤ d) : (monomDeg d p).degree = d := by
  have hsum : (monomDeg d p).degree = monomDeg d p 0 + monomDeg d p 1 := by
    rw [Finsupp.degree_eq_weight_one]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  rw [hsum]; simp [monomDeg, Nat.add_sub_of_le hp]

private lemma eq_monomDeg_of_degree_eq {d : ℕ} {α : Fin 2 →₀ ℕ} (hα : α.degree = d) :
    α 0 ≤ d ∧ α = monomDeg d (α 0) := by
  have hsum : α.degree = α 0 + α 1 := by
    rw [Finsupp.degree_eq_weight_one]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  rw [hsum] at hα
  refine ⟨by omega, ?_⟩
  ext i; fin_cases i <;> simp [monomDeg]; omega

private def basisMonom (d p : ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.monomial (monomDeg d p) ((basisCoeff d p : ℂ)⁻¹)

private lemma basisMonom_isHomogeneous {d p : ℕ} (hp : p ≤ d) :
    (basisMonom d p).IsHomogeneous d :=
  MvPolynomial.isHomogeneous_monomial _ (monomDeg_degree hp)

private def u2PolyAct (s : ℤ) (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ((g : Matrix (Fin 2) (Fin 2) ℂ).det ^ s) •
    MvPolynomial.linearSubst (g⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) P

private lemma u2PolyAct_one (s : ℤ) (P : MvPolynomial (Fin 2) ℂ) : u2PolyAct s 1 P = P := by
  simp [u2PolyAct, MvPolynomial.linearSubst_one]

private lemma u2PolyAct_mul (s : ℤ) (g h : Matrix.unitaryGroup (Fin 2) ℂ)
    (P : MvPolynomial (Fin 2) ℂ) :
    u2PolyAct s (g * h) P = u2PolyAct s g (u2PolyAct s h P) := by
  rw [u2PolyAct, u2PolyAct, u2PolyAct, map_smul, smul_smul]
  have hdet : ((g * h : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det ^ s =
      (g : Matrix (Fin 2) (Fin 2) ℂ).det ^ s * (h : Matrix (Fin 2) (Fin 2) ℂ).det ^ s := by
    rw [Matrix.UnitaryGroup.mul_val, Matrix.det_mul, mul_zpow]
  have hsub : ((g * h)⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) =
      (h⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) * (g⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) :=
    (eq_inv_of_mul_eq_one_left (by simp [mul_assoc])).symm
  rw [hdet, hsub, Matrix.UnitaryGroup.mul_val, MvPolynomial.linearSubst_mul_apply]

private lemma u2PolyAct_isHomogeneous (s : ℤ) (g : Matrix.unitaryGroup (Fin 2) ℂ) {d : ℕ}
    {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsHomogeneous d) :
    (u2PolyAct s g P).IsHomogeneous d := by
  rw [u2PolyAct, ← MvPolynomial.C_mul']
  exact (hP.linearSubst _).C_mul _

private def u2IrrepMatrix (d : ℕ) (s : ℤ) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun p₁ p₂ =>
    (basisCoeff d p₁.1 : ℂ) * (u2PolyAct s g (basisMonom d p₂.1)).coeff (monomDeg d p₁.1)

private lemma u2PolyAct_basisMonom (d : ℕ) (s : ℤ) (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (p₂ : Fin (d + 1)) :
    u2PolyAct s g (basisMonom d p₂.1) =
      ∑ p₁ : Fin (d + 1), u2IrrepMatrix d s g p₁ p₂ • basisMonom d p₁.1 := by
  ext α
  rw [MvPolynomial.coeff_sum]
  by_cases hα : α.degree = d
  · obtain ⟨hα0, hαeq⟩ := eq_monomDeg_of_degree_eq hα
    let q : Fin (d + 1) := ⟨α 0, Nat.lt_succ_of_le hα0⟩
    rw [hαeq, Finset.sum_eq_single q]
    · have hne : (basisCoeff d (α 0) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (basisCoeff_pos d (α 0)).ne'
      dsimp only [u2IrrepMatrix, basisMonom, q, Matrix.of_apply]
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        ite_true_eq rfl, smul_eq_mul, mul_comm _ (basisCoeff d (α 0) : ℂ)⁻¹,
        ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    · intro p₁ _ hp₁
      have hne : monomDeg d p₁.1 ≠ monomDeg d q.1 := by
        intro heq
        have h0 : p₁.1 = q.1 := by simpa [monomDeg] using congrArg (fun f => f 0) heq
        exact hp₁ (Fin.ext h0)
      rw [basisMonom, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        ite_false_eq hne, smul_zero]
    · simp
  · have hlhs : (u2PolyAct s g (basisMonom d p₂.1)).coeff α = 0 :=
      (u2PolyAct_isHomogeneous s g
        (basisMonom_isHomogeneous (Nat.le_of_lt_succ p₂.2))).coeff_eq_zero hα
    rw [hlhs, eq_comm]
    refine Finset.sum_eq_zero fun p₁ _ => ?_
    have hne : monomDeg d p₁.1 ≠ α :=
      fun heq => hα (heq ▸ monomDeg_degree (Nat.le_of_lt_succ p₁.2))
    rw [basisMonom, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
      ite_false_eq hne, smul_zero]

private lemma u2IrrepMatrix_one (d : ℕ) (s : ℤ) : u2IrrepMatrix d s 1 = 1 := by
  ext p₁ p₂
  simp only [u2IrrepMatrix, Matrix.of_apply, u2PolyAct_one, basisMonom, MvPolynomial.coeff_monomial,
    Matrix.one_apply]
  by_cases hfin : p₁ = p₂
  · subst hfin
    rw [ite_true_eq rfl, ite_true_eq rfl]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (basisCoeff_pos d p₁.1).ne')
  · have hne : monomDeg d p₂.1 ≠ monomDeg d p₁.1 := by
      intro heq; apply hfin; apply Fin.ext
      have h0 : p₂.1 = p₁.1 := by simpa [monomDeg] using congrArg (fun f => f 0) heq
      exact h0.symm
    rw [ite_false_eq hne, ite_false_eq hfin, mul_zero]

private lemma u2IrrepMatrix_mul (d : ℕ) (s : ℤ) (g h : Matrix.unitaryGroup (Fin 2) ℂ) :
    u2IrrepMatrix d s (g * h) = u2IrrepMatrix d s g * u2IrrepMatrix d s h := by
  ext p₁ p₂
  have hact : u2PolyAct s (g * h) (basisMonom d p₂.1) =
      ∑ p₃ : Fin (d + 1), u2IrrepMatrix d s h p₃ p₂ • u2PolyAct s g (basisMonom d p₃.1) := by
    rw [u2PolyAct_mul, u2PolyAct_basisMonom, u2PolyAct, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    rw [map_smul, smul_comm]; rfl
  rw [u2IrrepMatrix, Matrix.of_apply, hact, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, smul_eq_mul, Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p₃ _ => ?_
  simp only [u2IrrepMatrix, Matrix.of_apply]; ring

private lemma basisCoeff_eq_sqrt_ratio (d p₁ p₂ a : ℕ) (ha₂ : a ≤ p₂) (hab : p₁ - a ≤ d - p₂) :
    basisCoeff d p₁ * (basisCoeff d p₂)⁻¹ * ((p₂.choose a * (d - p₂).choose (p₁ - a) : ℕ) : ℝ) =
      Real.sqrt ((p₁ ! * (d - p₁)! * p₂ ! * (d - p₂)! : ℕ) : ℝ) /
        ((a ! * (p₂ - a)! * (p₁ - a)! * (d - p₂ - (p₁ - a))! : ℕ) : ℝ) := by
  have hD : (0 : ℝ) < ((a ! * (p₂ - a)! * (p₁ - a)! * (d - p₂ - (p₁ - a))! : ℕ) : ℝ) := by
    positivity
  have hB : 0 < basisCoeff d p₂ := basisCoeff_pos d p₂
  rw [eq_div_iff hD.ne']
  apply mul_right_cancel₀ hB.ne'
  calc basisCoeff d p₁ * (basisCoeff d p₂)⁻¹ *
        ((p₂.choose a * (d - p₂).choose (p₁ - a) : ℕ) : ℝ) *
        ((a ! * (p₂ - a)! * (p₁ - a)! * (d - p₂ - (p₁ - a))! : ℕ) : ℝ) * basisCoeff d p₂
      = basisCoeff d p₁ * ((basisCoeff d p₂)⁻¹ * basisCoeff d p₂) *
          (((p₂.choose a * a ! * (p₂ - a)!) *
            ((d - p₂).choose (p₁ - a) * (p₁ - a)! * (d - p₂ - (p₁ - a))!) : ℕ) : ℝ) := by
          push_cast; ring
    _ = basisCoeff d p₁ * ((p₂ ! * (d - p₂)! : ℕ) : ℝ) := by
          rw [inv_mul_cancel₀ hB.ne', mul_one,
            Nat.choose_mul_factorial_mul_factorial ha₂,
            Nat.choose_mul_factorial_mul_factorial hab]
    _ = (basisCoeff d p₁ * basisCoeff d p₂) * basisCoeff d p₂ := by
          dsimp only [basisCoeff]
          rw [mul_assoc, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (p₂ ! * (d - p₂)! : ℕ))]
    _ = Real.sqrt ((p₁ ! * (d - p₁)! * p₂ ! * (d - p₂)! : ℕ) : ℝ) * basisCoeff d p₂ := by
          dsimp only [basisCoeff]
          rw [← Real.sqrt_mul (by positivity)]
          congr 2; push_cast; ring

private lemma u2IrrepMatrix_eq_sum (d : ℕ) (s : ℤ) (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (p₁ p₂ : Fin (d + 1)) :
    u2IrrepMatrix d s g p₁ p₂ =
      g.1.det ^ s *
        ∑ a ∈ Finset.Icc (p₁.1 + p₂.1 - d) (min p₁.1 p₂.1),
          ((Real.sqrt ((p₁.1 ! * (d - p₁.1)! * p₂.1 ! * (d - p₂.1)! : ℕ) : ℝ) /
            ((a ! * (p₂.1 - a)! * (p₁.1 - a)! * (d - p₂.1 - (p₁.1 - a))! : ℕ) : ℝ)) : ℂ) *
            (g⁻¹).1 0 0 ^ a *
            (g⁻¹).1 0 1 ^ (p₂.1 - a) *
            (g⁻¹).1 1 0 ^ (p₁.1 - a) *
            (g⁻¹).1 1 1 ^ (d - p₂.1 - (p₁.1 - a)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := (g⁻¹).1
  have hsub : MvPolynomial.linearSubst A (MvPolynomial.monomial (monomDeg d p₂.1) 1) =
      (MvPolynomial.C (A 0 0) * MvPolynomial.X 0 +
        MvPolynomial.C (A 0 1) * MvPolynomial.X 1) ^ p₂.1 *
      (MvPolynomial.C (A 1 0) * MvPolynomial.X 0 +
        MvPolynomial.C (A 1 1) * MvPolynomial.X 1) ^ (d - p₂.1) := by
    have hm : MvPolynomial.monomial (monomDeg d p₂.1) (1 : ℂ) =
        MvPolynomial.X 0 ^ p₂.1 * MvPolynomial.X 1 ^ (d - p₂.1) := by
      simp [monomDeg, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    rw [hm, map_mul, map_pow, map_pow]; simp [MvPolynomial.linearSubst_X, Fin.sum_univ_two]
  rw [add_pow, add_pow, Finset.sum_mul_sum, ← Finset.sum_product'] at hsub
  have hnat (n : ℕ) : (n : MvPolynomial (Fin 2) ℂ) = MvPolynomial.monomial 0 (n : ℂ) := by
    rw [← MvPolynomial.C_eq_natCast, MvPolynomial.C_apply]
  have hterm : ∀ x ∈ Finset.range (p₂.1 + 1) ×ˢ Finset.range (d - p₂.1 + 1),
      ((MvPolynomial.C (A 0 0) * MvPolynomial.X 0) ^ x.1 *
          (MvPolynomial.C (A 0 1) * MvPolynomial.X 1) ^ (p₂.1 - x.1) *
          (p₂.1.choose x.1 : MvPolynomial (Fin 2) ℂ)) *
        ((MvPolynomial.C (A 1 0) * MvPolynomial.X 0) ^ x.2 *
          (MvPolynomial.C (A 1 1) * MvPolynomial.X 1) ^ (d - p₂.1 - x.2) *
          ((d - p₂.1).choose x.2 : MvPolynomial (Fin 2) ℂ)) =
      MvPolynomial.monomial
        (Finsupp.single 0 (x.1 + x.2) + Finsupp.single 1 ((p₂.1 - x.1) + (d - p₂.1 - x.2)))
        (A 0 0 ^ x.1 * A 0 1 ^ (p₂.1 - x.1) * A 1 0 ^ x.2 * A 1 1 ^ (d - p₂.1 - x.2) *
          ((p₂.1.choose x.1 * (d - p₂.1).choose x.2 : ℕ) : ℂ)) := by
    rintro ⟨a, b⟩ _
    simp only [mul_pow, ← map_pow, hnat, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial]
    have hs : (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) (p₂.1 - a) + 0 +
        (Finsupp.single (0 : Fin 2) b + Finsupp.single (1 : Fin 2) (d - p₂.1 - b) + 0) :
          Fin 2 →₀ ℕ) =
        Finsupp.single (0 : Fin 2) (a + b) +
          Finsupp.single (1 : Fin 2) ((p₂.1 - a) + (d - p₂.1 - b)) :=
      Finsupp.ext fun k => by fin_cases k <;> simp
    have hc : A 0 0 ^ a * 1 * (A 0 1 ^ (p₂.1 - a) * 1) * (p₂.1.choose a : ℂ) *
        (A 1 0 ^ b * 1 * (A 1 1 ^ (d - p₂.1 - b) * 1) *
          ((d - p₂.1).choose b : ℂ)) =
        A 0 0 ^ a * A 0 1 ^ (p₂.1 - a) * A 1 0 ^ b * A 1 1 ^ (d - p₂.1 - b) *
          ((p₂.1.choose a * (d - p₂.1).choose b : ℕ) : ℂ) := by
      push_cast; ring
    exact congrArg₂ (fun m c => MvPolynomial.monomial m c) hs hc
  have hcoeff : (MvPolynomial.linearSubst A (MvPolynomial.monomial (monomDeg d p₂.1) 1)).coeff
        (monomDeg d p₁.1) =
      ∑ a ∈ Finset.Icc (p₁.1 + p₂.1 - d) (min p₁.1 p₂.1),
        ((p₂.1.choose a * (d - p₂.1).choose (p₁.1 - a) : ℕ) : ℂ) *
          A 0 0 ^ a * A 0 1 ^ (p₂.1 - a) * A 1 0 ^ (p₁.1 - a) *
          A 1 1 ^ (d - p₂.1 - (p₁.1 - a)) := by
    rw [hsub, Finset.sum_congr rfl hterm, MvPolynomial.coeff_sum, Finset.sum_product]
    have hinner : ∀ a ∈ Finset.range (p₂.1 + 1),
        (∑ b ∈ Finset.range (d - p₂.1 + 1),
          (MvPolynomial.monomial
            (Finsupp.single 0 (a + b) + Finsupp.single 1 ((p₂.1 - a) + (d - p₂.1 - b)))
            (A 0 0 ^ a * A 0 1 ^ (p₂.1 - a) * A 1 0 ^ b * A 1 1 ^ (d - p₂.1 - b) *
              ((p₂.1.choose a * (d - p₂.1).choose b : ℕ) : ℂ))).coeff (monomDeg d p₁.1)) =
        if a ∈ Finset.Icc (p₁.1 + p₂.1 - d) (min p₁.1 p₂.1) then
          ((p₂.1.choose a * (d - p₂.1).choose (p₁.1 - a) : ℕ) : ℂ) *
            A 0 0 ^ a * A 0 1 ^ (p₂.1 - a) * A 1 0 ^ (p₁.1 - a) *
            A 1 1 ^ (d - p₂.1 - (p₁.1 - a))
        else 0 := by
      intro a ha
      have ha_le : a ≤ p₂.1 := Nat.lt_succ_iff.mp (mem_range.mp ha)
      simp only [MvPolynomial.coeff_monomial]
      split_ifs with hmem
      · rw [Finset.mem_Icc] at hmem
        have ha1 : a ≤ p₁.1 := le_trans hmem.2 (min_le_left _ _)
        have hba : p₁.1 - a ≤ d - p₂.1 := by omega
        rw [Finset.sum_eq_single (p₁.1 - a)]
        · have heq : Finsupp.single 0 (a + (p₁.1 - a)) +
              Finsupp.single 1 ((p₂.1 - a) + (d - p₂.1 - (p₁.1 - a))) = monomDeg d p₁.1 :=
            Finsupp.ext fun i => by fin_cases i <;> simp [monomDeg] <;> omega
          rw [ite_true_eq heq]; ring
        · intro b _ hb
          have hne : Finsupp.single 0 (a + b) +
              Finsupp.single 1 ((p₂.1 - a) + (d - p₂.1 - b)) ≠ monomDeg d p₁.1 := by
            intro heq
            have h0 : a + b = p₁.1 := by simpa [monomDeg] using congrArg (fun f => f 0) heq
            exact hb (by omega)
          rw [ite_false_eq hne]
        · intro hnot; exact False.elim (hnot (mem_range.mpr (Nat.lt_succ_of_le hba)))
      · refine Finset.sum_eq_zero fun b hb => ?_
        have hb_le : b ≤ d - p₂.1 := Nat.lt_succ_iff.mp (mem_range.mp hb)
        have hne : Finsupp.single 0 (a + b) +
            Finsupp.single 1 ((p₂.1 - a) + (d - p₂.1 - b)) ≠ monomDeg d p₁.1 := by
          intro heq
          have h0 : a + b = p₁.1 := by simpa [monomDeg] using congrArg (fun f => f 0) heq
          apply hmem; rw [Finset.mem_Icc]; omega
        rw [ite_false_eq hne]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr]
    intro a ha; rw [Finset.mem_Icc] at ha
    exact mem_range.mpr (Nat.lt_succ_of_le (le_trans ha.2 (min_le_right _ _)))
  have hbm : basisMonom d p₂.1 =
      (basisCoeff d p₂.1 : ℂ)⁻¹ • MvPolynomial.monomial (monomDeg d p₂.1) (1 : ℂ) := by
    simp [basisMonom, MvPolynomial.smul_monomial]
  dsimp only [u2IrrepMatrix, Matrix.of_apply, u2PolyAct]
  rw [hbm, map_smul, smul_comm, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
    smul_eq_mul, smul_eq_mul]
  change (basisCoeff d p₁.1 : ℂ) * ((basisCoeff d p₂.1 : ℂ)⁻¹ *
      (g.1.det ^ s *
        (MvPolynomial.linearSubst A (MvPolynomial.monomial (monomDeg d p₂.1) 1)).coeff
          (monomDeg d p₁.1))) =
    g.1.det ^ s *
      ∑ a ∈ Finset.Icc (p₁.1 + p₂.1 - d) (min p₁.1 p₂.1),
        ((Real.sqrt ((p₁.1 ! * (d - p₁.1)! * p₂.1 ! * (d - p₂.1)! : ℕ) : ℝ) /
          ((a ! * (p₂.1 - a)! * (p₁.1 - a)! * (d - p₂.1 - (p₁.1 - a))! : ℕ) : ℝ)) : ℂ) *
          A 0 0 ^ a * A 0 1 ^ (p₂.1 - a) * A 1 0 ^ (p₁.1 - a) *
          A 1 1 ^ (d - p₂.1 - (p₁.1 - a))
  rw [show (basisCoeff d p₁.1 : ℂ) * ((basisCoeff d p₂.1 : ℂ)⁻¹ *
      (g.1.det ^ s *
        (MvPolynomial.linearSubst A (MvPolynomial.monomial (monomDeg d p₂.1) 1)).coeff
          (monomDeg d p₁.1))) =
      g.1.det ^ s *
        ((basisCoeff d p₁.1 : ℂ) * (basisCoeff d p₂.1 : ℂ)⁻¹ *
          (MvPolynomial.linearSubst A (MvPolynomial.monomial (monomDeg d p₂.1) 1)).coeff
            (monomDeg d p₁.1)) by ring, hcoeff, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Icc] at ha
  have hreal := congrArg Complex.ofReal
    (basisCoeff_eq_sqrt_ratio d p₁.1 p₂.1 a (le_trans ha.2 (min_le_right _ _)) (by omega))
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv] at hreal
  calc (basisCoeff d p₁.1 : ℂ) * (basisCoeff d p₂.1 : ℂ)⁻¹ *
        (((p₂.1.choose a * (d - p₂.1).choose (p₁.1 - a) : ℕ) : ℂ) *
          A 0 0 ^ a * A 0 1 ^ (p₂.1 - a) * A 1 0 ^ (p₁.1 - a) *
          A 1 1 ^ (d - p₂.1 - (p₁.1 - a)))
      = ((basisCoeff d p₁.1 : ℂ) * (basisCoeff d p₂.1 : ℂ)⁻¹ *
          (((p₂.1.choose a * (d - p₂.1).choose (p₁.1 - a) : ℕ) : ℝ) : ℂ)) *
          A 0 0 ^ a * A 0 1 ^ (p₂.1 - a) * A 1 0 ^ (p₁.1 - a) *
          A 1 1 ^ (d - p₂.1 - (p₁.1 - a)) := by rw [Complex.ofReal_natCast]; ring
    _ = _ := by rw [hreal]

private lemma u2IrrepMatrix_inv (d : ℕ) (s : ℤ) (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (p₁ p₂ : Fin (d + 1)) :
    u2IrrepMatrix d s g⁻¹ p₂ p₁ = star (u2IrrepMatrix d s g p₁ p₂) := by
  rw [u2IrrepMatrix_eq_sum, u2IrrepMatrix_eq_sum, star_mul', star_sum, inv_inv]
  let fG : Fin 2 → Fin 2 → ℂ := fun i j => g.1 i j
  let fGi : Fin 2 → Fin 2 → ℂ := fun i j => (g⁻¹).1 i j
  have hdet : (g⁻¹).1.det ^ s = star (g.1.det ^ s) := by
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      star_zpow₀]
  have hset : Finset.Icc (p₂.1 + p₁.1 - d) (min p₂.1 p₁.1) =
      Finset.Icc (p₁.1 + p₂.1 - d) (min p₁.1 p₂.1) := by
    rw [add_comm p₂.1 p₁.1, min_comm p₂.1 p₁.1]
  have he (i j : Fin 2) : star (fGi j i) = fG i j := by
    dsimp only [fG, fGi]
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_star]
  change (g⁻¹).1.det ^ s *
      ∑ a ∈ Finset.Icc (p₂.1 + p₁.1 - d) (min p₂.1 p₁.1),
        ((Real.sqrt ((p₂.1 ! * (d - p₂.1)! * p₁.1 ! * (d - p₁.1)! : ℕ) : ℝ) /
          ((a ! * (p₁.1 - a)! * (p₂.1 - a)! * (d - p₁.1 - (p₂.1 - a))! : ℕ) : ℝ)) : ℂ) *
          fG 0 0 ^ a * fG 0 1 ^ (p₁.1 - a) * fG 1 0 ^ (p₂.1 - a) *
          fG 1 1 ^ (d - p₁.1 - (p₂.1 - a)) =
    star (g.1.det ^ s) *
      ∑ a ∈ Finset.Icc (p₁.1 + p₂.1 - d) (min p₁.1 p₂.1),
        star (((Real.sqrt ((p₁.1 ! * (d - p₁.1)! * p₂.1 ! * (d - p₂.1)! : ℕ) : ℝ) /
          ((a ! * (p₂.1 - a)! * (p₁.1 - a)! * (d - p₂.1 - (p₁.1 - a))! : ℕ) : ℝ)) : ℂ) *
          fGi 0 0 ^ a * fGi 0 1 ^ (p₂.1 - a) * fGi 1 0 ^ (p₁.1 - a) *
          fGi 1 1 ^ (d - p₂.1 - (p₁.1 - a)))
  rw [hdet, hset, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Icc] at ha
  have hsub : d - p₁.1 - (p₂.1 - a) = d - p₂.1 - (p₁.1 - a) := by omega
  simp only [star_mul', star_div₀, star_pow, he 0 0, he 1 0, he 0 1, he 1 1]
  rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, hsub]
  have hfac : (((Real.sqrt ((p₂.1 ! * (d - p₂.1)! * p₁.1 ! * (d - p₁.1)! : ℕ) : ℝ) /
      ((a ! * (p₁.1 - a)! * (p₂.1 - a)! * (d - p₂.1 - (p₁.1 - a))! : ℕ) : ℝ)) : ℂ)) =
      (((Real.sqrt ((p₁.1 ! * (d - p₁.1)! * p₂.1 ! * (d - p₂.1)! : ℕ) : ℝ) /
      ((a ! * (p₂.1 - a)! * (p₁.1 - a)! * (d - p₂.1 - (p₁.1 - a))! : ℕ) : ℝ)) : ℂ)) := by
    congr 1
    · congr 1; congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hfac]; ring

/-- Irreducible unitary representation $\pi_{j,n}$ of $U(2)$ on
$\mathrm{Sym}^{2j}(\mathbb{C}^2) \otimes \det^{j+n}$ (`d = 2j`, `s = j + n`). -/
def u2Irrep (d : ℕ) (s : ℤ) :
    Representation ℂ (Matrix.unitaryGroup (Fin 2) ℂ) (EuclideanSpace ℂ (Fin (d + 1))) :=
  (Matrix.toLpLinAlgEquiv (p := 2)).toMonoidHom.comp
    ⟨⟨u2IrrepMatrix d s, u2IrrepMatrix_one d s⟩, u2IrrepMatrix_mul d s⟩

/-- Definitional matrix-entry formula for `u2Irrep`. -/
theorem u2Irrep_def (d : ℕ) (s : ℤ) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    u2Irrep d s g = (Matrix.toLpLinAlgEquiv (p := 2)) (Matrix.of fun p₁ p₂ =>
      g.1.det ^ s *
        ∑ a ∈ Finset.Icc (p₁.1 + p₂.1 - d) (min p₁.1 p₂.1),
          ((Real.sqrt ((p₁.1 ! * (d - p₁.1)! * p₂.1 ! * (d - p₂.1)! : ℕ) : ℝ) /
            ((a ! * (p₂.1 - a)! * (p₁.1 - a)! * (d - p₂.1 - (p₁.1 - a))! : ℕ) : ℝ)) : ℂ) *
            (g⁻¹).1 0 0 ^ a *
            (g⁻¹).1 0 1 ^ (p₂.1 - a) *
            (g⁻¹).1 1 0 ^ (p₁.1 - a) *
            (g⁻¹).1 1 1 ^ (d - p₂.1 - (p₁.1 - a))) := by
  change Matrix.toLpLinAlgEquiv (p := 2) (u2IrrepMatrix d s g) = _
  congr 1; ext p₁ p₂; exact u2IrrepMatrix_eq_sum d s g p₁ p₂

/-- Every `u2Irrep d s` is a unitary representation on `EuclideanSpace ℂ (Fin (d + 1))`. -/
theorem u2Irrep_isUnitary (d : ℕ) (s : ℤ) (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (x y : EuclideanSpace ℂ (Fin (d + 1))) :
    inner ℂ (u2Irrep d s g x) (u2Irrep d s g y) = inner ℂ x y := by
  have hconj : (u2IrrepMatrix d s g)ᴴ = u2IrrepMatrix d s g⁻¹ := by
    ext p₂ p₁; exact (u2IrrepMatrix_inv d s g p₁ p₂).symm
  have hadj : (u2Irrep d s g).adjoint = u2Irrep d s g⁻¹ := by
    change ((u2IrrepMatrix d s g).toEuclideanLin).adjoint = (u2IrrepMatrix d s g⁻¹).toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]
  calc inner ℂ (u2Irrep d s g x) (u2Irrep d s g y)
      = inner ℂ x ((u2Irrep d s g).adjoint (u2Irrep d s g y)) :=
          (LinearMap.adjoint_inner_right _ _ _).symm
    _ = inner ℂ x ((u2Irrep d s g⁻¹ * u2Irrep d s g) y) := by rw [hadj]; rfl
    _ = inner ℂ x y := by rw [← map_mul, inv_mul_cancel, map_one]; rfl

/-- The small Wigner $d$-function $d^{(j,n)}_{m_1,m_2}(\theta)$, returning `0`
outside admissible half-integer spin/weights. -/
def wignerSmallD (j m₁ m₂ : ℚ) (θ : ℝ) : ℝ :=
  if 0 ≤ j ∧ (2 * j).den = 1 ∧ m₁ ∈ weightFinset j ∧ m₂ ∈ weightFinset j then
    let lo : ℕ := Int.toNat ⌊m₁ - m₂⌋
    let hi : ℕ := min (Int.toNat ⌊j - m₂⌋) (Int.toNat ⌊j + m₁⌋)
    ∑ p ∈ Finset.Icc lo hi,
      ((-1 : ℝ) ^ Int.toNat (⌊m₂ - m₁⌋ + p) /
        (((Int.toNat ⌊j + m₁⌋ - p)! * p ! * (Int.toNat (⌊m₂ - m₁⌋ + p))! *
          (Int.toNat ⌊j - m₂⌋ - p)! : ℕ) : ℝ)) *
        Real.sin (θ / 2) ^ Int.toNat (⌊m₂ - m₁⌋ + 2 * p) *
        Real.cos (θ / 2) ^ (Int.toNat ⌊2 * j + m₁ - m₂⌋ - 2 * p)
  else 0

/-- Definitional expansion of `wignerSmallD`. -/
theorem wignerSmallD_def (j m₁ m₂ : ℚ) (θ : ℝ) :
    wignerSmallD j m₁ m₂ θ =
      if 0 ≤ j ∧ (2 * j).den = 1 ∧ m₁ ∈ weightFinset j ∧ m₂ ∈ weightFinset j then
        let lo : ℕ := Int.toNat ⌊m₁ - m₂⌋
        let hi : ℕ := min (Int.toNat ⌊j - m₂⌋) (Int.toNat ⌊j + m₁⌋)
        ∑ p ∈ Finset.Icc lo hi,
          ((-1 : ℝ) ^ Int.toNat (⌊m₂ - m₁⌋ + p) /
            (((Int.toNat ⌊j + m₁⌋ - p)! * p ! * (Int.toNat (⌊m₂ - m₁⌋ + p))! *
              (Int.toNat ⌊j - m₂⌋ - p)! : ℕ) : ℝ)) *
            Real.sin (θ / 2) ^ Int.toNat (⌊m₂ - m₁⌋ + 2 * p) *
            Real.cos (θ / 2) ^ (Int.toNat ⌊2 * j + m₁ - m₂⌋ - 2 * p)
      else 0 := (rfl)

/-- Wigner $D$-function $W^{(j,n)}_{m_1,m_2}(g) = \langle v^j_{m_1}, \pi_{j,n}(g) v^j_{m_2} \rangle$
(`inner ℂ (u2Irrep d s g e_{m₂}) e_{m₁}` in Mathlib's conjugate-first inner product), returning `0`
outside admissible spin-charge $(j, n)$ and weights $m_1, m_2$. -/
def wignerD (j n m₁ m₂ : ℚ) (g : Matrix.unitaryGroup (Fin 2) ℂ) : ℂ :=
  if 0 ≤ j ∧ (2 * j).den = 1 ∧ (j + n).den = 1 ∧
      m₁ ∈ weightFinset j ∧ m₂ ∈ weightFinset j then
    let d : ℕ := (2 * j).num.toNat
    let s : ℤ := (j + n).num
    let p₁ : Fin (d + 1) := Fin.ofNat (d + 1) (Int.toNat ⌊j - m₁⌋)
    let p₂ : Fin (d + 1) := Fin.ofNat (d + 1) (Int.toNat ⌊j - m₂⌋)
    inner ℂ (u2Irrep d s g (EuclideanSpace.single p₂ 1)) (EuclideanSpace.single p₁ 1)
  else 0

/-- Definitional expansion of `wignerD`. -/
theorem wignerD_def (j n m₁ m₂ : ℚ) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    wignerD j n m₁ m₂ g =
      if 0 ≤ j ∧ (2 * j).den = 1 ∧ (j + n).den = 1 ∧
          m₁ ∈ weightFinset j ∧ m₂ ∈ weightFinset j then
        let d : ℕ := (2 * j).num.toNat
        let s : ℤ := (j + n).num
        let p₁ : Fin (d + 1) := Fin.ofNat (d + 1) (Int.toNat ⌊j - m₁⌋)
        let p₂ : Fin (d + 1) := Fin.ofNat (d + 1) (Int.toNat ⌊j - m₂⌋)
        inner ℂ (u2Irrep d s g (EuclideanSpace.single p₂ 1)) (EuclideanSpace.single p₁ 1)
      else 0 := (rfl)

private lemma weight_idx_val {j m : ℚ} {d : ℕ} (hj : j = (d : ℚ) / 2) (hm : IsWeight j m) :
    ∃ p : ℕ, p ≤ d ∧ j - m = (p : ℚ) ∧ Int.toNat ⌊j - m⌋ = p ∧
      Int.toNat ⌊j + m⌋ = d - p ∧ (Fin.ofNat (d + 1) (Int.toNat ⌊j - m⌋)).1 = p := by
  obtain ⟨h1, h2, p, hjm⟩ := hm
  have hpd : p ≤ d := by exact_mod_cast show (p : ℚ) ≤ (d : ℚ) by rw [← hjm, hj]; linarith
  have hfp : Int.toNat ⌊j - m⌋ = p := floor_rat_eq_of_nat hjm
  have hjp : j + m = ((d - p : ℕ) : ℚ) := by rw [Nat.cast_sub hpd]; linarith [hj]
  refine ⟨p, hpd, hjm, hfp, floor_rat_eq_of_nat hjp, ?_⟩
  rw [hfp, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hpd)]

private lemma wignerD_eq_star_matrix {j n m₁ m₂ : ℚ} {d : ℕ} {s : ℤ}
    (hj : j = (d : ℚ) / 2) (hn : j + n = (s : ℚ)) (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    wignerD j n m₁ m₂ g =
      star (u2IrrepMatrix d s g (Fin.ofNat (d + 1) (Int.toNat ⌊j - m₁⌋))
        (Fin.ofNat (d + 1) (Int.toNat ⌊j - m₂⌋))) := by
  have hcond : 0 ≤ j ∧ (2 * j).den = 1 ∧ (j + n).den = 1 ∧
      m₁ ∈ weightFinset j ∧ m₂ ∈ weightFinset j :=
    ⟨by rw [hj]; positivity, ((two_mul_eq_nat_iff j).mpr ⟨d, hj⟩).2,
      (int_add_den_one_iff (j + n)).mpr ⟨s, hn⟩,
      (mem_weightFinset_iff ⟨d, hj⟩).mpr hm₁, (mem_weightFinset_iff ⟨d, hj⟩).mpr hm₂⟩
  have hd : (2 * j).num.toNat = d := two_mul_toNat_of_half hj
  have hs : (j + n).num = s := by rw [hn, Rat.num_intCast]
  rw [wignerD_def, ite_true_eq hcond]
  dsimp only
  rw [hd, hs, EuclideanSpace.inner_single_right, one_mul]
  change star ((Matrix.toLpLinAlgEquiv (p := 2) (u2IrrepMatrix d s g)
    (EuclideanSpace.single (Fin.ofNat (d + 1) (Int.toNat ⌊j - m₂⌋)) 1))
    (Fin.ofNat (d + 1) (Int.toNat ⌊j - m₁⌋))) = _
  simp [Matrix.mulVec_single]

theorem wignerD_one {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) :
    wignerD j n m₁ m₂ 1 = if m₁ = m₂ then 1 else 0 := by
  obtain ⟨⟨d, hj⟩, ⟨s, hn⟩⟩ := hsc
  rw [wignerD_eq_star_matrix hj hn hm₁ hm₂, u2IrrepMatrix_one]
  obtain ⟨p₁, _, hjm₁, _, _, hval₁⟩ := weight_idx_val hj hm₁
  obtain ⟨p₂, _, hjm₂, _, _, hval₂⟩ := weight_idx_val hj hm₂
  simp only [Matrix.one_apply]
  split_ifs with hfin hm
  · simp
  · exfalso; apply hm
    have hp : p₁ = p₂ := by rw [← hval₁, ← hval₂, hfin]
    linarith [show (p₁ : ℚ) = (p₂ : ℚ) from congrArg Nat.cast hp]
  · exfalso; apply hfin; apply Fin.ext; rw [hval₁, hval₂]
    exact_mod_cast show (p₁ : ℚ) = (p₂ : ℚ) by linarith
  · simp

theorem wignerD_mul {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (g h : Matrix.unitaryGroup (Fin 2) ℂ) :
    wignerD j n m₁ m₂ (g * h) =
      ∑ m₃ ∈ weightFinset j, wignerD j n m₁ m₃ g * wignerD j n m₃ m₂ h := by
  obtain ⟨⟨d, hj⟩, ⟨s, hn⟩⟩ := hsc
  rw [wignerD_eq_star_matrix hj hn hm₁ hm₂, u2IrrepMatrix_mul, Matrix.mul_apply, star_sum]
  have hcond : 0 ≤ j ∧ (2 * j).den = 1 := (two_mul_eq_nat_iff j).mpr ⟨d, hj⟩
  rw [weightFinset_def, ite_true_eq hcond, two_mul_toNat_of_half hj]
  rw [Finset.sum_image]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    have hm₃ : IsWeight j (j - (p₃.1 : ℚ)) := (mem_weightFinset_iff ⟨d, hj⟩).mp (by
      rw [weightFinset_def, ite_true_eq hcond, two_mul_toNat_of_half hj]
      exact Finset.mem_image_of_mem _ (mem_range.mpr p₃.2))
    rw [wignerD_eq_star_matrix hj hn hm₁ hm₃, wignerD_eq_star_matrix hj hn hm₃ hm₂, star_mul']
    have hidx : Fin.ofNat (d + 1) (Int.toNat ⌊j - (j - (p₃.1 : ℚ))⌋) = p₃ := by
      apply Fin.ext
      rw [floor_rat_eq_of_nat (by ring), Fin.val_ofNat, Nat.mod_eq_of_lt p₃.2]
    rw [hidx, mul_comm]
  · intro a _ b _ hab; exact_mod_cast show (a : ℚ) = (b : ℚ) by linarith

theorem wignerD_inv {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    wignerD j n m₁ m₂ g⁻¹ = star (wignerD j n m₂ m₁ g) := by
  obtain ⟨⟨d, hj⟩, ⟨s, hn⟩⟩ := hsc
  rw [wignerD_eq_star_matrix hj hn hm₁ hm₂, wignerD_eq_star_matrix hj hn hm₂ hm₁,
    u2IrrepMatrix_inv, star_star]

/-- Explicit Euler-angle formula for `wignerD`. -/
theorem wignerD_u2Euler {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (ζ ψ θ phi : ℝ) :
    wignerD j n m₁ m₂ (u2Euler ζ ψ θ phi) =
      (wignerNormC j m₁ : ℂ) * (wignerNormC j m₂ : ℂ) *
        cexp (I * (n : ℂ) * ζ) * cexp (I * ((m₁ : ℂ) * ψ + (m₂ : ℂ) * phi)) *
        (wignerSmallD j m₁ m₂ θ : ℂ) := by
  obtain ⟨⟨d, hj⟩, ⟨s, hn⟩⟩ := hsc
  obtain ⟨p₁, hp₁d, hjm₁, hfp₁, hjp₁, hval₁⟩ := weight_idx_val hj hm₁
  obtain ⟨p₂, hp₂d, hjm₂, hfp₂, hjp₂, hval₂⟩ := weight_idx_val hj hm₂
  have hcond : 0 ≤ j ∧ (2 * j).den = 1 := (two_mul_eq_nat_iff j).mpr ⟨d, hj⟩
  have hcondD : 0 ≤ j ∧ (2 * j).den = 1 ∧ m₁ ∈ weightFinset j ∧ m₂ ∈ weightFinset j :=
    ⟨hcond.1, hcond.2, (mem_weightFinset_iff ⟨d, hj⟩).mpr hm₁,
      (mem_weightFinset_iff ⟨d, hj⟩).mpr hm₂⟩
  have hdet : star ((u2Euler ζ ψ θ phi).1.det ^ s) = cexp (I * (s : ℂ) * ζ) := by
    rw [det_u2Euler, star_zpow₀, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_int_mul]
    congr 1; simp; ring
  have hu00 : (u2Euler ζ ψ θ phi : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      cexp (I / 2 * (-(ζ : ℂ) - phi - ψ)) * (Real.cos (θ / 2) : ℂ) := by
    rw [u2Euler_coe_apply]; rfl
  have hu10 : (u2Euler ζ ψ θ phi : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      cexp (I / 2 * (-(ζ : ℂ) - phi + ψ)) * (Real.sin (θ / 2) : ℂ) := by
    rw [u2Euler_coe_apply]; rfl
  have hu01 : (u2Euler ζ ψ θ phi : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      -cexp (I / 2 * (-(ζ : ℂ) + phi - ψ)) * (Real.sin (θ / 2) : ℂ) := by
    rw [u2Euler_coe_apply]; rfl
  have hu11 : (u2Euler ζ ψ θ phi : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      cexp (I / 2 * (-(ζ : ℂ) + phi + ψ)) * (Real.cos (θ / 2) : ℂ) := by
    rw [u2Euler_coe_apply]; rfl
  generalize hg : u2Euler ζ ψ θ phi = g at hdet hu00 hu10 hu01 hu11 ⊢
  clear hg
  let fG : Fin 2 → Fin 2 → ℂ := fun i k => g.1 i k
  let fGi : Fin 2 → Fin 2 → ℂ := fun i k => (g⁻¹).1 i k
  have he (i k : Fin 2) : star (fGi i k) = fG k i := by
    dsimp only [fG, fGi]
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_star]
  have hu00' : fG 0 0 = cexp (I / 2 * (-(ζ : ℂ) - phi - ψ)) * (Real.cos (θ / 2) : ℂ) := hu00
  have hu10' : fG 1 0 = cexp (I / 2 * (-(ζ : ℂ) - phi + ψ)) * (Real.sin (θ / 2) : ℂ) := hu10
  have hu01' : fG 0 1 = -cexp (I / 2 * (-(ζ : ℂ) + phi - ψ)) * (Real.sin (θ / 2) : ℂ) := hu01
  have hu11' : fG 1 1 = cexp (I / 2 * (-(ζ : ℂ) + phi + ψ)) * (Real.cos (θ / 2) : ℂ) := hu11
  rw [wignerD_eq_star_matrix hj hn hm₁ hm₂, u2IrrepMatrix_eq_sum, star_mul', star_sum]
  have hfin1 : (Fin.ofNat (d + 1) (Int.toNat ⌊j - m₁⌋)).1 = p₁ := hval₁
  have hfin2 : (Fin.ofNat (d + 1) (Int.toNat ⌊j - m₂⌋)).1 = p₂ := hval₂
  rw [hfin1, hfin2]
  have hn_cast : (n : ℂ) = (s : ℂ) - (d : ℂ) / 2 := by
    have hq : n = (s : ℚ) - (d : ℚ) / 2 := by linarith
    rw [hq]; push_cast; rfl
  have hm₁_cast : (m₁ : ℂ) = (d : ℂ) / 2 - (p₁ : ℂ) := by
    have hq : m₁ = (d : ℚ) / 2 - (p₁ : ℚ) := by linarith
    rw [hq]; push_cast; rfl
  have hm₂_cast : (m₂ : ℂ) = (d : ℂ) / 2 - (p₂ : ℂ) := by
    have hq : m₂ = (d : ℚ) / 2 - (p₂ : ℚ) := by linarith
    rw [hq]; push_cast; rfl
  have hnorm : (wignerNormC j m₁ : ℂ) * (wignerNormC j m₂ : ℂ) =
      (Real.sqrt ((p₁ ! * (d - p₁)! * p₂ ! * (d - p₂)! : ℕ) : ℝ) : ℂ) := by
    rw [wignerNormC_def, wignerNormC_def, hfp₁, hjp₁, hfp₂, hjp₂]
    push_cast; rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 2; ring
  have hm12 : ⌊m₁ - m₂⌋ = (p₂ : ℤ) - (p₁ : ℤ) := by
    have : m₁ - m₂ = ((p₂ - p₁ : ℤ) : ℚ) := by push_cast; linarith
    rw [this, Int.floor_intCast]
  have hm21 : ⌊m₂ - m₁⌋ = (p₁ : ℤ) - (p₂ : ℤ) := by
    have : m₂ - m₁ = ((p₁ - p₂ : ℤ) : ℚ) := by push_cast; linarith
    rw [this, Int.floor_intCast]
  have h2j : Int.toNat ⌊2 * j + m₁ - m₂⌋ = p₂ + (d - p₁) := by
    apply floor_rat_eq_of_nat
    rw [Nat.cast_add, Nat.cast_sub hp₁d]; linarith
  rw [wignerSmallD_def, ite_true_eq hcondD]
  dsimp only
  rw [hm12, hm21, hfp₂, hjp₁, h2j]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast]
  rw [Finset.mul_sum, Finset.mul_sum]
  change ∑ a ∈ Finset.Icc (p₁ + p₂ - d) (min p₁ p₂),
      star (g.1.det ^ s) *
        star (((Real.sqrt ((p₁ ! * (d - p₁)! * p₂ ! * (d - p₂)! : ℕ) : ℝ) /
          ((a ! * (p₂ - a)! * (p₁ - a)! * (d - p₂ - (p₁ - a))! : ℕ) : ℝ)) : ℂ) *
          fGi 0 0 ^ a *
          fGi 0 1 ^ (p₂ - a) *
          fGi 1 0 ^ (p₁ - a) *
          fGi 1 1 ^ (d - p₂ - (p₁ - a))) =
    ∑ p ∈ Finset.Icc ((p₂ : ℤ) - (p₁ : ℤ)).toNat (min p₂ (d - p₁)),
      (wignerNormC j m₁ : ℂ) * (wignerNormC j m₂ : ℂ) *
        cexp (I * (n : ℂ) * ζ) * cexp (I * ((m₁ : ℂ) * ψ + (m₂ : ℂ) * phi)) *
        ((-1 : ℂ) ^ Int.toNat ((p₁ : ℤ) - (p₂ : ℤ) + p) /
          (((d - p₁ - p)! * p ! * (Int.toNat ((p₁ : ℤ) - (p₂ : ℤ) + p))! * (p₂ - p)! : ℕ) : ℂ) *
          (Real.sin (θ / 2) : ℂ) ^ Int.toNat ((p₁ : ℤ) - (p₂ : ℤ) + 2 * p) *
          (Real.cos (θ / 2) : ℂ) ^ (p₂ + (d - p₁) - 2 * p))
  simp only [hdet, star_mul', star_div₀, star_pow, he 0 0, he 0 1, he 1 0, he 1 1,
    hu00', hu10', hu01', hu11']
  clear hm₁ hm₂ hj hn hjm₁ hfp₁ hjp₁ hval₁ hjm₂ hfp₂ hjp₂ hval₂ hcond hcondD
    hu00 hu10 hu01 hu11 hu00' hu10' hu01' hu11' he hdet hfin1 hfin2 hm12 hm21 h2j fG fGi g
  refine Finset.sum_bij (fun a _ => p₂ - a) ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_Icc] at ha ⊢
    clear hn_cast hm₁_cast hm₂_cast hnorm; omega
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_Icc] at ha₁ ha₂
    have := le_trans ha₁.2 (min_le_right _ _)
    have := le_trans ha₂.2 (min_le_right _ _)
    clear hn_cast hm₁_cast hm₂_cast hnorm; omega
  · intro p hp; rw [Finset.mem_Icc] at hp
    clear hn_cast hm₁_cast hm₂_cast hnorm
    refine ⟨p₂ - p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro a ha
    rw [Finset.mem_Icc] at ha
    have ha1 : a ≤ p₁ := le_trans ha.2 (min_le_left _ _)
    have ha2 : a ≤ p₂ := le_trans ha.2 (min_le_right _ _)
    have hap : p₁ - a ≤ d - p₂ := by clear hn_cast hm₁_cast hm₂_cast hnorm; omega
    have hpa : p₂ - (p₂ - a) = a := by clear hn_cast hm₁_cast hm₂_cast hnorm; omega
    have hp1m : Int.toNat ((p₁ : ℤ) - (p₂ : ℤ) + (p₂ - a : ℕ)) = p₁ - a := by
      clear hn_cast hm₁_cast hm₂_cast hnorm; omega
    have hsin_pow : Int.toNat ((p₁ : ℤ) - (p₂ : ℤ) + 2 * (p₂ - a : ℕ)) =
        (p₂ - a) + (p₁ - a) := by clear hn_cast hm₁_cast hm₂_cast hnorm; omega
    have hcos_pow : p₂ + (d - p₁) - 2 * (p₂ - a) = a + (d - p₂ - (p₁ - a)) := by
      clear hn_cast hm₁_cast hm₂_cast hnorm; omega
    have hdp : d - p₁ - (p₂ - a) = d - p₂ - (p₁ - a) := by
      clear hn_cast hm₁_cast hm₂_cast hnorm; omega
    rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_natCast,
      ← hnorm, hn_cast, hm₁_cast, hm₂_cast, hpa, hp1m, hsin_pow, hcos_pow, hdp]
    have hE00 := Complex.exp_nat_mul (I / 2 * (-(ζ : ℂ) - phi - ψ)) a
    have hE10 := Complex.exp_nat_mul (I / 2 * (-(ζ : ℂ) - phi + ψ)) (p₂ - a)
    have hE01 : (-cexp (I / 2 * (-(ζ : ℂ) + phi - ψ)) * (Real.sin (θ / 2) : ℂ)) ^ (p₁ - a) =
        (-1 : ℂ) ^ (p₁ - a) * cexp ((p₁ - a : ℕ) * (I / 2 * (-(ζ : ℂ) + phi - ψ))) *
          (Real.sin (θ / 2) : ℂ) ^ (p₁ - a) := by
      rw [mul_pow, neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
    have hE11 := Complex.exp_nat_mul (I / 2 * (-(ζ : ℂ) + phi + ψ)) (d - p₂ - (p₁ - a))
    rw [mul_pow, ← hE00, mul_pow, ← hE10, hE01, mul_pow, ← hE11]
    have hphase : cexp (I * (s : ℂ) * ζ) *
        (cexp (a * (I / 2 * (-(ζ : ℂ) - phi - ψ))) *
         cexp ((p₂ - a : ℕ) * (I / 2 * (-(ζ : ℂ) - phi + ψ))) *
         cexp ((p₁ - a : ℕ) * (I / 2 * (-(ζ : ℂ) + phi - ψ))) *
         cexp ((d - p₂ - (p₁ - a) : ℕ) * (I / 2 * (-(ζ : ℂ) + phi + ψ)))) =
        cexp (I * ((s : ℂ) - (d : ℂ) / 2) * ζ) *
          cexp (I * (((d : ℂ) / 2 - (p₁ : ℂ)) * ψ + ((d : ℂ) / 2 - (p₂ : ℂ)) * phi)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1
      rw [Nat.cast_sub ha2, Nat.cast_sub ha1, Nat.cast_sub hap, Nat.cast_sub hp₂d, Nat.cast_sub ha1]
      ring
    have hfac_comm : ((a ! * (p₂ - a)! * (p₁ - a)! * (d - p₂ - (p₁ - a))! : ℕ) : ℂ) =
        (((d - p₂ - (p₁ - a))! * (p₂ - a)! * (p₁ - a)! * a ! : ℕ) : ℂ) := by
      push_cast; ring
    rw [hfac_comm, pow_add (Real.sin (θ / 2) : ℂ), pow_add (Real.cos (θ / 2) : ℂ)]
    calc cexp (I * (s : ℂ) * ζ) *
          (((wignerNormC j m₁ : ℂ) * (wignerNormC j m₂ : ℂ)) /
            (((d - p₂ - (p₁ - a))! * (p₂ - a)! * (p₁ - a)! * a ! : ℕ) : ℂ) *
            (cexp (↑a * (I / 2 * (-↑ζ - ↑phi - ↑ψ))) * (Real.cos (θ / 2) : ℂ) ^ a) *
            (cexp (↑(p₂ - a) * (I / 2 * (-↑ζ - ↑phi + ↑ψ))) * (Real.sin (θ / 2) : ℂ) ^ (p₂ - a)) *
            ((-1 : ℂ) ^ (p₁ - a) * cexp (↑(p₁ - a) * (I / 2 * (-↑ζ + ↑phi - ↑ψ))) *
              (Real.sin (θ / 2) : ℂ) ^ (p₁ - a)) *
            (cexp (↑(d - p₂ - (p₁ - a)) * (I / 2 * (-↑ζ + ↑phi + ↑ψ))) *
              (Real.cos (θ / 2) : ℂ) ^ (d - p₂ - (p₁ - a))))
        = ((wignerNormC j m₁ : ℂ) * (wignerNormC j m₂ : ℂ)) *
            (cexp (I * ↑s * ↑ζ) * (cexp (↑a * (I / 2 * (-↑ζ - ↑phi - ↑ψ))) *
              cexp (↑(p₂ - a) * (I / 2 * (-↑ζ - ↑phi + ↑ψ))) *
              cexp (↑(p₁ - a) * (I / 2 * (-↑ζ + ↑phi - ↑ψ))) *
              cexp (↑(d - p₂ - (p₁ - a)) * (I / 2 * (-↑ζ + ↑phi + ↑ψ))))) *
            ((-1 : ℂ) ^ (p₁ - a) /
              (((d - p₂ - (p₁ - a))! * (p₂ - a)! * (p₁ - a)! * a ! : ℕ) : ℂ) *
              ((Real.sin (θ / 2) : ℂ) ^ (p₂ - a) * (Real.sin (θ / 2) : ℂ) ^ (p₁ - a)) *
              ((Real.cos (θ / 2) : ℂ) ^ a * (Real.cos (θ / 2) : ℂ) ^ (d - p₂ - (p₁ - a)))) := by
            ring
      _ = _ := by rw [hphase]; ring

/-- Specialization of `wignerD_u2Euler` at $\theta = 0, \phi = 0$. -/
theorem wignerD_u2Euler_theta_zero {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (ζ ψ : ℝ) :
    wignerD j n m₁ m₂ (u2Euler ζ ψ 0 0) =
      if m₁ = m₂ then cexp (I * (n : ℂ) * ζ + I * (m₁ : ℂ) * ψ) else 0 := by
  rw [wignerD_u2Euler hsc hm₁ hm₂ ζ ψ 0 0]
  obtain ⟨⟨d, hj⟩, _⟩ := hsc
  obtain ⟨p₁, hp₁d, hjm₁, hfp₁, hjp₁, _⟩ := weight_idx_val hj hm₁
  obtain ⟨p₂, hp₂d, hjm₂, hfp₂, hjp₂, _⟩ := weight_idx_val hj hm₂
  have hcondD : 0 ≤ j ∧ (2 * j).den = 1 ∧ m₁ ∈ weightFinset j ∧ m₂ ∈ weightFinset j :=
    ⟨by rw [hj]; positivity, ((two_mul_eq_nat_iff j).mpr ⟨d, hj⟩).2,
      (mem_weightFinset_iff ⟨d, hj⟩).mpr hm₁, (mem_weightFinset_iff ⟨d, hj⟩).mpr hm₂⟩
  rw [wignerSmallD_def, ite_true_eq hcondD]
  dsimp only
  simp only [zero_div, Real.sin_zero, Real.cos_zero, one_pow, mul_one, hjp₁, hfp₂]
  have hm12 : ⌊m₁ - m₂⌋ = (p₂ : ℤ) - (p₁ : ℤ) := by
    have : m₁ - m₂ = ((p₂ - p₁ : ℤ) : ℚ) := by push_cast; linarith
    rw [this, Int.floor_intCast]
  have hm21 : ⌊m₂ - m₁⌋ = (p₁ : ℤ) - (p₂ : ℤ) := by
    have : m₂ - m₁ = ((p₁ - p₂ : ℤ) : ℚ) := by push_cast; linarith
    rw [this, Int.floor_intCast]
  rw [hm12, hm21]
  clear hm₁ hm₂ hj hcondD hm12 hm21 hfp₂ hjp₂
  split_ifs with hm
  · subst hm
    have heq : p₁ = p₂ := by linarith [show (p₁ : ℚ) = (p₂ : ℚ) by linarith]
    subst heq
    simp only [sub_self, Int.toNat_zero, zero_add]
    have hsum0 : ∑ p ∈ Finset.Icc 0 (min p₁ (d - p₁)),
        ((-1 : ℝ) ^ Int.toNat (p : ℤ) /
          (((d - p₁ - p)! * p ! * (Int.toNat (p : ℤ))! * (p₁ - p)! : ℕ) : ℝ)) *
          (0 : ℝ) ^ Int.toNat (2 * (p : ℤ)) =
        1 / (((d - p₁)! * p₁ ! : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single 0]
      · simp [mul_comm]
      · intro p _ hp
        have hexp : Int.toNat (2 * (p : ℤ)) ≠ 0 := by clear hjm₁ hjm₂ hfp₁ hjp₁; omega
        simp [zero_pow hexp]
      · intro h0; exfalso; exact h0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
    rw [hsum0]
    have hsq : ((wignerNormC j m₁ : ℂ) * (wignerNormC j m₁ : ℂ)) *
        ((1 / (((d - p₁)! * p₁ ! : ℕ) : ℝ) : ℝ) : ℂ) = 1 := by
      have hpos : (((d - p₁)! * p₁ ! : ℕ) : ℝ) ≠ 0 := by positivity
      rw [wignerNormC_def, hfp₁, hjp₁, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
        Real.sqrt_mul_self (by positivity), ← Complex.ofReal_mul, one_div,
        mul_inv_cancel₀ hpos, Complex.ofReal_one]
    calc (wignerNormC j m₁ : ℂ) * (wignerNormC j m₁ : ℂ) *
          cexp (I * (n : ℂ) * ζ) * cexp (I * ((m₁ : ℂ) * ψ + (m₁ : ℂ) * (0 : ℝ))) *
          ((1 / (((d - p₁)! * p₁ ! : ℕ) : ℝ) : ℝ) : ℂ)
        = (((wignerNormC j m₁ : ℂ) * (wignerNormC j m₁ : ℂ)) *
            ((1 / (((d - p₁)! * p₁ ! : ℕ) : ℝ) : ℝ) : ℂ)) *
          (cexp (I * (n : ℂ) * ζ) * cexp (I * ((m₁ : ℂ) * ψ))) := by
            simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring
      _ = _ := by rw [hsq, one_mul, ← Complex.exp_add]; congr 1; ring
  · have hpne : p₁ ≠ p₂ :=
      fun h => hm (by linarith [show (p₁ : ℚ) = (p₂ : ℚ) from congrArg Nat.cast h])
    clear hjm₁ hjm₂ hfp₁ hjp₁ hm
    have hzero : ∑ p ∈ Finset.Icc ((p₂ : ℤ) - (p₁ : ℤ)).toNat (min p₂ (d - p₁)),
        ((-1 : ℝ) ^ Int.toNat ((p₁ : ℤ) - (p₂ : ℤ) + p) /
          (((d - p₁ - p)! * p ! * (Int.toNat ((p₁ : ℤ) - (p₂ : ℤ) + p))! * (p₂ - p)! : ℕ) : ℝ)) *
          (0 : ℝ) ^ Int.toNat ((p₁ : ℤ) - (p₂ : ℤ) + 2 * p) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_Icc] at hp
      have hexp : Int.toNat ((p₁ : ℤ) - (p₂ : ℤ) + 2 * p) ≠ 0 := by omega
      simp [zero_pow hexp]
    rw [hzero]; simp

/-- Diagonal action on $e^{\alpha \gamma_0} e^{\beta \gamma_3}$. -/
theorem wignerD_u2OneParam_zero_mul_three {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (α β : ℝ) :
    wignerD j n m₁ m₂ (u2OneParam 0 α * u2OneParam 3 β) =
      if m₁ = m₂ then cexp (-(I * (n : ℂ) * α + I * (m₁ : ℂ) * β)) else 0 := by
  have heq : u2OneParam 0 α * u2OneParam 3 β = u2Euler (-α) (-β) 0 0 := by
    simp [u2Euler_def]
  rw [heq, wignerD_u2Euler_theta_zero hsc hm₁ hm₂]
  split_ifs with hm
  · congr 1; push_cast; ring
  · rfl

end U2IrrepAndWignerD

end Papers.arxiv_1909_01510

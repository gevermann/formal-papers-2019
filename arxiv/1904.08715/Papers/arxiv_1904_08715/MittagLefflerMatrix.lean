module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Madhuri Patil, Sachin Bhalekar, "Analysis of solution trajectories of linear fractional order
systems", arXiv:1904.08715v1, https://arxiv.org/abs/1904.08715v1 (Pramana 94.1 (2020): 1-14,
DOI: 10.1007/s12043-020-01951-8). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Matrix-Variate Mittag-Leffler Functions and Linear Caputo Fractional Systems

Develops the matrix-variate one- and two-parameter Mittag-Leffler functions `mittagLeffler`
and `mittagLefflerOne` on finite real square matrices `Matrix n n ℝ`, their series
convergence and algebraic identities, closed-form evaluations on $2 \times 2$ and $3 \times 3$
canonical matrices (`rotScaleMat2`, `jordanMat2`, `rotScaleMat3`), and the
existence, differentiation, Caputo derivative, Volterra equivalence, and uniqueness theory for
homogeneous linear Caputo fractional differential systems ${}_0^C\mathrm{D}_t^\alpha X(t) = A X(t)$
($0 < \alpha < 1$) and classical linear systems $\dot{X}(t) = A X(t)$.

## Main declarations

- `mittagLeffler`, `mittagLefflerOne`: matrix-variate two- and one-parameter
  Mittag-Leffler functions on `Matrix n n ℝ`.
- `summable_mittagLeffler`, `hasSum_mittagLeffler`,
  `summable_mittagLefflerOne`, `hasSum_mittagLefflerOne`: series convergence for
  $\alpha > 0$.
- `Matrix.mittagLeffler_zero`, `Matrix.mittagLefflerOne_zero`, `Matrix.mittagLefflerOne_one`,
  `mittagLeffler_commute`, `mittagLefflerOne_smul_commute`,
  `mittagLeffler_conj`, `mittagLefflerOne_conj`, `mittagLeffler_diagonal`,
  `mittagLefflerOne_diagonal`: algebraic, conjugation, diagonal, and exponential identities.
- `rotScaleMat2`, `jordanMat2`, `rotScaleMat3`: canonical-form matrices with
  closed-form Mittag-Leffler and exponential evaluations (`mittagLeffler_rotScaleMat2`,
  `mittagLefflerOne_rotScaleMat2`, `exp_rotScaleMat2`,
  `mittagLefflerOne_smul_jordanMat2`, `mittagLefflerOne_rotScaleMat3`,
  `exp_rotScaleMat3`).
- `linearODESol`, `hasDerivAt_linearODESol`, `linearODESol_unique`,
  `hasDerivAt_toLp_linearODESol`: classical linear ODE solution and uniqueness.
- `linearFDESol`, `hasDerivAt_linearFDESol`, `caputoDeriv_linearFDESol`,
  `linearFDESol_eq_add_riemannLiouvilleIntegral`, `eq_linearFDESol_of_volterra`,
  `eq_linearFDESol_of_caputoDeriv`, `caputoDeriv_toLp_linearFDESol`: linear Caputo
  fractional differential equation solution, Caputo-derivative verification, Volterra equivalence,
  and uniqueness via Picard iteration bounds.

## Source correspondence

* `1.tex`:
  - Definition `\label{Def 3,2.3}` (eqs. `(3.3)`–`(3.4)`), matrix extension in Theorem
    `\label{Thm 3,2.1}`: `mittagLeffler`, `mittagLefflerOne`,
    `hasSum_mittagLeffler`, `hasSum_mittagLefflerOne`.
  - Theorem `\label{Thm 3,2.1}` (eqs. `(3.8)`–`(3.9)`): `linearFDESol`,
    `caputoDeriv_linearFDESol`, `linearFDESol_eq_add_riemannLiouvilleIntegral`,
    `eq_linearFDESol_of_volterra`, `eq_linearFDESol_of_caputoDeriv`.
  - Canonical-form matrix exponentials and Mittag-Leffler evaluations for Lemma `\label{Lem 3,4.1}`,
    Lemma `\label{Lem 3,4.2}`, Theorem `\label{Thm 3,4.1}`, Theorem `\label{Thm 3,4.2}`, and §5:
    `rotScaleMat2`, `jordanMat2`, `rotScaleMat3`,
    `mittagLefflerOne_rotScaleMat2`, `exp_rotScaleMat2`,
    `mittagLefflerOne_smul_jordanMat2`, `mittagLefflerOne_rotScaleMat3`,
    `exp_rotScaleMat3`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1904_08715

open Matrix

/-! ### Matrix-Variate Mittag-Leffler Definitions and Series Convergence -/

section MittagLeffler

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two-parameter matrix-variate Mittag-Leffler function
$E_{\alpha, \beta}(A) = \sum_{k=0}^\infty \frac{1}{\Gamma(\alpha k + \beta)} A^k$ on real
square matrices. -/
noncomputable def mittagLeffler (α β : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  ∑' k : ℕ, (Real.Gamma (α * k + β))⁻¹ • A ^ k

/-- Definitional unfolding of `mittagLeffler`. -/
lemma mittagLeffler_def (α β : ℝ) (A : Matrix n n ℝ) :
    mittagLeffler α β A = ∑' k : ℕ, (Real.Gamma (α * k + β))⁻¹ • A ^ k := rfl

/-- One-parameter matrix-variate Mittag-Leffler function
$E_\alpha(A) = E_{\alpha, 1}(A)$ on real square matrices. -/
noncomputable def mittagLefflerOne (α : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  mittagLeffler α 1 A

/-- Definitional unfolding of `mittagLefflerOne`. -/
lemma mittagLefflerOne_def (α : ℝ) (A : Matrix n n ℝ) :
    mittagLefflerOne α A = mittagLeffler α 1 A := rfl

private lemma linfty_opNorm_pow_le (A : Matrix n n ℝ) (k : ℕ) :
    open scoped Matrix.Norms.Operator in ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  open scoped Matrix.Norms.Operator in
  rcases k with _ | k
  · rw [pow_zero, pow_zero]
    by_cases hn : Nonempty n
    · exact le_of_eq norm_one
    · have hempty : IsEmpty n := not_nonempty_iff.mp hn
      have h10 : (1 : Matrix n n ℝ) = 0 := Subsingleton.elim _ _
      rw [h10, norm_zero]
      exact zero_le_one
  · exact norm_pow_le' A (Nat.succ_pos k)

private lemma summable_rpow_div_Gamma_norm {α : ℝ} (hα : 0 < α) (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ R ^ k / ‖Real.Gamma (α * k + β)‖ := by
  refine (Complex.summable_pow_div_norm_Gamma (α := (α : ℂ))
    (by simpa using hα) (β : ℂ) hR).congr fun k ↦ ?_
  have hG : (Real.Gamma (α * k + β) : ℂ) = Complex.Gamma ((α : ℂ) * k + (β : ℂ)) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [← hG, Complex.norm_real]

/-- For $\alpha > 0$, the matrix Mittag-Leffler series
$\sum_{k=0}^\infty \Gamma(\alpha k + \beta)^{-1} A^k$ is summable for every matrix $A$. -/
theorem summable_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix n n ℝ) :
    Summable fun k : ℕ ↦ (Real.Gamma (α * k + β))⁻¹ • A ^ k := by
  open scoped Matrix.Norms.Operator in
  have hnorm : Summable fun k : ℕ ↦ ‖(Real.Gamma (α * k + β))⁻¹ • A ^ k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_rpow_div_Gamma_norm hα β (norm_nonneg A))
    rw [norm_smul, norm_inv, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (linfty_opNorm_pow_le A k) (norm_nonneg _)
  exact hnorm.of_norm

/-- For $\alpha > 0$, the matrix Mittag-Leffler series sums to `mittagLeffler α β A`. -/
theorem hasSum_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix n n ℝ) :
    HasSum (fun k : ℕ ↦ (Real.Gamma (α * k + β))⁻¹ • A ^ k) (mittagLeffler α β A) :=
  (summable_mittagLeffler hα β A).hasSum

/-- For $\alpha > 0$, the one-parameter matrix Mittag-Leffler series is summable. -/
theorem summable_mittagLefflerOne {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) :
    Summable fun k : ℕ ↦ (Real.Gamma (α * k + 1))⁻¹ • A ^ k :=
  summable_mittagLeffler hα 1 A

/-- For $\alpha > 0$, the one-parameter matrix Mittag-Leffler series sums to
`mittagLefflerOne α A`. -/
theorem hasSum_mittagLefflerOne {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) :
    HasSum (fun k : ℕ ↦ (Real.Gamma (α * k + 1))⁻¹ • A ^ k) (mittagLefflerOne α A) :=
  hasSum_mittagLeffler hα 1 A

/-- Entrywise series convergence for `mittagLeffler` when $\alpha > 0$. -/
theorem hasSum_mittagLeffler_apply {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix n n ℝ) (i j : n) :
    HasSum (fun k : ℕ ↦ (Real.Gamma (α * k + β))⁻¹ * (A ^ k) i j) (mittagLeffler α β A i j) := by
  let e : Matrix n n ℝ →+ ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toAddMonoidHom
  have he : Continuous e := continuous_id.matrix_elem i j
  refine ((hasSum_mittagLeffler hα β A).map e he).congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply, e]
  simp [smul_eq_mul]

/-- Matrix-vector action series convergence for `mittagLeffler` when $\alpha > 0$. -/
theorem hasSum_mittagLeffler_mulVec {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix n n ℝ)
    (x₀ : n → ℝ) :
    HasSum (fun k : ℕ ↦ (Real.Gamma (α * k + β))⁻¹ • ((A ^ k).mulVec x₀))
      ((mittagLeffler α β A).mulVec x₀) := by
  let e : Matrix n n ℝ →+ (n → ℝ) :=
    { toFun := fun M ↦ M.mulVec x₀
      map_zero' := zero_mulVec x₀
      map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ x₀ }
  have he : Continuous e := continuous_id.matrix_mulVec continuous_const
  refine ((hasSum_mittagLeffler hα β A).map e he).congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply, e, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Matrix.smul_mulVec]

/-! ### Algebraic Identities -/

/-- At the zero matrix, $E_{\alpha, \beta}(0) = \Gamma(\beta)^{-1} I$. -/
@[simp, grind =] theorem mittagLeffler_zero (α β : ℝ) :
    mittagLeffler α β (0 : Matrix n n ℝ) = (Real.Gamma β)⁻¹ • (1 : Matrix n n ℝ) := by
  rw [mittagLeffler_def, tsum_eq_single 0]
  · simp
  · intro k hk
    rw [zero_pow hk, smul_zero]

/-- At the zero matrix, $E_\alpha(0) = I$. -/
@[simp, grind =] theorem mittagLefflerOne_zero (α : ℝ) :
    mittagLefflerOne α (0 : Matrix n n ℝ) = (1 : Matrix n n ℝ) := by
  rw [mittagLefflerOne_def, mittagLeffler_zero, Real.Gamma_one, inv_one, one_smul]

/-- Classical reduction $E_1(A) = \exp(A)$ for every real square matrix $A$. -/
@[simp] theorem mittagLefflerOne_one (A : Matrix n n ℝ) :
    mittagLefflerOne 1 A = NormedSpace.exp A := by
  rw [mittagLefflerOne_def, mittagLeffler_def, NormedSpace.exp_eq_tsum_rat]
  refine tsum_congr fun k ↦ ?_
  rw [one_mul, Real.Gamma_nat_eq_factorial, inv_natCast_smul_eq ℝ ℚ]

/-- If $A$ commutes with $B$, then $A$ commutes with $E_{\alpha, \beta}(B)$. -/
theorem Commute.mittagLeffler_right {α β : ℝ} {A B : Matrix n n ℝ} (h : Commute A B) :
    Commute A (mittagLeffler α β B) := by
  rw [mittagLeffler_def]
  exact Commute.tsum_right A fun k ↦ (h.pow_right k).smul_right _

/-- If $A$ commutes with $B$, then $E_{\alpha, \beta}(A)$ commutes with $B$. -/
theorem Commute.mittagLeffler_left {α β : ℝ} {A B : Matrix n n ℝ} (h : Commute A B) :
    Commute (mittagLeffler α β A) B :=
  Commute.symm (Commute.mittagLeffler_right (Commute.symm h))

/-- Commuting matrices have commuting Mittag-Leffler functions for any parameters. -/
theorem mittagLeffler_commute {α₁ β₁ α₂ β₂ : ℝ} {A B : Matrix n n ℝ} (h : Commute A B) :
    Commute (mittagLeffler α₁ β₁ A) (mittagLeffler α₂ β₂ B) :=
  Commute.mittagLeffler_right (Commute.mittagLeffler_left h)

/-- Scalar multiples of the same matrix have commuting one-parameter Mittag-Leffler matrices:
$E_\alpha(s A) E_\alpha(t A) = E_\alpha(t A) E_\alpha(s A)$. -/
theorem mittagLefflerOne_smul_commute (α s t : ℝ) (A : Matrix n n ℝ) :
    mittagLefflerOne α (s • A) * mittagLefflerOne α (t • A) =
      mittagLefflerOne α (t • A) * mittagLefflerOne α (s • A) :=
  (mittagLeffler_commute (((Commute.refl A).smul_left s).smul_right t)).eq

/-- Similarity invariance of `mittagLeffler` under conjugation by an invertible matrix $U$:
$E_{\alpha, \beta}(U A U^{-1}) = U E_{\alpha, \beta}(A) U^{-1}$. -/
theorem mittagLeffler_conj (α β : ℝ) (U A : Matrix n n ℝ) (hU : IsUnit U) :
    mittagLeffler α β (U * A * U⁻¹) = U * mittagLeffler α β A * U⁻¹ := by
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  let φ : Matrix n n ℝ ≃+ Matrix n n ℝ :=
    { toFun := fun M ↦ U * M * U⁻¹
      invFun := fun M ↦ U⁻¹ * M * U
      left_inv := fun M ↦ calc U⁻¹ * (U * M * U⁻¹) * U
          = (U⁻¹ * U) * M * (U⁻¹ * U) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [Matrix.nonsing_inv_mul U hUd, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun M ↦ calc U * (U⁻¹ * M * U) * U⁻¹
          = (U * U⁻¹) * M * (U * U⁻¹) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [Matrix.mul_nonsing_inv U hUd, Matrix.one_mul, Matrix.mul_one]
      map_add' := fun M₁ M₂ ↦ by noncomm_ring }
  have hφc : Continuous φ := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hφsc : Continuous φ.symm :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have htsum := Function.LeftInverse.map_tsum (L := .unconditional ℕ)
    (fun k : ℕ ↦ (Real.Gamma (α * k + β))⁻¹ • A ^ k) hφc hφsc φ.left_inv
  have htsum' : (∑' k : ℕ, U * ((Real.Gamma (α * k + β))⁻¹ • A ^ k) * U⁻¹) =
      U * mittagLeffler α β A * U⁻¹ := htsum.symm
  rw [← htsum', mittagLeffler_def]
  refine tsum_congr fun k ↦ ?_
  have hpow : (U * A * U⁻¹) ^ k = U * A ^ k * U⁻¹ := by
    induction k with
    | zero => simp [Matrix.mul_nonsing_inv U hUd]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc (U * A ^ k * U⁻¹) * (U * A * U⁻¹)
          = U * A ^ k * (U⁻¹ * U) * A * U⁻¹ := by simp only [Matrix.mul_assoc]
        _ = U * (A ^ k * A) * U⁻¹ := by
          rw [Matrix.nonsing_inv_mul U hUd, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hpow, ← Matrix.smul_mul, ← Matrix.mul_smul]

/-- Reverse-oriented similarity invariance:
$E_{\alpha, \beta}(U^{-1} A U) = U^{-1} E_{\alpha, \beta}(A) U$. -/
theorem mittagLeffler_conj' (α β : ℝ) (U A : Matrix n n ℝ) (hU : IsUnit U) :
    mittagLeffler α β (U⁻¹ * A * U) = U⁻¹ * mittagLeffler α β A * U := by
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hUinv : IsUnit U⁻¹ := (Matrix.isUnit_iff_isUnit_det U⁻¹).mpr (by
    rw [Matrix.det_nonsing_inv]
    exact hUd.ringInverse)
  simpa only [Matrix.nonsing_inv_nonsing_inv U hUd] using mittagLeffler_conj α β U⁻¹ A hUinv

/-- Similarity invariance of `mittagLefflerOne` under conjugation by an invertible
matrix $U$: $E_\alpha(U A U^{-1}) = U E_\alpha(A) U^{-1}$. -/
theorem mittagLefflerOne_conj (α : ℝ) (U A : Matrix n n ℝ) (hU : IsUnit U) :
    mittagLefflerOne α (U * A * U⁻¹) = U * mittagLefflerOne α A * U⁻¹ :=
  mittagLeffler_conj α 1 U A hU

/-- Reverse-oriented similarity invariance of `mittagLefflerOne`:
$E_\alpha(U^{-1} A U) = U^{-1} E_\alpha(A) U$. -/
theorem mittagLefflerOne_conj' (α : ℝ) (U A : Matrix n n ℝ) (hU : IsUnit U) :
    mittagLefflerOne α (U⁻¹ * A * U) = U⁻¹ * mittagLefflerOne α A * U :=
  mittagLeffler_conj' α 1 U A hU

/-- On a diagonal matrix, `mittagLeffler` acts entrywise when $\alpha > 0$. -/
theorem mittagLeffler_diagonal {α : ℝ} (hα : 0 < α) (β : ℝ) (v : n → ℝ) :
    mittagLeffler α β (diagonal v) = diagonal (fun i ↦ Real.mittagLeffler α β (v i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hsum := hasSum_mittagLeffler_apply hα β (diagonal v) i i
    have hscalar := Real.hasSum_mittagLeffler hα β (v i)
    rw [diagonal_apply_eq]
    refine hsum.unique (hscalar.congr_fun fun k ↦ ?_)
    rw [diagonal_pow, diagonal_apply_eq, Pi.pow_apply, div_eq_inv_mul]
  · have hsum := hasSum_mittagLeffler_apply hα β (diagonal v) i j
    rw [diagonal_apply_ne _ hij]
    refine hsum.unique (hasSum_zero.congr_fun fun k ↦ ?_)
    rw [diagonal_pow, diagonal_apply_ne _ hij, mul_zero]

/-- On a diagonal matrix, `mittagLefflerOne` acts entrywise when $\alpha > 0$. -/
theorem mittagLefflerOne_diagonal {α : ℝ} (hα : 0 < α) (v : n → ℝ) :
    mittagLefflerOne α (diagonal v) = diagonal (fun i ↦ Real.mittagLefflerOne α (v i)) :=
  mittagLeffler_diagonal hα 1 v

/-- `mittagLeffler` commutes with matrix transposition. -/
theorem mittagLeffler_transpose (α β : ℝ) (A : Matrix n n ℝ) :
    mittagLeffler α β Aᵀ = (mittagLeffler α β A)ᵀ := by
  simp_rw [mittagLeffler_def, transpose_tsum, transpose_smul, transpose_pow]

/-- `mittagLefflerOne` commutes with matrix transposition. -/
theorem mittagLefflerOne_transpose (α : ℝ) (A : Matrix n n ℝ) :
    mittagLefflerOne α Aᵀ = (mittagLefflerOne α A)ᵀ :=
  mittagLeffler_transpose α 1 A

end MittagLeffler

/-! ### Canonical-Form Matrices and Closed-Form Evaluations -/

section CanonicalForms

/-- Canonical $2 \times 2$ real matrix $\begin{pmatrix} a & b \\ -b & a \end{pmatrix}$ with
complex-conjugate eigenvalues $a \pm i b$. -/
def rotScaleMat2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then -b else a)

/-- Definitional unfolding of `rotScaleMat2`. -/
lemma rotScaleMat2_def (a b : ℝ) :
    rotScaleMat2 a b = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then -b else a) := rfl

/-- Entry formula for `rotScaleMat2`. -/
theorem rotScaleMat2_apply (a b : ℝ) (i j : Fin 2) :
    rotScaleMat2 a b i j =
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then -b else a) := rfl

@[simp, grind =] theorem rotScaleMat2_zero_zero (a b : ℝ) : rotScaleMat2 a b 0 0 = a := rfl
@[simp, grind =] theorem rotScaleMat2_zero_one (a b : ℝ) : rotScaleMat2 a b 0 1 = b := rfl
@[simp, grind =] theorem rotScaleMat2_one_zero (a b : ℝ) : rotScaleMat2 a b 1 0 = -b := rfl
@[simp, grind =] theorem rotScaleMat2_one_one (a b : ℝ) : rotScaleMat2 a b 1 1 = a := rfl

/-- Scaling identity $s \cdot \mathrm{rotScaleMat2}(a, b) = \mathrm{rotScaleMat2}(s a, s b)$. -/
@[simp] theorem smul_rotScaleMat2 (s a b : ℝ) :
    s • rotScaleMat2 a b = rotScaleMat2 (s * a) (s * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_eq_mul, mul_neg]

/-- Multiplication of `rotScaleMat2` mirrors complex multiplication. -/
theorem rotScaleMat2_mul (a₁ b₁ a₂ b₂ : ℝ) :
    rotScaleMat2 a₁ b₁ * rotScaleMat2 a₂ b₂ =
      rotScaleMat2 (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Transpose of `rotScaleMat2 a b` is `rotScaleMat2 a (-b)`. -/
@[simp] theorem rotScaleMat2_transpose (a b : ℝ) :
    (rotScaleMat2 a b)ᵀ = rotScaleMat2 a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Determinant of `rotScaleMat2 a b` is $a^2 + b^2$. -/
@[simp] theorem rotScaleMat2_det (a b : ℝ) :
    (rotScaleMat2 a b).det = a ^ 2 + b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [rotScaleMat2_zero_zero, rotScaleMat2_one_one, rotScaleMat2_zero_one,
    rotScaleMat2_one_zero]
  ring

/-- On the unit circle $c^2 + s^2 = 1$, `rotScaleMat2 c s` lies in the orthogonal group
$O(2)$. -/
theorem rotScaleMat2_mem_orthogonalGroup {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    rotScaleMat2 c s ∈ orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', rotScaleMat2_transpose, rotScaleMat2_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> nlinarith [h]

private lemma rotScaleMat2_pow (a b : ℝ) (k : ℕ) :
    rotScaleMat2 a b ^ k =
      rotScaleMat2 (((a + b * Complex.I) ^ k).re) (((a + b * Complex.I) ^ k).im) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, rotScaleMat2_mul]
    have hre : (((a + b * Complex.I) ^ k) * (a + b * Complex.I)).re =
        ((a + b * Complex.I) ^ k).re * a - ((a + b * Complex.I) ^ k).im * b := by
      simp [Complex.mul_re]
    have him : (((a + b * Complex.I) ^ k) * (a + b * Complex.I)).im =
        ((a + b * Complex.I) ^ k).re * b + ((a + b * Complex.I) ^ k).im * a := by
      simp [Complex.mul_im]
    rw [pow_succ, hre, him]

private lemma hasSum_re_complex_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (Real.Gamma (α * k + β))⁻¹ * (z ^ k).re)
      (Complex.mittagLeffler α β z).re := by
  have hc := Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα) (β : ℂ) z
  have hre := hc.map (Complex.reCLM : ℂ →+ ℝ) Complex.reCLM.continuous
  refine hre.congr_fun fun k ↦ ?_
  have hG : Complex.Gamma ((α : ℂ) * k + (β : ℂ)) = (Real.Gamma (α * k + β) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  change (Real.Gamma (α * k + β))⁻¹ * (z ^ k).re =
    (z ^ k / Complex.Gamma ((α : ℂ) * k + (β : ℂ))).re
  rw [hG, div_eq_inv_mul, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma hasSum_im_complex_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (Real.Gamma (α * k + β))⁻¹ * (z ^ k).im)
      (Complex.mittagLeffler α β z).im := by
  have hc := Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα) (β : ℂ) z
  have him := hc.map (Complex.imCLM : ℂ →+ ℝ) Complex.imCLM.continuous
  refine him.congr_fun fun k ↦ ?_
  have hG : Complex.Gamma ((α : ℂ) * k + (β : ℂ)) = (Real.Gamma (α * k + β) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  change (Real.Gamma (α * k + β))⁻¹ * (z ^ k).im =
    (z ^ k / Complex.Gamma ((α : ℂ) * k + (β : ℂ))).im
  rw [hG, div_eq_inv_mul, ← Complex.ofReal_inv, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private lemma complex_exp_add_mul_I_re_im (a b : ℝ) :
    (Complex.exp (a + b * Complex.I)).re = Real.exp a * Real.cos b ∧
      (Complex.exp (a + b * Complex.I)).im = Real.exp a * Real.sin b := by
  rw [Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul,
    zero_add, eq_self, true_and]

/-- Closed-form two-parameter Mittag-Leffler matrix of `rotScaleMat2 a b` for $\alpha > 0$:
entries are the real and imaginary parts of `Complex.mittagLeffler α β (a + b * Complex.I)`. -/
theorem mittagLeffler_rotScaleMat2 {α : ℝ} (hα : 0 < α) (β a b : ℝ) :
    mittagLeffler α β (rotScaleMat2 a b) =
      rotScaleMat2 (Complex.mittagLeffler α β (a + b * Complex.I)).re
        (Complex.mittagLeffler α β (a + b * Complex.I)).im := by
  ext i j
  have hsum := hasSum_mittagLeffler_apply hα β (rotScaleMat2 a b) i j
  have hre := hasSum_re_complex_mittagLeffler hα β (a + b * Complex.I)
  have him := hasSum_im_complex_mittagLeffler hα β (a + b * Complex.I)
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    rotScaleMat2_zero_zero, rotScaleMat2_zero_one, rotScaleMat2_one_zero, rotScaleMat2_one_one]
  · exact hsum.unique (hre.congr_fun fun k ↦ by simp [rotScaleMat2_pow])
  · exact hsum.unique (him.congr_fun fun k ↦ by simp [rotScaleMat2_pow])
  · exact hsum.unique (him.neg.congr_fun fun k ↦ by simp [rotScaleMat2_pow])
  · exact hsum.unique (hre.congr_fun fun k ↦ by simp [rotScaleMat2_pow])

/-- Closed-form one-parameter Mittag-Leffler matrix of `rotScaleMat2 a b` for
$\alpha > 0$. -/
theorem mittagLefflerOne_rotScaleMat2 {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    mittagLefflerOne α (rotScaleMat2 a b) =
      rotScaleMat2 (Complex.mittagLefflerOne α (a + b * Complex.I)).re
        (Complex.mittagLefflerOne α (a + b * Complex.I)).im := by
  simpa only [mittagLefflerOne_def, Complex.mittagLefflerOne_def, Complex.ofReal_one] using
    mittagLeffler_rotScaleMat2 hα 1 a b

/-- Closed-form matrix exponential of `rotScaleMat2 a b`:
$\exp\begin{pmatrix} a & b \\ -b & a \end{pmatrix} =
\begin{pmatrix} e^a \cos b & e^a \sin b \\ -e^a \sin b & e^a \cos b \end{pmatrix}$. -/
theorem exp_rotScaleMat2 (a b : ℝ) :
    NormedSpace.exp (rotScaleMat2 a b) =
      rotScaleMat2 (Real.exp a * Real.cos b) (Real.exp a * Real.sin b) := by
  rw [← mittagLefflerOne_one, mittagLefflerOne_rotScaleMat2 zero_lt_one, Complex.ofReal_one,
    Complex.mittagLefflerOne_one, (complex_exp_add_mul_I_re_im a b).1,
    (complex_exp_add_mul_I_re_im a b).2]

/-- Canonical $2 \times 2$ real upper Jordan block $\begin{pmatrix} \lambda & 1 \\ 0 & \lambda
\end{pmatrix}$ with repeated eigenvalue $\lambda$. -/
def jordanMat2 (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then lam else 1)
    else (if j = 0 then 0 else lam)

/-- Definitional unfolding of `jordanMat2`. -/
lemma jordanMat2_def (lam : ℝ) :
    jordanMat2 lam = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then lam else 1) else (if j = 0 then 0 else lam) := rfl

/-- Entry formula for `jordanMat2`. -/
theorem jordanMat2_apply (lam : ℝ) (i j : Fin 2) :
    jordanMat2 lam i j =
      if i = 0 then (if j = 0 then lam else 1) else (if j = 0 then 0 else lam) := rfl

@[simp, grind =] theorem jordanMat2_zero_zero (lam : ℝ) : jordanMat2 lam 0 0 = lam := rfl
@[simp, grind =] theorem jordanMat2_zero_one (lam : ℝ) : jordanMat2 lam 0 1 = 1 := rfl
@[simp, grind =] theorem jordanMat2_one_zero (lam : ℝ) : jordanMat2 lam 1 0 = 0 := rfl
@[simp, grind =] theorem jordanMat2_one_one (lam : ℝ) : jordanMat2 lam 1 1 = lam := rfl

private lemma smul_jordanMat2_pow (lam s : ℝ) (k : ℕ) :
    (s • jordanMat2 lam) ^ k =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          (if j = 0 then (lam * s) ^ k else if k = 0 then 0 else (k : ℝ) * s * (lam * s) ^ (k - 1))
        else (if j = 0 then 0 else (lam * s) ^ k) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, jordanMat2_zero_zero,
        jordanMat2_zero_one, jordanMat2_one_zero, jordanMat2_one_one, ↓reduceIte,
        one_ne_zero, mul_zero, zero_mul, add_zero]
    · rw [pow_succ]; ring
    · rcases k with _ | k
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right]
        rw [pow_succ (lam * s) k]
        push_cast
        ring
    · simp only [zero_add]
      rw [pow_succ]
      ring

/-- Closed-form one-parameter Mittag-Leffler matrix of a scaled $2 \times 2$ Jordan block
$s \cdot \mathrm{jordanMat2}(\lambda)$ for $\alpha > 0$:
$E_\alpha(s J_2(\lambda)) =
\begin{pmatrix} E_\alpha(\lambda s) & \frac{s}{\alpha} E_{\alpha,\alpha}(\lambda s) \\
0 & E_\alpha(\lambda s) \end{pmatrix}$. -/
theorem mittagLefflerOne_smul_jordanMat2 {α : ℝ} (hα : 0 < α) (lam s : ℝ) :
    mittagLefflerOne α (s • jordanMat2 lam) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          (if j = 0 then Real.mittagLefflerOne α (lam * s)
           else (s / α) * Real.mittagLeffler α α (lam * s))
        else (if j = 0 then 0 else Real.mittagLefflerOne α (lam * s)) := by
  ext i j
  have hsum := hasSum_mittagLeffler_apply hα 1 (s • jordanMat2 lam) i j
  have hdiag := Real.hasSum_mittagLeffler hα 1 (lam * s)
  have hoff := (Real.hasSum_mittagLeffler hα α (lam * s)).mul_left (s / α)
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Matrix.of_apply, ↓reduceIte, one_ne_zero]
  · exact hsum.unique (hdiag.congr_fun fun k ↦ by
      rw [smul_jordanMat2_pow, Matrix.of_apply]; simp [div_eq_inv_mul])
  · have hsum1 := (hasSum_nat_add_iff' 1).mpr
      (hasSum_mittagLeffler_apply hα 1 (s • jordanMat2 lam) 0 1)
    have h0 : (Real.Gamma (α * ((0 : ℕ) : ℝ) + 1))⁻¹ *
        ((s • jordanMat2 lam) ^ 0) 0 1 = 0 := by
      rw [smul_jordanMat2_pow, Matrix.of_apply]
      simp
    rw [Finset.sum_range_one, h0, sub_zero] at hsum1
    have hsum' : HasSum (fun m : ℕ ↦
        (Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1))⁻¹ *
          ((m + 1 : ℕ) * s * (lam * s) ^ m))
        (mittagLefflerOne α (s • jordanMat2 lam) 0 1) := by
      refine hsum1.congr_fun fun m ↦ ?_
      rw [smul_jordanMat2_pow, Matrix.of_apply]
      simp only [↓reduceIte, one_ne_zero, Nat.add_eq_zero_iff, and_false, add_tsub_cancel_right,
        Nat.cast_add, Nat.cast_one]
    refine hsum'.unique (hoff.congr_fun fun m ↦ ?_)
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hpos : 0 < α * ((m : ℝ) + 1) := by positivity
    have hG : Real.Gamma (α * ((m : ℝ) + 1) + 1) =
        α * ((m : ℝ) + 1) * Real.Gamma (α * (m : ℝ) + α) := by
      rw [Real.Gamma_add_one hpos.ne', show α * ((m : ℝ) + 1) = α * (m : ℝ) + α by ring]
    rw [Nat.cast_add, Nat.cast_one, hG]
    field_simp [hα.ne', hm1]
  · exact hsum.unique (hasSum_zero.congr_fun fun k ↦ by
      rw [smul_jordanMat2_pow, Matrix.of_apply]; simp)
  · exact hsum.unique (hdiag.congr_fun fun k ↦ by
      rw [smul_jordanMat2_pow, Matrix.of_apply]; simp [div_eq_inv_mul])

/-- Canonical $3 \times 3$ real block-diagonal matrix $\mathrm{diag}(\mathrm{rotScaleMat2}(a, b),
\lambda)$ with eigenvalues $a \pm i b$ and $\lambda$. -/
def rotScaleMat3 (a b lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else if j = 1 then b else 0)
    else if i = 1 then (if j = 0 then -b else if j = 1 then a else 0)
    else (if j = 2 then lam else 0)

/-- Definitional unfolding of `rotScaleMat3`. -/
lemma rotScaleMat3_def (a b lam : ℝ) :
    rotScaleMat3 a b lam = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then a else if j = 1 then b else 0)
      else if i = 1 then (if j = 0 then -b else if j = 1 then a else 0)
      else (if j = 2 then lam else 0) := rfl

/-- Entry formula for `rotScaleMat3`. -/
theorem rotScaleMat3_apply (a b lam : ℝ) (i j : Fin 3) :
    rotScaleMat3 a b lam i j =
      if i = 0 then (if j = 0 then a else if j = 1 then b else 0)
      else if i = 1 then (if j = 0 then -b else if j = 1 then a else 0)
      else (if j = 2 then lam else 0) := rfl

@[simp, grind =] theorem rotScaleMat3_zero_zero (a b lam : ℝ) : rotScaleMat3 a b lam 0 0 = a := rfl
@[simp, grind =] theorem rotScaleMat3_zero_one (a b lam : ℝ) : rotScaleMat3 a b lam 0 1 = b := rfl
@[simp, grind =] theorem rotScaleMat3_zero_two (a b lam : ℝ) : rotScaleMat3 a b lam 0 2 = 0 := rfl
@[simp, grind =] theorem rotScaleMat3_one_zero (a b lam : ℝ) : rotScaleMat3 a b lam 1 0 = -b := rfl
@[simp, grind =] theorem rotScaleMat3_one_one (a b lam : ℝ) : rotScaleMat3 a b lam 1 1 = a := rfl
@[simp, grind =] theorem rotScaleMat3_one_two (a b lam : ℝ) : rotScaleMat3 a b lam 1 2 = 0 := rfl
@[simp, grind =] theorem rotScaleMat3_two_zero (a b lam : ℝ) : rotScaleMat3 a b lam 2 0 = 0 := rfl
@[simp, grind =] theorem rotScaleMat3_two_one (a b lam : ℝ) : rotScaleMat3 a b lam 2 1 = 0 := rfl
@[simp, grind =] theorem rotScaleMat3_two_two (a b lam : ℝ) : rotScaleMat3 a b lam 2 2 = lam := rfl

/-- Scaling identity $s \cdot \mathrm{rotScaleMat3}(a, b, \lambda) =
\mathrm{rotScaleMat3}(s a, s b, s \lambda)$. -/
@[simp] theorem smul_rotScaleMat3 (s a b lam : ℝ) :
    s • rotScaleMat3 a b lam = rotScaleMat3 (s * a) (s * b) (s * lam) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_eq_mul, mul_neg]

/-- Multiplication of `rotScaleMat3` mirrors complex multiplication on the top-left
$2 \times 2$ block and scalar multiplication on the $(2, 2)$-entry. -/
theorem rotScaleMat3_mul (a₁ b₁ lam₁ a₂ b₂ lam₂ : ℝ) :
    rotScaleMat3 a₁ b₁ lam₁ * rotScaleMat3 a₂ b₂ lam₂ =
      rotScaleMat3 (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂) (lam₁ * lam₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Transpose of `rotScaleMat3 a b lam` is `rotScaleMat3 a (-b) lam`. -/
@[simp] theorem rotScaleMat3_transpose (a b lam : ℝ) :
    (rotScaleMat3 a b lam)ᵀ = rotScaleMat3 a (-b) lam := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- On the unit circle $c^2 + s^2 = 1$, `rotScaleMat3 c s 1` is an orthogonal rotation
about the third coordinate axis in $O(3)$. -/
theorem rotScaleMat3_mem_orthogonalGroup {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    rotScaleMat3 c s 1 ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', rotScaleMat3_transpose, rotScaleMat3_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> nlinarith [h]

private lemma rotScaleMat3_pow (a b lam : ℝ) (k : ℕ) :
    rotScaleMat3 a b lam ^ k =
      rotScaleMat3 (((a + b * Complex.I) ^ k).re) (((a + b * Complex.I) ^ k).im) (lam ^ k) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, rotScaleMat3_mul]
    have hre : (((a + b * Complex.I) ^ k) * (a + b * Complex.I)).re =
        ((a + b * Complex.I) ^ k).re * a - ((a + b * Complex.I) ^ k).im * b := by
      simp [Complex.mul_re]
    have him : (((a + b * Complex.I) ^ k) * (a + b * Complex.I)).im =
        ((a + b * Complex.I) ^ k).re * b + ((a + b * Complex.I) ^ k).im * a := by
      simp [Complex.mul_im]
    rw [pow_succ, pow_succ, hre, him]

/-- Closed-form two-parameter Mittag-Leffler matrix of `rotScaleMat3 a b lam` for
$\alpha > 0$. -/
theorem mittagLeffler_rotScaleMat3 {α : ℝ} (hα : 0 < α) (β a b lam : ℝ) :
    mittagLeffler α β (rotScaleMat3 a b lam) =
      rotScaleMat3 (Complex.mittagLeffler α β (a + b * Complex.I)).re
        (Complex.mittagLeffler α β (a + b * Complex.I)).im (Real.mittagLeffler α β lam) := by
  ext i j
  have hsum := hasSum_mittagLeffler_apply hα β (rotScaleMat3 a b lam) i j
  have hre := hasSum_re_complex_mittagLeffler hα β (a + b * Complex.I)
  have him := hasSum_im_complex_mittagLeffler hα β (a + b * Complex.I)
  have hlam := Real.hasSum_mittagLeffler hα β lam
  fin_cases i <;> fin_cases j
  · exact hsum.unique (hre.congr_fun fun k ↦ by simp [rotScaleMat3_pow])
  · exact hsum.unique (him.congr_fun fun k ↦ by simp [rotScaleMat3_pow])
  · exact hsum.unique (hasSum_zero.congr_fun fun k ↦ by simp [rotScaleMat3_pow])
  · exact hsum.unique (him.neg.congr_fun fun k ↦ by simp [rotScaleMat3_pow])
  · exact hsum.unique (hre.congr_fun fun k ↦ by simp [rotScaleMat3_pow])
  · exact hsum.unique (hasSum_zero.congr_fun fun k ↦ by simp [rotScaleMat3_pow])
  · exact hsum.unique (hasSum_zero.congr_fun fun k ↦ by simp [rotScaleMat3_pow])
  · exact hsum.unique (hasSum_zero.congr_fun fun k ↦ by simp [rotScaleMat3_pow])
  · exact hsum.unique (hlam.congr_fun fun k ↦ by simp [rotScaleMat3_pow, div_eq_inv_mul])

/-- Closed-form one-parameter Mittag-Leffler matrix of `rotScaleMat3 a b lam` for
$\alpha > 0$. -/
theorem mittagLefflerOne_rotScaleMat3 {α : ℝ} (hα : 0 < α) (a b lam : ℝ) :
    mittagLefflerOne α (rotScaleMat3 a b lam) =
      rotScaleMat3 (Complex.mittagLefflerOne α (a + b * Complex.I)).re
        (Complex.mittagLefflerOne α (a + b * Complex.I)).im (Real.mittagLefflerOne α lam) := by
  simpa only [mittagLefflerOne_def, Complex.mittagLefflerOne_def, Real.mittagLefflerOne_def,
    Complex.ofReal_one] using mittagLeffler_rotScaleMat3 hα 1 a b lam

/-- Closed-form matrix exponential of `rotScaleMat3 a b lam`:
$\exp\begin{pmatrix} a & b & 0 \\ -b & a & 0 \\ 0 & 0 & \lambda \end{pmatrix} =
\begin{pmatrix} e^a \cos b & e^a \sin b & 0 \\ -e^a \sin b & e^a \cos b & 0 \\
0 & 0 & e^\lambda \end{pmatrix}$. -/
theorem exp_rotScaleMat3 (a b lam : ℝ) :
    NormedSpace.exp (rotScaleMat3 a b lam) =
      rotScaleMat3 (Real.exp a * Real.cos b) (Real.exp a * Real.sin b) (Real.exp lam) := by
  rw [← mittagLefflerOne_one, mittagLefflerOne_rotScaleMat3 zero_lt_one, Complex.ofReal_one,
    Complex.mittagLefflerOne_one, Real.mittagLefflerOne_one,
    (complex_exp_add_mul_I_re_im a b).1, (complex_exp_add_mul_I_re_im a b).2]

end CanonicalForms

/-! ### Linear Classical ODE and Caputo FDE Solutions, Volterra Equivalence, and Uniqueness -/

section LinearSystems

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator in
private noncomputable def mulVecCLMBilin : Matrix n n ℝ →L[ℝ] (n → ℝ) →L[ℝ] (n → ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun M : Matrix n n ℝ ↦ (Matrix.mulVecLin M : (n → ℝ) →ₗ[ℝ] (n → ℝ))
      map_add' := fun M₁ M₂ ↦ by ext v i; simp
      map_smul' := fun c M ↦ by ext v i; simp }
    1
    (fun M v ↦ by simpa [one_mul] using Matrix.linfty_opNorm_mulVec M v)

/-- Solution $X(t) = \exp(t A) x_0$ of the homogeneous linear ordinary differential equation
$\dot{X}(t) = A X(t)$ with initial condition $X(0) = x_0$. -/
noncomputable def linearODESol (A : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) : n → ℝ :=
  (NormedSpace.exp (t • A)).mulVec x₀

/-- Definitional unfolding of `linearODESol`. -/
lemma linearODESol_def (A : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    linearODESol A x₀ t = (NormedSpace.exp (t • A)).mulVec x₀ := rfl

/-- Initial value of `linearODESol` at $t = 0$. -/
@[simp, grind =] theorem linearODESol_zero (A : Matrix n n ℝ) (x₀ : n → ℝ) :
    linearODESol A x₀ 0 = x₀ := by
  rw [linearODESol_def, zero_smul, NormedSpace.exp_zero, one_mulVec]

/-- `linearODESol A x₀` satisfies the homogeneous linear ODE
$\frac{\mathrm{d}}{\mathrm{d}t} X(t) = A X(t)$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_linearODESol (A : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (linearODESol A x₀) (A.mulVec (linearODESol A x₀ t)) t := by
  open scoped Matrix.Norms.Operator in
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t := hasDerivAt_exp_smul_const' A t
  have hcomp := (mulVecCLMBilin (n := n)).hasDerivWithinAt_of_bilinear
    hexp.hasDerivWithinAt (hasDerivWithinAt_const t Set.univ x₀)
  rw [hasDerivWithinAt_univ] at hcomp
  refine hcomp.congr_deriv ?_
  simp [mulVecCLMBilin, linearODESol_def, mulVec_mulVec]

/-- Pointwise derivative of `linearODESol A x₀`. -/
theorem deriv_linearODESol (A : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    deriv (linearODESol A x₀) t = A.mulVec (linearODESol A x₀ t) :=
  (hasDerivAt_linearODESol A x₀ t).deriv

/-- Uniqueness of solutions to the homogeneous linear ODE $\dot{Y}(t) = A Y(t)$ on any convex
set $s \subseteq \mathbb{R}$ containing $0$ with initial condition $Y(0) = x_0$. -/
theorem eq_linearODESol_of_hasDerivWithinAt {s : Set ℝ} (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    (A : Matrix n n ℝ) (x₀ : n → ℝ) {Y : ℝ → (n → ℝ)} (hY0 : Y 0 = x₀)
    (hY : ∀ t ∈ s, HasDerivWithinAt Y (A.mulVec (Y t)) s t) {t : ℝ} (ht : t ∈ s) :
    Y t = linearODESol A x₀ t := by
  rcases eq_or_ne t 0 with rfl | hne
  · simp [hY0]
  let I : Set ℝ := Set.Icc (min 0 t) (max 0 t)
  have hI_sub : I ⊆ s := hs.ordConnected.uIcc_subset h0 ht
  have hlt : min 0 t < max 0 t := min_lt_max.mpr hne.symm
  have h0I : (0 : ℝ) ∈ I := Set.left_mem_uIcc
  have htI : t ∈ I := Set.right_mem_uIcc
  let Z : ℝ → (n → ℝ) := fun u ↦ (NormedSpace.exp ((-u) • A)).mulVec (Y u)
  open scoped Matrix.Norms.Operator in
  have hZ_diff : ∀ u ∈ I, HasFDerivWithinAt Z (0 : ℝ →L[ℝ] (n → ℝ)) I u := by
    intro u hu
    have h1 := hasDerivAt_exp_smul_const A (-u)
    have hexp := ((h1.scomp u (hasDerivAt_neg u)).hasDerivWithinAt (s := I)).congr_deriv
      (show (-1 : ℝ) • (NormedSpace.exp ((-u) • A) * A) = -(NormedSpace.exp ((-u) • A) * A) by
        simp)
    have hbil := (mulVecCLMBilin (n := n)).hasDerivWithinAt_of_bilinear hexp
      ((hY u (hI_sub hu)).mono hI_sub)
    have hbil0 : HasDerivWithinAt Z 0 I u := by
      refine (hbil.congr_deriv ?_).congr (fun _ _ ↦ rfl) rfl
      change (NormedSpace.exp ((-u) • A)).mulVec (A.mulVec (Y u)) +
        (-(NormedSpace.exp ((-u) • A) * A)).mulVec (Y u) = 0
      rw [neg_mulVec, mulVec_mulVec, add_neg_cancel]
    have hfd := hbil0.hasFDerivWithinAt
    convert hfd using 1
    ext x
    simp
  have hconst := (convex_Icc (min 0 t) (max 0 t)).is_const_of_fderivWithin_eq_zero
    (fun u hu ↦ (hZ_diff u hu).differentiableWithinAt)
    (fun u hu ↦ (hZ_diff u hu).fderivWithin (uniqueDiffOn_Icc hlt u hu)) htI h0I
  have hZt : (NormedSpace.exp ((-t) • A)).mulVec (Y t) = x₀ := by
    simpa [Z, hY0] using hconst
  calc Y t = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)).mulVec (Y t) := by
        rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-t)),
          ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_mulVec]
    _ = (NormedSpace.exp (t • A)).mulVec ((NormedSpace.exp ((-t) • A)).mulVec (Y t)) :=
        (mulVec_mulVec _ _ _).symm
    _ = linearODESol A x₀ t := by rw [hZt, linearODESol_def]

/-- Global uniqueness of solutions to the homogeneous linear ODE $\dot{Y}(t) = A Y(t)$ with
$Y(0) = x_0$. -/
theorem linearODESol_unique (A : Matrix n n ℝ) (x₀ : n → ℝ) {Y : ℝ → (n → ℝ)}
    (hY0 : Y 0 = x₀) (hY : ∀ t : ℝ, HasDerivAt Y (A.mulVec (Y t)) t) (t : ℝ) :
    Y t = linearODESol A x₀ t :=
  eq_linearODESol_of_hasDerivWithinAt convex_univ (mem_univ 0) A x₀ hY0
    (fun s _ ↦ (hY s).hasDerivWithinAt) (mem_univ t)

/-- Euclidean-space derivative lift for `linearODESol`. -/
theorem hasDerivAt_toLp_linearODESol (A : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 (linearODESol A x₀ s) : EuclideanSpace ℝ n))
      (WithLp.toLp 2 (A.mulVec (linearODESol A x₀ t))) t := by
  let e : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).symm.toContinuousLinearMap
  exact e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_linearODESol A x₀ t)

/-- Solution $X(t) = E_\alpha(t^\alpha A) x_0$ of the homogeneous linear Caputo fractional
differential equation ${}_0^C\mathrm{D}_t^\alpha X(t) = A X(t)$ with initial condition
$X(0) = x_0$. -/
noncomputable def linearFDESol (α : ℝ) (A : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) : n → ℝ :=
  (mittagLefflerOne α ((t ^ α) • A)).mulVec x₀

/-- Definitional unfolding of `linearFDESol`. -/
lemma linearFDESol_def (α : ℝ) (A : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    linearFDESol α A x₀ t = (mittagLefflerOne α ((t ^ α) • A)).mulVec x₀ := rfl

/-- Initial value of `linearFDESol` at $t = 0$ for $\alpha > 0$. -/
@[simp, grind =] theorem linearFDESol_zero {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (x₀ : n → ℝ) :
    linearFDESol α A x₀ 0 = x₀ := by
  rw [linearFDESol_def, Real.zero_rpow hα.ne', zero_smul, mittagLefflerOne_zero, one_mulVec]

/-- At order $\alpha = 1$, `linearFDESol` coincides with `linearODESol`. -/
@[simp] theorem linearFDESol_one (A : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    linearFDESol 1 A x₀ t = linearODESol A x₀ t := by
  rw [linearFDESol_def, Real.rpow_one, mittagLefflerOne_one, linearODESol_def]

private lemma rpow_pow_natCast {α t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (t ^ α) ^ k = t ^ (α * (k : ℝ)) := by
  rcases k with _ | k
  · simp
  · rw [← Real.rpow_natCast (t ^ α) (k + 1), ← Real.rpow_mul ht]

/-- Termwise power-series expansion of `linearFDESol α A x₀ t` for $\alpha > 0$ and
$t \ge 0$. -/
theorem hasSum_linearFDESol {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (x₀ : n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k : ℕ ↦ (t ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1)) • ((A ^ k).mulVec x₀))
      (linearFDESol α A x₀ t) := by
  rw [linearFDESol_def, mittagLefflerOne_def]
  refine (hasSum_mittagLeffler_mulVec hα 1 ((t ^ α) • A) x₀).congr_fun fun k ↦ ?_
  rw [smul_pow, rpow_pow_natCast ht k, smul_mulVec, smul_smul, div_eq_inv_mul]

/-- For $\alpha > 0$, `linearFDESol α A x₀` is continuous on $[0, \infty)$. -/
theorem continuousOn_linearFDESol {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (x₀ : n → ℝ) :
    ContinuousOn (linearFDESol α A x₀) (Set.Ici 0) := by
  open scoped Matrix.Norms.Operator in
  intro t ht
  let R : ℝ := t + 1
  have hR_nn : 0 ≤ R := by linarith [Set.mem_Ici.mp ht]
  let g : ℕ → ℝ → ℝ := fun k s ↦ s ^ (α * (k : ℝ)) / Real.Gamma (α * (k : ℝ) + 1)
  let f : ℕ → ℝ → (n → ℝ) := fun k s ↦ g k s • ((A ^ k).mulVec x₀)
  have hg_cont : ∀ k : ℕ, ContinuousOn (g k) (Set.Icc 0 R) := by
    intro k
    refine ContinuousOn.div_const ?_ _
    rcases k with _ | k
    · simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
      exact continuousOn_const
    · have hid : ContinuousOn (fun s : ℝ ↦ s) (Set.Icc 0 R) := continuousOn_id
      exact hid.rpow_const fun _ _ ↦ Or.inr (mul_pos hα (Nat.cast_pos.mpr (Nat.succ_pos k))).le
  have hf_cont : ∀ k : ℕ, ContinuousOn (f k) (Set.Icc 0 R) := fun k ↦
    (hg_cont k).smul continuousOn_const
  have hu : Summable fun k : ℕ ↦ (R ^ α * ‖A‖) ^ k / ‖Real.Gamma (α * k + 1)‖ * ‖x₀‖ :=
    (summable_rpow_div_Gamma_norm hα 1
      (mul_nonneg (Real.rpow_nonneg hR_nn α) (norm_nonneg A))).mul_right ‖x₀‖
  have hbound : ∀ (k : ℕ) (s : ℝ), s ∈ Set.Icc 0 R →
      ‖f k s‖ ≤ (R ^ α * ‖A‖) ^ k / ‖Real.Gamma (α * k + 1)‖ * ‖x₀‖ := by
    intro k s hs
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hs.1 _),
      ← Real.norm_eq_abs]
    have hspow : s ^ (α * (k : ℝ)) ≤ (R ^ α) ^ k := by
      rw [← rpow_pow_natCast hs.1 k]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hs.1 α)
        (Real.rpow_le_rpow hs.1 hs.2 hα.le) k
    have hAx : ‖(A ^ k).mulVec x₀‖ ≤ ‖A‖ ^ k * ‖x₀‖ :=
      (Matrix.linfty_opNorm_mulVec (A ^ k) x₀).trans
        (mul_le_mul_of_nonneg_right (linfty_opNorm_pow_le A k) (norm_nonneg x₀))
    calc s ^ (α * (k : ℝ)) / ‖Real.Gamma (α * (k : ℝ) + 1)‖ * ‖(A ^ k).mulVec x₀‖
        ≤ (R ^ α) ^ k / ‖Real.Gamma (α * (k : ℝ) + 1)‖ * (‖A‖ ^ k * ‖x₀‖) :=
          mul_le_mul (div_le_div_of_nonneg_right hspow (norm_nonneg _)) hAx
            (norm_nonneg _) (div_nonneg (pow_nonneg (Real.rpow_nonneg hR_nn α) k) (norm_nonneg _))
      _ = (R ^ α * ‖A‖) ^ k / ‖Real.Gamma (α * (k : ℝ) + 1)‖ * ‖x₀‖ := by
          rw [mul_pow]; ring
  have hcont_on : ContinuousOn (linearFDESol α A x₀) (Set.Icc 0 R) :=
    (continuousOn_tsum hf_cont hu hbound).congr fun s hs ↦
      (hasSum_linearFDESol hα A x₀ hs.1).tsum_eq.symm
  have hnhds : Set.Icc (0 : ℝ) R ∈ 𝓝[Set.Ici 0] t := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio R, Iio_mem_nhds (by linarith [Set.mem_Ici.mp ht] : t < R), ?_⟩
    intro s ⟨hs_io, hs_ic⟩
    exact ⟨hs_ic, (Set.mem_Iio.mp hs_io).le⟩
  exact (hcont_on.continuousWithinAt ⟨Set.mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Termwise derivative of `linearFDESol α A x₀` on $(0, \infty)$ for $\alpha > 0$:
$X'(t) = \sum_{m=0}^\infty \frac{t^{\alpha (m + 1) - 1}}{\Gamma(\alpha (m + 1))} A^{m+1} x_0$. -/
theorem hasDerivAt_linearFDESol {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (x₀ : n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (linearFDESol α A x₀)
      (∑' m : ℕ, (t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ))) •
        ((A ^ (m + 1)).mulVec x₀)) t := by
  open scoped Matrix.Norms.Operator in
  let a : ℝ := t / 2
  let b : ℝ := t + 1
  have ha : 0 < a := half_pos ht
  let g : ℕ → ℝ → (n → ℝ) := fun m s ↦
    (s ^ (α * ((m + 1 : ℕ) : ℝ)) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1)) •
      ((A ^ (m + 1)).mulVec x₀)
  let g' : ℕ → ℝ → (n → ℝ) := fun m s ↦
    (s ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ))) •
      ((A ^ (m + 1)).mulVec x₀)
  have hg_deriv : ∀ (m : ℕ) (s : ℝ), s ∈ Set.Ioo a b → HasDerivAt (g m) (g' m s) s := by
    intro m s hs
    have hs_pos : 0 < s := ha.trans hs.1
    have hp_pos : 0 < α * ((m + 1 : ℕ) : ℝ) := mul_pos hα (Nat.cast_pos.mpr (Nat.succ_pos m))
    have hdiv := (Real.hasDerivAt_rpow_const (p := α * ((m + 1 : ℕ) : ℝ))
      (Or.inl hs_pos.ne')).div_const (Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1))
    have hcoeff : HasDerivAt
        (fun r : ℝ ↦ r ^ (α * ((m + 1 : ℕ) : ℝ)) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1))
        (s ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ))) s := by
      refine hdiv.congr_deriv ?_
      rw [Real.Gamma_add_one hp_pos.ne']
      have hG_ne : Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hp_pos).ne'
      field_simp [hp_pos.ne', hG_ne]
    exact hcoeff.smul_const ((A ^ (m + 1)).mulVec x₀)
  let R : ℝ := b ^ α * ‖A‖
  let u : ℕ → ℝ := fun m ↦ (a⁻¹ * ‖A‖ * ‖x₀‖ * b ^ α) * (R ^ m / ‖Real.Gamma (α * (m : ℝ) + α)‖)
  have hu : Summable u := (summable_rpow_div_Gamma_norm hα α (by positivity)).mul_left _
  have hg'_bound : ∀ (m : ℕ) (s : ℝ), s ∈ Set.Ioo a b → ‖g' m s‖ ≤ u m := by
    intro m s hs
    have hs_pos : 0 < s := ha.trans hs.1
    have hG_pos : 0 < Real.Gamma (α * (m : ℝ) + α) := Real.Gamma_pos_of_pos (by positivity)
    have hpow_le : s ^ (α * (m : ℝ) + α - 1) ≤ a⁻¹ * (b ^ α) ^ (m + 1) := by
      have hs_eq : s ^ (α * (m : ℝ) + α - 1) = s⁻¹ * s ^ (α * ((m + 1 : ℕ) : ℝ)) := by
        rw [show α * (m : ℝ) + α - 1 = α * ((m + 1 : ℕ) : ℝ) - 1 by push_cast; ring,
          Real.rpow_sub hs_pos, Real.rpow_one, div_eq_inv_mul, mul_comm]
      rw [hs_eq]
      have hinv : s⁻¹ ≤ a⁻¹ := inv_anti₀ ha hs.1.le
      have hpow_b : s ^ (α * ((m + 1 : ℕ) : ℝ)) ≤ (b ^ α) ^ (m + 1) := by
        rw [← rpow_pow_natCast hs_pos.le (m + 1)]
        exact pow_le_pow_left₀ (Real.rpow_nonneg hs_pos.le α)
          (Real.rpow_le_rpow hs_pos.le hs.2.le hα.le) (m + 1)
      exact mul_le_mul hinv hpow_b (Real.rpow_nonneg hs_pos.le _) (inv_nonneg.mpr ha.le)
    have hAx : ‖(A ^ (m + 1)).mulVec x₀‖ ≤ ‖A‖ ^ (m + 1) * ‖x₀‖ :=
      (Matrix.linfty_opNorm_mulVec (A ^ (m + 1)) x₀).trans
        (mul_le_mul_of_nonneg_right (linfty_opNorm_pow_le A (m + 1)) (norm_nonneg x₀))
    dsimp only [g', u]
    rw [show α * ((m + 1 : ℕ) : ℝ) = α * (m : ℝ) + α by push_cast; ring,
      norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hs_pos.le _),
      abs_of_pos hG_pos, Real.norm_of_nonneg hG_pos.le]
    calc s ^ (α * (m : ℝ) + α - 1) / Real.Gamma (α * (m : ℝ) + α) * ‖(A ^ (m + 1)).mulVec x₀‖
        ≤ (a⁻¹ * (b ^ α) ^ (m + 1)) / Real.Gamma (α * (m : ℝ) + α) * (‖A‖ ^ (m + 1) * ‖x₀‖) := by
          gcongr
      _ = (a⁻¹ * ‖A‖ * ‖x₀‖ * b ^ α) * (R ^ m / Real.Gamma (α * (m : ℝ) + α)) := by
          dsimp only [R]
          rw [mul_pow, pow_succ (b ^ α), pow_succ ‖A‖]
          ring
  have ht_mem : t ∈ Set.Ioo a b := ⟨half_lt_self ht, lt_add_one t⟩
  have hg0 : Summable fun m : ℕ ↦ g m t :=
    (summable_nat_add_iff 1).mpr (hasSum_linearFDESol hα A x₀ ht.le).summable
  have hsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound ht_mem hg0 ht_mem
  refine (hsum_deriv.const_add x₀).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
  have hs_pos : 0 < s := ha.trans hs.1
  rw [← (hasSum_linearFDESol hα A x₀ hs_pos.le).tsum_eq,
    (hasSum_linearFDESol hα A x₀ hs_pos.le).summable.tsum_eq_zero_add]
  simp [g]

/-- Matrix-product form of the derivative of `linearFDESol α A x₀` on $(0, \infty)$ for
$\alpha > 0$:
$X'(t) = \bigl(t^{\alpha - 1} A E_{\alpha,\alpha}(t^\alpha A)\bigr) x_0$. -/
theorem hasDerivAt_linearFDESol_eq {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (x₀ : n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (linearFDESol α A x₀)
      (((t ^ (α - 1)) • (A * mittagLeffler α α ((t ^ α) • A))).mulVec x₀) t := by
  refine (hasDerivAt_linearFDESol hα A x₀ ht).congr_deriv ?_
  let L : (n → ℝ) →+ (n → ℝ) := (Matrix.mulVecLin ((t ^ (α - 1)) • A)).toAddMonoidHom
  have hL : Continuous L := continuous_const.matrix_mulVec continuous_id
  have hLsum := (hasSum_mittagLeffler_mulVec hα α ((t ^ α) • A) x₀).map L hL
  have hL_eq : L ((mittagLeffler α α ((t ^ α) • A)).mulVec x₀) =
      ((t ^ (α - 1)) • (A * mittagLeffler α α ((t ^ α) • A))).mulVec x₀ := by
    dsimp only [L, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, Matrix.smul_mul]
  rw [← hL_eq, ← hLsum.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  dsimp only [Function.comp_apply, L, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
  have hpow : t ^ (α - 1) * t ^ (α * (m : ℝ)) = t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) := by
    rw [← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  rw [smul_pow, rpow_pow_natCast ht.le m, smul_mulVec, smul_mulVec, mulVec_smul, mulVec_smul,
    Matrix.mulVec_mulVec, smul_smul, smul_smul, ← pow_succ',
    show α * (m : ℝ) + α = α * ((m + 1 : ℕ) : ℝ) by push_cast; ring, ← hpow]
  congr 1
  ring

/-- Series formula for `deriv (linearFDESol α A x₀) t` at $t > 0$ for $\alpha > 0$. -/
theorem deriv_linearFDESol {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (x₀ : n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    deriv (linearFDESol α A x₀) t =
      ∑' m : ℕ, (t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ))) •
        ((A ^ (m + 1)).mulVec x₀) :=
  (hasDerivAt_linearFDESol hα A x₀ ht).deriv

/-- Matrix-product formula for `deriv (linearFDESol α A x₀) t` at $t > 0$ for
$\alpha > 0$. -/
theorem deriv_linearFDESol_eq {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (x₀ : n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    deriv (linearFDESol α A x₀) t =
      ((t ^ (α - 1)) • (A * mittagLeffler α α ((t ^ α) • A))).mulVec x₀ :=
  (hasDerivAt_linearFDESol_eq hα A x₀ ht).deriv

/-- Summability of the termwise derivative series of `linearFDESol α A x₀` at $t > 0$
for $\alpha > 0$. -/
theorem summable_deriv_linearFDESol {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (x₀ : n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℕ ↦
      (t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ))) •
        ((A ^ (m + 1)).mulVec x₀) := by
  open scoped Matrix.Norms.Operator in
  let R : ℝ := t ^ α * ‖A‖
  have hnorm : Summable fun m : ℕ ↦
      ‖(t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ))) •
        ((A ^ (m + 1)).mulVec x₀)‖ := by
    have hdom : Summable fun m : ℕ ↦
        (t⁻¹ * ‖A‖ * ‖x₀‖ * t ^ α) * (R ^ m / ‖Real.Gamma (α * (m : ℝ) + α)‖) :=
      (summable_rpow_div_Gamma_norm hα α (by positivity)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
    have hG_pos : 0 < Real.Gamma (α * (m : ℝ) + α) := Real.Gamma_pos_of_pos (by positivity)
    have hpow : t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) = t⁻¹ * (t ^ α) ^ (m + 1) := by
      rw [Real.rpow_sub ht, Real.rpow_one, rpow_pow_natCast ht.le (m + 1), div_eq_inv_mul, mul_comm]
    have hAx : ‖(A ^ (m + 1)).mulVec x₀‖ ≤ ‖A‖ ^ (m + 1) * ‖x₀‖ :=
      (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (linfty_opNorm_pow_le A (m + 1)) (norm_nonneg x₀))
    rw [show α * ((m + 1 : ℕ) : ℝ) = α * (m : ℝ) + α by push_cast; ring] at hpow ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg ht.le _),
      abs_of_pos hG_pos, hpow, Real.norm_of_nonneg hG_pos.le]
    calc (t⁻¹ * (t ^ α) ^ (m + 1)) / Real.Gamma (α * (m : ℝ) + α) * ‖(A ^ (m + 1)).mulVec x₀‖
        ≤ (t⁻¹ * (t ^ α) ^ (m + 1)) / Real.Gamma (α * (m : ℝ) + α) * (‖A‖ ^ (m + 1) * ‖x₀‖) := by
          gcongr
      _ = (t⁻¹ * ‖A‖ * ‖x₀‖ * t ^ α) * (R ^ m / Real.Gamma (α * (m : ℝ) + α)) := by
          dsimp only [R]; rw [mul_pow, pow_succ (t ^ α), pow_succ ‖A‖]; ring
  exact hnorm.of_norm

private lemma integrableOn_sub_rpow_mul_rpow_Ioo {γ δ t : ℝ} (hγ : 0 < γ) (hδ : -1 < δ)
    (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (γ - 1) * s ^ δ) (Ioo 0 t) := by
  have hint := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := (0 : ℝ)) (q := t)
    hδ (by linarith : -1 < γ - 1)
  have hint' : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (γ - 1) * s ^ δ) volume 0 t := by
    refine hint.congr fun s hs ↦ ?_
    rw [uIoc_of_le ht] at hs
    rw [sub_zero, abs_of_pos hs.1, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub, mul_comm]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hint'

private lemma integral_sub_rpow_mul_rpow_div_Gamma_Ioo {γ δ t : ℝ}
    (hγ : 0 < γ) (hδ : -1 < δ) (ht : 0 < t) :
    (∫ s in Ioo 0 t, ((t - s) ^ (γ - 1) / Real.Gamma γ) * (s ^ δ / Real.Gamma (δ + 1))) =
      t ^ (γ + δ) / Real.Gamma (γ + δ + 1) := by
  have hG1 : 0 < Real.Gamma (δ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow hγ hδ ht
  simp only [sub_zero] at hrl
  have hpull : (∫ s in Ioo 0 t, ((t - s) ^ (γ - 1) / Real.Gamma γ) * (s ^ δ / Real.Gamma (δ + 1))) =
      (Real.Gamma (δ + 1))⁻¹ * MeasureTheory.riemannLiouvilleIntegral γ 0 (fun s ↦ s ^ δ) t := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul]
    ring
  rw [hpull, hrl]
  field_simp [hG1.ne']

private lemma riemannLiouville_kernel_term_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ δ t : ℝ} (hγ : 0 < γ) (hδ : -1 < δ) (ht : 0 ≤ t) (v : E) :
    Integrable
      (fun s : ℝ ↦ (((t - s) ^ (γ - 1) / Real.Gamma γ) * (s ^ δ / Real.Gamma (δ + 1))) • v)
      (volume.restrict (Ioo 0 t)) := by
  have hpow := integrableOn_sub_rpow_mul_rpow_Ioo hγ hδ ht
  have hscalar := hpow.const_mul ((Real.Gamma γ * Real.Gamma (δ + 1))⁻¹)
  have heq : (fun s : ℝ ↦ ((Real.Gamma γ * Real.Gamma (δ + 1))⁻¹) * ((t - s) ^ (γ - 1) * s ^ δ)) =
      fun s : ℝ ↦ ((t - s) ^ (γ - 1) / Real.Gamma γ) * (s ^ δ / Real.Gamma (δ + 1)) := by
    ext s; ring
  rw [heq] at hscalar
  exact hscalar.smul_const v

private lemma norm_integral_riemannLiouville_kernel_term {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ δ t : ℝ} (hγ : 0 < γ) (hδ : -1 < δ) (ht : 0 < t) (v : E) :
    (∫ s in Ioo 0 t,
        ‖(((t - s) ^ (γ - 1) / Real.Gamma γ) * (s ^ δ / Real.Gamma (δ + 1))) • v‖) =
      (t ^ (γ + δ) / Real.Gamma (γ + δ + 1)) * ‖v‖ := by
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hG1 : 0 < Real.Gamma (δ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have heq : (∫ s in Ioo 0 t,
        ‖(((t - s) ^ (γ - 1) / Real.Gamma γ) * (s ^ δ / Real.Gamma (δ + 1))) • v‖) =
      ‖v‖ * ∫ s in Ioo 0 t, ((t - s) ^ (γ - 1) / Real.Gamma γ) * (s ^ δ / Real.Gamma (δ + 1)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hGγ,
      abs_of_pos (Real.rpow_pos_of_pos hs.1 _), abs_of_pos hG1, mul_comm]
  rw [heq, integral_sub_rpow_mul_rpow_div_Gamma_Ioo hγ hδ ht, mul_comm]

private lemma riemannLiouvilleIntegral_one_sub_deriv_linearFDESol_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : (n → ℝ) →L[ℝ] E) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (A : Matrix n n ℝ) (x₀ : n → ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ L (deriv (linearFDESol α A x₀) s)) t =
      L (A.mulVec (linearFDESol α A x₀ t)) := by
  open scoped Matrix.Norms.Operator in
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let F : ℕ → ℝ → E := fun m s ↦
    (((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
      (s ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ)))) •
      L ((A ^ (m + 1)).mulVec x₀)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hβ : ∀ m : ℕ, -1 < α * ((m + 1 : ℕ) : ℝ) - 1 := fun m ↦ by
    have hm1 : 0 < α * ((m + 1 : ℕ) : ℝ) := mul_pos hα0 (Nat.cast_pos.mpr (Nat.succ_pos m))
    linarith
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := fun m ↦ by
    simpa only [F, sub_add_cancel] using
      riemannLiouville_kernel_term_integrable h1α (hβ m) ht.le (L ((A ^ (m + 1)).mulVec x₀))
  have hF_val : ∀ m : ℕ,
      ∫ s, F m s ∂μ = (t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)) •
        L ((A ^ (m + 1)).mulVec x₀) := by
    intro m
    dsimp only [F, μ]
    rw [integral_smul_const]
    have hint := integral_sub_rpow_mul_rpow_div_Gamma_Ioo h1α (hβ m) ht
    have h1 : α * ((m + 1 : ℕ) : ℝ) - 1 + 1 = α * ((m + 1 : ℕ) : ℝ) := by ring
    have h2 : 1 - α + (α * ((m + 1 : ℕ) : ℝ) - 1) = α * (m : ℝ) := by push_cast; ring
    rw [h1, h2] at hint
    rw [hint]
  have hF_sum : Summable fun m : ℕ ↦ ∫ s, ‖F m s‖ ∂μ := by
    have hnorm_eq : ∀ m : ℕ, (∫ s, ‖F m s‖ ∂μ) =
        (t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)) * ‖L ((A ^ (m + 1)).mulVec x₀)‖ := by
      intro m
      have hn := norm_integral_riemannLiouville_kernel_term
        h1α (hβ m) ht (L ((A ^ (m + 1)).mulVec x₀))
      have h1 : α * ((m + 1 : ℕ) : ℝ) - 1 + 1 = α * ((m + 1 : ℕ) : ℝ) := by ring
      have h2 : 1 - α + (α * ((m + 1 : ℕ) : ℝ) - 1) = α * (m : ℝ) := by push_cast; ring
      rw [h1, h2] at hn
      exact hn
    simp_rw [hnorm_eq]
    have hdom : Summable fun m : ℕ ↦
        (‖L‖ * ‖A‖ * ‖x₀‖) * ((t ^ α * ‖A‖) ^ m / ‖Real.Gamma (α * (m : ℝ) + 1)‖) :=
      (summable_rpow_div_Gamma_norm hα0 1 (by positivity)).mul_left _
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (div_nonneg (Real.rpow_nonneg ht.le _)
      (Real.Gamma_pos_of_pos (by positivity)).le) (norm_nonneg _)) (fun m ↦ ?_) hdom
    have hLnorm : ‖L ((A ^ (m + 1)).mulVec x₀)‖ ≤ ‖L‖ * (‖A‖ ^ (m + 1) * ‖x₀‖) :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (linfty_opNorm_pow_le A (m + 1)) (norm_nonneg x₀)))
        (norm_nonneg L))
    have hG1 : ‖Real.Gamma (α * (m : ℝ) + 1)‖ = Real.Gamma (α * (m : ℝ) + 1) :=
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
    rw [hG1]
    calc (t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)) * ‖L ((A ^ (m + 1)).mulVec x₀)‖
        ≤ (t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)) * (‖L‖ * (‖A‖ ^ (m + 1) * ‖x₀‖)) :=
          mul_le_mul_of_nonneg_left hLnorm
            (div_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos (by positivity)).le)
      _ = (‖L‖ * ‖A‖ * ‖x₀‖) * ((t ^ α * ‖A‖) ^ m / Real.Gamma (α * (m : ℝ) + 1)) := by
          rw [mul_pow, rpow_pow_natCast ht.le m, pow_succ]; ring
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hint_eq : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (fun s ↦ L (deriv (linearFDESol α A x₀) s)) t = ∫ s, (∑' m : ℕ, F m s) ∂μ := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_sum := summable_deriv_linearFDESol hα0 A x₀ hs.1
    let c : ℝ := (t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)
    have hLsum := (hs_sum.hasSum.map (L : (n → ℝ) →+ E) L.continuous).const_smul c
    change c • L (deriv (linearFDESol α A x₀) s) = ∑' m : ℕ, F m s
    rw [deriv_linearFDESol hα0 A x₀ hs.1]
    exact hLsum.tsum_eq.symm.trans (tsum_congr fun m ↦ by
      change c • L ((s ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ))) •
          ((A ^ (m + 1)).mulVec x₀)) = F m s
      rw [L.map_smul, smul_smul])
  have hrhs : ∑' m : ℕ, ∫ s, F m s ∂μ = L (A.mulVec (linearFDESol α A x₀ t)) := by
    simp_rw [hF_val]
    let LA : (n → ℝ) →L[ℝ] E :=
      L.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A))
    have hLA := (hasSum_linearFDESol hα0 A x₀ ht.le).map (LA : (n → ℝ) →+ E) LA.continuous
    change ∑' m : ℕ, (t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)) •
        L ((A ^ (m + 1)).mulVec x₀) = LA (linearFDESol α A x₀ t)
    exact (tsum_congr fun m ↦ by
      change (t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)) • L ((A ^ (m + 1)).mulVec x₀) =
        LA ((t ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1)) • ((A ^ m).mulVec x₀))
      rw [LA.map_smul]
      congr 1
      change L ((A ^ (m + 1)).mulVec x₀) = L (A.mulVec ((A ^ m).mulVec x₀))
      rw [Matrix.mulVec_mulVec, ← pow_succ']).trans hLA.tsum_eq
  rw [hint_eq, ← htsum, hrhs]

/-- For $0 < \alpha < 1$ and $t > 0$, `linearFDESol α A x₀` solves the homogeneous
linear Caputo fractional differential equation ${}_0^C\mathrm{D}_t^\alpha X(t) = A X(t)$. -/
theorem caputoDeriv_linearFDESol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (A : Matrix n n ℝ) (x₀ : n → ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (linearFDESol α A x₀) t =
      A.mulVec (linearFDESol α A x₀ t) := by
  rw [MeasureTheory.caputoDeriv_def]
  exact riemannLiouvilleIntegral_one_sub_deriv_linearFDESol_map
    (ContinuousLinearMap.id ℝ (n → ℝ)) hα0 hα1 A x₀ ht

/-- Equivalent Volterra integral equation for `linearFDESol`: for $\alpha > 0$ and
$t \ge 0$, $X(t) = x_0 + (I_{0^+}^\alpha (A X))(t)$. -/
theorem linearFDESol_eq_add_riemannLiouvilleIntegral {α : ℝ} (hα : 0 < α)
    (A : Matrix n n ℝ) (x₀ : n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    linearFDESol α A x₀ t =
      x₀ + MeasureTheory.riemannLiouvilleIntegral α 0
        (fun s ↦ A.mulVec (linearFDESol α A x₀ s)) t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [hα]
  · open scoped Matrix.Norms.Operator in
    let μ : Measure ℝ := volume.restrict (Ioo 0 t)
    let G : ℕ → ℝ → (n → ℝ) := fun m s ↦
      (((t - s) ^ (α - 1) / Real.Gamma α) *
        (s ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1))) • ((A ^ (m + 1)).mulVec x₀)
    have hδ : ∀ m : ℕ, -1 < α * (m : ℝ) := fun m ↦
      by linarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) m)]
    have hG_int : ∀ m : ℕ, Integrable (G m) μ := fun m ↦
      riemannLiouville_kernel_term_integrable hα (hδ m) ht ((A ^ (m + 1)).mulVec x₀)
    have hG_val : ∀ m : ℕ,
        ∫ s, G m s ∂μ =
          (t ^ (α * ((m + 1 : ℕ) : ℝ)) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1)) •
            ((A ^ (m + 1)).mulVec x₀) := by
      intro m
      dsimp only [G, μ]
      rw [integral_smul_const]
      have hint := integral_sub_rpow_mul_rpow_div_Gamma_Ioo hα (hδ m) hlt
      rw [show α + α * (m : ℝ) = α * ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hint
      rw [hint]
    have hG_sum : Summable fun m : ℕ ↦ ∫ s, ‖G m s‖ ∂μ := by
      have hnorm_eq : ∀ m : ℕ, (∫ s, ‖G m s‖ ∂μ) =
          (t ^ (α * ((m + 1 : ℕ) : ℝ)) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1)) *
            ‖(A ^ (m + 1)).mulVec x₀‖ := by
        intro m
        have hn := norm_integral_riemannLiouville_kernel_term
          hα (hδ m) hlt ((A ^ (m + 1)).mulVec x₀)
        rw [show α + α * (m : ℝ) = α * ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hn
        exact hn
      simp_rw [hnorm_eq]
      have hdom : Summable fun m : ℕ ↦
          (t ^ α * ‖A‖ * ‖x₀‖) * ((t ^ α * ‖A‖) ^ m / ‖Real.Gamma (α * (m : ℝ) + (α + 1))‖) :=
        (summable_rpow_div_Gamma_norm hα (α + 1) (by positivity)).mul_left _
      refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg
          (div_nonneg (Real.rpow_nonneg ht _) (Real.Gamma_pos_of_pos (by positivity)).le)
          (norm_nonneg _)) (fun m ↦ ?_) hdom
      have hAx : ‖(A ^ (m + 1)).mulVec x₀‖ ≤ ‖A‖ ^ (m + 1) * ‖x₀‖ :=
        (Matrix.linfty_opNorm_mulVec _ _).trans
          (mul_le_mul_of_nonneg_right (linfty_opNorm_pow_le A (m + 1)) (norm_nonneg x₀))
      have hG_eq :
          ‖Real.Gamma (α * (m : ℝ) + (α + 1))‖ = Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1) := by
        rw [show α * (m : ℝ) + (α + 1) = α * ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
        exact Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      rw [hG_eq]
      calc (t ^ (α * ((m + 1 : ℕ) : ℝ)) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1)) *
              ‖(A ^ (m + 1)).mulVec x₀‖
          ≤ (t ^ (α * ((m + 1 : ℕ) : ℝ)) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1)) *
              (‖A‖ ^ (m + 1) * ‖x₀‖) :=
            mul_le_mul_of_nonneg_left hAx
              (div_nonneg (Real.rpow_nonneg ht _) (Real.Gamma_pos_of_pos (by positivity)).le)
        _ = (t ^ α * ‖A‖ * ‖x₀‖) *
              ((t ^ α * ‖A‖) ^ m / Real.Gamma (α * ((m + 1 : ℕ) : ℝ) + 1)) := by
            rw [← rpow_pow_natCast ht (m + 1), mul_pow, pow_succ (t ^ α), pow_succ ‖A‖]; ring
    have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum
    have hint_eq : MeasureTheory.riemannLiouvilleIntegral α 0
        (fun s ↦ A.mulVec (linearFDESol α A x₀ s)) t = ∫ s, (∑' m : ℕ, G m s) ∂μ := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      let LA : (n → ℝ) →+ (n → ℝ) := (Matrix.mulVecLin A).toAddMonoidHom
      have hLA : Continuous LA := continuous_const.matrix_mulVec continuous_id
      have hsmul_s := ((hasSum_linearFDESol hα A x₀ hs.1.le).map LA hLA).const_smul
        ((t - s) ^ (α - 1) / Real.Gamma α)
      refine hsmul_s.tsum_eq.symm.trans (tsum_congr fun m ↦ ?_)
      dsimp only [G, Function.comp_apply, LA, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', smul_smul]
    have hsplit := (hasSum_linearFDESol hα A x₀ ht).tsum_eq.symm
    rw [hsplit, (hasSum_linearFDESol hα A x₀ ht).summable.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, zero_add, Real.Gamma_one, div_one, pow_zero,
      one_mulVec, one_smul]
    rw [hint_eq, ← htsum]
    simp_rw [hG_val]

/-- Uniqueness of continuous solutions to the linear Volterra fractional integral equation
$Y(t) = x_0 + (I_{0^+}^\alpha (A Y))(t)$ on $[0, b]$ for $\alpha > 0$, proved via Picard
iteration bounds. -/
theorem eq_linearFDESol_of_volterra {α b : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (x₀ : n → ℝ)
    {Y : ℝ → (n → ℝ)} (hY_cont : ContinuousOn Y (Set.Icc 0 b))
    (hY_vol : ∀ t ∈ Set.Icc 0 b,
      Y t = x₀ + MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ A.mulVec (Y s)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    Y t = linearFDESol α A x₀ t := by
  open scoped Matrix.Norms.Operator in
  let X : ℝ → (n → ℝ) := linearFDESol α A x₀
  let D : ℝ → (n → ℝ) := fun s ↦ Y s - X s
  have hX_cont : ContinuousOn X (Set.Icc 0 b) :=
    (continuousOn_linearFDESol hα A x₀).mono (fun s hs ↦ hs.1)
  have hD_cont : ContinuousOn D (Set.Icc 0 b) := hY_cont.sub hX_cont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hD_cont
  have h0b : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hM_nn : 0 ≤ M := (norm_nonneg (D 0)).trans (hM 0 h0b)
  have hD_int : ∀ s ∈ Set.Icc 0 b,
      D s = MeasureTheory.riemannLiouvilleIntegral α 0 (fun u ↦ A.mulVec (D u)) s := by
    intro s hs
    have hAY_cont : ContinuousOn (fun u ↦ A.mulVec (Y u)) (Set.Icc 0 s) :=
      (continuous_const.matrix_mulVec continuous_id).comp_continuousOn
        (hY_cont.mono (Icc_subset_Icc_right hs.2))
    have hAX_cont : ContinuousOn (fun u ↦ A.mulVec (X u)) (Set.Icc 0 s) :=
      (continuous_const.matrix_mulVec continuous_id).comp_continuousOn
        (hX_cont.mono (Icc_subset_Icc_right hs.2))
    have hAY_int := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα hAY_cont
    have hAX_int := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα hAX_cont
    have hsub : (fun u ↦ A.mulVec (D u)) = (fun u ↦ A.mulVec (Y u)) - fun u ↦ A.mulVec (X u) := by
      ext u; simp [D, Matrix.mulVec_sub]
    dsimp only [D, X]
    rw [hY_vol s hs, linearFDESol_eq_add_riemannLiouvilleIntegral hα A x₀ hs.1,
      add_sub_add_left_eq_sub, hsub, MeasureTheory.riemannLiouvilleIntegral_sub hAY_int hAX_int]
  let C : ℝ := ‖A‖
  have hpicard : ∀ (k : ℕ) (s : ℝ), s ∈ Set.Icc 0 b →
      ‖D s‖ ≤ M * ((C * s ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)) := by
    intro k
    induction k with
    | zero => intro s hs; simpa using hM s hs
    | succ k ih =>
      intro s hs
      have hδk : -1 < α * (k : ℝ) := by linarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) k)]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · have hD0 : D 0 = 0 := by
          dsimp only [D, X]
          rw [hY_vol 0 h0b, MeasureTheory.riemannLiouvilleIntegral_same, add_zero,
            linearFDESol_zero hα, sub_self]
        rw [hD0, norm_zero]
        exact mul_nonneg hM_nn (div_nonneg (pow_nonneg (mul_nonneg (norm_nonneg A)
          (Real.rpow_nonneg le_rfl α)) _) (Real.Gamma_pos_of_pos (by positivity)).le)
      · have hG_alpha : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
        have hG_k : 0 < Real.Gamma (α * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
        let K : ℝ := M * C ^ (k + 1) / Real.Gamma (α * (k : ℝ) + 1)
        have hdom_int : IntegrableOn
            (fun u : ℝ ↦ K * (((s - u) ^ (α - 1) / Real.Gamma α) * u ^ (α * (k : ℝ))))
            (Ioo 0 s) := by
          have hpow : IntegrableOn (fun u : ℝ ↦ (s - u) ^ (α - 1) * u ^ (α * (k : ℝ))) (Ioo 0 s) :=
            integrableOn_sub_rpow_mul_rpow_Ioo hα hδk hs.1
          exact IntegrableOn.congr_fun (hpow.const_mul (K / Real.Gamma α))
            (fun u _ ↦ by ring) measurableSet_Ioo
        have hbound_ae : ∀ᵐ u ∂(volume.restrict (Ioo 0 s)),
            ‖((s - u) ^ (α - 1) / Real.Gamma α) • A.mulVec (D u)‖ ≤
              K * (((s - u) ^ (α - 1) / Real.Gamma α) * u ^ (α * (k : ℝ))) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hADu : ‖A.mulVec (D u)‖ ≤
              C * (M * ((C * u ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1))) :=
            (Matrix.linfty_opNorm_mulVec A (D u)).trans (mul_le_mul_of_nonneg_left
              (ih u ⟨hu.1.le, hu.2.le.trans hs.2⟩) (norm_nonneg A))
          rw [norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _), abs_of_pos hG_alpha]
          calc (s - u) ^ (α - 1) / Real.Gamma α * ‖A.mulVec (D u)‖
              ≤ (s - u) ^ (α - 1) / Real.Gamma α *
                  (C * (M * ((C * u ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)))) :=
                mul_le_mul_of_nonneg_left hADu
                  (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _) hG_alpha.le)
            _ = K * (((s - u) ^ (α - 1) / Real.Gamma α) * u ^ (α * (k : ℝ))) := by
                dsimp only [K]; rw [mul_pow, pow_succ C, rpow_pow_natCast hu.1.le k]; ring
        have hnorm_le := norm_integral_le_of_norm_le hdom_int hbound_ae
        have hint_dom : (∫ u in Ioo 0 s,
              K * (((s - u) ^ (α - 1) / Real.Gamma α) * u ^ (α * (k : ℝ)))) =
            K * (Real.Gamma (α * (k : ℝ) + 1) / Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) *
              s ^ (α * ((k + 1 : ℕ) : ℝ))) := by
          rw [integral_const_mul]
          congr 1
          have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα hδk hs_pos
          simp only [sub_zero, MeasureTheory.riemannLiouvilleIntegral_def, smul_eq_mul] at hrl
          rw [hrl, show α + α * (k : ℝ) + 1 = α * ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
            show α + α * (k : ℝ) = α * ((k + 1 : ℕ) : ℝ) by push_cast; ring]
        rw [hD_int s hs, MeasureTheory.riemannLiouvilleIntegral_def]
        refine hnorm_le.trans_eq ?_
        rw [hint_dom]
        dsimp only [K]
        rw [mul_pow, ← rpow_pow_natCast hs.1 (k + 1)]
        field_simp [hG_k.ne']
  have htend_base : Tendsto (fun k : ℕ ↦ (C * t ^ α) ^ k / ‖Real.Gamma (α * (k : ℝ) + 1)‖)
      atTop (𝓝 0) :=
    (summable_rpow_div_Gamma_norm hα 1
      (mul_nonneg (norm_nonneg A) (Real.rpow_nonneg ht.1 α))).tendsto_atTop_zero
  have htend : Tendsto (fun k : ℕ ↦ M * ((C * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)))
      atTop (𝓝 0) := by
    have hcongr : (fun k : ℕ ↦ M * ((C * t ^ α) ^ k / ‖Real.Gamma (α * (k : ℝ) + 1)‖)) =
        fun k : ℕ ↦ M * ((C * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)) := by
      ext k
      rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
    rw [← hcongr]
    simpa only [mul_zero] using tendsto_const_nhds.mul htend_base
  have hle_zero : ‖D t‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall fun k ↦ hpicard k t ht)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle_zero)

/-- Uniqueness of $C^1$ solutions to the homogeneous linear Caputo fractional differential
system ${}_0^C\mathrm{D}_t^\alpha Y(t) = A Y(t)$ on $(0, b)$ with $Y(0) = x_0$ for
$0 < \alpha < 1$. Note that $C^1[0, b]$ excludes non-equilibrium solutions ($A x_0 \neq 0$) when
$0 < \alpha < 1$ and $b > 0$; non-vacuous uniqueness for all continuous solutions is given by
`eq_linearFDESol_of_volterra`. -/
theorem eq_linearFDESol_of_caputoDeriv {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (A : Matrix n n ℝ) (x₀ : n → ℝ) {Y : ℝ → (n → ℝ)}
    (hY_diff : ContDiffOn ℝ 1 Y (Set.Icc 0 b)) (hY0 : Y 0 = x₀)
    (hY_eq : ∀ t ∈ Set.Ioo 0 b, MeasureTheory.caputoDeriv α 0 Y t = A.mulVec (Y t))
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    Y t = linearFDESol α A x₀ t := by
  refine eq_linearFDESol_of_volterra hα0 A x₀ hY_diff.continuousOn (fun s hs ↦ ?_) ht
  have hrl := MeasureTheory.riemannLiouvilleIntegral_caputoDeriv hα0 hα1 hY_diff hs
  have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0 (MeasureTheory.caputoDeriv α 0 Y) s =
      MeasureTheory.riemannLiouvilleIntegral α 0 (fun u ↦ A.mulVec (Y u)) s :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦ hY_eq u ⟨hu.1, hu.2.trans_le hs.2⟩
  rw [hcongr, hY0] at hrl
  rw [eq_add_of_sub_eq' hrl.symm, add_comm]

/-- Euclidean-space derivative of `WithLp.toLp 2 ∘ linearFDESol α A x₀` on $(0, \infty)$ for
$\alpha > 0$. -/
theorem hasDerivAt_toLp_linearFDESol {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (x₀ : n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 (linearFDESol α A x₀ s) : EuclideanSpace ℝ n))
      (WithLp.toLp 2 (((t ^ (α - 1)) • (A * mittagLeffler α α ((t ^ α) • A))).mulVec x₀)) t := by
  let e : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).symm.toContinuousLinearMap
  exact e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_linearFDESol_eq hα A x₀ ht)

/-- Pointwise derivative lift for `WithLp.toLp 2 ∘ linearFDESol α A x₀` on $(0, \infty)$ for
$\alpha > 0$. -/
theorem deriv_toLp_linearFDESol {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (x₀ : n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ (WithLp.toLp 2 (linearFDESol α A x₀ s) : EuclideanSpace ℝ n)) t =
      WithLp.toLp 2 (deriv (linearFDESol α A x₀) t) := by
  let e : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).symm.toContinuousLinearMap
  have hd : HasDerivAt (fun s ↦ (WithLp.toLp 2 (linearFDESol α A x₀ s) : EuclideanSpace ℝ n))
      (e (deriv (linearFDESol α A x₀) t)) t := by
    rw [deriv_linearFDESol hα A x₀ ht]
    exact e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_linearFDESol hα A x₀ ht)
  exact hd.deriv

/-- Euclidean-space Caputo derivative verification for `WithLp.toLp 2 ∘ linearFDESol α A x₀`
when $0 < \alpha < 1$ and $t > 0$. -/
theorem caputoDeriv_toLp_linearFDESol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (A : Matrix n n ℝ) (x₀ : n → ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0
        (fun s ↦ (WithLp.toLp 2 (linearFDESol α A x₀ s) : EuclideanSpace ℝ n)) t =
      WithLp.toLp 2 (A.mulVec (linearFDESol α A x₀ t)) := by
  let e : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).symm.toContinuousLinearMap
  rw [MeasureTheory.caputoDeriv_def]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (deriv fun s ↦ (WithLp.toLp 2 (linearFDESol α A x₀ s) : EuclideanSpace ℝ n)) t =
      MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ e (deriv (linearFDESol α A x₀) s)) t :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦
      deriv_toLp_linearFDESol hα0 A x₀ hs.1
  rw [hcongr]
  exact riemannLiouvilleIntegral_one_sub_deriv_linearFDESol_map e hα0 hα1 A x₀ ht

end LinearSystems

end Papers.arxiv_1904_08715

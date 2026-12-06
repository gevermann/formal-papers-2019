module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Polynomials with Multiple Zeros and Solvable Dynamical Systems including Models in the Plane
   with Polynomial Interactions", arXiv:1904.00496 (arXiv:1904.00496v1),
   https://arxiv.org/abs/1904.00496v1, DOI: https://doi.org/10.1063/1.5082249. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Ring

/-!
# Homogeneous Quadratic ODE Coefficient Carriers (`arXiv:1904.00496v1`)

Coefficient carrier and algebraic normal-form operations for the two-dimensional homogeneous
quadratic ODE systems studied in Section 5 of Francesco Calogero and Farrin Payandeh,
*Polynomials with Multiple Zeros and Solvable Dynamical Systems including Models in the Plane
with Polynomial Interactions* (`arXiv:1904.00496v1`, DOI `10.1063/1.5082249`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_00496.QuadSystemCoeffs`: coefficients `(a11, a12, a13, a21, a22, a23)` of
  the homogeneous quadratic planar system $\dot{x}_n = a_{n1} x_1^2 + a_{n2} x_2^2 + a_{n3} x_1 x_2$
  ($n = 1, 2$), equipped with evaluators `rhs1`, `rhs2` and Sylvester resultant `resultant`.
- `Papers.arxiv_1904_00496.quadCoeffBase`: the 2-parameter base family $(c_{nm})$ coming from
  $\dot{x}_n = (a_2 x_n + b_2 X) X$ with $X = 3 x_1 + x_2$.
- `Papers.arxiv_1904_00496.reshuffleCoeffs`: transformed quadratic coefficients $(a_{n\ell})$
  under a linear change of variables $z = A x$.
- `Papers.arxiv_1904_00496.diagonalQuadCoeffs`: decoupled diagonal quadratic coefficients
  ($a_{11} = a_{22} = 1$, other entries $0$) with resultant $1$.

## Source correspondence

Anchored to `main.tex` (`arXiv:1904.00496v1`, Section 5):
- Eq. (72a) (`5xndotaa`, `main.tex:1898`), Eq. (72b) (`5xndota`, `main.tex:1903`), Eq. (72c)
  (`5xndotb`, `main.tex:1910`), Eq. (73) (`5CC`, `main.tex:1924`):
  `QuadSystemCoeffs`, `quadCoeffBase`, `quadCoeffBase_rhs1`, `quadCoeffBase_rhs2`.
- Eqs. (76a)–(76c) (`5zxa`, `5xz`, `5D`, `main.tex:1968–1979`), Eq. (77) (`5zndot`,
  `main.tex:1983`), Eqs. (78a)–(78c) (`5an1`, `main.tex:1993–2013`): `reshuffleCoeffs`.
- Remark 5.3, Eq. (79) (`Conda`, `main.tex:2033`): `QuadSystemCoeffs.resultant`,
  `diagonalQuadCoeffs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1904_00496

/-- Coefficients of a 2D homogeneous quadratic ODE system
$\dot{x}_n = a_{n1} x_1^2 + a_{n2} x_2^2 + a_{n3} x_1 x_2$ ($n = 1, 2$). -/
@[ext]
structure QuadSystemCoeffs where
  /-- Coefficient of $x_1^2$ in the first equation. -/
  a11 : ℂ
  /-- Coefficient of $x_2^2$ in the first equation. -/
  a12 : ℂ
  /-- Coefficient of $x_1 x_2$ in the first equation. -/
  a13 : ℂ
  /-- Coefficient of $x_1^2$ in the second equation. -/
  a21 : ℂ
  /-- Coefficient of $x_2^2$ in the second equation. -/
  a22 : ℂ
  /-- Coefficient of $x_1 x_2$ in the second equation. -/
  a23 : ℂ

namespace QuadSystemCoeffs

/-- First homogeneous quadratic right-hand side
$a_{11} x_1^2 + a_{12} x_2^2 + a_{13} x_1 x_2$. -/
def rhs1 (c : QuadSystemCoeffs) (x₁ x₂ : ℂ) : ℂ :=
  c.a11 * x₁ ^ 2 + c.a12 * x₂ ^ 2 + c.a13 * x₁ * x₂

/-- Second homogeneous quadratic right-hand side
$a_{21} x_1^2 + a_{22} x_2^2 + a_{23} x_1 x_2$. -/
def rhs2 (c : QuadSystemCoeffs) (x₁ x₂ : ℂ) : ℂ :=
  c.a21 * x₁ ^ 2 + c.a22 * x₂ ^ 2 + c.a23 * x₁ * x₂

theorem rhs1_def (c : QuadSystemCoeffs) (x₁ x₂ : ℂ) :
    c.rhs1 x₁ x₂ = c.a11 * x₁ ^ 2 + c.a12 * x₂ ^ 2 + c.a13 * x₁ * x₂ := by rfl

theorem rhs2_def (c : QuadSystemCoeffs) (x₁ x₂ : ℂ) :
    c.rhs2 x₁ x₂ = c.a21 * x₁ ^ 2 + c.a22 * x₂ ^ 2 + c.a23 * x₁ * x₂ := by rfl

/-- Homogeneity of degree $2$ for the first quadratic right-hand side. -/
@[simp]
theorem rhs1_mul (c : QuadSystemCoeffs) (s x₁ x₂ : ℂ) :
    c.rhs1 (s * x₁) (s * x₂) = s ^ 2 * c.rhs1 x₁ x₂ := by
  rw [c.rhs1_def, c.rhs1_def]
  ring

/-- Homogeneity of degree $2$ for the second quadratic right-hand side. -/
@[simp]
theorem rhs2_mul (c : QuadSystemCoeffs) (s x₁ x₂ : ℂ) :
    c.rhs2 (s * x₁) (s * x₂) = s ^ 2 * c.rhs2 x₁ x₂ := by
  rw [c.rhs2_def, c.rhs2_def]
  ring

/-- The Sylvester resultant of the two homogeneous quadratic forms `c.rhs1` and `c.rhs2`. -/
def resultant (c : QuadSystemCoeffs) : ℂ :=
  (c.a11 * c.a22 - c.a21 * c.a12) ^ 2 +
    (c.a13 * c.a21 - c.a11 * c.a23) * (c.a13 * c.a22 - c.a12 * c.a23)

theorem resultant_def (c : QuadSystemCoeffs) :
    c.resultant = (c.a11 * c.a22 - c.a21 * c.a12) ^ 2 +
      (c.a13 * c.a21 - c.a11 * c.a23) * (c.a13 * c.a22 - c.a12 * c.a23) := by rfl

end QuadSystemCoeffs

/-- The 2-parameter base family of homogeneous quadratic coefficients parameterized by
$a_2, b_2 \in \mathbb{C}$, coming from $\dot{x}_n = (a_2 x_n + b_2 X) X$ with $X = 3 x_1 + x_2$. -/
def quadCoeffBase (a₂ b₂ : ℂ) : QuadSystemCoeffs where
  a11 := 3 * (a₂ + 3 * b₂)
  a12 := b₂
  a13 := a₂ + 6 * b₂
  a21 := 9 * b₂
  a22 := a₂ + b₂
  a23 := 3 * (a₂ + 2 * b₂)

@[simp] theorem quadCoeffBase_a11 (a₂ b₂ : ℂ) : (quadCoeffBase a₂ b₂).a11 = 3 * (a₂ + 3 * b₂) :=
  by rfl
@[simp] theorem quadCoeffBase_a12 (a₂ b₂ : ℂ) : (quadCoeffBase a₂ b₂).a12 = b₂ := by rfl
@[simp] theorem quadCoeffBase_a13 (a₂ b₂ : ℂ) : (quadCoeffBase a₂ b₂).a13 = a₂ + 6 * b₂ := by rfl
@[simp] theorem quadCoeffBase_a21 (a₂ b₂ : ℂ) : (quadCoeffBase a₂ b₂).a21 = 9 * b₂ := by rfl
@[simp] theorem quadCoeffBase_a22 (a₂ b₂ : ℂ) : (quadCoeffBase a₂ b₂).a22 = a₂ + b₂ := by rfl
@[simp] theorem quadCoeffBase_a23 (a₂ b₂ : ℂ) : (quadCoeffBase a₂ b₂).a23 = 3 * (a₂ + 2 * b₂) :=
  by rfl

/-- Algebraic equivalence between the factored first ODE $(a_2 x_1 + b_2 X) X$ ($X = 3 x_1 + x_2$)
and the expanded homogeneous quadratic form with coefficients `quadCoeffBase a₂ b₂`. -/
theorem quadCoeffBase_rhs1 (a₂ b₂ x₁ x₂ : ℂ) :
    (quadCoeffBase a₂ b₂).rhs1 x₁ x₂ =
      (a₂ * x₁ + b₂ * (3 * x₁ + x₂)) * (3 * x₁ + x₂) := by
  rw [QuadSystemCoeffs.rhs1_def, quadCoeffBase_a11, quadCoeffBase_a12, quadCoeffBase_a13]
  ring

/-- Algebraic equivalence between the factored second ODE $(a_2 x_2 + b_2 X) X$ ($X = 3 x_1 + x_2$)
and the expanded homogeneous quadratic form with coefficients `quadCoeffBase a₂ b₂`. -/
theorem quadCoeffBase_rhs2 (a₂ b₂ x₁ x₂ : ℂ) :
    (quadCoeffBase a₂ b₂).rhs2 x₁ x₂ =
      (a₂ * x₂ + b₂ * (3 * x₁ + x₂)) * (3 * x₁ + x₂) := by
  rw [QuadSystemCoeffs.rhs2_def, quadCoeffBase_a21, quadCoeffBase_a22, quadCoeffBase_a23]
  ring

/-- Quadratic coefficients obtained from `c` by the linear reshuffle
$z_1 = A_{11} x_1 + A_{12} x_2$, $z_2 = A_{21} x_1 + A_{22} x_2$, with determinant
$D = \det A = A_{11} A_{22} - A_{12} A_{21}$. -/
noncomputable def reshuffleCoeffs (A : Matrix (Fin 2) (Fin 2) ℂ) (c : QuadSystemCoeffs) :
    QuadSystemCoeffs where
  a11 := A.det⁻¹ ^ 2 *
    ((A 1 1) ^ 2 * (A 0 0 * c.a11 + A 0 1 * c.a21) +
      (A 1 0) ^ 2 * (A 0 0 * c.a12 + A 0 1 * c.a22) -
      A 1 1 * A 1 0 * (A 0 0 * c.a13 + A 0 1 * c.a23))
  a12 := A.det⁻¹ ^ 2 *
    ((A 0 1) ^ 2 * (A 0 0 * c.a11 + A 0 1 * c.a21) +
      (A 0 0) ^ 2 * (A 0 0 * c.a12 + A 0 1 * c.a22) -
      A 0 0 * A 0 1 * (A 0 0 * c.a13 + A 0 1 * c.a23))
  a13 := A.det⁻¹ ^ 2 *
    (-2 * A 0 1 * A 1 1 * (A 0 0 * c.a11 + A 0 1 * c.a21) -
      2 * A 1 0 * A 0 0 * (A 0 0 * c.a12 + A 0 1 * c.a22) +
      (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (A 0 0 * c.a13 + A 0 1 * c.a23))
  a21 := A.det⁻¹ ^ 2 *
    ((A 1 1) ^ 2 * (A 1 0 * c.a11 + A 1 1 * c.a21) +
      (A 1 0) ^ 2 * (A 1 0 * c.a12 + A 1 1 * c.a22) -
      A 1 1 * A 1 0 * (A 1 0 * c.a13 + A 1 1 * c.a23))
  a22 := A.det⁻¹ ^ 2 *
    ((A 0 1) ^ 2 * (A 1 0 * c.a11 + A 1 1 * c.a21) +
      (A 0 0) ^ 2 * (A 1 0 * c.a12 + A 1 1 * c.a22) -
      A 0 0 * A 0 1 * (A 1 0 * c.a13 + A 1 1 * c.a23))
  a23 := A.det⁻¹ ^ 2 *
    (-2 * A 0 1 * A 1 1 * (A 1 0 * c.a11 + A 1 1 * c.a21) -
      2 * A 1 0 * A 0 0 * (A 1 0 * c.a12 + A 1 1 * c.a22) +
      (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (A 1 0 * c.a13 + A 1 1 * c.a23))

@[simp] theorem reshuffleCoeffs_a11 (A : Matrix (Fin 2) (Fin 2) ℂ) (c : QuadSystemCoeffs) :
    (reshuffleCoeffs A c).a11 = A.det⁻¹ ^ 2 *
      ((A 1 1) ^ 2 * (A 0 0 * c.a11 + A 0 1 * c.a21) +
        (A 1 0) ^ 2 * (A 0 0 * c.a12 + A 0 1 * c.a22) -
        A 1 1 * A 1 0 * (A 0 0 * c.a13 + A 0 1 * c.a23)) := by rfl

@[simp] theorem reshuffleCoeffs_a12 (A : Matrix (Fin 2) (Fin 2) ℂ) (c : QuadSystemCoeffs) :
    (reshuffleCoeffs A c).a12 = A.det⁻¹ ^ 2 *
      ((A 0 1) ^ 2 * (A 0 0 * c.a11 + A 0 1 * c.a21) +
        (A 0 0) ^ 2 * (A 0 0 * c.a12 + A 0 1 * c.a22) -
        A 0 0 * A 0 1 * (A 0 0 * c.a13 + A 0 1 * c.a23)) := by rfl

@[simp] theorem reshuffleCoeffs_a13 (A : Matrix (Fin 2) (Fin 2) ℂ) (c : QuadSystemCoeffs) :
    (reshuffleCoeffs A c).a13 = A.det⁻¹ ^ 2 *
      (-2 * A 0 1 * A 1 1 * (A 0 0 * c.a11 + A 0 1 * c.a21) -
        2 * A 1 0 * A 0 0 * (A 0 0 * c.a12 + A 0 1 * c.a22) +
        (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (A 0 0 * c.a13 + A 0 1 * c.a23)) := by rfl

@[simp] theorem reshuffleCoeffs_a21 (A : Matrix (Fin 2) (Fin 2) ℂ) (c : QuadSystemCoeffs) :
    (reshuffleCoeffs A c).a21 = A.det⁻¹ ^ 2 *
      ((A 1 1) ^ 2 * (A 1 0 * c.a11 + A 1 1 * c.a21) +
        (A 1 0) ^ 2 * (A 1 0 * c.a12 + A 1 1 * c.a22) -
        A 1 1 * A 1 0 * (A 1 0 * c.a13 + A 1 1 * c.a23)) := by rfl

@[simp] theorem reshuffleCoeffs_a22 (A : Matrix (Fin 2) (Fin 2) ℂ) (c : QuadSystemCoeffs) :
    (reshuffleCoeffs A c).a22 = A.det⁻¹ ^ 2 *
      ((A 0 1) ^ 2 * (A 1 0 * c.a11 + A 1 1 * c.a21) +
        (A 0 0) ^ 2 * (A 1 0 * c.a12 + A 1 1 * c.a22) -
        A 0 0 * A 0 1 * (A 1 0 * c.a13 + A 1 1 * c.a23)) := by rfl

@[simp] theorem reshuffleCoeffs_a23 (A : Matrix (Fin 2) (Fin 2) ℂ) (c : QuadSystemCoeffs) :
    (reshuffleCoeffs A c).a23 = A.det⁻¹ ^ 2 *
      (-2 * A 0 1 * A 1 1 * (A 1 0 * c.a11 + A 1 1 * c.a21) -
        2 * A 1 0 * A 0 0 * (A 1 0 * c.a12 + A 1 1 * c.a22) +
        (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (A 1 0 * c.a13 + A 1 1 * c.a23)) := by rfl

/-- The concrete decoupled quadratic system $\dot{z}_1 = z_1^2$, $\dot{z}_2 = z_2^2$
($a_{11} = a_{22} = 1$, all other coefficients $0$). -/
def diagonalQuadCoeffs : QuadSystemCoeffs where
  a11 := 1
  a12 := 0
  a13 := 0
  a21 := 0
  a22 := 1
  a23 := 0

@[simp] theorem diagonalQuadCoeffs_a11 : diagonalQuadCoeffs.a11 = 1 := by rfl
@[simp] theorem diagonalQuadCoeffs_a12 : diagonalQuadCoeffs.a12 = 0 := by rfl
@[simp] theorem diagonalQuadCoeffs_a13 : diagonalQuadCoeffs.a13 = 0 := by rfl
@[simp] theorem diagonalQuadCoeffs_a21 : diagonalQuadCoeffs.a21 = 0 := by rfl
@[simp] theorem diagonalQuadCoeffs_a22 : diagonalQuadCoeffs.a22 = 1 := by rfl
@[simp] theorem diagonalQuadCoeffs_a23 : diagonalQuadCoeffs.a23 = 0 := by rfl

/-- The diagonal quadratic system $\dot{z}_1 = z_1^2$, $\dot{z}_2 = z_2^2$ has resultant $1$. -/
@[simp]
theorem diagonalQuadCoeffs_resultant : diagonalQuadCoeffs.resultant = 1 := by
  rw [QuadSystemCoeffs.resultant_def]
  norm_num

end Papers.arxiv_1904_00496

end

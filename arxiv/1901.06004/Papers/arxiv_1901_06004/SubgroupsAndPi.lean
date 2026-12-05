module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifu Zheng, "Generalized Watson Transforms
   II: The Complementary Series of GL(2, R)", arXiv:1901.06004 (v1),
   https://arxiv.org/abs/1901.06004. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Subgroups of $\mathrm{GL}(2, \mathbb{R})$ and Non-Unitary Principal Series on $V_s$

This module formalizes Section 3 of Qifu Zheng, *"Generalized Watson Transforms II: The
Complementary Series of $\mathrm{GL}(2, \mathbb{R})$"* (`arXiv:1901.06004v1`), in Lean with
standard axioms.

Following the matrix indexing convention of the source paper, elements of
$G = \mathrm{GL}(2, \mathbb{R})$ are written as
$$g = \begin{bmatrix} a & c \\ b & d \end{bmatrix}, \qquad
  a = g_{0,0},\; c = g_{0,1},\; b = g_{1,0},\; d = g_{1,1}.$$
We construct the Weyl reflection $p$, the upper-triangular Borel subgroup $Q$, the
lower-triangular subgroup $Q^t$, the unipotent subgroup $N$, and the diagonal subgroup $D$, prove
the semidirect product decomposition $Q = N \rtimes D$ and the Bruhat generation of $G$ by $N$,
$D$, and $p$, define the character $\tau_s$ of $Q^t$ and the weighted Hilbert space
$V_{\mathrm{Re}(s)} = L^2(\mathbb{R}, (1 + x^2)^{\mathrm{Re}(s)}\,dx)$, construct the bounded
representation $\pi_s$ of $\mathrm{GL}(2, \mathbb{R})$ on $V_{\mathrm{Re}(s)}$ together with its
complementary-series specialization, and prove that $\pi_s$ is unitary on $V_{\mathrm{Re}(s)}$ if
and only if $\mathrm{Re}(s) = 0$.

## Main declarations

* `Papers.arxiv_1901_06004.weylElement`: the Weyl reflection $p = \begin{bmatrix} 0 & 1 \\
  -1 & 0 \end{bmatrix} \in \mathrm{GL}(2, \mathbb{R})$ satisfying $p^2 = -I$.
* `Papers.arxiv_1901_06004.upperTriangularSubgroup`, `Papers.arxiv_1901_06004.qMatrix`:
  the upper-triangular subgroup $Q$ and its explicit matrix constructor $q(a, c, d)$.
* `Papers.arxiv_1901_06004.lowerTriangularSubgroup`, `Papers.arxiv_1901_06004.qtMatrix`:
  the lower-triangular subgroup $Q^t$ and its explicit matrix constructor.
* `Papers.arxiv_1901_06004.unipotentSubgroup`, `Papers.arxiv_1901_06004.nMatrix`:
  the abelian unipotent subgroup $N$ and its additive one-parameter constructor $n(c)$.
* `Papers.arxiv_1901_06004.diagonalSubgroup`, `Papers.arxiv_1901_06004.gammaMatrix`:
  the abelian diagonal subgroup $D$ and its constructor $\gamma(a, d)$.
* `Papers.arxiv_1901_06004.closure_unipotent_diagonal_weyl_eq_top`: generation of
  $\mathrm{GL}(2, \mathbb{R})$ by $N$, $D$, and $p$.
* `Papers.arxiv_1901_06004.tauChar`: the character $\tau_s : Q^t \to \mathbb{C}^\times$.
* `Papers.arxiv_1901_06004.measureV`, `Papers.arxiv_1901_06004.weightedL2V`: the weighted
  measure $(1 + x^2)^\sigma\,dx$ and Hilbert space $V_\sigma = L^2(\mathbb{R}, (1 + x^2)^\sigma
  dx)$.
* `Papers.arxiv_1901_06004.piRep`, `Papers.arxiv_1901_06004.piCompRep`: the bounded
  representation $\pi_s$ of $\mathrm{GL}(2, \mathbb{R})$ on $V_{\mathrm{Re}(s)}$ and its
  $\varepsilon = 0$, $s \in \mathbb{R}$ specialization.
* `Papers.arxiv_1901_06004.isUnitary_piRep_iff`: $\pi_s$ is unitary on $V_{\mathrm{Re}(s)}$ if
  and only if $\mathrm{Re}(s) = 0$.

## Source correspondence

* `main.tex`, Section 1, Eq. (1.1): `weylElement`, `weylElement_sq`.
* `main.tex`, Section 3, Eqs. (3.1)–(3.3): `upperTriangularSubgroup`, `qMatrix`,
  `lowerTriangularSubgroup`, `qtMatrix`, `unipotentSubgroup`, `nMatrix`, `diagonalSubgroup`,
  `gammaMatrix`, `instNormalUnipotentSubgroupOfUpperTriangular`,
  `unipotentSubgroup_inf_diagonalSubgroup`, `unipotentSubgroup_sup_diagonalSubgroup`,
  `qMatrix_eq_gammaMatrix_mul_nMatrix`, `gl2_bruhat_eq`.
* `main.tex`, Section 3, Proposition 3.1: `closure_unipotent_diagonal_weyl_eq_top`.
* `main.tex`, Section 3, Eqs. (3.4)–(3.5): `realSignPow`, `tauChar`, `measureV`, `weightedL2V`,
  `piActionFun`, `lintegral_piActionFun_sq`, `piRep`, `piCompRep`, `coeFn_piCompRep_apply`,
  `coeFn_piCompRep_qMatrix`, `coeFn_piCompRep_weylElement`, `isUnitary_piRep_iff`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1901_06004

/-! ### 1. Matrix Helpers, Subgroups of $\mathrm{GL}(2, \mathbb{R})$, and Bruhat Generation -/

private lemma det_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.det M = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
  Matrix.det_fin_two M

private lemma mul_apply_fin_two (A B : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The Weyl reflection $p = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ in
$\mathrm{GL}(2, \mathbb{R})$. -/
def weylElement : GL (Fin 2) ℝ where
  val := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0
  inv := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0
  val_inv := by ext i j; rw [mul_apply_fin_two]; fin_cases i <;> fin_cases j <;> norm_num
  inv_val := by ext i j; rw [mul_apply_fin_two]; fin_cases i <;> fin_cases j <;> norm_num

@[simp] theorem weylElement_apply_zero_zero :
    (weylElement : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by rfl
@[simp] theorem weylElement_apply_zero_one :
    (weylElement : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 1 := by rfl
@[simp] theorem weylElement_apply_one_zero :
    (weylElement : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -1 := by rfl
@[simp] theorem weylElement_apply_one_one :
    (weylElement : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by rfl

@[simp] theorem det_weylElement : Matrix.det (weylElement : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [det_fin_two]; norm_num

/-- The square of the Weyl reflection $p$ as a $2 \times 2$ real matrix is $-I$. -/
theorem weylElement_sq : (weylElement : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = -1 := by
  ext i j; rw [sq, mul_apply_fin_two]; fin_cases i <;> fin_cases j <;> simp

private lemma diag_ne_zero_of_one_zero_eq_zero (g : GL (Fin 2) ℝ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
  have hdet : g 0 0 * g 1 1 ≠ 0 := by
    have h := g.det_ne_zero; rwa [det_fin_two, hg, mul_zero, sub_zero] at h
  exact ⟨left_ne_zero_of_mul hdet, right_ne_zero_of_mul hdet⟩

private lemma diag_ne_zero_of_zero_one_eq_zero (g : GL (Fin 2) ℝ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
  have hdet : g 0 0 * g 1 1 ≠ 0 := by
    have h := g.det_ne_zero; rwa [det_fin_two, hg, zero_mul, sub_zero] at h
  exact ⟨left_ne_zero_of_mul hdet, right_ne_zero_of_mul hdet⟩

/-- The full upper-triangular Borel subgroup $Q \le \mathrm{GL}(2, \mathbb{R})$ consisting of
invertible matrices with $(1, 0)$ entry equal to $0$. -/
def upperTriangularSubgroup : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0}
  one_mem' := by rfl
  mul_mem' := by
    intro g h hg hh
    change ((g : Matrix (Fin 2) (Fin 2) ℝ) * h) 1 0 = 0
    rw [mul_apply_fin_two, hg, hh, zero_mul, mul_zero, add_zero]
  inv_mem' := by
    intro g hg
    have hd := (diag_ne_zero_of_one_zero_eq_zero g hg).2
    have hmul : ((g : Matrix (Fin 2) (Fin 2) ℝ) * (g⁻¹ : GL (Fin 2) ℝ)) 1 0 = 0 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]; rfl
    rw [mul_apply_fin_two, hg, zero_mul, zero_add] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hd

@[simp, grind =]
theorem mem_upperTriangularSubgroup {g : GL (Fin 2) ℝ} :
    g ∈ upperTriangularSubgroup ↔ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by rfl

/-- Explicit constructor $q(a, c, d) = \begin{bmatrix} a & c \\ 0 & d \end{bmatrix}$ for upper
triangular matrices in $\mathrm{GL}(2, \mathbb{R})$. -/
def qMatrix (a d : ℝˣ) (c : ℝ) : GL (Fin 2) ℝ where
  val := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => (a : ℝ) | 0, 1 => c | 1, 0 => 0 | 1, 1 => (d : ℝ)
  inv := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => ↑a⁻¹ | 0, 1 => -(↑a⁻¹ * c * ↑d⁻¹) | 1, 0 => 0 | 1, 1 => ↑d⁻¹
  val_inv := by ext i j; rw [mul_apply_fin_two]; fin_cases i <;> fin_cases j <;> simp [← mul_assoc]
  inv_val := by ext i j; rw [mul_apply_fin_two]; fin_cases i <;> fin_cases j <;> simp [mul_assoc]

@[simp] theorem qMatrix_apply_zero_zero (a d : ℝˣ) (c : ℝ) :
    (qMatrix a d c : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (a : ℝ) := by rfl
@[simp] theorem qMatrix_apply_zero_one (a d : ℝˣ) (c : ℝ) :
    (qMatrix a d c : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = c := by rfl
@[simp] theorem qMatrix_apply_one_zero (a d : ℝˣ) (c : ℝ) :
    (qMatrix a d c : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by rfl
@[simp] theorem qMatrix_apply_one_one (a d : ℝˣ) (c : ℝ) :
    (qMatrix a d c : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (d : ℝ) := by rfl

@[simp] theorem det_qMatrix (a d : ℝˣ) (c : ℝ) :
    Matrix.det (qMatrix a d c : Matrix (Fin 2) (Fin 2) ℝ) = (a : ℝ) * (d : ℝ) := by
  rw [det_fin_two]; simp

/-- Every matrix $q(a, c, d)$ belongs to the upper-triangular subgroup $Q$. -/
theorem qMatrix_mem_upperTriangularSubgroup (a d : ℝˣ) (c : ℝ) :
    qMatrix a d c ∈ upperTriangularSubgroup := by
  rw [mem_upperTriangularSubgroup, qMatrix_apply_one_zero]

/-- Every element of the upper-triangular subgroup $Q$ has the form $q(a, c, d)$. -/
theorem forall_mem_upperTriangularSubgroup {g : GL (Fin 2) ℝ} (hg : g ∈ upperTriangularSubgroup) :
    ∃ (a d : ℝˣ) (c : ℝ), g = qMatrix a d c := by
  rw [mem_upperTriangularSubgroup] at hg
  obtain ⟨ha, hd⟩ := diag_ne_zero_of_one_zero_eq_zero g hg
  refine ⟨Units.mk0 (g 0 0) ha, Units.mk0 (g 1 1) hd, g 0 1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j
  · simp
  · simp
  · simpa using hg
  · simp

/-- The full lower-triangular subgroup $Q^t \le \mathrm{GL}(2, \mathbb{R})$ consisting of
invertible matrices with $(0, 1)$ entry equal to $0$. -/
def lowerTriangularSubgroup : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0}
  one_mem' := by rfl
  mul_mem' := by
    intro g h hg hh
    change ((g : Matrix (Fin 2) (Fin 2) ℝ) * h) 0 1 = 0
    rw [mul_apply_fin_two, hg, hh, mul_zero, zero_mul, add_zero]
  inv_mem' := by
    intro g hg
    have ha := (diag_ne_zero_of_zero_one_eq_zero g hg).1
    have hmul : ((g : Matrix (Fin 2) (Fin 2) ℝ) * (g⁻¹ : GL (Fin 2) ℝ)) 0 1 = 0 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]; rfl
    rw [mul_apply_fin_two, hg, zero_mul, add_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left ha

@[simp, grind =]
theorem mem_lowerTriangularSubgroup {g : GL (Fin 2) ℝ} :
    g ∈ lowerTriangularSubgroup ↔ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by rfl

/-- Explicit constructor $\begin{bmatrix} a & 0 \\ b & d \end{bmatrix}$ for lower-triangular
matrices in $\mathrm{GL}(2, \mathbb{R})$. -/
def qtMatrix (a d : ℝˣ) (b : ℝ) : GL (Fin 2) ℝ where
  val := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => (a : ℝ) | 0, 1 => 0 | 1, 0 => b | 1, 1 => (d : ℝ)
  inv := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => ↑a⁻¹ | 0, 1 => 0 | 1, 0 => -(↑d⁻¹ * b * ↑a⁻¹) | 1, 1 => ↑d⁻¹
  val_inv := by ext i j; rw [mul_apply_fin_two]; fin_cases i <;> fin_cases j <;> simp [← mul_assoc]
  inv_val := by ext i j; rw [mul_apply_fin_two]; fin_cases i <;> fin_cases j <;> simp [mul_assoc]

@[simp] theorem qtMatrix_apply_zero_zero (a d : ℝˣ) (b : ℝ) :
    (qtMatrix a d b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (a : ℝ) := by rfl
@[simp] theorem qtMatrix_apply_zero_one (a d : ℝˣ) (b : ℝ) :
    (qtMatrix a d b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by rfl
@[simp] theorem qtMatrix_apply_one_zero (a d : ℝˣ) (b : ℝ) :
    (qtMatrix a d b : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = b := by rfl
@[simp] theorem qtMatrix_apply_one_one (a d : ℝˣ) (b : ℝ) :
    (qtMatrix a d b : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (d : ℝ) := by rfl

@[simp] theorem det_qtMatrix (a d : ℝˣ) (b : ℝ) :
    Matrix.det (qtMatrix a d b : Matrix (Fin 2) (Fin 2) ℝ) = (a : ℝ) * (d : ℝ) := by
  rw [det_fin_two]; simp

/-- Every matrix constructed by `qtMatrix` belongs to the lower-triangular subgroup $Q^t$. -/
theorem qtMatrix_mem_lowerTriangularSubgroup (a d : ℝˣ) (b : ℝ) :
    qtMatrix a d b ∈ lowerTriangularSubgroup := by
  rw [mem_lowerTriangularSubgroup, qtMatrix_apply_zero_one]

/-- The upper-triangular unipotent subgroup $N \le \mathrm{GL}(2, \mathbb{R})$. -/
def unipotentSubgroup : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 ∧
    (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1}
  one_mem' := by exact ⟨rfl, rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨hg00, hg10, hg11⟩ ⟨hh00, hh10, hh11⟩
    refine ⟨?_, ?_, ?_⟩
    · change ((g : Matrix (Fin 2) (Fin 2) ℝ) * h) 0 0 = 1
      rw [mul_apply_fin_two, hg00, hh00, hh10]; ring
    · change ((g : Matrix (Fin 2) (Fin 2) ℝ) * h) 1 0 = 0
      rw [mul_apply_fin_two, hg10, hh10]; ring
    · change ((g : Matrix (Fin 2) (Fin 2) ℝ) * h) 1 1 = 1
      rw [mul_apply_fin_two, hg10, hg11, hh11]; ring
  inv_mem' := by
    rintro g ⟨hg00, hg10, hg11⟩
    have hmul : (g : Matrix (Fin 2) (Fin 2) ℝ) * ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    have h10 : ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
      have h := congr_fun (congr_fun hmul 1) 0
      rw [mul_apply_fin_two, hg10, hg11] at h; simpa using h
    have h00 : ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by
      have h := congr_fun (congr_fun hmul 0) 0
      rw [mul_apply_fin_two, hg00, h10] at h; simpa using h
    have h11 : ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by
      have h := congr_fun (congr_fun hmul 1) 1
      rw [mul_apply_fin_two, hg10, hg11] at h; simpa using h
    exact ⟨h00, h10, h11⟩

@[simp, grind =]
theorem mem_unipotentSubgroup {g : GL (Fin 2) ℝ} :
    g ∈ unipotentSubgroup ↔ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 ∧
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by rfl

/-- Explicit constructor $n(c) = \begin{bmatrix} 1 & c \\ 0 & 1 \end{bmatrix}$ for unipotent
matrices in $\mathrm{GL}(2, \mathbb{R})$. -/
def nMatrix (c : ℝ) : GL (Fin 2) ℝ where
  val := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 1 | 0, 1 => c | 1, 0 => 0 | 1, 1 => 1
  inv := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 1 | 0, 1 => -c | 1, 0 => 0 | 1, 1 => 1
  val_inv := by ext i j; rw [mul_apply_fin_two]; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; rw [mul_apply_fin_two]; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem nMatrix_apply_zero_zero (c : ℝ) :
    (nMatrix c : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by rfl
@[simp] theorem nMatrix_apply_zero_one (c : ℝ) :
    (nMatrix c : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = c := by rfl
@[simp] theorem nMatrix_apply_one_zero (c : ℝ) :
    (nMatrix c : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by rfl
@[simp] theorem nMatrix_apply_one_one (c : ℝ) :
    (nMatrix c : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by rfl

@[simp] theorem det_nMatrix (c : ℝ) : Matrix.det (nMatrix c : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [det_fin_two]; simp

@[simp] theorem nMatrix_zero : nMatrix 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The unipotent parametrization $c \mapsto n(c)$ converts addition to matrix multiplication. -/
theorem nMatrix_add (c₁ c₂ : ℝ) : nMatrix (c₁ + c₂) = nMatrix c₁ * nMatrix c₂ := by
  ext i j; rw [Matrix.GeneralLinearGroup.coe_mul, mul_apply_fin_two]
  fin_cases i <;> fin_cases j <;> simp [add_comm]

@[simp] theorem nMatrix_inv (c : ℝ) : (nMatrix c)⁻¹ = nMatrix (-c) := by
  apply inv_eq_of_mul_eq_one_right; rw [← nMatrix_add, add_neg_cancel, nMatrix_zero]

/-- Every matrix $n(c)$ belongs to the unipotent subgroup $N$. -/
theorem nMatrix_mem_unipotentSubgroup (c : ℝ) : nMatrix c ∈ unipotentSubgroup := by
  simp [mem_unipotentSubgroup]

/-- Every element of $N$ is of the form $n(c)$ for $c = g_{0,1}$. -/
theorem forall_mem_unipotentSubgroup {g : GL (Fin 2) ℝ} (hg : g ∈ unipotentSubgroup) :
    g = nMatrix (g 0 1) := by
  obtain ⟨hg00, hg10, hg11⟩ := mem_unipotentSubgroup.mp hg
  ext i j; fin_cases i <;> fin_cases j
  · simpa using hg00
  · simp
  · simpa using hg10
  · simpa using hg11

/-- The unipotent subgroup $N$ is an abelian group. -/
instance instCommGroupUnipotentSubgroup : CommGroup unipotentSubgroup where
  mul_comm g h := by
    ext1; change (g : GL (Fin 2) ℝ) * h = h * g
    rw [forall_mem_unipotentSubgroup g.2, forall_mem_unipotentSubgroup h.2,
      ← nMatrix_add, ← nMatrix_add, add_comm]

/-- The diagonal subgroup $D \le \mathrm{GL}(2, \mathbb{R})$ consisting of invertible matrices
whose off-diagonal entries vanish. -/
def diagonalSubgroup : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0}
  one_mem' := by exact ⟨rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨hg01, hg10⟩ ⟨hh01, hh10⟩
    exact ⟨lowerTriangularSubgroup.mul_mem hg01 hh01,
      upperTriangularSubgroup.mul_mem hg10 hh10⟩
  inv_mem' := by
    rintro g ⟨hg01, hg10⟩
    exact ⟨lowerTriangularSubgroup.inv_mem hg01, upperTriangularSubgroup.inv_mem hg10⟩

@[simp, grind =]
theorem mem_diagonalSubgroup {g : GL (Fin 2) ℝ} :
    g ∈ diagonalSubgroup ↔ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by rfl

/-- Explicit constructor $\gamma(a, d) = \begin{bmatrix} a & 0 \\ 0 & d \end{bmatrix}$ for diagonal
matrices in $\mathrm{GL}(2, \mathbb{R})$. -/
def gammaMatrix (a d : ℝˣ) : GL (Fin 2) ℝ where
  val := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => (a : ℝ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (d : ℝ)
  inv := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => ↑a⁻¹ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => ↑d⁻¹
  val_inv := by ext i j; rw [mul_apply_fin_two]; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; rw [mul_apply_fin_two]; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem gammaMatrix_apply_zero_zero (a d : ℝˣ) :
    (gammaMatrix a d : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (a : ℝ) := by rfl
@[simp] theorem gammaMatrix_apply_zero_one (a d : ℝˣ) :
    (gammaMatrix a d : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by rfl
@[simp] theorem gammaMatrix_apply_one_zero (a d : ℝˣ) :
    (gammaMatrix a d : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by rfl
@[simp] theorem gammaMatrix_apply_one_one (a d : ℝˣ) :
    (gammaMatrix a d : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (d : ℝ) := by rfl

@[simp] theorem det_gammaMatrix (a d : ℝˣ) :
    Matrix.det (gammaMatrix a d : Matrix (Fin 2) (Fin 2) ℝ) = (a : ℝ) * (d : ℝ) := by
  rw [det_fin_two]; simp

@[simp] theorem gammaMatrix_one : gammaMatrix 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplication of diagonal matrices multiplies their diagonal entries. -/
theorem gammaMatrix_mul (a₁ d₁ a₂ d₂ : ℝˣ) :
    gammaMatrix (a₁ * a₂) (d₁ * d₂) = gammaMatrix a₁ d₁ * gammaMatrix a₂ d₂ := by
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, mul_apply_fin_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Inversion of a diagonal matrix inverts its diagonal entries. -/
@[simp]
theorem gammaMatrix_inv (a d : ℝˣ) : (gammaMatrix a d)⁻¹ = gammaMatrix a⁻¹ d⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← gammaMatrix_mul, mul_inv_cancel, mul_inv_cancel, gammaMatrix_one]

/-- Every matrix $\gamma(a, d)$ belongs to the diagonal subgroup $D$. -/
theorem gammaMatrix_mem_diagonalSubgroup (a d : ℝˣ) : gammaMatrix a d ∈ diagonalSubgroup := by
  simp [mem_diagonalSubgroup]

/-- Every element of the diagonal subgroup $D$ is of the form $\gamma(a, d)$. -/
theorem forall_mem_diagonalSubgroup {g : GL (Fin 2) ℝ} (hg : g ∈ diagonalSubgroup) :
    ∃ a d : ℝˣ, g = gammaMatrix a d := by
  obtain ⟨hg01, hg10⟩ := mem_diagonalSubgroup.mp hg
  obtain ⟨ha, hd⟩ := diag_ne_zero_of_one_zero_eq_zero g hg10
  refine ⟨Units.mk0 (g 0 0) ha, Units.mk0 (g 1 1) hd, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simpa using hg01
  · simpa using hg10
  · simp

/-- The diagonal subgroup $D$ is an abelian group. -/
instance instCommGroupDiagonalSubgroup : CommGroup diagonalSubgroup where
  mul_comm g h := by
    ext1
    change (g : GL (Fin 2) ℝ) * h = h * g
    obtain ⟨a₁, d₁, hg⟩ := forall_mem_diagonalSubgroup g.2
    obtain ⟨a₂, d₂, hh⟩ := forall_mem_diagonalSubgroup h.2
    rw [hg, hh, ← gammaMatrix_mul, ← gammaMatrix_mul, mul_comm a₁, mul_comm d₁]

/-- The unipotent subgroup $N$ is contained in the upper-triangular subgroup $Q$. -/
theorem unipotentSubgroup_le_upperTriangularSubgroup :
    unipotentSubgroup ≤ upperTriangularSubgroup :=
  fun _ hg ↦ mem_upperTriangularSubgroup.mpr (mem_unipotentSubgroup.mp hg).2.1

/-- The diagonal subgroup $D$ is contained in the upper-triangular subgroup $Q$. -/
theorem diagonalSubgroup_le_upperTriangularSubgroup :
    diagonalSubgroup ≤ upperTriangularSubgroup :=
  fun _ hg ↦ mem_upperTriangularSubgroup.mpr (mem_diagonalSubgroup.mp hg).2

/-- Explicit factorization $q(a, c, d) = \gamma(a, d)\,n(c / a)$ in the upper-triangular subgroup
$Q$. -/
theorem qMatrix_eq_gammaMatrix_mul_nMatrix (a d : ℝˣ) (c : ℝ) :
    qMatrix a d c = gammaMatrix a d * nMatrix (c / (a : ℝ)) := by
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, mul_apply_fin_two]
  fin_cases i <;> fin_cases j <;> simp [mul_div_cancel₀ _ a.ne_zero]

/-- The unipotent subgroup $N$ is normal in the upper-triangular subgroup $Q$. -/
instance instNormalUnipotentSubgroupOfUpperTriangular :
    (unipotentSubgroup.subgroupOf upperTriangularSubgroup).Normal where
  conj_mem n hn q := by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    obtain ⟨a, d, c, hq⟩ := forall_mem_upperTriangularSubgroup q.2
    have hconj : (q : GL (Fin 2) ℝ) * n * (q : GL (Fin 2) ℝ)⁻¹ =
        nMatrix ((a : ℝ) * (n : GL (Fin 2) ℝ) 0 1 * ↑d⁻¹) := by
      apply mul_inv_eq_iff_eq_mul.mpr
      rw [hq, forall_mem_unipotentSubgroup hn]
      ext i j
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
        mul_apply_fin_two, mul_apply_fin_two]
      fin_cases i <;> fin_cases j <;> simp [mul_assoc, add_comm]
    change (q : GL (Fin 2) ℝ) * n * (q : GL (Fin 2) ℝ)⁻¹ ∈ unipotentSubgroup
    rw [hconj]
    exact nMatrix_mem_unipotentSubgroup _

/-- The unipotent subgroup $N$ and diagonal subgroup $D$ intersect trivially. -/
theorem unipotentSubgroup_inf_diagonalSubgroup :
    unipotentSubgroup ⊓ diagonalSubgroup = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨hgN, hgD⟩ := Subgroup.mem_inf.mp hg
  obtain ⟨hg00, hg10, hg11⟩ := mem_unipotentSubgroup.mp hgN
  obtain ⟨hg01, _⟩ := mem_diagonalSubgroup.mp hgD
  rw [Subgroup.mem_bot]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using hg00
  · simpa using hg01
  · simpa using hg10
  · simpa using hg11

/-- The unipotent subgroup $N$ and diagonal subgroup $D$ generate the upper-triangular subgroup
$Q$. -/
theorem unipotentSubgroup_sup_diagonalSubgroup :
    unipotentSubgroup ⊔ diagonalSubgroup = upperTriangularSubgroup := by
  apply le_antisymm
  · exact sup_le unipotentSubgroup_le_upperTriangularSubgroup
      diagonalSubgroup_le_upperTriangularSubgroup
  · intro g hg
    obtain ⟨a, d, c, rfl⟩ := forall_mem_upperTriangularSubgroup hg
    rw [qMatrix_eq_gammaMatrix_mul_nMatrix]
    exact mul_mem (Subgroup.mem_sup_right (gammaMatrix_mem_diagonalSubgroup a d))
      (Subgroup.mem_sup_left (nMatrix_mem_unipotentSubgroup _))

/-- Explicit Bruhat factorization of $g = \begin{bmatrix} a & c \\ b & d \end{bmatrix} \in
\mathrm{GL}(2, \mathbb{R})$ when $b = g_{1,0} \ne 0$:
$$g = n(a / b)\,p\,\gamma(-b, -(\det g) / b)\,n(d / b).$$ -/
theorem gl2_bruhat_eq (g : GL (Fin 2) ℝ) (hb : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0) :
    g = nMatrix (g 0 0 / g 1 0) * weylElement *
      gammaMatrix (Units.mk0 (-g 1 0) (neg_ne_zero.mpr hb))
        (Units.mk0 (-Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / g 1 0)
          (div_ne_zero (neg_ne_zero.mpr g.det_ne_zero) hb)) *
      nMatrix (g 1 1 / g 1 0) := by
  ext i j
  simp only [Matrix.GeneralLinearGroup.coe_mul]
  rw [mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two,
    mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two]
  fin_cases i <;> fin_cases j
  · simp; field_simp [hb]
  · simp [det_fin_two]; field_simp [hb]; ring
  · simp
  · simp; field_simp [hb]

/-- The unipotent subgroup $N$, the diagonal subgroup $D$, and the Weyl reflection $p$ generate
$\mathrm{GL}(2, \mathbb{R})$. -/
theorem closure_unipotent_diagonal_weyl_eq_top :
    Subgroup.closure
      ((unipotentSubgroup : Set (GL (Fin 2) ℝ)) ∪
        (diagonalSubgroup : Set (GL (Fin 2) ℝ)) ∪ {weylElement}) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let S := ((unipotentSubgroup : Set (GL (Fin 2) ℝ)) ∪ (diagonalSubgroup : Set (GL (Fin 2) ℝ)) ∪
    {weylElement})
  have hN : ∀ c : ℝ, nMatrix c ∈ Subgroup.closure S :=
    fun c ↦ Subgroup.subset_closure (Or.inl (Or.inl (nMatrix_mem_unipotentSubgroup c)))
  have hD : ∀ a d : ℝˣ, gammaMatrix a d ∈ Subgroup.closure S :=
    fun a d ↦ Subgroup.subset_closure (Or.inl (Or.inr (gammaMatrix_mem_diagonalSubgroup a d)))
  have hp : weylElement ∈ Subgroup.closure S := Subgroup.subset_closure (Or.inr rfl)
  by_cases hb : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
  · obtain ⟨a, d, c, rfl⟩ := forall_mem_upperTriangularSubgroup hb
    rw [qMatrix_eq_gammaMatrix_mul_nMatrix]
    exact mul_mem (hD a d) (hN (c / (a : ℝ)))
  · rw [gl2_bruhat_eq g hb]
    exact mul_mem (mul_mem (mul_mem (hN _) hp) (hD _ _)) (hN _)

/-- The upper-triangular subgroup $Q$ and the Weyl reflection $p$ generate
$\mathrm{GL}(2, \mathbb{R})$. -/
theorem closure_upperTriangular_weyl_eq_top :
    Subgroup.closure ((upperTriangularSubgroup : Set (GL (Fin 2) ℝ)) ∪ {weylElement}) = ⊤ := by
  rw [eq_top_iff, ← closure_unipotent_diagonal_weyl_eq_top]
  apply Subgroup.closure_mono
  rintro g ((hg | hg) | hg)
  · exact Or.inl (unipotentSubgroup_le_upperTriangularSubgroup hg)
  · exact Or.inl (diagonalSubgroup_le_upperTriangularSubgroup hg)
  · exact Or.inr hg

/-! ### 2. Sign Powers, Character $\tau_s$, and Weighted Hilbert Space $V_\sigma$ -/

/-- Sign factor $\sigma(x)^\varepsilon \in \mathbb{C}$ for $\varepsilon \in \{0, 1\}$ and
$x \in \mathbb{R}$: identically $1$ when $\varepsilon = 0$, and the real sign of $x$ when
$\varepsilon = 1$. -/
noncomputable def realSignPow (ε : Fin 2) (x : ℝ) : ℂ :=
  if (ε : ℕ) = 0 then 1 else if 0 < x then 1 else if x < 0 then -1 else 0

theorem realSignPow_def (ε : Fin 2) (x : ℝ) :
    realSignPow ε x =
      if (ε : ℕ) = 0 then 1 else if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

@[simp] theorem realSignPow_zero (x : ℝ) : realSignPow 0 x = 1 := by rfl

/-- For strictly positive $x$, $\sigma(x)^\varepsilon = 1$. -/
theorem realSignPow_of_pos (ε : Fin 2) {x : ℝ} (hx : 0 < x) : realSignPow ε x = 1 := by
  rw [realSignPow_def]; split_ifs <;> rfl

/-- For strictly negative $x$ and $\varepsilon = 1$, $\sigma(x)^1 = -1$. -/
theorem realSignPow_one_of_neg {x : ℝ} (hx : x < 0) : realSignPow 1 x = -1 := by
  simp [realSignPow_def, hx, not_lt_of_gt hx]

/-- Multiplicativity $\sigma(xy)^\varepsilon = \sigma(x)^\varepsilon \sigma(y)^\varepsilon$ for all
$x, y \in \mathbb{R}$. -/
theorem realSignPow_mul (ε : Fin 2) (x y : ℝ) :
    realSignPow ε (x * y) = realSignPow ε x * realSignPow ε y := by
  rcases Fin.eq_zero_or_eq_succ ε with rfl | ⟨j, rfl⟩
  · simp
  · rw [Fin.eq_zero j]
    change realSignPow 1 (x * y) = realSignPow 1 x * realSignPow 1 y
    simp only [realSignPow_def, Fin.val_one, one_ne_zero, ↓reduceIte]
    rcases lt_trichotomy 0 x with hx | rfl | hx <;>
      rcases lt_trichotomy 0 y with hy | rfl | hy
    · simp [hx, hy, mul_pos hx hy]
    · simp
    · simp [hx, hy, not_lt_of_gt hy, mul_neg_of_pos_of_neg hx hy,
        not_lt_of_gt (mul_neg_of_pos_of_neg hx hy)]
    · simp
    · simp
    · simp
    · simp [hx, not_lt_of_gt hx, hy, mul_neg_of_neg_of_pos hx hy,
        not_lt_of_gt (mul_neg_of_neg_of_pos hx hy)]
    · simp
    · simp [hx, not_lt_of_gt hx, hy, not_lt_of_gt hy, mul_pos_of_neg_of_neg hx hy]

/-- Invariance of $\sigma(x)^\varepsilon$ under inversion: $\sigma(x^{-1})^\varepsilon =
\sigma(x)^\varepsilon$. -/
theorem realSignPow_inv (ε : Fin 2) (x : ℝ) :
    realSignPow ε x⁻¹ = realSignPow ε x := by
  rcases Fin.eq_zero_or_eq_succ ε with rfl | ⟨j, rfl⟩
  · simp
  · rw [Fin.eq_zero j]
    change realSignPow 1 x⁻¹ = realSignPow 1 x
    simp only [realSignPow_def, Fin.val_one, one_ne_zero, ↓reduceIte, inv_pos, inv_lt_zero]

/-- Multiplicativity of $\sigma(\cdot)^\varepsilon$ on quotients:
$\sigma(x / y)^\varepsilon = \sigma(x)^\varepsilon \sigma(y)^\varepsilon$. -/
theorem realSignPow_div (ε : Fin 2) (x y : ℝ) :
    realSignPow ε (x / y) = realSignPow ε x * realSignPow ε y := by
  rw [div_eq_mul_inv, realSignPow_mul, realSignPow_inv]

/-- For nonzero $x$, $(\sigma(x)^\varepsilon)^2 = 1$. -/
theorem realSignPow_mul_self (ε : Fin 2) {x : ℝ} (hx : x ≠ 0) :
    realSignPow ε x * realSignPow ε x = 1 := by
  rw [← realSignPow_mul]; exact realSignPow_of_pos ε (mul_self_pos.mpr hx)

/-- For nonzero $x$, $\|\sigma(x)^\varepsilon\| = 1$. -/
theorem norm_realSignPow (ε : Fin 2) {x : ℝ} (hx : x ≠ 0) : ‖realSignPow ε x‖ = 1 := by
  rcases Fin.eq_zero_or_eq_succ ε with rfl | ⟨j, rfl⟩
  · simp
  · rw [Fin.eq_zero j]
    change ‖realSignPow 1 x‖ = 1
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [realSignPow_one_of_neg hlt, norm_neg, norm_one]
    · rw [realSignPow_of_pos 1 hgt, norm_one]

private lemma measurable_realSignPow (ε : Fin 2) : Measurable (realSignPow ε) := by
  unfold realSignPow
  split_ifs
  · exact measurable_const
  · refine Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const ?_
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const

private noncomputable def tauCharVal (ε : Fin 2) (s : ℂ) (g : lowerTriangularSubgroup) : ℂ :=
  realSignPow ε ((g : GL (Fin 2) ℝ) 1 1) *
    ((|(g : GL (Fin 2) ℝ) 0 0| ^ (-(s.re + 1) / 2) : ℝ) : ℂ) *
    ((|(g : GL (Fin 2) ℝ) 1 1| ^ ((s.re + 1) / 2) : ℝ) : ℂ)

private lemma tauCharVal_ne_zero (ε : Fin 2) (s : ℂ) (g : lowerTriangularSubgroup) :
    tauCharVal ε s g ≠ 0 := by
  obtain ⟨ha, hd⟩ := diag_ne_zero_of_zero_one_eq_zero g.1 (mem_lowerTriangularSubgroup.mp g.2)
  unfold tauCharVal
  have hsgn : realSignPow ε ((g : GL (Fin 2) ℝ) 1 1) ≠ 0 := by
    intro h0; have := realSignPow_mul_self ε hd; simp [h0] at this
  have ha_pos : (0 : ℝ) < |(g : GL (Fin 2) ℝ) 0 0| ^ (-(s.re + 1) / 2) :=
    Real.rpow_pos_of_pos (abs_pos.mpr ha) _
  have hd_pos : (0 : ℝ) < |(g : GL (Fin 2) ℝ) 1 1| ^ ((s.re + 1) / 2) :=
    Real.rpow_pos_of_pos (abs_pos.mpr hd) _
  exact mul_ne_zero (mul_ne_zero hsgn (Complex.ofReal_ne_zero.mpr ha_pos.ne'))
    (Complex.ofReal_ne_zero.mpr hd_pos.ne')

/-- The one-dimensional character $\tau_s : Q^t \to \mathbb{C}^\times$ given on
$\begin{bmatrix} a & 0 \\ b & d \end{bmatrix} \in Q^t$ by
$\sigma(d)^\varepsilon |a|^{-(\mathrm{Re}(s)+1)/2} |d|^{(\mathrm{Re}(s)+1)/2}$. -/
noncomputable def tauChar (ε : Fin 2) (s : ℂ) : lowerTriangularSubgroup →* ℂˣ where
  toFun g := Units.mk0 (tauCharVal ε s g) (tauCharVal_ne_zero ε s g)
  map_one' := by ext; simp [tauCharVal, realSignPow_of_pos ε zero_lt_one]
  map_mul' g h := by
    ext
    have hg01 := mem_lowerTriangularSubgroup.mp g.2
    have hh01 := mem_lowerTriangularSubgroup.mp h.2
    have h00 : ((g * h : lowerTriangularSubgroup) : GL (Fin 2) ℝ) 0 0 =
        (g : GL (Fin 2) ℝ) 0 0 * (h : GL (Fin 2) ℝ) 0 0 := by
      change (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (h : GL (Fin 2) ℝ)) 0 0 = _
      rw [mul_apply_fin_two, hg01, zero_mul, add_zero]
    have h11 : ((g * h : lowerTriangularSubgroup) : GL (Fin 2) ℝ) 1 1 =
        (g : GL (Fin 2) ℝ) 1 1 * (h : GL (Fin 2) ℝ) 1 1 := by
      change (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (h : GL (Fin 2) ℝ)) 1 1 = _
      rw [mul_apply_fin_two, hh01, mul_zero, zero_add]
    simp only [Units.val_mk0, Units.val_mul, tauCharVal, h00, h11, realSignPow_mul, abs_mul]
    rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    push_cast
    ring

@[simp]
theorem coe_tauChar_apply (ε : Fin 2) (s : ℂ) (g : lowerTriangularSubgroup) :
    ((tauChar ε s g : ℂˣ) : ℂ) =
      realSignPow ε ((g : GL (Fin 2) ℝ) 1 1) *
        ((|(g : GL (Fin 2) ℝ) 0 0| ^ (-(s.re + 1) / 2) : ℝ) : ℂ) *
        ((|(g : GL (Fin 2) ℝ) 1 1| ^ ((s.re + 1) / 2) : ℝ) : ℂ) := by
  rfl

/-- Evaluation of $\tau_s$ on an explicit lower-triangular matrix $q^t(a, d, b)$. -/
theorem coe_tauChar_qtMatrix (ε : Fin 2) (s : ℂ) (a d : ℝˣ) (b : ℝ) :
    ((tauChar ε s ⟨qtMatrix a d b, qtMatrix_mem_lowerTriangularSubgroup a d b⟩ : ℂˣ) : ℂ) =
      realSignPow ε (d : ℝ) * ((|(a : ℝ)| ^ (-(s.re + 1) / 2) : ℝ) : ℂ) *
        ((|(d : ℝ)| ^ ((s.re + 1) / 2) : ℝ) : ℂ) := by
  simp

/-- The weighted measure $(1 + x^2)^\sigma\,dx$ on $\mathbb{R}$ defining the Hilbert space
$V_\sigma$. -/
noncomputable def measureV (σ : ℝ) : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) ^ σ)

theorem measureV_def (σ : ℝ) :
    measureV σ = volume.withDensity fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) ^ σ) := by
  rfl

private lemma continuous_weightV (σ : ℝ) : Continuous fun x : ℝ ↦ (1 + x ^ 2) ^ σ :=
  (continuous_const.add (continuous_id.pow 2)).rpow_const fun x ↦
    Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + x ^ 2))

private lemma measurable_ennreal_weightV (σ : ℝ) :
    Measurable fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) ^ σ) :=
  (continuous_weightV σ).measurable.ennreal_ofReal

private lemma weightV_pos (σ x : ℝ) : 0 < (1 + x ^ 2) ^ σ :=
  Real.rpow_pos_of_pos (by positivity) σ

/-- The weighted measure `measureV σ` is $\sigma$-finite. -/
instance instSigmaFiniteMeasureV (σ : ℝ) : SigmaFinite (measureV σ) := by
  unfold measureV; infer_instance

/-- The weighted measure `measureV σ` is locally finite. -/
instance instIsLocallyFiniteMeasureV (σ : ℝ) : IsLocallyFiniteMeasure (measureV σ) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_weightV σ)

/-- The weighted Hilbert space $V_\sigma = L^2(\mathbb{R}, (1 + x^2)^\sigma\,dx)$. -/
abbrev weightedL2V (σ : ℝ) : Type :=
  Lp ℂ 2 (measureV σ)

/-- The weighted measure `measureV σ` is absolutely continuous with respect to Lebesgue measure. -/
theorem measureV_absolutelyContinuous (σ : ℝ) : measureV σ ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- Lebesgue measure is absolutely continuous with respect to `measureV σ` since
$(1 + x^2)^\sigma > 0$ everywhere. -/
theorem volume_absolutelyContinuous_measureV (σ : ℝ) : volume ≪ measureV σ :=
  withDensity_absolutelyContinuous' (measurable_ennreal_weightV σ).aemeasurable <|
    Filter.Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (weightV_pos σ x)).ne'

/-- Almost-everywhere statements under `measureV σ` and under Lebesgue measure are equivalent. -/
theorem ae_measureV_iff (σ : ℝ) {p : ℝ → Prop} :
    (∀ᵐ x ∂measureV σ, p x) ↔ ∀ᵐ x, p x := by
  rw [measureV_def, ae_withDensity_iff (measurable_ennreal_weightV σ)]
  exact ⟨fun h ↦ h.mono fun x hx ↦ hx (ENNReal.ofReal_pos.mpr (weightV_pos σ x)).ne',
    fun h ↦ h.mono fun _ hx _ ↦ hx⟩

/-- Almost-everywhere function equality under `measureV σ` coincides with almost-everywhere
equality under Lebesgue measure. -/
theorem ae_eq_measureV_iff (σ : ℝ) {α : Type*} {f g : ℝ → α} :
    f =ᵐ[measureV σ] g ↔ f =ᵐ[volume] g :=
  withDensity_ae_eq (measurable_ennreal_weightV σ).aemeasurable <|
    Filter.Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (weightV_pos σ x)).ne'

/-- Lower Lebesgue integral with respect to `measureV σ` expressed against Lebesgue measure. -/
theorem lintegral_measureV (σ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂measureV σ = ∫⁻ x, f x * ENNReal.ofReal ((1 + x ^ 2) ^ σ) := by
  rw [measureV_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_ennreal_weightV σ) (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact lintegral_congr fun _ ↦ mul_comm _ _

/-- Bochner integral with respect to `measureV σ` expressed against Lebesgue measure. -/
theorem integral_measureV {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂measureV σ = ∫ x, ((1 + x ^ 2) ^ σ) • f x := by
  rw [measureV_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_ennreal_weightV σ) (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (weightV_pos σ x).le]

/-- Norm-squared integral formula on $V_\sigma$:
$\|f\|_{V_\sigma}^2 = \int_{\mathbb{R}} \|f(x)\|^2 (1 + x^2)^\sigma\,dx$. -/
theorem norm_sq_weightedL2V_eq_integral (σ : ℝ) (f : weightedL2V σ) :
    ‖f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 * (1 + x ^ 2) ^ σ := by
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := by
    simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [hre, L2.inner_def, integral_measureV]
  have heq : (fun x : ℝ ↦ ((1 + x ^ 2) ^ σ) • ⟪f x, f x⟫_ℂ) =
      fun x : ℝ ↦ ((‖f x‖ ^ 2 * (1 + x ^ 2) ^ σ : ℝ) : ℂ) := by
    ext x
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [heq, integral_complex_ofReal]
  rfl

/-- Inner-product integral formula on $V_\sigma$:
$\langle f, g \rangle_{V_\sigma} = \int_{\mathbb{R}} \langle f(x), g(x) \rangle_{\mathbb{C}}
(1 + x^2)^\sigma\,dx$. -/
theorem inner_weightedL2V_eq_integral (σ : ℝ) (f g : weightedL2V σ) :
    ⟪f, g⟫_ℂ = ∫ x : ℝ, ⟪f x, g x⟫_ℂ * (((1 + x ^ 2) ^ σ : ℝ) : ℂ) := by
  rw [L2.inner_def, integral_measureV]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.real_smul, mul_comm]

/-! ### 3. Bounded Representation $\pi_s$ on $V_{\mathrm{Re}(s)}$ and Unitarity Criterion -/

/-- Pointwise formula for the action $\pi_s(g)$ of $g = \begin{bmatrix} a & c \\ b & d \end{bmatrix}
\in \mathrm{GL}(2, \mathbb{R})$ on a function $f : \mathbb{R} \to \mathbb{C}$:
$$(\pi_s(g) f)(x) = \sigma(\det g)^\varepsilon \sigma(a + x b)^\varepsilon
  |\det g|^{(\mathrm{Re}(s)+1)/2} |a + x b|^{-(\mathrm{Re}(s)+1)}
  f\!\left(\frac{c + x d}{a + x b}\right).$$ -/
noncomputable def piActionFun (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ)
    (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  realSignPow ε (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)) *
    realSignPow ε (g 0 0 + x * g 1 0) *
    ((|Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ ((s.re + 1) / 2) : ℝ) : ℂ) *
    ((|g 0 0 + x * g 1 0| ^ (-(s.re + 1)) : ℝ) : ℂ) *
    f ((g 0 1 + x * g 1 1) / (g 0 0 + x * g 1 0))

theorem piActionFun_def (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ) (f : ℝ → ℂ) (x : ℝ) :
    piActionFun ε s g f x =
      realSignPow ε (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)) *
        realSignPow ε (g 0 0 + x * g 1 0) *
        ((|Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ ((s.re + 1) / 2) : ℝ) : ℂ) *
        ((|g 0 0 + x * g 1 0| ^ (-(s.re + 1)) : ℝ) : ℂ) *
        f ((g 0 1 + x * g 1 1) / (g 0 0 + x * g 1 0)) := by rfl

private lemma volume_affine_zero_eq_zero {α β : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    volume {x : ℝ | α + x * β = 0} = 0 := by
  by_cases hβ : β = 0
  · have hα : α ≠ 0 := h.resolve_right fun h' ↦ h' hβ
    have hemp : {x : ℝ | α + x * β = 0} = ∅ := by ext x; simp [hβ, hα]
    simp [hemp]
  · refine measure_mono_null (t := {-α / β}) (fun x hx ↦ ?_) (measure_singleton _)
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hx ⊢
    exact eq_div_of_mul_eq hβ (by linarith)

private lemma first_col_ne_zero (g : GL (Fin 2) ℝ) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 ∨ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0 := by
  by_contra h; push Not at h
  have hdet := g.det_ne_zero
  rw [det_fin_two, h.1, h.2, zero_mul, mul_zero, sub_zero] at hdet; exact hdet rfl

private lemma second_row_det_ne_zero (g : GL (Fin 2) ℝ) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 ∨ -(g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0 := by
  by_contra h; push Not at h
  have hdet := g.det_ne_zero
  rw [det_fin_two, h.1, neg_eq_zero.mp h.2, mul_zero, mul_zero, sub_zero] at hdet; exact hdet rfl

private lemma mobius_hasDerivWithinAt (g : GL (Fin 2) ℝ) :
    let s := {x : ℝ | g 0 0 + x * g 1 0 ≠ 0}
    ∀ x ∈ s, HasDerivWithinAt (fun y : ℝ ↦ (g 0 1 + y * g 1 1) / (g 0 0 + y * g 1 0))
      (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / (g 0 0 + x * g 1 0) ^ 2) s x := by
  intro s x hx
  have hnum : HasDerivAt (fun y : ℝ ↦ g 0 1 + y * g 1 1) (0 + 1 * g 1 1) x :=
    (hasDerivAt_const x (g 0 1)).add ((hasDerivAt_id x).mul_const (g 1 1))
  have hden : HasDerivAt (fun y : ℝ ↦ g 0 0 + y * g 1 0) (0 + 1 * g 1 0) x :=
    (hasDerivAt_const x (g 0 0)).add ((hasDerivAt_id x).mul_const (g 1 0))
  convert (hnum.fun_div hden hx).hasDerivWithinAt using 1
  rw [det_fin_two]; ring

private lemma mobius_injOn (g : GL (Fin 2) ℝ) :
    Set.InjOn (fun x : ℝ ↦ (g 0 1 + x * g 1 1) / (g 0 0 + x * g 1 0))
      {x : ℝ | g 0 0 + x * g 1 0 ≠ 0} := by
  intro x₁ hx₁ x₂ hx₂ heq
  simp only [Set.mem_ofPred_eq] at hx₁ hx₂
  have hdet := g.det_ne_zero; rw [det_fin_two] at hdet
  rw [div_eq_div_iff hx₁ hx₂] at heq
  have hdiff : (x₁ - x₂) * (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 0 := by linear_combination heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hdet)

private lemma mobius_sub_den (g : GL (Fin 2) ℝ) {x : ℝ} (hx : g 0 0 + x * g 1 0 ≠ 0) :
    g 1 1 - (g 0 1 + x * g 1 1) / (g 0 0 + x * g 1 0) * g 1 0 =
      Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / (g 0 0 + x * g 1 0) := by
  rw [det_fin_two]; field_simp [hx]; ring

private lemma mobius_image_eq (g : GL (Fin 2) ℝ) :
    (fun x : ℝ ↦ (g 0 1 + x * g 1 1) / (g 0 0 + x * g 1 0)) ''
        {x : ℝ | g 0 0 + x * g 1 0 ≠ 0} =
      {u : ℝ | g 1 1 - u * g 1 0 ≠ 0} := by
  have hdet := g.det_ne_zero
  ext u; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mobius_sub_den g hx]; exact div_ne_zero hdet hx
  · intro hu
    have hden : g 0 0 + (u * g 0 0 - g 0 1) / (g 1 1 - u * g 1 0) * g 1 0 =
        Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / (g 1 1 - u * g 1 0) := by
      rw [det_fin_two]; field_simp [hu]; ring
    have hnum : g 0 1 + (u * g 0 0 - g 0 1) / (g 1 1 - u * g 1 0) * g 1 1 =
        u * Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / (g 1 1 - u * g 1 0) := by
      rw [det_fin_two]; field_simp [hu]; ring
    exact ⟨(u * g 0 0 - g 0 1) / (g 1 1 - u * g 1 0),
      hden ▸ div_ne_zero hdet hu, by rw [hden, hnum]; field_simp [hu, hdet]⟩

private lemma ennreal_nnnorm_rpow_two (z : ℂ) :
    (‖z‖₊ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
  have h_two : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [← Real.rpow_natCast ‖z‖ 2, ← h_two,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) zero_le_two, ofReal_norm]
  rfl

/-- Exact Möbius change-of-variables identity for the weighted $L^2$ norm of $\pi_s(g) f$:
$$\int_{\mathbb{R}}^- \|(\pi_s(g)f)(x)\|_+^2 (1 + x^2)^{\mathrm{Re}(s)}\,dx
  = \int_{\mathbb{R}}^- \|f(u)\|_+^2 |\det g|^{-\mathrm{Re}(s)}
    \bigl((d - u b)^2 + (u a - c)^2\bigr)^{\mathrm{Re}(s)}\,du.$$ -/
theorem lintegral_piActionFun_sq (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ) (f : ℝ → ℂ) :
    ∫⁻ x : ℝ, (‖piActionFun ε s g f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) *
        ENNReal.ofReal ((1 + x ^ 2) ^ s.re) =
      ∫⁻ u : ℝ, (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) *
        ENNReal.ofReal (|Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ (-s.re) *
          ((g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2) ^ s.re) := by
  let S : Set ℝ := {x : ℝ | g 0 0 + x * g 1 0 ≠ 0}
  let T : Set ℝ := {u : ℝ | g 1 1 - u * g 1 0 ≠ 0}
  let φ : ℝ → ℝ := fun x ↦ (g 0 1 + x * g 1 1) / (g 0 0 + x * g 1 0)
  have hS_meas : MeasurableSet S :=
    ((continuous_const.add (continuous_id.mul continuous_const)).isOpen_preimage _
      isOpen_compl_singleton).measurableSet
  have hS_compl : volume Sᶜ = 0 := by
    have heq : Sᶜ = {x : ℝ | g 0 0 + x * g 1 0 = 0} := by ext x; simp [S]
    rw [heq]; exact volume_affine_zero_eq_zero (first_col_ne_zero g)
  have hT_compl : volume Tᶜ = 0 := by
    have heq : Tᶜ = {u : ℝ | g 1 1 + u * (-g 1 0) = 0} := by
      ext u; simp [T, sub_eq_add_neg, mul_neg]
    rw [heq]; exact volume_affine_zero_eq_zero (second_row_det_ne_zero g)
  have hLHS : (∫⁻ x : ℝ, (‖piActionFun ε s g f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) *
        ENNReal.ofReal ((1 + x ^ 2) ^ s.re)) =
      ∫⁻ x in S, (‖piActionFun ε s g f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) *
        ENNReal.ofReal ((1 + x ^ 2) ^ s.re) := by
    rw [← setLIntegral_univ, ← setLIntegral_congr (ae_eq_univ.mpr hS_compl)]
  have hRHS : (∫⁻ u : ℝ, (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) *
        ENNReal.ofReal (|Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ (-s.re) *
          ((g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2) ^ s.re)) =
      ∫⁻ u in φ '' S, (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) *
        ENNReal.ofReal (|Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ (-s.re) *
          ((g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2) ^ s.re) := by
    rw [mobius_image_eq g, ← setLIntegral_univ, ← setLIntegral_congr (ae_eq_univ.mpr hT_compl)]
  rw [hLHS, hRHS, lintegral_image_eq_lintegral_abs_deriv_mul hS_meas
    (mobius_hasDerivWithinAt g) (mobius_injOn g)]
  refine setLIntegral_congr_fun hS_meas fun x hx ↦ ?_
  have hx0 : g 0 0 + x * g 1 0 ≠ 0 := hx
  have hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := g.det_ne_zero
  have hv1 : g 1 1 - φ x * g 1 0 =
      Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / (g 0 0 + x * g 1 0) := mobius_sub_den g hx0
  have hv2 : φ x * g 0 0 - g 0 1 =
      x * Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / (g 0 0 + x * g 1 0) := by
    simp only [φ, det_fin_two]; field_simp [hx0]; ring
  set Δ := Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)
  set D := g 0 0 + x * g 1 0
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hdet
  have hD_pos : 0 < |D| := abs_pos.mpr hx0
  have h1x_pos : 0 < 1 + x ^ 2 := by positivity
  rw [ennreal_nnnorm_rpow_two, ennreal_nnnorm_rpow_two,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have hnorm_pi : ‖piActionFun ε s g f x‖ =
      |Δ| ^ ((s.re + 1) / 2) * |D| ^ (-(s.re + 1)) * ‖f (φ x)‖ := by
    simp only [piActionFun, Δ, D, φ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_realSignPow ε hdet, norm_realSignPow ε hx0, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos hΔ_pos _), abs_of_pos (Real.rpow_pos_of_pos hD_pos _)]
  have hquad : (g 1 1 - φ x * g 1 0) ^ 2 + (φ x * g 0 0 - g 0 1) ^ 2 =
      (|Δ| ^ (2 : ℝ) * |D| ^ (-2 : ℝ)) * (1 + x ^ 2) := by
    rw [hv1, hv2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
      Real.rpow_neg hD_pos.le, Real.rpow_natCast, sq_abs]
    field_simp [hx0]
  have hderiv_abs : |Δ / D ^ 2| = |Δ| * |D| ^ (-2 : ℝ) := by
    rw [abs_div, abs_pow, div_eq_mul_inv,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hD_pos.le, Real.rpow_natCast]
  rw [hnorm_pi, hquad, hderiv_abs,
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hΔ_pos.le _) (Real.rpow_nonneg hD_pos.le _))
      h1x_pos.le,
    Real.mul_rpow (Real.rpow_nonneg hΔ_pos.le _) (Real.rpow_nonneg hD_pos.le _),
    ← Real.rpow_mul hΔ_pos.le, ← Real.rpow_mul hD_pos.le]
  have hsq1 : (|Δ| ^ ((s.re + 1) / 2) * |D| ^ (-(s.re + 1)) * ‖f (φ x)‖) ^ 2 =
      |Δ| ^ (s.re + 1) * |D| ^ (-2 * (s.re + 1)) * ‖f (φ x)‖ ^ 2 := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (|Δ| ^ _) 2, ← Real.rpow_natCast (|D| ^ _) 2,
      ← Real.rpow_mul hΔ_pos.le, ← Real.rpow_mul hD_pos.le]
    ring_nf
  have hΔ_comb : |Δ| * |Δ| ^ (-s.re) * |Δ| ^ (2 * s.re) = |Δ| ^ (s.re + 1) := by
    nth_rw 1 [← Real.rpow_one |Δ|]
    rw [← Real.rpow_add hΔ_pos, ← Real.rpow_add hΔ_pos]; ring_nf
  have hD_comb : |D| ^ (-2 : ℝ) * |D| ^ (-2 * s.re) = |D| ^ (-2 * (s.re + 1)) := by
    rw [← Real.rpow_add hD_pos]; ring_nf
  rw [hsq1, ← hΔ_comb, ← hD_comb]
  dsimp only [φ, D]
  ring

private def frobSq (g : GL (Fin 2) ℝ) : ℝ :=
  g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2

private lemma frobSq_pos (g : GL (Fin 2) ℝ) : 0 < frobSq g := by
  rcases first_col_ne_zero g with ha | hb
  · have : 0 < g 0 0 ^ 2 := sq_pos_of_ne_zero ha
    unfold frobSq; positivity
  · have : 0 < g 1 0 ^ 2 := sq_pos_of_ne_zero hb
    unfold frobSq; positivity

private lemma quadratic_le_frobSq_mul (g : GL (Fin 2) ℝ) (u : ℝ) :
    (g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2 ≤ frobSq g * (1 + u ^ 2) := by
  unfold frobSq
  nlinarith [sq_nonneg (g 1 1 * u + g 1 0), sq_nonneg (g 0 0 + u * g 0 1)]

private lemma det_sq_mul_le_frobSq_mul_quadratic (g : GL (Fin 2) ℝ) (u : ℝ) :
    Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 * (1 + u ^ 2) ≤
      frobSq g * ((g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2) := by
  rw [det_fin_two]; unfold frobSq
  nlinarith [sq_nonneg (g 0 0 * (u * g 0 0 - g 0 1) - g 1 0 * (g 1 1 - u * g 1 0)),
    sq_nonneg (g 0 1 * (u * g 0 0 - g 0 1) - g 1 1 * (g 1 1 - u * g 1 0))]

/-- For every $g \in \mathrm{GL}(2, \mathbb{R})$, the Möbius denominator quadratic form is bounded
above by a positive multiple of $1 + u^2$. -/
theorem exists_quadratic_upper_bound (g : GL (Fin 2) ℝ) :
    ∃ C > 0, ∀ u : ℝ, (g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2 ≤ C * (1 + u ^ 2) :=
  ⟨frobSq g, frobSq_pos g, quadratic_le_frobSq_mul g⟩

/-- For every $g \in \mathrm{GL}(2, \mathbb{R})$, the Möbius denominator quadratic form is bounded
below by a positive multiple of $1 + u^2$. -/
theorem exists_quadratic_lower_bound (g : GL (Fin 2) ℝ) :
    ∃ c > 0, ∀ u : ℝ, c * (1 + u ^ 2) ≤ (g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2 := by
  have hfrob := frobSq_pos g
  have hdet : 0 < Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := sq_pos_of_ne_zero g.det_ne_zero
  refine ⟨Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 / frobSq g, div_pos hdet hfrob, fun u ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hfrob, mul_comm _ (frobSq g)]
  exact det_sq_mul_le_frobSq_mul_quadratic g u

private noncomputable def piWeightBound (σ : ℝ) (g : GL (Fin 2) ℝ) : ℝ :=
  |Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ (-σ) *
    max (frobSq g ^ σ) ((Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 / frobSq g) ^ σ)

private lemma piWeightBound_pos (σ : ℝ) (g : GL (Fin 2) ℝ) : 0 < piWeightBound σ g := by
  unfold piWeightBound
  have hdet : 0 < |Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| := abs_pos.mpr g.det_ne_zero
  have hfrob : 0 < frobSq g ^ σ := Real.rpow_pos_of_pos (frobSq_pos g) σ
  exact mul_pos (Real.rpow_pos_of_pos hdet _) (lt_of_lt_of_le hfrob (le_max_left _ _))

private lemma mobius_weight_le_piWeightBound (σ : ℝ) (g : GL (Fin 2) ℝ) (u : ℝ) :
    |Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ (-σ) *
        ((g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2) ^ σ ≤
      piWeightBound σ g * (1 + u ^ 2) ^ σ := by
  unfold piWeightBound
  rw [mul_assoc]
  gcongr
  have hfrob := frobSq_pos g
  have h1u : 0 < 1 + u ^ 2 := by positivity
  have hlow_c : 0 < Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 / frobSq g :=
    div_pos (sq_pos_of_ne_zero g.det_ne_zero) hfrob
  have hlow : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 / frobSq g * (1 + u ^ 2) ≤
      (g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hfrob, mul_comm _ (frobSq g)]
    exact det_sq_mul_le_frobSq_mul_quadratic g u
  have hq_pos : 0 < (g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2 :=
    lt_of_lt_of_le (mul_pos hlow_c h1u) hlow
  rcases le_or_gt 0 σ with hσ | hσ
  · calc
      ((g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2) ^ σ
        ≤ (frobSq g * (1 + u ^ 2)) ^ σ :=
          Real.rpow_le_rpow hq_pos.le (quadratic_le_frobSq_mul g u) hσ
      _ = frobSq g ^ σ * (1 + u ^ 2) ^ σ := Real.mul_rpow hfrob.le h1u.le
      _ ≤ max (frobSq g ^ σ)
            ((Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 / frobSq g) ^ σ) *
            (1 + u ^ 2) ^ σ := by gcongr; exact le_max_left _ _
  · calc
      ((g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2) ^ σ
        ≤ (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 / frobSq g * (1 + u ^ 2)) ^ σ :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hlow_c h1u) hlow hσ.le
      _ = (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 / frobSq g) ^ σ * (1 + u ^ 2) ^ σ :=
          Real.mul_rpow hlow_c.le h1u.le
      _ ≤ max (frobSq g ^ σ)
            ((Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 / frobSq g) ^ σ) *
            (1 + u ^ 2) ^ σ := by gcongr; exact le_max_right _ _

private lemma ae_comp_mobius (g : GL (Fin 2) ℝ) {p : ℝ → Prop} (hp : ∀ᵐ u, p u) :
    ∀ᵐ x, p ((g 0 1 + x * g 1 1) / (g 0 0 + x * g 1 0)) := by
  let S : Set ℝ := {x : ℝ | g 0 0 + x * g 1 0 ≠ 0}
  let φ : ℝ → ℝ := fun x ↦ (g 0 1 + x * g 1 1) / (g 0 0 + x * g 1 0)
  let M : Set ℝ := toMeasurable volume {u : ℝ | ¬p u}
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM_zero : volume M = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hp
  have hS_meas : MeasurableSet S :=
    ((continuous_const.add (continuous_id.mul continuous_const)).isOpen_preimage _
      isOpen_compl_singleton).measurableSet
  have hφ_meas : Measurable φ :=
    (measurable_const.add (measurable_id.mul measurable_const)).div
      (measurable_const.add (measurable_id.mul measurable_const))
  have hS_ae : ∀ᵐ x, x ∈ S := by
    rw [ae_iff]
    have heq : {x : ℝ | x ∉ S} = {x : ℝ | g 0 0 + x * g 1 0 = 0} := by ext x; simp [S]
    rw [heq]; exact volume_affine_zero_eq_zero (first_col_ne_zero g)
  have hlint : ∫⁻ x in S,
      ENNReal.ofReal |Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / (g 0 0 + x * g 1 0) ^ 2| *
        M.indicator 1 (φ x) = 0 := by
    rw [← lintegral_image_eq_lintegral_abs_deriv_mul hS_meas
      (mobius_hasDerivWithinAt g) (mobius_injOn g)]
    refine nonpos_iff_eq_zero.mp ?_
    calc
      ∫⁻ u in φ '' S, M.indicator 1 u ≤ ∫⁻ u, M.indicator 1 u := setLIntegral_le_lintegral _ _
      _ = volume M := lintegral_indicator_one hM_meas
      _ = 0 := hM_zero
  have h_integrand_meas : Measurable fun x : ℝ ↦
      ENNReal.ofReal |Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / (g 0 0 + x * g 1 0) ^ 2| *
        M.indicator 1 (φ x) := by
    have hd : Measurable fun x : ℝ ↦
        ENNReal.ofReal |Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / (g 0 0 + x * g 1 0) ^ 2| :=
      (continuous_abs.measurable.comp (measurable_const.div
        ((measurable_const.add (measurable_id.mul measurable_const)).pow_const 2))).ennreal_ofReal
    exact hd.mul ((measurable_one.indicator hM_meas).comp hφ_meas)
  have hae_S := (ae_restrict_iff' hS_meas).mp ((lintegral_eq_zero_iff h_integrand_meas).mp hlint)
  filter_upwards [hae_S, hS_ae] with x hx hxS
  have hjac_pos : 0 < |Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / (g 0 0 + x * g 1 0) ^ 2| :=
    abs_pos.mpr (div_ne_zero g.det_ne_zero (pow_ne_zero 2 hxS))
  have hind_zero : M.indicator (1 : ℝ → ℝ≥0∞) (φ x) = 0 :=
    (mul_eq_zero.mp (hx hxS)).resolve_left (ENNReal.ofReal_pos.mpr hjac_pos).ne'
  have hnotM : φ x ∉ M := fun hm ↦ by simp [Set.indicator_of_mem hm] at hind_zero
  exact Classical.not_not.mp fun hnp ↦ hnotM (subset_toMeasurable _ _ hnp)

private lemma piActionFun_congr_ae (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ) {f₁ f₂ : ℝ → ℂ}
    (hf : f₁ =ᵐ[volume] f₂) :
    piActionFun ε s g f₁ =ᵐ[volume] piActionFun ε s g f₂ := by
  filter_upwards [ae_comp_mobius g hf] with x hx
  simp only [piActionFun, hx]

private lemma measurable_piActionFun (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ) {f : ℝ → ℂ}
    (hf : Measurable f) :
    Measurable (piActionFun ε s g f) := by
  have hlin1 : Measurable fun x : ℝ ↦ g 0 0 + x * g 1 0 :=
    measurable_const.add (measurable_id.mul measurable_const)
  have hlin2 : Measurable fun x : ℝ ↦ g 0 1 + x * g 1 1 :=
    measurable_const.add (measurable_id.mul measurable_const)
  unfold piActionFun
  refine (((measurable_const.mul ((measurable_realSignPow ε).comp hlin1)).mul
    measurable_const).mul ?_).mul (hf.comp (hlin2.div hlin1))
  exact Complex.measurable_ofReal.comp ((continuous_abs.measurable.comp hlin1).pow_const _)

private lemma aestronglyMeasurable_piActionFun (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ)
    {f : ℝ → ℂ} (hf : AEStronglyMeasurable f (measureV s.re)) :
    AEStronglyMeasurable (piActionFun ε s g f) (measureV s.re) := by
  let f₀ := hf.mk f
  have hf₀_meas : Measurable f₀ := hf.stronglyMeasurable_mk.measurable
  have h_ae : f₀ =ᵐ[volume] f := (ae_eq_measureV_iff s.re).mp hf.ae_eq_mk.symm
  exact (measurable_piActionFun ε s g hf₀_meas).aestronglyMeasurable.congr
    ((ae_eq_measureV_iff s.re).mpr (piActionFun_congr_ae ε s g h_ae))

private lemma eLpNorm_piActionFun_le (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f (measureV s.re)) :
    eLpNorm (piActionFun ε s g f) 2 (measureV s.re) ≤
      ENNReal.ofReal (piWeightBound s.re g ^ (1 / 2 : ℝ)) *
        eLpNorm f 2 (measureV s.re) := by
  have h_two : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_piActionFun ε s g hf),
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf,
    eLpNorm', eLpNorm', h_two]
  simp only [eNorm_eq_nnNorm]
  rw [lintegral_measureV, lintegral_piActionFun_sq]
  have hbound : ∫⁻ u : ℝ, (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) *
        ENNReal.ofReal (|Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ (-s.re) *
          ((g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2) ^ s.re) ≤
      ENNReal.ofReal (piWeightBound s.re g) *
        ∫⁻ u : ℝ, (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂measureV s.re := by
    rw [lintegral_measureV, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun u ↦ ?_
    calc
      (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) *
          ENNReal.ofReal (|Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ (-s.re) *
            ((g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2) ^ s.re)
        ≤ (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) *
            ENNReal.ofReal (piWeightBound s.re g * (1 + u ^ 2) ^ s.re) :=
          mul_le_mul_of_nonneg_left
            (ENNReal.ofReal_le_ofReal (mobius_weight_le_piWeightBound s.re g u)) zero_le
      _ = ENNReal.ofReal (piWeightBound s.re g) *
            ((‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) * ENNReal.ofReal ((1 + u ^ 2) ^ s.re)) := by
          rw [ENNReal.ofReal_mul (piWeightBound_pos s.re g).le]; ring
  calc
    (∫⁻ u : ℝ, (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) *
        ENNReal.ofReal (|Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ (-s.re) *
          ((g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2) ^ s.re)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (piWeightBound s.re g) *
          ∫⁻ u : ℝ, (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂measureV s.re) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hbound (by positivity)
    _ = ENNReal.ofReal (piWeightBound s.re g ^ (1 / 2 : ℝ)) *
          (∫⁻ u : ℝ, (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂measureV s.re) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (piWeightBound_pos s.re g).le (by positivity)]

/-- The action $\pi_s(g)$ preserves $L^2(\mathbb{R}, (1 + x^2)^{\mathrm{Re}(s)}\,dx)$. -/
theorem MemLp.piActionFun (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (measureV s.re)) :
    MemLp (piActionFun ε s g f) 2 (measureV s.re) :=
  memLp_iff.mpr <| (eLpNorm_piActionFun_le ε s g f hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

private noncomputable def piRepLinearMap (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ) :
    weightedL2V s.re →ₗ[ℂ] weightedL2V s.re where
  toFun f := (MemLp.piActionFun ε s g (Lp.memLp f)).toLp (piActionFun ε s g f)
  map_add' f₁ f₂ := by
    ext1; rw [ae_eq_measureV_iff]
    have h1 := (ae_eq_measureV_iff s.re).mp
      ((MemLp.piActionFun ε s g (Lp.memLp (f₁ + f₂))).coeFn_toLp)
    have h2 := (ae_eq_measureV_iff s.re).mp (Lp.coeFn_add f₁ f₂)
    have h3 := (ae_eq_measureV_iff s.re).mp
      (Lp.coeFn_add ((MemLp.piActionFun ε s g (Lp.memLp f₁)).toLp _)
        ((MemLp.piActionFun ε s g (Lp.memLp f₂)).toLp _))
    have h4 := (ae_eq_measureV_iff s.re).mp ((MemLp.piActionFun ε s g (Lp.memLp f₁)).coeFn_toLp)
    have h5 := (ae_eq_measureV_iff s.re).mp ((MemLp.piActionFun ε s g (Lp.memLp f₂)).coeFn_toLp)
    filter_upwards [h1, piActionFun_congr_ae ε s g h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, hx2, hx3, Pi.add_apply, hx4, hx5]
    simp only [piActionFun, Pi.add_apply, mul_add]
  map_smul' c f := by
    ext1; rw [ae_eq_measureV_iff]
    have h1 := (ae_eq_measureV_iff s.re).mp
      ((MemLp.piActionFun ε s g (Lp.memLp (c • f))).coeFn_toLp)
    have h2 := (ae_eq_measureV_iff s.re).mp (Lp.coeFn_smul c f)
    have h3 := (ae_eq_measureV_iff s.re).mp
      (Lp.coeFn_smul c ((MemLp.piActionFun ε s g (Lp.memLp f)).toLp _))
    have h4 := (ae_eq_measureV_iff s.re).mp ((MemLp.piActionFun ε s g (Lp.memLp f)).coeFn_toLp)
    filter_upwards [h1, piActionFun_congr_ae ε s g h2, h3, h4] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, RingHom.id_apply, hx3, Pi.smul_apply, hx4]
    simp only [piActionFun, Pi.smul_apply, smul_eq_mul]; ring

private lemma norm_piRepLinearMap_le (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ)
    (f : weightedL2V s.re) :
    ‖piRepLinearMap ε s g f‖ ≤ piWeightBound s.re g ^ (1 / 2 : ℝ) * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  change (eLpNorm ↑((MemLp.piActionFun ε s g (Lp.memLp f)).toLp (piActionFun ε s g f))
    2 (measureV s.re)).toReal ≤ _
  rw [eLpNorm_congr_ae ((MemLp.piActionFun ε s g (Lp.memLp f)).coeFn_toLp)]
  have hle := eLpNorm_piActionFun_le ε s g f (Lp.aestronglyMeasurable f)
  have hfin : ENNReal.ofReal (piWeightBound s.re g ^ (1 / 2 : ℝ)) *
      eLpNorm f 2 (measureV s.re) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
  calc
    (eLpNorm (piActionFun ε s g f) 2 (measureV s.re)).toReal
      ≤ (ENNReal.ofReal (piWeightBound s.re g ^ (1 / 2 : ℝ)) *
          eLpNorm f 2 (measureV s.re)).toReal := ENNReal.toReal_mono hfin hle
    _ = piWeightBound s.re g ^ (1 / 2 : ℝ) * (eLpNorm f 2 (measureV s.re)).toReal := by
        rw [ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (piWeightBound_pos s.re g).le _)]

private noncomputable def piRepCLM (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ) :
    weightedL2V s.re →L[ℂ] weightedL2V s.re :=
  (piRepLinearMap ε s g).mkContinuous (piWeightBound s.re g ^ (1 / 2 : ℝ))
    (norm_piRepLinearMap_le ε s g)

private lemma coeFn_piRepCLM (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ) (f : weightedL2V s.re) :
    piRepCLM ε s g f =ᵐ[measureV s.re] piActionFun ε s g f :=
  (MemLp.piActionFun ε s g (Lp.memLp f)).coeFn_toLp

/-- The non-unitary principal series representation $\pi_s$ of $\mathrm{GL}(2, \mathbb{R})$ by
bounded operators on $V_{\mathrm{Re}(s)} = L^2(\mathbb{R}, (1 + x^2)^{\mathrm{Re}(s)}\,dx)$. -/
noncomputable def piRep (ε : Fin 2) (s : ℂ) :
    ContRepresentation ℂ (GL (Fin 2) ℝ) (weightedL2V s.re) where
  toMonoidHom :=
    { toFun := piRepCLM ε s
      map_one' := by
        ext f : 1; ext1
        refine (coeFn_piRepCLM ε s 1 f).trans (Filter.Eventually.of_forall fun x ↦ ?_)
        have h10 : ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
        have h01 : ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
        have h00 : ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
        have h11 : ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := rfl
        simp [piActionFun, h00, h01, h10, h11, realSignPow_of_pos ε zero_lt_one]
      map_mul' g₁ g₂ := by
        ext f : 1; ext1
        change (piRepCLM ε s (g₁ * g₂) f : ℝ → ℂ) =ᵐ[measureV s.re]
          piRepCLM ε s g₁ (piRepCLM ε s g₂ f)
        rw [ae_eq_measureV_iff]
        have h12 := (ae_eq_measureV_iff s.re).mp (coeFn_piRepCLM ε s (g₁ * g₂) f)
        have h1 := (ae_eq_measureV_iff s.re).mp (coeFn_piRepCLM ε s g₁ (piRepCLM ε s g₂ f))
        have h2 := (ae_eq_measureV_iff s.re).mp (coeFn_piRepCLM ε s g₂ f)
        have hae_g1 : ∀ᵐ x : ℝ, g₁ 0 0 + x * g₁ 1 0 ≠ 0 := by
          rw [ae_iff]; simpa using volume_affine_zero_eq_zero (first_col_ne_zero g₁)
        filter_upwards [h12, h1, piActionFun_congr_ae ε s g₁ h2, hae_g1] with
          x hx12 hx1 hx2 hx_g1
        rw [hx12, hx1, hx2]
        have hm00 : ((g₁ * g₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
            g₁ 0 0 * g₂ 0 0 + g₁ 0 1 * g₂ 1 0 := mul_apply_fin_two g₁ g₂ 0 0
        have hm01 : ((g₁ * g₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
            g₁ 0 0 * g₂ 0 1 + g₁ 0 1 * g₂ 1 1 := mul_apply_fin_two g₁ g₂ 0 1
        have hm10 : ((g₁ * g₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
            g₁ 1 0 * g₂ 0 0 + g₁ 1 1 * g₂ 1 0 := mul_apply_fin_two g₁ g₂ 1 0
        have hm11 : ((g₁ * g₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
            g₁ 1 0 * g₂ 0 1 + g₁ 1 1 * g₂ 1 1 := mul_apply_fin_two g₁ g₂ 1 1
        set y := (g₁ 0 1 + x * g₁ 1 1) / (g₁ 0 0 + x * g₁ 1 0)
        have hden2 : g₂ 0 0 + y * g₂ 1 0 =
            ((g₁ * g₂) 0 0 + x * (g₁ * g₂) 1 0) / (g₁ 0 0 + x * g₁ 1 0) := by
          simp only [y]; rw [hm00, hm10]; field_simp [hx_g1]; ring
        have hnum2 : g₂ 0 1 + y * g₂ 1 1 =
            ((g₁ * g₂) 0 1 + x * (g₁ * g₂) 1 1) / (g₁ 0 0 + x * g₁ 1 0) := by
          simp only [y]; rw [hm01, hm11]; field_simp [hx_g1]; ring
        have harg : (g₂ 0 1 + y * g₂ 1 1) / (g₂ 0 0 + y * g₂ 1 0) =
            ((g₁ * g₂) 0 1 + x * (g₁ * g₂) 1 1) / ((g₁ * g₂) 0 0 + x * (g₁ * g₂) 1 0) := by
          rw [hnum2, hden2, div_div_div_cancel_right₀ hx_g1]
        have hsign_den : realSignPow ε (g₁ 0 0 + x * g₁ 1 0) *
            realSignPow ε (g₂ 0 0 + y * g₂ 1 0) =
            realSignPow ε ((g₁ * g₂) 0 0 + x * (g₁ * g₂) 1 0) := by
          rw [hden2, realSignPow_div, mul_left_comm, realSignPow_mul_self ε hx_g1, mul_one]
        have hrpow_den : |g₁ 0 0 + x * g₁ 1 0| ^ (-(s.re + 1)) *
            |g₂ 0 0 + y * g₂ 1 0| ^ (-(s.re + 1)) =
            |(g₁ * g₂) 0 0 + x * (g₁ * g₂) 1 0| ^ (-(s.re + 1)) := by
          rw [hden2, abs_div, Real.div_rpow (abs_nonneg _) (abs_nonneg _),
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos (abs_pos.mpr hx_g1) _).ne']
        have hdet_mul : Matrix.det ((g₁ * g₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
            Matrix.det (g₁ : Matrix (Fin 2) (Fin 2) ℝ) *
              Matrix.det (g₂ : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul]
        simp only [piActionFun, y] at *
        rw [harg, hdet_mul, realSignPow_mul, abs_mul,
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        have hpow_cast : (((|(g₁ * g₂) 0 0 + x * (g₁ * g₂) 1 0| ^ (-(s.re + 1)) : ℝ) : ℂ)) =
            ((|g₁ 0 0 + x * g₁ 1 0| ^ (-(s.re + 1)) : ℝ) : ℂ) *
              ((|g₂ 0 0 + y * g₂ 1 0| ^ (-(s.re + 1)) : ℝ) : ℂ) := by
          rw [← hrpow_den, Complex.ofReal_mul]
        rw [hpow_cast]; push_cast
        linear_combination
          -(realSignPow ε (Matrix.det (g₁ : Matrix (Fin 2) (Fin 2) ℝ)) *
            realSignPow ε (Matrix.det (g₂ : Matrix (Fin 2) (Fin 2) ℝ)) *
            ((|Matrix.det (g₁ : Matrix (Fin 2) (Fin 2) ℝ)| ^ ((s.re + 1) / 2) : ℝ) : ℂ) *
            ((|Matrix.det (g₂ : Matrix (Fin 2) (Fin 2) ℝ)| ^ ((s.re + 1) / 2) : ℝ) : ℂ) *
            ((|g₁ 0 0 + x * g₁ 1 0| ^ (-(s.re + 1)) : ℝ) : ℂ) *
            ((|g₂ 0 0 + y * g₂ 1 0| ^ (-(s.re + 1)) : ℝ) : ℂ) *
            f (((g₁ * g₂) 0 1 + x * (g₁ * g₂) 1 1) /
              ((g₁ * g₂) 0 0 + x * (g₁ * g₂) 1 0))) * hsign_den }

/-- Almost-everywhere evaluation of `piRep ε s g f` as `piActionFun ε s g f`. -/
theorem coeFn_piRep_apply (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ) (f : weightedL2V s.re) :
    piRep ε s g f =ᵐ[measureV s.re] piActionFun ε s g f :=
  coeFn_piRepCLM ε s g f

/-- Complementary-series specialization $\pi_s := \pi_{0, s}$ of `piRep` for real parameter
$s \in \mathbb{R}$ and trivial sign character $\varepsilon = 0$, acting on
$V_s = L^2(\mathbb{R}, (1 + x^2)^s\,dx)$. -/
noncomputable abbrev piCompRep (s : ℝ) :
    ContRepresentation ℂ (GL (Fin 2) ℝ) (weightedL2V s) :=
  piRep 0 (s : ℂ)

/-- Pointwise almost-everywhere formula for the complementary-series representation `piCompRep`:
$$(\pi_s(g) f)(x) = |\det g|^{(s+1)/2} |a + x b|^{-(s+1)} f\!\left(\frac{c + x d}{a + x b}\right).$$
-/
theorem coeFn_piCompRep_apply (s : ℝ) (g : GL (Fin 2) ℝ) (f : weightedL2V s) :
    piCompRep s g f =ᵐ[measureV s] fun x : ℝ ↦
      ((|Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ) *
        ((|g 0 0 + x * g 1 0| ^ (-(s + 1)) : ℝ) : ℂ) *
        f ((g 0 1 + x * g 1 1) / (g 0 0 + x * g 1 0)) := by
  refine (coeFn_piRep_apply 0 (s : ℂ) g f).trans (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [piActionFun]

/-- Pointwise almost-everywhere action of an upper-triangular matrix $q(a, c, d) \in Q$ under
`piCompRep s`:
$$(\pi_s(q(a, c, d)) f)(x) = |a|^{-(s+1)/2} |d|^{(s+1)/2} f(a^{-1}(c + x d)).$$ -/
theorem coeFn_piCompRep_qMatrix (s : ℝ) (a d : ℝˣ) (c : ℝ) (f : weightedL2V s) :
    piCompRep s (qMatrix a d c) f =ᵐ[measureV s] fun x : ℝ ↦
      ((|(a : ℝ)| ^ (-(s + 1) / 2) : ℝ) : ℂ) *
        ((|(d : ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ) *
        f ((a : ℝ)⁻¹ * (c + x * (d : ℝ))) := by
  refine (coeFn_piCompRep_apply s (qMatrix a d c) f).trans
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have ha_pos : 0 < |(a : ℝ)| := abs_pos.mpr a.ne_zero
  have ha_pow : |(a : ℝ)| ^ ((s + 1) / 2) * |(a : ℝ)| ^ (-(s + 1)) =
      |(a : ℝ)| ^ (-(s + 1) / 2) := by rw [← Real.rpow_add ha_pos]; ring_nf
  simp only [det_qMatrix, qMatrix_apply_zero_zero, qMatrix_apply_zero_one,
    qMatrix_apply_one_zero, qMatrix_apply_one_one, mul_zero, add_zero, abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [div_eq_inv_mul (c + x * (d : ℝ)) (a : ℝ)]
  have ha_cast : (((|(a : ℝ)| ^ (-(s + 1) / 2) : ℝ) : ℂ)) =
      ((|(a : ℝ)| ^ ((s + 1) / 2) : ℝ) : ℂ) * ((|(a : ℝ)| ^ (-(s + 1)) : ℝ) : ℂ) := by
    rw [← ha_pow, Complex.ofReal_mul]
  rw [ha_cast]; push_cast; ring

/-- Pointwise almost-everywhere action of the Weyl reflection $p$ under `piCompRep s`:
$$(\pi_s(p) f)(x) = |x|^{-(s+1)} f(-1 / x).$$ -/
theorem coeFn_piCompRep_weylElement (s : ℝ) (f : weightedL2V s) :
    piCompRep s weylElement f =ᵐ[measureV s] fun x : ℝ ↦
      ((|x| ^ (-(s + 1)) : ℝ) : ℂ) * f (-1 / x) := by
  filter_upwards [coeFn_piCompRep_apply s weylElement f] with x hx
  rw [hx]
  simp only [det_weylElement, abs_one, Real.one_rpow, Complex.ofReal_one, one_mul,
    weylElement_apply_zero_zero, weylElement_apply_zero_one, weylElement_apply_one_zero,
    weylElement_apply_one_one, mul_neg, mul_one, zero_add, mul_zero, add_zero, abs_neg]
  rw [div_neg, neg_div]

private lemma lintegral_piRep_norm_sq (ε : Fin 2) (s : ℂ) (g : GL (Fin 2) ℝ)
    (f : weightedL2V s.re) :
    ∫⁻ x : ℝ, (‖piRep ε s g f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂measureV s.re =
      ∫⁻ u : ℝ, (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) *
        ENNReal.ofReal (|Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ (-s.re) *
          ((g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2) ^ s.re) := by
  have hae : (fun x : ℝ ↦ (‖piRep ε s g f x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) =ᵐ[measureV s.re]
      fun x : ℝ ↦ (‖piActionFun ε s g f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
    (coeFn_piRep_apply ε s g f).mono fun x hx ↦ by dsimp only; rw [hx]
  rw [lintegral_congr_ae hae, lintegral_measureV, lintegral_piActionFun_sq]

private lemma ennreal_ofReal_norm_sq_weightedL2V (σ : ℝ) (h : weightedL2V σ) :
    ENNReal.ofReal (‖h‖ ^ 2) = ∫⁻ x : ℝ, (‖h x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂measureV σ := by
  have h_two : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top h)),
    ← ENNReal.rpow_natCast, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable h), eLpNorm', h_two, ← ENNReal.rpow_mul]
  simp [eNorm_eq_nnNorm]

/-- The representation $\pi_s$ on $V_{\mathrm{Re}(s)}$ is unitary if and only if
$\mathrm{Re}(s) = 0$. -/
theorem isUnitary_piRep_iff (ε : Fin 2) (s : ℂ) :
    (piRep ε s).IsUnitary ↔ s.re = 0 := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  constructor
  · intro hU
    let a₄ : ℝˣ := Units.mk0 4 (by norm_num)
    let g : GL (Fin 2) ℝ := gammaMatrix a₄ 1
    let S : Set ℝ := Set.Icc (-1 / 4 : ℝ) (1 / 4)
    have hS_meas : MeasurableSet S := measurableSet_Icc
    have hS_fin : measureV s.re S ≠ ⊤ := (isCompact_Icc.measure_lt_top).ne
    let f : weightedL2V s.re := indicatorConstLp 2 hS_meas hS_fin (1 : ℂ)
    have h_sq_eq : ∫⁻ x : ℝ, (‖piRep ε s g f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂measureV s.re =
        ∫⁻ u : ℝ, (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂measureV s.re := by
      rw [← ennreal_ofReal_norm_sq_weightedL2V, ← ennreal_ofReal_norm_sq_weightedL2V, hU g f]
    rw [lintegral_piRep_norm_sq, lintegral_measureV] at h_sq_eq
    have hf_ae : ∀ᵐ u : ℝ, (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) = S.indicator 1 u := by
      have hc : (f : ℝ → ℂ) =ᵐ[volume] S.indicator fun _ ↦ (1 : ℂ) :=
        (ae_eq_measureV_iff s.re).mp indicatorConstLp_coeFn
      filter_upwards [hc] with u hu; rw [hu]; by_cases huS : u ∈ S <;> simp [huS]
    have h_ind (w : ℝ → ℝ) : (∫⁻ u : ℝ, (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) * ENNReal.ofReal (w u)) =
        ∫⁻ u in S, ENNReal.ofReal (w u) := by
      have hc : (fun u : ℝ ↦ (‖f u‖₊ : ℝ≥0∞) ^ (2 : ℝ) * ENNReal.ofReal (w u)) =ᵐ[volume]
          S.indicator fun u : ℝ ↦ ENNReal.ofReal (w u) := by
        filter_upwards [hf_ae] with u hu; rw [hu]; by_cases huS : u ∈ S <;> simp [huS]
      rw [lintegral_congr_ae hc, lintegral_indicator hS_meas]
    rw [h_ind, h_ind] at h_sq_eq
    have hL_eq : (∫⁻ u in S, ENNReal.ofReal (|Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ)| ^ (-s.re) *
          ((g 1 1 - u * g 1 0) ^ 2 + (u * g 0 0 - g 0 1) ^ 2) ^ s.re)) =
        ∫⁻ u in S, ENNReal.ofReal (((1 + 16 * u ^ 2) / 4) ^ s.re) := by
      refine setLIntegral_congr_fun hS_meas fun u _ ↦ congr_arg ENNReal.ofReal ?_
      simp only [g, a₄, det_gammaMatrix, Units.val_mk0, Units.val_one, mul_one,
        gammaMatrix_apply_one_one, gammaMatrix_apply_one_zero, gammaMatrix_apply_zero_zero,
        gammaMatrix_apply_zero_one, mul_zero, sub_zero]
      rw [show |(4 : ℝ)| = 4 by norm_num, show 1 ^ 2 + (u * 4) ^ 2 = 1 + 16 * u ^ 2 by ring,
        Real.rpow_neg (by norm_num), ← inv_mul_eq_div,
        Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by norm_num)]
    rw [hL_eq] at h_sq_eq
    have hvolS : volume S = ENNReal.ofReal (1 / 2) := by simp only [S, Real.volume_Icc]; norm_num
    have hvol_pos : volume S ≠ 0 := by simp [hvolS]
    have hvol_top : volume S ≠ ⊤ := by simp [hvolS]
    rcases lt_trichotomy s.re 0 with hσ_neg | hσ_zero | hσ_pos
    · exfalso
      have hle_R : ∫⁻ u in S, ENNReal.ofReal ((1 + u ^ 2) ^ s.re) ≤
          volume S * ENNReal.ofReal 1 := by
        rw [mul_comm, ← setLIntegral_const]
        refine setLIntegral_mono' hS_meas fun u _ ↦ ENNReal.ofReal_le_ofReal ?_
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg u]) hσ_neg.le
      have hge_L : volume S * ENNReal.ofReal ((1 / 2 : ℝ) ^ s.re) ≤
          ∫⁻ u in S, ENNReal.ofReal (((1 + 16 * u ^ 2) / 4) ^ s.re) := by
        rw [mul_comm, ← setLIntegral_const]
        refine setLIntegral_mono' hS_meas fun u ⟨hu1, hu2⟩ ↦ ENNReal.ofReal_le_ofReal ?_
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hσ_neg.le
      have hstrict : volume S * ENNReal.ofReal 1 <
          volume S * ENNReal.ofReal ((1 / 2 : ℝ) ^ s.re) := by
        refine ENNReal.mul_lt_mul_right hvol_pos hvol_top
          ((ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by norm_num) s.re)).mpr ?_)
        simpa using Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (y := 0) (z := s.re)
          (by norm_num) (by norm_num) hσ_neg
      exact lt_irrefl _ (hle_R.trans_lt (hstrict.trans_le (hge_L.trans_eq h_sq_eq)))
    · exact hσ_zero
    · exfalso
      have hle_L : ∫⁻ u in S, ENNReal.ofReal (((1 + 16 * u ^ 2) / 4) ^ s.re) ≤
          volume S * ENNReal.ofReal ((1 / 2 : ℝ) ^ s.re) := by
        rw [mul_comm, ← setLIntegral_const]
        refine setLIntegral_mono' hS_meas fun u ⟨hu1, hu2⟩ ↦ ENNReal.ofReal_le_ofReal ?_
        exact Real.rpow_le_rpow (by positivity) (by nlinarith) hσ_pos.le
      have hge_R : volume S * ENNReal.ofReal 1 ≤
          ∫⁻ u in S, ENNReal.ofReal ((1 + u ^ 2) ^ s.re) := by
        rw [mul_comm, ← setLIntegral_const]
        refine setLIntegral_mono' hS_meas fun u _ ↦ ENNReal.ofReal_le_ofReal ?_
        simpa using Real.rpow_le_rpow zero_le_one (by nlinarith [sq_nonneg u]) hσ_pos.le
      have hstrict : volume S * ENNReal.ofReal ((1 / 2 : ℝ) ^ s.re) <
          volume S * ENNReal.ofReal 1 := by
        refine ENNReal.mul_lt_mul_right hvol_pos hvol_top
          ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_)
        simpa using Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (y := s.re) (z := 0)
          (by norm_num) (by norm_num) hσ_pos
      exact lt_irrefl _ ((h_sq_eq ▸ hle_L).trans_lt (hstrict.trans_le hge_R))
  · intro hs g f
    have h_two : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable _),
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable _),
      eLpNorm', eLpNorm', h_two]
    simp only [eNorm_eq_nnNorm]
    rw [lintegral_piRep_norm_sq, lintegral_measureV]
    congr 1
    exact lintegral_congr fun u ↦ by simp [hs]

end Papers.arxiv_1901_06004

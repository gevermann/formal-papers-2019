module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iordanis Kerenidis, Anupam Prakash, Dániel
   Szilágyi, "Quantum algorithms for Second-Order Cone Programming and Support Vector Machines",
   arXiv:1908.06720, https://arxiv.org/abs/1908.06720, DOI:
   https://doi.org/10.22331/q-2021-04-08-427. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Jordan.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Block Lorentz Euclidean Jordan Algebra

Formalization of the Euclidean Jordan algebra of a single second-order (Lorentz) cone
`LorentzSpace k := EuclideanSpace ℝ (Fin (k + 1))` (representing `ℝ^{k+1}` for `k : ℕ`, covering
all dimensions `n = k + 1 ≥ 1`) from Section 2.1–2.2 of Kerenidis, Prakash, and Szilágyi,
*Quantum algorithms for Second-Order Cone Programming and Support Vector Machines*
(`arXiv:1908.06720`, `main.tex:162-296`).

## Main definitions

* `LorentzSpace k`: Euclidean space `ℝ^{k+1}` carrying the spin-factor Jordan product.
* `matOpNorm`: Euclidean operator 2-norm `‖A‖₂` of a real matrix.
* `lorentzCone k`, `lorentzConeInterior k`: the Lorentz cone `ℒ^{k+1}` and its interior.
* `jordanMul`, `jordanUnit`, `arwMatrix`: Jordan product `x ∘ y`, identity `e`, arrowhead matrix
  `Arw(x)`.
* `jordanEig1`, `jordanEig2`, `jordanFrame1`, `jordanFrame2`: spectral decomposition and Jordan
  frame.
* `jordanPow`, `jordanInv`, `jordanSqrt`: real powers `x^p`, inverse `x⁻¹`, square root `x^{1/2}`.
* `frobNorm`, `specNorm`: Jordan-algebraic Frobenius and spectral norms.
* `quadRep`, `sqrtQuadRep`: quadratic representation `Q_x` and scaling operator `T_x = Q_{x^{1/2}}`.

## Main results

* `proposition_jordanFrame`: Proposition 1 (`main.tex:221-228`), properties of Jordan frames for
  `k ≥ 1` (`n ≥ 2`), with `counterexample_jordanFrame_dim_one` for `n = 1`.
* `proposition_lorentzCone_iff`, `proposition_lorentzCone_interior_iff`: Proposition 2
  (`main.tex:230-236`), eigenvalue characterizations of `ℒ^n` and `int ℒ^n`.
* `quadRep_eq_block`: block matrix formula for `Q_x` (`main.tex:248-254`, `qrep`).
* `decomp_along_frame`: orthogonal decomposition of any vector along a Jordan frame.
* `toEuclideanLin_ofLp`: coordinate formula for `Matrix.toEuclideanLin` used across all
  submodules.
-/

public section

namespace Papers.arxiv_1908_06720

open scoped RealInnerProductSpace

/-- Single-block Euclidean space `ℝ^{k+1}` carrying the Lorentz cone `ℒ^{k+1}` and its
Euclidean Jordan algebra structure. -/
public abbrev LorentzSpace (k : ℕ) := EuclideanSpace ℝ (Fin (k + 1))

/-- Coordinate formula for `Matrix.toEuclideanLin A x`. -/
theorem toEuclideanLin_ofLp {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (Matrix.toEuclideanLin A x).ofLp i = A.mulVec x.ofLp i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Identity formula `Matrix.toEuclideanLin 1 x = x`. -/
theorem toEuclideanLin_one {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin (1 : Matrix n n ℝ) x = x := by
  ext i
  simp

/-- Composition formula `Matrix.toEuclideanLin (A * B) x = A (B x)`. -/
theorem toEuclideanLin_mul {m n l : Type*} [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] (A : Matrix m n ℝ) (B : Matrix n l ℝ)
    (x : EuclideanSpace ℝ l) :
    Matrix.toEuclideanLin (A * B) x =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  simp [toEuclideanLin_ofLp, Matrix.mulVec_mulVec]

/-- The Euclidean operator 2-norm `‖A‖₂` of a real matrix `A`, defined via `Matrix.toEuclideanLin`
so it is independent of scoped matrix norm instances. -/
noncomputable def matOpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

theorem matOpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ matOpNorm A := by
  unfold matOpNorm
  exact norm_nonneg _

theorem matOpNorm_eq_l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    matOpNorm A = @norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := n) (𝕜 := ℝ)
  simpa [matOpNorm] using (Matrix.l2_opNorm_def A).symm

theorem norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin A x‖ ≤ matOpNorm A * ‖x‖ := by
  unfold matOpNorm
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap x

theorem matOpNorm_le_of_forall {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ n, ‖Matrix.toEuclideanLin A x‖ ≤ C * ‖x‖) :
    matOpNorm A ≤ C := by
  unfold matOpNorm
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

theorem matOpNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    matOpNorm A.transpose = matOpNorm A := by
  rw [matOpNorm_eq_l2OpNorm, matOpNorm_eq_l2OpNorm]
  let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := m) (𝕜 := ℝ)
  let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := n) (𝕜 := ℝ)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.l2_opNorm_conjTranspose (A := A))

theorem matOpNorm_mul_le {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] (A : Matrix m n ℝ) (B : Matrix n l ℝ) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B := by
  apply matOpNorm_le_of_forall (mul_nonneg (matOpNorm_nonneg A) (matOpNorm_nonneg B))
  intro x
  rw [toEuclideanLin_mul, mul_assoc]
  exact (norm_toEuclideanLin_le A _).trans
    (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B x) (matOpNorm_nonneg A))

/-- Head coordinate `x₀` of a Lorentz-space vector `x = (x₀; x̃)`. -/
def head {k : ℕ} (x : LorentzSpace k) : ℝ := x.ofLp 0

/-- Tail vector `x̃ ∈ ℝ^k` of a Lorentz-space vector `x = (x₀; x̃)`. -/
def tail {k : ℕ} (x : LorentzSpace k) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i ↦ x.ofLp i.succ)

/-- Constructor `x = (x₀; x̃)` from head coordinate and tail vector. -/
def ofHeadTail {k : ℕ} (x₀ : ℝ) (xt : EuclideanSpace ℝ (Fin k)) : LorentzSpace k :=
  WithLp.toLp 2 (Fin.cons x₀ xt.ofLp)

@[simp] theorem head_ofHeadTail {k : ℕ} (x₀ : ℝ) (xt : EuclideanSpace ℝ (Fin k)) :
    head (ofHeadTail x₀ xt) = x₀ := by
  simp [head, ofHeadTail]

@[simp] theorem tail_ofHeadTail {k : ℕ} (x₀ : ℝ) (xt : EuclideanSpace ℝ (Fin k)) :
    tail (ofHeadTail x₀ xt) = xt := by
  ext i
  simp [tail, ofHeadTail]

@[simp] theorem ofHeadTail_head_tail {k : ℕ} (x : LorentzSpace k) :
    ofHeadTail (head x) (tail x) = x := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [ofHeadTail, head, tail]

theorem lorentzSpace_ext_head_tail {k : ℕ} {x y : LorentzSpace k}
    (h0 : head x = head y) (ht : tail x = tail y) : x = y := by
  rw [← ofHeadTail_head_tail x, ← ofHeadTail_head_tail y, h0, ht]

@[simp] theorem head_zero {k : ℕ} : head (0 : LorentzSpace k) = 0 := by
  simp [head]

@[simp] theorem tail_zero {k : ℕ} : tail (0 : LorentzSpace k) = 0 := by
  ext i; simp [tail]

@[simp] theorem head_add {k : ℕ} (x y : LorentzSpace k) :
    head (x + y) = head x + head y := by
  simp [head]

@[simp] theorem tail_add {k : ℕ} (x y : LorentzSpace k) :
    tail (x + y) = tail x + tail y := by
  ext i; simp [tail]

@[simp] theorem head_sub {k : ℕ} (x y : LorentzSpace k) :
    head (x - y) = head x - head y := by
  simp [head]

@[simp] theorem tail_sub {k : ℕ} (x y : LorentzSpace k) :
    tail (x - y) = tail x - tail y := by
  ext i; simp [tail]

@[simp] theorem head_neg {k : ℕ} (x : LorentzSpace k) :
    head (-x) = -head x := by
  simp [head]

@[simp] theorem tail_neg {k : ℕ} (x : LorentzSpace k) :
    tail (-x) = -tail x := by
  ext i; simp [tail]

@[simp] theorem head_smul {k : ℕ} (c : ℝ) (x : LorentzSpace k) :
    head (c • x) = c * head x := by
  simp [head]

@[simp] theorem tail_smul {k : ℕ} (c : ℝ) (x : LorentzSpace k) :
    tail (c • x) = c • tail x := by
  ext i; simp [tail]

theorem ofHeadTail_add {k : ℕ} (a b : ℝ) (u v : EuclideanSpace ℝ (Fin k)) :
    ofHeadTail a u + ofHeadTail b v = ofHeadTail (a + b) (u + v) :=
  lorentzSpace_ext_head_tail (by simp) (by simp)

theorem ofHeadTail_sub {k : ℕ} (a b : ℝ) (u v : EuclideanSpace ℝ (Fin k)) :
    ofHeadTail a u - ofHeadTail b v = ofHeadTail (a - b) (u - v) :=
  lorentzSpace_ext_head_tail (by simp) (by simp)

theorem ofHeadTail_smul {k : ℕ} (c a : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    c • ofHeadTail a u = ofHeadTail (c * a) (c • u) :=
  lorentzSpace_ext_head_tail (by simp) (by simp)

theorem inner_eq_head_add_tail {k : ℕ} (x y : LorentzSpace k) :
    ⟪x, y⟫ = head x * head y + ⟪tail x, tail y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_succ, head, tail]
  ring

theorem norm_sq_eq_head_sq_add_tail_sq {k : ℕ} (x : LorentzSpace k) :
    ‖x‖ ^ 2 = head x ^ 2 + ‖tail x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_head_add_tail, real_inner_self_eq_norm_sq]
  ring

theorem norm_ofHeadTail_sq {k : ℕ} (x₀ : ℝ) (xt : EuclideanSpace ℝ (Fin k)) :
    ‖ofHeadTail x₀ xt‖ ^ 2 = x₀ ^ 2 + ‖xt‖ ^ 2 := by
  rw [norm_sq_eq_head_sq_add_tail_sq, head_ofHeadTail, tail_ofHeadTail]

theorem continuous_head {k : ℕ} : Continuous (@head k) := by
  change Continuous (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x.ofLp 0)
  exact PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) 0

theorem continuous_tail {k : ℕ} : Continuous (@tail k) := by
  have h : Continuous (fun x : LorentzSpace k ↦ fun i : Fin k ↦ x.ofLp i.succ) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) i.succ
  exact (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp h

/-- The second-order (Lorentz) cone `ℒ^{k+1} = { (x₀; x̃) ∈ ℝ^{k+1} | ‖x̃‖ ≤ x₀ }`. -/
def lorentzCone (k : ℕ) : Set (LorentzSpace k) :=
  {x | ‖tail x‖ ≤ head x}

/-- The open interior `{ (x₀; x̃) ∈ ℝ^{k+1} | ‖x̃‖ < x₀ }` of the Lorentz cone. -/
def lorentzConeInterior (k : ℕ) : Set (LorentzSpace k) :=
  {x | ‖tail x‖ < head x}

theorem mem_lorentzCone_iff {k : ℕ} {x : LorentzSpace k} :
    x ∈ lorentzCone k ↔ ‖tail x‖ ≤ head x := Iff.rfl

theorem mem_lorentzConeInterior_iff {k : ℕ} {x : LorentzSpace k} :
    x ∈ lorentzConeInterior k ↔ ‖tail x‖ < head x := Iff.rfl

theorem mem_lorentzCone_of_mem_interior {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) : x ∈ lorentzCone k :=
  le_of_lt (mem_lorentzConeInterior_iff.mp hx)

theorem interior_lorentzCone (k : ℕ) : interior (lorentzCone k) = lorentzConeInterior k := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_interior] at hx
    rcases hx with ⟨U, hUsub, hUopen, hxU⟩
    rw [Metric.isOpen_iff] at hUopen
    rcases hUopen x hxU with ⟨ε, hε, hball⟩
    let y : LorentzSpace k := ofHeadTail (head x - ε / 2) (tail x)
    have hdist : dist y x < ε := by
      rw [dist_eq_norm]
      have hsub : y - x = ofHeadTail (-(ε / 2)) 0 := by
        apply lorentzSpace_ext_head_tail <;> simp [y]
      rw [hsub]
      have hsq : ‖ofHeadTail (-(ε / 2)) (0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = (ε / 2) ^ 2 := by
        rw [norm_ofHeadTail_sq]; simp
      have hnn : 0 ≤ ‖ofHeadTail (-(ε / 2)) (0 : EuclideanSpace ℝ (Fin k))‖ := norm_nonneg _
      nlinarith
    have hy : y ∈ lorentzCone k := hUsub (hball hdist)
    rw [mem_lorentzCone_iff] at hy
    simp only [y, head_ofHeadTail, tail_ofHeadTail] at hy
    rw [mem_lorentzConeInterior_iff]
    linarith
  · apply interior_maximal
    · intro x hx
      exact mem_lorentzCone_of_mem_interior hx
    · exact isOpen_lt continuous_tail.norm continuous_head

/-- The Jordan identity element `e = (1; 0^k)` in `ℝ^{k+1}`. -/
def jordanUnit (k : ℕ) : LorentzSpace k := ofHeadTail 1 0

@[simp] theorem head_jordanUnit (k : ℕ) : head (jordanUnit k) = 1 := by
  simp [jordanUnit]

@[simp] theorem tail_jordanUnit (k : ℕ) : tail (jordanUnit k) = 0 := by
  simp [jordanUnit]

theorem jordanUnit_mem_interior (k : ℕ) : jordanUnit k ∈ lorentzConeInterior k := by
  simp [mem_lorentzConeInterior_iff]

/-- The Euclidean Jordan product `x ∘ y = (xᵀ y; x₀ ỹ + y₀ x̃)` on `ℝ^{k+1}`. -/
noncomputable def jordanMul {k : ℕ} (x y : LorentzSpace k) : LorentzSpace k :=
  ofHeadTail ⟪x, y⟫ (head x • tail y + head y • tail x)

@[simp] theorem head_jordanMul {k : ℕ} (x y : LorentzSpace k) :
    head (jordanMul x y) = ⟪x, y⟫ := by
  simp [jordanMul]

@[simp] theorem tail_jordanMul {k : ℕ} (x y : LorentzSpace k) :
    tail (jordanMul x y) = head x • tail y + head y • tail x := by
  simp [jordanMul]

theorem jordanMul_comm {k : ℕ} (x y : LorentzSpace k) : jordanMul x y = jordanMul y x := by
  apply lorentzSpace_ext_head_tail
  · simp [real_inner_comm]
  · simp [add_comm]

theorem jordanMul_unit_left {k : ℕ} (x : LorentzSpace k) : jordanMul (jordanUnit k) x = x := by
  apply lorentzSpace_ext_head_tail
  · simp [inner_eq_head_add_tail]
  · simp

theorem jordanMul_unit_right {k : ℕ} (x : LorentzSpace k) : jordanMul x (jordanUnit k) = x := by
  rw [jordanMul_comm, jordanMul_unit_left]

theorem jordanMul_add_right {k : ℕ} (x y z : LorentzSpace k) :
    jordanMul x (y + z) = jordanMul x y + jordanMul x z := by
  apply lorentzSpace_ext_head_tail
  · simp [inner_add_right]
  · simp [smul_add, add_smul]; abel

theorem jordanMul_add_left {k : ℕ} (x y z : LorentzSpace k) :
    jordanMul (x + y) z = jordanMul x z + jordanMul y z := by
  rw [jordanMul_comm, jordanMul_add_right, jordanMul_comm z x, jordanMul_comm z y]

theorem jordanMul_smul_left {k : ℕ} (c : ℝ) (x y : LorentzSpace k) :
    jordanMul (c • x) y = c • jordanMul x y := by
  apply lorentzSpace_ext_head_tail
  · simp [real_inner_smul_left]
  · simp [smul_add, smul_smul, mul_comm]

theorem jordanMul_smul_right {k : ℕ} (c : ℝ) (x y : LorentzSpace k) :
    jordanMul x (c • y) = c • jordanMul x y := by
  rw [jordanMul_comm, jordanMul_smul_left, jordanMul_comm]

theorem jordanMul_sub_right {k : ℕ} (x y z : LorentzSpace k) :
    jordanMul x (y - z) = jordanMul x y - jordanMul x z := by
  rw [sub_eq_add_neg, jordanMul_add_right, ← neg_one_smul ℝ z, jordanMul_smul_right,
    neg_one_smul, sub_eq_add_neg]

theorem jordanMul_sub_left {k : ℕ} (x y z : LorentzSpace k) :
    jordanMul (x - y) z = jordanMul x z - jordanMul y z := by
  rw [jordanMul_comm, jordanMul_sub_right, jordanMul_comm z x, jordanMul_comm z y]

/-- The Jordan identity `(x ∘ y) ∘ (x ∘ x) = x ∘ (y ∘ (x ∘ x))` for the spin-factor product. -/
theorem jordanMul_jordan_identity {k : ℕ} (x y : LorentzSpace k) :
    jordanMul (jordanMul x y) (jordanMul x x) =
      jordanMul x (jordanMul y (jordanMul x x)) := by
  apply lorentzSpace_ext_head_tail
  · simp only [head_jordanMul, inner_eq_head_add_tail, tail_jordanMul,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (tail y) (tail x)]
    ring
  · simp only [tail_jordanMul, head_jordanMul, inner_eq_head_add_tail,
      inner_add_right, real_inner_smul_right, smul_add, add_smul, smul_smul,
      real_inner_comm (tail y) (tail x)]
    module

/-- Wrapper structure witnessing Mathlib's `IsCommJordan` class for `LorentzSpace k`. -/
@[ext] structure SpinFactor (k : ℕ) where
  /-- Underlying Euclidean vector in `ℝ^{k+1}`. -/
  val : LorentzSpace k

noncomputable instance instCommMagmaSpinFactor (k : ℕ) : CommMagma (SpinFactor k) where
  mul a b := ⟨jordanMul a.val b.val⟩
  mul_comm a b := SpinFactor.ext (jordanMul_comm a.val b.val)

instance instIsCommJordanSpinFactor (k : ℕ) : IsCommJordan (SpinFactor k) where
  lmul_comm_rmul_rmul a b := SpinFactor.ext (jordanMul_jordan_identity a.val b.val)

/-- Arrowhead matrix representation `Arw(x) = [x₀, x̃ᵀ; x̃, x₀ I_k]` (`main.tex:202-205`). -/
def arwMatrix {k : ℕ} (x : LorentzSpace k) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (head x) (fun j' ↦ (tail x).ofLp j') j)
      (fun i' ↦ Fin.cases ((tail x).ofLp i') (fun j' ↦ if i' = j' then head x else 0) j)
      i

@[simp] theorem arwMatrix_apply_zero_zero {k : ℕ} (x : LorentzSpace k) :
    arwMatrix x 0 0 = head x := by
  simp [arwMatrix]

@[simp] theorem arwMatrix_apply_zero_succ {k : ℕ} (x : LorentzSpace k) (j : Fin k) :
    arwMatrix x 0 j.succ = (tail x).ofLp j := by
  simp [arwMatrix]

@[simp] theorem arwMatrix_apply_succ_zero {k : ℕ} (x : LorentzSpace k) (i : Fin k) :
    arwMatrix x i.succ 0 = (tail x).ofLp i := by
  simp [arwMatrix]

@[simp] theorem arwMatrix_apply_succ_succ {k : ℕ} (x : LorentzSpace k) (i j : Fin k) :
    arwMatrix x i.succ j.succ = if i = j then head x else 0 := by
  simp [arwMatrix]

theorem arwMatrix_isSymm {k : ℕ} (x : LorentzSpace k) : (arwMatrix x).IsSymm := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> simp [arwMatrix, eq_comm]

theorem arwMatrix_isHermitian {k : ℕ} (x : LorentzSpace k) : (arwMatrix x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (arwMatrix_isSymm x).eq

theorem arwMatrix_toEuclideanLin {k : ℕ} (x y : LorentzSpace k) :
    Matrix.toEuclideanLin (arwMatrix x) y = jordanMul x y := by
  apply lorentzSpace_ext_head_tail
  · rw [head, toEuclideanLin_ofLp, head_jordanMul, inner_eq_head_add_tail,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, arwMatrix, Matrix.of_apply,
      Fin.cases_zero, Fin.cases_succ, star_trivial, head, tail]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · rw [tail_jordanMul]
    ext i
    rw [tail, WithLp.ofLp_toLp, toEuclideanLin_ofLp]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, arwMatrix, Matrix.of_apply,
      Fin.cases_zero, Fin.cases_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, head, tail]
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi

theorem arwMatrix_mul_unit {k : ℕ} (x y : LorentzSpace k) :
    Matrix.toEuclideanLin (arwMatrix x * arwMatrix y) (jordanUnit k) = jordanMul x y := by
  rw [toEuclideanLin_mul, arwMatrix_toEuclideanLin y, jordanMul_unit_right,
    arwMatrix_toEuclideanLin]

theorem arwMatrix_unit (k : ℕ) : arwMatrix (jordanUnit k) = 1 := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp [arwMatrix]
  · intro j'; simp [arwMatrix, Ne.symm (Fin.succ_ne_zero j')]
  · intro i'; simp [arwMatrix, Fin.succ_ne_zero i']
  · intro i' j'; simp [arwMatrix, Matrix.one_apply, Fin.succ_inj]

theorem arwMatrix_add {k : ℕ} (x y : LorentzSpace k) :
    arwMatrix (x + y) = arwMatrix x + arwMatrix y := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp [arwMatrix]
  · intro j'; simp [arwMatrix]
  · intro i'; simp [arwMatrix]
  · intro i' j'; simp only [arwMatrix, Matrix.add_apply, Matrix.of_apply, Fin.cases_succ,
      head_add]; split_ifs <;> ring

theorem arwMatrix_smul {k : ℕ} (c : ℝ) (x : LorentzSpace k) :
    arwMatrix (c • x) = c • arwMatrix x := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp [arwMatrix]
  · intro j'; simp [arwMatrix]
  · intro i'; simp [arwMatrix]
  · intro i' j'; simp only [arwMatrix, Matrix.smul_apply, Matrix.of_apply, Fin.cases_succ,
      head_smul, smul_eq_mul]; split_ifs <;> ring

/-- Larger Jordan eigenvalue `λ₁(x) = x₀ + ‖x̃‖` (`main.tex:211`). -/
noncomputable def jordanEig1 {k : ℕ} (x : LorentzSpace k) : ℝ := head x + ‖tail x‖

/-- Smaller Jordan eigenvalue `λ₂(x) = x₀ - ‖x̃‖` (`main.tex:215`). -/
noncomputable def jordanEig2 {k : ℕ} (x : LorentzSpace k) : ℝ := head x - ‖tail x‖

/-- Lorentz quadratic form `q(x) = x₀² - ‖x̃‖² = λ₁(x) λ₂(x)`. -/
noncomputable def lorentzForm {k : ℕ} (x : LorentzSpace k) : ℝ := head x ^ 2 - ‖tail x‖ ^ 2

theorem jordanEig1_eq_head_add_norm_tail {k : ℕ} (x : LorentzSpace k) :
    jordanEig1 x = head x + ‖tail x‖ := by
  unfold jordanEig1; rfl

theorem jordanEig2_eq_head_sub_norm_tail {k : ℕ} (x : LorentzSpace k) :
    jordanEig2 x = head x - ‖tail x‖ := by
  unfold jordanEig2; rfl

theorem lorentzForm_eq_head_sq_sub_tail_sq {k : ℕ} (x : LorentzSpace k) :
    lorentzForm x = head x ^ 2 - ‖tail x‖ ^ 2 := by
  unfold lorentzForm; rfl

theorem jordanEig2_le_jordanEig1 {k : ℕ} (x : LorentzSpace k) :
    jordanEig2 x ≤ jordanEig1 x := by
  simp only [jordanEig1, jordanEig2]
  linarith [norm_nonneg (tail x)]

theorem jordanEig1_add_jordanEig2 {k : ℕ} (x : LorentzSpace k) :
    jordanEig1 x + jordanEig2 x = 2 * head x := by
  simp [jordanEig1, jordanEig2]; ring

theorem jordanEig1_sub_jordanEig2 {k : ℕ} (x : LorentzSpace k) :
    jordanEig1 x - jordanEig2 x = 2 * ‖tail x‖ := by
  simp [jordanEig1, jordanEig2]; ring

theorem lorentzForm_eq_mul_eigs {k : ℕ} (x : LorentzSpace k) :
    lorentzForm x = jordanEig1 x * jordanEig2 x := by
  simp [lorentzForm, jordanEig1, jordanEig2]; ring

theorem lorentzForm_pos_of_mem_interior {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) : 0 < lorentzForm x := by
  rw [lorentzForm_eq_mul_eigs]
  have h1 : 0 < jordanEig1 x := by
    simp only [jordanEig1]; linarith [mem_lorentzConeInterior_iff.mp hx, norm_nonneg (tail x)]
  have h2 : 0 < jordanEig2 x := by
    simp only [jordanEig2]; linarith [mem_lorentzConeInterior_iff.mp hx]
  exact mul_pos h1 h2

/-- Proposition 2(1) (`main.tex:233`): `x ∈ ℒ^{k+1} ↔ λ₁(x) ≥ 0 ∧ λ₂(x) ≥ 0`. -/
theorem proposition_lorentzCone_iff {k : ℕ} (x : LorentzSpace k) :
    x ∈ lorentzCone k ↔ 0 ≤ jordanEig1 x ∧ 0 ≤ jordanEig2 x := by
  simp only [mem_lorentzCone_iff, jordanEig1, jordanEig2]
  constructor
  · intro h
    exact ⟨by linarith [norm_nonneg (tail x)], by linarith⟩
  · intro ⟨_, h2⟩
    linarith

/-- Proposition 2(2) (`main.tex:234`): `x ∈ int ℒ^{k+1} ↔ λ₁(x) > 0 ∧ λ₂(x) > 0`. -/
theorem proposition_lorentzCone_interior_iff {k : ℕ} (x : LorentzSpace k) :
    x ∈ interior (lorentzCone k) ↔ 0 < jordanEig1 x ∧ 0 < jordanEig2 x := by
  rw [interior_lorentzCone, mem_lorentzConeInterior_iff]
  simp only [jordanEig1, jordanEig2]
  constructor
  · intro h
    exact ⟨by linarith [norm_nonneg (tail x)], by linarith⟩
  · intro ⟨_, h2⟩
    linarith

/-- Default unit vector in `ℝ^k` (first coordinate basis vector when `k ≥ 1`, zero when `k = 0`). -/
private def defaultUnitVec (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ if i.val = 0 then (1 : ℝ) else 0)

private theorem norm_defaultUnitVec {k : ℕ} (hk : 0 < k) : ‖defaultUnitVec k‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin k, ‖(defaultUnitVec k).ofLp i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp [defaultUnitVec]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      simp [defaultUnitVec, hj0]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hsum, Real.sqrt_one]

/-- Canonical unit direction of `tail x` (falling back to `defaultUnitVec k` when `tail x = 0`). -/
noncomputable def unitDir {k : ℕ} (x : LorentzSpace k) : EuclideanSpace ℝ (Fin k) :=
  if tail x = 0 then defaultUnitVec k else ‖tail x‖⁻¹ • tail x

theorem norm_unitDir {k : ℕ} (hk : 0 < k) (x : LorentzSpace k) : ‖unitDir x‖ = 1 := by
  unfold unitDir
  split_ifs with h
  · exact norm_defaultUnitVec hk
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem norm_tail_smul_unitDir {k : ℕ} (x : LorentzSpace k) :
    ‖tail x‖ • unitDir x = tail x := by
  unfold unitDir
  split_ifs with h
  · simp [h]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

theorem unitDir_of_tail_ne_zero {k : ℕ} {x : LorentzSpace k} (h : tail x ≠ 0) :
    unitDir x = ‖tail x‖⁻¹ • tail x := by
  unfold unitDir; simp [h]

/-- First Jordan frame idempotent `c₁(x) = (1/2; (1/2) u)` (`main.tex:211-214`). -/
noncomputable def jordanFrame1 {k : ℕ} (x : LorentzSpace k) : LorentzSpace k :=
  ofHeadTail (1 / 2) ((1 / 2 : ℝ) • unitDir x)

/-- Second Jordan frame idempotent `c₂(x) = (1/2; -(1/2) u)` (`main.tex:215-218`). -/
noncomputable def jordanFrame2 {k : ℕ} (x : LorentzSpace k) : LorentzSpace k :=
  ofHeadTail (1 / 2) ((-(1 / 2 : ℝ)) • unitDir x)

@[simp] theorem head_jordanFrame1 {k : ℕ} (x : LorentzSpace k) :
    head (jordanFrame1 x) = 1 / 2 := by
  simp [jordanFrame1]

@[simp] theorem tail_jordanFrame1 {k : ℕ} (x : LorentzSpace k) :
    tail (jordanFrame1 x) = (1 / 2 : ℝ) • unitDir x := by
  simp [jordanFrame1]

@[simp] theorem head_jordanFrame2 {k : ℕ} (x : LorentzSpace k) :
    head (jordanFrame2 x) = 1 / 2 := by
  simp [jordanFrame2]

@[simp] theorem tail_jordanFrame2 {k : ℕ} (x : LorentzSpace k) :
    tail (jordanFrame2 x) = (-(1 / 2 : ℝ)) • unitDir x := by
  simp [jordanFrame2]

theorem jordanFrame_add {k : ℕ} (x : LorentzSpace k) :
    jordanFrame1 x + jordanFrame2 x = jordanUnit k := by
  apply lorentzSpace_ext_head_tail
  · simp [jordanFrame1, jordanFrame2]; norm_num
  · simp [jordanFrame1, jordanFrame2]

theorem spectral_decomp {k : ℕ} (x : LorentzSpace k) :
    x = jordanEig1 x • jordanFrame1 x + jordanEig2 x • jordanFrame2 x := by
  apply lorentzSpace_ext_head_tail
  · simp only [head_add, head_smul, jordanFrame1, jordanFrame2, head_ofHeadTail,
      jordanEig1, jordanEig2]
    ring
  · simp only [tail_add, tail_smul, jordanFrame1, jordanFrame2, tail_ofHeadTail,
      smul_smul, ← add_smul, jordanEig1, jordanEig2]
    have hcoeff : (head x + ‖tail x‖) * (1 / 2) + (head x - ‖tail x‖) * -(1 / 2) = ‖tail x‖ := by
      ring
    rw [hcoeff, norm_tail_smul_unitDir]

/-- Proposition 1 (`main.tex:221-228`): Properties of Jordan frames for `n = k + 1 ≥ 2` (`k > 0`).
In dimension `n = 1` (`k = 0`), `ℝ^0` has no vector of norm `1/2`; see
`counterexample_jordanFrame_dim_one`. -/
theorem proposition_jordanFrame {k : ℕ} (hk : 0 < k) (x : LorentzSpace k) :
    jordanMul (jordanFrame1 x) (jordanFrame2 x) = 0 ∧
    jordanMul (jordanFrame1 x) (jordanFrame1 x) = jordanFrame1 x ∧
    jordanMul (jordanFrame2 x) (jordanFrame2 x) = jordanFrame2 x ∧
    head (jordanFrame1 x) = 1 / 2 ∧
    head (jordanFrame2 x) = 1 / 2 ∧
    tail (jordanFrame2 x) = -tail (jordanFrame1 x) ∧
    ‖tail (jordanFrame1 x)‖ = 1 / 2 := by
  have hu : ‖unitDir x‖ = 1 := norm_unitDir hk x
  have hu2 : ⟪unitDir x, unitDir x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  refine ⟨?_, ?_, ?_, by simp [jordanFrame1], by simp [jordanFrame2], ?_, ?_⟩
  · apply lorentzSpace_ext_head_tail
    · simp only [head_jordanMul, inner_eq_head_add_tail, jordanFrame1, jordanFrame2,
        head_ofHeadTail, tail_ofHeadTail, real_inner_smul_left, real_inner_smul_right, hu2,
        head_zero]
      ring
    · simp [jordanFrame1, jordanFrame2, smul_smul]
  · apply lorentzSpace_ext_head_tail
    · simp only [head_jordanMul, inner_eq_head_add_tail, jordanFrame1, head_ofHeadTail,
        tail_ofHeadTail, real_inner_smul_left, real_inner_smul_right, hu2]
      ring
    · simp only [tail_jordanMul, jordanFrame1, head_ofHeadTail, tail_ofHeadTail, smul_smul,
        ← add_smul]
      norm_num
  · apply lorentzSpace_ext_head_tail
    · simp only [head_jordanMul, inner_eq_head_add_tail, jordanFrame2, head_ofHeadTail,
        tail_ofHeadTail, real_inner_smul_left, real_inner_smul_right, hu2]
      ring
    · simp only [tail_jordanMul, jordanFrame2, head_ofHeadTail, tail_ofHeadTail, smul_smul,
        ← add_smul]
      norm_num
  · simp [jordanFrame1, jordanFrame2]
  · simp only [jordanFrame1, tail_ofHeadTail, norm_smul, Real.norm_eq_abs, hu, mul_one]
    norm_num

/-- Counterexample showing Proposition 1 (`main.tex:221-228`) requires `n ≥ 2` (`k ≥ 1`):
in `ℝ^1` (`k = 0`), the tail space `ℝ^0` has no vector of norm `1/2`. -/
theorem counterexample_jordanFrame_dim_one :
    ∀ c : LorentzSpace 0, ‖tail c‖ ≠ 1 / 2 := by
  intro c
  have ht : tail c = 0 := Subsingleton.elim _ _
  rw [ht, norm_zero]
  norm_num

/-- Real Jordan power `x^p = λ₁^p c₁ + λ₂^p c₂` (`main.tex:237`). -/
noncomputable def jordanPow {k : ℕ} (x : LorentzSpace k) (p : ℝ) : LorentzSpace k :=
  jordanEig1 x ^ p • jordanFrame1 x + jordanEig2 x ^ p • jordanFrame2 x

/-- Jordan inverse `x⁻¹ = λ₁⁻¹ c₁ + λ₂⁻¹ c₂` (`main.tex:239`). -/
noncomputable def jordanInv {k : ℕ} (x : LorentzSpace k) : LorentzSpace k :=
  (jordanEig1 x)⁻¹ • jordanFrame1 x + (jordanEig2 x)⁻¹ • jordanFrame2 x

theorem jordanInv_eq_frame_sum {k : ℕ} (x : LorentzSpace k) :
    jordanInv x = (jordanEig1 x)⁻¹ • jordanFrame1 x + (jordanEig2 x)⁻¹ • jordanFrame2 x := by
  unfold jordanInv; rfl

/-- Jordan square root `x^{1/2} = √λ₁ c₁ + √λ₂ c₂` (`main.tex:240`). -/
noncomputable def jordanSqrt {k : ℕ} (x : LorentzSpace k) : LorentzSpace k :=
  Real.sqrt (jordanEig1 x) • jordanFrame1 x + Real.sqrt (jordanEig2 x) • jordanFrame2 x

theorem head_jordanPow {k : ℕ} (x : LorentzSpace k) (p : ℝ) :
    head (jordanPow x p) = (jordanEig1 x ^ p + jordanEig2 x ^ p) / 2 := by
  simp only [jordanPow, head_add, head_smul, jordanFrame1, jordanFrame2, head_ofHeadTail]
  ring

theorem tail_jordanPow {k : ℕ} (x : LorentzSpace k) (p : ℝ) :
    tail (jordanPow x p) = ((jordanEig1 x ^ p - jordanEig2 x ^ p) / 2) • unitDir x := by
  simp only [jordanPow, tail_add, tail_smul, jordanFrame1, jordanFrame2, tail_ofHeadTail,
    smul_smul, ← add_smul]
  congr 1
  ring

theorem jordanInv_eq_closed_form {k : ℕ} {x : LorentzSpace k} (hq : lorentzForm x ≠ 0) :
    jordanInv x = (lorentzForm x)⁻¹ • ofHeadTail (head x) (-tail x) := by
  have h12 : jordanEig1 x * jordanEig2 x ≠ 0 := by rwa [← lorentzForm_eq_mul_eigs]
  have h1 : jordanEig1 x ≠ 0 := left_ne_zero_of_mul h12
  have h2 : jordanEig2 x ≠ 0 := right_ne_zero_of_mul h12
  apply lorentzSpace_ext_head_tail
  · simp only [jordanInv, head_add, head_smul, jordanFrame1, jordanFrame2, head_ofHeadTail]
    rw [lorentzForm_eq_mul_eigs]
    have hsum : jordanEig1 x + jordanEig2 x = 2 * head x := jordanEig1_add_jordanEig2 x
    field_simp [h1, h2]
    linarith
  · simp only [jordanInv, tail_add, tail_smul, jordanFrame1, jordanFrame2, tail_ofHeadTail,
      smul_smul, ← add_smul, smul_neg]
    have hcoeff :
        (jordanEig1 x)⁻¹ * (1 / 2) + (jordanEig2 x)⁻¹ * -(1 / 2) =
          -(lorentzForm x)⁻¹ * ‖tail x‖ := by
      rw [lorentzForm_eq_mul_eigs]
      have hdiff : jordanEig1 x - jordanEig2 x = 2 * ‖tail x‖ := jordanEig1_sub_jordanEig2 x
      field_simp [h1, h2]
      linarith
    rw [hcoeff, neg_mul, neg_smul, mul_smul, norm_tail_smul_unitDir]

theorem jordanInv_eq_jordanPow_neg_one {k : ℕ} (x : LorentzSpace k) :
    jordanInv x = jordanPow x (-1) := by
  simp [jordanInv, jordanPow, Real.rpow_neg_one]

theorem jordanSqrt_eq_jordanPow_half {k : ℕ} (x : LorentzSpace k) :
    jordanSqrt x = jordanPow x (1 / 2) := by
  simp [jordanSqrt, jordanPow, Real.sqrt_eq_rpow]

theorem jordanMul_jordanInv_self {k : ℕ} {x : LorentzSpace k} (hq : lorentzForm x ≠ 0) :
    jordanMul x (jordanInv x) = jordanUnit k := by
  rw [jordanInv_eq_closed_form hq, jordanMul_smul_right]
  apply lorentzSpace_ext_head_tail
  · simp only [head_smul, head_jordanMul, inner_eq_head_add_tail, head_ofHeadTail,
      tail_ofHeadTail, inner_neg_right, real_inner_self_eq_norm_sq, head_jordanUnit]
    change (lorentzForm x)⁻¹ * (head x * head x + -(‖tail x‖ ^ 2)) = 1
    rw [← sq]
    exact inv_mul_cancel₀ hq
  · simp [smul_neg]

theorem jordanSqrt_mul_self {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzCone k) :
    jordanMul (jordanSqrt x) (jordanSqrt x) = x := by
  have ⟨h1, h2⟩ := (proposition_lorentzCone_iff x).mp hx
  by_cases hk : 0 < k
  · rcases proposition_jordanFrame hk x with ⟨h12, h11, h22, _, _, _, _⟩
    have h21 : jordanMul (jordanFrame2 x) (jordanFrame1 x) = 0 := by
      rw [jordanMul_comm]; exact h12
    simp only [jordanSqrt, jordanMul_add_left, jordanMul_add_right, jordanMul_smul_left,
      jordanMul_smul_right, h11, h22, h12, h21, smul_zero, add_zero, zero_add, smul_smul,
      Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]
    exact (spectral_decomp x).symm
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    have ht : tail x = 0 := Subsingleton.elim _ _
    have h0 : 0 ≤ head x := by linarith [mem_lorentzCone_iff.mp hx, norm_nonneg (tail x)]
    apply lorentzSpace_ext_head_tail
    · simp only [head_jordanMul, inner_eq_head_add_tail, jordanSqrt, head_add, head_smul,
        jordanFrame1, jordanFrame2, head_ofHeadTail, jordanEig1, jordanEig2, ht, norm_zero,
        add_zero, sub_zero]
      have ht' : tail (Real.sqrt (head x) • ofHeadTail (1 / 2) ((1 / 2 : ℝ) • unitDir x) +
          Real.sqrt (head x) • ofHeadTail (1 / 2) (-(1 / 2 : ℝ) • unitDir x)) = 0 :=
        Subsingleton.elim _ _
      rw [ht', inner_zero_left, add_zero]
      have hhalf : Real.sqrt (head x) * (1 / 2) + Real.sqrt (head x) * (1 / 2) =
          Real.sqrt (head x) := by ring
      rw [hhalf, Real.mul_self_sqrt h0]
    · exact Subsingleton.elim _ _

theorem jordanPow_mem_interior {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) (p : ℝ) : jordanPow x p ∈ lorentzConeInterior k := by
  rw [← interior_lorentzCone, proposition_lorentzCone_interior_iff] at hx ⊢
  rcases hx with ⟨h1, h2⟩
  have h1p : 0 < jordanEig1 x ^ p := Real.rpow_pos_of_pos h1 p
  have h2p : 0 < jordanEig2 x ^ p := Real.rpow_pos_of_pos h2 p
  have htail_norm : ‖tail (jordanPow x p)‖ ≤ |jordanEig1 x ^ p - jordanEig2 x ^ p| / 2 := by
    rw [tail_jordanPow, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    by_cases hk : 0 < k
    · rw [norm_unitDir hk, mul_one]
    · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
      subst hk0
      have : unitDir x = 0 := Subsingleton.elim _ _
      rw [this, norm_zero, mul_zero]
      exact div_nonneg (abs_nonneg _) (by norm_num)
  have hmin : min (jordanEig1 x ^ p) (jordanEig2 x ^ p) =
      (jordanEig1 x ^ p + jordanEig2 x ^ p - |jordanEig1 x ^ p - jordanEig2 x ^ p|) / 2 := by
    rw [min_def]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  have hmin_pos : 0 < min (jordanEig1 x ^ p) (jordanEig2 x ^ p) := lt_min h1p h2p
  constructor
  · change 0 < head (jordanPow x p) + ‖tail (jordanPow x p)‖
    rw [head_jordanPow]; linarith [norm_nonneg (tail (jordanPow x p))]
  · change 0 < head (jordanPow x p) - ‖tail (jordanPow x p)‖
    rw [head_jordanPow]; linarith

theorem jordanInv_mem_interior {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) : jordanInv x ∈ lorentzConeInterior k := by
  rw [jordanInv_eq_jordanPow_neg_one]
  exact jordanPow_mem_interior hx (-1)

theorem jordanSqrt_mem_interior {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) : jordanSqrt x ∈ lorentzConeInterior k := by
  rw [jordanSqrt_eq_jordanPow_half]
  exact jordanPow_mem_interior hx (1 / 2)

theorem jordanEig1_jordanInv {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) : jordanEig1 (jordanInv x) = (jordanEig2 x)⁻¹ := by
  have hq : 0 < lorentzForm x := lorentzForm_pos_of_mem_interior hx
  rw [jordanInv_eq_closed_form (ne_of_gt hq)]
  simp only [jordanEig1, head_smul, tail_smul, head_ofHeadTail, tail_ofHeadTail, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq)]
  rw [lorentzForm_eq_mul_eigs]
  have ⟨h1, h2⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  simp only [jordanEig1, jordanEig2] at h1 h2 ⊢
  field_simp [ne_of_gt h1, ne_of_gt h2]

theorem jordanEig2_jordanInv {k : ℕ} {x : LorentzSpace k}
    (hx : x ∈ lorentzConeInterior k) : jordanEig2 (jordanInv x) = (jordanEig1 x)⁻¹ := by
  have hq : 0 < lorentzForm x := lorentzForm_pos_of_mem_interior hx
  rw [jordanInv_eq_closed_form (ne_of_gt hq)]
  simp only [jordanEig2, head_smul, tail_smul, head_ofHeadTail, tail_ofHeadTail, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq)]
  rw [lorentzForm_eq_mul_eigs]
  have ⟨h1, h2⟩ := (proposition_lorentzCone_interior_iff x).mp (by rwa [interior_lorentzCone])
  simp only [jordanEig1, jordanEig2] at h1 h2 ⊢
  field_simp [ne_of_gt h1, ne_of_gt h2]

theorem jordanEig1_jordanSqrt {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzCone k) :
    jordanEig1 (jordanSqrt x) = Real.sqrt (jordanEig1 x) := by
  have ⟨_, _⟩ := (proposition_lorentzCone_iff x).mp hx
  have hle : Real.sqrt (jordanEig2 x) ≤ Real.sqrt (jordanEig1 x) :=
    Real.sqrt_le_sqrt (jordanEig2_le_jordanEig1 x)
  by_cases hk : 0 < k
  · have htail : ‖tail (jordanSqrt x)‖ =
        (Real.sqrt (jordanEig1 x) - Real.sqrt (jordanEig2 x)) / 2 := by
      rw [jordanSqrt_eq_jordanPow_half, tail_jordanPow, norm_smul, Real.norm_eq_abs,
        norm_unitDir hk, mul_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        abs_of_nonneg (by linarith)]
    rw [jordanEig1, htail, jordanSqrt_eq_jordanPow_half, head_jordanPow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    ring
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    have ht : tail x = 0 := Subsingleton.elim _ _
    have ht' : tail (jordanSqrt x) = 0 := Subsingleton.elim _ _
    rw [jordanEig1, ht', norm_zero, add_zero, jordanSqrt_eq_jordanPow_half, head_jordanPow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, jordanEig1, jordanEig2, ht, norm_zero, add_zero,
      sub_zero]
    ring

theorem jordanEig2_jordanSqrt {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzCone k) :
    jordanEig2 (jordanSqrt x) = Real.sqrt (jordanEig2 x) := by
  have ⟨_, _⟩ := (proposition_lorentzCone_iff x).mp hx
  have hle : Real.sqrt (jordanEig2 x) ≤ Real.sqrt (jordanEig1 x) :=
    Real.sqrt_le_sqrt (jordanEig2_le_jordanEig1 x)
  by_cases hk : 0 < k
  · have htail : ‖tail (jordanSqrt x)‖ =
        (Real.sqrt (jordanEig1 x) - Real.sqrt (jordanEig2 x)) / 2 := by
      rw [jordanSqrt_eq_jordanPow_half, tail_jordanPow, norm_smul, Real.norm_eq_abs,
        norm_unitDir hk, mul_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        abs_of_nonneg (by linarith)]
    rw [jordanEig2, htail, jordanSqrt_eq_jordanPow_half, head_jordanPow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    ring
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    have ht : tail x = 0 := Subsingleton.elim _ _
    have ht' : tail (jordanSqrt x) = 0 := Subsingleton.elim _ _
    rw [jordanEig2, ht', norm_zero, sub_zero, jordanSqrt_eq_jordanPow_half, head_jordanPow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, jordanEig1, jordanEig2, ht, norm_zero, add_zero,
      sub_zero]
    ring

theorem lorentzForm_jordanSqrt {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzCone k) :
    lorentzForm (jordanSqrt x) ^ 2 = lorentzForm x := by
  have ⟨h1, h2⟩ := (proposition_lorentzCone_iff x).mp hx
  rw [lorentzForm_eq_mul_eigs, lorentzForm_eq_mul_eigs, jordanEig1_jordanSqrt hx,
    jordanEig2_jordanSqrt hx, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]

/-- Single-block Jordan Frobenius norm `‖x‖_F = √2 ‖x‖ = √(λ₁² + λ₂²)` (`main.tex:244`). -/
noncomputable def frobNorm {k : ℕ} (x : LorentzSpace k) : ℝ := Real.sqrt 2 * ‖x‖

/-- Single-block Jordan spectral norm `‖x‖₂ = max{|λ₁|, |λ₂|} = |x₀| + ‖x̃‖` (`main.tex:245`). -/
noncomputable def specNorm {k : ℕ} (x : LorentzSpace k) : ℝ := |head x| + ‖tail x‖

theorem frobNorm_eq_sqrt_two_mul_norm {k : ℕ} (x : LorentzSpace k) :
    frobNorm x = Real.sqrt 2 * ‖x‖ := by
  unfold frobNorm; rfl

theorem specNorm_eq_abs_head_add_norm_tail {k : ℕ} (x : LorentzSpace k) :
    specNorm x = |head x| + ‖tail x‖ := by
  unfold specNorm; rfl

theorem frobNorm_nonneg {k : ℕ} (x : LorentzSpace k) : 0 ≤ frobNorm x :=
  mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x)

theorem specNorm_nonneg {k : ℕ} (x : LorentzSpace k) : 0 ≤ specNorm x :=
  add_nonneg (abs_nonneg _) (norm_nonneg _)

theorem frobNorm_sq {k : ℕ} (x : LorentzSpace k) : frobNorm x ^ 2 = 2 * ‖x‖ ^ 2 := by
  rw [frobNorm, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem frobNorm_eq_sqrt_eig_sq {k : ℕ} (x : LorentzSpace k) :
    frobNorm x = Real.sqrt (jordanEig1 x ^ 2 + jordanEig2 x ^ 2) := by
  have h : jordanEig1 x ^ 2 + jordanEig2 x ^ 2 = 2 * ‖x‖ ^ 2 := by
    rw [norm_sq_eq_head_sq_add_tail_sq, jordanEig1, jordanEig2]; ring
  rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (norm_nonneg x), frobNorm]

theorem specNorm_eq_max_abs_eig {k : ℕ} (x : LorentzSpace k) :
    specNorm x = max |jordanEig1 x| |jordanEig2 x| := by
  simp only [specNorm, jordanEig1, jordanEig2]
  have hnn : 0 ≤ ‖tail x‖ := norm_nonneg _
  rcases le_total 0 (head x) with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    exact (max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)).symm
  · rw [abs_of_nonpos h0, abs_of_nonpos (by linarith : head x - ‖tail x‖ ≤ 0)]
    have hle : |head x + ‖tail x‖| ≤ -(head x - ‖tail x‖) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [max_eq_right hle]; ring

theorem specNorm_eq_jordanEig1_of_mem {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzCone k) :
    specNorm x = jordanEig1 x := by
  have h0 : 0 ≤ head x := le_trans (norm_nonneg _) (mem_lorentzCone_iff.mp hx)
  simp [specNorm, jordanEig1, abs_of_nonneg h0]

theorem specNorm_jordanInv {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzConeInterior k) :
    specNorm (jordanInv x) = (jordanEig2 x)⁻¹ := by
  rw [specNorm_eq_jordanEig1_of_mem (mem_lorentzCone_of_mem_interior (jordanInv_mem_interior hx)),
    jordanEig1_jordanInv hx]

theorem specNorm_add_le {k : ℕ} (x y : LorentzSpace k) :
    specNorm (x + y) ≤ specNorm x + specNorm y := by
  simp only [specNorm, head_add, tail_add]
  linarith [abs_add_le (head x) (head y), norm_add_le (tail x) (tail y)]

theorem specNorm_le_frobNorm {k : ℕ} (x : LorentzSpace k) : specNorm x ≤ frobNorm x := by
  rw [specNorm_eq_max_abs_eig, frobNorm_eq_sqrt_eig_sq]
  apply max_le
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (jordanEig2 x)])
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (jordanEig1 x)])

theorem jordanEig2_add_ge {k : ℕ} (x y : LorentzSpace k) :
    jordanEig2 (x + y) ≥ jordanEig2 x - specNorm y := by
  simp only [jordanEig2, specNorm, head_add, tail_add]
  linarith [neg_abs_le (head y), norm_add_le (tail x) (tail y)]

theorem norm_jordanMul_le {k : ℕ} (x y : LorentzSpace k) :
    ‖jordanMul x y‖ ≤ specNorm x * ‖y‖ := by
  have hsq : ‖jordanMul x y‖ ^ 2 ≤ (specNorm x * ‖y‖) ^ 2 := by
    rw [norm_sq_eq_head_sq_add_tail_sq, head_jordanMul, tail_jordanMul, inner_eq_head_add_tail,
      mul_pow, norm_sq_eq_head_sq_add_tail_sq y, specNorm]
    have htail_sq : ‖head x • tail y + head y • tail x‖ ^ 2 =
        head x ^ 2 * ‖tail y‖ ^ 2 + 2 * head x * head y * ⟪tail x, tail y⟫ +
          head y ^ 2 * ‖tail x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (tail y) (tail x)]
      ring
    rw [htail_sq]
    have hcs : |⟪tail x, tail y⟫| ≤ ‖tail x‖ * ‖tail y‖ := abs_real_inner_le_norm _ _
    have hcs2 : ⟪tail x, tail y⟫ ^ 2 ≤ ‖tail x‖ ^ 2 * ‖tail y‖ ^ 2 := by
      have h1 : |⟪tail x, tail y⟫| ≤ |‖tail x‖ * ‖tail y‖| := by
        rwa [abs_of_nonneg (mul_nonneg (norm_nonneg (tail x)) (norm_nonneg (tail y)))]
      simpa [mul_pow] using sq_le_sq.mpr h1
    have hcross : head x * head y * ⟪tail x, tail y⟫ ≤
        |head x| * |head y| * (‖tail x‖ * ‖tail y‖) := by
      calc head x * head y * ⟪tail x, tail y⟫
          ≤ |head x * head y * ⟪tail x, tail y⟫| := le_abs_self _
        _ = |head x| * |head y| * |⟪tail x, tail y⟫| := by simp [abs_mul]
        _ ≤ |head x| * |head y| * (‖tail x‖ * ‖tail y‖) := by gcongr
    have hamgm : 2 * |head y| * ‖tail y‖ ≤ head y ^ 2 + ‖tail y‖ ^ 2 := by
      nlinarith [sq_nonneg (|head y| - ‖tail y‖), sq_abs (head y)]
    have habs_x : |head x| ^ 2 = head x ^ 2 := sq_abs _
    have hnn : 0 ≤ |head x| * ‖tail x‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    nlinarith
  nlinarith [norm_nonneg (jordanMul x y), mul_nonneg (specNorm_nonneg x) (norm_nonneg y)]

theorem frobNorm_jordanMul_le {k : ℕ} (x y : LorentzSpace k) :
    frobNorm (jordanMul x y) ≤ specNorm x * frobNorm y := by
  simp only [frobNorm]
  have h := norm_jordanMul_le x y
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Quadratic representation `Q_x = 2 Arw(x)² - Arw(x²)` (`main.tex:248-254`, `qrep`). -/
noncomputable def quadRep {k : ℕ} (x : LorentzSpace k) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  (2 : ℝ) • (arwMatrix x * arwMatrix x) - arwMatrix (jordanMul x x)

/-- Scaling operator `T_x = Q_{x^{1/2}}` (`main.tex:255`). -/
noncomputable def sqrtQuadRep {k : ℕ} (x : LorentzSpace k) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  quadRep (jordanSqrt x)

theorem sqrtQuadRep_eq_quadRep_sqrt {k : ℕ} (x : LorentzSpace k) :
    sqrtQuadRep x = quadRep (jordanSqrt x) := by
  unfold sqrtQuadRep; rfl

theorem quadRep_isSymm {k : ℕ} (x : LorentzSpace k) : (quadRep x).IsSymm := by
  unfold quadRep
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
    (arwMatrix_isSymm x).eq, (arwMatrix_isSymm (jordanMul x x)).eq]

theorem quadRep_isHermitian {k : ℕ} (x : LorentzSpace k) : (quadRep x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (quadRep_isSymm x).eq

theorem sqrtQuadRep_isSymm {k : ℕ} (x : LorentzSpace k) : (sqrtQuadRep x).IsSymm :=
  quadRep_isSymm _

theorem sqrtQuadRep_isHermitian {k : ℕ} (x : LorentzSpace k) : (sqrtQuadRep x).IsHermitian :=
  quadRep_isHermitian _

theorem quadRep_toEuclideanLin {k : ℕ} (x y : LorentzSpace k) :
    Matrix.toEuclideanLin (quadRep x) y =
      (2 : ℝ) • jordanMul x (jordanMul x y) - jordanMul (jordanMul x x) y := by
  have hsub : Matrix.toEuclideanLin (quadRep x) y =
      (2 : ℝ) • Matrix.toEuclideanLin (arwMatrix x * arwMatrix x) y -
        Matrix.toEuclideanLin (arwMatrix (jordanMul x x)) y := by
    simp [quadRep]
  rw [hsub, toEuclideanLin_mul, arwMatrix_toEuclideanLin, arwMatrix_toEuclideanLin,
    arwMatrix_toEuclideanLin]

/-- Explicit head/tail formula for `Q_x y`:
`(Q_x y)₀ = ‖x‖² y₀ + 2 x₀ ⟨x̃, ỹ⟩`,
`tail (Q_x y) = (2 x₀ y₀ + 2 ⟨x̃, ỹ⟩) x̃ + q(x) ỹ`. -/
theorem quadRep_apply_head_tail {k : ℕ} (x y : LorentzSpace k) :
    head (Matrix.toEuclideanLin (quadRep x) y) =
      ‖x‖ ^ 2 * head y + 2 * head x * ⟪tail x, tail y⟫ ∧
    tail (Matrix.toEuclideanLin (quadRep x) y) =
      (2 * head x * head y + 2 * ⟪tail x, tail y⟫) • tail x + lorentzForm x • tail y := by
  rw [quadRep_toEuclideanLin]
  constructor
  · simp only [head_sub, head_smul, head_jordanMul, inner_eq_head_add_tail, tail_jordanMul,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_sq_eq_head_sq_add_tail_sq]
    ring
  · simp only [tail_sub, tail_smul, tail_jordanMul, head_jordanMul, inner_eq_head_add_tail,
      real_inner_self_eq_norm_sq, lorentzForm, norm_sq_eq_head_sq_add_tail_sq,
      smul_add, add_smul, smul_smul, sub_smul]
    module

/-- Block matrix formula for `Q_x` (`main.tex:248-254`, `qrep`; note `I_{n-1}` corrects the minor
`I_n` subscript typo in `main.tex:252`). -/
theorem quadRep_eq_block {k : ℕ} (x : LorentzSpace k) :
    quadRep x = Matrix.of fun i j ↦
      Fin.cases
        (Fin.cases (‖x‖ ^ 2) (fun j' ↦ 2 * head x * (tail x).ofLp j') j)
        (fun i' ↦ Fin.cases (2 * head x * (tail x).ofLp i')
          (fun j' ↦ (if i' = j' then lorentzForm x else 0) +
            2 * (tail x).ofLp i' * (tail x).ofLp j') j)
        i := by
  ext i j
  have hcol : (quadRep x) i j =
      (Matrix.toEuclideanLin (quadRep x) (EuclideanSpace.single j 1)).ofLp i := by
    rw [toEuclideanLin_ofLp]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro r _ hr; simp [EuclideanSpace.single, hr]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hcol]
  rcases quadRep_apply_head_tail x (EuclideanSpace.single j 1) with ⟨hh, ht⟩
  have hsingle0_head : head (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) = 1 := by
    simp [head, EuclideanSpace.single]
  have hsingle0_tail : tail (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) = 0 := by
    ext r; simp [tail, EuclideanSpace.single]
  have hsingles_head : ∀ j' : Fin k, head (EuclideanSpace.single j'.succ (1 : ℝ)) = 0 := by
    intro j'; simp [head, EuclideanSpace.single]
  have hsingles_tail : ∀ j' : Fin k,
      tail (EuclideanSpace.single j'.succ (1 : ℝ)) = EuclideanSpace.single j' 1 := by
    intro j'; ext r
    simp [tail, EuclideanSpace.single, PiLp.single_apply, Fin.succ_inj]
  refine Fin.cases ?_ ?_ i
  · change head (Matrix.toEuclideanLin (quadRep x) (EuclideanSpace.single j 1)) = _
    rw [hh]
    refine Fin.cases ?_ ?_ j
    · simp [hsingle0_head, hsingle0_tail]
    · intro j'
      rw [hsingles_head, hsingles_tail, EuclideanSpace.inner_single_right]
      simp
  · intro i'
    change (tail (Matrix.toEuclideanLin (quadRep x) (EuclideanSpace.single j 1))).ofLp i' = _
    rw [ht]
    refine Fin.cases ?_ ?_ j
    · simp [hsingle0_head, hsingle0_tail]
    · intro j'
      rw [hsingles_head, hsingles_tail, EuclideanSpace.inner_single_right]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
        PiLp.single_apply, mul_zero, zero_add, one_mul, Matrix.of_apply, Fin.cases_succ]
      by_cases hij : i' = j' <;> simp [hij] <;> ring

theorem quadRep_unit (k : ℕ) : quadRep (jordanUnit k) = 1 := by
  unfold quadRep
  rw [jordanMul_unit_left, arwMatrix_unit, mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> norm_num

theorem sqrtQuadRep_unit (k : ℕ) : sqrtQuadRep (jordanUnit k) = 1 := by
  have hs : jordanSqrt (jordanUnit k) = jordanUnit k := by
    apply lorentzSpace_ext_head_tail
    · simp [jordanSqrt, jordanEig1, jordanEig2, jordanFrame1, jordanFrame2]
      norm_num
    · simp [jordanSqrt, jordanEig1, jordanEig2, jordanFrame1, jordanFrame2]
  rw [sqrtQuadRep, hs, quadRep_unit]

/-- Proposition 3(1) single-block (`main.tex:291`): `Q_x e = x²` and `T_x e = x`. -/
theorem quadRep_apply_unit {k : ℕ} (x : LorentzSpace k) :
    Matrix.toEuclideanLin (quadRep x) (jordanUnit k) = jordanMul x x := by
  rw [quadRep_toEuclideanLin, jordanMul_unit_right, jordanMul_unit_right]
  module

theorem sqrtQuadRep_apply_unit {k : ℕ} {x : LorentzSpace k} (hx : x ∈ lorentzCone k) :
    Matrix.toEuclideanLin (sqrtQuadRep x) (jordanUnit k) = x := by
  rw [sqrtQuadRep, quadRep_apply_unit, jordanSqrt_mul_self hx]

/-- Eigenvector action of `Arw(x)` on `c₁(x)`, `c₂(x)`, and `(0; v)` with `v ⊥ x̃`. -/
theorem arwMatrix_apply_frame1 {k : ℕ} (hk : 0 < k) (x : LorentzSpace k) :
    Matrix.toEuclideanLin (arwMatrix x) (jordanFrame1 x) = jordanEig1 x • jordanFrame1 x := by
  rw [arwMatrix_toEuclideanLin]
  rcases proposition_jordanFrame hk x with ⟨h12, h11, _, _, _, _, _⟩
  calc jordanMul x (jordanFrame1 x)
      = jordanMul (jordanEig1 x • jordanFrame1 x + jordanEig2 x • jordanFrame2 x)
          (jordanFrame1 x) := by rw [← spectral_decomp x]
    _ = jordanEig1 x • jordanFrame1 x := by
        rw [jordanMul_add_left, jordanMul_smul_left, jordanMul_smul_left, h11,
          jordanMul_comm (jordanFrame2 x), h12, smul_zero, add_zero]

theorem arwMatrix_apply_frame2 {k : ℕ} (hk : 0 < k) (x : LorentzSpace k) :
    Matrix.toEuclideanLin (arwMatrix x) (jordanFrame2 x) = jordanEig2 x • jordanFrame2 x := by
  rw [arwMatrix_toEuclideanLin]
  rcases proposition_jordanFrame hk x with ⟨h12, _, h22, _, _, _, _⟩
  calc jordanMul x (jordanFrame2 x)
      = jordanMul (jordanEig1 x • jordanFrame1 x + jordanEig2 x • jordanFrame2 x)
          (jordanFrame2 x) := by rw [← spectral_decomp x]
    _ = jordanEig2 x • jordanFrame2 x := by
        rw [jordanMul_add_left, jordanMul_smul_left, jordanMul_smul_left, h12, h22,
          smul_zero, zero_add]

theorem arwMatrix_apply_orth {k : ℕ} (x : LorentzSpace k)
    {v : EuclideanSpace ℝ (Fin k)} (hv : ⟪tail x, v⟫ = 0) :
    Matrix.toEuclideanLin (arwMatrix x) (ofHeadTail 0 v) = head x • ofHeadTail 0 v := by
  rw [arwMatrix_toEuclideanLin]
  apply lorentzSpace_ext_head_tail
  · simp [inner_eq_head_add_tail, hv]
  · simp

/-- Eigenvector action of `Q_x` on `c₁(x)`, `c₂(x)`, and `(0; v)` with `v ⊥ x̃`. -/
theorem quadRep_apply_frame1 {k : ℕ} (hk : 0 < k) (x : LorentzSpace k) :
    Matrix.toEuclideanLin (quadRep x) (jordanFrame1 x) = (jordanEig1 x ^ 2) • jordanFrame1 x := by
  rw [quadRep_toEuclideanLin]
  rcases proposition_jordanFrame hk x with ⟨h12, h11, h22, _, _, _, _⟩
  have h21 : jordanMul (jordanFrame2 x) (jordanFrame1 x) = 0 := by rw [jordanMul_comm]; exact h12
  have hx1 : jordanMul x (jordanFrame1 x) = jordanEig1 x • jordanFrame1 x := by
    rw [← arwMatrix_toEuclideanLin, arwMatrix_apply_frame1 hk]
  have hxx : jordanMul x x =
      jordanEig1 x ^ 2 • jordanFrame1 x + jordanEig2 x ^ 2 • jordanFrame2 x := by
    calc jordanMul x x
        = jordanMul (jordanEig1 x • jordanFrame1 x + jordanEig2 x • jordanFrame2 x)
            (jordanEig1 x • jordanFrame1 x + jordanEig2 x • jordanFrame2 x) := by
            rw [← spectral_decomp x]
      _ = jordanEig1 x ^ 2 • jordanFrame1 x + jordanEig2 x ^ 2 • jordanFrame2 x := by
            simp only [jordanMul_add_left, jordanMul_add_right, jordanMul_smul_left,
              jordanMul_smul_right, h11, h22, h12, h21, smul_zero, add_zero, zero_add,
              smul_smul, sq]
  rw [hx1, jordanMul_smul_right, hx1, hxx, jordanMul_add_left, jordanMul_smul_left,
    jordanMul_smul_left, h11, h21, smul_zero, add_zero, smul_smul, smul_smul]
  module

theorem quadRep_apply_frame2 {k : ℕ} (hk : 0 < k) (x : LorentzSpace k) :
    Matrix.toEuclideanLin (quadRep x) (jordanFrame2 x) = (jordanEig2 x ^ 2) • jordanFrame2 x := by
  rw [quadRep_toEuclideanLin]
  rcases proposition_jordanFrame hk x with ⟨h12, h11, h22, _, _, _, _⟩
  have h21 : jordanMul (jordanFrame2 x) (jordanFrame1 x) = 0 := by rw [jordanMul_comm]; exact h12
  have hx2 : jordanMul x (jordanFrame2 x) = jordanEig2 x • jordanFrame2 x := by
    rw [← arwMatrix_toEuclideanLin, arwMatrix_apply_frame2 hk]
  have hxx : jordanMul x x =
      jordanEig1 x ^ 2 • jordanFrame1 x + jordanEig2 x ^ 2 • jordanFrame2 x := by
    calc jordanMul x x
        = jordanMul (jordanEig1 x • jordanFrame1 x + jordanEig2 x • jordanFrame2 x)
            (jordanEig1 x • jordanFrame1 x + jordanEig2 x • jordanFrame2 x) := by
            rw [← spectral_decomp x]
      _ = jordanEig1 x ^ 2 • jordanFrame1 x + jordanEig2 x ^ 2 • jordanFrame2 x := by
            simp only [jordanMul_add_left, jordanMul_add_right, jordanMul_smul_left,
              jordanMul_smul_right, h11, h22, h12, h21, smul_zero, add_zero, zero_add,
              smul_smul, sq]
  rw [hx2, jordanMul_smul_right, hx2, hxx, jordanMul_add_left, jordanMul_smul_left,
    jordanMul_smul_left, h12, h22, smul_zero, zero_add, smul_smul, smul_smul]
  module

theorem quadRep_apply_orth {k : ℕ} (x : LorentzSpace k)
    {v : EuclideanSpace ℝ (Fin k)} (hv : ⟪tail x, v⟫ = 0) :
    Matrix.toEuclideanLin (quadRep x) (ofHeadTail 0 v) = lorentzForm x • ofHeadTail 0 v := by
  rcases quadRep_apply_head_tail x (ofHeadTail 0 v) with ⟨hh, ht⟩
  apply lorentzSpace_ext_head_tail
  · simp [hh, hv]
  · simp [ht, hv]

/-- Orthogonal decomposition of any `y ∈ ℝ^{k+1}` along the Jordan frame of `x` when `k ≥ 1`:
`y = a • c₁(x) + b • c₂(x) + (0; v)` with `⟪unitDir x, v⟫ = 0`. -/
theorem decomp_along_frame {k : ℕ} (hk : 0 < k) (x y : LorentzSpace k) :
    let u := unitDir x
    let a := head y + ⟪tail y, u⟫
    let b := head y - ⟪tail y, u⟫
    let v := tail y - ⟪tail y, u⟫ • u
    y = a • jordanFrame1 x + b • jordanFrame2 x + ofHeadTail 0 v ∧
    ⟪u, v⟫ = 0 ∧
    ⟪tail x, v⟫ = 0 ∧
    ‖y‖ ^ 2 = (a ^ 2 + b ^ 2) / 2 + ‖v‖ ^ 2 := by
  intro u a b v
  have hu : ‖u‖ = 1 := norm_unitDir hk x
  have hu2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have huv : ⟪u, v⟫ = 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right, hu2, mul_one, real_inner_comm u (tail y),
      sub_self]
  have hxv : ⟪tail x, v⟫ = 0 := by
    rw [← norm_tail_smul_unitDir x, real_inner_smul_left, huv, mul_zero]
  have hy : y = a • jordanFrame1 x + b • jordanFrame2 x + ofHeadTail 0 v := by
    apply lorentzSpace_ext_head_tail
    · simp only [head_add, head_smul, jordanFrame1, jordanFrame2, head_ofHeadTail, a, b]
      ring
    · simp only [tail_add, tail_smul, jordanFrame1, jordanFrame2, tail_ofHeadTail, smul_smul,
        ← add_smul, a, b, v, u]
      have hcoef : (head y + ⟪tail y, unitDir x⟫) * (1 / 2) +
          (head y - ⟪tail y, unitDir x⟫) * -(1 / 2) = ⟪tail y, unitDir x⟫ := by ring
      rw [hcoef]
      abel
  have hnorm : ‖y‖ ^ 2 = (a ^ 2 + b ^ 2) / 2 + ‖v‖ ^ 2 := by
    rw [norm_sq_eq_head_sq_add_tail_sq]
    have htv : ‖v‖ ^ 2 = ‖tail y‖ ^ 2 - ⟪tail y, u⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hu2, real_inner_comm u (tail y)]
      rw [real_inner_self_eq_norm_sq]
      ring
    simp only [a, b, htv]
    ring
  exact ⟨hy, huv, hxv, hnorm⟩

end Papers.arxiv_1908_06720

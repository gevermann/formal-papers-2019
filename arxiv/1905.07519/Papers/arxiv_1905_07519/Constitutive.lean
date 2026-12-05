module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Noii, Fadi Aldakheel, Thomas Wick,
   Peter Wriggers, "An Adaptive Global-Local Approach for Phase-Field Modeling of Anisotropic
   Brittle Fracture", arXiv:1905.07519, https://arxiv.org/abs/1905.07519, DOI:
   https://doi.org/10.1016/j.cma.2019.112744. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.Analysis.Matrix.SpectralFunction
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Transversely Isotropic Constitutive Fracture Mechanics and Spectral Strain-Energy Split

Constitutive kinematics, symmetric small-strain gradient `ε(u) = sym[∇u]`, strain invariants
`I_1`–`I_5`, transverse-isotropy frame indifference, anisotropic crack surface density, Macaulay
brackets, quadratic phase-field degradation, spectral tension–compression energy decomposition,
Euler stress–strain homogeneity, and exact Fréchet / directional constitutive stress–strain
derivatives for anisotropic phase-field brittle fracture.

## Main declarations

- **Symmetric strain & structural tensor & invariants**: `Papers.arxiv_1905_07519.symGrad`,
  `Papers.arxiv_1905_07519.isSymm_symGrad`, `Papers.arxiv_1905_07519.isHermitian_symGrad`,
  `Papers.arxiv_1905_07519.symGrad_add`, `Papers.arxiv_1905_07519.symGrad_smul`,
  `Papers.arxiv_1905_07519.structuralTensor`, `Papers.arxiv_1905_07519.inv1`,
  `Papers.arxiv_1905_07519.inv2`, `Papers.arxiv_1905_07519.inv3`,
  `Papers.arxiv_1905_07519.inv4`, `Papers.arxiv_1905_07519.inv5`,
  `Papers.arxiv_1905_07519.inv4_structuralTensor`,
  `Papers.arxiv_1905_07519.inv5_structuralTensor`, and orthogonal invariance under
  `Matrix.orthogonalGroup n ℝ`.
- **Strain energies**: `Papers.arxiv_1905_07519.psiIso`, `Papers.arxiv_1905_07519.psiAniso`,
  `Papers.arxiv_1905_07519.psiTotal`, stress-free vanishing, orthogonal frame indifference, and
  coercivity / positive definiteness on symmetric strain tensors.
- **Crack surface density & degradation**: `Papers.arxiv_1905_07519.gammaIso`,
  `Papers.arxiv_1905_07519.gammaAniso`, `Papers.arxiv_1905_07519.gammaTotal`,
  `Papers.arxiv_1905_07519.dotProduct_eq_zero_of_gammaTotal_bdd`,
  `Papers.arxiv_1905_07519.macaulayPos`, `Papers.arxiv_1905_07519.macaulayNeg`,
  `Papers.arxiv_1905_07519.degradation`, orthogonal invariance, fiber-alignment penalty identity,
  and global `C¹` derivative regularity.
- **Spectral tension–compression split & stresses**: `Papers.arxiv_1905_07519.strainPos`,
  `Papers.arxiv_1905_07519.strainNeg`, `Papers.arxiv_1905_07519.inv1Pos`,
  `Papers.arxiv_1905_07519.inv1Neg`, `Papers.arxiv_1905_07519.inv2Pos`,
  `Papers.arxiv_1905_07519.inv2Neg`, `Papers.arxiv_1905_07519.psiIsoPos`,
  `Papers.arxiv_1905_07519.psiIsoNeg`, `Papers.arxiv_1905_07519.psiIsoPos_add_psiIsoNeg`,
  `Papers.arxiv_1905_07519.wBulk`, `Papers.arxiv_1905_07519.sigmaIsoPos`,
  `Papers.arxiv_1905_07519.sigmaIsoNeg`, `Papers.arxiv_1905_07519.sigmaAniso`,
  `Papers.arxiv_1905_07519.sigmaTotal`, `Papers.arxiv_1905_07519.sigmaLinear`, Euler
  homogeneity (`trace_sigma*_mul`), exact directional derivatives (`hasDerivAt_psiIso`,
  `hasDerivAt_psiAniso`, `hasDerivAt_psiIsoPos`, `hasDerivAt_psiIsoNeg`, `hasDerivAt_wBulk_strain`),
  and a concrete `Fin 2` non-vacuity witness (`exists_planar_transverselyIsotropic_witness`).

## Source correspondence

Formalizes Section 2.1–2.3 of `arXiv:1905.07519` (`sec2.tex`):
- Section 2.1 (`\label{eq1}`–`\label{eq7}`): symmetric small-strain gradient `ε(u) = sym[∇u]`,
  structural tensor, strain invariants `I_1`–`I_5`, frame indifference, isotropic and anisotropic
  strain-energy densities.
- Section 2.2 (`\label{eq11}`, `\label{eq13}`–`\label{eq15}`): isotropic and transversely
  isotropic crack surface density `γ_l(d, ∇d; M)` and `α → +∞` fiber alignment penalty.
- Section 2.3 (`\label{eq16}`–`\label{eq24}`): Macaulay brackets, spectral tension–compression
  split `ε = ε⁺ + ε⁻`, quadratic degradation `g(d_+)`, bulk work density `w_bulk`, constitutive
  stresses `σ^{iso,±}`, `σ^{aniso}`, and exact stress–strain Fréchet derivatives.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_1905_07519

/-! ### 0. Symmetric Small-Strain Gradient `ε(u) = sym[∇u]` -/

section SymmetricStrainGradient

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Symmetric small-strain gradient tensor `ε(u)(x) = sym[∇u(x)] = (1 / 2) (∇u(x) + (∇u(x))ᵀ)`
for a displacement field `u : EuclideanSpace ℝ n → EuclideanSpace ℝ n` at `x` (Section 2.1,
Eq. (2)). -/
def symGrad (u : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) :
    Matrix n n ℝ :=
  Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)

theorem symGrad_def (u : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) :
    symGrad u x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := by rfl

/-- The symmetric small-strain gradient `ε(u)(x)` is symmetric. -/
theorem isSymm_symGrad (u : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (x : EuclideanSpace ℝ n) : (symGrad u x).IsSymm :=
  Matrix.isSymm_infinitesimalStrain _

/-- The symmetric small-strain gradient `ε(u)(x)` is Hermitian (real symmetric). -/
theorem isHermitian_symGrad (u : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (x : EuclideanSpace ℝ n) : (symGrad u x).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_symGrad u x)

/-- Linearity of `ε(u)` under addition of displacement fields differentiable at `x`. -/
theorem symGrad_add {u v : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    symGrad (u + v) x = symGrad u x + symGrad v x := by
  have hdef : Matrix.deformationMatrix (u + v) x =
      Matrix.deformationMatrix u x + Matrix.deformationMatrix v x := by
    rw [Matrix.deformationMatrix_def, Matrix.deformationMatrix_def,
      Matrix.deformationMatrix_def, fderiv_add hu hv, ContinuousLinearMap.toLinearMap_add,
      map_add]
  rw [symGrad_def, symGrad_def, symGrad_def, hdef, Matrix.infinitesimalStrain_add]

/-- Homogeneity of `ε(u)` under scalar multiplication of a displacement field differentiable at `x`.
-/
theorem symGrad_smul (c : ℝ) {u : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {x : EuclideanSpace ℝ n} (hu : DifferentiableAt ℝ u x) :
    symGrad (c • u) x = c • symGrad u x := by
  have hdef : Matrix.deformationMatrix (c • u) x = c • Matrix.deformationMatrix u x := by
    rw [Matrix.deformationMatrix_def, Matrix.deformationMatrix_def, fderiv_const_smul hu c,
      ContinuousLinearMap.toLinearMap_smul, map_smul]
  rw [symGrad_def, symGrad_def, hdef]
  ext i j
  simp only [Matrix.infinitesimalStrain_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end SymmetricStrainGradient

/-! ### 1. Structural Tensor and Principal / Anisotropic Strain Invariants -/

section StructuralTensorBasic

variable {n : Type*}

/-- The rank-one structural tensor `M = a ⊗ a` generated by a fiber director `a : n → ℝ`. -/
def structuralTensor (a : n → ℝ) : Matrix n n ℝ := Matrix.vecMulVec a a

theorem structuralTensor_def (a : n → ℝ) : structuralTensor a = Matrix.vecMulVec a a := by rfl

@[simp, grind =]
theorem structuralTensor_apply (a : n → ℝ) (i j : n) :
    structuralTensor a i j = a i * a j := by rfl

/-- The structural tensor `a ⊗ a` is symmetric. -/
theorem isSymm_structuralTensor (a : n → ℝ) : (structuralTensor a).IsSymm := by
  ext i j; simp [mul_comm]

/-- The structural tensor `a ⊗ a` is Hermitian (real symmetric). -/
theorem isHermitian_structuralTensor (a : n → ℝ) : (structuralTensor a).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_structuralTensor a)

end StructuralTensorBasic

section InvariantsFintype

variable {n : Type*} [Fintype n]

/-- The trace of `a ⊗ a` is the squared Euclidean length `a ⬝ᵥ a`. -/
@[simp, grind =]
theorem trace_structuralTensor (a : n → ℝ) : (structuralTensor a).trace = dotProduct a a := by
  simp [Matrix.trace, dotProduct]

/-- Multiplication of `a ⊗ a` with itself satisfies `(a ⊗ a)² = (a ⬝ᵥ a) • (a ⊗ a)`. -/
theorem structuralTensor_mul_self (a : n → ℝ) :
    structuralTensor a * structuralTensor a = (dotProduct a a) • structuralTensor a := by
  ext i j
  simp only [Matrix.mul_apply, structuralTensor_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  calc ∑ k : n, a i * a k * (a k * a j)
      = ∑ k : n, (a k * a k) * (a i * a j) := Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k : n, a k * a k) * (a i * a j) := (Finset.sum_mul ..).symm

/-- For a unit fiber director `a ⬝ᵥ a = 1`, the structural tensor `a ⊗ a` is idempotent. -/
theorem structuralTensor_mul_self_of_unit {a : n → ℝ} (ha : dotProduct a a = 1) :
    structuralTensor a * structuralTensor a = structuralTensor a := by
  rw [structuralTensor_mul_self, ha, one_smul]

/-- Action of `a ⊗ a` on a vector `v` is `(a ⬝ᵥ v) • a`. -/
theorem structuralTensor_mulVec (a v : n → ℝ) :
    (structuralTensor a).mulVec v = (dotProduct a v) • a := by
  ext i
  simp only [mulVec, dotProduct, structuralTensor_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ k : n, a i * a k * v k
      = ∑ k : n, (a k * v k) * a i := Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k : n, a k * v k) * a i := (Finset.sum_mul ..).symm

/-- Quadratic form of the structural tensor: `v ⬝ᵥ (a ⊗ a) v = (a ⬝ᵥ v)²`. -/
theorem dotProduct_structuralTensor_mulVec (a v : n → ℝ) :
    dotProduct v ((structuralTensor a).mulVec v) = (dotProduct a v) ^ 2 := by
  rw [structuralTensor_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm v a, sq]

omit [Fintype n] in
/-- The structural tensor `a ⊗ a` is positive semidefinite. -/
theorem posSemidef_structuralTensor [Finite n] (a : n → ℝ) : (structuralTensor a).PosSemidef := by
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_structuralTensor a, fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_structuralTensor_mulVec]
  positivity

/-- Orthogonal conjugation transforms `a ⊗ a` into `(Q a) ⊗ (Q a)`. -/
theorem orthogonal_conj_structuralTensor (Q : Matrix n n ℝ) (a : n → ℝ) :
    Q * structuralTensor a * Qᵀ = structuralTensor (Q.mulVec a) := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, structuralTensor_apply, mulVec, dotProduct]
  calc ∑ k : n, (∑ l : n, Q i l * (a l * a k)) * Q j k
      = ∑ k : n, (∑ l : n, (Q i l * a l) * (Q j k * a k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l : n, ∑ k : n, (Q i l * a l) * (Q j k * a k) := Finset.sum_comm
    _ = (∑ l : n, Q i l * a l) * (∑ k : n, Q j k * a k) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum ..).symm

/-- First principal strain invariant `I₁(ε) = tr(ε)`. -/
def inv1 (ε : Matrix n n ℝ) : ℝ := ε.trace

/-- Second strain invariant `I₂(ε) = tr(ε²)`. -/
def inv2 (ε : Matrix n n ℝ) : ℝ := (ε * ε).trace

/-- Third strain invariant `I₃(ε) = tr(ε³)`. -/
def inv3 (ε : Matrix n n ℝ) : ℝ := (ε * ε * ε).trace

/-- Fourth (anisotropic) strain invariant `I₄(ε; M) = tr(ε M)`. -/
def inv4 (ε M : Matrix n n ℝ) : ℝ := (ε * M).trace

/-- Fifth (anisotropic) strain invariant `I₅(ε; M) = tr(ε² M)`. -/
def inv5 (ε M : Matrix n n ℝ) : ℝ := (ε * ε * M).trace

theorem inv1_def (ε : Matrix n n ℝ) : inv1 ε = ε.trace := by rfl
theorem inv2_def (ε : Matrix n n ℝ) : inv2 ε = (ε * ε).trace := by rfl
theorem inv3_def (ε : Matrix n n ℝ) : inv3 ε = (ε * ε * ε).trace := by rfl
theorem inv4_def (ε M : Matrix n n ℝ) : inv4 ε M = (ε * M).trace := by rfl
theorem inv5_def (ε M : Matrix n n ℝ) : inv5 ε M = (ε * ε * M).trace := by rfl

@[simp, grind =] theorem inv1_zero : inv1 (0 : Matrix n n ℝ) = 0 := by simp [inv1]
@[simp, grind =] theorem inv2_zero : inv2 (0 : Matrix n n ℝ) = 0 := by simp [inv2]
@[simp, grind =] theorem inv3_zero : inv3 (0 : Matrix n n ℝ) = 0 := by simp [inv3]
@[simp, grind =] theorem inv4_zero (M : Matrix n n ℝ) : inv4 (0 : Matrix n n ℝ) M = 0 := by
  simp [inv4]
@[simp, grind =] theorem inv5_zero (M : Matrix n n ℝ) : inv5 (0 : Matrix n n ℝ) M = 0 := by
  simp [inv5]

/-- For `M = a ⊗ a`, `I₄(ε; M)` equals the fiber quadratic stretch `aᵀ ε a`. -/
theorem inv4_structuralTensor (ε : Matrix n n ℝ) (a : n → ℝ) :
    inv4 ε (structuralTensor a) = dotProduct a (ε.mulVec a) := by
  simp only [inv4, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, structuralTensor_apply,
    mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- For symmetric `ε` and `M = a ⊗ a`, `I₅(ε; M) = ‖ε a‖² ≥ 0`. -/
theorem inv5_structuralTensor {ε : Matrix n n ℝ} (hε : ε.IsSymm) (a : n → ℝ) :
    inv5 ε (structuralTensor a) = dotProduct (ε.mulVec a) (ε.mulVec a) := by
  rw [inv5, ← inv4_def, inv4_structuralTensor, ← mulVec_mulVec]
  calc dotProduct a (ε.mulVec (ε.mulVec a))
      = dotProduct (a ᵥ* ε) (ε.mulVec a) := dotProduct_mulVec a ε (ε.mulVec a)
    _ = dotProduct (εᵀ.mulVec a) (ε.mulVec a) := by rw [mulVec_transpose]
    _ = dotProduct (ε.mulVec a) (ε.mulVec a) := by rw [hε.eq]

/-- For symmetric `ε`, `I₂(ε) = ∑ᵢ ∑ⱼ εᵢⱼ² ≥ 0`. -/
theorem inv2_nonneg_of_isSymm {ε : Matrix n n ℝ} (hε : ε.IsSymm) : 0 ≤ inv2 ε := by
  rw [inv2, Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [← hε.apply j i]
  exact mul_self_nonneg (ε i j)

/-- For symmetric `ε`, `I₂(ε) = 0 ↔ ε = 0`. -/
theorem inv2_eq_zero_iff_of_isSymm {ε : Matrix n n ℝ} (hε : ε.IsSymm) :
    inv2 ε = 0 ↔ ε = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsum : ∑ i : n, ∑ j : n, ε i j * ε i j = 0 := by
    simpa only [inv2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hε.apply _ _] using h
  ext i j
  have hi : ∑ k : n, ε i k * ε i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _).mp hsum i (Finset.mem_univ i)
  have hij : ε i j * ε i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_self_nonneg _).mp hi j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp hij

/-- For symmetric `ε` and `M = a ⊗ a`, `I₅(ε; M) ≥ 0`. -/
theorem inv5_structuralTensor_nonneg {ε : Matrix n n ℝ} (hε : ε.IsSymm) (a : n → ℝ) :
    0 ≤ inv5 ε (structuralTensor a) := by
  rw [inv5_structuralTensor hε]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

end InvariantsFintype

section InvariantsOrthogonal

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma orthogonal_transpose_mul {Q : Matrix n n ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) : Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff'.mp hQ)

/-- Orthogonal invariance of `I₁`. -/
theorem inv1_conj_orthogonal {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ)
    (ε : Matrix n n ℝ) : inv1 (Q * ε * Qᵀ) = inv1 ε := by
  rw [inv1, inv1, Matrix.trace_mul_cycle, orthogonal_transpose_mul hQ, Matrix.one_mul]

/-- Orthogonal invariance of `I₂`. -/
theorem inv2_conj_orthogonal {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ)
    (ε : Matrix n n ℝ) : inv2 (Q * ε * Qᵀ) = inv2 ε := by
  have hsq : (Q * ε * Qᵀ) * (Q * ε * Qᵀ) = Q * (ε * ε) * Qᵀ := by
    calc (Q * ε * Qᵀ) * (Q * ε * Qᵀ)
        = Q * ε * (Qᵀ * Q) * ε * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (ε * ε) * Qᵀ := by
          rw [orthogonal_transpose_mul hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [inv2, inv2, hsq, Matrix.trace_mul_cycle, orthogonal_transpose_mul hQ, Matrix.one_mul]

/-- Orthogonal invariance of `I₃`. -/
theorem inv3_conj_orthogonal {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ)
    (ε : Matrix n n ℝ) : inv3 (Q * ε * Qᵀ) = inv3 ε := by
  have hcb : (Q * ε * Qᵀ) * (Q * ε * Qᵀ) * (Q * ε * Qᵀ) = Q * (ε * ε * ε) * Qᵀ := by
    have hqt : Qᵀ * Q = 1 := orthogonal_transpose_mul hQ
    calc (Q * ε * Qᵀ) * (Q * ε * Qᵀ) * (Q * ε * Qᵀ)
        = Q * ε * (Qᵀ * Q) * ε * (Qᵀ * Q) * ε * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (ε * ε * ε) * Qᵀ := by
          rw [hqt, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [inv3, inv3, hcb, Matrix.trace_mul_cycle, orthogonal_transpose_mul hQ, Matrix.one_mul]

/-- Orthogonal invariance of `I₄` under simultaneous rotation of strain and structural tensor. -/
theorem inv4_conj_orthogonal {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ)
    (ε M : Matrix n n ℝ) : inv4 (Q * ε * Qᵀ) (Q * M * Qᵀ) = inv4 ε M := by
  have hmul : (Q * ε * Qᵀ) * (Q * M * Qᵀ) = Q * (ε * M) * Qᵀ := by
    calc (Q * ε * Qᵀ) * (Q * M * Qᵀ)
        = Q * ε * (Qᵀ * Q) * M * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (ε * M) * Qᵀ := by
          rw [orthogonal_transpose_mul hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [inv4, inv4, hmul, Matrix.trace_mul_cycle, orthogonal_transpose_mul hQ, Matrix.one_mul]

/-- Orthogonal invariance of `I₅` under simultaneous rotation of strain and structural tensor. -/
theorem inv5_conj_orthogonal {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ)
    (ε M : Matrix n n ℝ) : inv5 (Q * ε * Qᵀ) (Q * M * Qᵀ) = inv5 ε M := by
  have hmul : (Q * ε * Qᵀ) * (Q * ε * Qᵀ) * (Q * M * Qᵀ) = Q * (ε * ε * M) * Qᵀ := by
    have hqt : Qᵀ * Q = 1 := orthogonal_transpose_mul hQ
    calc (Q * ε * Qᵀ) * (Q * ε * Qᵀ) * (Q * M * Qᵀ)
        = Q * ε * (Qᵀ * Q) * ε * (Qᵀ * Q) * M * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (ε * ε * M) * Qᵀ := by
          rw [hqt, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [inv5, inv5, hmul, Matrix.trace_mul_cycle, orthogonal_transpose_mul hQ, Matrix.one_mul]

end InvariantsOrthogonal

/-! ### 2. Isotropic and Anisotropic Strain Energy Densities -/

section StrainEnergy

variable {n : Type*} [Fintype n]

/-- Isotropic elastic strain-energy density `Ψ^{iso}(ε) = (λ / 2) I₁(ε)² + μ I₂(ε)`. -/
def psiIso (lam mu : ℝ) (ε : Matrix n n ℝ) : ℝ :=
  (lam / 2) * (inv1 ε) ^ 2 + mu * inv2 ε

/-- Anisotropic fiber strain-energy density `Ψ^{aniso}(ε; M) = (1 / 2) χ I₄(ε; M)² + 2 Ξ I₅(ε; M)`.
-/
def psiAniso (chi xi : ℝ) (ε M : Matrix n n ℝ) : ℝ :=
  (1 / 2) * chi * (inv4 ε M) ^ 2 + 2 * xi * inv5 ε M

/-- Total effective transversely isotropic strain-energy density `Ψ = Ψ^{iso} + Ψ^{aniso}`. -/
def psiTotal (lam mu chi xi : ℝ) (ε M : Matrix n n ℝ) : ℝ :=
  psiIso lam mu ε + psiAniso chi xi ε M

theorem psiIso_def (lam mu : ℝ) (ε : Matrix n n ℝ) :
    psiIso lam mu ε = (lam / 2) * (inv1 ε) ^ 2 + mu * inv2 ε := by rfl

theorem psiAniso_def (chi xi : ℝ) (ε M : Matrix n n ℝ) :
    psiAniso chi xi ε M = (1 / 2) * chi * (inv4 ε M) ^ 2 + 2 * xi * inv5 ε M := by rfl

theorem psiTotal_def (lam mu chi xi : ℝ) (ε M : Matrix n n ℝ) :
    psiTotal lam mu chi xi ε M = psiIso lam mu ε + psiAniso chi xi ε M := by rfl

@[simp, grind =]
theorem psiIso_zero (lam mu : ℝ) : psiIso lam mu (0 : Matrix n n ℝ) = 0 := by simp [psiIso]

@[simp, grind =]
theorem psiAniso_zero (chi xi : ℝ) (M : Matrix n n ℝ) :
    psiAniso chi xi (0 : Matrix n n ℝ) M = 0 := by simp [psiAniso]

@[simp, grind =]
theorem psiTotal_zero (lam mu chi xi : ℝ) (M : Matrix n n ℝ) :
    psiTotal lam mu chi xi (0 : Matrix n n ℝ) M = 0 := by simp [psiTotal]

/-- Nonnegativity of `Ψ^{iso}` for symmetric strain and nonnegative Lamé moduli. -/
theorem psiIso_nonneg {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    {ε : Matrix n n ℝ} (hε : ε.IsSymm) : 0 ≤ psiIso lam mu ε := by
  rw [psiIso]
  have h2 := inv2_nonneg_of_isSymm hε
  positivity

/-- Nonnegativity of `Ψ^{aniso}` for symmetric strain, `M = a ⊗ a`, and `χ, Ξ ≥ 0`. -/
theorem psiAniso_structuralTensor_nonneg {chi xi : ℝ} (hchi : 0 ≤ chi) (hxi : 0 ≤ xi)
    {ε : Matrix n n ℝ} (hε : ε.IsSymm) (a : n → ℝ) :
    0 ≤ psiAniso chi xi ε (structuralTensor a) := by
  rw [psiAniso]
  have h5 := inv5_structuralTensor_nonneg hε a
  positivity

/-- Nonnegativity of `Ψ` for symmetric strain, `M = a ⊗ a`, and nonnegative moduli. -/
theorem psiTotal_structuralTensor_nonneg {lam mu chi xi : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hchi : 0 ≤ chi) (hxi : 0 ≤ xi)
    {ε : Matrix n n ℝ} (hε : ε.IsSymm) (a : n → ℝ) :
    0 ≤ psiTotal lam mu chi xi ε (structuralTensor a) :=
  add_nonneg (psiIso_nonneg hlam hmu hε) (psiAniso_structuralTensor_nonneg hchi hxi hε a)

/-- Coercivity lower bound `μ I₂(ε) ≤ Ψ(ε; a ⊗ a)` on symmetric strains. -/
theorem mu_mul_inv2_le_psiTotal {lam mu chi xi : ℝ}
    (hlam : 0 ≤ lam) (hchi : 0 ≤ chi) (hxi : 0 ≤ xi)
    {ε : Matrix n n ℝ} (hε : ε.IsSymm) (a : n → ℝ) :
    mu * inv2 ε ≤ psiTotal lam mu chi xi ε (structuralTensor a) := by
  rw [psiTotal, psiIso]
  have han := psiAniso_structuralTensor_nonneg hchi hxi hε a
  have hsq : 0 ≤ lam / 2 * (inv1 ε) ^ 2 := by positivity
  linarith

/-- Positive definiteness of `Ψ(ε; a ⊗ a)` on symmetric strains when `μ > 0` and `λ, χ, Ξ ≥ 0`. -/
theorem psiTotal_structuralTensor_eq_zero_iff {lam mu chi xi : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hchi : 0 ≤ chi) (hxi : 0 ≤ xi)
    {ε : Matrix n n ℝ} (hε : ε.IsSymm) (a : n → ℝ) :
    psiTotal lam mu chi xi ε (structuralTensor a) = 0 ↔ ε = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hle := mu_mul_inv2_le_psiTotal (mu := mu) hlam hchi hxi hε a
  have h2 := inv2_nonneg_of_isSymm hε
  have h2zero : inv2 ε = 0 := by nlinarith
  exact (inv2_eq_zero_iff_of_isSymm hε).mp h2zero

variable [DecidableEq n]

/-- Frame indifference of `Ψ^{iso}` under orthogonal transformations. -/
theorem psiIso_conj_orthogonal (lam mu : ℝ) {Q : Matrix n n ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (ε : Matrix n n ℝ) :
    psiIso lam mu (Q * ε * Qᵀ) = psiIso lam mu ε := by
  rw [psiIso, psiIso, inv1_conj_orthogonal hQ, inv2_conj_orthogonal hQ]

/-- Frame indifference of `Ψ^{aniso}` under simultaneous orthogonal transformation. -/
theorem psiAniso_conj_orthogonal (chi xi : ℝ) {Q : Matrix n n ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (ε M : Matrix n n ℝ) :
    psiAniso chi xi (Q * ε * Qᵀ) (Q * M * Qᵀ) = psiAniso chi xi ε M := by
  rw [psiAniso, psiAniso, inv4_conj_orthogonal hQ, inv5_conj_orthogonal hQ]

/-- Frame indifference of the total transversely isotropic strain energy `Ψ`. -/
theorem psiTotal_conj_orthogonal (lam mu chi xi : ℝ) {Q : Matrix n n ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (ε M : Matrix n n ℝ) :
    psiTotal lam mu chi xi (Q * ε * Qᵀ) (Q * M * Qᵀ) = psiTotal lam mu chi xi ε M := by
  rw [psiTotal, psiTotal, psiIso_conj_orthogonal lam mu hQ, psiAniso_conj_orthogonal chi xi hQ]

end StrainEnergy

/-! ### 3. Crack Surface Density, Macaulay Brackets, and Quadratic Degradation -/

section CrackSurfaceDensity

variable {n : Type*} [Fintype n]

/-- Isotropic crack surface density `γ_l^{iso}(d, ∇d) = (1 / (2l)) (1 - d)² + (l / 2) ‖∇d‖²`. -/
def gammaIso (l d : ℝ) (gradD : n → ℝ) : ℝ :=
  (1 / (2 * l)) * (1 - d) ^ 2 + (l / 2) * dotProduct gradD gradD

/-- Anisotropic fiber crack surface density `γ_l^{aniso}(∇d; M) = α (l / 2) (∇d · M · ∇d)`. -/
def gammaAniso (alpha l : ℝ) (gradD : n → ℝ) (M : Matrix n n ℝ) : ℝ :=
  alpha * (l / 2) * dotProduct gradD (M.mulVec gradD)

/-- Total anisotropic crack surface density `γ_l = γ_l^{iso} + γ_l^{aniso}`. -/
def gammaTotal (alpha l d : ℝ) (gradD : n → ℝ) (M : Matrix n n ℝ) : ℝ :=
  gammaIso l d gradD + gammaAniso alpha l gradD M

theorem gammaIso_def (l d : ℝ) (gradD : n → ℝ) :
    gammaIso l d gradD = (1 / (2 * l)) * (1 - d) ^ 2 + (l / 2) * dotProduct gradD gradD := by rfl

theorem gammaAniso_def (alpha l : ℝ) (gradD : n → ℝ) (M : Matrix n n ℝ) :
    gammaAniso alpha l gradD M = alpha * (l / 2) * dotProduct gradD (M.mulVec gradD) := by rfl

theorem gammaTotal_def (alpha l d : ℝ) (gradD : n → ℝ) (M : Matrix n n ℝ) :
    gammaTotal alpha l d gradD M = gammaIso l d gradD + gammaAniso alpha l gradD M := by rfl

/-- Setting `α = 0` recovers the purely isotropic crack surface density. -/
@[simp, grind =]
theorem gammaTotal_alpha_zero (l d : ℝ) (gradD : n → ℝ) (M : Matrix n n ℝ) :
    gammaTotal 0 l d gradD M = gammaIso l d gradD := by simp [gammaTotal, gammaAniso]

/-- For `M = a ⊗ a`, the anisotropic fracture density penalizes the directional derivative `a · ∇d`
quadratically: `γ_l^{aniso}(∇d; a ⊗ a) = α (l / 2) (a · ∇d)²`. -/
theorem gammaAniso_structuralTensor (alpha l : ℝ) (gradD a : n → ℝ) :
    gammaAniso alpha l gradD (structuralTensor a) = alpha * (l / 2) * (dotProduct a gradD) ^ 2 := by
  rw [gammaAniso, dotProduct_structuralTensor_mulVec]

/-- When `α > 0` and `l > 0`, `γ_l^{aniso}(∇d; a ⊗ a) = 0 ↔ a · ∇d = 0`. -/
theorem gammaAniso_structuralTensor_eq_zero_iff {alpha l : ℝ} (halpha : 0 < alpha) (hl : 0 < l)
    (gradD a : n → ℝ) :
    gammaAniso alpha l gradD (structuralTensor a) = 0 ↔ dotProduct a gradD = 0 := by
  rw [gammaAniso_structuralTensor]
  have hc : alpha * (l / 2) ≠ 0 := by positivity
  simp [hc]

/-- Nonnegativity of the total crack surface density for `l > 0`, `α ≥ 0`, and `M = a ⊗ a`. -/
theorem gammaTotal_structuralTensor_nonneg {alpha l : ℝ} (halpha : 0 ≤ alpha) (hl : 0 < l)
    (d : ℝ) (gradD a : n → ℝ) :
    0 ≤ gammaTotal alpha l d gradD (structuralTensor a) := by
  rw [gammaTotal, gammaIso, gammaAniso_structuralTensor]
  have hdot : 0 ≤ dotProduct gradD gradD := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  positivity

/-- Fiber-alignment penalty (`α → +∞`, Section 2.2): if `l > 0` and the total crack surface
density `γ_l(d, ∇d; a ⊗ a)` remains uniformly bounded above for all `α ≥ 0`, then the crack
gradient is orthogonal to the fiber director: `a · ∇d = 0`. -/
theorem dotProduct_eq_zero_of_gammaTotal_bdd {l : ℝ} (hl : 0 < l)
    (d : ℝ) (gradD a : n → ℝ)
    (hBdd : ∃ C : ℝ, ∀ alpha : ℝ, 0 ≤ alpha →
      gammaTotal alpha l d gradD (structuralTensor a) ≤ C) :
    dotProduct a gradD = 0 := by
  rcases hBdd with ⟨C, hC⟩
  by_contra hne
  have hsq : 0 < (l / 2) * (dotProduct a gradD) ^ 2 := mul_pos (half_pos hl) (sq_pos_of_ne_zero hne)
  let A : ℝ := max 0 ((C - gammaIso l d gradD + 1) / ((l / 2) * (dotProduct a gradD) ^ 2))
  have hA : 0 ≤ A := le_max_left 0 _
  have hle := hC A hA
  rw [gammaTotal, gammaAniso_structuralTensor] at hle
  have hdiv : (C - gammaIso l d gradD + 1) / ((l / 2) * (dotProduct a gradD) ^ 2) ≤ A :=
    le_max_right 0 _
  have hmul : C - gammaIso l d gradD + 1 ≤
      A * ((l / 2) * (dotProduct a gradD) ^ 2) :=
    (div_le_iff₀ hsq).mp hdiv
  linarith

variable [DecidableEq n]

/-- Orthogonal invariance of `γ_l^{iso}(d, Q ∇d) = γ_l^{iso}(d, ∇d)`. -/
theorem gammaIso_mulVec_orthogonal (l d : ℝ) {Q : Matrix n n ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (gradD : n → ℝ) :
    gammaIso l d (Q.mulVec gradD) = gammaIso l d gradD := by
  rw [gammaIso, gammaIso]
  have hdot : dotProduct (Q.mulVec gradD) (Q.mulVec gradD) = dotProduct gradD gradD := by
    rw [dotProduct_mulVec, vecMul_mulVec, orthogonal_transpose_mul hQ, vecMul_one]
  rw [hdot]

/-- Orthogonal invariance of `γ_l(d, Q ∇d; Q M Qᵀ) = γ_l(d, ∇d; M)`. -/
theorem gammaTotal_mulVec_orthogonal (alpha l d : ℝ) {Q : Matrix n n ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (gradD : n → ℝ) (M : Matrix n n ℝ) :
    gammaTotal alpha l d (Q.mulVec gradD) (Q * M * Qᵀ) = gammaTotal alpha l d gradD M := by
  rw [gammaTotal, gammaTotal, gammaIso_mulVec_orthogonal l d hQ, gammaAniso, gammaAniso]
  have hdot :
      dotProduct (Q.mulVec gradD) ((Q * M * Qᵀ).mulVec (Q.mulVec gradD)) =
        dotProduct gradD (M.mulVec gradD) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, orthogonal_transpose_mul hQ,
      Matrix.mul_one, ← mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec,
      orthogonal_transpose_mul hQ, vecMul_one]
  rw [hdot]

end CrackSurfaceDensity

section MacaulayAndDegradation

/-- Positive Macaulay bracket `⟨x⟩_+ = (x + |x|) / 2`. -/
def macaulayPos (x : ℝ) : ℝ := (x + |x|) / 2

/-- Negative Macaulay bracket `⟨x⟩_- = (x - |x|) / 2`. -/
def macaulayNeg (x : ℝ) : ℝ := (x - |x|) / 2

theorem macaulayPos_def (x : ℝ) : macaulayPos x = (x + |x|) / 2 := by rfl
theorem macaulayNeg_def (x : ℝ) : macaulayNeg x = (x - |x|) / 2 := by rfl

/-- `⟨x⟩_+ = max x 0`. -/
@[simp, grind =]
theorem macaulayPos_eq_max (x : ℝ) : macaulayPos x = max x 0 := by
  rw [macaulayPos, max_def]
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, ite_eq_left h]; ring
  · rw [abs_of_nonneg h]
    by_cases h0 : x = 0
    · subst h0; simp
    · rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne h (Ne.symm h0)))]; ring

/-- `⟨x⟩_- = min x 0`. -/
@[simp, grind =]
theorem macaulayNeg_eq_min (x : ℝ) : macaulayNeg x = min x 0 := by
  rw [macaulayNeg, min_def]
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, ite_eq_left h]; ring
  · rw [abs_of_nonneg h]
    by_cases h0 : x = 0
    · subst h0; simp
    · rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne h (Ne.symm h0)))]; ring

/-- Additive decomposition `⟨x⟩_+ + ⟨x⟩_- = x`. -/
@[grind =]
theorem macaulayPos_add_macaulayNeg (x : ℝ) : macaulayPos x + macaulayNeg x = x := by
  rw [macaulayPos, macaulayNeg]; ring

/-- Orthogonality of positive and negative Macaulay brackets: `⟨x⟩_+ · ⟨x⟩_- = 0`. -/
@[grind =]
theorem macaulayPos_mul_macaulayNeg (x : ℝ) : macaulayPos x * macaulayNeg x = 0 := by
  rw [macaulayPos_eq_max, macaulayNeg_eq_min]
  rcases le_total x 0 with h | h <;> simp [h]

/-- Nonnegativity of `⟨x⟩_+`. -/
theorem macaulayPos_nonneg (x : ℝ) : 0 ≤ macaulayPos x := by
  rw [macaulayPos_eq_max]; exact le_max_right x 0

/-- Nonpositivity of `⟨x⟩_-`. -/
theorem macaulayNeg_nonpos (x : ℝ) : macaulayNeg x ≤ 0 := by
  rw [macaulayNeg_eq_min]; exact min_le_right x 0

/-- Pythagorean identity `⟨x⟩_+² + ⟨x⟩_-² = x²`. -/
theorem sq_macaulayPos_add_sq_macaulayNeg (x : ℝ) :
    (macaulayPos x) ^ 2 + (macaulayNeg x) ^ 2 = x ^ 2 := by
  have h1 := macaulayPos_add_macaulayNeg x
  have h2 := macaulayPos_mul_macaulayNeg x
  calc (macaulayPos x) ^ 2 + (macaulayNeg x) ^ 2
      = (macaulayPos x + macaulayNeg x) ^ 2 - 2 * (macaulayPos x * macaulayNeg x) := by ring
    _ = x ^ 2 := by rw [h1, h2]; ring

/-- Quadratic phase-field degradation function `g(d_+) = (1 - κ) d_+² + κ`. -/
def degradation (kappa d : ℝ) : ℝ := (1 - kappa) * (macaulayPos d) ^ 2 + kappa

theorem degradation_def (kappa d : ℝ) :
    degradation kappa d = (1 - kappa) * (macaulayPos d) ^ 2 + kappa := by rfl

@[simp, grind =]
theorem degradation_zero (kappa : ℝ) : degradation kappa 0 = kappa := by simp [degradation]

@[simp, grind =]
theorem degradation_one (kappa : ℝ) : degradation kappa 1 = 1 := by simp [degradation]

/-- For nonpositive phase-field values `d ≤ 0`, `g(d_+) = κ`. -/
theorem degradation_of_nonpos (kappa : ℝ) {d : ℝ} (hd : d ≤ 0) :
    degradation kappa d = kappa := by simp [degradation, hd]

/-- Bounds `κ ≤ g(d_+) ≤ 1` for `κ ≤ 1` and `d ∈ [0, 1]`. -/
theorem degradation_bounds {kappa d : ℝ} (hk1 : kappa ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    kappa ≤ degradation kappa d ∧ degradation kappa d ≤ 1 := by
  rw [degradation, macaulayPos_eq_max, max_eq_left hd0]
  have hdsq1 : d ^ 2 ≤ 1 := by nlinarith
  exact ⟨by nlinarith [sq_nonneg d], by nlinarith⟩

/-- Monotonicity of the quadratic degradation function in `d` for `κ ≤ 1`. -/
theorem degradation_mono {kappa : ℝ} (hk1 : kappa ≤ 1) : Monotone (degradation kappa) := by
  intro d₁ d₂ h12
  rw [degradation, degradation]
  have hm : macaulayPos d₁ ≤ macaulayPos d₂ := by
    rw [macaulayPos_eq_max, macaulayPos_eq_max]
    exact max_le_max_right 0 h12
  have h0 : 0 ≤ macaulayPos d₁ := macaulayPos_nonneg d₁
  have hsq : (macaulayPos d₁) ^ 2 ≤ (macaulayPos d₂) ^ 2 := by nlinarith
  nlinarith

/-- Exact derivative of `t ↦ (macaulayPos t)²` everywhere on `ℝ`: `2 ⟨t⟩_+`. -/
theorem hasDerivAt_sq_macaulayPos (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (macaulayPos t) ^ 2) (2 * macaulayPos x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : (fun t : ℝ ↦ (macaulayPos t) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hx] with t ht
      simp [ht.le]
    simpa [hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [macaulayPos_eq_max, max_self, sq, mul_zero, zero_add, sub_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hmax_le : max h 0 ≤ |h| := max_le (le_abs_self h) (abs_nonneg h)
    have hmax_nn : 0 ≤ max h 0 := le_max_right h 0
    simp only [smul_zero, sub_zero]
    rw [abs_of_nonneg (mul_nonneg hmax_nn hmax_nn)]
    calc max h 0 * max h 0 ≤ |h| * |h| := mul_le_mul hmax_le hmax_le hmax_nn (abs_nonneg h)
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have heq : (fun t : ℝ ↦ (macaulayPos t) ^ 2) =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ 2 := by
      filter_upwards [eventually_gt_nhds hx] with t ht
      simp [ht.le]
    have hpow := (hasDerivAt_pow 2 x).congr_of_eventuallyEq heq
    simpa [hx.le, pow_one] using hpow

/-- Global `C¹` regularity of `t ↦ (max t 0)²` on `ℝ`. -/
theorem contDiff_sq_macaulayPos : ContDiff ℝ 1 (fun t : ℝ ↦ (macaulayPos t) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_sq_macaulayPos x).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ (macaulayPos t) ^ 2) = fun x ↦ 2 * max x 0 := by
    ext x
    simpa only [macaulayPos_eq_max] using (hasDerivAt_sq_macaulayPos x).deriv
  rw [hderiv]
  fun_prop

/-- Exact derivative of `t ↦ (macaulayNeg t)²` everywhere on `ℝ`: `2 ⟨t⟩_-`. -/
theorem hasDerivAt_sq_macaulayNeg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (macaulayNeg t) ^ 2) (2 * macaulayNeg x) x := by
  have heq : (fun t : ℝ ↦ (macaulayNeg t) ^ 2) = fun t : ℝ ↦ t ^ 2 - (macaulayPos t) ^ 2 := by
    ext t; linarith [sq_macaulayPos_add_sq_macaulayNeg t]
  rw [heq]
  have h := (hasDerivAt_pow 2 x).sub (hasDerivAt_sq_macaulayPos x)
  have hval : ((2 : ℕ) : ℝ) * x ^ (2 - 1) - 2 * macaulayPos x = 2 * macaulayNeg x := by
    have hadd := macaulayPos_add_macaulayNeg x
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linarith
  rwa [hval] at h

/-- Global `C¹` regularity of `t ↦ (min t 0)²` on `ℝ`. -/
theorem contDiff_sq_macaulayNeg : ContDiff ℝ 1 (fun t : ℝ ↦ (macaulayNeg t) ^ 2) := by
  have heq : (fun t : ℝ ↦ (macaulayNeg t) ^ 2) = fun t : ℝ ↦ t ^ 2 - (macaulayPos t) ^ 2 := by
    ext t; linarith [sq_macaulayPos_add_sq_macaulayNeg t]
  rw [heq]
  exact (contDiff_id.pow 2).sub contDiff_sq_macaulayPos

/-- Exact derivative of the quadratic degradation function `g(d_+)` everywhere on `ℝ`:
`g'(d_+) = 2 (1 - κ) d_+`. -/
theorem hasDerivAt_degradation (kappa d : ℝ) :
    HasDerivAt (degradation kappa) (2 * (1 - kappa) * macaulayPos d) d := by
  have h := ((hasDerivAt_sq_macaulayPos d).const_mul (1 - kappa)).add_const kappa
  have hval : (1 - kappa) * (2 * macaulayPos d) = 2 * (1 - kappa) * macaulayPos d := by ring
  rw [hval] at h
  exact h

end MacaulayAndDegradation

/-! ### 4. Spectral Tension–Compression Split, Bulk Work Density, and Constitutive Stresses -/

section Inv1Split

variable {n : Type*} [Fintype n]

/-- Positive volumetric invariant `I₁⁺(ε) = ⟨I₁(ε)⟩_+`. -/
def inv1Pos (ε : Matrix n n ℝ) : ℝ := macaulayPos (inv1 ε)

/-- Negative volumetric invariant `I₁⁻(ε) = ⟨I₁(ε)⟩_-`. -/
def inv1Neg (ε : Matrix n n ℝ) : ℝ := macaulayNeg (inv1 ε)

theorem inv1Pos_def (ε : Matrix n n ℝ) : inv1Pos ε = macaulayPos (inv1 ε) := by rfl
theorem inv1Neg_def (ε : Matrix n n ℝ) : inv1Neg ε = macaulayNeg (inv1 ε) := by rfl

/-- Anisotropic constitutive stress `σ^{aniso}(ε; M) = χ I₄(ε; M) M + 2 Ξ (ε M + M ε)`. -/
def sigmaAniso (chi xi : ℝ) (ε M : Matrix n n ℝ) : Matrix n n ℝ :=
  (chi * inv4 ε M) • M + (2 * xi) • (ε * M + M * ε)

theorem sigmaAniso_def (chi xi : ℝ) (ε M : Matrix n n ℝ) :
    sigmaAniso chi xi ε M = (chi * inv4 ε M) • M + (2 * xi) • (ε * M + M * ε) := by rfl

/-- Symmetry of `σ^{aniso}` when `ε` and `M` are symmetric. -/
theorem isSymm_sigmaAniso (chi xi : ℝ) {ε M : Matrix n n ℝ} (hε : ε.IsSymm) (hM : M.IsSymm) :
    (sigmaAniso chi xi ε M).IsSymm := by
  rw [sigmaAniso, IsSymm, transpose_add, transpose_smul, transpose_smul, transpose_add,
    transpose_mul, transpose_mul, hε.eq, hM.eq, add_comm (M * ε)]

/-- Euler homogeneity identity `σ^{aniso} : ε = 2 Ψ^{aniso}`. -/
theorem trace_sigmaAniso_mul (chi xi : ℝ) (ε M : Matrix n n ℝ) :
    (sigmaAniso chi xi ε M * ε).trace = 2 * psiAniso chi xi ε M := by
  rw [sigmaAniso, add_mul, smul_mul_assoc, smul_mul_assoc, add_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, smul_eq_mul]
  have h1 : (M * ε).trace = inv4 ε M := Matrix.trace_mul_comm M ε
  have h2 : (ε * M * ε).trace = inv5 ε M := by rw [inv5, Matrix.trace_mul_cycle]
  have h3 : (M * ε * ε).trace = inv5 ε M := by
    rw [inv5, Matrix.mul_assoc, Matrix.trace_mul_comm M (ε * ε)]
  rw [h1, h2, h3, psiAniso]
  ring

/-- Exact directional derivative of `Ψ^{aniso}` along any perturbation `δ`:
`d/dt|_{t=0} Ψ^{aniso}(ε + t δ; M) = σ^{aniso}(ε; M) : δ`. -/
theorem hasDerivAt_psiAniso (chi xi : ℝ) (ε δ M : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ ↦ psiAniso chi xi (ε + t • δ) M)
      ((sigmaAniso chi xi ε M * δ).trace) 0 := by
  have hfun : (fun t : ℝ ↦ psiAniso chi xi (ε + t • δ) M) =
      fun t : ℝ ↦ (1 / 2) * chi * ((ε * M).trace + t * (δ * M).trace) ^ 2 +
        2 * xi * ((ε * ε * M).trace + t * ((ε * M + M * ε) * δ).trace +
          t ^ 2 * (δ * δ * M).trace) := by
    ext t
    rw [psiAniso, inv4, inv5, add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
    have hmul : ((ε + t • δ) * (ε + t • δ) * M).trace =
        (ε * ε * M).trace + t * ((ε * M + M * ε) * δ).trace + t ^ 2 * (δ * δ * M).trace := by
      have hexp : (ε + t • δ) * (ε + t • δ) * M =
          ε * ε * M + t • (ε * δ * M + δ * ε * M) + (t ^ 2) • (δ * δ * M) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sq, smul_add]
        abel
      rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_add, smul_eq_mul, smul_eq_mul]
      have hc1 : (ε * δ * M).trace = (M * ε * δ).trace := by
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      have hc2 : (δ * ε * M).trace = (ε * M * δ).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm δ (ε * M)]
      rw [hc1, hc2, add_mul, Matrix.trace_add, add_comm (M * ε * δ).trace]
    rw [hmul]
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / 2) * chi * ((ε * M).trace + t * (δ * M).trace) ^ 2)
      ((1 / 2) * chi * (2 * ((ε * M).trace + 0 * (δ * M).trace) ^ 1 * (0 + 1 * (δ * M).trace)))
      0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (ε * M).trace + t * (δ * M).trace)
        (0 + 1 * (δ * M).trace) 0 :=
      (hasDerivAt_const 0 _).add ((hasDerivAt_id 0).mul_const _)
    exact (HasDerivAt.pow hlin 2).const_mul ((1 / 2) * chi)
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ 2 * xi * ((ε * ε * M).trace + t * ((ε * M + M * ε) * δ).trace +
        t ^ 2 * (δ * δ * M).trace))
      (2 * xi * ((0 + 1 * ((ε * M + M * ε) * δ).trace) +
        (2 * (0 : ℝ) ^ 1) * (δ * δ * M).trace)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (ε * ε * M).trace + t * ((ε * M + M * ε) * δ).trace)
        (0 + 1 * ((ε * M + M * ε) * δ).trace) 0 :=
      (hasDerivAt_const 0 _).add ((hasDerivAt_id 0).mul_const _)
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (δ * δ * M).trace)
        ((2 * (0 : ℝ) ^ 1) * (δ * δ * M).trace) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
    exact (hlin.add hsq).const_mul (2 * xi)
  have hsum := hd1.add hd2
  have hval :
      1 / 2 * chi * (2 * ((ε * M).trace + 0 * (δ * M).trace) ^ 1 * (0 + 1 * (δ * M).trace)) +
          2 * xi * (0 + 1 * ((ε * M + M * ε) * δ).trace + 2 * (0 : ℝ) ^ 1 * (δ * δ * M).trace) =
        (sigmaAniso chi xi ε M * δ).trace := by
    have hrhs : (sigmaAniso chi xi ε M * δ).trace =
        chi * (ε * M).trace * (δ * M).trace + 2 * xi * ((ε * M + M * ε) * δ).trace := by
      rw [sigmaAniso, add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, inv4,
        Matrix.trace_mul_comm M δ]
    rw [hrhs]
    ring
  rwa [hval] at hsum

end Inv1Split

section SpectralSplit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Tensile (positive semidefinite) spectral part `ε⁺ = ∑ ⟨εᵢ⟩_+ Nᵢ ⊗ Nᵢ` of a symmetric strain. -/
def strainPos {ε : Matrix n n ℝ} (hε : ε.IsHermitian) : Matrix n n ℝ :=
  hε.posSemidefPart

/-- Compressive (negative semidefinite) spectral part `ε⁻ = ∑ ⟨εᵢ⟩_- Nᵢ ⊗ Nᵢ` of a symmetric
strain. -/
def strainNeg {ε : Matrix n n ℝ} (hε : ε.IsHermitian) : Matrix n n ℝ :=
  -hε.neg.posSemidefPart

theorem strainPos_def {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    strainPos hε = hε.posSemidefPart := by rfl

theorem strainNeg_def {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    strainNeg hε = -hε.neg.posSemidefPart := by rfl

/-- Additive spectral decomposition `ε⁺ + ε⁻ = ε`. -/
theorem strainPos_add_strainNeg {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    strainPos hε + strainNeg hε = ε := by
  rw [strainPos, strainNeg, ← sub_eq_add_neg]
  exact hε.posSemidefPart_sub_neg

/-- Left orthogonality of tensile and compressive strain parts: `ε⁺ ε⁻ = 0`. -/
@[simp]
theorem strainPos_mul_strainNeg {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    strainPos hε * strainNeg hε = 0 := by
  rw [strainPos, strainNeg, Matrix.mul_neg, hε.posSemidefPart_mul_neg, neg_zero]

/-- Right orthogonality of compressive and tensile strain parts: `ε⁻ ε⁺ = 0`. -/
@[simp]
theorem strainNeg_mul_strainPos {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    strainNeg hε * strainPos hε = 0 := by
  rw [strainPos, strainNeg, Matrix.neg_mul, hε.neg_mul_posSemidefPart, neg_zero]

/-- The tensile strain part `ε⁺` is symmetric (Hermitian). -/
theorem isHermitian_strainPos {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    (strainPos hε).IsHermitian :=
  hε.isHermitian_posSemidefPart

/-- The compressive strain part `ε⁻` is symmetric (Hermitian). -/
theorem isHermitian_strainNeg {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    (strainNeg hε).IsHermitian :=
  hε.neg.isHermitian_posSemidefPart.neg

/-- `ε⁺` is positive semidefinite. -/
theorem posSemidef_strainPos {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    (strainPos hε).PosSemidef :=
  hε.posSemidef_posSemidefPart

/-- `-ε⁻` is positive semidefinite (i.e. `ε⁻` is negative semidefinite). -/
theorem posSemidef_neg_strainNeg {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    (-strainNeg hε).PosSemidef := by
  simpa [strainNeg] using hε.neg.posSemidef_posSemidefPart

/-- Exact continuous functional calculus representation `ε⁺ = cfc (fun t ↦ max t 0) ε`. -/
theorem strainPos_eq_cfc {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    strainPos hε = cfc (fun t : ℝ ↦ max t 0) ε :=
  hε.posSemidefPart_eq_cfc

/-- Exact continuous functional calculus representation `ε⁻ = cfc (fun t ↦ min t 0) ε`. -/
theorem strainNeg_eq_cfc {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    strainNeg hε = cfc (fun t : ℝ ↦ min t 0) ε := by
  have h1 : strainPos hε + strainNeg hε = ε := strainPos_add_strainNeg hε
  have h2 : cfc (fun t : ℝ ↦ max t 0) ε + cfc (fun t : ℝ ↦ min t 0) ε = ε := by
    rw [← cfc_add (a := ε) (hf := ε.finite_real_spectrum.continuousOn _)
      (hg := ε.finite_real_spectrum.continuousOn _)]
    have hfun : (fun t : ℝ ↦ max t 0 + min t 0) = fun t : ℝ ↦ t := by
      ext t; simp
    rw [hfun, cfc_id' ℝ ε]
  rw [strainPos_eq_cfc] at h1
  exact add_left_cancel (h1.trans h2.symm)

/-- Positive second strain invariant `I₂⁺(ε) = tr((ε⁺)²)`. -/
def inv2Pos {ε : Matrix n n ℝ} (hε : ε.IsHermitian) : ℝ := inv2 (strainPos hε)

/-- Negative second strain invariant `I₂⁻(ε) = tr((ε⁻)²)`. -/
def inv2Neg {ε : Matrix n n ℝ} (hε : ε.IsHermitian) : ℝ := inv2 (strainNeg hε)

theorem inv2Pos_def {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    inv2Pos hε = inv2 (strainPos hε) := by rfl

theorem inv2Neg_def {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    inv2Neg hε = inv2 (strainNeg hε) := by rfl

/-- Exact additivity of the second invariant under spectral tension–compression splitting:
`I₂⁺(ε) + I₂⁻(ε) = I₂(ε)`. -/
theorem inv2Pos_add_inv2Neg {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    inv2Pos hε + inv2Neg hε = inv2 ε := by
  rw [inv2Pos, inv2Neg, inv2, inv2, inv2, ← Matrix.trace_add]
  congr 1
  calc strainPos hε * strainPos hε + strainNeg hε * strainNeg hε
      = (strainPos hε + strainNeg hε) * (strainPos hε + strainNeg hε) := by
          rw [add_mul, mul_add, mul_add, strainPos_mul_strainNeg, strainNeg_mul_strainPos,
            add_zero, zero_add]
    _ = ε * ε := by rw [strainPos_add_strainNeg]

/-- Spectral trace representation `I₂⁺(ε) = tr(cfc (t ↦ ⟨t⟩_+²) ε)`. -/
theorem inv2Pos_eq_traceSpectralFun (ε : selfAdjoint (Matrix n n ℝ)) :
    inv2Pos (isHermitian_iff_isSelfAdjoint.mpr ε.2) =
      traceSpectralFun (fun t : ℝ ↦ (macaulayPos t) ^ 2) ε := by
  rw [inv2Pos, inv2, strainPos_eq_cfc, traceSpectralFun_def]
  congr 1
  rw [← cfc_mul (a := (ε : Matrix n n ℝ))
    (hf := (ε : Matrix n n ℝ).finite_real_spectrum.continuousOn _)
    (hg := (ε : Matrix n n ℝ).finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun t _ ↦ by simp [sq]

/-- Spectral trace representation `I₂⁻(ε) = tr(cfc (t ↦ ⟨t⟩_-²) ε)`. -/
theorem inv2Neg_eq_traceSpectralFun (ε : selfAdjoint (Matrix n n ℝ)) :
    inv2Neg (isHermitian_iff_isSelfAdjoint.mpr ε.2) =
      traceSpectralFun (fun t : ℝ ↦ (macaulayNeg t) ^ 2) ε := by
  rw [inv2Neg, inv2, strainNeg_eq_cfc, traceSpectralFun_def]
  congr 1
  rw [← cfc_mul (a := (ε : Matrix n n ℝ))
    (hf := (ε : Matrix n n ℝ).finite_real_spectrum.continuousOn _)
    (hg := (ε : Matrix n n ℝ).finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun t _ ↦ by simp [sq]

/-- Tensile isotropic strain-energy density `Ψ^{iso,+}(ε) = (λ / 2) (I₁⁺)² + μ I₂⁺`. -/
def psiIsoPos (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) : ℝ :=
  (lam / 2) * (inv1Pos ε) ^ 2 + mu * inv2Pos hε

/-- Compressive isotropic strain-energy density `Ψ^{iso,-}(ε) = (λ / 2) (I₁⁻)² + μ I₂⁻`. -/
def psiIsoNeg (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) : ℝ :=
  (lam / 2) * (inv1Neg ε) ^ 2 + mu * inv2Neg hε

theorem psiIsoPos_def (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    psiIsoPos lam mu hε = (lam / 2) * (inv1Pos ε) ^ 2 + mu * inv2Pos hε := by rfl

theorem psiIsoNeg_def (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    psiIsoNeg lam mu hε = (lam / 2) * (inv1Neg ε) ^ 2 + mu * inv2Neg hε := by rfl

/-- Exact tension–compression additive decomposition `Ψ^{iso,+}(ε) + Ψ^{iso,-}(ε) = Ψ^{iso}(ε)`. -/
theorem psiIsoPos_add_psiIsoNeg (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    psiIsoPos lam mu hε + psiIsoNeg lam mu hε = psiIso lam mu ε := by
  rw [psiIsoPos, psiIsoNeg, psiIso]
  have h1 : (inv1Pos ε) ^ 2 + (inv1Neg ε) ^ 2 = (inv1 ε) ^ 2 :=
    sq_macaulayPos_add_sq_macaulayNeg (inv1 ε)
  have h2 : inv2Pos hε + inv2Neg hε = inv2 ε := inv2Pos_add_inv2Neg hε
  calc lam / 2 * (inv1Pos ε) ^ 2 + mu * inv2Pos hε +
        (lam / 2 * (inv1Neg ε) ^ 2 + mu * inv2Neg hε)
      = lam / 2 * ((inv1Pos ε) ^ 2 + (inv1Neg ε) ^ 2) + mu * (inv2Pos hε + inv2Neg hε) := by ring
    _ = lam / 2 * (inv1 ε) ^ 2 + mu * inv2 ε := by rw [h1, h2]

/-- Nonnegativity of `Ψ^{iso,+}` for `λ, μ ≥ 0`. -/
theorem psiIsoPos_nonneg {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    {ε : Matrix n n ℝ} (hε : ε.IsHermitian) : 0 ≤ psiIsoPos lam mu hε := by
  rw [psiIsoPos]
  have h2 : 0 ≤ inv2Pos hε :=
    inv2_nonneg_of_isSymm (isHermitian_iff_isSymm.mp (isHermitian_strainPos hε))
  positivity

/-- Nonnegativity of `Ψ^{iso,-}` for `λ, μ ≥ 0`. -/
theorem psiIsoNeg_nonneg {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    {ε : Matrix n n ℝ} (hε : ε.IsHermitian) : 0 ≤ psiIsoNeg lam mu hε := by
  rw [psiIsoNeg]
  have h2 : 0 ≤ inv2Neg hε :=
    inv2_nonneg_of_isSymm (isHermitian_iff_isSymm.mp (isHermitian_strainNeg hε))
  positivity

/-- Fracturing bulk work density `w_bulk(ε, d; M) = g(d_+) (Ψ^{iso,+} + Ψ^{aniso}) + Ψ^{iso,-}`
degrading only tensile and fiber-anisotropic contributions while leaving compression undegraded. -/
def wBulk (lam mu chi xi kappa d : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian)
    (M : Matrix n n ℝ) : ℝ :=
  degradation kappa d * (psiIsoPos lam mu hε + psiAniso chi xi ε M) + psiIsoNeg lam mu hε

theorem wBulk_def (lam mu chi xi kappa d : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian)
    (M : Matrix n n ℝ) :
    wBulk lam mu chi xi kappa d hε M =
      degradation kappa d * (psiIsoPos lam mu hε + psiAniso chi xi ε M) +
        psiIsoNeg lam mu hε := by rfl

/-- At the unbroken state `d = 1`, `w_bulk` equals the full undamaged elastic strain energy `Ψ`. -/
theorem wBulk_one (lam mu chi xi kappa : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian)
    (M : Matrix n n ℝ) :
    wBulk lam mu chi xi kappa 1 hε M = psiTotal lam mu chi xi ε M := by
  rw [wBulk, degradation_one, one_mul, psiTotal, ← psiIsoPos_add_psiIsoNeg lam mu hε]
  ring

/-- At the fully fractured state `d = 0`, tensile and fiber energies are reduced by residual
stiffness `κ` while compressive isotropic energy remains undegraded. -/
theorem wBulk_zero (lam mu chi xi kappa : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian)
    (M : Matrix n n ℝ) :
    wBulk lam mu chi xi kappa 0 hε M =
      kappa * (psiIsoPos lam mu hε + psiAniso chi xi ε M) + psiIsoNeg lam mu hε := by
  rw [wBulk, degradation_zero]

/-- Degradation bound `w_bulk ≤ Ψ` for `κ ≤ 1`, `d ∈ [0, 1]`, nonnegative moduli, and `M = a ⊗ a`.
-/
theorem wBulk_le_psiTotal {lam mu chi xi kappa d : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hchi : 0 ≤ chi) (hxi : 0 ≤ xi)
    (hk1 : kappa ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {ε : Matrix n n ℝ} (hε : ε.IsHermitian) (a : n → ℝ) :
    wBulk lam mu chi xi kappa d hε (structuralTensor a) ≤
      psiTotal lam mu chi xi ε (structuralTensor a) := by
  rw [← wBulk_one lam mu chi xi kappa hε (structuralTensor a), wBulk, wBulk, degradation_one]
  have hg := (degradation_bounds hk1 hd0 hd1).2
  have hpos : 0 ≤ psiIsoPos lam mu hε + psiAniso chi xi ε (structuralTensor a) :=
    add_nonneg (psiIsoPos_nonneg hlam hmu hε)
      (psiAniso_structuralTensor_nonneg hchi hxi (isHermitian_iff_isSymm.mp hε) a)
  nlinarith

/-- Exact derivative of `w_bulk` with respect to the phase-field variable `d`:
`∂w_bulk/∂d = 2 (1 - κ) d_+ (Ψ^{iso,+} + Ψ^{aniso})`. -/
theorem hasDerivAt_wBulk_d (lam mu chi xi kappa d : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian)
    (M : Matrix n n ℝ) :
    HasDerivAt (fun s : ℝ ↦ wBulk lam mu chi xi kappa s hε M)
      (2 * (1 - kappa) * macaulayPos d * (psiIsoPos lam mu hε + psiAniso chi xi ε M)) d := by
  unfold wBulk
  exact ((hasDerivAt_degradation kappa d).mul_const _).add_const _

/-- Tensile isotropic constitutive stress `σ^{iso,+}(ε) = λ I₁⁺(ε) I + 2 μ ε⁺`. -/
def sigmaIsoPos (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) : Matrix n n ℝ :=
  (lam * inv1Pos ε) • (1 : Matrix n n ℝ) + (2 * mu) • strainPos hε

/-- Compressive isotropic constitutive stress `σ^{iso,-}(ε) = λ I₁⁻(ε) I + 2 μ ε⁻`. -/
def sigmaIsoNeg (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) : Matrix n n ℝ :=
  (lam * inv1Neg ε) • (1 : Matrix n n ℝ) + (2 * mu) • strainNeg hε

/-- Total degraded constitutive stress `σ(ε, d; M) = g(d_+)(σ^{iso,+} + σ^{aniso}) + σ^{iso,-}`. -/
def sigmaTotal (lam mu chi xi kappa d : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian)
    (M : Matrix n n ℝ) : Matrix n n ℝ :=
  degradation kappa d • (sigmaIsoPos lam mu hε + sigmaAniso chi xi ε M) + sigmaIsoNeg lam mu hε

/-- Linear undamaged transversely isotropic Hooke stress `σ(ε, 1; M)`. -/
def sigmaLinear (lam mu chi xi : ℝ) (ε M : Matrix n n ℝ) : Matrix n n ℝ :=
  (lam * inv1 ε) • (1 : Matrix n n ℝ) + (2 * mu) • ε + sigmaAniso chi xi ε M

theorem sigmaIsoPos_def (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    sigmaIsoPos lam mu hε =
      (lam * inv1Pos ε) • (1 : Matrix n n ℝ) + (2 * mu) • strainPos hε := by rfl

theorem sigmaIsoNeg_def (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    sigmaIsoNeg lam mu hε =
      (lam * inv1Neg ε) • (1 : Matrix n n ℝ) + (2 * mu) • strainNeg hε := by rfl

theorem sigmaTotal_def (lam mu chi xi kappa d : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian)
    (M : Matrix n n ℝ) :
    sigmaTotal lam mu chi xi kappa d hε M =
      degradation kappa d • (sigmaIsoPos lam mu hε + sigmaAniso chi xi ε M) +
        sigmaIsoNeg lam mu hε := by rfl

theorem sigmaLinear_def (lam mu chi xi : ℝ) (ε M : Matrix n n ℝ) :
    sigmaLinear lam mu chi xi ε M =
      (lam * inv1 ε) • (1 : Matrix n n ℝ) + (2 * mu) • ε + sigmaAniso chi xi ε M := by rfl

/-- Symmetry (Hermitianness) of `σ^{iso,+}`. -/
theorem isHermitian_sigmaIsoPos (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    (sigmaIsoPos lam mu hε).IsHermitian := by
  rw [sigmaIsoPos, isHermitian_iff_isSymm, IsSymm, transpose_add, transpose_smul, transpose_smul,
    transpose_one, (isHermitian_iff_isSymm.mp (isHermitian_strainPos hε)).eq]

/-- Symmetry (Hermitianness) of `σ^{iso,-}`. -/
theorem isHermitian_sigmaIsoNeg (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    (sigmaIsoNeg lam mu hε).IsHermitian := by
  rw [sigmaIsoNeg, isHermitian_iff_isSymm, IsSymm, transpose_add, transpose_smul, transpose_smul,
    transpose_one, (isHermitian_iff_isSymm.mp (isHermitian_strainNeg hε)).eq]

/-- Symmetry of `σ(ε, d; M)` for symmetric `ε` and `M`. -/
theorem isSymm_sigmaTotal (lam mu chi xi kappa d : ℝ) {ε M : Matrix n n ℝ}
    (hε : ε.IsHermitian) (hM : M.IsSymm) :
    (sigmaTotal lam mu chi xi kappa d hε M).IsSymm := by
  rw [sigmaTotal, IsSymm, transpose_add, transpose_smul, transpose_add,
    (isHermitian_iff_isSymm.mp (isHermitian_sigmaIsoPos lam mu hε)).eq,
    (isSymm_sigmaAniso chi xi (isHermitian_iff_isSymm.mp hε) hM).eq,
    (isHermitian_iff_isSymm.mp (isHermitian_sigmaIsoNeg lam mu hε)).eq]

/-- At the unbroken state `d = 1`, `σ(ε, 1; M)` reduces identically to the linear Hooke stress. -/
theorem sigmaTotal_one (lam mu chi xi kappa : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian)
    (M : Matrix n n ℝ) :
    sigmaTotal lam mu chi xi kappa 1 hε M = sigmaLinear lam mu chi xi ε M := by
  rw [sigmaTotal, degradation_one, one_smul, sigmaIsoPos, sigmaIsoNeg, sigmaLinear]
  have h1 : inv1Pos ε + inv1Neg ε = inv1 ε := macaulayPos_add_macaulayNeg (inv1 ε)
  have h2 : strainPos hε + strainNeg hε = ε := strainPos_add_strainNeg hε
  calc (lam * inv1Pos ε) • (1 : Matrix n n ℝ) + (2 * mu) • strainPos hε + sigmaAniso chi xi ε M +
        ((lam * inv1Neg ε) • 1 + (2 * mu) • strainNeg hε)
      = (lam * (inv1Pos ε + inv1Neg ε)) • (1 : Matrix n n ℝ) +
          (2 * mu) • (strainPos hε + strainNeg hε) + sigmaAniso chi xi ε M := by
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    _ = (lam * inv1 ε) • 1 + (2 * mu) • ε + sigmaAniso chi xi ε M := by rw [h1, h2]

/-- Euler homogeneity identity `σ^{iso,+} : ε = 2 Ψ^{iso,+}`. -/
theorem trace_sigmaIsoPos_mul (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    (sigmaIsoPos lam mu hε * ε).trace = 2 * psiIsoPos lam mu hε := by
  rw [sigmaIsoPos, add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have htr1 : inv1Pos ε * ε.trace = (inv1Pos ε) ^ 2 := by
    have hadd : inv1Pos ε + inv1Neg ε = ε.trace := macaulayPos_add_macaulayNeg (inv1 ε)
    have hmul : inv1Pos ε * inv1Neg ε = 0 := macaulayPos_mul_macaulayNeg (inv1 ε)
    rw [← hadd]; nlinarith
  have htr2 : (strainPos hε * ε).trace = inv2Pos hε := by
    calc (strainPos hε * ε).trace
        = (strainPos hε * (strainPos hε + strainNeg hε)).trace := by rw [strainPos_add_strainNeg]
      _ = inv2Pos hε := by rw [mul_add, strainPos_mul_strainNeg, add_zero, inv2Pos, inv2]
  rw [htr2, psiIsoPos]
  calc lam * inv1Pos ε * ε.trace + 2 * mu * inv2Pos hε
      = lam * (inv1Pos ε * ε.trace) + 2 * mu * inv2Pos hε := by ring
    _ = lam * (inv1Pos ε) ^ 2 + 2 * mu * inv2Pos hε := by rw [htr1]
    _ = 2 * (lam / 2 * (inv1Pos ε) ^ 2 + mu * inv2Pos hε) := by ring

/-- Euler homogeneity identity `σ^{iso,-} : ε = 2 Ψ^{iso,-}`. -/
theorem trace_sigmaIsoNeg_mul (lam mu : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian) :
    (sigmaIsoNeg lam mu hε * ε).trace = 2 * psiIsoNeg lam mu hε := by
  rw [sigmaIsoNeg, add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have htr1 : inv1Neg ε * ε.trace = (inv1Neg ε) ^ 2 := by
    have hadd : inv1Pos ε + inv1Neg ε = ε.trace := macaulayPos_add_macaulayNeg (inv1 ε)
    have hmul : inv1Pos ε * inv1Neg ε = 0 := macaulayPos_mul_macaulayNeg (inv1 ε)
    rw [← hadd]; nlinarith
  have htr2 : (strainNeg hε * ε).trace = inv2Neg hε := by
    calc (strainNeg hε * ε).trace
        = (strainNeg hε * (strainPos hε + strainNeg hε)).trace := by rw [strainPos_add_strainNeg]
      _ = inv2Neg hε := by rw [mul_add, strainNeg_mul_strainPos, zero_add, inv2Neg, inv2]
  rw [htr2, psiIsoNeg]
  calc lam * inv1Neg ε * ε.trace + 2 * mu * inv2Neg hε
      = lam * (inv1Neg ε * ε.trace) + 2 * mu * inv2Neg hε := by ring
    _ = lam * (inv1Neg ε) ^ 2 + 2 * mu * inv2Neg hε := by rw [htr1]
    _ = 2 * (lam / 2 * (inv1Neg ε) ^ 2 + mu * inv2Neg hε) := by ring

/-- Euler homogeneity identity for the degraded bulk stress: `σ(ε, d; M) : ε = 2 w_bulk(ε, d; M)`.
-/
theorem trace_sigmaTotal_mul (lam mu chi xi kappa d : ℝ) {ε : Matrix n n ℝ} (hε : ε.IsHermitian)
    (M : Matrix n n ℝ) :
    (sigmaTotal lam mu chi xi kappa d hε M * ε).trace = 2 * wBulk lam mu chi xi kappa d hε M := by
  rw [sigmaTotal, add_mul, smul_mul_assoc, add_mul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_add, smul_eq_mul, trace_sigmaIsoPos_mul, trace_sigmaAniso_mul,
    trace_sigmaIsoNeg_mul, wBulk]
  ring

/-- Identity connecting the phase-field Euler–Lagrange stress contraction to the tensile+anisotropic
energy: `(σ^{iso,+} + σ^{aniso}) : ε = 2 (Ψ^{iso,+} + Ψ^{aniso})`. -/
theorem trace_sigmaPos_add_sigmaAniso_mul (lam mu chi xi : ℝ) {ε : Matrix n n ℝ}
    (hε : ε.IsHermitian) (M : Matrix n n ℝ) :
    ((sigmaIsoPos lam mu hε + sigmaAniso chi xi ε M) * ε).trace =
      2 * (psiIsoPos lam mu hε + psiAniso chi xi ε M) := by
  rw [add_mul, Matrix.trace_add, trace_sigmaIsoPos_mul, trace_sigmaAniso_mul]
  ring

/-- Exact directional derivative of `Ψ^{iso}` along any perturbation `δ`:
`d/dt|_{t=0} Ψ^{iso}(ε + t δ) = (λ I₁(ε) I + 2 μ ε) : δ`. -/
theorem hasDerivAt_psiIso (lam mu : ℝ) (ε δ : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ ↦ psiIso lam mu (ε + t • δ))
      ((((lam * inv1 ε) • (1 : Matrix n n ℝ) + (2 * mu) • ε) * δ).trace) 0 := by
  have hfun : (fun t : ℝ ↦ psiIso lam mu (ε + t • δ)) =
      fun t : ℝ ↦ (lam / 2) * (ε.trace + t * δ.trace) ^ 2 +
        mu * ((ε * ε).trace + 2 * t * (ε * δ).trace + t ^ 2 * (δ * δ).trace) := by
    ext t
    rw [psiIso, inv1, inv2, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hmul : ((ε + t • δ) * (ε + t • δ)).trace =
        (ε * ε).trace + 2 * t * (ε * δ).trace + t ^ 2 * (δ * δ).trace := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm δ ε]
      simp only [smul_eq_mul]; ring
    rw [hmul]
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (lam / 2) * (ε.trace + t * δ.trace) ^ 2)
      ((lam / 2) * (2 * (ε.trace + 0 * δ.trace) ^ 1 * (0 + 1 * δ.trace))) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ε.trace + t * δ.trace) (0 + 1 * δ.trace) 0 :=
      (hasDerivAt_const 0 ε.trace).add ((hasDerivAt_id 0).mul_const δ.trace)
    exact (HasDerivAt.pow hlin 2).const_mul (lam / 2)
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ mu * ((ε * ε).trace + 2 * t * (ε * δ).trace + t ^ 2 * (δ * δ).trace))
      (mu * ((0 + (2 * 1) * (ε * δ).trace) + (2 * (0 : ℝ) ^ 1) * (δ * δ).trace)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (ε * ε).trace + 2 * t * (ε * δ).trace)
        (0 + (2 * 1) * (ε * δ).trace) 0 :=
      (hasDerivAt_const 0 _).add (((hasDerivAt_id 0).const_mul 2).mul_const _)
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (δ * δ).trace)
        ((2 * (0 : ℝ) ^ 1) * (δ * δ).trace) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).mul_const (δ * δ).trace
    exact (hlin.add hsq).const_mul mu
  have hsum := hd1.add hd2
  have hval :
      lam / 2 * (2 * (ε.trace + 0 * δ.trace) ^ 1 * (0 + 1 * δ.trace)) +
          mu * (0 + 2 * 1 * (ε * δ).trace + 2 * (0 : ℝ) ^ 1 * (δ * δ).trace) =
        (((lam * inv1 ε) • (1 : Matrix n n ℝ) + (2 * mu) • ε) * δ).trace := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, inv1]
    ring
  rwa [hval] at hsum

/-- Exact directional derivative of the tensile isotropic strain-energy density `Ψ^{iso,+}` on
symmetric matrices: `d/dt|_{t=0} Ψ^{iso,+}(ε + t δ) = σ^{iso,+}(ε) : δ` for every symmetric `ε`
and symmetric `δ` (including degenerate / zero-eigenvalue strains). -/
theorem hasDerivAt_psiIsoPos (lam mu : ℝ) (ε δ : selfAdjoint (Matrix n n ℝ)) :
    HasDerivAt
      (fun t : ℝ ↦ psiIsoPos lam mu (isHermitian_iff_isSelfAdjoint.mpr (ε + t • δ).2))
      ((sigmaIsoPos lam mu (isHermitian_iff_isSelfAdjoint.mpr ε.2) * (δ : Matrix n n ℝ)).trace)
      0 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hfun : (fun t : ℝ ↦ psiIsoPos lam mu (isHermitian_iff_isSelfAdjoint.mpr (ε + t • δ).2)) =
      fun t : ℝ ↦ (lam / 2) * (macaulayPos ((ε : Matrix n n ℝ).trace +
          t * (δ : Matrix n n ℝ).trace)) ^ 2 +
        mu * traceSpectralFun (fun s : ℝ ↦ (macaulayPos s) ^ 2) (ε + t • δ) := by
    ext t
    rw [psiIsoPos, inv2Pos_eq_traceSpectralFun (ε + t • δ), inv1Pos, inv1]
    simp only [AddSubgroup.coe_add, selfAdjoint.val_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
  rw [hfun]
  have h1 : HasDerivAt
      (fun t : ℝ ↦ (lam / 2) * (macaulayPos ((ε : Matrix n n ℝ).trace +
        t * (δ : Matrix n n ℝ).trace)) ^ 2)
      ((lam / 2) * ((2 * macaulayPos ((ε : Matrix n n ℝ).trace)) * (δ : Matrix n n ℝ).trace))
      0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (ε : Matrix n n ℝ).trace + t * (δ : Matrix n n ℝ).trace)
        (0 + 1 * (δ : Matrix n n ℝ).trace) 0 :=
      (hasDerivAt_const (0 : ℝ) (ε : Matrix n n ℝ).trace).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (δ : Matrix n n ℝ).trace)
    have hcomp : HasDerivAt
        (fun t : ℝ ↦ (macaulayPos ((ε : Matrix n n ℝ).trace + t * (δ : Matrix n n ℝ).trace)) ^ 2)
        (2 * macaulayPos ((ε : Matrix n n ℝ).trace + 0 * (δ : Matrix n n ℝ).trace) *
          (0 + 1 * (δ : Matrix n n ℝ).trace)) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ)
        (hasDerivAt_sq_macaulayPos ((ε : Matrix n n ℝ).trace + 0 * (δ : Matrix n n ℝ).trace)) hlin
      simpa only [Function.comp_def] using hc
    have hmul := hcomp.const_mul (lam / 2)
    have hval1 : lam / 2 * (2 * macaulayPos ((ε : Matrix n n ℝ).trace +
        0 * (δ : Matrix n n ℝ).trace) * (0 + 1 * (δ : Matrix n n ℝ).trace)) =
        lam / 2 * (2 * macaulayPos (ε : Matrix n n ℝ).trace * (δ : Matrix n n ℝ).trace) := by
      ring_nf
    rwa [hval1] at hmul
  have hpath : HasDerivAt (fun t : ℝ ↦ ε + t • δ) δ 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ ε + t • δ) (0 + (1 : ℝ) • δ) 0 :=
      (hasDerivAt_const (0 : ℝ) ε).add ((hasDerivAt_id (0 : ℝ)).smul_const δ)
    simpa only [zero_add, one_smul] using h0
  have hpath0 : (fun t : ℝ ↦ ε + t • δ) 0 = ε := by simp
  have hspecF := hasFDerivAt_traceSpectralFun (ι := n) (𝕜 := ℝ) contDiff_sq_macaulayPos ε
  rw [← hpath0] at hspecF
  have h2_raw : HasDerivAt
      (fun t : ℝ ↦ traceSpectralFun (fun s : ℝ ↦ (macaulayPos s) ^ 2) (ε + t • δ))
      (traceSpectralGradCLM (fun s : ℝ ↦ (macaulayPos s) ^ 2) ε δ) 0 := by
    have h := hspecF.comp_hasDerivAt 0 hpath
    simpa only [Function.comp_def, hpath0] using h
  have h2 : HasDerivAt
      (fun t : ℝ ↦ mu * traceSpectralFun (fun s : ℝ ↦ (macaulayPos s) ^ 2) (ε + t • δ))
      (mu * traceSpectralGradCLM (fun s : ℝ ↦ (macaulayPos s) ^ 2) ε δ) 0 :=
    h2_raw.const_mul mu
  have hsum := h1.add h2
  have hderiv_fn : deriv (fun s : ℝ ↦ (macaulayPos s) ^ 2) = fun s : ℝ ↦ 2 * max s 0 := by
    ext s
    simpa only [macaulayPos_eq_max] using (hasDerivAt_sq_macaulayPos s).deriv
  have hcfc : cfc (deriv (fun s : ℝ ↦ (macaulayPos s) ^ 2)) (ε : Matrix n n ℝ) =
      (2 : ℝ) • strainPos (isHermitian_iff_isSelfAdjoint.mpr ε.2) := by
    rw [hderiv_fn, strainPos_eq_cfc]
    simpa only [smul_eq_mul] using
      (cfc_const_mul (2 : ℝ) (fun s : ℝ ↦ max s 0) (ε : Matrix n n ℝ))
  have hval :
      lam / 2 * (2 * macaulayPos (ε : Matrix n n ℝ).trace * (δ : Matrix n n ℝ).trace) +
          mu * traceSpectralGradCLM (fun s : ℝ ↦ (macaulayPos s) ^ 2) ε δ =
        (sigmaIsoPos lam mu (isHermitian_iff_isSelfAdjoint.mpr ε.2) *
          (δ : Matrix n n ℝ)).trace := by
    rw [traceSpectralGradCLM_apply, hcfc, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
      sigmaIsoPos, add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, inv1Pos, inv1]
    ring
  rwa [hval] at hsum

/-- Exact directional derivative of the compressive isotropic strain-energy density `Ψ^{iso,-}` on
symmetric matrices: `d/dt|_{t=0} Ψ^{iso,-}(ε + t δ) = σ^{iso,-}(ε) : δ`. -/
theorem hasDerivAt_psiIsoNeg (lam mu : ℝ) (ε δ : selfAdjoint (Matrix n n ℝ)) :
    HasDerivAt
      (fun t : ℝ ↦ psiIsoNeg lam mu (isHermitian_iff_isSelfAdjoint.mpr (ε + t • δ).2))
      ((sigmaIsoNeg lam mu (isHermitian_iff_isSelfAdjoint.mpr ε.2) * (δ : Matrix n n ℝ)).trace)
      0 := by
  have hfun : (fun t : ℝ ↦ psiIsoNeg lam mu (isHermitian_iff_isSelfAdjoint.mpr (ε + t • δ).2)) =
      fun t : ℝ ↦ psiIso lam mu ((ε : Matrix n n ℝ) + t • (δ : Matrix n n ℝ)) -
        psiIsoPos lam mu (isHermitian_iff_isSelfAdjoint.mpr (ε + t • δ).2) := by
    ext t
    have hsplit := psiIsoPos_add_psiIsoNeg lam mu (isHermitian_iff_isSelfAdjoint.mpr (ε + t • δ).2)
    simp only [AddSubgroup.coe_add, selfAdjoint.val_smul] at hsplit ⊢
    linarith
  rw [hfun]
  have hsub := (hasDerivAt_psiIso lam mu (ε : Matrix n n ℝ) (δ : Matrix n n ℝ)).sub
    (hasDerivAt_psiIsoPos lam mu ε δ)
  have hval :
      (((lam * inv1 (ε : Matrix n n ℝ)) • (1 : Matrix n n ℝ) +
          (2 * mu) • (ε : Matrix n n ℝ)) * (δ : Matrix n n ℝ)).trace -
          (sigmaIsoPos lam mu (isHermitian_iff_isSelfAdjoint.mpr ε.2) * (δ : Matrix n n ℝ)).trace =
        (sigmaIsoNeg lam mu (isHermitian_iff_isSelfAdjoint.mpr ε.2) *
          (δ : Matrix n n ℝ)).trace := by
    set hε := isHermitian_iff_isSelfAdjoint.mpr ε.2
    have h1 : inv1Pos (ε : Matrix n n ℝ) + inv1Neg (ε : Matrix n n ℝ) =
        inv1 (ε : Matrix n n ℝ) :=
      macaulayPos_add_macaulayNeg (inv1 (ε : Matrix n n ℝ))
    have h2 : strainPos hε + strainNeg hε = (ε : Matrix n n ℝ) := strainPos_add_strainNeg hε
    rw [sigmaIsoPos, sigmaIsoNeg, ← Matrix.trace_sub, ← sub_mul]
    congr 1
    congr 1
    ext i j
    have h2ij : strainPos hε i j + strainNeg hε i j = (ε : Matrix n n ℝ) i j := by
      simpa [Matrix.add_apply] using congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← h1, ← h2ij]
    ring
  rwa [hval] at hsub

/-- Exact constitutive stress–strain derivative `∂w_bulk/∂ε = σ(ε, d; M)` along any symmetric
perturbation `δ`: `d/dt|_{t=0} w_bulk(ε + t δ, d; M) = σ(ε, d; M) : δ`. -/
theorem hasDerivAt_wBulk_strain (lam mu chi xi kappa d : ℝ)
    (ε δ : selfAdjoint (Matrix n n ℝ)) (M : Matrix n n ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ wBulk lam mu chi xi kappa d
        (isHermitian_iff_isSelfAdjoint.mpr (ε + t • δ).2) M)
      ((sigmaTotal lam mu chi xi kappa d
        (isHermitian_iff_isSelfAdjoint.mpr ε.2) M * (δ : Matrix n n ℝ)).trace)
      0 := by
  have h1 := hasDerivAt_psiIsoPos lam mu ε δ
  have h2 : HasDerivAt
      (fun t : ℝ ↦ psiAniso chi xi ((ε + t • δ : selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) M)
      ((sigmaAniso chi xi (ε : Matrix n n ℝ) M * (δ : Matrix n n ℝ)).trace) 0 := by
    simpa only [AddSubgroup.coe_add, selfAdjoint.val_smul] using
      hasDerivAt_psiAniso chi xi (ε : Matrix n n ℝ) (δ : Matrix n n ℝ) M
  have h3 := hasDerivAt_psiIsoNeg lam mu ε δ
  have hcomb : HasDerivAt
      (fun t : ℝ ↦ degradation kappa d *
        (psiIsoPos lam mu (isHermitian_iff_isSelfAdjoint.mpr (ε + t • δ).2) +
          psiAniso chi xi ((ε + t • δ : selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) M) +
        psiIsoNeg lam mu (isHermitian_iff_isSelfAdjoint.mpr (ε + t • δ).2))
      (degradation kappa d *
          ((sigmaIsoPos lam mu (isHermitian_iff_isSelfAdjoint.mpr ε.2) * (δ : Matrix n n ℝ)).trace +
            (sigmaAniso chi xi (ε : Matrix n n ℝ) M * (δ : Matrix n n ℝ)).trace) +
          (sigmaIsoNeg lam mu (isHermitian_iff_isSelfAdjoint.mpr ε.2) * (δ : Matrix n n ℝ)).trace)
      0 := ((h1.add h2).const_mul (degradation kappa d)).add h3
  have hval :
      degradation kappa d *
          ((sigmaIsoPos lam mu (isHermitian_iff_isSelfAdjoint.mpr ε.2) * (δ : Matrix n n ℝ)).trace +
            (sigmaAniso chi xi (ε : Matrix n n ℝ) M * (δ : Matrix n n ℝ)).trace) +
          (sigmaIsoNeg lam mu (isHermitian_iff_isSelfAdjoint.mpr ε.2) * (δ : Matrix n n ℝ)).trace =
        (sigmaTotal lam mu chi xi kappa d (isHermitian_iff_isSelfAdjoint.mpr ε.2) M *
          (δ : Matrix n n ℝ)).trace := by
    rw [sigmaTotal, add_mul, smul_mul_assoc, add_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_add, smul_eq_mul]
  rw [hval] at hcomb
  exact hcomb

end SpectralSplit

/-! ### 5. Concrete Planar (`Fin 2`) Intended-Domain Witness -/

section PlanarWitness

/-- Concrete `Fin 2` non-vacuity witness with the material parameters of the transversely isotropic
single-edge-notched tension benchmark (`λ = 121.15`, `μ = 80.77`, `χ = 50`, `Ξ = 0`, `α = 50`,
`φ = π / 6`, and an indefinite planar strain tensor having both tensile and compressive parts). -/
theorem exists_planar_transverselyIsotropic_witness :
    ∃ (a : Fin 2 → ℝ) (ε : Matrix (Fin 2) (Fin 2) ℝ) (hε : ε.IsHermitian),
      dotProduct a a = 1 ∧
      strainPos hε ≠ 0 ∧
      strainNeg hε ≠ 0 ∧
      psiIsoPos 121.15 80.77 hε + psiIsoNeg 121.15 80.77 hε = psiIso 121.15 80.77 ε ∧
      0 < psiTotal 121.15 80.77 50 0 ε (structuralTensor a) := by
  let a : Fin 2 → ℝ := ![Real.cos (Real.pi / 6), Real.sin (Real.pi / 6)]
  let ε : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -2]
  have hε : ε.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    exact Matrix.isSymm_diagonal _
  refine ⟨a, ε, hε, ?_, ?_, ?_, psiIsoPos_add_psiIsoNeg 121.15 80.77 hε, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one, ← sq]
    exact Real.cos_sq_add_sin_sq (Real.pi / 6)
  · intro hzero
    have hdiag := hε.posSemidefPart_diagonal ![1, -2]
    have h00 : strainPos hε 0 0 = 1 := by
      rw [strainPos_def, hdiag]; simp
    rw [hzero] at h00
    norm_num at h00
  · intro hzero
    have hneg_diag : -ε = Matrix.diagonal ![-1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ε]
    have hnegH : (Matrix.diagonal ![-1, 2] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
      rw [isHermitian_iff_isSymm]; exact Matrix.isSymm_diagonal _
    have hpos : hε.neg.posSemidefPart = Matrix.diagonal ![0, 2] := by
      have h1 : hε.neg.posSemidefPart = hnegH.posSemidefPart := by
        simp only [IsHermitian.posSemidefPart_eq_cfc, hneg_diag]
      rw [h1, hnegH.posSemidefPart_diagonal ![-1, 2]]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    have h11 : strainNeg hε 1 1 = -2 := by
      rw [strainNeg_def, hpos]; simp
    rw [hzero] at h11
    norm_num at h11
  · have hne : ε ≠ 0 := by
      intro h0
      have h00 : ε 0 0 = 0 := by rw [h0]; rfl
      simp [ε] at h00
    have hnn := psiTotal_structuralTensor_nonneg (lam := 121.15) (mu := 80.77) (chi := 50)
      (xi := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (isHermitian_iff_isSymm.mp hε) a
    have hne0 : psiTotal 121.15 80.77 50 0 ε (structuralTensor a) ≠ 0 := by
      intro hzero
      exact hne ((psiTotal_structuralTensor_eq_zero_iff (lam := 121.15) (mu := 80.77) (chi := 50)
        (xi := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (isHermitian_iff_isSymm.mp hε) a).mp hzero)
    exact lt_of_le_of_ne hnn hne0.symm

end PlanarWitness

end Papers.arxiv_1905_07519

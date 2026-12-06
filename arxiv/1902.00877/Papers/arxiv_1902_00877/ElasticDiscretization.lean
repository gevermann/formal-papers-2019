module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vittorio Latorre, "Topology Optimization with Bilevel Knapsack: An Efficient 51 Lines MATLAB Code",
arXiv:1902.00877 (v1), https://arxiv.org/abs/1902.00877v1. Original paper copyright (c) 2019
Vittorio Latorre, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuum Potential Energy, Structured Meshes, and $Q_1$ Plane-Stress Discretization

Continuum-to-discrete linear elasticity infrastructure for topology optimization on structured 2D
and 3D rectangular meshes: continuum total potential energy (`jacobianMat`,
`continuumPotentialEnergy`) and Hooke specialization; 2D/3D mesh dimensions (`elemCount2D`,
`dofCount2D`, `elemCount3D`, `dofCount3D`), rectangular cells, Lebesgue volumes, and binary
piecewise-constant densities (`piecewiseDensity2D`); finite-element stiffness assembly
(`elemDisp`, `elemStrainEnergy`, `assembledStiffness`, `discretePotentialEnergy`); and the 4-node
plane-stress $Q_1$ bilinear element (`planeStressMatrix`, `q1RefShape`, `q1InterpMatrix`,
`q1StrainMatrix`, `q1ElemStiffness`, rigid-body kernel, vertical reflection `q1ReflectY`,
column-major `q1LocalToGlobal2D`, and continuum-to-discrete potential energy reduction).

## Main declarations

- **Continuum**: `Papers.arxiv_1902_00877.jacobianMat`,
  `Papers.arxiv_1902_00877.continuumPotentialEnergy`,
  `Papers.arxiv_1902_00877.continuumPotentialEnergy_zero_bodyForce`,
  `Papers.arxiv_1902_00877.continuumPotentialEnergy_zero_density`,
  `Papers.arxiv_1902_00877.hookeStoredEnergy_infinitesimalStrain_jacobianMat`,
  `Papers.arxiv_1902_00877.continuumPotentialEnergy_hooke`.
- **Meshes**: `Papers.arxiv_1902_00877.elemCount2D`, `Papers.arxiv_1902_00877.dofCount2D`,
  `Papers.arxiv_1902_00877.elemCount3D`, `Papers.arxiv_1902_00877.dofCount3D`,
  `Papers.arxiv_1902_00877.elemCount2D_lt_dofCount2D`,
  `Papers.arxiv_1902_00877.elemCount2D_ne_dofCount2D`,
  `Papers.arxiv_1902_00877.elemCount3D_lt_dofCount3D`,
  `Papers.arxiv_1902_00877.elemCount3D_ne_dofCount3D`, `Papers.arxiv_1902_00877.meshCell2D`,
  `Papers.arxiv_1902_00877.meshOpenCell2D`, `Papers.arxiv_1902_00877.meshDomain2D`,
  `Papers.arxiv_1902_00877.meshCell3D`, `Papers.arxiv_1902_00877.meshDomain3D`,
  `Papers.arxiv_1902_00877.iUnion_meshCell2D_eq_meshDomain2D`,
  `Papers.arxiv_1902_00877.iUnion_meshCell3D_eq_meshDomain3D`,
  `Papers.arxiv_1902_00877.aeDisjoint_meshCell2D`,
  `Papers.arxiv_1902_00877.aeDisjoint_meshCell3D`,
  `Papers.arxiv_1902_00877.volume_real_meshCell2D`,
  `Papers.arxiv_1902_00877.volume_real_meshCell2D_unit`,
  `Papers.arxiv_1902_00877.volume_real_meshCell3D`,
  `Papers.arxiv_1902_00877.volume_real_meshCell3D_unit`,
  `Papers.arxiv_1902_00877.piecewiseDensity2D`,
  `Papers.arxiv_1902_00877.isBinary_piecewiseDensity2D`,
  `Papers.arxiv_1902_00877.integral_piecewiseDensity2D_eq_sum`.
- **Assembly**: `Papers.arxiv_1902_00877.elemDisp`, `Papers.arxiv_1902_00877.elemStrainEnergy`,
  `Papers.arxiv_1902_00877.assembledStiffness`,
  `Papers.arxiv_1902_00877.discretePotentialEnergy`,
  `Papers.arxiv_1902_00877.dotProduct_assembledStiffness_mulVec`,
  `Papers.arxiv_1902_00877.quad_assembledStiffness_eq_sum`,
  `Papers.arxiv_1902_00877.isSymm_assembledStiffness`,
  `Papers.arxiv_1902_00877.posSemidef_assembledStiffness`,
  `Papers.arxiv_1902_00877.elemStrainEnergy_nonneg`,
  `Papers.arxiv_1902_00877.elemStrainEnergy_eq_zero_iff`.
- **$Q_1$ element**: `Papers.arxiv_1902_00877.planeStressMatrix`,
  `Papers.arxiv_1902_00877.isSymm_planeStressMatrix`,
  `Papers.arxiv_1902_00877.posDef_planeStressMatrix`,
  `Papers.arxiv_1902_00877.q1RefShape`, `Papers.arxiv_1902_00877.q1RefShapeDerivXi`,
  `Papers.arxiv_1902_00877.q1RefShapeDerivEta`,
  `Papers.arxiv_1902_00877.hasDerivAt_q1RefShape_xi`,
  `Papers.arxiv_1902_00877.hasDerivAt_q1RefShape_eta`, `Papers.arxiv_1902_00877.q1InterpMatrix`,
  `Papers.arxiv_1902_00877.q1StrainMatrix`, `Papers.arxiv_1902_00877.q1ElemStiffness`,
  `Papers.arxiv_1902_00877.q1ElemStiffness_eq_iteratedIntegral`,
  `Papers.arxiv_1902_00877.isSymm_q1ElemStiffness`,
  `Papers.arxiv_1902_00877.posSemidef_q1ElemStiffness`,
  `Papers.arxiv_1902_00877.elemStrainEnergy_q1ElemStiffness_eq_zero_iff`,
  `Papers.arxiv_1902_00877.eq_zero_of_leftEdge_zero_of_q1StrainEnergy_zero`,
  `Papers.arxiv_1902_00877.q1ReflectY`, `Papers.arxiv_1902_00877.q1ReflectY_transpose`,
  `Papers.arxiv_1902_00877.q1ReflectY_mul_self`,
  `Papers.arxiv_1902_00877.q1ReflectY_conj_q1ElemStiffness`,
  `Papers.arxiv_1902_00877.nodeDof2D`,
  `Papers.arxiv_1902_00877.q1CornerNode2D`, `Papers.arxiv_1902_00877.q1LocalDof2D`,
  `Papers.arxiv_1902_00877.q1LocalToGlobal2D`,
  `Papers.arxiv_1902_00877.eq_zero_of_fixedLeftEdge_of_forall_q1StrainEnergy_zero`,
  `Papers.arxiv_1902_00877.sum_q1Strain_integral_eq_discretePotentialEnergy`.

## Source correspondence

- `TOSSE1.tex` (`arXiv:1902.00877v1`): Section 2
  (continuum potential energy Eq. (1), lines 94–98; mesh discretization lines 100–115, 160;
  quadratic potential energy Eq. (3), lines 135–140), Section 3 (MATLAB Implementation, lines
  185–186), Section 5.1 (lines 382, 412), and Section 5.2 (lines 429–447).

## Formalization Notes

- Section 2, line 140 (`arXiv:1902.00877v1`): the text writes $\mathbf{K}(\boldsymbol\rho) \in
  \mathbb{R}^{n \times n}$ with $n$ the element count, whereas $\mathbf{u}, \mathbf{f} \in
  \mathbb{R}^m$ have nodal DOF dimension $m$. Since $n < m$ for every mesh size
  (`elemCount2D_ne_dofCount2D`, `elemCount3D_ne_dofCount3D`), `assembledStiffness` has type
  `Matrix (Fin m) (Fin m) ℝ`.
-/

public section

namespace Papers.arxiv_1902_00877

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Continuum Potential Energy -/

section ContinuumPotentialEnergy

/-- Spatial Jacobian matrix $\nabla u(x) \in \mathbb{R}^{d \times d}$ along standard basis vectors.
-/
noncomputable def jacobianMat {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ fderiv ℝ u x (EuclideanSpace.single j 1) i
theorem jacobianMat_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    jacobianMat u x = fun i j ↦ fderiv ℝ u x (EuclideanSpace.single j 1) i := by rfl
@[simp, grind =] theorem jacobianMat_apply {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    jacobianMat u x i j = fderiv ℝ u x (EuclideanSpace.single j 1) i := by rfl
@[simp] theorem jacobianMat_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    jacobianMat (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  ext i j; simp [jacobianMat_apply]

section PotentialFunctional
variable {d : ℕ} (Ω Γt : Set (EuclideanSpace ℝ (Fin d))) (μ σ : Measure (EuclideanSpace ℝ (Fin d)))

/-- Continuum total potential energy functional
$\Pi(u, \rho) = \int_\Omega W(\nabla u)\,\rho\,d\mu - \int_\Omega \langle u, b\rangle\,\rho\,d\mu
- \int_{\Gamma_t} \langle u, t\rangle\,d\sigma$. -/
noncomputable def continuumPotentialEnergy (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (b t u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, W (jacobianMat u x) * ρ x ∂μ) -
    (∫ x in Ω, ⟪u x, b x⟫_ℝ * ρ x ∂μ) - (∫ x in Γt, ⟪u x, t x⟫_ℝ ∂σ)
theorem continuumPotentialEnergy_def (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (b t u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumPotentialEnergy Ω Γt μ σ W b t u ρ = (∫ x in Ω, W (jacobianMat u x) * ρ x ∂μ) -
      (∫ x in Ω, ⟪u x, b x⟫_ℝ * ρ x ∂μ) - (∫ x in Γt, ⟪u x, t x⟫_ℝ ∂σ) := by rfl

/-- Without body forces ($b = 0$), `continuumPotentialEnergy` reduces to stored energy minus
boundary traction work. -/
@[simp] theorem continuumPotentialEnergy_zero_bodyForce (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (t u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : continuumPotentialEnergy Ω Γt μ σ W 0 t u ρ =
      (∫ x in Ω, W (jacobianMat u x) * ρ x ∂μ) - (∫ x in Γt, ⟪u x, t x⟫_ℝ ∂σ) := by
  simp [continuumPotentialEnergy_def]

/-- For zero material density ($\rho = 0$), both domain integrals vanish. -/
@[simp] theorem continuumPotentialEnergy_zero_density (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (b t u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    continuumPotentialEnergy Ω Γt μ σ W b t u 0 = -(∫ x in Γt, ⟪u x, t x⟫_ℝ ∂σ) := by
  simp [continuumPotentialEnergy_def]

end PotentialFunctional

/-- For a Hooke tensor $C$, the stored energy of the linearized strain
$\varepsilon(u) = \frac{1}{2}(\nabla u + \nabla u^T)$ equals the stored energy on $\nabla u$. -/
theorem hookeStoredEnergy_infinitesimalStrain_jacobianMat {d : ℕ}
    {C : Elasticity.FourthOrderTensor (Fin d)} (hC : Elasticity.IsHookeTensor C)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    Elasticity.hookeStoredEnergy C (Matrix.infinitesimalStrain (jacobianMat u x)) =
      Elasticity.hookeStoredEnergy C (jacobianMat u x) := by
  have hMinor : Elasticity.HasMinorSymm C := (Elasticity.isHookeTensor_iff.mp hC).1
  rw [Elasticity.hookeStoredEnergy_def, Elasticity.hookeStoredEnergy_def,
    Elasticity.applyMatrix_infinitesimalStrain_of_hasMinorSymm hMinor]
  have hSymm := Elasticity.applyMatrix_isSymm hMinor (jacobianMat u x)
  have hTr : ⟪Elasticity.applyMatrix C (jacobianMat u x), (jacobianMat u x)ᵀ⟫_ℝ =
      ⟪Elasticity.applyMatrix C (jacobianMat u x), jacobianMat u x⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.transpose_apply, hSymm.apply j i]
  congr 1; rw [Matrix.infinitesimalStrain_def, real_inner_comm, Matrix.frobenius_inner_smul_left,
    RCLike.conj_to_real, real_inner_comm, inner_add_right, hTr]; ring

/-- Linearized Hooke specialization of `continuumPotentialEnergy` via
`Elasticity.hookeStoredEnergy C (Matrix.infinitesimalStrain (jacobianMat u x))`. -/
theorem continuumPotentialEnergy_hooke {d : ℕ}
    (Ω Γt : Set (EuclideanSpace ℝ (Fin d))) (μ σ : Measure (EuclideanSpace ℝ (Fin d)))
    {C : Elasticity.FourthOrderTensor (Fin d)} (hC : Elasticity.IsHookeTensor C)
    (b t u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumPotentialEnergy Ω Γt μ σ
        (fun H ↦ Elasticity.hookeStoredEnergy C (Matrix.infinitesimalStrain H)) b t u ρ =
      (∫ x in Ω, Elasticity.hookeStoredEnergy C (jacobianMat u x) * ρ x ∂μ) -
        (∫ x in Ω, ⟪u x, b x⟫_ℝ * ρ x ∂μ) - (∫ x in Γt, ⟪u x, t x⟫_ℝ ∂σ) := by
  simp only [continuumPotentialEnergy_def, hookeStoredEnergy_infinitesimalStrain_jacobianMat hC]

end ContinuumPotentialEnergy

/-! ### Structured 2D and 3D Mesh Dimensions, Cells, and Uniform Element Volume -/

section StructuredMesh

/-- Number of quadrilateral finite elements $n = \mathrm{nelx} \cdot \mathrm{nely}$ in a 2D grid. -/
def elemCount2D (nelx nely : ℕ) : ℕ := nelx * nely
theorem elemCount2D_def (nelx nely : ℕ) : elemCount2D nelx nely = nelx * nely := by rfl

/-- Number of global nodal displacement DOFs $m = 2 (\mathrm{nelx} + 1)(\mathrm{nely} + 1)$. -/
def dofCount2D (nelx nely : ℕ) : ℕ := 2 * (nelx + 1) * (nely + 1)
theorem dofCount2D_def (nelx nely : ℕ) :
    dofCount2D nelx nely = 2 * (nelx + 1) * (nely + 1) := by rfl

/-- Number of hexahedral elements $n = \mathrm{nelx} \cdot \mathrm{nely} \cdot \mathrm{nelz}$. -/
def elemCount3D (nelx nely nelz : ℕ) : ℕ := nelx * nely * nelz
theorem elemCount3D_def (nelx nely nelz : ℕ) :
    elemCount3D nelx nely nelz = nelx * nely * nelz := by rfl

/-- Number of 3D nodal DOFs $m = 3 (\mathrm{nelx} + 1)(\mathrm{nely} + 1)(\mathrm{nelz} + 1)$. -/
def dofCount3D (nelx nely nelz : ℕ) : ℕ := 3 * (nelx + 1) * (nely + 1) * (nelz + 1)
theorem dofCount3D_def (nelx nely nelz : ℕ) :
    dofCount3D nelx nely nelz = 3 * (nelx + 1) * (nely + 1) * (nelz + 1) := by rfl

/-- In every structured 2D mesh, the element count is strictly smaller than the nodal DOF count. -/
theorem elemCount2D_lt_dofCount2D (nelx nely : ℕ) :
    elemCount2D nelx nely < dofCount2D nelx nely := by
  rw [elemCount2D_def, dofCount2D_def]; nlinarith

/-- In every structured 2D mesh, the element count and nodal DOF count are distinct. -/
theorem elemCount2D_ne_dofCount2D (nelx nely : ℕ) :
    elemCount2D nelx nely ≠ dofCount2D nelx nely := (elemCount2D_lt_dofCount2D nelx nely).ne

/-- In every structured 3D mesh, the element count is strictly smaller than the nodal DOF count. -/
theorem elemCount3D_lt_dofCount3D (nelx nely nelz : ℕ) :
    elemCount3D nelx nely nelz < dofCount3D nelx nely nelz := by
  rw [elemCount3D_def, dofCount3D_def]
  have h2 : nelx * nely * nelz ≤ (nelx + 1) * (nely + 1) * (nelz + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_succ _)
  have hpos : 0 < (nelx + 1) * (nely + 1) * (nelz + 1) := by positivity
  have h3 : 3 * (nelx + 1) * (nely + 1) * (nelz + 1) =
      3 * ((nelx + 1) * (nely + 1) * (nelz + 1)) := by ring
  omega

/-- In every structured 3D mesh, the element count and nodal DOF count are distinct. -/
theorem elemCount3D_ne_dofCount3D (nelx nely nelz : ℕ) :
    elemCount3D nelx nely nelz ≠ dofCount3D nelx nely nelz :=
  (elemCount3D_lt_dofCount3D nelx nely nelz).ne

/-- Closed rectangular element $[i_x h_x, (i_x + 1) h_x] \times [i_y h_y, (i_y + 1) h_y]$. -/
def meshCell2D {nelx nely : ℕ} (hx hy : ℝ) (p : Fin nelx × Fin nely) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (p.1 : ℝ) * hx ≤ x 0 ∧ x 0 ≤ ((p.1 : ℝ) + 1) * hx ∧
    (p.2 : ℝ) * hy ≤ x 1 ∧ x 1 ≤ ((p.2 : ℝ) + 1) * hy}
theorem meshCell2D_def {nelx nely : ℕ} (hx hy : ℝ) (p : Fin nelx × Fin nely) :
    meshCell2D hx hy p = {x | (p.1 : ℝ) * hx ≤ x 0 ∧ x 0 ≤ ((p.1 : ℝ) + 1) * hx ∧
      (p.2 : ℝ) * hy ≤ x 1 ∧ x 1 ≤ ((p.2 : ℝ) + 1) * hy} := by rfl
@[simp, grind =] theorem mem_meshCell2D_iff {nelx nely : ℕ} {hx hy : ℝ} {p : Fin nelx × Fin nely}
    {x : EuclideanSpace ℝ (Fin 2)} : x ∈ meshCell2D hx hy p ↔
      (p.1 : ℝ) * hx ≤ x 0 ∧ x 0 ≤ ((p.1 : ℝ) + 1) * hx ∧
        (p.2 : ℝ) * hy ≤ x 1 ∧ x 1 ≤ ((p.2 : ℝ) + 1) * hy := by rfl

/-- Open interior cell $(i_x h_x, (i_x + 1) h_x) \times (i_y h_y, (i_y + 1) h_y)$. -/
def meshOpenCell2D {nelx nely : ℕ} (hx hy : ℝ) (p : Fin nelx × Fin nely) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (p.1 : ℝ) * hx < x 0 ∧ x 0 < ((p.1 : ℝ) + 1) * hx ∧
    (p.2 : ℝ) * hy < x 1 ∧ x 1 < ((p.2 : ℝ) + 1) * hy}
theorem meshOpenCell2D_def {nelx nely : ℕ} (hx hy : ℝ) (p : Fin nelx × Fin nely) :
    meshOpenCell2D hx hy p = {x | (p.1 : ℝ) * hx < x 0 ∧ x 0 < ((p.1 : ℝ) + 1) * hx ∧
      (p.2 : ℝ) * hy < x 1 ∧ x 1 < ((p.2 : ℝ) + 1) * hy} := by rfl
@[simp, grind =] theorem mem_meshOpenCell2D_iff {nelx nely : ℕ} {hx hy : ℝ}
    {p : Fin nelx × Fin nely} {x : EuclideanSpace ℝ (Fin 2)} : x ∈ meshOpenCell2D hx hy p ↔
      (p.1 : ℝ) * hx < x 0 ∧ x 0 < ((p.1 : ℝ) + 1) * hx ∧
        (p.2 : ℝ) * hy < x 1 ∧ x 1 < ((p.2 : ℝ) + 1) * hy := by rfl

/-- 2D design domain $[0, \mathrm{nelx} \cdot h_x] \times [0, \mathrm{nely} \cdot h_y]$. -/
def meshDomain2D (nelx nely : ℕ) (hx hy : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ (nelx : ℝ) * hx ∧ 0 ≤ x 1 ∧ x 1 ≤ (nely : ℝ) * hy}
theorem meshDomain2D_def (nelx nely : ℕ) (hx hy : ℝ) : meshDomain2D nelx nely hx hy =
    {x | 0 ≤ x 0 ∧ x 0 ≤ (nelx : ℝ) * hx ∧ 0 ≤ x 1 ∧ x 1 ≤ (nely : ℝ) * hy} := by rfl
@[simp, grind =] theorem mem_meshDomain2D_iff {nelx nely : ℕ} {hx hy : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} : x ∈ meshDomain2D nelx nely hx hy ↔
      0 ≤ x 0 ∧ x 0 ≤ (nelx : ℝ) * hx ∧ 0 ≤ x 1 ∧ x 1 ≤ (nely : ℝ) * hy := by rfl

/-- Closed hexahedral element $[i_x h_x, (i_x + 1) h_x] \times [i_y h_y, (i_y + 1) h_y] \times
[i_z h_z, (i_z + 1) h_z]$. -/
def meshCell3D {nelx nely nelz : ℕ} (hx hy hz : ℝ) (p : Fin nelx × Fin nely × Fin nelz) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (p.1 : ℝ) * hx ≤ x 0 ∧ x 0 ≤ ((p.1 : ℝ) + 1) * hx ∧
    (p.2.1 : ℝ) * hy ≤ x 1 ∧ x 1 ≤ ((p.2.1 : ℝ) + 1) * hy ∧
    (p.2.2 : ℝ) * hz ≤ x 2 ∧ x 2 ≤ ((p.2.2 : ℝ) + 1) * hz}
theorem meshCell3D_def {nelx nely nelz : ℕ} (hx hy hz : ℝ) (p : Fin nelx × Fin nely × Fin nelz) :
    meshCell3D hx hy hz p = {x | (p.1 : ℝ) * hx ≤ x 0 ∧ x 0 ≤ ((p.1 : ℝ) + 1) * hx ∧
      (p.2.1 : ℝ) * hy ≤ x 1 ∧ x 1 ≤ ((p.2.1 : ℝ) + 1) * hy ∧
      (p.2.2 : ℝ) * hz ≤ x 2 ∧ x 2 ≤ ((p.2.2 : ℝ) + 1) * hz} := by rfl
@[simp, grind =] theorem mem_meshCell3D_iff {nelx nely nelz : ℕ} {hx hy hz : ℝ}
    {p : Fin nelx × Fin nely × Fin nelz} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ meshCell3D hx hy hz p ↔ (p.1 : ℝ) * hx ≤ x 0 ∧ x 0 ≤ ((p.1 : ℝ) + 1) * hx ∧
      (p.2.1 : ℝ) * hy ≤ x 1 ∧ x 1 ≤ ((p.2.1 : ℝ) + 1) * hy ∧
      (p.2.2 : ℝ) * hz ≤ x 2 ∧ x 2 ≤ ((p.2.2 : ℝ) + 1) * hz := by rfl

/-- Rectangular 3D design domain $[0, \mathrm{nelx} \cdot h_x] \times [0, \mathrm{nely} \cdot h_y]
\times [0, \mathrm{nelz} \cdot h_z]$. -/
def meshDomain3D (nelx nely nelz : ℕ) (hx hy hz : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ (nelx : ℝ) * hx ∧
    0 ≤ x 1 ∧ x 1 ≤ (nely : ℝ) * hy ∧ 0 ≤ x 2 ∧ x 2 ≤ (nelz : ℝ) * hz}
theorem meshDomain3D_def (nelx nely nelz : ℕ) (hx hy hz : ℝ) :
    meshDomain3D nelx nely nelz hx hy hz = {x | 0 ≤ x 0 ∧ x 0 ≤ (nelx : ℝ) * hx ∧
      0 ≤ x 1 ∧ x 1 ≤ (nely : ℝ) * hy ∧ 0 ≤ x 2 ∧ x 2 ≤ (nelz : ℝ) * hz} := by rfl
@[simp, grind =] theorem mem_meshDomain3D_iff {nelx nely nelz : ℕ} {hx hy hz : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} : x ∈ meshDomain3D nelx nely nelz hx hy hz ↔
      0 ≤ x 0 ∧ x 0 ≤ (nelx : ℝ) * hx ∧
        0 ≤ x 1 ∧ x 1 ≤ (nely : ℝ) * hy ∧ 0 ≤ x 2 ∧ x 2 ≤ (nelz : ℝ) * hz := by rfl

/-- Every open rectangular cell is contained in its closed cell. -/
theorem meshOpenCell2D_subset_meshCell2D {nelx nely : ℕ} (hx hy : ℝ) (p : Fin nelx × Fin nely) :
    meshOpenCell2D hx hy p ⊆ meshCell2D hx hy p :=
  fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.le, h2.le, h3.le, h4.le⟩

private lemma coord_mem_domain_of_cell {n : ℕ} {h t : ℝ} (hh : 0 ≤ h) (i : Fin n)
    (hlo : (i : ℝ) * h ≤ t) (hhi : t ≤ ((i : ℝ) + 1) * h) : 0 ≤ t ∧ t ≤ (n : ℝ) * h := by
  have hi_le : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hh) hlo,
    le_trans hhi (mul_le_mul_of_nonneg_right hi_le hh)⟩

private lemma exists_fin_cell_of_mem_Icc {n : ℕ} (hn : 1 ≤ n) {h t : ℝ} (hh : 0 ≤ h)
    (hlo : 0 ≤ t) (hhi : t ≤ (n : ℝ) * h) :
    ∃ i : Fin n, (i : ℝ) * h ≤ t ∧ t ≤ ((i : ℝ) + 1) * h := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · exact ⟨⟨0, by omega⟩, by linarith, by linarith⟩
  · let k : ℕ := min ⌊t / h⌋₊ (n - 1)
    have hk_lt : k < n := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hk_lo : (k : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).mp <| le_trans
      (by exact_mod_cast min_le_left _ _) (Nat.floor_le (div_nonneg hlo hh_pos.le))
    refine ⟨⟨k, hk_lt⟩, hk_lo, ?_⟩
    rcases le_or_gt ⌊t / h⌋₊ (n - 1) with hle | hgt
    · exact (div_le_iff₀ hh_pos).mp <| by
        dsimp only [k]; rw [min_eq_left hle]; exact (Nat.lt_floor_add_one _).le
    · have hk1 : ((k : ℝ) + 1) = (n : ℝ) := by
        dsimp only [k]; rw [min_eq_right hgt.le, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
      change t ≤ ((k : ℝ) + 1) * h; rwa [hk1]

/-- Every closed 2D mesh cell lies inside `meshDomain2D` for nonnegative step sizes. -/
theorem meshCell2D_subset_meshDomain2D {nelx nely : ℕ} {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (p : Fin nelx × Fin nely) : meshCell2D hx hy p ⊆ meshDomain2D nelx nely hx hy :=
  fun _ ⟨hx1, hx2, hy1, hy2⟩ ↦ ⟨(coord_mem_domain_of_cell hhx p.1 hx1 hx2).1,
    (coord_mem_domain_of_cell hhx p.1 hx1 hx2).2, (coord_mem_domain_of_cell hhy p.2 hy1 hy2).1,
    (coord_mem_domain_of_cell hhy p.2 hy1 hy2).2⟩

/-- For positive element counts and nonnegative step sizes, the union of `meshCell2D hx hy p`
equals `meshDomain2D nelx nely hx hy`. -/
theorem iUnion_meshCell2D_eq_meshDomain2D {nelx nely : ℕ} (hnelx : 1 ≤ nelx) (hnely : 1 ≤ nely)
    {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) :
    (⋃ p : Fin nelx × Fin nely, meshCell2D hx hy p) = meshDomain2D nelx nely hx hy := by
  refine Set.Subset.antisymm (Set.iUnion_subset (meshCell2D_subset_meshDomain2D hhx hhy))
    fun x ⟨hx0, hxn, hy0, hyn⟩ ↦ ?_
  obtain ⟨ix, hix1, hix2⟩ := exists_fin_cell_of_mem_Icc hnelx hhx hx0 hxn
  obtain ⟨iy, hiy1, hiy2⟩ := exists_fin_cell_of_mem_Icc hnely hhy hy0 hyn
  exact Set.mem_iUnion.mpr ⟨(ix, iy), hix1, hix2, hiy1, hiy2⟩

/-- For positive element counts and nonnegative step sizes, the union of `meshCell3D hx hy hz p`
equals `meshDomain3D nelx nely nelz hx hy hz`. -/
theorem iUnion_meshCell3D_eq_meshDomain3D {nelx nely nelz : ℕ} (hnelx : 1 ≤ nelx)
    (hnely : 1 ≤ nely) (hnelz : 1 ≤ nelz) {hx hy hz : ℝ}
    (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (hhz : 0 ≤ hz) :
    (⋃ p : Fin nelx × Fin nely × Fin nelz, meshCell3D hx hy hz p) =
      meshDomain3D nelx nely nelz hx hy hz := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun p _ ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ ↦
    ⟨(coord_mem_domain_of_cell hhx p.1 hx1 hx2).1, (coord_mem_domain_of_cell hhx p.1 hx1 hx2).2,
      (coord_mem_domain_of_cell hhy p.2.1 hy1 hy2).1,
      (coord_mem_domain_of_cell hhy p.2.1 hy1 hy2).2,
      (coord_mem_domain_of_cell hhz p.2.2 hz1 hz2).1,
      (coord_mem_domain_of_cell hhz p.2.2 hz1 hz2).2⟩) fun x ⟨hx0, hxn, hy0, hyn, hz0, hzn⟩ ↦ ?_
  obtain ⟨ix, hix1, hix2⟩ := exists_fin_cell_of_mem_Icc hnelx hhx hx0 hxn
  obtain ⟨iy, hiy1, hiy2⟩ := exists_fin_cell_of_mem_Icc hnely hhy hy0 hyn
  obtain ⟨iz, hiz1, hiz2⟩ := exists_fin_cell_of_mem_Icc hnelz hhz hz0 hzn
  exact Set.mem_iUnion.mpr ⟨(ix, iy, iz), hix1, hix2, hiy1, hiy2, hiz1, hiz2⟩

private lemma volume_ofLp_preimage_pi {d : ℕ} (S : Fin d → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) :
    volume ((@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi S) = ∏ i : Fin d, volume (S i) := by
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi hS).nullMeasurableSet, MeasureTheory.volume_pi, Measure.pi_pi]

private lemma volume_coord_hyperplane {d : ℕ} (c : Fin d) (r : ℝ) :
    volume ({x : EuclideanSpace ℝ (Fin d) | x c = r}) = 0 := by
  have heq : {x : EuclideanSpace ℝ (Fin d) | x c = r} = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.univ.pi (fun i ↦ if i = c then ({r} : Set ℝ) else Set.univ) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun hx i ↦ by split_ifs with hic <;> [exact hic ▸ hx; trivial],
      fun hx ↦ by simpa using hx c⟩
  rw [heq, volume_ofLp_preimage_pi _ fun i ↦ by split_ifs <;> simp]
  exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp)

private lemma eq_boundary_of_interval_overlap {i j : ℕ} (hij : i ≠ j) {h t : ℝ}
    (hi1 : (i : ℝ) * h ≤ t) (hi2 : t ≤ ((i : ℝ) + 1) * h)
    (hj1 : (j : ℝ) * h ≤ t) (hj2 : t ≤ ((j : ℝ) + 1) * h) : t = ((max i j : ℕ) : ℝ) * h := by
  have hh : 0 ≤ h := by linarith
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hstep : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [max_eq_right hlt.le]; linarith [mul_le_mul_of_nonneg_right hstep hh]
  · have hstep : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [max_eq_left hgt.le]; linarith [mul_le_mul_of_nonneg_right hstep hh]

/-- Distinct closed 2D mesh cells are pairwise `AEDisjoint` under Lebesgue measure. -/
theorem aeDisjoint_meshCell2D {nelx nely : ℕ} (hx hy : ℝ) :
    Pairwise fun p q : Fin nelx × Fin nely ↦
      AEDisjoint volume (meshCell2D hx hy p) (meshCell2D hx hy q) := by
  intro p q hpq; change volume (meshCell2D hx hy p ∩ meshCell2D hx hy q) = 0
  by_cases h1 : p.1 ≠ q.1
  · exact measure_mono_null (fun _ ⟨hp, hq⟩ ↦
      eq_boundary_of_interval_overlap (Fin.val_ne_of_ne h1) hp.1 hp.2.1 hq.1 hq.2.1)
      (volume_coord_hyperplane 0 (((max p.1.val q.1.val : ℕ) : ℝ) * hx))
  · push Not at h1; have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
    exact measure_mono_null (fun _ ⟨hp, hq⟩ ↦
      eq_boundary_of_interval_overlap (Fin.val_ne_of_ne h2) hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2)
      (volume_coord_hyperplane 1 (((max p.2.val q.2.val : ℕ) : ℝ) * hy))

/-- Distinct closed 3D mesh cells are pairwise `AEDisjoint` under Lebesgue measure. -/
theorem aeDisjoint_meshCell3D {nelx nely nelz : ℕ} (hx hy hz : ℝ) :
    Pairwise fun p q : Fin nelx × Fin nely × Fin nelz ↦
      AEDisjoint volume (meshCell3D hx hy hz p) (meshCell3D hx hy hz q) := by
  intro p q hpq; change volume (meshCell3D hx hy hz p ∩ meshCell3D hx hy hz q) = 0
  by_cases h1 : p.1 ≠ q.1
  · exact measure_mono_null (fun _ ⟨hp, hq⟩ ↦
      eq_boundary_of_interval_overlap (Fin.val_ne_of_ne h1) hp.1 hp.2.1 hq.1 hq.2.1)
      (volume_coord_hyperplane 0 (((max p.1.val q.1.val : ℕ) : ℝ) * hx))
  · push Not at h1; by_cases h2 : p.2.1 ≠ q.2.1
    · exact measure_mono_null (fun _ ⟨hp, hq⟩ ↦ eq_boundary_of_interval_overlap
          (Fin.val_ne_of_ne h2) hp.2.2.1 hp.2.2.2.1 hq.2.2.1 hq.2.2.2.1)
        (volume_coord_hyperplane 1 (((max p.2.1.val q.2.1.val : ℕ) : ℝ) * hy))
    · push Not at h2; have h3 : p.2.2 ≠ q.2.2 := fun h3 ↦ hpq (Prod.ext h1 (Prod.ext h2 h3))
      exact measure_mono_null (fun _ ⟨hp, hq⟩ ↦ eq_boundary_of_interval_overlap
          (Fin.val_ne_of_ne h3) hp.2.2.2.2.1 hp.2.2.2.2.2 hq.2.2.2.2.1 hq.2.2.2.2.2)
        (volume_coord_hyperplane 2 (((max p.2.2.val q.2.2.val : ℕ) : ℝ) * hz))

private lemma not_open_interval_overlap {i j : ℕ} (hij : i ≠ j) {h t : ℝ}
    (hi1 : (i : ℝ) * h < t) (hi2 : t < ((i : ℝ) + 1) * h)
    (hj1 : (j : ℝ) * h < t) (hj2 : t < ((j : ℝ) + 1) * h) : False := by
  have heq := eq_boundary_of_interval_overlap hij hi1.le hi2.le hj1.le hj2.le
  rcases le_total i j with hle | hge <;>
    [rw [max_eq_right hle] at heq; rw [max_eq_left hge] at heq] <;> linarith

/-- Open interior 2D mesh cells are genuinely pairwise disjoint. -/
theorem pairwise_disjoint_meshOpenCell2D {nelx nely : ℕ} (hx hy : ℝ) :
    Pairwise fun p q : Fin nelx × Fin nely ↦
      Disjoint (meshOpenCell2D hx hy p) (meshOpenCell2D hx hy q) := by
  intro p q hpq; refine Set.disjoint_left.mpr fun x hp hq ↦ ?_
  by_cases h1 : p.1 ≠ q.1
  · exact not_open_interval_overlap (Fin.val_ne_of_ne h1) hp.1 hp.2.1 hq.1 hq.2.1
  · push Not at h1
    exact not_open_interval_overlap (Fin.val_ne_of_ne fun h2 ↦ hpq (Prod.ext h1 h2))
      hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2

private lemma meshOpenCell2D_eq_pi {nelx nely : ℕ} (hx hy : ℝ) (p : Fin nelx × Fin nely) :
    meshOpenCell2D hx hy p = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
      Set.univ.pi ![Set.Ioo ((p.1 : ℝ) * hx) (((p.1 : ℝ) + 1) * hx),
        Set.Ioo ((p.2 : ℝ) * hy) (((p.2 : ℝ) + 1) * hy)] := by
  ext x; simp [meshOpenCell2D_def, Fin.forall_fin_two, and_assoc]

private lemma measurableSet_meshOpenCell2D {nelx nely : ℕ} (hx hy : ℝ) (p : Fin nelx × Fin nely) :
    MeasurableSet (meshOpenCell2D hx hy p) := by
  rw [meshOpenCell2D_eq_pi]
  exact (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ioo).preimage
    (PiLp.volume_preserving_ofLp (Fin 2)).measurable

private lemma step_sub_self (k h : ℝ) : (k + 1) * h - k * h = h := by ring

/-- Every closed 2D rectangular cell of step sizes $h_x, h_y \ge 0$ has Lebesgue area
$h_x \cdot h_y$. -/
theorem volume_real_meshCell2D {nelx nely : ℕ} {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (p : Fin nelx × Fin nely) : volume.real (meshCell2D hx hy p) = hx * hy := by
  have heq : meshCell2D hx hy p = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
      Set.univ.pi ![Set.Icc ((p.1 : ℝ) * hx) (((p.1 : ℝ) + 1) * hx),
        Set.Icc ((p.2 : ℝ) * hy) (((p.2 : ℝ) + 1) * hy)] := by
    ext x; simp [meshCell2D_def, Fin.forall_fin_two, and_assoc]
  rw [Measure.real, heq, volume_ofLp_preimage_pi _ fun i ↦ by
    fin_cases i <;> exact measurableSet_Icc, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc, step_sub_self,
    ← ENNReal.ofReal_mul hhx, ENNReal.toReal_ofReal (mul_nonneg hhx hhy)]

/-- Unit-square 2D elements ($h_x = h_y = 1$) have exact unit Lebesgue area $v_e = 1$. -/
@[simp] theorem volume_real_meshCell2D_unit {nelx nely : ℕ} (p : Fin nelx × Fin nely) :
    volume.real (meshCell2D 1 1 p) = 1 := by
  simpa using volume_real_meshCell2D zero_le_one zero_le_one p

/-- Every open interior 2D cell of step sizes $h_x, h_y \ge 0$ has Lebesgue area $h_x \cdot h_y$. -/
theorem volume_real_meshOpenCell2D {nelx nely : ℕ} {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (p : Fin nelx × Fin nely) : volume.real (meshOpenCell2D hx hy p) = hx * hy := by
  rw [Measure.real, meshOpenCell2D_eq_pi, volume_ofLp_preimage_pi _ fun i ↦ by
    fin_cases i <;> exact measurableSet_Ioo, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ioo, step_sub_self,
    ← ENNReal.ofReal_mul hhx, ENNReal.toReal_ofReal (mul_nonneg hhx hhy)]

/-- Every closed 3D hexahedral cell of step sizes $h_x, h_y, h_z \ge 0$ has Lebesgue volume
$h_x \cdot h_y \cdot h_z$. -/
theorem volume_real_meshCell3D {nelx nely nelz : ℕ} {hx hy hz : ℝ}
    (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (hhz : 0 ≤ hz) (p : Fin nelx × Fin nely × Fin nelz) :
    volume.real (meshCell3D hx hy hz p) = hx * hy * hz := by
  let S : Fin 3 → Set ℝ := fun i ↦ match i with
    | 0 => Set.Icc ((p.1 : ℝ) * hx) (((p.1 : ℝ) + 1) * hx)
    | 1 => Set.Icc ((p.2.1 : ℝ) * hy) (((p.2.1 : ℝ) + 1) * hy)
    | 2 => Set.Icc ((p.2.2 : ℝ) * hz) (((p.2.2 : ℝ) + 1) * hz)
  have heq : meshCell3D hx hy hz p = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Set.univ.pi S := by
    ext x; simp only [mem_meshCell3D_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ i ↦ by
        fin_cases i <;> dsimp [S] <;> exact ⟨by assumption, by assumption⟩,
      fun h ↦ ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2⟩⟩
  rw [Measure.real, heq, volume_ofLp_preimage_pi S fun i ↦ by
    fin_cases i <;> exact measurableSet_Icc, Fin.prod_univ_three]
  dsimp [S]; simp only [Real.volume_Icc, step_sub_self, ← ENNReal.ofReal_mul hhx,
    ← ENNReal.ofReal_mul (mul_nonneg hhx hhy),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hhx hhy) hhz)]

/-- Unit-cube 3D elements ($h_x = h_y = h_z = 1$) have exact unit Lebesgue volume $v_e = 1$. -/
@[simp] theorem volume_real_meshCell3D_unit {nelx nely nelz : ℕ}
    (p : Fin nelx × Fin nely × Fin nelz) : volume.real (meshCell3D 1 1 1 p) = 1 := by
  simpa using volume_real_meshCell3D zero_le_one zero_le_one zero_le_one p

/-- Piecewise-constant element density field on $\mathbb{R}^2$, taking value $\rho_p$ on each open
interior cell `meshOpenCell2D hx hy p` and $0$ outside the open cells. -/
noncomputable def piecewiseDensity2D {nelx nely : ℕ} (hx hy : ℝ)
    (ρ : Fin nelx × Fin nely → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ p : Fin nelx × Fin nely, (meshOpenCell2D hx hy p).indicator (fun _ ↦ ρ p) x
theorem piecewiseDensity2D_def {nelx nely : ℕ} (hx hy : ℝ) (ρ : Fin nelx × Fin nely → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : piecewiseDensity2D hx hy ρ x =
      ∑ p : Fin nelx × Fin nely, (meshOpenCell2D hx hy p).indicator (fun _ ↦ ρ p) x := by rfl
@[simp] theorem piecewiseDensity2D_zero {nelx nely : ℕ} (hx hy : ℝ) :
    piecewiseDensity2D hx hy (0 : Fin nelx × Fin nely → ℝ) = 0 := by
  ext x; simp [piecewiseDensity2D_def]

/-- On `meshOpenCell2D hx hy p`, `piecewiseDensity2D hx hy ρ` evaluates to `ρ p`. -/
theorem piecewiseDensity2D_of_mem_meshOpenCell2D {nelx nely : ℕ} {hx hy : ℝ}
    (ρ : Fin nelx × Fin nely → ℝ) {p : Fin nelx × Fin nely} {x : EuclideanSpace ℝ (Fin 2)}
    (hx_mem : x ∈ meshOpenCell2D hx hy p) : piecewiseDensity2D hx hy ρ x = ρ p := by
  rw [piecewiseDensity2D_def, Finset.sum_eq_single p (fun q _ hqp ↦ Set.indicator_of_notMem
    (Set.disjoint_left.mp (pairwise_disjoint_meshOpenCell2D hx hy hqp.symm) hx_mem) _)
    (fun hp ↦ absurd (Finset.mem_univ p) hp)]
  exact Set.indicator_of_mem hx_mem _

/-- Outside all open interior cells, `piecewiseDensity2D hx hy ρ` evaluates to `0`. -/
theorem piecewiseDensity2D_of_notMem_meshOpenCell2D {nelx nely : ℕ} {hx hy : ℝ}
    (ρ : Fin nelx × Fin nely → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_not : ∀ p : Fin nelx × Fin nely, x ∉ meshOpenCell2D hx hy p) :
    piecewiseDensity2D hx hy ρ x = 0 := by
  rw [piecewiseDensity2D_def]
  exact Finset.sum_eq_zero fun p _ ↦ Set.indicator_of_notMem (hx_not p) _

/-- If $\rho$ is binary, `piecewiseDensity2D hx hy ρ` is binary everywhere on $\mathbb{R}^2$. -/
theorem isBinary_piecewiseDensity2D {nelx nely : ℕ} (hx hy : ℝ)
    {ρ : Fin nelx × Fin nely → ℝ} (hρ : Optimization.IsBinaryVec ρ)
    (x : EuclideanSpace ℝ (Fin 2)) : Optimization.IsBinary (piecewiseDensity2D hx hy ρ x) := by
  by_cases hmem : ∃ p : Fin nelx × Fin nely, x ∈ meshOpenCell2D hx hy p
  · rcases hmem with ⟨p, hp⟩
    rw [piecewiseDensity2D_of_mem_meshOpenCell2D ρ hp]; exact Optimization.isBinaryVec_iff.mp hρ p
  · push Not at hmem; rw [piecewiseDensity2D_of_notMem_meshOpenCell2D ρ hmem]
    exact (Optimization.isBinary_iff 0).mpr (Or.inl rfl)

/-- Vector-level binary property `Optimization.IsBinaryVec` of `piecewiseDensity2D hx hy ρ`. -/
theorem isBinaryVec_piecewiseDensity2D {nelx nely : ℕ} (hx hy : ℝ)
    {ρ : Fin nelx × Fin nely → ℝ} (hρ : Optimization.IsBinaryVec ρ) :
    Optimization.IsBinaryVec (piecewiseDensity2D hx hy ρ) :=
  Optimization.isBinaryVec_iff.mpr (isBinary_piecewiseDensity2D hx hy hρ)

/-- Integrating `piecewiseDensity2D hx hy ρ` over `meshDomain2D nelx nely hx hy` yields
$h_x h_y \sum_p \rho_p$. -/
theorem integral_piecewiseDensity2D_eq_sum {nelx nely : ℕ} {hx hy : ℝ}
    (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (ρ : Fin nelx × Fin nely → ℝ) :
    ∫ x in meshDomain2D nelx nely hx hy, piecewiseDensity2D hx hy ρ x =
      hx * hy * ∑ p : Fin nelx × Fin nely, ρ p := by
  have hvol_lt : ∀ p : Fin nelx × Fin nely, volume (meshOpenCell2D hx hy p) < ⊤ := fun p ↦ by
    rw [meshOpenCell2D_eq_pi, volume_ofLp_preimage_pi _ fun i ↦ by
      fin_cases i <;> exact measurableSet_Ioo, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint : ∀ p : Fin nelx × Fin nely,
      IntegrableOn ((meshOpenCell2D hx hy p).indicator fun _ ↦ ρ p)
        (meshDomain2D nelx nely hx hy) volume := fun p ↦
    ((integrableOn_const (hs := (hvol_lt p).ne) (hC := ENNReal.coe_ne_top)).integrable_indicator
      (measurableSet_meshOpenCell2D hx hy p)).integrableOn
  simp only [piecewiseDensity2D_def]
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun p _ ↦ hint p), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsub : meshOpenCell2D hx hy p ⊆ meshDomain2D nelx nely hx hy :=
    (meshOpenCell2D_subset_meshCell2D hx hy p).trans (meshCell2D_subset_meshDomain2D hhx hhy p)
  rw [setIntegral_indicator (measurableSet_meshOpenCell2D hx hy p), Set.inter_eq_right.mpr hsub,
    setIntegral_const, smul_eq_mul, volume_real_meshOpenCell2D hhx hhy p]

end StructuredMesh

/-! ### Finite-Element Stiffness Assembly and Discrete Potential Energy -/

section FiniteElementAssembly

/-- Local nodal displacement vector $u_e = L_e u \in \mathbb{R}^{d_{\mathrm{loc}}}$. -/
def elemDisp {E : Type*} {dLoc m : ℕ} (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (u : Fin m → ℝ) (e : E) : Fin dLoc → ℝ := (L e).mulVec u
theorem elemDisp_def {E : Type*} {dLoc m : ℕ} (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (u : Fin m → ℝ) (e : E) : elemDisp L u e = (L e).mulVec u := by rfl
@[simp, grind =] theorem elemDisp_zero {E : Type*} {dLoc m : ℕ}
    (L : E → Matrix (Fin dLoc) (Fin m) ℝ) (e : E) : elemDisp L 0 e = 0 := by simp [elemDisp_def]
theorem elemDisp_add {E : Type*} {dLoc m : ℕ} (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (u v : Fin m → ℝ) (e : E) : elemDisp L (u + v) e = elemDisp L u e + elemDisp L v e := by
  simp [elemDisp_def, Matrix.mulVec_add]
theorem elemDisp_smul {E : Type*} {dLoc m : ℕ} (L : E → Matrix (Fin dLoc) (Fin m) ℝ)
    (c : ℝ) (u : Fin m → ℝ) (e : E) : elemDisp L (c • u) e = c • elemDisp L u e := by
  simp [elemDisp_def, Matrix.mulVec_smul]

/-- Unweighted quadratic element strain energy $u_e^T K_e u_e$. -/
def elemStrainEnergy {dLoc : ℕ} (Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ) (ue : Fin dLoc → ℝ) : ℝ :=
  dotProduct ue (Ke.mulVec ue)
theorem elemStrainEnergy_def {dLoc : ℕ} (Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (ue : Fin dLoc → ℝ) : elemStrainEnergy Ke ue = dotProduct ue (Ke.mulVec ue) := by rfl
@[simp, grind =] theorem elemStrainEnergy_zero_right {dLoc : ℕ}
    (Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ) : elemStrainEnergy Ke 0 = 0 := by
  simp [elemStrainEnergy_def]
@[simp, grind =] theorem elemStrainEnergy_zero_left {dLoc : ℕ} (ue : Fin dLoc → ℝ) :
    elemStrainEnergy (0 : Matrix (Fin dLoc) (Fin dLoc) ℝ) ue = 0 := by simp [elemStrainEnergy_def]

/-- Quadratic homogeneity of `elemStrainEnergy` under displacement scaling. -/
theorem elemStrainEnergy_smul_right {dLoc : ℕ} (Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (c : ℝ) (ue : Fin dLoc → ℝ) :
    elemStrainEnergy Ke (c • ue) = c ^ 2 * elemStrainEnergy Ke ue := by
  rw [elemStrainEnergy_def, elemStrainEnergy_def, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

/-- Nonnegativity of `elemStrainEnergy` for a positive-semidefinite element stiffness matrix. -/
theorem elemStrainEnergy_nonneg {dLoc : ℕ} {Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ}
    (hKe : Ke.PosSemidef) (ue : Fin dLoc → ℝ) : 0 ≤ elemStrainEnergy Ke ue := by
  simpa [elemStrainEnergy_def] using hKe.dotProduct_mulVec_nonneg ue

/-- For positive-semidefinite $K_e$, `elemStrainEnergy Ke ue = 0` iff $K_e u_e = 0$. -/
theorem elemStrainEnergy_eq_zero_iff {dLoc : ℕ} {Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ}
    (hKe : Ke.PosSemidef) (ue : Fin dLoc → ℝ) :
    elemStrainEnergy Ke ue = 0 ↔ Ke.mulVec ue = 0 := by
  simpa [elemStrainEnergy_def] using hKe.dotProduct_mulVec_zero_iff (x := ue)

section GlobalAssembly
variable {E : Type*} [Fintype E] {dLoc m : ℕ} (L : E → Matrix (Fin dLoc) (Fin m) ℝ)

/-- Global assembled finite-element stiffness matrix $K(w) = \sum_{e \in E} w_e L_e^T K_e L_e$. -/
def assembledStiffness (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) (w : E → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := ∑ e : E, w e • ((L e)ᵀ * Ke e * L e)
theorem assembledStiffness_def (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) (w : E → ℝ) :
    assembledStiffness L Ke w = ∑ e : E, w e • ((L e)ᵀ * Ke e * L e) := by rfl
@[simp, grind =] theorem assembledStiffness_zero_weights
    (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) : assembledStiffness L Ke 0 = 0 := by
  simp [assembledStiffness_def]
theorem assembledStiffness_add_weights (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) (w₁ w₂ : E → ℝ) :
    assembledStiffness L Ke (w₁ + w₂) =
      assembledStiffness L Ke w₁ + assembledStiffness L Ke w₂ := by
  simp only [assembledStiffness_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
theorem assembledStiffness_smul_weights (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ) (c : ℝ)
    (w : E → ℝ) : assembledStiffness L Ke (c • w) = c • assembledStiffness L Ke w := by
  simp only [assembledStiffness_def, Pi.smul_apply, smul_assoc, Finset.smul_sum]

/-- Bilinear virtual-work decomposition of `assembledStiffness`. -/
theorem dotProduct_assembledStiffness_mulVec (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (w : E → ℝ) (u v : Fin m → ℝ) :
    dotProduct u ((assembledStiffness L Ke w).mulVec v) =
      ∑ e : E, w e * dotProduct (elemDisp L u e) ((Ke e).mulVec (elemDisp L v e)) := by
  have hsum : (assembledStiffness L Ke w).mulVec v =
      ∑ e : E, w e • (((L e)ᵀ * Ke e * L e).mulVec v) := by
    ext i; simp only [assembledStiffness_def, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hsum, dotProduct_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose, elemDisp_def, elemDisp_def]

/-- Quadratic compliance identity: $u^T K(w) u = \sum_{e \in E} w_e u_e^T K_e u_e$. -/
theorem quad_assembledStiffness_eq_sum (Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ)
    (w : E → ℝ) (u : Fin m → ℝ) :
    dotProduct u ((assembledStiffness L Ke w).mulVec u) =
      ∑ e : E, w e * elemStrainEnergy (Ke e) (elemDisp L u e) :=
  dotProduct_assembledStiffness_mulVec L Ke w u u

/-- Assembling symmetric element stiffness matrices produces a symmetric global stiffness matrix. -/
theorem isSymm_assembledStiffness {Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ}
    (hKe : ∀ e : E, (Ke e).IsSymm) (w : E → ℝ) : (assembledStiffness L Ke w).IsSymm := by
  rw [Matrix.IsSymm, assembledStiffness_def, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (hKe e).eq, Matrix.mul_assoc]

/-- Assembling positive-semidefinite element stiffness matrices with nonnegative weights produces a
positive-semidefinite global stiffness matrix. -/
theorem posSemidef_assembledStiffness {Ke : E → Matrix (Fin dLoc) (Fin dLoc) ℝ}
    (hKe : ∀ e : E, (Ke e).PosSemidef) {w : E → ℝ} (hw : ∀ e : E, 0 ≤ w e) :
    (assembledStiffness L Ke w).PosSemidef := by
  rw [assembledStiffness_def]; refine Matrix.posSemidef_sum Finset.univ fun e _ ↦ ?_
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ((hKe e).conjTranspose_mul_mul_same (L e)).smul (hw e)

end GlobalAssembly

/-- Discrete quadratic total potential energy $\Pi_r(u) = \frac{1}{2} u^T K u - u^T f$. -/
noncomputable def discretePotentialEnergy {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (f u : Fin m → ℝ) : ℝ := (1 / 2 : ℝ) * dotProduct u (K.mulVec u) - dotProduct u f
theorem discretePotentialEnergy_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (f u : Fin m → ℝ) :
    discretePotentialEnergy K f u =
      (1 / 2 : ℝ) * dotProduct u (K.mulVec u) - dotProduct u f := by rfl
@[simp, grind =] theorem discretePotentialEnergy_zero_disp {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (f : Fin m → ℝ) : discretePotentialEnergy K f 0 = 0 := by simp [discretePotentialEnergy_def]
@[simp, grind =] theorem discretePotentialEnergy_zero_load {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) :
    discretePotentialEnergy K 0 u = (1 / 2 : ℝ) * dotProduct u (K.mulVec u) := by
  simp [discretePotentialEnergy_def]

end FiniteElementAssembly

/-! ### Plane-Stress $Q_1$ Bilinear Finite Element and Mesh Reduction -/

section PlaneStressQ1

private lemma sq_eq_zero_of_le_zero {x : ℝ} (h : x ^ 2 ≤ 0) : x = 0 :=
  sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg x))

/-- Isotropic 2D plane-stress constitutive matrix
$D(E_0, \nu) = \frac{E_0}{1 - \nu^2}\begin{pmatrix} 1 & \nu & 0 \\ \nu & 1 & 0 \\
0 & 0 & (1 - \nu)/2 \end{pmatrix}$. -/
noncomputable def planeStressMatrix (E₀ ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (E₀ / (1 - ν ^ 2)) • Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => ν | 0, 2 => 0 | 1, 0 => ν | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => (1 - ν) / 2
theorem planeStressMatrix_def (E₀ ν : ℝ) :
    planeStressMatrix E₀ ν = (E₀ / (1 - ν ^ 2)) • Matrix.of fun (i j : Fin 3) ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => ν | 0, 2 => 0 | 1, 0 => ν | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => (1 - ν) / 2 := by rfl

/-- Symmetry of `planeStressMatrix E₀ ν`. -/
theorem isSymm_planeStressMatrix (E₀ ν : ℝ) : (planeStressMatrix E₀ ν).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planeStressMatrix_def]

private lemma dotProduct_planeStressMatrix_mulVec (E₀ ν : ℝ) (ε : Fin 3 → ℝ) :
    dotProduct ε ((planeStressMatrix E₀ ν).mulVec ε) =
      (E₀ / (1 - ν ^ 2)) * ((ε 0 + ν * ε 1) ^ 2 + (1 - ν ^ 2) * ε 1 ^ 2 +
        ((1 - ν) / 2) * ε 2 ^ 2) := by
  simp only [planeStressMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue]; ring

/-- Positive definiteness of `planeStressMatrix E₀ ν` for $E_0 > 0$ and $-1 < \nu < 1$. -/
theorem posDef_planeStressMatrix {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) :
    (planeStressMatrix E₀ ν).PosDef := by
  have h1mν : 0 < 1 - ν := by linarith
  have h1mν2 : 0 < 1 - ν ^ 2 := by nlinarith
  have hHerm : (planeStressMatrix E₀ ν).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_planeStressMatrix E₀ ν).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun ε hε ↦ ?_
  change 0 < dotProduct ε ((planeStressMatrix E₀ ν).mulVec ε)
  rw [dotProduct_planeStressMatrix_mulVec]; refine mul_pos (div_pos hE₀ h1mν2) ?_
  by_contra hle; push Not at hle
  have hsq0 : 0 ≤ (ε 0 + ν * ε 1) ^ 2 := sq_nonneg _
  have hsq1 : 0 ≤ (1 - ν ^ 2) * ε 1 ^ 2 := by positivity
  have hsq2 : 0 ≤ ((1 - ν) / 2) * ε 2 ^ 2 := by positivity
  have he1 : ε 1 = 0 := sq_eq_zero_of_le_zero (by nlinarith)
  have he0 : ε 0 = 0 := by
    rw [he1, mul_zero, add_zero] at hsq0 hle; exact sq_eq_zero_of_le_zero (by linarith)
  have he2 : ε 2 = 0 := sq_eq_zero_of_le_zero (by nlinarith)
  exact hε (by ext i; fin_cases i <;> assumption)

/-- Bilinear reference shape functions $N_c(\xi, \eta)$ on $[0, 1]^2$ at corners $0:(0,0)$,
$1:(1,0)$, $2:(1,1)$, $3:(0,1)$: $(1 - \xi)(1 - \eta)$, $\xi(1 - \eta)$, $\xi\eta$,
$(1 - \xi)\eta$. -/
def q1RefShape (c : Fin 4) (ξ η : ℝ) : ℝ :=
  match c with | 0 => (1 - ξ) * (1 - η) | 1 => ξ * (1 - η) | 2 => ξ * η | 3 => (1 - ξ) * η
theorem q1RefShape_def (c : Fin 4) (ξ η : ℝ) : q1RefShape c ξ η = match c with
  | 0 => (1 - ξ) * (1 - η) | 1 => ξ * (1 - η) | 2 => ξ * η | 3 => (1 - ξ) * η := by rfl
@[simp, grind =] theorem q1RefShape_zero (ξ η : ℝ) : q1RefShape 0 ξ η = (1 - ξ) * (1 - η) := by rfl
@[simp, grind =] theorem q1RefShape_one (ξ η : ℝ) : q1RefShape 1 ξ η = ξ * (1 - η) := by rfl
@[simp, grind =] theorem q1RefShape_two (ξ η : ℝ) : q1RefShape 2 ξ η = ξ * η := by rfl
@[simp, grind =] theorem q1RefShape_three (ξ η : ℝ) : q1RefShape 3 ξ η = (1 - ξ) * η := by rfl

/-- Partition-of-unity identity $\sum_{c=0}^3 N_c(\xi, \eta) = 1$. -/
theorem sum_q1RefShape (ξ η : ℝ) : ∑ c : Fin 4, q1RefShape c ξ η = 1 := by
  simp only [Fin.sum_univ_four, q1RefShape_zero, q1RefShape_one, q1RefShape_two, q1RefShape_three]
  ring

/-- Partial derivative $\partial_\xi N_c(\xi, \eta)$ of `q1RefShape`. -/
def q1RefShapeDerivXi (c : Fin 4) (η : ℝ) : ℝ :=
  match c with | 0 => -(1 - η) | 1 => 1 - η | 2 => η | 3 => -η
theorem q1RefShapeDerivXi_def (c : Fin 4) (η : ℝ) :
    q1RefShapeDerivXi c η = match c with | 0 => -(1 - η) | 1 => 1 - η | 2 => η | 3 => -η := by rfl
@[simp, grind =] theorem q1RefShapeDerivXi_zero (η : ℝ) :
    q1RefShapeDerivXi 0 η = -(1 - η) := by rfl
@[simp, grind =] theorem q1RefShapeDerivXi_one (η : ℝ) : q1RefShapeDerivXi 1 η = 1 - η := by rfl
@[simp, grind =] theorem q1RefShapeDerivXi_two (η : ℝ) : q1RefShapeDerivXi 2 η = η := by rfl
@[simp, grind =] theorem q1RefShapeDerivXi_three (η : ℝ) : q1RefShapeDerivXi 3 η = -η := by rfl

/-- Partial derivative $\partial_\eta N_c(\xi, \eta)$ of `q1RefShape`. -/
def q1RefShapeDerivEta (c : Fin 4) (ξ : ℝ) : ℝ :=
  match c with | 0 => -(1 - ξ) | 1 => -ξ | 2 => ξ | 3 => 1 - ξ
theorem q1RefShapeDerivEta_def (c : Fin 4) (ξ : ℝ) :
    q1RefShapeDerivEta c ξ = match c with | 0 => -(1 - ξ) | 1 => -ξ | 2 => ξ | 3 => 1 - ξ := by rfl
@[simp, grind =] theorem q1RefShapeDerivEta_zero (ξ : ℝ) :
    q1RefShapeDerivEta 0 ξ = -(1 - ξ) := by rfl
@[simp, grind =] theorem q1RefShapeDerivEta_one (ξ : ℝ) : q1RefShapeDerivEta 1 ξ = -ξ := by rfl
@[simp, grind =] theorem q1RefShapeDerivEta_two (ξ : ℝ) : q1RefShapeDerivEta 2 ξ = ξ := by rfl
@[simp, grind =] theorem q1RefShapeDerivEta_three (ξ : ℝ) :
    q1RefShapeDerivEta 3 ξ = 1 - ξ := by rfl

/-- Exact $\xi$-derivative of `q1RefShape c · η`. -/
theorem hasDerivAt_q1RefShape_xi (c : Fin 4) (ξ η : ℝ) :
    HasDerivAt (fun s : ℝ ↦ q1RefShape c s η) (q1RefShapeDerivXi c η) ξ := by
  fin_cases c
  · simpa [q1RefShape_zero, q1RefShapeDerivXi_zero] using
      (HasDerivAt.sub (hasDerivAt_const ξ (1 : ℝ)) (hasDerivAt_id ξ)).mul_const (1 - η)
  · simpa [q1RefShape_one, q1RefShapeDerivXi_one] using (hasDerivAt_id ξ).mul_const (1 - η)
  · simpa [q1RefShape_two, q1RefShapeDerivXi_two] using (hasDerivAt_id ξ).mul_const η
  · simpa [q1RefShape_three, q1RefShapeDerivXi_three] using
      (HasDerivAt.sub (hasDerivAt_const ξ (1 : ℝ)) (hasDerivAt_id ξ)).mul_const η

/-- Exact $\eta$-derivative of `q1RefShape c ξ ·`. -/
theorem hasDerivAt_q1RefShape_eta (c : Fin 4) (ξ η : ℝ) :
    HasDerivAt (fun s : ℝ ↦ q1RefShape c ξ s) (q1RefShapeDerivEta c ξ) η := by
  fin_cases c
  · simpa [q1RefShape_zero, q1RefShapeDerivEta_zero] using
      (HasDerivAt.sub (hasDerivAt_const η (1 : ℝ)) (hasDerivAt_id η)).const_mul (1 - ξ)
  · simpa [q1RefShape_one, q1RefShapeDerivEta_one] using
      (HasDerivAt.sub (hasDerivAt_const η (1 : ℝ)) (hasDerivAt_id η)).const_mul ξ
  · simpa [q1RefShape_two, q1RefShapeDerivEta_two] using (hasDerivAt_id η).const_mul ξ
  · simpa [q1RefShape_three, q1RefShapeDerivEta_three] using (hasDerivAt_id η).const_mul (1 - ξ)

/-- Bilinear $2 \times 8$ displacement interpolation matrix $N(\xi, \eta)$ with $(2c)$ the $x$-DOF
and $(2c + 1)$ the $y$-DOF of corner $c$. -/
def q1InterpMatrix (ξ η : ℝ) : Matrix (Fin 2) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if j.val % 2 = i.val then q1RefShape ⟨j.val / 2, by omega⟩ ξ η else 0
theorem q1InterpMatrix_def (ξ η : ℝ) : q1InterpMatrix ξ η = Matrix.of fun i j ↦
    if j.val % 2 = i.val then q1RefShape ⟨j.val / 2, by omega⟩ ξ η else 0 := by rfl
@[simp, grind =] theorem q1InterpMatrix_apply (ξ η : ℝ) (i : Fin 2) (j : Fin 8) :
    q1InterpMatrix ξ η i j =
      if j.val % 2 = i.val then q1RefShape ⟨j.val / 2, by omega⟩ ξ η else 0 := by rfl

/-- Bilinear $3 \times 8$ engineering strain-displacement matrix $B(\xi, \eta)$ giving
$(\partial_\xi u_x, \partial_\eta u_y, \partial_\eta u_x + \partial_\xi u_y)$. -/
def q1StrainMatrix (ξ η : ℝ) : Matrix (Fin 3) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ let c : Fin 4 := ⟨j.val / 2, by omega⟩
    match i with
    | 0 => if j.val % 2 = 0 then q1RefShapeDerivXi c η else 0
    | 1 => if j.val % 2 = 1 then q1RefShapeDerivEta c ξ else 0
    | 2 => if j.val % 2 = 0 then q1RefShapeDerivEta c ξ else q1RefShapeDerivXi c η
theorem q1StrainMatrix_def (ξ η : ℝ) : q1StrainMatrix ξ η = Matrix.of fun i j ↦
    let c : Fin 4 := ⟨j.val / 2, by omega⟩
    match i with
    | 0 => if j.val % 2 = 0 then q1RefShapeDerivXi c η else 0
    | 1 => if j.val % 2 = 1 then q1RefShapeDerivEta c ξ else 0
    | 2 => if j.val % 2 = 0 then q1RefShapeDerivEta c ξ else q1RefShapeDerivXi c η := by rfl
@[simp, grind =] theorem q1StrainMatrix_apply (ξ η : ℝ) (i : Fin 3) (j : Fin 8) :
    q1StrainMatrix ξ η i j = let c : Fin 4 := ⟨j.val / 2, by omega⟩
      match i with
      | 0 => if j.val % 2 = 0 then q1RefShapeDerivXi c η else 0
      | 1 => if j.val % 2 = 1 then q1RefShapeDerivEta c ξ else 0
      | 2 => if j.val % 2 = 0 then q1RefShapeDerivEta c ξ else q1RefShapeDerivXi c η := by rfl

private lemma q1StrainMatrix_mulVec_zero (ξ η : ℝ) (ue : Fin 8 → ℝ) :
    ((q1StrainMatrix ξ η).mulVec ue) 0 = (ue 2 - ue 0) * (1 - η) + (ue 4 - ue 6) * η := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, q1StrainMatrix_apply]
  dsimp [q1RefShapeDerivXi]; ring

private lemma q1StrainMatrix_mulVec_one (ξ η : ℝ) (ue : Fin 8 → ℝ) :
    ((q1StrainMatrix ξ η).mulVec ue) 1 = (ue 7 - ue 1) * (1 - ξ) + (ue 5 - ue 3) * ξ := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, q1StrainMatrix_apply]
  dsimp [q1RefShapeDerivEta]; ring

private lemma q1StrainMatrix_mulVec_two (ξ η : ℝ) (ue : Fin 8 → ℝ) :
    ((q1StrainMatrix ξ η).mulVec ue) 2 = (ue 6 - ue 0) * (1 - ξ) + (ue 4 - ue 2) * ξ +
      (ue 3 - ue 1) * (1 - η) + (ue 5 - ue 7) * η := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, q1StrainMatrix_apply]
  dsimp [q1RefShapeDerivXi, q1RefShapeDerivEta]; ring

private lemma hasDerivAt_affine_eval (c₀ c₁ x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c₀ + s * c₁) c₁ x := by
  have hd := HasDerivAt.add (hasDerivAt_const x c₀) ((hasDerivAt_id x).mul_const c₁)
  rwa [zero_add, one_mul] at hd

/-- Exact $\xi$-derivative of $(N(\xi, \eta) u_e)_0$ equals $(B(\xi, \eta) u_e)_0$. -/
theorem hasDerivAt_q1InterpMatrix_mulVec_xi_zero (ξ η : ℝ) (ue : Fin 8 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((q1InterpMatrix s η).mulVec ue) 0)
      (((q1StrainMatrix ξ η).mulVec ue) 0) ξ := by
  have heq : (fun s : ℝ ↦ ((q1InterpMatrix s η).mulVec ue) 0) =
      fun s : ℝ ↦ (ue 0 * (1 - η) + ue 6 * η) + s * (((q1StrainMatrix ξ η).mulVec ue) 0) := by
    ext s; rw [q1StrainMatrix_mulVec_zero]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, q1InterpMatrix_apply]
    dsimp [q1RefShape]; ring
  rw [heq]; exact hasDerivAt_affine_eval _ _ ξ

/-- Exact $\eta$-derivative of $(N(\xi, \eta) u_e)_1$ equals $(B(\xi, \eta) u_e)_1$. -/
theorem hasDerivAt_q1InterpMatrix_mulVec_eta_one (ξ η : ℝ) (ue : Fin 8 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((q1InterpMatrix ξ s).mulVec ue) 1)
      (((q1StrainMatrix ξ η).mulVec ue) 1) η := by
  have heq : (fun s : ℝ ↦ ((q1InterpMatrix ξ s).mulVec ue) 1) =
      fun s : ℝ ↦ (ue 1 * (1 - ξ) + ue 3 * ξ) + s * (((q1StrainMatrix ξ η).mulVec ue) 1) := by
    ext s; rw [q1StrainMatrix_mulVec_one]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, q1InterpMatrix_apply]
    dsimp [q1RefShape]; ring
  rw [heq]; exact hasDerivAt_affine_eval _ _ η

/-- Exact shear-strain derivative: differentiating
$s \mapsto (N(\xi, \eta + s) u_e)_0 + (N(\xi + s, \eta) u_e)_1$ at $s = 0$ yields
$(B(\xi, \eta) u_e)_2 = \partial_\eta u_x + \partial_\xi u_y$. -/
theorem hasDerivAt_q1InterpMatrix_shear (ξ η : ℝ) (ue : Fin 8 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((q1InterpMatrix ξ (η + s)).mulVec ue) 0 +
        ((q1InterpMatrix (ξ + s) η).mulVec ue) 1) (((q1StrainMatrix ξ η).mulVec ue) 2) 0 := by
  have heq : (fun s : ℝ ↦ ((q1InterpMatrix ξ (η + s)).mulVec ue) 0 +
        ((q1InterpMatrix (ξ + s) η).mulVec ue) 1) =
      fun s : ℝ ↦ (((q1InterpMatrix ξ η).mulVec ue) 0 + ((q1InterpMatrix ξ η).mulVec ue) 1) +
        s * (((q1StrainMatrix ξ η).mulVec ue) 2) := by
    ext s; rw [q1StrainMatrix_mulVec_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, q1InterpMatrix_apply]
    dsimp [q1RefShape]; ring
  rw [heq]; exact hasDerivAt_affine_eval _ _ 0

/-- Unit-square $8 \times 8$ plane-stress $Q_1$ element stiffness matrix
$K_e(E_0, \nu) = \int_0^1 \int_0^1 B(\xi, \eta)^T D(E_0, \nu) B(\xi, \eta)\,d\eta\,d\xi$. -/
noncomputable def q1ElemStiffness (E₀ ν : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
    ((q1StrainMatrix ξ η)ᵀ * planeStressMatrix E₀ ν * q1StrainMatrix ξ η) i j
theorem q1ElemStiffness_def (E₀ ν : ℝ) : q1ElemStiffness E₀ ν = Matrix.of fun i j ↦
    ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
      ((q1StrainMatrix ξ η)ᵀ * planeStressMatrix E₀ ν * q1StrainMatrix ξ η) i j := by rfl

/-- Entrywise iterated-integral representation of `q1ElemStiffness`. -/
theorem q1ElemStiffness_eq_iteratedIntegral (E₀ ν : ℝ) (i j : Fin 8) :
    q1ElemStiffness E₀ ν i j = ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
      ((q1StrainMatrix ξ η)ᵀ * planeStressMatrix E₀ ν * q1StrainMatrix ξ η) i j := by rfl

private lemma intervalIntegral_quad_zero_one (c₀ c₁ c₂ : ℝ) :
    (∫ t in (0 : ℝ)..1, (c₀ + c₁ * t + c₂ * t ^ 2)) = c₀ + c₁ / 2 + c₂ / 3 := by
  let F : ℝ → ℝ := fun t ↦ c₀ * t + (c₁ / 2) * t ^ 2 + (c₂ / 3) * t ^ 3
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (c₀ + c₁ * t + c₂ * t ^ 2) t := fun t _ ↦ by
    have hd := HasDerivAt.add (HasDerivAt.add ((hasDerivAt_id t).const_mul c₀)
      ((hasDerivAt_pow 2 t).const_mul (c₁ / 2))) ((hasDerivAt_pow 3 t).const_mul (c₂ / 3))
    have hval : c₀ * 1 + c₁ / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) +
        c₂ / 3 * (((3 : ℕ) : ℝ) * t ^ (3 - 1)) = c₀ + c₁ * t + c₂ * t ^ 2 := by norm_num; ring
    rwa [hval] at hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2).intervalIntegrable 0 1)]
  dsimp [F]; ring

private lemma intervalIntegral_centered_quad (c₀ c₁ c₂ : ℝ) :
    (∫ t in (0 : ℝ)..1, (c₀ + c₁ * (t - 1 / 2) + c₂ * (t - 1 / 2) ^ 2)) = c₀ + c₂ / 12 := by
  have heq : (fun t : ℝ ↦ c₀ + c₁ * (t - 1 / 2) + c₂ * (t - 1 / 2) ^ 2) =
      fun t : ℝ ↦ (c₀ - c₁ / 2 + c₂ / 4) + (c₁ - c₂) * t + c₂ * t ^ 2 := by ext t; ring
  rw [heq, intervalIntegral_quad_zero_one]; ring

private lemma q1StrainMatrix_affine_eta (ξ η : ℝ) (k : Fin 3) (i : Fin 8) :
    q1StrainMatrix ξ η k i =
      q1StrainMatrix ξ 0 k i + (q1StrainMatrix 0 1 k i - q1StrainMatrix 0 0 k i) * η := by
  simp only [q1StrainMatrix_apply]
  fin_cases k <;> fin_cases i <;> dsimp [q1RefShapeDerivXi, q1RefShapeDerivEta] <;> ring

private lemma continuous_q1StrainMatrix (η : ℝ) (k : Fin 3) (i : Fin 8) :
    Continuous fun ξ : ℝ ↦ q1StrainMatrix ξ η k i := by
  simp only [q1StrainMatrix_apply]
  fin_cases k <;> fin_cases i <;> dsimp [q1RefShapeDerivXi, q1RefShapeDerivEta] <;> fun_prop

private lemma q1Integrand_simpson_eta (D : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 8) (ξ η : ℝ) :
    ((q1StrainMatrix ξ η)ᵀ * D * q1StrainMatrix ξ η) i j =
      (∑ r : Fin 3, ∑ s : Fin 3, q1StrainMatrix ξ 0 r i * D r s * q1StrainMatrix ξ 0 s j) +
      (∑ r : Fin 3, ∑ s : Fin 3,
        (q1StrainMatrix ξ 0 r i * D r s * (q1StrainMatrix 0 1 s j - q1StrainMatrix 0 0 s j) +
          (q1StrainMatrix 0 1 r i - q1StrainMatrix 0 0 r i) * D r s * q1StrainMatrix ξ 0 s j)) * η +
      (∑ r : Fin 3, ∑ s : Fin 3,
        (q1StrainMatrix 0 1 r i - q1StrainMatrix 0 0 r i) * D r s *
          (q1StrainMatrix 0 1 s j - q1StrainMatrix 0 0 s j)) * η ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  rw [q1StrainMatrix_affine_eta ξ η 0 i, q1StrainMatrix_affine_eta ξ η 1 i,
    q1StrainMatrix_affine_eta ξ η 2 i, q1StrainMatrix_affine_eta ξ η 0 j,
    q1StrainMatrix_affine_eta ξ η 1 j, q1StrainMatrix_affine_eta ξ η 2 j]; ring

private lemma intervalIntegrable_q1_inner (D : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 8) (ξ : ℝ) :
    IntervalIntegrable
      (fun η : ℝ ↦ ((q1StrainMatrix ξ η)ᵀ * D * q1StrainMatrix ξ η) i j) volume 0 1 := by
  rw [funext (q1Integrand_simpson_eta D i j ξ)]
  exact (by fun_prop : Continuous _).intervalIntegrable 0 1

private lemma intervalIntegrable_q1_outer (D : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 8) :
    IntervalIntegrable (fun ξ : ℝ ↦ ∫ η in (0 : ℝ)..1,
      ((q1StrainMatrix ξ η)ᵀ * D * q1StrainMatrix ξ η) i j) volume 0 1 := by
  have heq : (fun ξ : ℝ ↦ ∫ η in (0 : ℝ)..1,
      ((q1StrainMatrix ξ η)ᵀ * D * q1StrainMatrix ξ η) i j) = fun ξ ↦
      (∑ r : Fin 3, ∑ s : Fin 3, q1StrainMatrix ξ 0 r i * D r s * q1StrainMatrix ξ 0 s j) +
      (∑ r : Fin 3, ∑ s : Fin 3,
        (q1StrainMatrix ξ 0 r i * D r s * (q1StrainMatrix 0 1 s j - q1StrainMatrix 0 0 s j) +
          (q1StrainMatrix 0 1 r i - q1StrainMatrix 0 0 r i) * D r s * q1StrainMatrix ξ 0 s j)) / 2 +
      (∑ r : Fin 3, ∑ s : Fin 3, (q1StrainMatrix 0 1 r i - q1StrainMatrix 0 0 r i) * D r s *
          (q1StrainMatrix 0 1 s j - q1StrainMatrix 0 0 s j)) / 3 := by
    ext ξ; simp only [q1Integrand_simpson_eta D i j ξ]; exact intervalIntegral_quad_zero_one _ _ _
  rw [heq]; have hc := continuous_q1StrainMatrix 0
  exact (by fun_prop : Continuous _).intervalIntegrable 0 1

private lemma sum_intervalIntegral_mul {ι : Type*} {s : Finset ι} (c : ι → ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    (∑ i ∈ s, c i * ∫ t in (0 : ℝ)..1, f i t) = ∫ t in (0 : ℝ)..1, ∑ i ∈ s, c i * f i t := by
  have hpush : (∑ i ∈ s, c i * ∫ t in (0 : ℝ)..1, f i t) =
      ∑ i ∈ s, ∫ t in (0 : ℝ)..1, c i * f i t :=
    Finset.sum_congr rfl fun i _ ↦ (intervalIntegral.integral_const_mul (c i) (f i)).symm
  rw [hpush]; exact (intervalIntegral.integral_finsetSum fun i hi ↦ (hf i hi).const_mul (c i)).symm

private lemma sum_mul_iteratedIntegral_q1 (D : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 8 → Fin 8 → ℝ) :
    (∑ a : Fin 8, ∑ b : Fin 8, α a b * ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
      ((q1StrainMatrix ξ η)ᵀ * D * q1StrainMatrix ξ η) a b) =
    ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
      ∑ a : Fin 8, ∑ b : Fin 8, α a b * ((q1StrainMatrix ξ η)ᵀ * D * q1StrainMatrix ξ η) a b := by
  rw [← Fintype.sum_prod_type', sum_intervalIntegral_mul (fun p : Fin 8 × Fin 8 ↦ α p.1 p.2)
    (fun p ξ ↦ ∫ η in (0 : ℝ)..1, ((q1StrainMatrix ξ η)ᵀ * D * q1StrainMatrix ξ η) p.1 p.2)
    (fun p _ ↦ intervalIntegrable_q1_outer D p.1 p.2)]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [sum_intervalIntegral_mul (fun p : Fin 8 × Fin 8 ↦ α p.1 p.2)
    (fun p η ↦ ((q1StrainMatrix ξ η)ᵀ * D * q1StrainMatrix ξ η) p.1 p.2)
    (fun p _ ↦ intervalIntegrable_q1_inner D p.1 p.2 ξ)]
  exact intervalIntegral.integral_congr fun η _ ↦ Fintype.sum_prod_type'
    (fun a b ↦ α a b * ((q1StrainMatrix ξ η)ᵀ * D * q1StrainMatrix ξ η) a b)

/-- Exact bilinear integral identity for `q1ElemStiffness`. -/
theorem dotProduct_q1ElemStiffness_mulVec_eq_iteratedIntegral (E₀ ν : ℝ) (u v : Fin 8 → ℝ) :
    dotProduct u ((q1ElemStiffness E₀ ν).mulVec v) = ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
      dotProduct ((q1StrainMatrix ξ η).mulVec u)
        ((planeStressMatrix E₀ ν).mulVec ((q1StrainMatrix ξ η).mulVec v)) := by
  have hL : dotProduct u ((q1ElemStiffness E₀ ν).mulVec v) =
      ∑ a : Fin 8, ∑ b : Fin 8, (u a * v b) * ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
        ((q1StrainMatrix ξ η)ᵀ * planeStressMatrix E₀ ν * q1StrainMatrix ξ η) a b := by
    simp only [dotProduct, Matrix.mulVec, q1ElemStiffness_eq_iteratedIntegral, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hL, sum_mul_iteratedIntegral_q1]
  refine intervalIntegral.integral_congr fun ξ _ ↦ intervalIntegral.integral_congr fun η _ ↦ ?_
  have hquad : dotProduct ((q1StrainMatrix ξ η).mulVec u)
        ((planeStressMatrix E₀ ν).mulVec ((q1StrainMatrix ξ η).mulVec v)) =
      dotProduct u
        (((q1StrainMatrix ξ η)ᵀ * planeStressMatrix E₀ ν * q1StrainMatrix ξ η).mulVec v) := by
    symm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [hquad]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Exact quadratic strain-energy integral identity for `q1ElemStiffness`. -/
theorem elemStrainEnergy_q1ElemStiffness_eq_iteratedIntegral (E₀ ν : ℝ) (ue : Fin 8 → ℝ) :
    elemStrainEnergy (q1ElemStiffness E₀ ν) ue = ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
      dotProduct ((q1StrainMatrix ξ η).mulVec ue)
        ((planeStressMatrix E₀ ν).mulVec ((q1StrainMatrix ξ η).mulVec ue)) := by
  rw [elemStrainEnergy_def, dotProduct_q1ElemStiffness_mulVec_eq_iteratedIntegral]

private noncomputable def q1ModeM0 (ue : Fin 8 → ℝ) : ℝ := ((ue 2 - ue 0) + (ue 4 - ue 6)) / 2
private noncomputable def q1ModeM1 (ue : Fin 8 → ℝ) : ℝ := ((ue 7 - ue 1) + (ue 5 - ue 3)) / 2
private noncomputable def q1ModeG (ue : Fin 8 → ℝ) : ℝ :=
  ((ue 6 - ue 0) + (ue 4 - ue 2) + (ue 3 - ue 1) + (ue 5 - ue 7)) / 2
private def q1ModeD0 (ue : Fin 8 → ℝ) : ℝ := (ue 4 - ue 6) - (ue 2 - ue 0)
private def q1ModeD1 (ue : Fin 8 → ℝ) : ℝ := (ue 5 - ue 3) - (ue 7 - ue 1)

private lemma elemStrainEnergy_q1ElemStiffness_eq_modes (E₀ ν : ℝ) (ue : Fin 8 → ℝ) :
    elemStrainEnergy (q1ElemStiffness E₀ ν) ue = (E₀ / (1 - ν ^ 2)) *
      ((q1ModeM0 ue + ν * q1ModeM1 ue) ^ 2 + (1 - ν ^ 2) * q1ModeM1 ue ^ 2 +
        ((1 - ν) / 2) * q1ModeG ue ^ 2 + ((3 - ν) / 24) * (q1ModeD0 ue ^ 2 + q1ModeD1 ue ^ 2)) := by
  set c := E₀ / (1 - ν ^ 2); rw [elemStrainEnergy_q1ElemStiffness_eq_iteratedIntegral]
  have hinner : ∀ ξ : ℝ, (∫ η in (0 : ℝ)..1, dotProduct ((q1StrainMatrix ξ η).mulVec ue)
        ((planeStressMatrix E₀ ν).mulVec ((q1StrainMatrix ξ η).mulVec ue))) =
      (c * ((q1ModeM0 ue + ν * q1ModeM1 ue) ^ 2 + (1 - ν ^ 2) * q1ModeM1 ue ^ 2 +
          ((1 - ν) / 2) * q1ModeG ue ^ 2 + (1 / 12) * q1ModeD0 ue ^ 2 +
          ((1 - ν) / 24) * q1ModeD1 ue ^ 2)) +
      (c * (2 * (q1ModeM1 ue + ν * q1ModeM0 ue) * q1ModeD1 ue +
          (1 - ν) * q1ModeG ue * q1ModeD0 ue)) * (ξ - 1 / 2) +
      (c * (q1ModeD1 ue ^ 2 + ((1 - ν) / 2) * q1ModeD0 ue ^ 2)) * (ξ - 1 / 2) ^ 2 := fun ξ ↦ by
    have heq : (fun η : ℝ ↦ dotProduct ((q1StrainMatrix ξ η).mulVec ue)
          ((planeStressMatrix E₀ ν).mulVec ((q1StrainMatrix ξ η).mulVec ue))) = fun η ↦
        (c * ((q1ModeM0 ue + ν * (q1ModeM1 ue + q1ModeD1 ue * (ξ - 1 / 2))) ^ 2 +
            (1 - ν ^ 2) * (q1ModeM1 ue + q1ModeD1 ue * (ξ - 1 / 2)) ^ 2 +
            ((1 - ν) / 2) * (q1ModeG ue + q1ModeD0 ue * (ξ - 1 / 2)) ^ 2)) +
        (c * (2 * (q1ModeM0 ue + ν * (q1ModeM1 ue + q1ModeD1 ue * (ξ - 1 / 2))) * q1ModeD0 ue +
            (1 - ν) * (q1ModeG ue + q1ModeD0 ue * (ξ - 1 / 2)) * q1ModeD1 ue)) * (η - 1 / 2) +
        (c * (q1ModeD0 ue ^ 2 + ((1 - ν) / 2) * q1ModeD1 ue ^ 2)) * (η - 1 / 2) ^ 2 := by
      ext η; rw [dotProduct_planeStressMatrix_mulVec, q1StrainMatrix_mulVec_zero,
        q1StrainMatrix_mulVec_one, q1StrainMatrix_mulVec_two]
      dsimp [c, q1ModeM0, q1ModeM1, q1ModeG, q1ModeD0, q1ModeD1]; ring
    rw [heq, intervalIntegral_centered_quad]; ring
  simp only [hinner]; rw [intervalIntegral_centered_quad]; ring

/-- Symmetry of the $8 \times 8$ $Q_1$ plane-stress element stiffness matrix. -/
theorem isSymm_q1ElemStiffness (E₀ ν : ℝ) : (q1ElemStiffness E₀ ν).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, q1ElemStiffness_eq_iteratedIntegral]
  refine intervalIntegral.integral_congr fun ξ _ ↦ intervalIntegral.integral_congr fun η _ ↦ ?_
  have hsymm : ((q1StrainMatrix ξ η)ᵀ * planeStressMatrix E₀ ν * q1StrainMatrix ξ η).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_planeStressMatrix E₀ ν).eq, Matrix.mul_assoc]
  exact hsymm.apply i j

/-- Positive semidefiniteness of `q1ElemStiffness E₀ ν` for $E_0 > 0$ and $-1 < \nu < 1$. -/
theorem posSemidef_q1ElemStiffness {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) :
    (q1ElemStiffness E₀ ν).PosSemidef := by
  have h1mν : 0 < 1 - ν := by linarith
  have h3mν : 0 < 3 - ν := by linarith
  have h1mν2 : 0 < 1 - ν ^ 2 := by nlinarith
  have hHerm : (q1ElemStiffness E₀ ν).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_q1ElemStiffness E₀ ν).eq
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun ue ↦ ?_
  change 0 ≤ elemStrainEnergy (q1ElemStiffness E₀ ν) ue
  rw [elemStrainEnergy_q1ElemStiffness_eq_modes]; positivity

/-- Exact three-parameter rigid-body kernel characterization of `q1ElemStiffness` for $E_0 > 0$ and
$-1 < \nu < 1$. -/
theorem elemStrainEnergy_q1ElemStiffness_eq_zero_iff {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν)
    (hν_lt : ν < 1) (ue : Fin 8 → ℝ) :
    elemStrainEnergy (q1ElemStiffness E₀ ν) ue = 0 ↔
      ∃ a₀ b₀ ω : ℝ, ue 0 = a₀ ∧ ue 1 = b₀ ∧ ue 2 = a₀ ∧ ue 3 = b₀ - ω ∧
        ue 4 = a₀ + ω ∧ ue 5 = b₀ - ω ∧ ue 6 = a₀ + ω ∧ ue 7 = b₀ := by
  have h1mν : 0 < 1 - ν := by linarith
  have h3mν : 0 < 3 - ν := by linarith
  have h1mν2 : 0 < 1 - ν ^ 2 := by nlinarith
  have hcoef : 0 < E₀ / (1 - ν ^ 2) := div_pos hE₀ h1mν2
  rw [elemStrainEnergy_q1ElemStiffness_eq_modes]; constructor
  · intro hz
    have hsum := (mul_eq_zero.mp hz).resolve_left hcoef.ne'
    have hs1 : 0 ≤ (q1ModeM0 ue + ν * q1ModeM1 ue) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (1 - ν ^ 2) * q1ModeM1 ue ^ 2 := by positivity
    have hs3 : 0 ≤ ((1 - ν) / 2) * q1ModeG ue ^ 2 := by positivity
    have hs4 : 0 ≤ ((3 - ν) / 24) * (q1ModeD0 ue ^ 2 + q1ModeD1 ue ^ 2) := by positivity
    have hm1 : q1ModeM1 ue = 0 := sq_eq_zero_of_le_zero (by nlinarith)
    have hm0 : q1ModeM0 ue = 0 := by
      rw [hm1, mul_zero, add_zero] at hs1 hsum; exact sq_eq_zero_of_le_zero (by linarith)
    have hg : q1ModeG ue = 0 := sq_eq_zero_of_le_zero (by nlinarith)
    have hd0 : q1ModeD0 ue = 0 := sq_eq_zero_of_le_zero (by nlinarith [sq_nonneg (q1ModeD1 ue)])
    have hd1 : q1ModeD1 ue = 0 := sq_eq_zero_of_le_zero (by nlinarith [sq_nonneg (q1ModeD0 ue)])
    dsimp [q1ModeM0, q1ModeM1, q1ModeG, q1ModeD0, q1ModeD1] at hm0 hm1 hg hd0 hd1
    refine ⟨ue 0, ue 1, ue 6 - ue 0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a₀, b₀, ω, h0, h1, h2, h3, h4, h5, h6, h7⟩
    dsimp [q1ModeM0, q1ModeM1, q1ModeG, q1ModeD0, q1ModeD1]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]; ring

/-- Clamping the left-edge corners $0:(0, 0)$ (DOFs `0, 1`) and $3:(0, 1)$ (DOFs `6, 7`) eliminates
all rigid-body modes of `q1ElemStiffness`. -/
theorem eq_zero_of_leftEdge_zero_of_q1StrainEnergy_zero {E₀ ν : ℝ} (hE₀ : 0 < E₀)
    (hν_gt : -1 < ν) (hν_lt : ν < 1) {ue : Fin 8 → ℝ}
    (h0 : ue 0 = 0) (h1 : ue 1 = 0) (h6 : ue 6 = 0) (h7 : ue 7 = 0)
    (hE : elemStrainEnergy (q1ElemStiffness E₀ ν) ue = 0) : ue = 0 := by
  obtain ⟨a₀, b₀, ω, e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
    (elemStrainEnergy_q1ElemStiffness_eq_zero_iff hE₀ hν_gt hν_lt ue).mp hE
  ext i; fin_cases i <;> [exact h0; exact h1; (change ue 2 = 0; linarith);
    (change ue 3 = 0; linarith); (change ue 4 = 0; linarith); (change ue 5 = 0; linarith);
    exact h6; exact h7]

/-- Signed vertical reflection matrix on the 8 element DOFs, swapping corners
$0:(0,0) \leftrightarrow 3:(0,1)$ and $1:(1,0) \leftrightarrow 2:(1,1)$ with $+1$ on even ($x$)
indices and $-1$ on odd ($y$) indices. -/
def q1ReflectY : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun (i j : Fin 8) ↦ match i, j with
    | 0, 6 => 1 | 1, 7 => -1 | 2, 4 => 1 | 3, 5 => -1
    | 4, 2 => 1 | 5, 3 => -1 | 6, 0 => 1 | 7, 1 => -1 | _, _ => 0
theorem q1ReflectY_def : q1ReflectY = Matrix.of fun (i j : Fin 8) ↦ match i, j with
    | 0, 6 => 1 | 1, 7 => -1 | 2, 4 => 1 | 3, 5 => -1
    | 4, 2 => 1 | 5, 3 => -1 | 6, 0 => 1 | 7, 1 => -1 | _, _ => 0 := by rfl
@[simp, grind =] theorem q1ReflectY_apply (i j : Fin 8) :
    q1ReflectY i j = match i, j with
      | 0, 6 => 1 | 1, 7 => -1 | 2, 4 => 1 | 3, 5 => -1
      | 4, 2 => 1 | 5, 3 => -1 | 6, 0 => 1 | 7, 1 => -1 | _, _ => 0 := by rfl

/-- `q1ReflectY` is symmetric ($R_y^T = R_y$). -/
theorem q1ReflectY_transpose : q1ReflectYᵀ = q1ReflectY := by
  ext i j; simp only [Matrix.transpose_apply, q1ReflectY_apply]; fin_cases i <;> fin_cases j <;> rfl

private def q1ReflectIdx : Fin 8 → Fin 8 := ![6, 7, 4, 5, 2, 3, 0, 1]

private lemma q1ReflectY_eq_zero_of_ne {i k : Fin 8} (hk : k ≠ q1ReflectIdx i) :
    q1ReflectY i k = 0 := by
  fin_cases i <;> fin_cases k <;> first | rfl | exact absurd rfl hk

/-- `q1ReflectY` is an orthogonal involution ($R_y^2 = I_8$). -/
theorem q1ReflectY_mul_self : q1ReflectY * q1ReflectY = 1 := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (q1ReflectIdx i)
    (fun k _ hk ↦ by rw [q1ReflectY_eq_zero_of_ne hk, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases hij : i = j
  · subst hij; fin_cases i <;> norm_num [q1ReflectIdx, q1ReflectY_apply]
  · rw [Matrix.one_apply_ne hij]
    have hne : j ≠ q1ReflectIdx (q1ReflectIdx i) := by
      fin_cases i <;> simpa [q1ReflectIdx] using Ne.symm hij
    rw [q1ReflectY_eq_zero_of_ne hne, mul_zero]

private lemma q1StrainMatrix_mul_q1ReflectY (ξ η : ℝ) :
    q1StrainMatrix ξ (1 - η) * q1ReflectY =
      Matrix.diagonal (![1, 1, -1] : Fin 3 → ℝ) * q1StrainMatrix ξ η := by
  ext k j; simp only [Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_three,
    q1StrainMatrix_apply, q1ReflectY_apply, Matrix.diagonal_apply]
  fin_cases k <;> fin_cases j <;> dsimp [q1RefShapeDerivXi, q1RefShapeDerivEta] <;> norm_num

private lemma planeStressMatrix_conj_diagReflect (E₀ ν : ℝ) :
    (Matrix.diagonal (![1, 1, -1] : Fin 3 → ℝ))ᵀ * planeStressMatrix E₀ ν *
      Matrix.diagonal (![1, 1, -1] : Fin 3 → ℝ) = planeStressMatrix E₀ ν := by
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, planeStressMatrix_def]

private lemma quad_matrix_apply_sum (R M : Matrix (Fin 8) (Fin 8) ℝ) (i j : Fin 8) :
    (Rᵀ * M * R) i j = ∑ a : Fin 8, ∑ b : Fin 8, (Rᵀ i a * R b j) * M a b := by
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Exact vertical reflection invariance of `q1ElemStiffness`:
$R_y^T K_e(E_0, \nu) R_y = K_e(E_0, \nu)$. -/
theorem q1ReflectY_conj_q1ElemStiffness (E₀ ν : ℝ) :
    q1ReflectYᵀ * q1ElemStiffness E₀ ν * q1ReflectY = q1ElemStiffness E₀ ν := by
  ext i j; rw [quad_matrix_apply_sum]
  simp only [q1ElemStiffness_eq_iteratedIntegral]; rw [sum_mul_iteratedIntegral_q1]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  simp only [← quad_matrix_apply_sum]
  have hflip : (∫ η in (0 : ℝ)..1, (q1ReflectYᵀ *
        ((q1StrainMatrix ξ (1 - η))ᵀ * planeStressMatrix E₀ ν * q1StrainMatrix ξ (1 - η)) *
          q1ReflectY) i j) = ∫ η in (0 : ℝ)..1, (q1ReflectYᵀ *
        ((q1StrainMatrix ξ η)ᵀ * planeStressMatrix E₀ ν * q1StrainMatrix ξ η) *
          q1ReflectY) i j := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun η : ℝ ↦ (q1ReflectYᵀ *
        ((q1StrainMatrix ξ η)ᵀ * planeStressMatrix E₀ ν * q1StrainMatrix ξ η) * q1ReflectY) i j) 1
    norm_num at h; exact h
  rw [← hflip]; refine intervalIntegral.integral_congr fun η _ ↦ ?_
  let S := Matrix.diagonal (![1, 1, -1] : Fin 3 → ℝ)
  have hB : q1StrainMatrix ξ (1 - η) * q1ReflectY = S * q1StrainMatrix ξ η :=
    q1StrainMatrix_mul_q1ReflectY ξ η
  have hBT : q1ReflectYᵀ * (q1StrainMatrix ξ (1 - η))ᵀ = (q1StrainMatrix ξ η)ᵀ * Sᵀ := by
    rw [← Matrix.transpose_mul, hB, Matrix.transpose_mul]
  have hpt : q1ReflectYᵀ *
      ((q1StrainMatrix ξ (1 - η))ᵀ * planeStressMatrix E₀ ν * q1StrainMatrix ξ (1 - η)) *
        q1ReflectY = (q1StrainMatrix ξ η)ᵀ * planeStressMatrix E₀ ν * q1StrainMatrix ξ η := calc
    _ = (q1ReflectYᵀ * (q1StrainMatrix ξ (1 - η))ᵀ) * planeStressMatrix E₀ ν *
          (q1StrainMatrix ξ (1 - η) * q1ReflectY) := by simp only [Matrix.mul_assoc]
    _ = (q1StrainMatrix ξ η)ᵀ * (Sᵀ * planeStressMatrix E₀ ν * S) * q1StrainMatrix ξ η := by
        rw [hBT, hB]; simp only [Matrix.mul_assoc]
    _ = (q1StrainMatrix ξ η)ᵀ * planeStressMatrix E₀ ν * q1StrainMatrix ξ η := by
        rw [planeStressMatrix_conj_diagReflect]
  rw [hpt]

/-- Column-major global DOF index $2 (i_x (\mathrm{nely} + 1) + i_y) + d$ of node $(i_x, i_y)$ and
component $d \in \mathrm{Fin}\,2$. -/
def nodeDof2D (nelx nely : ℕ) (node : Fin (nelx + 1) × Fin (nely + 1)) (dir : Fin 2) :
    Fin (dofCount2D nelx nely) :=
  ⟨2 * (node.1.val * (nely + 1) + node.2.val) + dir.val, by
    rw [dofCount2D_def]; have hx := node.1.isLt; have hy := node.2.isLt; have hd := dir.isLt
    nlinarith⟩
@[simp, grind =] theorem nodeDof2D_val (nelx nely : ℕ)
    (node : Fin (nelx + 1) × Fin (nely + 1)) (dir : Fin 2) :
    (nodeDof2D nelx nely node dir).val =
      2 * (node.1.val * (nely + 1) + node.2.val) + dir.val := by rfl

/-- Left-edge characterization: `nodeDof2D` is $< 2(\mathrm{nely} + 1)$ iff $i_x = 0$. -/
@[grind =] theorem nodeDof2D_lt_leftEdge_iff (nelx nely : ℕ)
    (node : Fin (nelx + 1) × Fin (nely + 1)) (dir : Fin 2) :
    (nodeDof2D nelx nely node dir).val < 2 * (nely + 1) ↔ node.1.val = 0 := by
  rw [nodeDof2D_val]; have hy := node.2.isLt; have hd := dir.isLt
  exact ⟨fun hlt ↦ by by_contra hne; have hx := Nat.pos_of_ne_zero hne; nlinarith,
    fun hx ↦ by rw [hx]; nlinarith⟩

/-- Grid node coordinates of corner $c \in \{0, 1, 2, 3\}$ of 2D element $p = (i_x, i_y)$:
$0:(i_x, i_y)$, $1:(i_x + 1, i_y)$, $2:(i_x + 1, i_y + 1)$, $3:(i_x, i_y + 1)$. -/
def q1CornerNode2D {nelx nely : ℕ} (p : Fin nelx × Fin nely) (c : Fin 4) :
    Fin (nelx + 1) × Fin (nely + 1) :=
  match c with
  | 0 => (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  | 1 => (⟨p.1.val + 1, by omega⟩, ⟨p.2.val, by omega⟩)
  | 2 => (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩)
  | 3 => (⟨p.1.val, by omega⟩, ⟨p.2.val + 1, by omega⟩)
theorem q1CornerNode2D_def {nelx nely : ℕ} (p : Fin nelx × Fin nely) (c : Fin 4) :
    q1CornerNode2D p c = match c with
      | 0 => (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
      | 1 => (⟨p.1.val + 1, by omega⟩, ⟨p.2.val, by omega⟩)
      | 2 => (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩)
      | 3 => (⟨p.1.val, by omega⟩, ⟨p.2.val + 1, by omega⟩) := by rfl

/-- Global DOF index corresponding to local DOF $i \in \mathrm{Fin}\,8$ of 2D element $p$. -/
def q1LocalDof2D (nelx nely : ℕ) (p : Fin nelx × Fin nely) (i : Fin 8) :
    Fin (dofCount2D nelx nely) :=
  nodeDof2D nelx nely (q1CornerNode2D p ⟨i.val / 2, by omega⟩) ⟨i.val % 2, by omega⟩
theorem q1LocalDof2D_def (nelx nely : ℕ) (p : Fin nelx × Fin nely) (i : Fin 8) :
    q1LocalDof2D nelx nely p i =
      nodeDof2D nelx nely (q1CornerNode2D p ⟨i.val / 2, by omega⟩) ⟨i.val % 2, by omega⟩ := by rfl

/-- Element-to-global $8 \times m$ DOF extraction matrix $L_p$ on a structured `nelx × nely` mesh
using column-major node numbering. -/
def q1LocalToGlobal2D (nelx nely : ℕ) (p : Fin nelx × Fin nely) :
    Matrix (Fin 8) (Fin (dofCount2D nelx nely)) ℝ :=
  Matrix.of fun i g ↦ if g = q1LocalDof2D nelx nely p i then 1 else 0
theorem q1LocalToGlobal2D_def (nelx nely : ℕ) (p : Fin nelx × Fin nely) :
    q1LocalToGlobal2D nelx nely p =
      Matrix.of fun i g ↦ if g = q1LocalDof2D nelx nely p i then 1 else 0 := by rfl
@[simp, grind =] theorem q1LocalToGlobal2D_apply (nelx nely : ℕ) (p : Fin nelx × Fin nely)
    (i : Fin 8) (g : Fin (dofCount2D nelx nely)) :
    q1LocalToGlobal2D nelx nely p i g = if g = q1LocalDof2D nelx nely p i then 1 else 0 := by rfl
@[simp, grind =] theorem elemDisp_q1LocalToGlobal2D_apply (nelx nely : ℕ)
    (u : Fin (dofCount2D nelx nely) → ℝ) (p : Fin nelx × Fin nely) (i : Fin 8) :
    elemDisp (q1LocalToGlobal2D nelx nely) u p i = u (q1LocalDof2D nelx nely p i) := by
  simp [elemDisp_def, Matrix.mulVec, dotProduct]

/-- Global discrete Korn/uniqueness theorem for a clamped left edge on a `nelx × nely` mesh with
$1 \le \mathrm{nely}$, $E_0 > 0$, and $-1 < \nu < 1$. -/
theorem eq_zero_of_fixedLeftEdge_of_forall_q1StrainEnergy_zero {nelx nely : ℕ} (hnely : 1 ≤ nely)
    {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1)
    {u : Fin (dofCount2D nelx nely) → ℝ}
    (hleft : ∀ g : Fin (dofCount2D nelx nely), g.val < 2 * (nely + 1) → u g = 0)
    (hstrain : ∀ p : Fin nelx × Fin nely,
      elemStrainEnergy (q1ElemStiffness E₀ ν) (elemDisp (q1LocalToGlobal2D nelx nely) u p) = 0) :
    u = 0 := by
  have hnode : ∀ (nx : ℕ) (hnx : nx < nelx + 1) (ny : Fin (nely + 1)) (dir : Fin 2),
      u (nodeDof2D nelx nely (⟨nx, hnx⟩, ny) dir) = 0 := by
    intro nx; induction nx with
    | zero =>
      exact fun hnx ny dir ↦
        hleft _ ((nodeDof2D_lt_leftEdge_iff nelx nely (⟨0, hnx⟩, ny) dir).mpr rfl)
    | succ nx ih =>
      intro hnx ny dir; let iy : ℕ := min ny.val (nely - 1)
      have hiy : iy < nely := lt_of_le_of_lt (min_le_right _ _) (by omega)
      let p : Fin nelx × Fin nely := (⟨nx, by omega⟩, ⟨iy, hiy⟩)
      have hue := eq_zero_of_leftEdge_zero_of_q1StrainEnergy_zero hE₀ hν_gt hν_lt
        (by simpa [q1LocalDof2D_def, q1CornerNode2D_def, p] using ih (by omega) ⟨iy, by omega⟩ 0)
        (by simpa [q1LocalDof2D_def, q1CornerNode2D_def, p] using ih (by omega) ⟨iy, by omega⟩ 1)
        (by simpa [q1LocalDof2D_def, q1CornerNode2D_def, p] using
          ih (by omega) ⟨iy + 1, by omega⟩ 0)
        (by simpa [q1LocalDof2D_def, q1CornerNode2D_def, p] using
          ih (by omega) ⟨iy + 1, by omega⟩ 1) (hstrain p)
      by_cases hny : ny.val < nely
      · rw [show ny = ⟨iy, by omega⟩ from Fin.ext (by dsimp [iy]; omega)]; fin_cases dir <;>
          [exact (by simpa [q1LocalDof2D_def, q1CornerNode2D_def, p] using congrFun hue 2);
           exact (by simpa [q1LocalDof2D_def, q1CornerNode2D_def, p] using congrFun hue 3)]
      · rw [show ny = ⟨iy + 1, by omega⟩ from Fin.ext (by dsimp [iy]; have := ny.isLt; omega)]
        fin_cases dir <;>
          [exact (by simpa [q1LocalDof2D_def, q1CornerNode2D_def, p] using congrFun hue 4);
           exact (by simpa [q1LocalDof2D_def, q1CornerNode2D_def, p] using congrFun hue 5)]
  ext g; have hg : g.val < 2 * (nelx + 1) * (nely + 1) := by rw [← dofCount2D_def]; exact g.isLt
  have hg_lt : g.val / 2 < (nelx + 1) * (nely + 1) :=
    (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by nlinarith)
  let nx : Fin (nelx + 1) := ⟨(g.val / 2) / (nely + 1),
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr hg_lt⟩
  let ny : Fin (nely + 1) := ⟨(g.val / 2) % (nely + 1), Nat.mod_lt _ (by positivity)⟩
  let dir : Fin 2 := ⟨g.val % 2, Nat.mod_lt _ (by positivity)⟩
  have hg_eq : g = nodeDof2D nelx nely (nx, ny) dir := by
    apply Fin.ext; rw [nodeDof2D_val]
    have hdiv : (g.val / 2) / (nely + 1) * (nely + 1) + (g.val / 2) % (nely + 1) = g.val / 2 := by
      simpa [Nat.mul_comm] using Nat.div_add_mod (g.val / 2) (nely + 1)
    dsimp [nx, ny, dir]; rw [hdiv]; exact (Nat.div_add_mod g.val 2).symm
  rw [hg_eq]; exact hnode nx.val nx.isLt ny dir

/-- Continuum-to-discrete total potential energy identity across a structured `nelx × nely`
unit-square $Q_1$ plane-stress mesh. -/
theorem sum_q1Strain_integral_eq_discretePotentialEnergy (nelx nely : ℕ) (E₀ ν : ℝ)
    (ρ : Fin nelx × Fin nely → ℝ) (f u : Fin (dofCount2D nelx nely) → ℝ) :
    (∑ p : Fin nelx × Fin nely, (1 / 2 : ℝ) * ρ p *
        ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
          dotProduct ((q1StrainMatrix ξ η).mulVec (elemDisp (q1LocalToGlobal2D nelx nely) u p))
            ((planeStressMatrix E₀ ν).mulVec
              ((q1StrainMatrix ξ η).mulVec (elemDisp (q1LocalToGlobal2D nelx nely) u p)))) -
      dotProduct u f =
    discretePotentialEnergy
      (assembledStiffness (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) ρ) f u := by
  rw [discretePotentialEnergy_def, quad_assembledStiffness_eq_sum, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← elemStrainEnergy_q1ElemStiffness_eq_iteratedIntegral]; ring

end PlaneStressQ1

end Papers.arxiv_1902_00877

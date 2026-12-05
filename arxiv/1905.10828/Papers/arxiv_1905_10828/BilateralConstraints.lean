module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bilateral Holonomic Constraints in Multibody Dynamics

Formalization of Sections 4.1, 4.3, and 4.4 of Evan M. Drumwright,
*An Unconditionally Stable First-Order Constraint Solver for Multibody Systems*
(`arXiv:1905.10828v1`, 2019-05-26, `wafr.tex`).

## Main declarations

* **Continuous DAE coupling and redundancy (Section 4.1)**:
  - `Papers.arxiv_1905_10828.effectiveCompliance`, `Papers.arxiv_1905_10828.effectiveInertia`:
    constraint-space compliance $\hat{M}^{-1} = G M^{-1} G^\top$ and constraint-space inertia
    $\hat{M} = (G M^{-1} G^\top)^{-1}$.
  - `Papers.arxiv_1905_10828.constraintSpaceForce`,
    `Papers.arxiv_1905_10828.bilateralConstraintForce`:
    projected external force $\hat{f} = \hat{M} G M^{-1} f$ and bilateral spring-damper
    constraint force $\lambda = -K\phi - B\dot{\phi} - \hat{M}\dot{G}v$.
  - `Papers.arxiv_1905_10828.bilateral_constraint_dynamics_of_force`: algebraic redundancy of the
    constraint-space spring-damper equation $\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi = \hat{f}$.
  - `Papers.arxiv_1905_10828.particle_bilateral_dae_reduction`: 1D particle specialization
    recovering $m \ddot{x} + b \dot{x} + k x = f$.
  - `Papers.arxiv_1905_10828.bilateral_constraint_equilibrium_iff`,
    `Papers.arxiv_1905_10828.bilateral_constraint_equilibrium_eq_zero_iff`: fixed-point analysis at
    $f = 0, \dot{\phi} = 0$.
  - `Papers.arxiv_1905_10828.posSemidef_effectiveCompliance`,
    `Papers.arxiv_1905_10828.posDef_effectiveCompliance`,
    `Papers.arxiv_1905_10828.isUnit_det_effectiveCompliance`,
    `Papers.arxiv_1905_10828.posDef_effectiveInertia`: positive semidefiniteness for arbitrary
    (possibly redundant) constraint Jacobians $G$, and positive definiteness under full row rank.
* **Bilateral linear operator invertibility & symmetrization (Section 4.3)**:
  - `Papers.arxiv_1905_10828.bilateralLinOp`: the operator $I + W S$.
  - `Papers.arxiv_1905_10828.isUnit_det_one_add_mul_of_posSemidef`,
    `Papers.arxiv_1905_10828.isUnit_det_inv_one_add_mul_of_posSemidef`,
    `Papers.arxiv_1905_10828.isUnit_det_one_add_mul_comm_of_posSemidef`,
    `Papers.arxiv_1905_10828.isUnit_det_bilateralLinOp`,
    `Papers.arxiv_1905_10828.isUnit_det_bilateral_system`: unconditional invertibility of
    $I + W S$ and $(I + W S)^{-1}$ for all positive semidefinite $W, S$, including rank-deficient
    (redundant) constraints.
  - `Papers.arxiv_1905_10828.posDef_mul_one_add_mul`: left-symmetrization $S(I + W S) \succ 0$ when
    $W \succeq 0$ and $S \succ 0$.
  - `Papers.arxiv_1905_10828.exists_nonPosDef_bilateral_Y_fin2`: concrete $2 \times 2$
    counterexample showing that neither $A = I + \hat{M}^{-1}(h^2 K + h B)$ nor $Y = A^{-1}$ is
    symmetric or positive definite in general, even under strict positive definiteness of
    $M, \hat{M}^{-1}, K, B$ and $h > 0$.
* **2D pendulum in absolute coordinates (Section 4.4)**:
  - `Papers.arxiv_1905_10828.rot2D`: planar rotation matrix $R(\theta) \in \mathrm{SO}(2)$.
  - `Papers.arxiv_1905_10828.pendulumConstraint`, `Papers.arxiv_1905_10828.pendulumJacobian`:
    holonomic joint constraint $\phi(x, y, \theta) = (x, y)^\top + R(\theta) u$ and its Jacobian
    $G(q)$.
  - `Papers.arxiv_1905_10828.hasFDerivAt_pendulumConstraint`,
    `Papers.arxiv_1905_10828.hasDerivAt_pendulumConstraint_comp`: exact Fréchet derivative and chain
    rule $\dot{\phi} = G(q) v$.
  - `Papers.arxiv_1905_10828.pendulumJacobian_transpose_injective`,
    `Papers.arxiv_1905_10828.posDef_pendulum_effectiveCompliance`,
    `Papers.arxiv_1905_10828.posDef_pendulum_effectiveInertia`,
    `Papers.arxiv_1905_10828.isUnit_det_pendulum_bilateral`,
    `Papers.arxiv_1905_10828.isUnit_det_pendulum_bilateral_large_dt`,
    `Papers.arxiv_1905_10828.isUnit_det_pendulum_bilateral_small_dt`: full row rank, positive
    definite effective compliance/inertia, and invertibility of the bilateral step operator
    (including the stiff parameters $k = 10^{15}, b = 1$ with $h = 0.1$ and $h = 10^{-4}$).

## Source correspondence

Corresponds to `wafr.tex` (`arXiv:1905.10828v1`):
- Section 4.1 (Eqs. (19)–(25), Eqs. (26)–(29), lines 243–301):
  `effectiveCompliance`, `effectiveInertia`, `constraintSpaceForce`, `bilateralConstraintForce`,
  `bilateral_constraint_dynamics_of_force`, `particle_bilateral_dae_reduction`,
  `bilateral_constraint_equilibrium_iff`, `bilateral_constraint_equilibrium_eq_zero_iff`,
  `posSemidef_effectiveCompliance`, `posDef_effectiveCompliance`, `posDef_effectiveInertia`.
- Section 4.3 (lines 553–559):
  `bilateralLinOp`, `isUnit_det_one_add_mul_of_posSemidef`, `isUnit_det_bilateral_system`,
  `posDef_mul_one_add_mul`, `exists_nonPosDef_bilateral_Y_fin2`.
- Section 4.4 (Fig. 4, lines 563–580):
  `rot2D`, `pendulumConstraint`, `pendulumJacobian`, `hasFDerivAt_pendulumConstraint`,
  `hasDerivAt_pendulumConstraint_comp`, `pendulumJacobian_transpose_injective`,
  `posDef_pendulum_effectiveCompliance`, `isUnit_det_pendulum_bilateral`,
  `isUnit_det_pendulum_bilateral_large_dt`, `isUnit_det_pendulum_bilateral_small_dt`.

## Formalization Notes

In Section 4.3 (lines 555–559 of `wafr.tex`), the text justifies the
invertibility of $Y = (I + \hat{M}^{-1}(h^2 K + h B))^{-1}$ by claiming that $Y$ is positive
definite because $u^\top (I + h(h K + B)) u > 0$ for nonzero $u$. This justification omits the
factor $\hat{M}^{-1}$ and overlooks that the product of two symmetric positive definite matrices
need not be symmetric or have positive definite symmetric part. Although $A = I +
\hat{M}^{-1}(h^2 K + h B)$ and $Y = A^{-1}$ are indeed always invertible (proved in
`isUnit_det_one_add_mul_of_posSemidef` and `isUnit_det_bilateral_system`), neither $A$ nor $Y$ is
symmetric or positive definite in general: `exists_nonPosDef_bilateral_Y_fin2` constructs a
concrete $2 \times 2$ multibody instance satisfying all standing assumptions ($M = I \succ 0$,
$\hat{M}^{-1} \succ 0$, diagonal $K, B \succ 0$, $h > 0$) for which both $A$ and $Y$ fail
symmetry and attain strictly negative quadratic form values.
-/

@[expose] public section

namespace Papers.arxiv_1905_10828

open Matrix

/-! ### Section 4.1: Continuous DAE Coupling and Constraint-Space Operators -/

section ContinuousDAE

variable {ι_v ι_c : Type*}

/-- Constraint-space effective compliance matrix $\hat{M}^{-1} = G M^{-1} G^\top$, mapping
constraint forces to constraint accelerations when $M$ is invertible. -/
noncomputable def effectiveCompliance [Fintype ι_v] [DecidableEq ι_v]
    (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ) : Matrix ι_c ι_c ℝ :=
  G * M⁻¹ * Gᵀ

/-- Definitional unfolding of `effectiveCompliance`. -/
theorem effectiveCompliance_def [Fintype ι_v] [DecidableEq ι_v]
    (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ) :
    effectiveCompliance M G = G * M⁻¹ * Gᵀ := rfl

@[simp, grind =]
theorem effectiveCompliance_zero_right [Fintype ι_v] [DecidableEq ι_v]
    (M : Matrix ι_v ι_v ℝ) :
    effectiveCompliance M (0 : Matrix ι_c ι_v ℝ) = 0 := by
  simp [effectiveCompliance_def]

@[simp, grind =]
theorem effectiveCompliance_one_left [Fintype ι_v] [DecidableEq ι_v]
    (G : Matrix ι_c ι_v ℝ) :
    effectiveCompliance (1 : Matrix ι_v ι_v ℝ) G = G * Gᵀ := by
  simp [effectiveCompliance_def]

@[simp, grind =]
theorem effectiveCompliance_one_right [Fintype ι_v] [DecidableEq ι_v]
    (M : Matrix ι_v ι_v ℝ) :
    effectiveCompliance M (1 : Matrix ι_v ι_v ℝ) = M⁻¹ := by
  simp [effectiveCompliance_def]

/-- If the generalized inertia matrix `M` is symmetric, then `effectiveCompliance M G` is
symmetric for every constraint Jacobian `G`. -/
theorem isSymm_effectiveCompliance [Fintype ι_v] [DecidableEq ι_v]
    {M : Matrix ι_v ι_v ℝ} (hM : M.IsSymm) (G : Matrix ι_c ι_v ℝ) :
    (effectiveCompliance M G).IsSymm := by
  rw [Matrix.IsSymm, effectiveCompliance_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hM.eq, Matrix.mul_assoc]

/-- Constraint-space effective inertia matrix $\hat{M} = (G M^{-1} G^\top)^{-1}$. -/
noncomputable def effectiveInertia [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ) : Matrix ι_c ι_c ℝ :=
  (effectiveCompliance M G)⁻¹

/-- Definitional unfolding of `effectiveInertia`. -/
theorem effectiveInertia_def [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ) :
    effectiveInertia M G = (effectiveCompliance M G)⁻¹ := rfl

theorem effectiveCompliance_mul_effectiveInertia [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    {M : Matrix ι_v ι_v ℝ} {G : Matrix ι_c ι_v ℝ}
    (hW : IsUnit (effectiveCompliance M G).det) :
    effectiveCompliance M G * effectiveInertia M G = 1 :=
  Matrix.mul_nonsing_inv _ hW

theorem effectiveInertia_mul_effectiveCompliance [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    {M : Matrix ι_v ι_v ℝ} {G : Matrix ι_c ι_v ℝ}
    (hW : IsUnit (effectiveCompliance M G).det) :
    effectiveInertia M G * effectiveCompliance M G = 1 :=
  Matrix.nonsing_inv_mul _ hW

theorem effectiveInertia_one_right [Fintype ι_v] [DecidableEq ι_v]
    {M : Matrix ι_v ι_v ℝ} (hM : IsUnit M.det) :
    effectiveInertia M (1 : Matrix ι_v ι_v ℝ) = M := by
  rw [effectiveInertia_def, effectiveCompliance_one_right, Matrix.nonsing_inv_nonsing_inv _ hM]

/-- If the generalized inertia matrix `M` is symmetric, then `effectiveInertia M G` is symmetric. -/
theorem isSymm_effectiveInertia [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    {M : Matrix ι_v ι_v ℝ} (hM : M.IsSymm) (G : Matrix ι_c ι_v ℝ) :
    (effectiveInertia M G).IsSymm := by
  rw [Matrix.IsSymm, effectiveInertia_def, Matrix.transpose_nonsing_inv,
    (isSymm_effectiveCompliance hM G).eq]

/-- Constraint-space projected external force $\hat{f} = \hat{M} G M^{-1} f$. -/
noncomputable def constraintSpaceForce [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ) (f : ι_v → ℝ) : ι_c → ℝ :=
  effectiveInertia M G *ᵥ ((G * M⁻¹) *ᵥ f)

/-- Definitional unfolding of `constraintSpaceForce`. -/
theorem constraintSpaceForce_def [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ) (f : ι_v → ℝ) :
    constraintSpaceForce M G f = effectiveInertia M G *ᵥ ((G * M⁻¹) *ᵥ f) := rfl

@[simp, grind =]
theorem constraintSpaceForce_zero [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ) :
    constraintSpaceForce M G 0 = 0 := by
  simp [constraintSpaceForce_def]

@[simp, grind =]
theorem constraintSpaceForce_add [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ) (f₁ f₂ : ι_v → ℝ) :
    constraintSpaceForce M G (f₁ + f₂) =
      constraintSpaceForce M G f₁ + constraintSpaceForce M G f₂ := by
  simp [constraintSpaceForce_def, Matrix.mulVec_add]

@[simp, grind =]
theorem constraintSpaceForce_smul [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ) (c : ℝ) (f : ι_v → ℝ) :
    constraintSpaceForce M G (c • f) = c • constraintSpaceForce M G f := by
  simp [constraintSpaceForce_def, Matrix.mulVec_smul]

theorem constraintSpaceForce_one_right [Fintype ι_v] [DecidableEq ι_v]
    {M : Matrix ι_v ι_v ℝ} (hM : IsUnit M.det) (f : ι_v → ℝ) :
    constraintSpaceForce M (1 : Matrix ι_v ι_v ℝ) f = f := by
  rw [constraintSpaceForce_def, effectiveInertia_one_right hM, Matrix.one_mul,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]

/-- Bilateral spring-damper constraint force law
$\lambda = -K\phi - B\dot{\phi} - \hat{M}\dot{G}v$. -/
noncomputable def bilateralConstraintForce [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G Gdot : Matrix ι_c ι_v ℝ) (K B : Matrix ι_c ι_c ℝ)
    (v : ι_v → ℝ) (φ φDot : ι_c → ℝ) : ι_c → ℝ :=
  -(K *ᵥ φ) - B *ᵥ φDot - effectiveInertia M G *ᵥ (Gdot *ᵥ v)

/-- Definitional unfolding of `bilateralConstraintForce`. -/
theorem bilateralConstraintForce_def [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G Gdot : Matrix ι_c ι_v ℝ) (K B : Matrix ι_c ι_c ℝ)
    (v : ι_v → ℝ) (φ φDot : ι_c → ℝ) :
    bilateralConstraintForce M G Gdot K B v φ φDot =
      -(K *ᵥ φ) - B *ᵥ φDot - effectiveInertia M G *ᵥ (Gdot *ᵥ v) := rfl

@[simp, grind =]
theorem bilateralConstraintForce_zero_Gdot [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ) (K B : Matrix ι_c ι_c ℝ)
    (v : ι_v → ℝ) (φ φDot : ι_c → ℝ) :
    bilateralConstraintForce M G 0 K B v φ φDot = -(K *ᵥ φ) - B *ᵥ φDot := by
  simp [bilateralConstraintForce_def]

@[simp, grind =]
theorem bilateralConstraintForce_zero_state [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G Gdot : Matrix ι_c ι_v ℝ) (K B : Matrix ι_c ι_c ℝ) :
    bilateralConstraintForce M G Gdot K B 0 0 0 = 0 := by
  simp [bilateralConstraintForce_def]

/-- Redundancy of the constraint-space mass-spring-damper dynamics in the coupled bilateral DAE:
given invertible $M$ and $\hat{M}^{-1} = G M^{-1} G^\top$, the equations of motion
$M \dot{v} = G^\top \lambda + f$, the acceleration kinematic relation
$\ddot{\phi} = G \dot{v} + \dot{G} v$, and the bilateral force law
$\lambda = -K \phi - B \dot{\phi} - \hat{M} \dot{G} v$ imply
$\hat{M} \ddot{\phi} + B \dot{\phi} + K \phi = \hat{f}$. -/
theorem bilateral_constraint_dynamics_of_force
    [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    {M : Matrix ι_v ι_v ℝ} {G Gdot : Matrix ι_c ι_v ℝ} {K B : Matrix ι_c ι_c ℝ}
    {v vDot f : ι_v → ℝ} {φ φDot φDDot lam : ι_c → ℝ}
    (hM : IsUnit M.det) (hW : IsUnit (effectiveCompliance M G).det)
    (hv : M *ᵥ vDot = Gᵀ *ᵥ lam + f)
    (hφ : φDDot = G *ᵥ vDot + Gdot *ᵥ v)
    (hlam : lam = bilateralConstraintForce M G Gdot K B v φ φDot) :
    effectiveInertia M G *ᵥ φDDot + B *ᵥ φDot + K *ᵥ φ = constraintSpaceForce M G f := by
  have hvDot : vDot = M⁻¹ *ᵥ (Gᵀ *ᵥ lam + f) := by
    rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  have hφ' : φDDot = effectiveCompliance M G *ᵥ lam + (G * M⁻¹) *ᵥ f + Gdot *ᵥ v := by
    rw [hφ, hvDot, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      effectiveCompliance_def]
  have hcancel :
      effectiveCompliance M G *ᵥ lam + Gdot *ᵥ v =
        effectiveCompliance M G *ᵥ (-(K *ᵥ φ) - B *ᵥ φDot) := by
    rw [hlam, bilateralConstraintForce_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      effectiveCompliance_mul_effectiveInertia hW, Matrix.one_mulVec, sub_add_cancel]
  have hφ'' :
      φDDot = effectiveCompliance M G *ᵥ (-(K *ᵥ φ) - B *ᵥ φDot) + (G * M⁻¹) *ᵥ f := by
    rw [hφ', add_right_comm, hcancel]
  have hmul :
      effectiveInertia M G *ᵥ φDDot = -(K *ᵥ φ) - B *ᵥ φDot + constraintSpaceForce M G f := by
    rw [hφ'', Matrix.mulVec_add, Matrix.mulVec_mulVec,
      effectiveInertia_mul_effectiveCompliance hW, Matrix.one_mulVec, constraintSpaceForce_def]
  rw [hmul]
  abel

/-- One-dimensional particle specialization of the coupled bilateral DAE: for a particle of
nonzero mass $m$ with $G = 1$, $\dot{G} = 0$, stiffness $k$, and damping $b$, we have
$\hat{M} = m$, $\hat{f} = f$, $\lambda = -k x - b v$, and both the multibody equation and the
constraint-space equation reduce to $m \ddot{x} + b v + k x = f_0$. -/
theorem particle_bilateral_dae_reduction
    {m k b x v xDDot : ℝ} (hm : m ≠ 0) (f : Fin 1 → ℝ) :
    effectiveInertia (Matrix.diagonal fun _ : Fin 1 ↦ m) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.diagonal (fun _ : Fin 1 ↦ m) ∧
    constraintSpaceForce (Matrix.diagonal fun _ : Fin 1 ↦ m) (1 : Matrix (Fin 1) (Fin 1) ℝ) f = f ∧
    bilateralConstraintForce (Matrix.diagonal fun _ : Fin 1 ↦ m)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (Matrix.diagonal fun _ ↦ k) (Matrix.diagonal fun _ ↦ b)
        (fun _ ↦ v) (fun _ ↦ x) (fun _ ↦ v) =
      (fun _ ↦ -k * x - b * v) ∧
    (Matrix.diagonal (fun _ : Fin 1 ↦ m) *ᵥ (fun _ ↦ xDDot) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ
          bilateralConstraintForce (Matrix.diagonal fun _ : Fin 1 ↦ m)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
            (Matrix.diagonal fun _ ↦ k) (Matrix.diagonal fun _ ↦ b)
            (fun _ ↦ v) (fun _ ↦ x) (fun _ ↦ v) + f ↔
      m * xDDot + b * v + k * x = f 0) ∧
    (effectiveInertia (Matrix.diagonal fun _ : Fin 1 ↦ m) (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
          (fun _ ↦ xDDot) +
        Matrix.diagonal (fun _ : Fin 1 ↦ b) *ᵥ (fun _ ↦ v) +
        Matrix.diagonal (fun _ : Fin 1 ↦ k) *ᵥ (fun _ ↦ x) =
      constraintSpaceForce (Matrix.diagonal fun _ : Fin 1 ↦ m) (1 : Matrix (Fin 1) (Fin 1) ℝ) f ↔
      m * xDDot + b * v + k * x = f 0) := by
  have hM : IsUnit (Matrix.diagonal fun _ : Fin 1 ↦ m).det := by
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    exact isUnit_iff_ne_zero.mpr hm
  have hMhat :
      effectiveInertia (Matrix.diagonal fun _ : Fin 1 ↦ m) 1 =
        Matrix.diagonal (fun _ : Fin 1 ↦ m) :=
    effectiveInertia_one_right hM
  have hfhat : constraintSpaceForce (Matrix.diagonal fun _ : Fin 1 ↦ m) 1 f = f :=
    constraintSpaceForce_one_right hM f
  have hlam :
      bilateralConstraintForce (Matrix.diagonal fun _ : Fin 1 ↦ m)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
          (Matrix.diagonal fun _ ↦ k) (Matrix.diagonal fun _ ↦ b)
          (fun _ ↦ v) (fun _ ↦ x) (fun _ ↦ v) =
        (fun _ ↦ -k * x - b * v) := by
    ext i
    simp [bilateralConstraintForce_zero_Gdot]
  refine ⟨hMhat, hfhat, hlam, ?_, ?_⟩
  · rw [hlam, Matrix.transpose_one, Matrix.one_mulVec]
    constructor
    · intro h
      have h0 := congrFun h 0
      simp only [Matrix.mulVec_diagonal, Pi.add_apply] at h0
      linarith
    · intro h
      ext i
      rw [Fin.eq_zero i]
      simp only [Matrix.mulVec_diagonal, Pi.add_apply]
      linarith
  · rw [hMhat, hfhat]
    constructor
    · intro h
      have h0 := congrFun h 0
      simp only [Pi.add_apply, Matrix.mulVec_diagonal] at h0
      exact h0
    · intro h
      ext i
      rw [Fin.eq_zero i]
      simp only [Pi.add_apply, Matrix.mulVec_diagonal]
      exact h

/-- Equilibrium characterization for the constraint-space dynamics when $f = 0$ and
$\dot{\phi} = 0$: assuming $\hat{M}^{-1}$ is invertible, $\ddot{\phi} = 0$ holds if and only if
$K \phi = 0$. -/
theorem bilateral_constraint_equilibrium_iff
    [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    {M : Matrix ι_v ι_v ℝ} {G : Matrix ι_c ι_v ℝ} {K B : Matrix ι_c ι_c ℝ}
    {f : ι_v → ℝ} {φ φDot φDDot : ι_c → ℝ}
    (hW : IsUnit (effectiveCompliance M G).det)
    (hdyn : effectiveInertia M G *ᵥ φDDot + B *ᵥ φDot + K *ᵥ φ =
      constraintSpaceForce M G f)
    (hf : f = 0) (hφDot : φDot = 0) :
    φDDot = 0 ↔ K *ᵥ φ = 0 := by
  subst hf
  subst hφDot
  simp only [Matrix.mulVec_zero, add_zero, constraintSpaceForce_zero] at hdyn
  have hMhat_unit : IsUnit (effectiveInertia M G) := by
    rw [effectiveInertia_def, Matrix.isUnit_nonsing_inv_iff, Matrix.isUnit_iff_isUnit_det]
    exact hW
  have hMhat_inj : Function.Injective (effectiveInertia M G).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hMhat_unit
  constructor
  · intro h
    simpa [h] using hdyn
  · intro h
    rw [h, add_zero] at hdyn
    exact hMhat_inj (by simpa using hdyn)

/-- Unique equilibrium of the unforced constraint-space dynamics: when $\hat{M}^{-1}$ and $K$ are
invertible and $f = 0, \dot{\phi} = 0$, we have $\ddot{\phi} = 0$ if and only if $\phi = 0$. -/
theorem bilateral_constraint_equilibrium_eq_zero_iff
    [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    {M : Matrix ι_v ι_v ℝ} {G : Matrix ι_c ι_v ℝ} {K B : Matrix ι_c ι_c ℝ}
    {f : ι_v → ℝ} {φ φDot φDDot : ι_c → ℝ}
    (hW : IsUnit (effectiveCompliance M G).det) (hK : IsUnit K.det)
    (hdyn : effectiveInertia M G *ᵥ φDDot + B *ᵥ φDot + K *ᵥ φ =
      constraintSpaceForce M G f)
    (hf : f = 0) (hφDot : φDot = 0) :
    φDDot = 0 ↔ φ = 0 := by
  rw [bilateral_constraint_equilibrium_iff hW hdyn hf hφDot]
  have hK_inj : Function.Injective K.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det K).mpr hK)
  exact ⟨fun h ↦ hK_inj (by simpa using h), fun h ↦ by simp [h]⟩

/-- For any positive definite inertia matrix $M$ and any constraint Jacobian $G$ (including
rank-deficient or redundant constraints), the effective compliance $\hat{M}^{-1} = G M^{-1} G^\top$
is positive semidefinite. -/
theorem posSemidef_effectiveCompliance [Fintype ι_v] [DecidableEq ι_v] [Finite ι_c]
    {M : Matrix ι_v ι_v ℝ} (hM : M.PosDef) (G : Matrix ι_c ι_v ℝ) :
    (effectiveCompliance M G).PosSemidef := by
  simpa [effectiveCompliance_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.inv.posSemidef.mul_mul_conjTranspose_same G

/-- For any positive definite inertia matrix $M$ and full-row-rank constraint Jacobian $G$
(i.e. $G^\top$ has injective `mulVec`), the effective compliance $\hat{M}^{-1} = G M^{-1} G^\top$
is positive definite. -/
theorem posDef_effectiveCompliance [Fintype ι_v] [DecidableEq ι_v] [Fintype ι_c]
    {M : Matrix ι_v ι_v ℝ} {G : Matrix ι_c ι_v ℝ}
    (hM : M.PosDef) (hG : Function.Injective Gᵀ.mulVec) :
    (effectiveCompliance M G).PosDef := by
  simpa [effectiveCompliance_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.inv.conjTranspose_mul_mul_same hG

/-- When $M$ is positive definite and $G^\top$ is injective, $\det(\hat{M}^{-1})$ is a unit. -/
theorem isUnit_det_effectiveCompliance [Fintype ι_v] [DecidableEq ι_v]
    [Fintype ι_c] [DecidableEq ι_c]
    {M : Matrix ι_v ι_v ℝ} {G : Matrix ι_c ι_v ℝ}
    (hM : M.PosDef) (hG : Function.Injective Gᵀ.mulVec) :
    IsUnit (effectiveCompliance M G).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_effectiveCompliance hM hG).isUnit

/-- When $M$ is positive definite and $G^\top$ is injective, the effective inertia matrix
$\hat{M} = (G M^{-1} G^\top)^{-1}$ is positive definite. -/
theorem posDef_effectiveInertia [Fintype ι_v] [DecidableEq ι_v] [Fintype ι_c] [DecidableEq ι_c]
    {M : Matrix ι_v ι_v ℝ} {G : Matrix ι_c ι_v ℝ}
    (hM : M.PosDef) (hG : Function.Injective Gᵀ.mulVec) :
    (effectiveInertia M G).PosDef :=
  (posDef_effectiveCompliance hM hG).inv

end ContinuousDAE

/-! ### Section 4.3: Invertibility of the Bilateral Linear System and Counterexample -/

section BilateralInvertibility

variable {ι_c : Type*}

/-- The linear operator $I + W S$ arising in the first-order implicit bilateral constraint step,
where $W = \hat{M}^{-1}$ and $S = h^2 K + h B$. -/
def bilateralLinOp [Fintype ι_c] [DecidableEq ι_c]
    (W S : Matrix ι_c ι_c ℝ) : Matrix ι_c ι_c ℝ :=
  1 + W * S

/-- Definitional unfolding of `bilateralLinOp`. -/
theorem bilateralLinOp_def [Fintype ι_c] [DecidableEq ι_c] (W S : Matrix ι_c ι_c ℝ) :
    bilateralLinOp W S = 1 + W * S := rfl

@[simp, grind =]
theorem bilateralLinOp_zero_left [Fintype ι_c] [DecidableEq ι_c] (S : Matrix ι_c ι_c ℝ) :
    bilateralLinOp (0 : Matrix ι_c ι_c ℝ) S = 1 := by
  simp [bilateralLinOp_def]

@[simp, grind =]
theorem bilateralLinOp_zero_right [Fintype ι_c] [DecidableEq ι_c] (W : Matrix ι_c ι_c ℝ) :
    bilateralLinOp W (0 : Matrix ι_c ι_c ℝ) = 1 := by
  simp [bilateralLinOp_def]

@[simp, grind =]
theorem bilateralLinOp_one_left [Fintype ι_c] [DecidableEq ι_c] (S : Matrix ι_c ι_c ℝ) :
    bilateralLinOp (1 : Matrix ι_c ι_c ℝ) S = 1 + S := by
  simp [bilateralLinOp_def]

@[simp, grind =]
theorem bilateralLinOp_one_right [Fintype ι_c] [DecidableEq ι_c] (W : Matrix ι_c ι_c ℝ) :
    bilateralLinOp W (1 : Matrix ι_c ι_c ℝ) = 1 + W := by
  simp [bilateralLinOp_def]

@[simp, grind =]
theorem bilateralLinOp_mulVec [Fintype ι_c] [DecidableEq ι_c]
    (W S : Matrix ι_c ι_c ℝ) (u : ι_c → ℝ) :
    bilateralLinOp W S *ᵥ u = u + W *ᵥ (S *ᵥ u) := by
  simp [bilateralLinOp_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]

/-- Unconditional invertibility of $I + W S$ for any two real positive semidefinite matrices
$W, S$. Neither symmetry nor strict definiteness of $W S$ is required. -/
theorem isUnit_det_one_add_mul_of_posSemidef [Fintype ι_c] [DecidableEq ι_c]
    {W S : Matrix ι_c ι_c ℝ} (hW : W.PosSemidef) (hS : S.PosSemidef) :
    IsUnit (1 + W * S).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hzero : (1 + W * S) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  set u : ι_c → ℝ := x - y
  have hu_eq : u = -(W *ᵥ (S *ᵥ u)) := by
    have h1 : u + W *ᵥ (S *ᵥ u) = 0 := by
      simpa [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec] using hzero
    exact eq_neg_of_add_eq_zero_left h1
  have hnonneg : 0 ≤ u ⬝ᵥ (S *ᵥ u) := by
    simpa using hS.dotProduct_mulVec_nonneg u
  have hnonpos : u ⬝ᵥ (S *ᵥ u) ≤ 0 := by
    have hW_nonneg : 0 ≤ (S *ᵥ u) ⬝ᵥ (W *ᵥ (S *ᵥ u)) := by
      simpa using hW.dotProduct_mulVec_nonneg (S *ᵥ u)
    have hcalc : u ⬝ᵥ (S *ᵥ u) = -((S *ᵥ u) ⬝ᵥ (W *ᵥ (S *ᵥ u))) := by
      calc u ⬝ᵥ (S *ᵥ u) = (-(W *ᵥ (S *ᵥ u))) ⬝ᵥ (S *ᵥ u) := congrArg (· ⬝ᵥ (S *ᵥ u)) hu_eq
        _ = -((S *ᵥ u) ⬝ᵥ (W *ᵥ (S *ᵥ u))) := by rw [neg_dotProduct, dotProduct_comm]
    linarith
  have hdot_zero : star u ⬝ᵥ (S *ᵥ u) = 0 := by
    simpa using le_antisymm hnonpos hnonneg
  have hSu : S *ᵥ u = 0 := hS.dotProduct_mulVec_zero_iff.mp hdot_zero
  have hu_zero : u = 0 := by
    rw [hu_eq, hSu, Matrix.mulVec_zero, neg_zero]
  exact sub_eq_zero.mp hu_zero

/-- The inverse $(I + W S)^{-1}$ has unit determinant for all positive semidefinite $W, S$. -/
theorem isUnit_det_inv_one_add_mul_of_posSemidef [Fintype ι_c] [DecidableEq ι_c]
    {W S : Matrix ι_c ι_c ℝ} (hW : W.PosSemidef) (hS : S.PosSemidef) :
    IsUnit (1 + W * S)⁻¹.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_nonsing_inv_iff, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_det_one_add_mul_of_posSemidef hW hS

/-- By symmetry of the hypotheses, $I + S W$ is also invertible for all positive semidefinite
$W, S$. -/
theorem isUnit_det_one_add_mul_comm_of_posSemidef [Fintype ι_c] [DecidableEq ι_c]
    {W S : Matrix ι_c ι_c ℝ} (hW : W.PosSemidef) (hS : S.PosSemidef) :
    IsUnit (1 + S * W).det :=
  isUnit_det_one_add_mul_of_posSemidef hS hW

/-- Both `bilateralLinOp W S` and its inverse have unit determinant whenever `W` and `S` are
positive semidefinite. -/
theorem isUnit_det_bilateralLinOp [Fintype ι_c] [DecidableEq ι_c]
    {W S : Matrix ι_c ι_c ℝ} (hW : W.PosSemidef) (hS : S.PosSemidef) :
    IsUnit (bilateralLinOp W S).det ∧ IsUnit (bilateralLinOp W S)⁻¹.det :=
  ⟨isUnit_det_one_add_mul_of_posSemidef hW hS, isUnit_det_inv_one_add_mul_of_posSemidef hW hS⟩

/-- Unconditional invertibility of the multibody bilateral constraint step operator
$I + \hat{M}^{-1}(h^2 K + h B)$ and its inverse $Y$ for any positive definite inertia matrix $M$,
any constraint Jacobian $G$ (including redundant or rank-deficient constraints), any nonnegative
diagonal stiffness and damping matrices $K, B$, and any step size $h \ge 0$. -/
theorem isUnit_det_bilateral_system
    {ι_v : Type*} [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    {M : Matrix ι_v ι_v ℝ} (hM : M.PosDef) (G : Matrix ι_c ι_v ℝ)
    {k b : ι_c → ℝ} (hk : ∀ i, 0 ≤ k i) (hb : ∀ i, 0 ≤ b i)
    {h : ℝ} (hh : 0 ≤ h) :
    IsUnit (1 + effectiveCompliance M G *
      (h ^ 2 • Matrix.diagonal k + h • Matrix.diagonal b)).det ∧
    IsUnit (1 + effectiveCompliance M G *
      (h ^ 2 • Matrix.diagonal k + h • Matrix.diagonal b))⁻¹.det := by
  have hW : (effectiveCompliance M G).PosSemidef := posSemidef_effectiveCompliance hM G
  have hK : (Matrix.diagonal k).PosSemidef := Matrix.PosSemidef.diagonal hk
  have hB : (Matrix.diagonal b).PosSemidef := Matrix.PosSemidef.diagonal hb
  have hS : (h ^ 2 • Matrix.diagonal k + h • Matrix.diagonal b).PosSemidef :=
    (hK.smul (sq_nonneg h)).add (hB.smul hh)
  exact isUnit_det_bilateralLinOp hW hS

/-- Left-symmetrization of the bilateral linear operator: if $W$ is positive semidefinite and $S$
is positive definite, then $S (I + W S) = S + S W S$ is symmetric positive definite. -/
theorem posDef_mul_one_add_mul [Fintype ι_c] [DecidableEq ι_c]
    {W S : Matrix ι_c ι_c ℝ} (hW : W.PosSemidef) (hS : S.PosDef) :
    (S * (1 + W * S)).PosDef := by
  have hSWS : (S * W * S).PosSemidef := by
    have h := hW.conjTranspose_mul_mul_same S
    rwa [hS.isHermitian.eq] at h
  have hsum : (S + S * W * S).PosDef := hS.add_posSemidef hSWS
  simpa [mul_add, Matrix.mul_assoc] using hsum

/-- Concrete $2 \times 2$ counterexample to the Section 4.3 positive-definiteness claim:
with $M = I_2 \succ 0$, full-row-rank $G = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$
(giving strictly positive definite $\hat{M}^{-1} = G M^{-1} G^\top =
\begin{pmatrix} 2 & 3 \\ 3 & 5 \end{pmatrix}$), strictly positive diagonal
$K = \mathrm{diag}(1, 100)$ and $B = \mathrm{diag}(1, 1)$, and $h = 1 > 0$, both
$A = I + \hat{M}^{-1}(h^2 K + h B)$ and $Y = A^{-1}$ are invertible yet fail symmetry and
positive definiteness, and each attains strictly negative quadratic form values
($u^\top A u = -4264 < 0$ at $u = (-30, 1)^\top$ and $v^\top Y v = -4264 / 712 < 0$ at
$v = (1, 30)^\top$). -/
theorem exists_nonPosDef_bilateral_Y_fin2 :
    ∃ (M G : Matrix (Fin 2) (Fin 2) ℝ) (k b : Fin 2 → ℝ) (h : ℝ),
      M.PosDef ∧
      Function.Injective Gᵀ.mulVec ∧
      (effectiveCompliance M G).PosDef ∧
      (∀ i, 0 < k i) ∧
      (∀ i, 0 < b i) ∧
      0 < h ∧
      let A := bilateralLinOp (effectiveCompliance M G)
        (h ^ 2 • Matrix.diagonal k + h • Matrix.diagonal b)
      let Y := A⁻¹
      IsUnit A.det ∧
      IsUnit Y.det ∧
      ¬ A.IsSymm ∧
      ¬ A.PosDef ∧
      (∃ u : Fin 2 → ℝ, u ≠ 0 ∧ u ⬝ᵥ (A *ᵥ u) < 0) ∧
      ¬ Y.IsSymm ∧
      ¬ Y.PosDef ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ v ⬝ᵥ (Y *ᵥ v) < 0) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 2
  let k : Fin 2 → ℝ := ![1, 100]
  let b : Fin 2 → ℝ := ![1, 1]
  let h : ℝ := 1
  have hM : M.PosDef := Matrix.PosDef.one
  have hG_inj : Function.Injective Gᵀ.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose,
      Matrix.det_fin_two]
    simp only [G, Matrix.of_apply]
    norm_num
  have hW_pd : (effectiveCompliance M G).PosDef := posDef_effectiveCompliance hM hG_inj
  have hk_pos : ∀ i, 0 < k i := fun i ↦ by fin_cases i <;> simp [k]
  have hb_pos : ∀ i, 0 < b i := fun i ↦ by fin_cases i <;> simp [b]
  have hh_pos : 0 < h := by norm_num [h]
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    bilateralLinOp (effectiveCompliance M G) (h ^ 2 • Matrix.diagonal k + h • Matrix.diagonal b)
  set Y : Matrix (Fin 2) (Fin 2) ℝ := A⁻¹
  have hA_inv : IsUnit A.det ∧ IsUnit Y.det :=
    isUnit_det_bilateral_system hM G (fun i ↦ (hk_pos i).le) (fun i ↦ (hb_pos i).le) hh_pos.le
  have hA_entries :
      A 0 0 = 5 ∧ A 0 1 = 303 ∧ A 1 0 = 6 ∧ A 1 1 = 506 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [A, bilateralLinOp_def, effectiveCompliance_def, M, G, k, b, h,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, Function.swap] <;> norm_num
  have hA_not_symm : ¬ A.IsSymm := by
    intro hsymm
    have h01 : A 0 1 = A 1 0 := by simpa using congrFun (congrFun hsymm.eq 1) 0
    linarith [hA_entries.2.1, hA_entries.2.2.1]
  have hA_not_pd : ¬ A.PosDef := fun hpd ↦
    hA_not_symm (Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian)
  have hA_neg : ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ u ⬝ᵥ (A *ᵥ u) < 0 := by
    refine ⟨![-30, 1], ?_, ?_⟩
    · intro hu
      have h1 := congrFun hu 1
      norm_num at h1
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hA_entries.1, hA_entries.2.1, hA_entries.2.2.1, hA_entries.2.2.2]
      norm_num
  let Y_cand : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 506 / 712
    | 0, 1 => -303 / 712
    | 1, 0 => -6 / 712
    | 1, 1 => 5 / 712
  have hAY : A * Y_cand = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y_cand, Matrix.mul_apply, Fin.sum_univ_two, hA_entries.1, hA_entries.2.1,
        hA_entries.2.2.1, hA_entries.2.2.2] <;> norm_num
  have hY_eq : Y = Y_cand := by
    have hmul : Y * (A * Y_cand) = Y * 1 := congrArg (Y * ·) hAY
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA_inv.1, Matrix.one_mul, Matrix.mul_one]
      at hmul
    exact hmul.symm
  have hY_not_symm : ¬ Y.IsSymm := by
    intro hsymm
    have h01 : Y 0 1 = Y 1 0 := by simpa using congrFun (congrFun hsymm.eq 1) 0
    rw [hY_eq] at h01
    simp only [Y_cand, Matrix.of_apply] at h01
    norm_num at h01
  have hY_not_pd : ¬ Y.PosDef := fun hpd ↦
    hY_not_symm (Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian)
  have hY_neg : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ v ⬝ᵥ (Y *ᵥ v) < 0 := by
    refine ⟨![1, 30], ?_, ?_⟩
    · intro hv
      have h0 := congrFun hv 0
      norm_num at h0
    · rw [hY_eq]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Y_cand, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  exact ⟨M, G, k, b, h, hM, hG_inj, hW_pd, hk_pos, hb_pos, hh_pos,
    hA_inv.1, hA_inv.2, hA_not_symm, hA_not_pd, hA_neg, hY_not_symm, hY_not_pd, hY_neg⟩

end BilateralInvertibility

/-! ### Section 4.4: 2D Pendulum in Absolute Coordinates -/

section Pendulum2D

/-- Two-dimensional counter-clockwise rotation matrix $R(\theta) \in \mathrm{SO}(2)$ mapping
body-frame vectors to world-frame vectors. -/
noncomputable def rot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ

/-- Definitional unfolding of `rot2D`. -/
theorem rot2D_def (θ : ℝ) :
    rot2D θ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Real.cos θ
      | 0, 1 => -Real.sin θ
      | 1, 0 => Real.sin θ
      | 1, 1 => Real.cos θ := rfl

@[simp, grind =]
theorem rot2D_apply_zero_zero (θ : ℝ) : rot2D θ 0 0 = Real.cos θ := rfl

@[simp, grind =]
theorem rot2D_apply_zero_one (θ : ℝ) : rot2D θ 0 1 = -Real.sin θ := rfl

@[simp, grind =]
theorem rot2D_apply_one_zero (θ : ℝ) : rot2D θ 1 0 = Real.sin θ := rfl

@[simp, grind =]
theorem rot2D_apply_one_one (θ : ℝ) : rot2D θ 1 1 = Real.cos θ := rfl

@[simp, grind =]
theorem rot2D_zero : rot2D 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem rot2D_mul_transpose (θ : ℝ) : rot2D θ * (rot2D θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

@[simp, grind =]
theorem rot2D_transpose_mul (θ : ℝ) : (rot2D θ)ᵀ * rot2D θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

@[simp, grind =]
theorem rot2D_det (θ : ℝ) : (rot2D θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rot2D_apply_zero_zero, rot2D_apply_one_one, rot2D_apply_zero_one,
    rot2D_apply_one_zero]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Holonomic pin-joint constraint $\phi(x, y, \theta) = (x, y)^\top + R(\theta) u$ for a 2D
pendulum in absolute coordinates $q = (x, y, \theta)^\top$, where $u$ is the body-frame vector
from the bob center of mass to the nominal joint location. -/
noncomputable def pendulumConstraint (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![q 0, q 1] + rot2D (q 2) *ᵥ u

/-- Definitional unfolding of `pendulumConstraint`. -/
theorem pendulumConstraint_def (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    pendulumConstraint u q = ![q 0, q 1] + rot2D (q 2) *ᵥ u := rfl

@[simp, grind =]
theorem pendulumConstraint_apply_zero (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    pendulumConstraint u q 0 = q 0 + Real.cos (q 2) * u 0 - Real.sin (q 2) * u 1 := by
  simp only [pendulumConstraint_def, Pi.add_apply, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, rot2D_apply_zero_zero, rot2D_apply_zero_one]
  ring

@[simp, grind =]
theorem pendulumConstraint_apply_one (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    pendulumConstraint u q 1 = q 1 + Real.sin (q 2) * u 0 + Real.cos (q 2) * u 1 := by
  simp only [pendulumConstraint_def, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, rot2D_apply_one_zero, rot2D_apply_one_one]
  ring

/-- Analytical Jacobian $G(q) = \partial \phi / \partial q$ of the 2D pendulum constraint. -/
noncomputable def pendulumJacobian (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => -Real.sin (q 2) * u 0 - Real.cos (q 2) * u 1
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => Real.cos (q 2) * u 0 - Real.sin (q 2) * u 1

/-- Definitional unfolding of `pendulumJacobian`. -/
theorem pendulumJacobian_def (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    pendulumJacobian u q = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => -Real.sin (q 2) * u 0 - Real.cos (q 2) * u 1
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => Real.cos (q 2) * u 0 - Real.sin (q 2) * u 1 := rfl

@[simp, grind =]
theorem pendulumJacobian_apply_zero_zero (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    pendulumJacobian u q 0 0 = 1 := rfl

@[simp, grind =]
theorem pendulumJacobian_apply_zero_one (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    pendulumJacobian u q 0 1 = 0 := rfl

@[simp, grind =]
theorem pendulumJacobian_apply_zero_two (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    pendulumJacobian u q 0 2 = -Real.sin (q 2) * u 0 - Real.cos (q 2) * u 1 := rfl

@[simp, grind =]
theorem pendulumJacobian_apply_one_zero (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    pendulumJacobian u q 1 0 = 0 := rfl

@[simp, grind =]
theorem pendulumJacobian_apply_one_one (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    pendulumJacobian u q 1 1 = 1 := rfl

@[simp, grind =]
theorem pendulumJacobian_apply_one_two (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    pendulumJacobian u q 1 2 = Real.cos (q 2) * u 0 - Real.sin (q 2) * u 1 := rfl

/-- The analytical Jacobian `pendulumJacobian u q` is the exact Fréchet derivative of
`pendulumConstraint u` at every configuration `q`. -/
theorem hasFDerivAt_pendulumConstraint (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    HasFDerivAt (pendulumConstraint u)
      (pendulumJacobian u q).mulVecLin.toContinuousLinearMap q := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have h0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 2)
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).hasFDerivAt
  have hcos : HasFDerivAt (fun x : Fin 3 → ℝ ↦ Real.cos (x 2))
      ((-Real.sin (q 2)) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) q := by
    simpa [Function.comp_def, neg_smul] using (Real.hasDerivAt_cos (q 2)).comp_hasFDerivAt q h2
  have hsin : HasFDerivAt (fun x : Fin 3 → ℝ ↦ Real.sin (x 2))
      (Real.cos (q 2) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) q := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (q 2)).comp_hasFDerivAt q h2
  fin_cases i
  · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ pendulumConstraint u x 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (pendulumJacobian u q).mulVecLin.toContinuousLinearMap) q
    have hfn : (fun x : Fin 3 → ℝ ↦ pendulumConstraint u x 0) =
        fun x ↦ x 0 + Real.cos (x 2) * u 0 - Real.sin (x 2) * u 1 := by
      ext x
      exact pendulumConstraint_apply_zero u x
    rw [hfn]
    refine ((h0.add (hcos.mul_const (u 0))).sub (hsin.mul_const (u 1))).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, sub_apply, add_apply, smul_apply, smul_eq_mul,
      pendulumJacobian_apply_zero_zero, pendulumJacobian_apply_zero_one,
      pendulumJacobian_apply_zero_two]
    ring
  · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ pendulumConstraint u x 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (pendulumJacobian u q).mulVecLin.toContinuousLinearMap) q
    have hfn : (fun x : Fin 3 → ℝ ↦ pendulumConstraint u x 1) =
        fun x ↦ x 1 + Real.sin (x 2) * u 0 + Real.cos (x 2) * u 1 := by
      ext x
      exact pendulumConstraint_apply_one u x
    rw [hfn]
    refine ((h1.add (hsin.mul_const (u 0))).add (hcos.mul_const (u 1))).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul,
      pendulumJacobian_apply_one_zero, pendulumJacobian_apply_one_one,
      pendulumJacobian_apply_one_two]
    ring

/-- Kinematic velocity relation $\dot{\phi} = G(q) v$ along any differentiable pendulum trajectory
$q(t)$ with $\dot{q}(t) = v$. -/
theorem hasDerivAt_pendulumConstraint_comp {q : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (u : Fin 2 → ℝ) (hq : HasDerivAt q v t) :
    HasDerivAt (fun s ↦ pendulumConstraint u (q s)) (pendulumJacobian u (q t) *ᵥ v) t := by
  simpa [Function.comp_def] using (hasFDerivAt_pendulumConstraint u (q t)).comp_hasDerivAt t hq

/-- The transpose of the 2D pendulum Jacobian is injective for all body-frame offsets `u` and all
configurations `q` (the constraint has full row rank everywhere). -/
theorem pendulumJacobian_transpose_injective (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    Function.Injective (pendulumJacobian u q)ᵀ.mulVec := by
  intro w₁ w₂ hw
  ext i
  fin_cases i
  · have h0 := congrFun hw 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  · have h1 := congrFun hw 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

private theorem posDef_pendulumMass {m I_b : ℝ} (hm : 0 < m) (hI : 0 < I_b) :
    (Matrix.diagonal ![m, m, I_b]).PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> simpa

/-- For any positive bob mass $m > 0$ and rotational inertia $I_b > 0$, the 2D pendulum's
effective compliance matrix $\hat{M}^{-1} = G M^{-1} G^\top$ is positive definite at every
configuration $q$ and offset $u$. -/
theorem posDef_pendulum_effectiveCompliance {m I_b : ℝ} (hm : 0 < m) (hI : 0 < I_b)
    (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    (effectiveCompliance (Matrix.diagonal ![m, m, I_b]) (pendulumJacobian u q)).PosDef :=
  posDef_effectiveCompliance (posDef_pendulumMass hm hI) (pendulumJacobian_transpose_injective u q)

/-- For any positive bob mass $m > 0$ and rotational inertia $I_b > 0$, the 2D pendulum's
effective inertia matrix $\hat{M} = (G M^{-1} G^\top)^{-1}$ is positive definite at every
configuration $q$ and offset $u$. -/
theorem posDef_pendulum_effectiveInertia {m I_b : ℝ} (hm : 0 < m) (hI : 0 < I_b)
    (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    (effectiveInertia (Matrix.diagonal ![m, m, I_b]) (pendulumJacobian u q)).PosDef :=
  posDef_effectiveInertia (posDef_pendulumMass hm hI) (pendulumJacobian_transpose_injective u q)

/-- The bilateral linear system operator $I + \hat{M}^{-1}(h^2 K + h B)$ and its inverse are
always invertible for the 2D pendulum for any positive mass/inertia, any nonnegative step size
$h \ge 0$, and any nonnegative diagonal stiffness and damping matrices $K, B$. -/
theorem isUnit_det_pendulum_bilateral {m I_b h : ℝ} (hm : 0 < m) (hI : 0 < I_b)
    (hh : 0 ≤ h) {k b : Fin 2 → ℝ} (hk : ∀ i, 0 ≤ k i) (hb : ∀ i, 0 ≤ b i)
    (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    IsUnit (bilateralLinOp
      (effectiveCompliance (Matrix.diagonal ![m, m, I_b]) (pendulumJacobian u q))
      (h ^ 2 • Matrix.diagonal k + h • Matrix.diagonal b)).det ∧
    IsUnit (bilateralLinOp
      (effectiveCompliance (Matrix.diagonal ![m, m, I_b]) (pendulumJacobian u q))
      (h ^ 2 • Matrix.diagonal k + h • Matrix.diagonal b))⁻¹.det :=
  isUnit_det_bilateral_system (posDef_pendulumMass hm hI) (pendulumJacobian u q) hk hb hh

/-- Instantiation of `isUnit_det_pendulum_bilateral` at the stiff large-step parameters
$k = 10^{15}$, $b = 1$, $h = 1 / 10$. -/
theorem isUnit_det_pendulum_bilateral_large_dt {m I_b : ℝ} (hm : 0 < m) (hI : 0 < I_b)
    (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    IsUnit (bilateralLinOp
      (effectiveCompliance (Matrix.diagonal ![m, m, I_b]) (pendulumJacobian u q))
      (((1 : ℝ) / 10) ^ 2 • Matrix.diagonal (fun _ : Fin 2 ↦ (10 : ℝ) ^ 15) +
        ((1 : ℝ) / 10) • Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)))).det ∧
    IsUnit (bilateralLinOp
      (effectiveCompliance (Matrix.diagonal ![m, m, I_b]) (pendulumJacobian u q))
      (((1 : ℝ) / 10) ^ 2 • Matrix.diagonal (fun _ : Fin 2 ↦ (10 : ℝ) ^ 15) +
        ((1 : ℝ) / 10) • Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))))⁻¹.det :=
  isUnit_det_pendulum_bilateral hm hI (by positivity)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) u q

/-- Instantiation of `isUnit_det_pendulum_bilateral` at the stiff small-step parameters
$k = 10^{15}$, $b = 1$, $h = 10^{-4}$. -/
theorem isUnit_det_pendulum_bilateral_small_dt {m I_b : ℝ} (hm : 0 < m) (hI : 0 < I_b)
    (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) :
    IsUnit (bilateralLinOp
      (effectiveCompliance (Matrix.diagonal ![m, m, I_b]) (pendulumJacobian u q))
      (((10 : ℝ) ^ (-4 : ℤ)) ^ 2 • Matrix.diagonal (fun _ : Fin 2 ↦ (10 : ℝ) ^ 15) +
        ((10 : ℝ) ^ (-4 : ℤ)) • Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)))).det ∧
    IsUnit (bilateralLinOp
      (effectiveCompliance (Matrix.diagonal ![m, m, I_b]) (pendulumJacobian u q))
      (((10 : ℝ) ^ (-4 : ℤ)) ^ 2 • Matrix.diagonal (fun _ : Fin 2 ↦ (10 : ℝ) ^ 15) +
        ((10 : ℝ) ^ (-4 : ℤ)) • Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))))⁻¹.det :=
  isUnit_det_pendulum_bilateral hm hI (by positivity)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) u q

end Pendulum2D

end Papers.arxiv_1905_10828
end

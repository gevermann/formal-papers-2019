module

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_1905_10828.BilateralConstraints

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Unilaterally Constrained Spring-Damper Quadratic Program

This module formalizes Section 5 of Evan M. Drumwright, *An Unconditionally Stable First-Order
Constraint Solver for Multibody Systems* (`arXiv:1905.10828v1`, 2019-05-26, `wafr.tex`), covering
the unilaterally constrained compliant spring-damper model and its strictly convex
quadratic-programming (QP) formulation:

1. **Continuous unilateral DAE vs. DPP equivalence**: equivalence between the nonlinear
   maximization law $\lambda = \max(0, r)$ (where $r = -K\phi - B\dot{\phi} - \hat{M}\dot{G}v$)
   and the strictly convex quadratic program minimizing $\frac{1}{2}\lambda^\top\lambda$ subject
   to $\lambda \ge r$ and $\lambda \ge 0$, packaged both directly via `IsMinOn` and via
   `Optimization.IsQPPrimalOpt`, together with the exact constraint-space complementarity law
   $\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi - \hat{f} = \lambda - r \ge 0$.
2. **Time-discretized unilateral DPP algebraic elimination**: exact algebraic reduction of the
   lifted system in $(\lambda_1, \phi_1, \dot{\phi}_1)$ to the purely inequality-constrained QP
   in $\lambda_1$ with system matrix $P = I + (h^2 K + h B) G M^{-1} G^\top$ and right-hand side
   $r = -K\phi_0 - (h K + B)(\dot{\phi}_0 + h G M^{-1} f + h \dot{G} v_0) - \hat{M}\dot{G}v_0$.
3. **Unconditional feasibility, strict convexity, and unique global minimizer**: for any
   positive semidefinite matrix $W$ and nonnegative diagonal scaling $s \ge 0$, the matrix
   $P = I + \mathrm{diag}(s) W$ admits a nonnegative vector $v \ge 0$ with strictly positive
   image $P v > 0$ (proved via Hahn–Banach separation on the standard simplex), yielding
   unconditional feasibility and a unique global QP minimizer for arbitrary (even rank-deficient
   or opposing) Jacobians $G$, nonnegative diagonal $K, B$, and any $h \ge 0$ and right-hand
   side $r$. Concrete counterexamples (both 1-DOF redundant and 2-DOF full-row-rank) show that
   uniform scaling $\lambda = t \mathbf{1}$ can fail to attain feasibility even though a
   non-uniform strictly feasible ray exists.
4. **Concrete unilateral models**: closed-form unique optimal solution for the 1D pendulum with a
   soft range-of-motion limit (including verification at $k = 10^{12}$, $b = 0$, $I_b = 1$ for
   all $h > 0$), and stiffness scaling and conservation for the Winkler elastic foundation model.

## Main declarations

- `Papers.arxiv_1905_10828.unilateralForceMax`,
  `Papers.arxiv_1905_10828.IsUnilateralContinuousFeasible`,
  `Papers.arxiv_1905_10828.unilateralContinuousRhs`,
  `Papers.arxiv_1905_10828.unilateralStackedA`,
  `Papers.arxiv_1905_10828.unilateralStackedB`.
- `Papers.arxiv_1905_10828.isMinOn_unilateralContinuousQP_iff`,
  `Papers.arxiv_1905_10828.isQPPrimalOpt_unilateralContinuousQP_iff`,
  `Papers.arxiv_1905_10828.existsUnique_isQPPrimalOpt_unilateralContinuousQP`,
  `Papers.arxiv_1905_10828.unilateral_constraint_dynamics_complementarity`,
  `Papers.arxiv_1905_10828.exists_unilateral_constraint_dynamics_inactive_counterexample`.
- `Papers.arxiv_1905_10828.unilateralMatrix`, `Papers.arxiv_1905_10828.unilateralRhs`,
  `Papers.arxiv_1905_10828.IsUnilateralQPFeasible`,
  `Papers.arxiv_1905_10828.isUnilateralQPFeasible_iff_isQPFeasible`,
  `Papers.arxiv_1905_10828.unilateral_lifted_feasible_iff`.
- `Papers.arxiv_1905_10828.exists_nonneg_pos_one_add_diag_mul_posSemidef`,
  `Papers.arxiv_1905_10828.unilateralQP_feasible`,
  `Papers.arxiv_1905_10828.strictConvexOn_unilateralQPObj`,
  `Papers.arxiv_1905_10828.unilateralQP_existsUnique_opt`,
  `Papers.arxiv_1905_10828.exists_uniform_ray_infeasible_unilateralQP`,
  `Papers.arxiv_1905_10828.exists_uniform_ray_infeasible_fullRank_unilateralQP`.
- `Papers.arxiv_1905_10828.unilateral1DOpt`,
  `Papers.arxiv_1905_10828.isQPPrimalOpt_unilateral1DOpt`,
  `Papers.arxiv_1905_10828.unilateral1D_existsUnique_opt`,
  `Papers.arxiv_1905_10828.isQPPrimalOpt_unilateral1DPendulum_stiff`.
- `Papers.arxiv_1905_10828.winklerElementStiffness`,
  `Papers.arxiv_1905_10828.winklerElementStiffness_strictAnti`,
  `Papers.arxiv_1905_10828.winklerElementStiffness_900_lt_100`,
  `Papers.arxiv_1905_10828.winklerElementStiffness_total`.

## Source correspondence

Anchored to `wafr.tex` (`arXiv:1905.10828v1`):
- Section 5.1–5.2 (Eqs. (67)–(68)): continuous unilateral DAE vs. QP equivalence and
  constraint-space complementarity (`unilateralForceMax`, `IsUnilateralContinuousFeasible`,
  `unilateralContinuousRhs`, `isMinOn_unilateralContinuousQP_iff`,
  `isQPPrimalOpt_unilateralContinuousQP_iff`, `unilateral_constraint_dynamics_complementarity`).
- Section 5.3 (Eq. (75)): algebraic elimination (`unilateralMatrix`,
  `unilateralRhs`, `unilateral_lifted_feasible_iff`), unconditional feasibility
  (`exists_nonneg_pos_one_add_diag_mul_posSemidef`, `unilateralQP_feasible`), strict convexity
  and uniqueness (`strictConvexOn_unilateralQPObj`, `unilateralQP_existsUnique_opt`), and
  uniform-ray remark (`exists_uniform_ray_infeasible_unilateralQP`,
  `exists_uniform_ray_infeasible_fullRank_unilateralQP`).
- Section 5.4 (Fig. 6): 1D pendulum with soft range-of-motion limit
  (`unilateral1DOpt`, `isQPPrimalOpt_unilateral1DOpt`,
  `isQPPrimalOpt_unilateral1DPendulum_stiff`).
- Section 5.5 (Fig. 7): Winkler elastic foundation
  stiffness (`winklerElementStiffness`, `winklerElementStiffness_strictAnti`,
  `winklerElementStiffness_900_lt_100`, `winklerElementStiffness_total`).

## Formalization Notes

1. **Constraint-space dynamics redundancy under unilateral constraints (Sections 5.2–5.3,
   Eq. (67), lines 606, 614, 629; also Sections 6.1–6.2,
   lines 799–800, 822)**: The text asserts that $\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi =
   \hat{f}$ follows from $\lambda = \max(0, -K\phi - B\dot{\phi} - \hat{M}\dot{G}v)$ and is
   redundant in the continuous DAE. When a constraint is inactive ($r_i < 0$, e.g., separation at
   rest), $\lambda_i = 0$ gives $\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi - \hat{f} = \lambda - r
   = (-r)_+ > 0$ rather than $0$ (`unilateral_constraint_dynamics_complementarity`,
   `exists_unilateral_constraint_dynamics_inactive_counterexample`).
2. **Uniform-ray feasibility remark (Section 5.3, line 679)**: The feasibility argument remarks
   that "simply increasing $\lambda_1$ until all inequality constraints are satisfied yields a
   feasible point." When constraints have opposing Jacobians of different magnitudes, uniformly
   increasing all components along $\lambda_1 = t \mathbf{1}$ can drive a row of $P \lambda_1$
   negative for all $t \ge 0$, even when $G$ has full row rank
   (`exists_uniform_ray_infeasible_unilateralQP`,
   `exists_uniform_ray_infeasible_fullRank_unilateralQP`). Unconditional feasibility nonetheless
   holds by scaling along a non-uniform nonnegative ray $v \ge 0$ satisfying $P v > 0$
   (`exists_nonneg_pos_one_add_diag_mul_posSemidef`, `unilateralQP_feasible`).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_1905_10828

/-! ### Continuous Unilateral DAE vs. DPP Equivalence -/

section ContinuousUnilateral

variable {ι : Type*}

/-- Componentwise compressive unilateral force law $\lambda_i = \max(0, r_i)$. -/
def unilateralForceMax (r : ι → ℝ) : ι → ℝ := fun i ↦ max 0 (r i)

lemma unilateralForceMax_def (r : ι → ℝ) :
    unilateralForceMax r = fun i ↦ max 0 (r i) := rfl

@[simp, grind =]
lemma unilateralForceMax_apply (r : ι → ℝ) (i : ι) :
    unilateralForceMax r i = max 0 (r i) := rfl

@[simp, grind =]
lemma unilateralForceMax_zero : unilateralForceMax (0 : ι → ℝ) = 0 := by
  ext i; simp

/-- Feasibility predicate for the continuous unilateral QP: $\lambda \ge r$ and $\lambda \ge 0$
componentwise. -/
def IsUnilateralContinuousFeasible (r lam : ι → ℝ) : Prop :=
  (∀ i, r i ≤ lam i) ∧ (∀ i, 0 ≤ lam i)

lemma isUnilateralContinuousFeasible_def (r lam : ι → ℝ) :
    IsUnilateralContinuousFeasible r lam = ((∀ i, r i ≤ lam i) ∧ (∀ i, 0 ≤ lam i)) := rfl

@[simp, grind =]
lemma isUnilateralContinuousFeasible_iff (r lam : ι → ℝ) :
    IsUnilateralContinuousFeasible r lam ↔ (∀ i, r i ≤ lam i) ∧ (∀ i, 0 ≤ lam i) := Iff.rfl

/-- Componentwise characterization of `IsUnilateralContinuousFeasible` via `unilateralForceMax`. -/
theorem isUnilateralContinuousFeasible_iff_le (r lam : ι → ℝ) :
    IsUnilateralContinuousFeasible r lam ↔ ∀ i, unilateralForceMax r i ≤ lam i := by
  simp only [isUnilateralContinuousFeasible_iff, unilateralForceMax_apply, max_le_iff]
  exact ⟨fun ⟨hr, h0⟩ i ↦ ⟨h0 i, hr i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩

/-- `unilateralForceMax r` is feasible for the continuous unilateral QP. -/
theorem isUnilateralContinuousFeasible_unilateralForceMax (r : ι → ℝ) :
    IsUnilateralContinuousFeasible r (unilateralForceMax r) :=
  (isUnilateralContinuousFeasible_iff_le r _).mpr fun _ ↦ le_rfl

/-- Constraint-space right-hand side
$r = -K\phi - B\dot{\phi} - (G M^{-1} G^\top)^{-1} \dot{G} v$ for the continuous unilateral DAE
and DPP. -/
noncomputable def unilateralContinuousRhs {ι_v ι_c : Type*} [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G Gdot : Matrix ι_c ι_v ℝ) (K B : Matrix ι_c ι_c ℝ)
    (v : ι_v → ℝ) (φ φDot : ι_c → ℝ) : ι_c → ℝ :=
  -(K *ᵥ φ) - B *ᵥ φDot - (G * M⁻¹ * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v)

lemma unilateralContinuousRhs_def {ι_v ι_c : Type*} [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G Gdot : Matrix ι_c ι_v ℝ) (K B : Matrix ι_c ι_c ℝ)
    (v : ι_v → ℝ) (φ φDot : ι_c → ℝ) :
    unilateralContinuousRhs M G Gdot K B v φ φDot =
      -(K *ᵥ φ) - B *ᵥ φDot - (G * M⁻¹ * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v) := rfl

@[simp, grind =]
lemma unilateralContinuousRhs_apply {ι_v ι_c : Type*} [Fintype ι_v] [Fintype ι_c]
    [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G Gdot : Matrix ι_c ι_v ℝ) (K B : Matrix ι_c ι_c ℝ)
    (v : ι_v → ℝ) (φ φDot : ι_c → ℝ) (i : ι_c) :
    unilateralContinuousRhs M G Gdot K B v φ φDot i =
      (-(K *ᵥ φ) - B *ᵥ φDot - (G * M⁻¹ * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v)) i := rfl

/-- Stacked inequality matrix `fromRows (-P) (-1)` encoding $P\lambda \ge r$ and $\lambda \ge 0$
in standard QP form $A\lambda \le b$ over `ι ⊕ ι`. -/
def unilateralStackedA [DecidableEq ι] (P : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) ι ℝ :=
  Matrix.fromRows (-P) (-1)

lemma unilateralStackedA_def [DecidableEq ι] (P : Matrix ι ι ℝ) :
    unilateralStackedA P = Matrix.fromRows (-P) (-1) := rfl

@[simp, grind =]
lemma unilateralStackedA_apply_inl [DecidableEq ι] (P : Matrix ι ι ℝ) (i j : ι) :
    unilateralStackedA P (Sum.inl i) j = -P i j := rfl

@[simp, grind =]
lemma unilateralStackedA_apply_inr [DecidableEq ι] (P : Matrix ι ι ℝ) (i j : ι) :
    unilateralStackedA P (Sum.inr i) j = -(1 : Matrix ι ι ℝ) i j := rfl

/-- Stacked right-hand side `Sum.elim (-r) 0` pairing with `unilateralStackedA P` to encode
$P\lambda \ge r$ and $\lambda \ge 0$ in standard QP form $A\lambda \le b$. -/
def unilateralStackedB (r : ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim (-r) 0

lemma unilateralStackedB_def (r : ι → ℝ) :
    unilateralStackedB r = Sum.elim (-r) 0 := rfl

@[simp, grind =]
lemma unilateralStackedB_apply_inl (r : ι → ℝ) (i : ι) :
    unilateralStackedB r (Sum.inl i) = -r i := rfl

@[simp, grind =]
lemma unilateralStackedB_apply_inr (r : ι → ℝ) (i : ι) :
    unilateralStackedB r (Sum.inr i) = 0 := rfl

/-- Standard QP feasibility for `(unilateralStackedA 1, unilateralStackedB r)` is equivalent to
`IsUnilateralContinuousFeasible r`. -/
theorem isUnilateralContinuousFeasible_iff_isQPFeasible [Fintype ι] [DecidableEq ι]
    (r lam : ι → ℝ) :
    IsUnilateralContinuousFeasible r lam ↔
      Optimization.IsQPFeasible (unilateralStackedA (1 : Matrix ι ι ℝ))
        (unilateralStackedB r) lam := by
  rw [isUnilateralContinuousFeasible_iff, Optimization.isQPFeasible_iff,
    unilateralStackedA_def, unilateralStackedB_def, Matrix.fromRows_mulVec]
  constructor
  · rintro ⟨hr, h0⟩ (i | i)
    · simpa [Matrix.neg_mulVec, Matrix.one_mulVec] using hr i
    · simpa [Matrix.neg_mulVec, Matrix.one_mulVec] using h0 i
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [Matrix.neg_mulVec, Matrix.one_mulVec] using h (Sum.inl i)
    · simpa [Matrix.neg_mulVec, Matrix.one_mulVec] using h (Sum.inr i)

/-- Continuous unilateral DAE vs. DPP equivalence: a vector `lam` minimizes the unit-Hessian QP
objective $\frac{1}{2}\lambda^\top\lambda$ over `{l | IsUnilateralContinuousFeasible r l}` if and
only if `lam = unilateralForceMax r`. -/
theorem isMinOn_unilateralContinuousQP_iff [Fintype ι] [DecidableEq ι] (r lam : ι → ℝ) :
    (IsUnilateralContinuousFeasible r lam ∧
      IsMinOn (Optimization.qpObj (1 : Matrix ι ι ℝ) 0)
        {l | IsUnilateralContinuousFeasible r l} lam) ↔
      lam = unilateralForceMax r := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hle : ∀ i, unilateralForceMax r i ≤ lam i :=
      (isUnilateralContinuousFeasible_iff_le r lam).mp hfeas
    have hobj : Optimization.qpObj (1 : Matrix ι ι ℝ) 0 lam ≤
        Optimization.qpObj (1 : Matrix ι ι ℝ) 0 (unilateralForceMax r) :=
      hmin (isUnilateralContinuousFeasible_unilateralForceMax r)
    rw [Optimization.qpObj_zero_grad, Optimization.qpObj_zero_grad,
      Matrix.one_mulVec, Matrix.one_mulVec] at hobj
    have hsum_le : ∑ i : ι, (lam i) ^ 2 ≤ ∑ i : ι, (unilateralForceMax r i) ^ 2 := by
      have hdot : lam ⬝ᵥ lam ≤ unilateralForceMax r ⬝ᵥ unilateralForceMax r := by linarith
      simpa only [dotProduct, sq] using hdot
    have hterm_ge : ∀ i : ι, (unilateralForceMax r i) ^ 2 ≤ (lam i) ^ 2 := fun i ↦ by
      have h0 : 0 ≤ unilateralForceMax r i := le_max_left 0 (r i)
      nlinarith [hle i]
    have hsum_eq : ∑ i : ι, ((lam i) ^ 2 - (unilateralForceMax r i) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib]
      linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_ge i]
    have hsq_eq : ∀ i : ι, (lam i) ^ 2 - (unilateralForceMax r i) ^ 2 = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hterm_ge j)).mp hsum_eq
        i (Finset.mem_univ i)
    ext i
    have h0 : 0 ≤ unilateralForceMax r i := le_max_left 0 (r i)
    nlinarith [hsq_eq i, hle i]
  · rintro rfl
    refine ⟨isUnilateralContinuousFeasible_unilateralForceMax r, fun l hl ↦ ?_⟩
    change Optimization.qpObj (1 : Matrix ι ι ℝ) 0 (unilateralForceMax r) ≤
      Optimization.qpObj (1 : Matrix ι ι ℝ) 0 l
    rw [Optimization.qpObj_zero_grad, Optimization.qpObj_zero_grad,
      Matrix.one_mulVec, Matrix.one_mulVec]
    have hle : ∀ i, unilateralForceMax r i ≤ l i :=
      (isUnilateralContinuousFeasible_iff_le r l).mp hl
    have hdot : unilateralForceMax r ⬝ᵥ unilateralForceMax r ≤ l ⬝ᵥ l :=
      Finset.sum_le_sum fun i _ ↦ by
        have h0 : 0 ≤ unilateralForceMax r i := le_max_left 0 (r i)
        nlinarith [hle i]
    linarith

/-- Equivalence between `Optimization.IsQPPrimalOpt` for the stacked continuous unilateral QP
and the explicit formula `lam = unilateralForceMax r`. -/
theorem isQPPrimalOpt_unilateralContinuousQP_iff [Fintype ι] [DecidableEq ι] (r lam : ι → ℝ) :
    Optimization.IsQPPrimalOpt (1 : Matrix ι ι ℝ) 0
        (unilateralStackedA (1 : Matrix ι ι ℝ)) (unilateralStackedB r) lam ↔
      lam = unilateralForceMax r := by
  rw [Optimization.isQPPrimalOpt_iff_isMinOn, ← isMinOn_unilateralContinuousQP_iff]
  have hset : Optimization.qpFeasibleSet (unilateralStackedA (1 : Matrix ι ι ℝ))
      (unilateralStackedB r) = {l | IsUnilateralContinuousFeasible r l} := by
    ext l
    rw [Optimization.mem_qpFeasibleSet_iff, ← isUnilateralContinuousFeasible_iff_isQPFeasible]
    rfl
  rw [hset]
  rfl

/-- Existence and uniqueness of the primal optimal solution of the continuous unilateral QP,
evaluated at the constraint-space right-hand side `unilateralContinuousRhs`. -/
theorem existsUnique_isQPPrimalOpt_unilateralContinuousQP {ι_v ι_c : Type*}
    [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    (M : Matrix ι_v ι_v ℝ) (G Gdot : Matrix ι_c ι_v ℝ) (K B : Matrix ι_c ι_c ℝ)
    (v : ι_v → ℝ) (φ φDot : ι_c → ℝ) :
    ∃! lam : ι_c → ℝ,
      Optimization.IsQPPrimalOpt (1 : Matrix ι_c ι_c ℝ) 0
        (unilateralStackedA (1 : Matrix ι_c ι_c ℝ))
        (unilateralStackedB (unilateralContinuousRhs M G Gdot K B v φ φDot)) lam := by
  refine ⟨unilateralForceMax (unilateralContinuousRhs M G Gdot K B v φ φDot),
    (isQPPrimalOpt_unilateralContinuousQP_iff _ _).mpr rfl,
    fun lam hlam ↦ (isQPPrimalOpt_unilateralContinuousQP_iff _ _).mp hlam⟩

/-- Exact constraint-space complementarity relation for the continuous unilateral DAE: given
invertible $M$ and $\hat{M}^{-1} = G M^{-1} G^\top$, the equations of motion
$M \dot{v} = G^\top \lambda + f$, $\ddot{\phi} = G \dot{v} + \dot{G} v$, and
$\lambda = \max(0, r)$ with $r = -K\phi - B\dot{\phi} - \hat{M}\dot{G}v$ yield
$\lambda \ge 0$, $\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi - \hat{f} = \lambda - r \ge 0$,
and complementarity $\lambda_i (\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi - \hat{f})_i = 0$.
In particular, $\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi = \hat{f}$ holds if and only if
every constraint satisfies $0 \le r_i$. -/
theorem unilateral_constraint_dynamics_complementarity {ι_v ι_c : Type*}
    [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    {M : Matrix ι_v ι_v ℝ} {G Gdot : Matrix ι_c ι_v ℝ} {K B : Matrix ι_c ι_c ℝ}
    {v vDot f : ι_v → ℝ} {φ φDot φDDot lam : ι_c → ℝ}
    (hM : IsUnit M.det) (hW : IsUnit (effectiveCompliance M G).det)
    (hv : M *ᵥ vDot = Gᵀ *ᵥ lam + f)
    (hφ : φDDot = G *ᵥ vDot + Gdot *ᵥ v)
    (hlam : lam = unilateralForceMax (unilateralContinuousRhs M G Gdot K B v φ φDot)) :
    let r := unilateralContinuousRhs M G Gdot K B v φ φDot
    let dyn := effectiveInertia M G *ᵥ φDDot + B *ᵥ φDot + K *ᵥ φ - constraintSpaceForce M G f
    (∀ i, 0 ≤ lam i) ∧
    dyn = lam - r ∧
    (∀ i, 0 ≤ dyn i) ∧
    (∀ i, lam i * dyn i = 0) ∧
    (effectiveInertia M G *ᵥ φDDot + B *ᵥ φDot + K *ᵥ φ = constraintSpaceForce M G f ↔
      ∀ i, 0 ≤ r i) := by
  intro r dyn
  have hvDot : vDot = M⁻¹ *ᵥ (Gᵀ *ᵥ lam + f) := by
    rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  have hφ' : φDDot = effectiveCompliance M G *ᵥ lam + (G * M⁻¹) *ᵥ f + Gdot *ᵥ v := by
    rw [hφ, hvDot, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, effectiveCompliance_def]
  have hmul : effectiveInertia M G *ᵥ φDDot =
      lam + constraintSpaceForce M G f + effectiveInertia M G *ᵥ (Gdot *ᵥ v) := by
    rw [hφ', Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      effectiveInertia_mul_effectiveCompliance hW, Matrix.one_mulVec, constraintSpaceForce_def]
  have hdyn : dyn = lam - r := by
    dsimp only [dyn, r]
    rw [hmul, unilateralContinuousRhs_def, ← effectiveCompliance_def, ← effectiveInertia_def]
    abel
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ by
    rw [hlam, unilateralForceMax_apply]
    exact le_max_left 0 (r i)
  have hdyn_nn : ∀ i, 0 ≤ dyn i := fun i ↦ by
    rw [hdyn, Pi.sub_apply, hlam, unilateralForceMax_apply]
    linarith [le_max_right (0 : ℝ) (r i)]
  have hcomp : ∀ i, lam i * dyn i = 0 := fun i ↦ by
    rw [hdyn, Pi.sub_apply, hlam, unilateralForceMax_apply]
    rcases le_total 0 (r i) with hle | hge
    · rw [max_eq_right hle]; ring
    · rw [max_eq_left hge]; ring
  have heq_iff :
      effectiveInertia M G *ᵥ φDDot + B *ᵥ φDot + K *ᵥ φ = constraintSpaceForce M G f ↔
        ∀ i, 0 ≤ r i := by
    have hsub0 :
        (effectiveInertia M G *ᵥ φDDot + B *ᵥ φDot + K *ᵥ φ = constraintSpaceForce M G f) ↔
          dyn = 0 := sub_eq_zero.symm
    rw [hsub0, hdyn]
    constructor
    · intro h0 i
      have hi := congr_fun h0 i
      rw [Pi.sub_apply, Pi.zero_apply, hlam, unilateralForceMax_apply] at hi
      linarith [le_max_left (0 : ℝ) (r i)]
    · intro hr
      ext i
      rw [Pi.sub_apply, Pi.zero_apply, hlam, unilateralForceMax_apply, max_eq_right (hr i),
        sub_self]
  exact ⟨hlam_nn, hdyn, hdyn_nn, hcomp, heq_iff⟩

/-- Concrete 1D particle witness showing that the continuous unilateral constraint dynamics equation
$\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi = \hat{f}$ need not hold when the constraint is
inactive: a unit-mass particle at rest above the unilateral surface ($\phi = (1,) > 0$) with
$M = G = K = I_1$, $B = \dot{G} = 0$, $f = 0$, $v = \dot{v} = \dot{\phi} = \ddot{\phi} = 0$,
and $\lambda = \max(0, r) = 0$ satisfies all DAE laws, yet
$\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi \neq \hat{f}$. -/
theorem exists_unilateral_constraint_dynamics_inactive_counterexample :
    ∃ (M G Gdot K B : Matrix (Fin 1) (Fin 1) ℝ)
      (v vDot f φ φDot φDDot lam : Fin 1 → ℝ),
      M.PosDef ∧
      Function.Injective Gᵀ.mulVec ∧
      IsUnit (effectiveCompliance M G).det ∧
      (∀ i, 0 ≤ K i i) ∧
      (∀ i, 0 ≤ B i i) ∧
      M *ᵥ vDot = Gᵀ *ᵥ lam + f ∧
      φDDot = G *ᵥ vDot + Gdot *ᵥ v ∧
      lam = unilateralForceMax (unilateralContinuousRhs M G Gdot K B v φ φDot) ∧
      0 < φ 0 ∧
      effectiveInertia M G *ᵥ φDDot + B *ᵥ φDot + K *ᵥ φ ≠ constraintSpaceForce M G f := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := 1
  let φ : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨M, G, 0, K, 0, 0, 0, 0, φ, 0, 0, 0, Matrix.PosDef.one, ?_, ?_,
    fun _ ↦ by norm_num [K], fun _ ↦ le_rfl, by simp, by simp, ?_, by norm_num [φ], ?_⟩
  · intro x y hxy
    simpa [G] using hxy
  · rw [effectiveCompliance_one_left, Matrix.transpose_one, Matrix.mul_one, Matrix.det_one]
    exact isUnit_one
  · ext i
    rw [unilateralForceMax_apply, unilateralContinuousRhs_apply]
    simp [M, G, K, φ]
  · intro heq
    have hM1 : effectiveInertia M G = 1 := by
      simpa [M, G] using effectiveInertia_one_right (M := (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (by simp)
    have hf0 : constraintSpaceForce M G 0 = 0 := constraintSpaceForce_zero M G
    rw [hM1, hf0, Matrix.mulVec_zero, Matrix.zero_mulVec, zero_add, zero_add] at heq
    have h0 := congr_fun heq 0
    simp [K, φ] at h0

end ContinuousUnilateral

/-! ### Time-Discretized Unilateral DPP Algebraic Elimination -/

section TimeDiscretizedElimination

variable {ι_v ι_c : Type*} [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]

/-- Constraint-system matrix $P = I + (h^2 K + h B) G M^{-1} G^\top$ of the time-discretized
unilateral QP. -/
noncomputable def unilateralMatrix (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ)
    (K B : Matrix ι_c ι_c ℝ) (h : ℝ) : Matrix ι_c ι_c ℝ :=
  1 + (h ^ 2 • K + h • B) * (G * M⁻¹ * Gᵀ)

lemma unilateralMatrix_def (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ)
    (K B : Matrix ι_c ι_c ℝ) (h : ℝ) :
    unilateralMatrix M G K B h = 1 + (h ^ 2 • K + h • B) * (G * M⁻¹ * Gᵀ) := rfl

@[simp, grind =]
lemma unilateralMatrix_zero_step (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ)
    (K B : Matrix ι_c ι_c ℝ) :
    unilateralMatrix M G K B 0 = 1 := by
  simp [unilateralMatrix_def]

@[simp, grind =]
lemma unilateralMatrix_zero_kb (M : Matrix ι_v ι_v ℝ) (G : Matrix ι_c ι_v ℝ) (h : ℝ) :
    unilateralMatrix M G 0 0 h = 1 := by
  simp [unilateralMatrix_def]

/-- Right-hand side vector
$r = -K\phi_0 - (h K + B)(\dot{\phi}_0 + h G M^{-1} f + h \dot{G} v_0) -
(G M^{-1} G^\top)^{-1} \dot{G} v_0$
of the time-discretized unilateral QP. -/
noncomputable def unilateralRhs (M : Matrix ι_v ι_v ℝ) (G Gdot : Matrix ι_c ι_v ℝ)
    (K B : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) (h : ℝ) : ι_c → ℝ :=
  -(K *ᵥ φ₀) - (h • K + B) *ᵥ (φDot₀ + h • ((G * M⁻¹) *ᵥ f) + h • (Gdot *ᵥ v₀)) -
    (G * M⁻¹ * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀)

lemma unilateralRhs_def (M : Matrix ι_v ι_v ℝ) (G Gdot : Matrix ι_c ι_v ℝ)
    (K B : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) (h : ℝ) :
    unilateralRhs M G Gdot K B f v₀ φ₀ φDot₀ h =
      -(K *ᵥ φ₀) - (h • K + B) *ᵥ (φDot₀ + h • ((G * M⁻¹) *ᵥ f) + h • (Gdot *ᵥ v₀)) -
        (G * M⁻¹ * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀) := rfl

@[simp, grind =]
lemma unilateralRhs_zero_step (M : Matrix ι_v ι_v ℝ) (G Gdot : Matrix ι_c ι_v ℝ)
    (K B : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) :
    unilateralRhs M G Gdot K B f v₀ φ₀ φDot₀ 0 =
      unilateralContinuousRhs M G Gdot K B v₀ φ₀ φDot₀ := by
  simp [unilateralRhs_def, unilateralContinuousRhs_def]

/-- Feasibility predicate for the reduced time-discretized unilateral QP:
$r \le P \lambda$ and $0 \le \lambda$ componentwise. -/
def IsUnilateralQPFeasible {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (r lam : ι → ℝ) : Prop :=
  (∀ i, r i ≤ (P *ᵥ lam) i) ∧ (∀ i, 0 ≤ lam i)

lemma isUnilateralQPFeasible_def {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (r lam : ι → ℝ) :
    IsUnilateralQPFeasible P r lam = ((∀ i, r i ≤ (P *ᵥ lam) i) ∧ (∀ i, 0 ≤ lam i)) := rfl

@[simp, grind =]
lemma isUnilateralQPFeasible_iff {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (r lam : ι → ℝ) :
    IsUnilateralQPFeasible P r lam ↔ (∀ i, r i ≤ (P *ᵥ lam) i) ∧ (∀ i, 0 ≤ lam i) := Iff.rfl

/-- Equivalence between `IsUnilateralQPFeasible P r` and standard QP feasibility
`Optimization.IsQPFeasible (unilateralStackedA P) (unilateralStackedB r)`. -/
theorem isUnilateralQPFeasible_iff_isQPFeasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (r lam : ι → ℝ) :
    IsUnilateralQPFeasible P r lam ↔
      Optimization.IsQPFeasible (unilateralStackedA P) (unilateralStackedB r) lam := by
  rw [isUnilateralQPFeasible_iff, Optimization.isQPFeasible_iff,
    unilateralStackedA_def, unilateralStackedB_def, Matrix.fromRows_mulVec]
  constructor
  · rintro ⟨hr, h0⟩ (i | i)
    · simpa [Matrix.neg_mulVec] using hr i
    · simpa [Matrix.neg_mulVec, Matrix.one_mulVec] using h0 i
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [Matrix.neg_mulVec] using h (Sum.inl i)
    · simpa [Matrix.neg_mulVec, Matrix.one_mulVec] using h (Sum.inr i)

/-- Exact algebraic elimination of $(\phi_1, \dot{\phi}_1)$ in the time-discretized unilateral
DPP: a force vector $\lambda$ extends to a feasible triple $(\lambda, \phi_1, \dot{\phi}_1)$
of the lifted discretization if and only if it satisfies the reduced inequality constraints
`IsUnilateralQPFeasible (unilateralMatrix M G K B h) (unilateralRhs M G Gdot K B f v₀ φ₀ φDot₀ h)`.
-/
theorem unilateral_lifted_feasible_iff
    (M : Matrix ι_v ι_v ℝ) (G Gdot : Matrix ι_c ι_v ℝ) (K B : Matrix ι_c ι_c ℝ)
    (f v₀ : ι_v → ℝ) (φ₀ φDot₀ : ι_c → ℝ) (h : ℝ) (lam : ι_c → ℝ) :
    (∃ φ₁ φDot₁ : ι_c → ℝ,
      φ₁ = φ₀ + h • φDot₁ ∧
      φDot₁ = φDot₀ + h • ((G * M⁻¹) *ᵥ (Gᵀ *ᵥ lam + f) + Gdot *ᵥ v₀) ∧
      (∀ i, (-(K *ᵥ φ₁) - B *ᵥ φDot₁ - (G * M⁻¹ * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀)) i ≤ lam i) ∧
      (∀ i, 0 ≤ lam i)) ↔
      IsUnilateralQPFeasible (unilateralMatrix M G K B h)
        (unilateralRhs M G Gdot K B f v₀ φ₀ φDot₀ h) lam := by
  let φDot₁₀ : ι_c → ℝ := φDot₀ + h • ((G * M⁻¹) *ᵥ (Gᵀ *ᵥ lam + f) + Gdot *ᵥ v₀)
  let φ₁₀ : ι_c → ℝ := φ₀ + h • φDot₁₀
  have hdiff :
      lam - (-(K *ᵥ φ₁₀) - B *ᵥ φDot₁₀ - (G * M⁻¹ * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀)) =
        unilateralMatrix M G K B h *ᵥ lam -
          unilateralRhs M G Gdot K B f v₀ φ₀ φDot₀ h := by
    have hφDot :
        φDot₁₀ = (φDot₀ + h • ((G * M⁻¹) *ᵥ f) + h • (Gdot *ᵥ v₀)) +
          h • ((G * M⁻¹ * Gᵀ) *ᵥ lam) := by
      simp only [φDot₁₀, Matrix.mulVec_add, smul_add, Matrix.mulVec_mulVec]
      abel
    have hKB :
        K *ᵥ φ₁₀ + B *ᵥ φDot₁₀ =
          K *ᵥ φ₀ + (h • K + B) *ᵥ φDot₁₀ := by
      simp only [φ₁₀, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
      abel
    have hscale :
        (h • K + B) *ᵥ (h • ((G * M⁻¹ * Gᵀ) *ᵥ lam)) =
          ((h ^ 2 • K + h • B) * (G * M⁻¹ * Gᵀ)) *ᵥ lam := by
      rw [← Matrix.mulVec_mulVec lam (h ^ 2 • K + h • B) (G * M⁻¹ * Gᵀ),
        Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        smul_add, smul_smul, ← sq]
    rw [unilateralMatrix_def, unilateralRhs_def, Matrix.add_mulVec, Matrix.one_mulVec]
    have h1 :
        lam - (-(K *ᵥ φ₁₀) - B *ᵥ φDot₁₀ - (G * M⁻¹ * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀)) =
          lam + (K *ᵥ φ₁₀ + B *ᵥ φDot₁₀) + (G * M⁻¹ * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀) := by abel
    rw [h1, hKB, hφDot, Matrix.mulVec_add, hscale]
    abel
  have hineq :
      (∀ i, (-(K *ᵥ φ₁₀) - B *ᵥ φDot₁₀ - (G * M⁻¹ * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀)) i ≤ lam i) ↔
        ∀ i, unilateralRhs M G Gdot K B f v₀ φ₀ φDot₀ h i ≤
          (unilateralMatrix M G K B h *ᵥ lam) i := by
    refine forall_congr' fun i ↦ ?_
    have hi : lam i - (-(K *ᵥ φ₁₀) - B *ᵥ φDot₁₀ - (G * M⁻¹ * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀)) i =
        (unilateralMatrix M G K B h *ᵥ lam) i -
          unilateralRhs M G Gdot K B f v₀ φ₀ φDot₀ h i := congr_fun hdiff i
    constructor <;> intro hle <;> linarith
  rw [isUnilateralQPFeasible_iff]
  constructor
  · rintro ⟨φ₁, φDot₁, rfl, rfl, h1, h0⟩
    exact ⟨hineq.mp h1, h0⟩
  · rintro ⟨h1, h0⟩
    exact ⟨φ₁₀, φDot₁₀, rfl, rfl, hineq.mpr h1, h0⟩

end TimeDiscretizedElimination

/-! ### Unconditional Feasibility, Strict Convexity, and Unique Global Minimizer -/

section UnconditionalFeasibility

private lemma continuous_mulVec_pi {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    Continuous fun y : ι → ℝ ↦ A *ᵥ y :=
  continuous_pi fun i ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_const (y := A i j)).mul (continuous_apply j)

/-- Cone positivity lemma: for any finite index type `ι`, nonnegative diagonal scaling `s ≥ 0`,
and positive semidefinite matrix `W`, there exists a nonnegative vector `v ≥ 0` whose image
under `(1 + diagonal s * W)` is strictly positive in every component. -/
theorem exists_nonneg_pos_one_add_diag_mul_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) {W : Matrix ι ι ℝ} (hW : W.PosSemidef) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧
      ∀ i, 0 < ((1 + Matrix.diagonal s * W) *ᵥ v) i := by
  by_cases hne : Nonempty ι
  · let P : Matrix ι ι ℝ := 1 + Matrix.diagonal s * W
    have hWsym : Wᵀ = W := by
      ext i j
      simpa [Matrix.conjTranspose] using congr_fun (congr_fun hW.isHermitian.eq i) j
    have hP_trans : Pᵀ = 1 + W * Matrix.diagonal s := by
      simp only [P, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.diagonal_transpose, hWsym]
    let Δ : Set (ι → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i : ι, y i = 1}
    have hΔ_conv : Convex ℝ Δ := by
      intro x hx y hy a b ha hb hab
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
    have hΔ_eq : Δ = (⋂ i : ι, {y : ι → ℝ | (0 : ℝ) ≤ y i}) ∩
        {y : ι → ℝ | ∑ i : ι, y i = (1 : ℝ)} := by
      ext y; simp [Δ]
    have hΔ_closed : IsClosed Δ := by
      rw [hΔ_eq]
      exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
          continuous_const)
    have hΔ_sub : Δ ⊆ Metric.closedBall (0 : ι → ℝ) 1 := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hy.1 i)]
      calc y i ≤ ∑ j : ι, y j := Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)
        _ = 1 := hy.2
    have hΔ_comp : IsCompact Δ :=
      (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset hΔ_closed hΔ_sub
    let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.mulVecLin Pᵀ
    let Kset : Set (ι → ℝ) := T '' Δ
    have hK_conv : Convex ℝ Kset := hΔ_conv.linear_image T
    have hK_comp : IsCompact Kset := hΔ_comp.image (continuous_mulVec_pi Pᵀ)
    let Nset : Set (ι → ℝ) := {z | ∀ i, z i ≤ 0}
    have hN_conv : Convex ℝ Nset := by
      intro x hx y hy a b ha hb _ i
      have hax : a * x i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (hx i)
      have hby : b * y i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hy i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hN_eq : Nset = ⋂ i : ι, {z : ι → ℝ | z i ≤ (0 : ℝ)} := by ext z; simp [Nset]
    have hN_closed : IsClosed Nset := by
      rw [hN_eq]
      exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const
    have hDisj : Disjoint Kset Nset := by
      rw [Set.disjoint_left]
      rintro z ⟨y, hyΔ, rfl⟩ hzN
      change ∀ i, (Pᵀ *ᵥ y) i ≤ 0 at hzN
      let sy : ι → ℝ := Matrix.diagonal s *ᵥ y
      have hsy_apply : ∀ i, sy i = s i * y i := fun i ↦ by
        simp [sy, Matrix.mulVec_diagonal]
      have hsy_nn : ∀ i, 0 ≤ sy i := fun i ↦ by
        rw [hsy_apply]; exact mul_nonneg (hs i) (hyΔ.1 i)
      have hdot_le : sy ⬝ᵥ (Pᵀ *ᵥ y) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hsy_nn i) (hzN i)
      have hdot_eq : sy ⬝ᵥ (Pᵀ *ᵥ y) = (∑ i : ι, s i * (y i) ^ 2) + sy ⬝ᵥ (W *ᵥ sy) := by
        rw [hP_trans, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
          dotProduct_add]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsy_apply]; ring
      have hW_nn : 0 ≤ sy ⬝ᵥ (W *ᵥ sy) := by
        simpa using hW.dotProduct_mulVec_nonneg sy
      have hsum_nn : 0 ≤ ∑ i : ι, s i * (y i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs i) (sq_nonneg (y i))
      have hsum_zero : ∑ i : ι, s i * (y i) ^ 2 = 0 := by linarith
      have hterm_zero : ∀ i, s i * (y i) ^ 2 = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (hs j) (sq_nonneg (y j))).mp hsum_zero i (Finset.mem_univ i)
      have hsy_zero : sy = 0 := by
        ext i
        rw [hsy_apply, Pi.zero_apply]
        have hi := hterm_zero i
        rcases mul_eq_zero.mp hi with hsi | hyi2
        · simp [hsi]
        · simp [sq_eq_zero_iff.mp hyi2]
      have hPty : Pᵀ *ᵥ y = y := by
        rw [hP_trans, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
        change y + W *ᵥ sy = y
        rw [hsy_zero, Matrix.mulVec_zero, add_zero]
      have hy_zero : ∀ i, y i = 0 := fun i ↦
        le_antisymm (hPty ▸ hzN i) (hyΔ.1 i)
      have hsum_one : ∑ i : ι, y i = 1 := hyΔ.2
      simp [hy_zero] at hsum_one
    obtain ⟨f, u, v_sep, hN_lt, huv, hK_gt⟩ :=
      geometric_hahn_banach_closed_compact hN_conv hN_closed hK_conv hK_comp hDisj.symm
    let w : ι → ℝ := fun i ↦ f (Pi.single i 1)
    have hf_eq : ∀ x : ι → ℝ, f x = w ⬝ᵥ x := fun x ↦ by
      have hx : x = ∑ i : ι, x i • Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hu_pos : 0 < u := by
      have h0N : (0 : ι → ℝ) ∈ Nset := fun _ ↦ le_rfl
      simpa using hN_lt 0 h0N
    have hv_pos : 0 < v_sep := hu_pos.trans huv
    have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by
      by_contra hlt
      push Not at hlt
      let t : ℝ := (|u| + 1) / (-w i)
      have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hlt)
      have hmem : -(t • Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ)) ∈ Nset := fun j ↦ by
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs
        · linarith
        · simp
      have hlt_u := hN_lt _ hmem
      rw [map_neg, map_smul, smul_eq_mul] at hlt_u
      change -(t * w i) < u at hlt_u
      have hval : -(t * w i) = |u| + 1 := by
        have hne_w : w i ≠ 0 := hlt.ne
        dsimp [t]
        field_simp [hne_w]
      have hle_abs : u ≤ |u| := le_abs_self u
      linarith
    refine ⟨w, hw_nn, fun i ↦ ?_⟩
    have he_mem : Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ) ∈ Δ := by
      refine ⟨fun j ↦ ?_, by simp [Pi.single_apply]⟩
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    have hK_mem : Pᵀ *ᵥ Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ) ∈ Kset :=
      ⟨Pi.single i 1, he_mem, rfl⟩
    have hgt := hK_gt _ hK_mem
    rw [hf_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose] at hgt
    have hdot_single : (P *ᵥ w) ⬝ᵥ Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ) = (P *ᵥ w) i := by
      simp [dotProduct, Pi.single_apply]
    rw [hdot_single] at hgt
    exact hv_pos.trans hgt
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact ⟨isEmptyElim, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩

/-- Unconditional feasibility of the time-discretized unilateral QP for any positive definite
mass matrix `M`, arbitrary (possibly rank-deficient or opposing) constraint Jacobian `G`,
nonnegative diagonal stiffness `K = diagonal k` and damping `B = diagonal b`, nonnegative step
size `h ≥ 0`, and arbitrary right-hand side `r`. -/
theorem unilateralQP_feasible {ι_v ι_c : Type*}
    [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    {M : Matrix ι_v ι_v ℝ} (hM : M.PosDef) (G : Matrix ι_c ι_v ℝ)
    {k b : ι_c → ℝ} (hk : ∀ i, 0 ≤ k i) (hb : ∀ i, 0 ≤ b i)
    {h : ℝ} (hh : 0 ≤ h) (r : ι_c → ℝ) :
    ∃ lam : ι_c → ℝ,
      IsUnilateralQPFeasible (unilateralMatrix M G (Matrix.diagonal k) (Matrix.diagonal b) h) r
        lam := by
  let s : ι_c → ℝ := fun i ↦ h ^ 2 * k i + h * b i
  have hs : ∀ i, 0 ≤ s i := fun i ↦
    add_nonneg (mul_nonneg (sq_nonneg h) (hk i)) (mul_nonneg hh (hb i))
  have hdiag : h ^ 2 • Matrix.diagonal k + h • Matrix.diagonal b = Matrix.diagonal s := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [s]
    · simp [hij]
  have hW : (G * M⁻¹ * Gᵀ).PosSemidef := by
    have hMinv : M⁻¹.PosSemidef := hM.inv.posSemidef
    have h1 := hMinv.mul_mul_conjTranspose_same G
    have hGt : Gᴴ = Gᵀ := by ext i j; rfl
    rwa [hGt] at h1
  have hP : unilateralMatrix M G (Matrix.diagonal k) (Matrix.diagonal b) h =
      1 + Matrix.diagonal s * (G * M⁻¹ * Gᵀ) := by
    rw [unilateralMatrix_def, hdiag]
  obtain ⟨v, hv_nn, hv_pos⟩ := exists_nonneg_pos_one_add_diag_mul_posSemidef hs hW
  rw [← hP] at hv_pos
  let P := unilateralMatrix M G (Matrix.diagonal k) (Matrix.diagonal b) h
  let t : ℝ := Finset.univ.sup' (by
    by_cases hne : (Finset.univ : Finset (Option ι_c)).Nonempty
    · exact hne
    · exact ⟨none, Finset.mem_univ none⟩)
    (fun o : Option ι_c ↦ match o with
      | none => (0 : ℝ)
      | some i => r i / (P *ᵥ v) i)
  have ht_nn : 0 ≤ t := by
    have hmem : (none : Option ι_c) ∈ (Finset.univ : Finset (Option ι_c)) := Finset.mem_univ none
    exact Finset.le_sup' (f := fun o : Option ι_c ↦ match o with
      | none => (0 : ℝ)
      | some i => r i / (P *ᵥ v) i) hmem
  refine ⟨t • v, fun i ↦ ?_, fun i ↦ mul_nonneg ht_nn (hv_nn i)⟩
  have hti : r i / (P *ᵥ v) i ≤ t := by
    have hmem : (some i : Option ι_c) ∈ (Finset.univ : Finset (Option ι_c)) :=
      Finset.mem_univ (some i)
    exact Finset.le_sup' (f := fun o : Option ι_c ↦ match o with
      | none => (0 : ℝ)
      | some j => r j / (P *ᵥ v) j) hmem
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hpos_i : 0 < (P *ᵥ v) i := hv_pos i
  exact (div_le_iff₀ hpos_i).mp hti

/-- The objective function $\lambda \mapsto \frac{1}{2}\lambda^\top\lambda$ of the unilateral QP
is strictly convex on `Set.univ`. -/
theorem strictConvexOn_unilateralQPObj {ι_c : Type*} [Fintype ι_c] [DecidableEq ι_c] :
    StrictConvexOn ℝ Set.univ (Optimization.qpObj (1 : Matrix ι_c ι_c ℝ) 0) :=
  Optimization.strictConvexOn_qpObj_of_posDef Matrix.PosDef.one 0

/-- Existence and uniqueness of the global primal minimizer of the time-discretized unilateral QP
for any positive definite `M`, arbitrary `G`, nonnegative diagonal `K = diagonal k` and
`B = diagonal b`, `h ≥ 0`, and arbitrary right-hand side `r`. -/
theorem unilateralQP_existsUnique_opt {ι_v ι_c : Type*}
    [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]
    {M : Matrix ι_v ι_v ℝ} (hM : M.PosDef) (G : Matrix ι_c ι_v ℝ)
    {k b : ι_c → ℝ} (hk : ∀ i, 0 ≤ k i) (hb : ∀ i, 0 ≤ b i)
    {h : ℝ} (hh : 0 ≤ h) (r : ι_c → ℝ) :
    ∃! lam : ι_c → ℝ,
      Optimization.IsQPPrimalOpt (1 : Matrix ι_c ι_c ℝ) 0
        (unilateralStackedA (unilateralMatrix M G (Matrix.diagonal k) (Matrix.diagonal b) h))
        (unilateralStackedB r) lam := by
  obtain ⟨lam₀, hlam₀⟩ := unilateralQP_feasible hM G hk hb hh r
  exact Optimization.existsUnique_isQPPrimalOpt_of_posDef Matrix.PosDef.one 0 _ _
    ⟨lam₀, (isUnilateralQPFeasible_iff_isQPFeasible _ _ _).mp hlam₀⟩

/-- Non-uniform feasibility witness: on a 1-DOF, 2-constraint system with $M = I_1$,
$G = [1, -3]^\top$, $K = I_2$, $B = 0$, $h = 1$, and $r = (1, 0)^\top$, every uniform ray
$\lambda = t \mathbf{1}$ ($t \ge 0$) violates the first inequality $(P\lambda)_0 = -t \le 0 < 1$,
whereas the non-uniform nonnegative ray $v = (3, 1)^\top$ satisfies $P v = (3, 1)^\top > 0$
and is feasible. -/
theorem exists_uniform_ray_infeasible_unilateralQP :
    ∃ (G : Matrix (Fin 2) (Fin 1) ℝ) (r v : Fin 2 → ℝ),
      let P := unilateralMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) G 1 0 1
      (∀ t : ℝ, 0 ≤ t → ¬ IsUnilateralQPFeasible P r (fun _ ↦ t)) ∧
      (∀ i, 0 ≤ v i) ∧
      (∀ i, 0 < (P *ᵥ v) i) ∧
      IsUnilateralQPFeasible P r v := by
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ match i with
    | ⟨0, _⟩ => (1 : ℝ)
    | ⟨1, _⟩ => (-3 : ℝ)
  let r : Fin 2 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => (1 : ℝ)
    | ⟨1, _⟩ => (0 : ℝ)
  let v : Fin 2 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => (3 : ℝ)
    | ⟨1, _⟩ => (1 : ℝ)
  have hPmul : ∀ x : Fin 2 → ℝ,
      (unilateralMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) G 1 0 1 *ᵥ x) 0 = 2 * x 0 - 3 * x 1 ∧
      (unilateralMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) G 1 0 1 *ᵥ x) 1 = -3 * x 0 + 10 * x 1 := by
    have h1inv : ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) = 1 := by
      rw [Matrix.inv_def, Matrix.det_one, Matrix.adjugate_one, Ring.inverse_one, one_smul]
    intro x
    have hPeq : unilateralMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) G 1 0 1 = 1 + G * Gᵀ := by
      rw [unilateralMatrix_def, h1inv]
      simp
    rw [hPeq, Matrix.add_mulVec, Matrix.one_mulVec]
    constructor
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, G, Matrix.of_apply]
      ring
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, G, Matrix.of_apply]
      ring
  refine ⟨G, r, v, ?_, ?_, ?_, ?_⟩
  · intro t ht hfeas
    have h0 := hfeas.1 0
    have hcalc : (unilateralMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) G 1 0 1 *ᵥ
        (fun _ ↦ t)) 0 = -t := by
      rw [(hPmul (fun _ ↦ t)).1]; ring
    rw [hcalc] at h0
    have hr0 : r 0 = 1 := rfl
    linarith
  · intro i
    fin_cases i <;> norm_num [v]
  · intro i
    fin_cases i
    · change 0 < (unilateralMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) G 1 0 1 *ᵥ v) 0
      rw [(hPmul v).1]; norm_num [v]
    · change 0 < (unilateralMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) G 1 0 1 *ᵥ v) 1
      rw [(hPmul v).2]; norm_num [v]
  · refine ⟨fun i ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [v]⟩
    fin_cases i
    · change r 0 ≤ (unilateralMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) G 1 0 1 *ᵥ v) 0
      rw [(hPmul v).1]; norm_num [r, v]
    · change r 1 ≤ (unilateralMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) G 1 0 1 *ᵥ v) 1
      rw [(hPmul v).2]; norm_num [r, v]

/-- Full-row-rank non-uniform feasibility witness: on a 2-DOF, 2-constraint system with $M = I_2$,
full-row-rank $G = \begin{pmatrix} 1 & 0 \\ -3 & 1 \end{pmatrix}$ ($\det G = 1$ and
$(G M^{-1} G^\top) \succ 0$), $K = I_2$, $B = 0$, $h = 1$, and $r = (1, 0)^\top$, every uniform
ray $\lambda = t \mathbf{1}$ ($t \ge 0$) violates the first inequality $(P \lambda)_0 = -t < 1$,
whereas $v = (3, 1)^\top$ satisfies $P v = (3, 2)^\top > 0$ and is feasible. -/
theorem exists_uniform_ray_infeasible_fullRank_unilateralQP :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (r v : Fin 2 → ℝ),
      Function.Injective Gᵀ.mulVec ∧
      (effectiveCompliance (1 : Matrix (Fin 2) (Fin 2) ℝ) G).PosDef ∧
      let P := unilateralMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) G 1 0 1
      (∀ t : ℝ, 0 ≤ t → ¬ IsUnilateralQPFeasible P r (fun _ ↦ t)) ∧
      (∀ i, 0 ≤ v i) ∧
      (∀ i, 0 < (P *ᵥ v) i) ∧
      IsUnilateralQPFeasible P r v := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => -3
    | 1, 1 => 1
  let r : Fin 2 → ℝ := ![1, 0]
  let v : Fin 2 → ℝ := ![3, 1]
  have hG_inj : Function.Injective Gᵀ.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose,
      Matrix.det_fin_two]
    simp only [G, Matrix.of_apply]
    norm_num
  have hW_pd : (effectiveCompliance (1 : Matrix (Fin 2) (Fin 2) ℝ) G).PosDef :=
    posDef_effectiveCompliance Matrix.PosDef.one hG_inj
  have hPmul : ∀ x : Fin 2 → ℝ,
      (unilateralMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) G 1 0 1 *ᵥ x) 0 = 2 * x 0 - 3 * x 1 ∧
      (unilateralMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) G 1 0 1 *ᵥ x) 1 = -3 * x 0 + 11 * x 1 := by
    have h1inv : ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) = 1 := by
      rw [Matrix.inv_def, Matrix.det_one, Matrix.adjugate_one, Ring.inverse_one, one_smul]
    intro x
    have hPeq : unilateralMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) G 1 0 1 = 1 + G * Gᵀ := by
      rw [unilateralMatrix_def, h1inv]
      simp
    rw [hPeq, Matrix.add_mulVec, Matrix.one_mulVec]
    constructor <;>
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two, G, Matrix.of_apply]
        ring
  refine ⟨G, r, v, hG_inj, hW_pd, ?_, ?_, ?_, ?_⟩
  · intro t ht hfeas
    have h0 := hfeas.1 0
    have hcalc : (unilateralMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) G 1 0 1 *ᵥ
        (fun _ ↦ t)) 0 = -t := by
      rw [(hPmul (fun _ ↦ t)).1]; ring
    rw [hcalc] at h0
    have hr0 : r 0 = 1 := rfl
    linarith
  · intro i
    fin_cases i <;> norm_num [v]
  · intro i
    fin_cases i
    · change 0 < (unilateralMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) G 1 0 1 *ᵥ v) 0
      rw [(hPmul v).1]; norm_num [v]
    · change 0 < (unilateralMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) G 1 0 1 *ᵥ v) 1
      rw [(hPmul v).2]; norm_num [v]
  · refine ⟨fun i ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [v]⟩
    fin_cases i
    · change r 0 ≤ (unilateralMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) G 1 0 1 *ᵥ v) 0
      rw [(hPmul v).1]; norm_num [r, v]
    · change r 1 ≤ (unilateralMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) G 1 0 1 *ᵥ v) 1
      rw [(hPmul v).2]; norm_num [r, v]

end UnconditionalFeasibility

/-! ### Concrete Unilateral Models: 1D Soft-Limit Pendulum and Winkler Elastic Foundation -/

section ConcreteModels

/-- Closed-form scalar solution $\lambda^* = \max(0, r / (1 + (h^2 k + h b) / I_b))$ for a 1D
unilaterally constrained system (such as the pendulum with a soft range-of-motion limit). -/
noncomputable def unilateral1DOpt (I_b k b h r : ℝ) : ℝ :=
  max 0 (r / (1 + (h ^ 2 * k + h * b) / I_b))

lemma unilateral1DOpt_def (I_b k b h r : ℝ) :
    unilateral1DOpt I_b k b h r = max 0 (r / (1 + (h ^ 2 * k + h * b) / I_b)) := rfl

/-- Nonnegativity of the closed-form 1D unilateral optimal force `unilateral1DOpt`. -/
theorem unilateral1DOpt_nonneg (I_b k b h r : ℝ) : 0 ≤ unilateral1DOpt I_b k b h r :=
  le_max_left _ _

@[simp, grind =]
lemma unilateral1DOpt_zero_rhs (I_b k b h : ℝ) : unilateral1DOpt I_b k b h 0 = 0 := by
  simp [unilateral1DOpt_def]

private lemma unilateralMatrix_1D_mulVec (I_b k b h : ℝ) (hI : I_b ≠ 0) (lam : Fin 1 → ℝ) :
    (unilateralMatrix (Matrix.diagonal (fun _ : Fin 1 ↦ I_b)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.diagonal (fun _ : Fin 1 ↦ k)) (Matrix.diagonal (fun _ : Fin 1 ↦ b)) h *ᵥ lam) 0 =
      (1 + (h ^ 2 * k + h * b) / I_b) * lam 0 := by
  have hu : IsUnit (fun _ : Fin 1 ↦ I_b) :=
    Pi.isUnit_iff.mpr fun _ ↦ Ne.isUnit hI
  let u := hu.unit
  have hu_inv : (↑u⁻¹ : Fin 1 → ℝ) = fun _ : Fin 1 ↦ I_b⁻¹ := by
    ext i
    have hi : (u : Fin 1 → ℝ) i * (↑u⁻¹ : Fin 1 → ℝ) i = 1 :=
      congr_fun u.val_inv i
    have hui : (u : Fin 1 → ℝ) i = I_b := rfl
    rw [hui] at hi
    exact mul_left_cancel₀ hI (hi.trans (mul_inv_cancel₀ hI).symm)
  have hinv : (Matrix.diagonal (fun _ : Fin 1 ↦ I_b))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ I_b⁻¹) := by
    rw [Matrix.inv_diagonal]
    have hring : Ring.inverse (fun _ : Fin 1 ↦ I_b) = (↑u⁻¹ : Fin 1 → ℝ) := by
      change Ring.inverse (u : Fin 1 → ℝ) = _
      exact Ring.inverse_unit u
    rw [hring, hu_inv]
  rw [unilateralMatrix_def, hinv, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
    Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, div_eq_mul_inv]
  ring

/-- For a 1D unilaterally constrained system with inertia `I_b > 0`, stiffness `k ≥ 0`,
damping `b ≥ 0`, and step size `h ≥ 0`, `fun _ : Fin 1 ↦ unilateral1DOpt I_b k b h (r 0)` is
a global primal minimizer of the time-discretized unilateral QP. -/
theorem isQPPrimalOpt_unilateral1DOpt {I_b k b h : ℝ} (hI : 0 < I_b) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hh : 0 ≤ h) (r : Fin 1 → ℝ) :
    Optimization.IsQPPrimalOpt (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
      (unilateralStackedA (unilateralMatrix (Matrix.diagonal (fun _ : Fin 1 ↦ I_b))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.diagonal (fun _ : Fin 1 ↦ k))
        (Matrix.diagonal (fun _ : Fin 1 ↦ b)) h))
      (unilateralStackedB r)
      (fun _ : Fin 1 ↦ unilateral1DOpt I_b k b h (r 0)) := by
  set α : ℝ := 1 + (h ^ 2 * k + h * b) / I_b
  have hα_pos : 0 < α := by
    have hnum : 0 ≤ h ^ 2 * k + h * b := by positivity
    have hdiv : 0 ≤ (h ^ 2 * k + h * b) / I_b := div_nonneg hnum hI.le
    linarith
  let P := unilateralMatrix (Matrix.diagonal (fun _ : Fin 1 ↦ I_b))
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.diagonal (fun _ : Fin 1 ↦ k))
    (Matrix.diagonal (fun _ : Fin 1 ↦ b)) h
  have hP_mul : ∀ lam : Fin 1 → ℝ, (P *ᵥ lam) 0 = α * lam 0 :=
    fun lam ↦ unilateralMatrix_1D_mulVec I_b k b h hI.ne' lam
  rw [Optimization.isQPPrimalOpt_iff]
  refine ⟨(isUnilateralQPFeasible_iff_isQPFeasible P r _).mp ?_, fun q hq ↦ ?_⟩
  · refine ⟨fun i ↦ ?_, fun _ ↦ unilateral1DOpt_nonneg I_b k b h (r 0)⟩
    fin_cases i
    change r 0 ≤ (P *ᵥ (fun _ : Fin 1 ↦ unilateral1DOpt I_b k b h (r 0))) 0
    rw [hP_mul, unilateral1DOpt_def]
    have hge : r 0 / α ≤ max 0 (r 0 / α) := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hge hα_pos.le
    rwa [mul_div_cancel₀ _ hα_pos.ne'] at hmul
  · have hqf := (isUnilateralQPFeasible_iff_isQPFeasible P r q).mpr hq
    have hq0 : 0 ≤ q 0 := hqf.2 0
    have hqα : r 0 ≤ α * q 0 := by simpa [hP_mul] using hqf.1 0
    have hqdiv : r 0 / α ≤ q 0 := (div_le_iff₀' hα_pos).mpr hqα
    have hopt_le : unilateral1DOpt I_b k b h (r 0) ≤ q 0 := max_le hq0 hqdiv
    have hopt_nn : 0 ≤ unilateral1DOpt I_b k b h (r 0) := unilateral1DOpt_nonneg I_b k b h (r 0)
    rw [Optimization.qpObj_zero_grad, Optimization.qpObj_zero_grad,
      Matrix.one_mulVec, Matrix.one_mulVec]
    simp only [dotProduct, Fin.sum_univ_one]
    nlinarith

/-- Uniqueness characterization of the 1D time-discretized unilateral QP minimizer: `lam` is
optimal if and only if `lam = fun _ ↦ unilateral1DOpt I_b k b h (r 0)`. -/
theorem unilateral1D_existsUnique_opt {I_b k b h : ℝ} (hI : 0 < I_b) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hh : 0 ≤ h) (r : Fin 1 → ℝ) (lam : Fin 1 → ℝ) :
    Optimization.IsQPPrimalOpt (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
      (unilateralStackedA (unilateralMatrix (Matrix.diagonal (fun _ : Fin 1 ↦ I_b))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.diagonal (fun _ : Fin 1 ↦ k))
        (Matrix.diagonal (fun _ : Fin 1 ↦ b)) h))
      (unilateralStackedB r) lam ↔
      lam = fun _ : Fin 1 ↦ unilateral1DOpt I_b k b h (r 0) := by
  have hopt := isQPPrimalOpt_unilateral1DOpt hI hk hb hh r
  exact ⟨fun hlam ↦ Optimization.eq_of_isQPPrimalOpt_of_posDef Matrix.PosDef.one hlam hopt,
    fun hlam ↦ hlam ▸ hopt⟩

/-- Verification of the stiff pendulum range-of-motion limit benchmark ($I_b = 1$, $k = 10^{12}$,
$b = 0$): for every step size $h > 0$ and right-hand side $r$, the closed-form solution
`fun _ ↦ unilateral1DOpt 1 (10 ^ 12) 0 h (r 0)` is the unique global minimizer. -/
theorem isQPPrimalOpt_unilateral1DPendulum_stiff {h : ℝ} (hh : 0 < h) (r : Fin 1 → ℝ) :
    Optimization.IsQPPrimalOpt (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
      (unilateralStackedA (unilateralMatrix (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.diagonal (fun _ : Fin 1 ↦ (10 : ℝ) ^ 12))
        (Matrix.diagonal (fun _ : Fin 1 ↦ (0 : ℝ))) h))
      (unilateralStackedB r)
      (fun _ : Fin 1 ↦ unilateral1DOpt 1 ((10 : ℝ) ^ 12) 0 h (r 0)) :=
  isQPPrimalOpt_unilateral1DOpt one_pos (by positivity) le_rfl hh.le r

/-- Per-element stiffness $K_{\mathrm{elem}} = E (A / N) / d$ of a uniform Winkler elastic
foundation with Young's modulus $E$, total contact area $A$, foundation depth $d$, and $N$
identical elements. -/
noncomputable def winklerElementStiffness (E A d : ℝ) (N : ℕ) : ℝ := E * (A / N) / d

lemma winklerElementStiffness_def (E A d : ℝ) (N : ℕ) :
    winklerElementStiffness E A d N = E * (A / N) / d := rfl

@[simp, grind =]
lemma winklerElementStiffness_one (E A d : ℝ) :
    winklerElementStiffness E A d 1 = E * A / d := by
  simp [winklerElementStiffness_def]

/-- Increasing the number of positive elastic foundation elements strictly decreases per-element
stiffness when $E > 0$, $A > 0$, and $d > 0$. -/
theorem winklerElementStiffness_strictAnti {E A d : ℝ} (hE : 0 < E) (hA : 0 < A) (hd : 0 < d)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hlt : N₁ < N₂) :
    winklerElementStiffness E A d N₂ < winklerElementStiffness E A d N₁ := by
  rw [winklerElementStiffness_def, winklerElementStiffness_def]
  have h1 : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hlt' : (N₁ : ℝ) < N₂ := Nat.cast_lt.mpr hlt
  have hdiv : A / (N₂ : ℝ) < A / (N₁ : ℝ) := div_lt_div_of_pos_left hA h1 hlt'
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hdiv hE) hd

/-- Concrete Winkler foundation refinement comparison: refining from 100 to 900 elements strictly
decreases per-element stiffness for any $E > 0$, $A > 0$, $d > 0$. -/
theorem winklerElementStiffness_900_lt_100 {E A d : ℝ} (hE : 0 < E) (hA : 0 < A) (hd : 0 < d) :
    winklerElementStiffness E A d 900 < winklerElementStiffness E A d 100 :=
  winklerElementStiffness_strictAnti hE hA hd (by norm_num) (by norm_num)

/-- Total stiffness conservation for a uniform Winkler elastic foundation: summing the stiffness of
all $N \ne 0$ identical elements recovers the bulk foundation stiffness $E A / d$. -/
theorem winklerElementStiffness_total (E A d : ℝ) {N : ℕ} (hN : N ≠ 0) :
    (N : ℝ) * winklerElementStiffness E A d N = E * A / d := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [winklerElementStiffness_def]
  field_simp [hN']

end ConcreteModels

end Papers.arxiv_1905_10828

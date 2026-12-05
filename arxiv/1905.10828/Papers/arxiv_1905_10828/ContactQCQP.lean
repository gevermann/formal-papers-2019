module

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Optimization.Complementarity.PositivelyBounded
import Mathlib.Algebra.Order.Star.Real

/-!
# Compliant Contact QCQP, Bilateral Elimination, and Unconditional Solvability

This module formalizes the 3D compliant contact and Coulomb-friction QCQP with bilateral
constraint elimination, exact algebraic reduction, strict convexity, unconditional
feasibility, unique global solvability, Hertzian contact stiffness scaling, block-sparsity
bounds, and a concrete non-degenerate 3D witness.

## Main declarations

- **Block index & projections**: `Papers.arxiv_1905_10828.CombinedVar`, `projN`, `projR`, `projS`,
  `projU`, `mkCombinedVar`, with `_def` and `@[simp, grind =]` APIs.
- **Bilateral elimination & Schur/Woodbury**: `bilateralElimD`, `bilateralElimC`,
  `bilateralElimLambda`, `bilateralElimVecC`, `isUnit_det_bilateralElimC`,
  `posDef_add_bilateral_stiffness`, `bilateralElimLambda_eq_inv`, `posDef_bilateralElimLambda`,
  `bilateralElim_lifted_iff`.
- **Reduced 3D QCQP & algebraic reduction**: `combinedJacobian`, `selectR`, `selectS`, `elimE`,
  `elimF`, `elimDExact`, `elimEExact`, `elimDPaper`, `elimEPaper`, `combinedDiagWeight`,
  `combinedHessian`, `combinedGrad`, `combinedConstraintMatrix`, `combinedConstraintRhs`,
  `combined_lifted_reduction`, `exists_bilateral_d_discrepancy_fin1`.
- **Convexity, feasibility & unique minimizer**: `posDef_combinedDiagWeight`,
  `posDef_combinedHessian`, `strictConvexOn_combinedQCQPObj`, `IsFrictionConeFeasible`,
  `combinedQCQPFeasibleSet`, `isClosed_combinedQCQPFeasibleSet`,
  `convex_combinedQCQPFeasibleSet`, `isFrictionConeFeasible_2d_iff`,
  `friction_zero_of_mu_zero`, `combinedQCQP_feasible`, `existsUnique_combinedQCQPOpt`,
  `exists_uniform_ray_infeasible_combinedQCQP`.
- **Section 6.4–6.5 models & witness**: `hertzianForce`, `hertzianForce_eq_stiffness_mul_rpow`,
  `hertzian_steel_benchmark`, `card_nonzero_block3_le`, `card_nonzero_block3_stack_le`,
  `exists_combinedQCQP_witness`.

## Source correspondence

Corresponds to Evan M. Drumwright, *An Unconditionally Stable First-Order Constraint Solver
for Multibody Systems* (`arXiv:1905.10828v1`, 2019-05-26, `wafr.tex`), Section 6 and Appendix A:
- Bilateral elimination & effective inverse inertia (lines 1055–1056, 1071, 1131–1146,
  1254–1257): `bilateralElimD`–`bilateralElim_lifted_iff`.
- Reduced 3D QCQP, objective, gradient, Hessian & elimination (lines 1052–1072, 1216–1264):
  `combinedJacobian`–`combined_lifted_reduction`.
- Strict convexity, friction cone, 2D/frictionless cases & unique minimizer (lines 823–856,
  1235–1240, 1266–1268): `posDef_combinedDiagWeight`–`exists_uniform_ray_infeasible_combinedQCQP`.
- Hertzian contact (lines 865, 869, 873), sphere-stack sparsity (Section 6.5) & 3D witness:
  `hertzianForce`–`exists_combinedQCQP_witness`.

## Formalization Notes

1. In Appendix A (lines 1196–1197 and 1262–1263 of `wafr.tex`), the expressions stated for `d`
   and `e` omit `G_bᵀ *ᵥ (C⁻¹ *ᵥ c)` inside `(G_r * M⁻¹) *ᵥ (G_bᵀ *ᵥ (C⁻¹ *ᵥ c) + f)` (and for
   `G_s`), whereas lines 1157–1162 and `q` (lines 1250–1251) retain it; lines 1168–1181 and
   1187–1190 also group `(G_bᵀ C⁻¹ D + I)` outside `G_bᵀ C⁻¹ c + f`, and lines 1133 and 1140
   print `-\hat{M}_u \dot{G}_u v_0` before line 1255 restores `-\hat{M}_b \dot{G}_b v_0`. Here
   `elimDExact` and `elimEExact` retain `G_bᵀ *ᵥ (C⁻¹ *ᵥ c) + f`, `elimDPaper` and `elimEPaper`
   record the printed formulas, and `exists_bilateral_d_discrepancy_fin1` proves `elimDExact ≠
   elimDPaper`, shifting both the objective and gradient at `0`.
2. In Appendix A (line 1268 of `wafr.tex`), the remark states that `λ_u1 = λ_n1 = ∞, λ_r1 = λ_s1
   = 0` gives an initial feasible point. As `exists_uniform_ray_infeasible_combinedQCQP` shows for
   full-row-rank opposing contact normals, uniform scaling along `λ_n1 = λ_u1 = t · 1` can be
   infeasible for every `t ≥ 0`; feasibility instead holds along a non-uniform nonnegative ray
   with `(I + diag(s) G_un Λ G_unᵀ) w > 0` (`combinedQCQP_feasible`).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_1905_10828

/-! ### Block Index and Projections for Combined 3D Contact Variables -/

section CombinedVarSection
/-- Block index type for `λ* = (λ_n, λ_r, λ_s, λ_u)`. -/
abbrev CombinedVar (ι_c ι_u : Type*) := (ι_c ⊕ ι_c) ⊕ (ι_c ⊕ ι_u)

variable {ι_c ι_u : Type*}

/-- Projection onto the normal contact force block `λ_n`. -/
def projN (x : CombinedVar ι_c ι_u → ℝ) (i : ι_c) : ℝ := x (Sum.inl (Sum.inl i))
lemma projN_def (x : CombinedVar ι_c ι_u → ℝ) : projN x = fun i ↦ x (Sum.inl (Sum.inl i)) := rfl
@[simp, grind =] lemma projN_apply (x : CombinedVar ι_c ι_u → ℝ) (i : ι_c) :
    projN x i = x (Sum.inl (Sum.inl i)) := rfl
/-- Projection onto the first tangential contact force block `λ_r`. -/
def projR (x : CombinedVar ι_c ι_u → ℝ) (i : ι_c) : ℝ := x (Sum.inl (Sum.inr i))
lemma projR_def (x : CombinedVar ι_c ι_u → ℝ) : projR x = fun i ↦ x (Sum.inl (Sum.inr i)) := rfl
@[simp, grind =] lemma projR_apply (x : CombinedVar ι_c ι_u → ℝ) (i : ι_c) :
    projR x i = x (Sum.inl (Sum.inr i)) := rfl
/-- Projection onto the second tangential contact force block `λ_s`. -/
def projS (x : CombinedVar ι_c ι_u → ℝ) (i : ι_c) : ℝ := x (Sum.inr (Sum.inl i))
lemma projS_def (x : CombinedVar ι_c ι_u → ℝ) : projS x = fun i ↦ x (Sum.inr (Sum.inl i)) := rfl
@[simp, grind =] lemma projS_apply (x : CombinedVar ι_c ι_u → ℝ) (i : ι_c) :
    projS x i = x (Sum.inr (Sum.inl i)) := rfl
/-- Projection onto the generic unilateral force block `λ_u`. -/
def projU (x : CombinedVar ι_c ι_u → ℝ) (i : ι_u) : ℝ := x (Sum.inr (Sum.inr i))
lemma projU_def (x : CombinedVar ι_c ι_u → ℝ) : projU x = fun i ↦ x (Sum.inr (Sum.inr i)) := rfl
@[simp, grind =] lemma projU_apply (x : CombinedVar ι_c ι_u → ℝ) (i : ι_u) :
    projU x i = x (Sum.inr (Sum.inr i)) := rfl

/-- Constructor assembling `(λ_n, λ_r, λ_s, λ_u)` into a `CombinedVar ι_c ι_u → ℝ` vector. -/
def mkCombinedVar (lamN lamR lamS : ι_c → ℝ) (lamU : ι_u → ℝ) : CombinedVar ι_c ι_u → ℝ
  | Sum.inl (Sum.inl i) => lamN i | Sum.inl (Sum.inr i) => lamR i
  | Sum.inr (Sum.inl i) => lamS i | Sum.inr (Sum.inr i) => lamU i
lemma mkCombinedVar_def (lamN lamR lamS : ι_c → ℝ) (lamU : ι_u → ℝ) :
    mkCombinedVar lamN lamR lamS lamU = fun
      | Sum.inl (Sum.inl i) => lamN i | Sum.inl (Sum.inr i) => lamR i
      | Sum.inr (Sum.inl i) => lamS i | Sum.inr (Sum.inr i) => lamU i := rfl
@[simp, grind =] lemma mkCombinedVar_inl_inl (lamN lamR lamS : ι_c → ℝ) (lamU : ι_u → ℝ)
    (i : ι_c) : mkCombinedVar lamN lamR lamS lamU (Sum.inl (Sum.inl i)) = lamN i := rfl
@[simp, grind =] lemma mkCombinedVar_inl_inr (lamN lamR lamS : ι_c → ℝ) (lamU : ι_u → ℝ)
    (i : ι_c) : mkCombinedVar lamN lamR lamS lamU (Sum.inl (Sum.inr i)) = lamR i := rfl
@[simp, grind =] lemma mkCombinedVar_inr_inl (lamN lamR lamS : ι_c → ℝ) (lamU : ι_u → ℝ)
    (i : ι_c) : mkCombinedVar lamN lamR lamS lamU (Sum.inr (Sum.inl i)) = lamS i := rfl
@[simp, grind =] lemma mkCombinedVar_inr_inr (lamN lamR lamS : ι_c → ℝ) (lamU : ι_u → ℝ)
    (i : ι_u) : mkCombinedVar lamN lamR lamS lamU (Sum.inr (Sum.inr i)) = lamU i := rfl
@[simp, grind =] lemma projN_mkCombinedVar (lamN lamR lamS : ι_c → ℝ) (lamU : ι_u → ℝ) :
    projN (mkCombinedVar lamN lamR lamS lamU) = lamN := rfl
@[simp, grind =] lemma projR_mkCombinedVar (lamN lamR lamS : ι_c → ℝ) (lamU : ι_u → ℝ) :
    projR (mkCombinedVar lamN lamR lamS lamU) = lamR := rfl
@[simp, grind =] lemma projS_mkCombinedVar (lamN lamR lamS : ι_c → ℝ) (lamU : ι_u → ℝ) :
    projS (mkCombinedVar lamN lamR lamS lamU) = lamS := rfl
@[simp, grind =] lemma projU_mkCombinedVar (lamN lamR lamS : ι_c → ℝ) (lamU : ι_u → ℝ) :
    projU (mkCombinedVar lamN lamR lamS lamU) = lamU := rfl
@[simp, grind =] lemma mkCombinedVar_proj (x : CombinedVar ι_c ι_u → ℝ) :
    mkCombinedVar (projN x) (projR x) (projS x) (projU x) = x := by
  ext k; rcases k with (i | i) | (i | i) <;> rfl
@[simp, grind =] lemma projN_zero : projN (0 : CombinedVar ι_c ι_u → ℝ) = 0 := rfl
@[simp, grind =] lemma projR_zero : projR (0 : CombinedVar ι_c ι_u → ℝ) = 0 := rfl
@[simp, grind =] lemma projS_zero : projS (0 : CombinedVar ι_c ι_u → ℝ) = 0 := rfl
@[simp, grind =] lemma projU_zero : projU (0 : CombinedVar ι_c ι_u → ℝ) = 0 := rfl
@[simp, grind =] lemma projN_add (x y : CombinedVar ι_c ι_u → ℝ) :
    projN (x + y) = projN x + projN y := rfl
@[simp, grind =] lemma projR_add (x y : CombinedVar ι_c ι_u → ℝ) :
    projR (x + y) = projR x + projR y := rfl
@[simp, grind =] lemma projS_add (x y : CombinedVar ι_c ι_u → ℝ) :
    projS (x + y) = projS x + projS y := rfl
@[simp, grind =] lemma projU_add (x y : CombinedVar ι_c ι_u → ℝ) :
    projU (x + y) = projU x + projU y := rfl
@[simp, grind =] lemma projN_smul (a : ℝ) (x : CombinedVar ι_c ι_u → ℝ) :
    projN (a • x) = a • projN x := rfl
@[simp, grind =] lemma projR_smul (a : ℝ) (x : CombinedVar ι_c ι_u → ℝ) :
    projR (a • x) = a • projR x := rfl
@[simp, grind =] lemma projS_smul (a : ℝ) (x : CombinedVar ι_c ι_u → ℝ) :
    projS (a • x) = a • projS x := rfl
@[simp, grind =] lemma projU_smul (a : ℝ) (x : CombinedVar ι_c ι_u → ℝ) :
    projU (a • x) = a • projU x := rfl
/-- Decomposition of a dot product on `CombinedVar ι_c ι_u` into the four force blocks. -/
theorem dotProduct_combinedVar [Fintype ι_c] [Fintype ι_u] (x y : CombinedVar ι_c ι_u → ℝ) :
    x ⬝ᵥ y = projN x ⬝ᵥ projN y + projR x ⬝ᵥ projR y + projS x ⬝ᵥ projS y + projU x ⬝ᵥ projU y := by
  simp only [dotProduct, Fintype.sum_sum_type, projN_apply, projR_apply, projS_apply, projU_apply]
  ring
end CombinedVarSection

/-! ### Bilateral Constraint Elimination and Woodbury / Schur-Complement Theory -/

section BilateralEliminationDefs
variable {ι_v ι_b : Type*} [Fintype ι_v] [Fintype ι_b] [DecidableEq ι_v]

/-- Bilateral elimination coupling matrix `D = -((h^2 • K_b + h • B_b) * G_b * M⁻¹)`. -/
noncomputable def bilateralElimD (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) (h : ℝ) : Matrix ι_b ι_v ℝ :=
  -((h ^ 2 • K_b + h • B_b) * G_b * M⁻¹)
lemma bilateralElimD_def (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) (h : ℝ) :
    bilateralElimD M G_b K_b B_b h = -((h ^ 2 • K_b + h • B_b) * G_b * M⁻¹) := rfl
@[simp, grind =] lemma bilateralElimD_zero_step (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) : bilateralElimD M G_b K_b B_b 0 = 0 := by
  simp [bilateralElimD_def]

variable [DecidableEq ι_b]

/-- Bilateral elimination capacitance matrix `C = 1 - D * G_bᵀ`. -/
noncomputable def bilateralElimC (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) (h : ℝ) : Matrix ι_b ι_b ℝ :=
  1 - bilateralElimD M G_b K_b B_b h * G_bᵀ
lemma bilateralElimC_def (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) (h : ℝ) :
    bilateralElimC M G_b K_b B_b h = 1 - bilateralElimD M G_b K_b B_b h * G_bᵀ := rfl
/-- Expanded form `C = 1 + (h^2 • K_b + h • B_b) * (G_b * M⁻¹ * G_bᵀ)`. -/
theorem bilateralElimC_eq_one_add (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) (h : ℝ) :
    bilateralElimC M G_b K_b B_b h = 1 + (h ^ 2 • K_b + h • B_b) * (G_b * M⁻¹ * G_bᵀ) := by
  rw [bilateralElimC_def, bilateralElimD_def, Matrix.neg_mul, sub_neg_eq_add]
  simp only [Matrix.mul_assoc]
@[simp, grind =] lemma bilateralElimC_zero_step (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) : bilateralElimC M G_b K_b B_b 0 = 1 := by
  simp [bilateralElimC_def]

/-- Effective inverse inertia matrix `Λ = M⁻¹ * (G_bᵀ * C⁻¹ * D + 1)`. -/
noncomputable def bilateralElimLambda (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) (h : ℝ) : Matrix ι_v ι_v ℝ :=
  M⁻¹ * (G_bᵀ * (bilateralElimC M G_b K_b B_b h)⁻¹ * bilateralElimD M G_b K_b B_b h + 1)
lemma bilateralElimLambda_def (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) (h : ℝ) : bilateralElimLambda M G_b K_b B_b h =
      M⁻¹ * (G_bᵀ * (bilateralElimC M G_b K_b B_b h)⁻¹ * bilateralElimD M G_b K_b B_b h + 1) := rfl
@[simp, grind =] lemma bilateralElimLambda_zero_step (M : Matrix ι_v ι_v ℝ)
    (G_b : Matrix ι_b ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) :
    bilateralElimLambda M G_b K_b B_b 0 = M⁻¹ := by simp [bilateralElimLambda_def]

/-- Constant RHS `c` in `C *ᵥ λ_b = c + D *ᵥ ((G*)ᵀ *ᵥ λ*)`. -/
noncomputable def bilateralElimVecC (M : Matrix ι_v ι_v ℝ) (G_b Gdot_b : Matrix ι_b ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 : ι_b → ℝ) (h : ℝ) : ι_b → ℝ :=
  -((G_b * M⁻¹ * G_bᵀ)⁻¹ *ᵥ (Gdot_b *ᵥ v₀)) - K_b *ᵥ φ_b0 -
    (h • K_b + B_b) *ᵥ (φDot_b0 + h • ((G_b * M⁻¹) *ᵥ f + Gdot_b *ᵥ v₀))
lemma bilateralElimVecC_def (M : Matrix ι_v ι_v ℝ) (G_b Gdot_b : Matrix ι_b ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 : ι_b → ℝ) (h : ℝ) :
    bilateralElimVecC M G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h =
      -((G_b * M⁻¹ * G_bᵀ)⁻¹ *ᵥ (Gdot_b *ᵥ v₀)) - K_b *ᵥ φ_b0 -
        (h • K_b + B_b) *ᵥ (φDot_b0 + h • ((G_b * M⁻¹) *ᵥ f + Gdot_b *ᵥ v₀)) := rfl
@[simp, grind =] lemma bilateralElimVecC_zero_step (M : Matrix ι_v ι_v ℝ)
    (G_b Gdot_b : Matrix ι_b ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) (f v₀ : ι_v → ℝ)
    (φ_b0 φDot_b0 : ι_b → ℝ) : bilateralElimVecC M G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 0 =
      -((G_b * M⁻¹ * G_bᵀ)⁻¹ *ᵥ (Gdot_b *ᵥ v₀)) - K_b *ᵥ φ_b0 - B_b *ᵥ φDot_b0 := by
  simp [bilateralElimVecC_def]
end BilateralEliminationDefs

section BilateralEliminationTheorems
private lemma posSemidef_diagonal_of_nonneg {ι : Type*} [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]; exact hd

private lemma combined_diag_stiffness {ι : Type*} [DecidableEq ι] {k b : ι → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hb : ∀ i, 0 ≤ b i) {h : ℝ} (hh : 0 ≤ h) :
    h ^ 2 • Matrix.diagonal k + h • Matrix.diagonal b = Matrix.diagonal (fun i ↦
      h ^ 2 * k i + h * b i) ∧ ∀ i, 0 ≤ h ^ 2 * k i + h * b i := by
  refine ⟨?_, fun i ↦ by positivity [hk i, hb i]⟩
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma posSemidef_conj_of_posSemidef {m n : Type*} [Fintype m] [Finite n]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (G : Matrix m n ℝ) : (Gᵀ * A * G).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same G

private lemma posSemidef_mul_posDef_transpose {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (G : Matrix m n ℝ) : (G * A * Gᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.posSemidef.mul_mul_conjTranspose_same G

/-- Adding the implicit bilateral stiffness term `G_bᵀ * (h^2 • K_b + h • B_b) * G_b`
to a positive definite inertia matrix `M` preserves positive definiteness for nonnegative
diagonal stiffness/damping `K_b, B_b` and step size `h ≥ 0`. -/
theorem posDef_add_bilateral_stiffness {ι_v ι_b : Type*} [Finite ι_v] [Fintype ι_b]
    [DecidableEq ι_b] {M : Matrix ι_v ι_v ℝ} (hM : M.PosDef) (G_b : Matrix ι_b ι_v ℝ)
    {k_b b_b : ι_b → ℝ} (hk : ∀ i, 0 ≤ k_b i) (hb : ∀ i, 0 ≤ b_b i) {h : ℝ} (hh : 0 ≤ h) :
    (M + G_bᵀ * (h ^ 2 • Matrix.diagonal k_b + h • Matrix.diagonal b_b) * G_b).PosDef := by
  obtain ⟨hdiag, hnn⟩ := combined_diag_stiffness hk hb hh
  rw [hdiag]
  exact hM.add_posSemidef (posSemidef_conj_of_posSemidef (posSemidef_diagonal_of_nonneg hnn) G_b)

variable {ι_v ι_b : Type*} [Fintype ι_v] [Fintype ι_b] [DecidableEq ι_v] [DecidableEq ι_b]

/-- The bilateral capacitance matrix `C = 1 - D * G_bᵀ` has unit determinant for every positive
definite `M`, arbitrary `G_b`, nonnegative diagonal `K_b, B_b`, and `h ≥ 0`. -/
theorem isUnit_det_bilateralElimC {M : Matrix ι_v ι_v ℝ} (hM : M.PosDef) (G_b : Matrix ι_b ι_v ℝ)
    {k_b b_b : ι_b → ℝ} (hk : ∀ i, 0 ≤ k_b i) (hb : ∀ i, 0 ≤ b_b i) {h : ℝ} (hh : 0 ≤ h) :
    IsUnit (bilateralElimC M G_b (Matrix.diagonal k_b) (Matrix.diagonal b_b) h).det := by
  set S : Matrix ι_b ι_b ℝ := h ^ 2 • Matrix.diagonal k_b + h • Matrix.diagonal b_b
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hM_add_det : IsUnit (M + G_bᵀ * S * G_b).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_add_bilateral_stiffness hM G_b hk hb hh).isUnit
  have hdet_eq : (M + G_bᵀ * S * G_b).det =
      M.det * (bilateralElimC M G_b (Matrix.diagonal k_b) (Matrix.diagonal b_b) h).det := by
    rw [bilateralElimC_eq_one_add]
    have hwa := Matrix.det_add_mul (A := M) (U := G_bᵀ) (V := S * G_b) hM_det
    rw [Matrix.mul_assoc] at hwa; simpa only [S, Matrix.mul_assoc] using hwa
  rw [hdet_eq, IsUnit.mul_iff] at hM_add_det; exact hM_add_det.2

/-- Woodbury / Schur-complement inverse identity:
`bilateralElimLambda M G_b K_b B_b h = (M + G_bᵀ * (h^2 • K_b + h • B_b) * G_b)⁻¹`, valid even
when `K_b`, `B_b`, or `G_b` are singular. -/
theorem bilateralElimLambda_eq_inv {M : Matrix ι_v ι_v ℝ} (hM : M.PosDef)
    (G_b : Matrix ι_b ι_v ℝ) {k_b b_b : ι_b → ℝ} (hk : ∀ i, 0 ≤ k_b i)
    (hb : ∀ i, 0 ≤ b_b i) {h : ℝ} (hh : 0 ≤ h) :
    bilateralElimLambda M G_b (Matrix.diagonal k_b) (Matrix.diagonal b_b) h =
      (M + G_bᵀ * (h ^ 2 • Matrix.diagonal k_b + h • Matrix.diagonal b_b) * G_b)⁻¹ := by
  set S : Matrix ι_b ι_b ℝ := h ^ 2 • Matrix.diagonal k_b + h • Matrix.diagonal b_b
  set C : Matrix ι_b ι_b ℝ := bilateralElimC M G_b (Matrix.diagonal k_b) (Matrix.diagonal b_b) h
  set D : Matrix ι_b ι_v ℝ := bilateralElimD M G_b (Matrix.diagonal k_b) (Matrix.diagonal b_b) h
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hC_det : IsUnit C.det := isUnit_det_bilateralElimC hM G_b hk hb hh
  have hM_add_det : IsUnit (M + G_bᵀ * S * G_b).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_add_bilateral_stiffness hM G_b hk hb hh).isUnit
  have hDM : D * M = -(S * G_b) := by
    change -(S * G_b * M⁻¹) * M = -(S * G_b)
    rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM_det, Matrix.mul_one]
  have hD_eq : D * G_bᵀ = 1 - C := by simp only [C, bilateralElimC_def]; abel
  have hstep1 : (G_bᵀ * C⁻¹ * D + 1) * (M + G_bᵀ * S * G_b) = M := by
    calc (G_bᵀ * C⁻¹ * D + 1) * (M + G_bᵀ * S * G_b)
        = G_bᵀ * C⁻¹ * (D * M) + G_bᵀ * C⁻¹ * (D * G_bᵀ) * (S * G_b) + M + G_bᵀ * (S * G_b) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]; abel
      _ = G_bᵀ * C⁻¹ * (-(S * G_b)) + G_bᵀ * C⁻¹ * (1 - C) * (S * G_b) +
            M + G_bᵀ * (S * G_b) := by rw [hDM, hD_eq]
      _ = G_bᵀ * (C⁻¹ * (1 - C - 1)) * (S * G_b) + M + G_bᵀ * (S * G_b) := by
          simp only [Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel
      _ = -(G_bᵀ * (C⁻¹ * C) * (S * G_b)) + M + G_bᵀ * (S * G_b) := by
          have h1c : (1 : Matrix ι_b ι_b ℝ) - C - 1 = -C := by abel
          rw [h1c, Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul]
      _ = M := by rw [Matrix.nonsing_inv_mul C hC_det, Matrix.mul_one]; abel
  have hprod : bilateralElimLambda M G_b (Matrix.diagonal k_b) (Matrix.diagonal b_b) h *
      (M + G_bᵀ * S * G_b) = 1 := by
    calc bilateralElimLambda M G_b (Matrix.diagonal k_b) (Matrix.diagonal b_b) h *
            (M + G_bᵀ * S * G_b)
        = M⁻¹ * ((G_bᵀ * C⁻¹ * D + 1) * (M + G_bᵀ * S * G_b)) := by
          rw [bilateralElimLambda_def, Matrix.mul_assoc]
      _ = M⁻¹ * M := by rw [hstep1]
      _ = 1 := Matrix.nonsing_inv_mul M hM_det
  calc bilateralElimLambda M G_b (Matrix.diagonal k_b) (Matrix.diagonal b_b) h
      = bilateralElimLambda M G_b (Matrix.diagonal k_b) (Matrix.diagonal b_b) h *
          ((M + G_bᵀ * S * G_b) * (M + G_bᵀ * S * G_b)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hM_add_det, Matrix.mul_one]
    _ = (bilateralElimLambda M G_b (Matrix.diagonal k_b) (Matrix.diagonal b_b) h *
          (M + G_bᵀ * S * G_b)) * (M + G_bᵀ * S * G_b)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (M + G_bᵀ * S * G_b)⁻¹ := by rw [hprod, Matrix.one_mul]

/-- The effective inverse inertia matrix `Λ = bilateralElimLambda M G_b K_b B_b h` is
positive definite for every `M.PosDef`, `G_b`, nonnegative diagonal `K_b, B_b`, and `h ≥ 0`. -/
theorem posDef_bilateralElimLambda {M : Matrix ι_v ι_v ℝ} (hM : M.PosDef)
    (G_b : Matrix ι_b ι_v ℝ) {k_b b_b : ι_b → ℝ} (hk : ∀ i, 0 ≤ k_b i)
    (hb : ∀ i, 0 ≤ b_b i) {h : ℝ} (hh : 0 ≤ h) :
    (bilateralElimLambda M G_b (Matrix.diagonal k_b) (Matrix.diagonal b_b) h).PosDef := by
  rw [bilateralElimLambda_eq_inv hM G_b hk hb hh]
  exact (posDef_add_bilateral_stiffness hM G_b hk hb hh).inv
end BilateralEliminationTheorems

/-! ### Reduced 3D Combined QCQP Matrices, Objective, and Algebraic Elimination -/

section ReducedQCQPBasic
variable {ι_v ι_u ι_c : Type*}

/-- Stacked Jacobian matrix `G* = [G_n; G_r; G_s; G_u]` indexed by `CombinedVar ι_c ι_u`. -/
def combinedJacobian (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ) :
    Matrix (CombinedVar ι_c ι_u) ι_v ℝ := Matrix.of fun k j ↦ match k with
  | Sum.inl (Sum.inl i) => G_n i j | Sum.inl (Sum.inr i) => G_r i j
  | Sum.inr (Sum.inl i) => G_s i j | Sum.inr (Sum.inr i) => G_u i j
lemma combinedJacobian_def (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ) :
    combinedJacobian G_n G_r G_s G_u = Matrix.of fun k j ↦ match k with
      | Sum.inl (Sum.inl i) => G_n i j | Sum.inl (Sum.inr i) => G_r i j
      | Sum.inr (Sum.inl i) => G_s i j | Sum.inr (Sum.inr i) => G_u i j := rfl
@[simp, grind =] lemma combinedJacobian_inl_inl (G_n G_r G_s : Matrix ι_c ι_v ℝ)
    (G_u : Matrix ι_u ι_v ℝ) (i : ι_c) (j : ι_v) :
    combinedJacobian G_n G_r G_s G_u (Sum.inl (Sum.inl i)) j = G_n i j := rfl
@[simp, grind =] lemma combinedJacobian_inl_inr (G_n G_r G_s : Matrix ι_c ι_v ℝ)
    (G_u : Matrix ι_u ι_v ℝ) (i : ι_c) (j : ι_v) :
    combinedJacobian G_n G_r G_s G_u (Sum.inl (Sum.inr i)) j = G_r i j := rfl
@[simp, grind =] lemma combinedJacobian_inr_inl (G_n G_r G_s : Matrix ι_c ι_v ℝ)
    (G_u : Matrix ι_u ι_v ℝ) (i : ι_c) (j : ι_v) :
    combinedJacobian G_n G_r G_s G_u (Sum.inr (Sum.inl i)) j = G_s i j := rfl
@[simp, grind =] lemma combinedJacobian_inr_inr (G_n G_r G_s : Matrix ι_c ι_v ℝ)
    (G_u : Matrix ι_u ι_v ℝ) (i : ι_u) (j : ι_v) :
    combinedJacobian G_n G_r G_s G_u (Sum.inr (Sum.inr i)) j = G_u i j := rfl

/-- Action of `(G*)ᵀ` on a combined force vector splits into the sum of the four block forces. -/
theorem combinedJacobian_transpose_mulVec [Fintype ι_u] [Fintype ι_c]
    (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ) (x : CombinedVar ι_c ι_u → ℝ) :
    (combinedJacobian G_n G_r G_s G_u)ᵀ *ᵥ x =
      G_nᵀ *ᵥ projN x + G_rᵀ *ᵥ projR x + G_sᵀ *ᵥ projS x + G_uᵀ *ᵥ projU x := by
  ext j; simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Pi.add_apply,
    combinedJacobian_inl_inl, combinedJacobian_inl_inr, combinedJacobian_inr_inl,
    combinedJacobian_inr_inr, projN_apply, projR_apply, projS_apply, projU_apply]; ring

/-- Selector matrix `[0  I  0  0]` extracting the `λ_r` block from `CombinedVar ι_c ι_u`. -/
def selectR [DecidableEq ι_c] : Matrix ι_c (CombinedVar ι_c ι_u) ℝ :=
  Matrix.of fun i k ↦ match k with | Sum.inl (Sum.inr j) => if i = j then 1 else 0 | _ => 0
lemma selectR_def [DecidableEq ι_c] : (selectR : Matrix ι_c (CombinedVar ι_c ι_u) ℝ) =
    Matrix.of fun i k ↦ match k with | Sum.inl (Sum.inr j) => if i = j then 1 else 0 | _ => 0 := rfl
@[simp, grind =] lemma selectR_mulVec [Fintype ι_u] [Fintype ι_c] [DecidableEq ι_c]
    (x : CombinedVar ι_c ι_u → ℝ) : (selectR : Matrix ι_c (CombinedVar ι_c ι_u) ℝ) *ᵥ x =
      projR x := by ext i; simp [selectR_def, mulVec, dotProduct]

/-- Selector matrix `[0  0  I  0]` extracting the `λ_s` block from `CombinedVar ι_c ι_u`. -/
def selectS [DecidableEq ι_c] : Matrix ι_c (CombinedVar ι_c ι_u) ℝ :=
  Matrix.of fun i k ↦ match k with | Sum.inr (Sum.inl j) => if i = j then 1 else 0 | _ => 0
lemma selectS_def [DecidableEq ι_c] : (selectS : Matrix ι_c (CombinedVar ι_c ι_u) ℝ) =
    Matrix.of fun i k ↦ match k with | Sum.inr (Sum.inl j) => if i = j then 1 else 0 | _ => 0 := rfl
@[simp, grind =] lemma selectS_mulVec [Fintype ι_u] [Fintype ι_c] [DecidableEq ι_c]
    (x : CombinedVar ι_c ι_u → ℝ) : (selectS : Matrix ι_c (CombinedVar ι_c ι_u) ℝ) *ᵥ x =
      projS x := by ext i; simp [selectS_def, mulVec, dotProduct]

/-- Diagonal weight matrix `diag(ζ I, I, I, ζ I)` on `CombinedVar ι_c ι_u`. -/
def combinedDiagWeight [DecidableEq ι_c] [DecidableEq ι_u] (ζ : ℝ) :
    Matrix (CombinedVar ι_c ι_u) (CombinedVar ι_c ι_u) ℝ := Matrix.diagonal fun
  | Sum.inl (Sum.inl _) => ζ | Sum.inl (Sum.inr _) => 1
  | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => ζ
lemma combinedDiagWeight_def [DecidableEq ι_c] [DecidableEq ι_u] (ζ : ℝ) :
    (combinedDiagWeight ζ : Matrix (CombinedVar ι_c ι_u) (CombinedVar ι_c ι_u) ℝ) =
      Matrix.diagonal fun
        | Sum.inl (Sum.inl _) => ζ | Sum.inl (Sum.inr _) => 1
        | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => ζ := rfl
@[simp, grind =] lemma combinedDiagWeight_mulVec_inl_inl [Fintype ι_c] [Fintype ι_u]
    [DecidableEq ι_c] [DecidableEq ι_u] (ζ : ℝ) (x : CombinedVar ι_c ι_u → ℝ) (i : ι_c) :
    (combinedDiagWeight ζ *ᵥ x) (Sum.inl (Sum.inl i)) = ζ * projN x i := by
  rw [combinedDiagWeight_def, Matrix.mulVec_diagonal]; rfl
@[simp, grind =] lemma combinedDiagWeight_mulVec_inl_inr [Fintype ι_c] [Fintype ι_u]
    [DecidableEq ι_c] [DecidableEq ι_u] (ζ : ℝ) (x : CombinedVar ι_c ι_u → ℝ) (i : ι_c) :
    (combinedDiagWeight ζ *ᵥ x) (Sum.inl (Sum.inr i)) = projR x i := by
  rw [combinedDiagWeight_def, Matrix.mulVec_diagonal]; simp [projR_apply]
@[simp, grind =] lemma combinedDiagWeight_mulVec_inr_inl [Fintype ι_c] [Fintype ι_u]
    [DecidableEq ι_c] [DecidableEq ι_u] (ζ : ℝ) (x : CombinedVar ι_c ι_u → ℝ) (i : ι_c) :
    (combinedDiagWeight ζ *ᵥ x) (Sum.inr (Sum.inl i)) = projS x i := by
  rw [combinedDiagWeight_def, Matrix.mulVec_diagonal]; simp [projS_apply]
@[simp, grind =] lemma combinedDiagWeight_mulVec_inr_inr [Fintype ι_c] [Fintype ι_u]
    [DecidableEq ι_c] [DecidableEq ι_u] (ζ : ℝ) (x : CombinedVar ι_c ι_u → ℝ) (i : ι_u) :
    (combinedDiagWeight ζ *ᵥ x) (Sum.inr (Sum.inr i)) = ζ * projU x i := by
  rw [combinedDiagWeight_def, Matrix.mulVec_diagonal]; rfl

/-- Quadratic form of `combinedDiagWeight ζ`. -/
theorem dotProduct_combinedDiagWeight_mulVec [Fintype ι_c] [Fintype ι_u] [DecidableEq ι_c]
    [DecidableEq ι_u] (ζ : ℝ) (x : CombinedVar ι_c ι_u → ℝ) : x ⬝ᵥ (combinedDiagWeight ζ *ᵥ x) =
      ζ * (projN x ⬝ᵥ projN x) + projR x ⬝ᵥ projR x + projS x ⬝ᵥ projS x +
        ζ * (projU x ⬝ᵥ projU x) := by
  rw [dotProduct_combinedVar]
  have hN : projN x ⬝ᵥ projN (combinedDiagWeight ζ *ᵥ x) = ζ * (projN x ⬝ᵥ projN x) := by
    simp only [dotProduct, projN_apply, combinedDiagWeight_mulVec_inl_inl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hR : projR x ⬝ᵥ projR (combinedDiagWeight ζ *ᵥ x) = projR x ⬝ᵥ projR x := by
    simp only [dotProduct, projR_apply, combinedDiagWeight_mulVec_inl_inr]
  have hS : projS x ⬝ᵥ projS (combinedDiagWeight ζ *ᵥ x) = projS x ⬝ᵥ projS x := by
    simp only [dotProduct, projS_apply, combinedDiagWeight_mulVec_inr_inl]
  have hU : projU x ⬝ᵥ projU (combinedDiagWeight ζ *ᵥ x) = ζ * (projU x ⬝ᵥ projU x) := by
    simp only [dotProduct, projU_apply, combinedDiagWeight_mulVec_inr_inr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hN, hR, hS, hU]

/-- Hessian of the reduced 3D combined QCQP:
`H = diag(ζ I, I, I, ζ I) + (selectR + E)ᵀ * (selectR + E) + (selectS + F)ᵀ * (selectS + F)`. -/
def combinedHessian [Fintype ι_c] [DecidableEq ι_c] [DecidableEq ι_u] (ζ : ℝ)
    (E F : Matrix ι_c (CombinedVar ι_c ι_u) ℝ) :
    Matrix (CombinedVar ι_c ι_u) (CombinedVar ι_c ι_u) ℝ :=
  combinedDiagWeight ζ + (selectR + E)ᵀ * (selectR + E) + (selectS + F)ᵀ * (selectS + F)
lemma combinedHessian_def [Fintype ι_c] [DecidableEq ι_c] [DecidableEq ι_u] (ζ : ℝ)
    (E F : Matrix ι_c (CombinedVar ι_c ι_u) ℝ) : combinedHessian ζ E F = combinedDiagWeight ζ +
      (selectR + E)ᵀ * (selectR + E) + (selectS + F)ᵀ * (selectS + F) := rfl

/-- Symmetry of `combinedHessian ζ E F`. -/
theorem isSymm_combinedHessian [Fintype ι_c] [DecidableEq ι_c] [DecidableEq ι_u]
    (ζ : ℝ) (E F : Matrix ι_c (CombinedVar ι_c ι_u) ℝ) : (combinedHessian ζ E F).IsSymm := by
  rw [combinedHessian_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, combinedDiagWeight_def, Matrix.diagonal_transpose]

/-- Linear term (gradient at `0`) of the reduced 3D combined QCQP:
`g = (selectR + E)ᵀ *ᵥ d + (selectS + F)ᵀ *ᵥ e`. -/
def combinedGrad [Fintype ι_c] [DecidableEq ι_c] (E F : Matrix ι_c (CombinedVar ι_c ι_u) ℝ)
    (d e : ι_c → ℝ) : CombinedVar ι_c ι_u → ℝ := (selectR + E)ᵀ *ᵥ d + (selectS + F)ᵀ *ᵥ e
lemma combinedGrad_def [Fintype ι_c] [DecidableEq ι_c] (E F : Matrix ι_c (CombinedVar ι_c ι_u) ℝ)
    (d e : ι_c → ℝ) : combinedGrad E F d e = (selectR + E)ᵀ *ᵥ d + (selectS + F)ᵀ *ᵥ e := rfl
@[simp, grind =] lemma combinedGrad_zero [Fintype ι_c] [DecidableEq ι_c]
    (E F : Matrix ι_c (CombinedVar ι_c ι_u) ℝ) : combinedGrad E F 0 0 = 0 := by
  simp [combinedGrad_def]

/-- Gradient identity `H *ᵥ x + g` matching the expanded gradient formula of the reduced
3D combined QCQP. -/
theorem combinedHessian_mulVec_add_combinedGrad [Fintype ι_c] [Fintype ι_u]
    [DecidableEq ι_c] [DecidableEq ι_u] (ζ : ℝ) (E F : Matrix ι_c (CombinedVar ι_c ι_u) ℝ)
    (d e : ι_c → ℝ) (x : CombinedVar ι_c ι_u → ℝ) : combinedHessian ζ E F *ᵥ x +
      combinedGrad E F d e = combinedDiagWeight ζ *ᵥ x +
        (selectR + E)ᵀ *ᵥ (projR x + E *ᵥ x + d) +
        (selectS + F)ᵀ *ᵥ (projS x + F *ᵥ x + e) := by
  rw [combinedHessian_def, combinedGrad_def]
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, selectR_mulVec, selectS_mulVec,
    Matrix.mulVec_add]; abel
end ReducedQCQPBasic

section ReducedQCQPElim
variable {ι_v ι_b ι_u ι_c : Type*}
  [Fintype ι_v] [Fintype ι_b] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_b]

/-- Reduced tangential slack matrix `E = (h^2 • K_r + h • B_r) * G_r * Λ * (G*)ᵀ`. -/
noncomputable def elimE (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ)
    (K_r B_r : Matrix ι_c ι_c ℝ) (h : ℝ) : Matrix ι_c (CombinedVar ι_c ι_u) ℝ :=
  (h ^ 2 • K_r + h • B_r) * G_r * bilateralElimLambda M G_b K_b B_b h *
    (combinedJacobian G_n G_r G_s G_u)ᵀ
lemma elimE_def (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ) (G_n G_r G_s : Matrix ι_c ι_v ℝ)
    (G_u : Matrix ι_u ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) (K_r B_r : Matrix ι_c ι_c ℝ) (h : ℝ) :
    elimE M G_b G_n G_r G_s G_u K_b B_b K_r B_r h = (h ^ 2 • K_r + h • B_r) * G_r *
      bilateralElimLambda M G_b K_b B_b h * (combinedJacobian G_n G_r G_s G_u)ᵀ := rfl
@[simp, grind =] lemma elimE_zero_step (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ)
    (K_r B_r : Matrix ι_c ι_c ℝ) : elimE M G_b G_n G_r G_s G_u K_b B_b K_r B_r 0 = 0 := by
  simp [elimE_def]

/-- Reduced second tangential slack matrix `F = (h^2 • K_s + h • B_s) * G_s * Λ * (G*)ᵀ`. -/
noncomputable def elimF (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ)
    (K_s B_s : Matrix ι_c ι_c ℝ) (h : ℝ) : Matrix ι_c (CombinedVar ι_c ι_u) ℝ :=
  (h ^ 2 • K_s + h • B_s) * G_s * bilateralElimLambda M G_b K_b B_b h *
    (combinedJacobian G_n G_r G_s G_u)ᵀ
lemma elimF_def (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ) (G_n G_r G_s : Matrix ι_c ι_v ℝ)
    (G_u : Matrix ι_u ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) (K_s B_s : Matrix ι_c ι_c ℝ) (h : ℝ) :
    elimF M G_b G_n G_r G_s G_u K_b B_b K_s B_s h = (h ^ 2 • K_s + h • B_s) * G_s *
      bilateralElimLambda M G_b K_b B_b h * (combinedJacobian G_n G_r G_s G_u)ᵀ := rfl
@[simp, grind =] lemma elimF_zero_step (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ)
    (K_s B_s : Matrix ι_c ι_c ℝ) : elimF M G_b G_n G_r G_s G_u K_b B_b K_s B_s 0 = 0 := by
  simp [elimF_def]

variable [DecidableEq ι_c]

/-- Exact constant offset `d` for `β_r`, retaining `G_bᵀ *ᵥ (C⁻¹ *ᵥ c)`. -/
noncomputable def elimDExact (M : Matrix ι_v ι_v ℝ) (G_b Gdot_b : Matrix ι_b ι_v ℝ)
    (G_r Gdot_r : Matrix ι_c ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) (K_r B_r : Matrix ι_c ι_c ℝ)
    (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 : ι_b → ℝ) (φ_r0 φDot_r0 : ι_c → ℝ) (h : ℝ) : ι_c → ℝ :=
  (G_r * M⁻¹ * G_rᵀ)⁻¹ *ᵥ (Gdot_r *ᵥ v₀) + K_r *ᵥ φ_r0 + (h • K_r + B_r) *ᵥ (φDot_r0 + h •
    ((G_r * M⁻¹) *ᵥ (G_bᵀ *ᵥ ((bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ
      bilateralElimVecC M G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h) + f) + Gdot_r *ᵥ v₀))
lemma elimDExact_def (M : Matrix ι_v ι_v ℝ) (G_b Gdot_b : Matrix ι_b ι_v ℝ)
    (G_r Gdot_r : Matrix ι_c ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) (K_r B_r : Matrix ι_c ι_c ℝ)
    (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 : ι_b → ℝ) (φ_r0 φDot_r0 : ι_c → ℝ) (h : ℝ) :
    elimDExact M G_b Gdot_b G_r Gdot_r K_b B_b K_r B_r f v₀ φ_b0 φDot_b0 φ_r0 φDot_r0 h =
      (G_r * M⁻¹ * G_rᵀ)⁻¹ *ᵥ (Gdot_r *ᵥ v₀) + K_r *ᵥ φ_r0 + (h • K_r + B_r) *ᵥ (φDot_r0 + h •
        ((G_r * M⁻¹) *ᵥ (G_bᵀ *ᵥ ((bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ bilateralElimVecC M G_b
          Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h) + f) + Gdot_r *ᵥ v₀)) := rfl
@[simp, grind =] lemma elimDExact_zero_step (M : Matrix ι_v ι_v ℝ) (G_b Gdot_b : Matrix ι_b ι_v ℝ)
    (G_r Gdot_r : Matrix ι_c ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) (K_r B_r : Matrix ι_c ι_c ℝ)
    (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 : ι_b → ℝ) (φ_r0 φDot_r0 : ι_c → ℝ) :
    elimDExact M G_b Gdot_b G_r Gdot_r K_b B_b K_r B_r f v₀ φ_b0 φDot_b0 φ_r0 φDot_r0 0 =
      (G_r * M⁻¹ * G_rᵀ)⁻¹ *ᵥ (Gdot_r *ᵥ v₀) + K_r *ᵥ φ_r0 + B_r *ᵥ φDot_r0 := by
  simp [elimDExact_def]

/-- Exact constant offset `e` for `β_s`, retaining `G_bᵀ *ᵥ (C⁻¹ *ᵥ c)`. -/
noncomputable def elimEExact (M : Matrix ι_v ι_v ℝ) (G_b Gdot_b : Matrix ι_b ι_v ℝ)
    (G_s Gdot_s : Matrix ι_c ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) (K_s B_s : Matrix ι_c ι_c ℝ)
    (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 : ι_b → ℝ) (φ_s0 φDot_s0 : ι_c → ℝ) (h : ℝ) : ι_c → ℝ :=
  (G_s * M⁻¹ * G_sᵀ)⁻¹ *ᵥ (Gdot_s *ᵥ v₀) + K_s *ᵥ φ_s0 + (h • K_s + B_s) *ᵥ (φDot_s0 + h •
    ((G_s * M⁻¹) *ᵥ (G_bᵀ *ᵥ ((bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ
      bilateralElimVecC M G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h) + f) + Gdot_s *ᵥ v₀))
lemma elimEExact_def (M : Matrix ι_v ι_v ℝ) (G_b Gdot_b : Matrix ι_b ι_v ℝ)
    (G_s Gdot_s : Matrix ι_c ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) (K_s B_s : Matrix ι_c ι_c ℝ)
    (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 : ι_b → ℝ) (φ_s0 φDot_s0 : ι_c → ℝ) (h : ℝ) :
    elimEExact M G_b Gdot_b G_s Gdot_s K_b B_b K_s B_s f v₀ φ_b0 φDot_b0 φ_s0 φDot_s0 h =
      (G_s * M⁻¹ * G_sᵀ)⁻¹ *ᵥ (Gdot_s *ᵥ v₀) + K_s *ᵥ φ_s0 + (h • K_s + B_s) *ᵥ (φDot_s0 + h •
        ((G_s * M⁻¹) *ᵥ (G_bᵀ *ᵥ ((bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ bilateralElimVecC M G_b
          Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h) + f) + Gdot_s *ᵥ v₀)) := rfl
@[simp, grind =] lemma elimEExact_zero_step (M : Matrix ι_v ι_v ℝ) (G_b Gdot_b : Matrix ι_b ι_v ℝ)
    (G_s Gdot_s : Matrix ι_c ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) (K_s B_s : Matrix ι_c ι_c ℝ)
    (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 : ι_b → ℝ) (φ_s0 φDot_s0 : ι_c → ℝ) :
    elimEExact M G_b Gdot_b G_s Gdot_s K_b B_b K_s B_s f v₀ φ_b0 φDot_b0 φ_s0 φDot_s0 0 =
      (G_s * M⁻¹ * G_sᵀ)⁻¹ *ᵥ (Gdot_s *ᵥ v₀) + K_s *ᵥ φ_s0 + B_s *ᵥ φDot_s0 := by
  simp [elimEExact_def]
end ReducedQCQPElim

section PaperOffsets
variable {ι_v ι_c : Type*} [Fintype ι_v] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_c]

/-- Source-printed offset vector `d` without the bilateral force term `G_bᵀ *ᵥ (C⁻¹ *ᵥ c)`. -/
noncomputable def elimDPaper (M : Matrix ι_v ι_v ℝ) (G_r Gdot_r : Matrix ι_c ι_v ℝ)
    (K_r B_r : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ) (φ_r0 φDot_r0 : ι_c → ℝ) (h : ℝ) : ι_c → ℝ :=
  (G_r * M⁻¹ * G_rᵀ)⁻¹ *ᵥ (Gdot_r *ᵥ v₀) + K_r *ᵥ φ_r0 +
    (h • K_r + B_r) *ᵥ (φDot_r0 + h • ((G_r * M⁻¹) *ᵥ f + Gdot_r *ᵥ v₀))
lemma elimDPaper_def (M : Matrix ι_v ι_v ℝ) (G_r Gdot_r : Matrix ι_c ι_v ℝ)
    (K_r B_r : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ) (φ_r0 φDot_r0 : ι_c → ℝ) (h : ℝ) :
    elimDPaper M G_r Gdot_r K_r B_r f v₀ φ_r0 φDot_r0 h =
      (G_r * M⁻¹ * G_rᵀ)⁻¹ *ᵥ (Gdot_r *ᵥ v₀) + K_r *ᵥ φ_r0 +
        (h • K_r + B_r) *ᵥ (φDot_r0 + h • ((G_r * M⁻¹) *ᵥ f + Gdot_r *ᵥ v₀)) := rfl
@[simp, grind =] lemma elimDPaper_zero_step (M : Matrix ι_v ι_v ℝ)
    (G_r Gdot_r : Matrix ι_c ι_v ℝ) (K_r B_r : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ)
    (φ_r0 φDot_r0 : ι_c → ℝ) : elimDPaper M G_r Gdot_r K_r B_r f v₀ φ_r0 φDot_r0 0 =
      (G_r * M⁻¹ * G_rᵀ)⁻¹ *ᵥ (Gdot_r *ᵥ v₀) + K_r *ᵥ φ_r0 + B_r *ᵥ φDot_r0 := by
  simp [elimDPaper_def]

/-- Source-printed offset vector `e` without the bilateral force term `G_bᵀ *ᵥ (C⁻¹ *ᵥ c)`. -/
noncomputable def elimEPaper (M : Matrix ι_v ι_v ℝ) (G_s Gdot_s : Matrix ι_c ι_v ℝ)
    (K_s B_s : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ) (φ_s0 φDot_s0 : ι_c → ℝ) (h : ℝ) : ι_c → ℝ :=
  (G_s * M⁻¹ * G_sᵀ)⁻¹ *ᵥ (Gdot_s *ᵥ v₀) + K_s *ᵥ φ_s0 +
    (h • K_s + B_s) *ᵥ (φDot_s0 + h • ((G_s * M⁻¹) *ᵥ f + Gdot_s *ᵥ v₀))
lemma elimEPaper_def (M : Matrix ι_v ι_v ℝ) (G_s Gdot_s : Matrix ι_c ι_v ℝ)
    (K_s B_s : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ) (φ_s0 φDot_s0 : ι_c → ℝ) (h : ℝ) :
    elimEPaper M G_s Gdot_s K_s B_s f v₀ φ_s0 φDot_s0 h =
      (G_s * M⁻¹ * G_sᵀ)⁻¹ *ᵥ (Gdot_s *ᵥ v₀) + K_s *ᵥ φ_s0 +
        (h • K_s + B_s) *ᵥ (φDot_s0 + h • ((G_s * M⁻¹) *ᵥ f + Gdot_s *ᵥ v₀)) := rfl
@[simp, grind =] lemma elimEPaper_zero_step (M : Matrix ι_v ι_v ℝ)
    (G_s Gdot_s : Matrix ι_c ι_v ℝ) (K_s B_s : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ)
    (φ_s0 φDot_s0 : ι_c → ℝ) : elimEPaper M G_s Gdot_s K_s B_s f v₀ φ_s0 φDot_s0 0 =
      (G_s * M⁻¹ * G_sᵀ)⁻¹ *ᵥ (Gdot_s *ᵥ v₀) + K_s *ᵥ φ_s0 + B_s *ᵥ φDot_s0 := by
  simp [elimEPaper_def]
end PaperOffsets

section ReducedConstraintsDefs
variable {ι_v ι_b ι_u ι_c : Type*}
  [Fintype ι_v] [Fintype ι_b] [Fintype ι_u] [Fintype ι_c]
  [DecidableEq ι_v] [DecidableEq ι_b] [DecidableEq ι_u] [DecidableEq ι_c]

/-- Linear inequality constraint matrix `A` for the reduced 3D combined QCQP, mapping
`λ* = (λ_n, λ_r, λ_s, λ_u)` to the `(u, n)` unilateral and normal constraint blocks. -/
noncomputable def combinedConstraintMatrix (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ)
    (K_u B_u : Matrix ι_u ι_u ℝ) (K_n B_n : Matrix ι_c ι_c ℝ) (h : ℝ) :
    Matrix (ι_u ⊕ ι_c) (CombinedVar ι_c ι_u) ℝ := let lam := bilateralElimLambda M G_b K_b B_b h
  let Gstar := combinedJacobian G_n G_r G_s G_u
  Matrix.of fun r k ↦ match r with
    | Sum.inl i => ((h ^ 2 • K_u + h • B_u) * G_u * lam * Gstarᵀ) i k +
        match k with | Sum.inr (Sum.inr j) => if i = j then 1 else 0 | _ => 0
    | Sum.inr i => ((h ^ 2 • K_n + h • B_n) * G_n * lam * Gstarᵀ) i k +
        match k with | Sum.inl (Sum.inl j) => if i = j then 1 else 0 | _ => 0
lemma combinedConstraintMatrix_def (M : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ)
    (K_u B_u : Matrix ι_u ι_u ℝ) (K_n B_n : Matrix ι_c ι_c ℝ) (h : ℝ) :
    combinedConstraintMatrix M G_b G_n G_r G_s G_u K_b B_b K_u B_u K_n B_n h =
      let lam := bilateralElimLambda M G_b K_b B_b h
      let Gstar := combinedJacobian G_n G_r G_s G_u
      Matrix.of fun r k ↦ match r with
        | Sum.inl i => ((h ^ 2 • K_u + h • B_u) * G_u * lam * Gstarᵀ) i k +
            match k with | Sum.inr (Sum.inr j) => if i = j then 1 else 0 | _ => 0
        | Sum.inr i => ((h ^ 2 • K_n + h • B_n) * G_n * lam * Gstarᵀ) i k +
            match k with | Sum.inl (Sum.inl j) => if i = j then 1 else 0 | _ => 0 := rfl

/-- Action of `combinedConstraintMatrix` on the unilateral block `Sum.inl i`. -/
@[simp, grind =] theorem combinedConstraintMatrix_mulVec_inl (M : Matrix ι_v ι_v ℝ)
    (G_b : Matrix ι_b ι_v ℝ) (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) (K_u B_u : Matrix ι_u ι_u ℝ)
    (K_n B_n : Matrix ι_c ι_c ℝ) (h : ℝ) (x : CombinedVar ι_c ι_u → ℝ) (i : ι_u) :
    (combinedConstraintMatrix M G_b G_n G_r G_s G_u K_b B_b K_u B_u K_n B_n h *ᵥ x)
      (Sum.inl i) = (((h ^ 2 • K_u + h • B_u) * G_u * bilateralElimLambda M G_b K_b B_b h *
        (combinedJacobian G_n G_r G_s G_u)ᵀ) *ᵥ x) i + projU x i := by
  simp only [combinedConstraintMatrix_def, mulVec, dotProduct, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib]
  congr 1; simp [Fintype.sum_sum_type, projU_apply]

/-- Action of `combinedConstraintMatrix` on the normal contact block `Sum.inr i`. -/
@[simp, grind =] theorem combinedConstraintMatrix_mulVec_inr (M : Matrix ι_v ι_v ℝ)
    (G_b : Matrix ι_b ι_v ℝ) (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) (K_u B_u : Matrix ι_u ι_u ℝ)
    (K_n B_n : Matrix ι_c ι_c ℝ) (h : ℝ) (x : CombinedVar ι_c ι_u → ℝ) (i : ι_c) :
    (combinedConstraintMatrix M G_b G_n G_r G_s G_u K_b B_b K_u B_u K_n B_n h *ᵥ x)
      (Sum.inr i) = (((h ^ 2 • K_n + h • B_n) * G_n * bilateralElimLambda M G_b K_b B_b h *
        (combinedJacobian G_n G_r G_s G_u)ᵀ) *ᵥ x) i + projN x i := by
  simp only [combinedConstraintMatrix_def, mulVec, dotProduct, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib]
  congr 1; simp [Fintype.sum_sum_type, projN_apply]

/-- Right-hand side `q` for the reduced 3D combined QCQP linear inequalities `A *ᵥ λ* ≥ q`. -/
noncomputable def combinedConstraintRhs (M : Matrix ι_v ι_v ℝ)
    (G_b Gdot_b : Matrix ι_b ι_v ℝ) (G_u Gdot_u : Matrix ι_u ι_v ℝ)
    (G_n Gdot_n : Matrix ι_c ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) (K_u B_u : Matrix ι_u ι_u ℝ)
    (K_n B_n : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 : ι_b → ℝ)
    (φ_u0 φDot_u0 : ι_u → ℝ) (φ_n0 φDot_n0 : ι_c → ℝ) (h : ℝ) : ι_u ⊕ ι_c → ℝ :=
  let lamB0 := (bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ
    bilateralElimVecC M G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h
  Sum.elim (-((G_u * M⁻¹ * G_uᵀ)⁻¹ *ᵥ (Gdot_u *ᵥ v₀)) - K_u *ᵥ φ_u0 - (h • K_u + B_u) *ᵥ
      (φDot_u0 + h • ((G_u * M⁻¹) *ᵥ (G_bᵀ *ᵥ lamB0 + f) + Gdot_u *ᵥ v₀)))
    (-((G_n * M⁻¹ * G_nᵀ)⁻¹ *ᵥ (Gdot_n *ᵥ v₀)) - K_n *ᵥ φ_n0 - (h • K_n + B_n) *ᵥ
      (φDot_n0 + h • ((G_n * M⁻¹) *ᵥ (G_bᵀ *ᵥ lamB0 + f) + Gdot_n *ᵥ v₀)))
lemma combinedConstraintRhs_def (M : Matrix ι_v ι_v ℝ) (G_b Gdot_b : Matrix ι_b ι_v ℝ)
    (G_u Gdot_u : Matrix ι_u ι_v ℝ) (G_n Gdot_n : Matrix ι_c ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ)
    (K_u B_u : Matrix ι_u ι_u ℝ) (K_n B_n : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ)
    (φ_b0 φDot_b0 : ι_b → ℝ) (φ_u0 φDot_u0 : ι_u → ℝ) (φ_n0 φDot_n0 : ι_c → ℝ) (h : ℝ) :
    combinedConstraintRhs M G_b Gdot_b G_u Gdot_u G_n Gdot_n K_b B_b K_u B_u K_n B_n
        f v₀ φ_b0 φDot_b0 φ_u0 φDot_u0 φ_n0 φDot_n0 h =
      let lamB0 := (bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ
        bilateralElimVecC M G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h
      Sum.elim (-((G_u * M⁻¹ * G_uᵀ)⁻¹ *ᵥ (Gdot_u *ᵥ v₀)) - K_u *ᵥ φ_u0 - (h • K_u + B_u) *ᵥ
          (φDot_u0 + h • ((G_u * M⁻¹) *ᵥ (G_bᵀ *ᵥ lamB0 + f) + Gdot_u *ᵥ v₀)))
        (-((G_n * M⁻¹ * G_nᵀ)⁻¹ *ᵥ (Gdot_n *ᵥ v₀)) - K_n *ᵥ φ_n0 - (h • K_n + B_n) *ᵥ
          (φDot_n0 + h • ((G_n * M⁻¹) *ᵥ (G_bᵀ *ᵥ lamB0 + f) + Gdot_n *ᵥ v₀))) := rfl
@[simp, grind =] lemma combinedConstraintRhs_inl (M : Matrix ι_v ι_v ℝ)
    (G_b Gdot_b : Matrix ι_b ι_v ℝ) (G_u Gdot_u : Matrix ι_u ι_v ℝ)
    (G_n Gdot_n : Matrix ι_c ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) (K_u B_u : Matrix ι_u ι_u ℝ)
    (K_n B_n : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 : ι_b → ℝ)
    (φ_u0 φDot_u0 : ι_u → ℝ) (φ_n0 φDot_n0 : ι_c → ℝ) (h : ℝ) (i : ι_u) :
    combinedConstraintRhs M G_b Gdot_b G_u Gdot_u G_n Gdot_n K_b B_b K_u B_u K_n B_n
        f v₀ φ_b0 φDot_b0 φ_u0 φDot_u0 φ_n0 φDot_n0 h (Sum.inl i) =
      (-((G_u * M⁻¹ * G_uᵀ)⁻¹ *ᵥ (Gdot_u *ᵥ v₀)) - K_u *ᵥ φ_u0 - (h • K_u + B_u) *ᵥ (φDot_u0 +
        h • ((G_u * M⁻¹) *ᵥ (G_bᵀ *ᵥ ((bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ bilateralElimVecC M
          G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h) + f) + Gdot_u *ᵥ v₀))) i := rfl
@[simp, grind =] lemma combinedConstraintRhs_inr (M : Matrix ι_v ι_v ℝ)
    (G_b Gdot_b : Matrix ι_b ι_v ℝ) (G_u Gdot_u : Matrix ι_u ι_v ℝ)
    (G_n Gdot_n : Matrix ι_c ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ) (K_u B_u : Matrix ι_u ι_u ℝ)
    (K_n B_n : Matrix ι_c ι_c ℝ) (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 : ι_b → ℝ)
    (φ_u0 φDot_u0 : ι_u → ℝ) (φ_n0 φDot_n0 : ι_c → ℝ) (h : ℝ) (i : ι_c) :
    combinedConstraintRhs M G_b Gdot_b G_u Gdot_u G_n Gdot_n K_b B_b K_u B_u K_n B_n
        f v₀ φ_b0 φDot_b0 φ_u0 φDot_u0 φ_n0 φDot_n0 h (Sum.inr i) =
      (-((G_n * M⁻¹ * G_nᵀ)⁻¹ *ᵥ (Gdot_n *ᵥ v₀)) - K_n *ᵥ φ_n0 - (h • K_n + B_n) *ᵥ (φDot_n0 +
        h • ((G_n * M⁻¹) *ᵥ (G_bᵀ *ᵥ ((bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ bilateralElimVecC M
          G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h) + f) + Gdot_n *ᵥ v₀))) i := rfl
end ReducedConstraintsDefs

section ReducedConstraintsHelpers
private lemma vdot_after_bilateral_elim {ι_v ι_b ι_u ι_c : Type*} [Fintype ι_v] [Fintype ι_b]
    [Fintype ι_u] [Fintype ι_c] [DecidableEq ι_v] [DecidableEq ι_b] (M : Matrix ι_v ι_v ℝ)
    (G_b : Matrix ι_b ι_v ℝ) (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ)
    (K_b B_b : Matrix ι_b ι_b ℝ) (f : ι_v → ℝ) (c : ι_b → ℝ) (h : ℝ)
    (x : CombinedVar ι_c ι_u → ℝ) :
    M⁻¹ *ᵥ (G_nᵀ *ᵥ projN x + G_rᵀ *ᵥ projR x + G_sᵀ *ᵥ projS x + G_uᵀ *ᵥ projU x +
      G_bᵀ *ᵥ ((bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ
        (c + bilateralElimD M G_b K_b B_b h *ᵥ ((combinedJacobian G_n G_r G_s G_u)ᵀ *ᵥ x))) + f) =
      bilateralElimLambda M G_b K_b B_b h *ᵥ ((combinedJacobian G_n G_r G_s G_u)ᵀ *ᵥ x) +
        M⁻¹ *ᵥ (G_bᵀ *ᵥ ((bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ c) + f) := by
  rw [← combinedJacobian_transpose_mulVec G_n G_r G_s G_u x, bilateralElimLambda_def]
  simp only [Matrix.mulVec_add, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]; abel

private lemma spring_damper_elim_identity {ι_v ι : Type*} [Fintype ι_v] [Fintype ι]
    (K B : Matrix ι ι ℝ) (G Gdot : Matrix ι ι_v ℝ) (v₀ vdot : ι_v → ℝ)
    (φ₀ φDot₀ φ₁ φDot₁ : ι → ℝ) (h : ℝ) (hφ : φ₁ = φ₀ + h • φDot₁)
    (hφDot : φDot₁ = φDot₀ + h • (G *ᵥ vdot + Gdot *ᵥ v₀)) : K *ᵥ φ₁ + B *ᵥ φDot₁ =
      K *ᵥ φ₀ + (h • K + B) *ᵥ (φDot₀ + h • (G *ᵥ vdot + Gdot *ᵥ v₀)) := by
  rw [hφ, Matrix.mulVec_add, Matrix.mulVec_smul, hφDot]; simp only [Matrix.add_mulVec,
    Matrix.smul_mulVec]; abel

private lemma step_stiffness_mul_smul {ι : Type*} [Fintype ι]
    (K B : Matrix ι ι ℝ) (h : ℝ) (u w : ι → ℝ) :
    (h • K + B) *ᵥ (u + h • w) = (h • K + B) *ᵥ u + (h ^ 2 • K + h • B) *ᵥ w := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul, sq]

private lemma quad_term_expand {ι_a ι_b' : Type*} [Fintype ι_a] [Fintype ι_b']
    (P : Matrix ι_a ι_b' ℝ) (x : ι_b' → ℝ) (d : ι_a → ℝ) : (P *ᵥ x + d) ⬝ᵥ (P *ᵥ x + d) =
      x ⬝ᵥ ((Pᵀ * P) *ᵥ x) + 2 * ((Pᵀ *ᵥ d) ⬝ᵥ x) + d ⬝ᵥ d := by
  have h1 : (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ ((Pᵀ * P) *ᵥ x) := by
    calc (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = ((P *ᵥ x) ᵥ* P) ⬝ᵥ x := Matrix.dotProduct_mulVec (P *ᵥ x) P x
      _ = (Pᵀ *ᵥ (P *ᵥ x)) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
      _ = ((Pᵀ * P) *ᵥ x) ⬝ᵥ x := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ ((Pᵀ * P) *ᵥ x) := dotProduct_comm _ _
  have h2 : d ⬝ᵥ (P *ᵥ x) = (Pᵀ *ᵥ d) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec, ← mulVec_transpose]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (P *ᵥ x) d, h1, h2]; ring

private lemma spring_damper_elim_split {ι_v ι_b ι : Type*} [Fintype ι_v] [Fintype ι_b] [Fintype ι]
    (K B : Matrix ι ι ℝ) (G Gdot : Matrix ι ι_v ℝ) (Minv : Matrix ι_v ι_v ℝ)
    (G_b : Matrix ι_b ι_v ℝ) (Λ : Matrix ι_v ι_v ℝ) (f v₀ : ι_v → ℝ) (lamB0 : ι_b → ℝ)
    (φ₀ φDot₀ φ₁ φDot₁ : ι → ℝ) (h : ℝ) (gVec : ι_v → ℝ) (hφ : φ₁ = φ₀ + h • φDot₁)
    (hφDot : φDot₁ = φDot₀ + h • (G *ᵥ (Λ *ᵥ gVec + Minv *ᵥ (G_bᵀ *ᵥ lamB0 + f)) + Gdot *ᵥ v₀)) :
    K *ᵥ φ₁ + B *ᵥ φDot₁ = K *ᵥ φ₀ + (h • K + B) *ᵥ (φDot₀ + h • ((G * Minv) *ᵥ
      (G_bᵀ *ᵥ lamB0 + f) + Gdot *ᵥ v₀)) + (h ^ 2 • K + h • B) *ᵥ (G *ᵥ (Λ *ᵥ gVec)) := by
  rw [spring_damper_elim_identity K B G Gdot v₀ _ φ₀ φDot₀ φ₁ φDot₁ h hφ hφDot]
  have hsplit : φDot₀ + h • (G *ᵥ (Λ *ᵥ gVec + Minv *ᵥ (G_bᵀ *ᵥ lamB0 + f)) + Gdot *ᵥ v₀) =
      (φDot₀ + h • ((G * Minv) *ᵥ (G_bᵀ *ᵥ lamB0 + f) + Gdot *ᵥ v₀)) + h • (G *ᵥ (Λ *ᵥ gVec)) := by
    rw [Matrix.mulVec_add]
    have hGm : G *ᵥ (Minv *ᵥ (G_bᵀ *ᵥ lamB0 + f)) = (G * Minv) *ᵥ (G_bᵀ *ᵥ lamB0 + f) := by
      rw [Matrix.mulVec_mulVec]
    rw [hGm]; simp only [smul_add]; abel
  rw [hsplit, step_stiffness_mul_smul]; abel

private lemma beta_slack_eq {ι_v ι_b ι_u ι_c : Type*} [Fintype ι_v] [Fintype ι_b] [Fintype ι_u]
    [Fintype ι_c] [DecidableEq ι_c] (Minv : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ)
    (Λ : Matrix ι_v ι_v ℝ) (f v₀ : ι_v → ℝ) (lamB0 : ι_b → ℝ) (gVec : ι_v → ℝ) (h : ℝ)
    (K B : Matrix ι_c ι_c ℝ) (G Gdot : Matrix ι_c ι_v ℝ) (φ₀ φDot₀ φ₁ φDot₁ β p : ι_c → ℝ)
    (x : CombinedVar ι_c ι_u → ℝ) (sel P : Matrix ι_c (CombinedVar ι_c ι_u) ℝ)
    (hsel : sel *ᵥ x = p) (hPx : P *ᵥ x = (h ^ 2 • K + h • B) *ᵥ (G *ᵥ (Λ *ᵥ gVec)))
    (hφ : φ₁ = φ₀ + h • φDot₁)
    (hφDot : φDot₁ = φDot₀ + h • (G *ᵥ (Λ *ᵥ gVec + Minv *ᵥ (G_bᵀ *ᵥ lamB0 + f)) + Gdot *ᵥ v₀))
    (hp : p = -K *ᵥ φ₁ - B *ᵥ φDot₁ - (G * Minv * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀) + β) :
    β = (sel + P) *ᵥ x + ((G * Minv * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀) + K *ᵥ φ₀ + (h • K + B) *ᵥ
      (φDot₀ + h • ((G * Minv) *ᵥ (G_bᵀ *ᵥ lamB0 + f) + Gdot *ᵥ v₀))) := by
  have h1 : β = p + (K *ᵥ φ₁ + B *ᵥ φDot₁) + (G * Minv * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀) := by
    rw [hp]; simp only [Matrix.neg_mulVec]; abel
  have hsp : (sel + P) *ᵥ x = p + P *ᵥ x := by rw [Matrix.add_mulVec, hsel]
  rw [h1, spring_damper_elim_split K B G Gdot Minv G_b Λ f v₀ lamB0 φ₀ φDot₀ φ₁ φDot₁ h gVec
    hφ hφDot, hsp, hPx]; abel

private lemma constraint_row_iff {ι_v ι_b : Type*} [Fintype ι_v] [Fintype ι_b]
    (Minv : Matrix ι_v ι_v ℝ) (G_b : Matrix ι_b ι_v ℝ) (Λ : Matrix ι_v ι_v ℝ)
    (f v₀ : ι_v → ℝ) (lamB0 : ι_b → ℝ) (gVec : ι_v → ℝ) (h : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (K B : Matrix ι ι ℝ) (G Gdot : Matrix ι ι_v ℝ)
    (φ₀ φDot₀ φ₁ φDot₁ : ι → ℝ) (projVal : ι → ℝ) (hφ : φ₁ = φ₀ + h • φDot₁)
    (hφDot : φDot₁ = φDot₀ + h • (G *ᵥ (Λ *ᵥ gVec + Minv *ᵥ (G_bᵀ *ᵥ lamB0 + f)) + Gdot *ᵥ v₀))
    (i : ι) (ax rhs : ℝ)
    (hAx : ax = ((h ^ 2 • K + h • B) *ᵥ (G *ᵥ (Λ *ᵥ gVec))) i + projVal i)
    (hqi : rhs = -((G * Minv * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀)) i - (K *ᵥ φ₀) i -
      ((h • K + B) *ᵥ (φDot₀ + h • ((G * Minv) *ᵥ (G_bᵀ *ᵥ lamB0 + f) + Gdot *ᵥ v₀))) i) :
    (-K *ᵥ φ₁ - B *ᵥ φDot₁ - (G * Minv * Gᵀ)⁻¹ *ᵥ (Gdot *ᵥ v₀)) i ≤ projVal i ↔ rhs ≤ ax := by
  have hsd := spring_damper_elim_split K B G Gdot Minv G_b Λ f v₀ lamB0 φ₀ φDot₀ φ₁ φDot₁ h
    gVec hφ hφDot
  have hsd_i := congrFun hsd i
  simp only [Matrix.neg_mulVec, Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hsd_i ⊢
  rw [hAx, hqi]; constructor <;> intro hineq <;> linarith
end ReducedConstraintsHelpers

section ReducedConstraintsAndLifting
variable {ι_v ι_b ι_u ι_c : Type*}
  [Fintype ι_v] [Fintype ι_b] [Fintype ι_u] [Fintype ι_c]
  [DecidableEq ι_v] [DecidableEq ι_b]

/-- Exact bilateral elimination equivalence in Appendix A (lines 1055–1056, 1071 of `wafr.tex`):
when `C = bilateralElimC M G_b K_b B_b h` is invertible, a triple `(φ_b1, φDot_b1, lamB)` satisfies
`φ_b1 = φ_b0 + h • φDot_b1`, `φDot_b1 = φDot_b0 + h • (G_b *ᵥ vdot + Gdot_b *ᵥ v₀)` with
`vdot = M⁻¹ *ᵥ (G*ᵀ *ᵥ x + G_bᵀ *ᵥ lamB + f)`, and
`lamB = -K_b *ᵥ φ_b1 - B_b *ᵥ φDot_b1 - (G_b * M⁻¹ * G_bᵀ)⁻¹ *ᵥ (Gdot_b *ᵥ v₀)` if and only if
`lamB` matches the eliminated formula in `combined_lifted_reduction` alongside `φDot_b1` and
`φ_b1`. -/
theorem bilateralElim_lifted_iff (M : Matrix ι_v ι_v ℝ) (G_b Gdot_b : Matrix ι_b ι_v ℝ)
    (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ)
    (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 φ_b1 φDot_b1 lamB : ι_b → ℝ) (h : ℝ)
    (x : CombinedVar ι_c ι_u → ℝ) (hC : IsUnit (bilateralElimC M G_b K_b B_b h).det) :
    let Gstar := combinedJacobian G_n G_r G_s G_u
    let vdot := M⁻¹ *ᵥ (Gstarᵀ *ᵥ x + G_bᵀ *ᵥ lamB + f)
    (φ_b1 = φ_b0 + h • φDot_b1 ∧ φDot_b1 = φDot_b0 + h • (G_b *ᵥ vdot + Gdot_b *ᵥ v₀) ∧
      lamB = -K_b *ᵥ φ_b1 - B_b *ᵥ φDot_b1 - (G_b * M⁻¹ * G_bᵀ)⁻¹ *ᵥ (Gdot_b *ᵥ v₀)) ↔
      (lamB = (bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ
        (bilateralElimVecC M G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h +
          bilateralElimD M G_b K_b B_b h *ᵥ (Gstarᵀ *ᵥ x)) ∧
        φDot_b1 = φDot_b0 + h • (G_b *ᵥ vdot + Gdot_b *ᵥ v₀) ∧ φ_b1 = φ_b0 + h • φDot_b1) := by
  intro Gstar vdot
  set C := bilateralElimC M G_b K_b B_b h
  set D := bilateralElimD M G_b K_b B_b h
  set rhs := bilateralElimVecC M G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h + D *ᵥ (Gstarᵀ *ᵥ x)
  have hid : -K_b *ᵥ (φ_b0 + h • (φDot_b0 + h • (G_b *ᵥ vdot + Gdot_b *ᵥ v₀))) -
      B_b *ᵥ (φDot_b0 + h • (G_b *ᵥ vdot + Gdot_b *ᵥ v₀)) -
      (G_b * M⁻¹ * G_bᵀ)⁻¹ *ᵥ (Gdot_b *ᵥ v₀) = rhs + (D * G_bᵀ) *ᵥ lamB := by
    dsimp only [rhs, D, vdot]
    rw [bilateralElimVecC_def, bilateralElimD_def]
    simp only [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, smul_add, smul_smul, ← sq,
      smul_neg]
    abel
  have hC_eq : C *ᵥ lamB = lamB - (D * G_bᵀ) *ᵥ lamB := by
    rw [show C = 1 - D * G_bᵀ from bilateralElimC_def M G_b K_b B_b h,
      Matrix.sub_mulVec, Matrix.one_mulVec]
  constructor
  · rintro ⟨hφ, hφD, hlam⟩
    have hlin : C *ᵥ lamB = rhs := by
      have hlam' : lamB = rhs + (D * G_bᵀ) *ᵥ lamB := by
        conv_lhs => rw [hlam, hφ, hφD]
        exact hid
      rw [hC_eq]; nth_rw 1 [hlam']
      abel
    refine ⟨?_, hφD, hφ⟩
    rw [← hlin, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC, Matrix.one_mulVec]
  · rintro ⟨hlam, hφD, hφ⟩
    refine ⟨hφ, hφD, ?_⟩
    have hlin : C *ᵥ lamB = rhs := by
      rw [hlam, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC, Matrix.one_mulVec]
    rw [hφ, hφD, hid, ← hlin, hC_eq]; abel

variable [DecidableEq ι_u] [DecidableEq ι_c]

/-- Exact algebraic reduction of the lifted 3D combined DPP/QCQP (dropping `O(h), O(h^2)` terms)
to the reduced strictly convex QCQP in `λ* = (λ_n, λ_r, λ_s, λ_u)`:
1. `β_r = (selectR + E) *ᵥ x + d_exact` and `β_s = (selectS + F) *ᵥ x + e_exact`;
2. lifted objective equals `Optimization.qpObj H g x + (1/2) * (dᵀ d + eᵀ e)`;
3. lifted unilateral/normal inequalities hold iff `∀ i, q i ≤ (A *ᵥ x) i`;
4. `H *ᵥ x + g` matches the expanded gradient formula. -/
theorem combined_lifted_reduction (M : Matrix ι_v ι_v ℝ)
    (G_b Gdot_b : Matrix ι_b ι_v ℝ) (G_u Gdot_u : Matrix ι_u ι_v ℝ)
    (G_n Gdot_n G_r Gdot_r G_s Gdot_s : Matrix ι_c ι_v ℝ) (K_b B_b : Matrix ι_b ι_b ℝ)
    (K_u B_u : Matrix ι_u ι_u ℝ) (K_n B_n K_r B_r K_s B_s : Matrix ι_c ι_c ℝ)
    (f v₀ : ι_v → ℝ) (φ_b0 φDot_b0 : ι_b → ℝ) (φ_u0 φDot_u0 φ_u1 φDot_u1 : ι_u → ℝ)
    (φ_n0 φDot_n0 φ_n1 φDot_n1 φ_r0 φDot_r0 φ_r1 φDot_r1 φ_s0 φDot_s0 φ_s1 φDot_s1
      β_r β_s : ι_c → ℝ) (h ζ : ℝ) (x : CombinedVar ι_c ι_u → ℝ) (lamB : ι_b → ℝ)
    (hlamB : lamB = (bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ
      (bilateralElimVecC M G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h +
        bilateralElimD M G_b K_b B_b h *ᵥ ((combinedJacobian G_n G_r G_s G_u)ᵀ *ᵥ x)))
    (vdot : ι_v → ℝ) (hvdot : vdot = M⁻¹ *ᵥ (G_nᵀ *ᵥ projN x + G_rᵀ *ᵥ projR x +
      G_sᵀ *ᵥ projS x + G_uᵀ *ᵥ projU x + G_bᵀ *ᵥ lamB + f))
    (hφu : φ_u1 = φ_u0 + h • φDot_u1)
    (hφDotu : φDot_u1 = φDot_u0 + h • (G_u *ᵥ vdot + Gdot_u *ᵥ v₀))
    (hφn : φ_n1 = φ_n0 + h • φDot_n1)
    (hφDotn : φDot_n1 = φDot_n0 + h • (G_n *ᵥ vdot + Gdot_n *ᵥ v₀))
    (hφr : φ_r1 = φ_r0 + h • φDot_r1)
    (hφDotr : φDot_r1 = φDot_r0 + h • (G_r *ᵥ vdot + Gdot_r *ᵥ v₀))
    (hφs : φ_s1 = φ_s0 + h • φDot_s1)
    (hφDots : φDot_s1 = φDot_s0 + h • (G_s *ᵥ vdot + Gdot_s *ᵥ v₀))
    (hβr : projR x = -K_r *ᵥ φ_r1 - B_r *ᵥ φDot_r1 - (G_r * M⁻¹ * G_rᵀ)⁻¹ *ᵥ (Gdot_r *ᵥ v₀) + β_r)
    (hβs : projS x = -K_s *ᵥ φ_s1 - B_s *ᵥ φDot_s1 -
      (G_s * M⁻¹ * G_sᵀ)⁻¹ *ᵥ (Gdot_s *ᵥ v₀) + β_s) :
    let E := elimE M G_b G_n G_r G_s G_u K_b B_b K_r B_r h
    let F := elimF M G_b G_n G_r G_s G_u K_b B_b K_s B_s h
    let dExact :=
      elimDExact M G_b Gdot_b G_r Gdot_r K_b B_b K_r B_r f v₀ φ_b0 φDot_b0 φ_r0 φDot_r0 h
    let eExact :=
      elimEExact M G_b Gdot_b G_s Gdot_s K_b B_b K_s B_s f v₀ φ_b0 φDot_b0 φ_s0 φDot_s0 h
    let H := combinedHessian ζ E F; let g := combinedGrad E F dExact eExact
    let A := combinedConstraintMatrix M G_b G_n G_r G_s G_u K_b B_b K_u B_u K_n B_n h
    let q := combinedConstraintRhs M G_b Gdot_b G_u Gdot_u G_n Gdot_n K_b B_b K_u B_u K_n B_n
      f v₀ φ_b0 φDot_b0 φ_u0 φDot_u0 φ_n0 φDot_n0 h
    β_r = (selectR + E) *ᵥ x + dExact ∧ β_s = (selectS + F) *ᵥ x + eExact ∧
    (1 / 2 : ℝ) * (ζ * (projN x ⬝ᵥ projN x) + ζ * (projU x ⬝ᵥ projU x) +
      projR x ⬝ᵥ projR x + β_r ⬝ᵥ β_r + projS x ⬝ᵥ projS x + β_s ⬝ᵥ β_s) =
      Optimization.qpObj H g x + (1 / 2 : ℝ) * (dExact ⬝ᵥ dExact + eExact ⬝ᵥ eExact) ∧
    (((∀ i, (-K_u *ᵥ φ_u1 - B_u *ᵥ φDot_u1 - (G_u * M⁻¹ * G_uᵀ)⁻¹ *ᵥ (Gdot_u *ᵥ v₀)) i ≤
        projU x i) ∧
      (∀ i, (-K_n *ᵥ φ_n1 - B_n *ᵥ φDot_n1 - (G_n * M⁻¹ * G_nᵀ)⁻¹ *ᵥ (Gdot_n *ᵥ v₀)) i ≤
        projN x i)) ↔ ∀ i, q i ≤ (A *ᵥ x) i) ∧ H *ᵥ x + g = combinedDiagWeight ζ *ᵥ x +
      (selectR + E)ᵀ *ᵥ (projR x + E *ᵥ x + dExact) +
      (selectS + F)ᵀ *ᵥ (projS x + F *ᵥ x + eExact) := by
  intro E F dExact eExact H g A q
  set c := bilateralElimVecC M G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h
  set lamB0 := (bilateralElimC M G_b K_b B_b h)⁻¹ *ᵥ c
  set Gstar := combinedJacobian G_n G_r G_s G_u; set Λ := bilateralElimLambda M G_b K_b B_b h
  have hvdot_eq : vdot = Λ *ᵥ (Gstarᵀ *ᵥ x) + M⁻¹ *ᵥ (G_bᵀ *ᵥ lamB0 + f) := by
    rw [hvdot, hlamB]; exact vdot_after_bilateral_elim M G_b G_n G_r G_s G_u K_b B_b f c h x
  have hβr_eq : β_r = (selectR + E) *ᵥ x + dExact :=
    beta_slack_eq M⁻¹ G_b Λ f v₀ lamB0 (Gstarᵀ *ᵥ x) h K_r B_r G_r Gdot_r φ_r0 φDot_r0 φ_r1
      φDot_r1 β_r (projR x) x selectR E (selectR_mulVec x) (by
        simp only [E, elimE_def, Gstar, Λ]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec])
      hφr (hvdot_eq ▸ hφDotr) hβr
  have hβs_eq : β_s = (selectS + F) *ᵥ x + eExact :=
    beta_slack_eq M⁻¹ G_b Λ f v₀ lamB0 (Gstarᵀ *ᵥ x) h K_s B_s G_s Gdot_s φ_s0 φDot_s0 φ_s1
      φDot_s1 β_s (projS x) x selectS F (selectS_mulVec x) (by
        simp only [F, elimF_def, Gstar, Λ]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec])
      hφs (hvdot_eq ▸ hφDots) hβs
  refine ⟨hβr_eq, hβs_eq, ?_, ?_, combinedHessian_mulVec_add_combinedGrad ζ E F dExact eExact x⟩
  · have hbr2 : β_r ⬝ᵥ β_r = x ⬝ᵥ (((selectR + E)ᵀ * (selectR + E)) *ᵥ x) +
        2 * (((selectR + E)ᵀ *ᵥ dExact) ⬝ᵥ x) + dExact ⬝ᵥ dExact := by
      rw [hβr_eq]; exact quad_term_expand (selectR + E) x dExact
    have hbs2 : β_s ⬝ᵥ β_s = x ⬝ᵥ (((selectS + F)ᵀ * (selectS + F)) *ᵥ x) +
        2 * (((selectS + F)ᵀ *ᵥ eExact) ⬝ᵥ x) + eExact ⬝ᵥ eExact := by
      rw [hβs_eq]; exact quad_term_expand (selectS + F) x eExact
    rw [Optimization.qpObj_def]; dsimp only [H, g]; rw [combinedHessian_def, combinedGrad_def]
    simp only [Matrix.add_mulVec, dotProduct_add, add_dotProduct]
    rw [dotProduct_combinedDiagWeight_mulVec, hbr2, hbs2]; ring
  · have hu_id : ∀ i : ι_u,
        (-K_u *ᵥ φ_u1 - B_u *ᵥ φDot_u1 - (G_u * M⁻¹ * G_uᵀ)⁻¹ *ᵥ (Gdot_u *ᵥ v₀)) i ≤ projU x i ↔
        q (Sum.inl i) ≤ (A *ᵥ x) (Sum.inl i) := fun i ↦
      constraint_row_iff M⁻¹ G_b Λ f v₀ lamB0 (Gstarᵀ *ᵥ x) h K_u B_u G_u Gdot_u φ_u0 φDot_u0
        φ_u1 φDot_u1 (projU x) hφu (hvdot_eq ▸ hφDotu) i ((A *ᵥ x) (Sum.inl i)) (q (Sum.inl i))
        (by simp only [A, combinedConstraintMatrix_mulVec_inl, Gstar, Λ]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec])
        (by simp only [q, combinedConstraintRhs_inl, lamB0, c, Pi.sub_apply, Pi.neg_apply])
    have hn_id : ∀ i : ι_c,
        (-K_n *ᵥ φ_n1 - B_n *ᵥ φDot_n1 - (G_n * M⁻¹ * G_nᵀ)⁻¹ *ᵥ (Gdot_n *ᵥ v₀)) i ≤ projN x i ↔
        q (Sum.inr i) ≤ (A *ᵥ x) (Sum.inr i) := fun i ↦
      constraint_row_iff M⁻¹ G_b Λ f v₀ lamB0 (Gstarᵀ *ᵥ x) h K_n B_n G_n Gdot_n φ_n0 φDot_n0
        φ_n1 φDot_n1 (projN x) hφn (hvdot_eq ▸ hφDotn) i ((A *ᵥ x) (Sum.inr i)) (q (Sum.inr i))
        (by simp only [A, combinedConstraintMatrix_mulVec_inr, Gstar, Λ]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec])
        (by simp only [q, combinedConstraintRhs_inr, lamB0, c, Pi.sub_apply, Pi.neg_apply])
    exact ⟨fun ⟨hu, hn⟩ r ↦ match r with
      | Sum.inl i => (hu_id i).mp (hu i) | Sum.inr i => (hn_id i).mp (hn i),
      fun hq ↦ ⟨fun i ↦ (hu_id i).mpr (hq (Sum.inl i)), fun i ↦ (hn_id i).mpr (hq (Sum.inr i))⟩⟩
end ReducedConstraintsAndLifting

/-! ### Bilateral Offset Discrepancy Counterexample for `d` in Appendix A -/

section BilateralOffsetDiscrepancy
/-- Concrete 1-DOF positive-definite system showing that the source-printed formula `elimDPaper`
differs from the exact eliminated offset `elimDExact`: with `M = 1`, `G_b = G_r = 1`, `K_b = 1`,
`B_b = 0`, `K_r = 0`, `B_r = 1`, `φ_b0 = ![1]`, `h = 1`, and all other inputs zero, we have
`c 0 = -1`, `C = 2 • 1`, `elimDExact 0 = -1/2`, and `elimDPaper 0 = 0`, yielding a nonzero
discrepancy in both the lifted objective (`1/8` vs `0`) and linear gradient (`-3/4` vs `0`)
at `x = 0`. -/
theorem exists_bilateral_d_discrepancy_fin1 :
    ∃ (M G_b Gdot_b G_r Gdot_r K_b B_b K_r B_r : Matrix (Fin 1) (Fin 1) ℝ)
      (f v₀ φ_b0 φDot_b0 φ_r0 φDot_r0 : Fin 1 → ℝ) (h : ℝ), M.PosDef ∧ (G_b * M⁻¹ * G_bᵀ).PosDef ∧
      0 < h ∧ (∀ i, 0 ≤ K_b i i) ∧ (∀ i, 0 ≤ B_b i i) ∧ (∀ i, 0 ≤ K_r i i) ∧ (∀ i, 0 ≤ B_r i i) ∧
      bilateralElimVecC M G_b Gdot_b K_b B_b f v₀ φ_b0 φDot_b0 h 0 = -1 ∧
      bilateralElimC M G_b K_b B_b h 0 0 = 2 ∧
      elimDExact M G_b Gdot_b G_r Gdot_r K_b B_b K_r B_r f v₀ φ_b0 φDot_b0 φ_r0 φDot_r0 h 0 =
        -(1 / 2 : ℝ) ∧
      elimDPaper M G_r Gdot_r K_r B_r f v₀ φ_r0 φDot_r0 h 0 = 0 ∧
      elimDExact M G_b Gdot_b G_r Gdot_r K_b B_b K_r B_r f v₀ φ_b0 φDot_b0 φ_r0 φDot_r0 h ≠
        elimDPaper M G_r Gdot_r K_r B_r f v₀ φ_r0 φDot_r0 h ∧
      (let G_u : Matrix Empty (Fin 1) ℝ := Matrix.of fun e _ ↦ Empty.elim e
        let E : Matrix (Fin 1) (CombinedVar (Fin 1) Empty) ℝ :=
          elimE M G_b (0 : Matrix (Fin 1) (Fin 1) ℝ) G_r (0 : Matrix (Fin 1) (Fin 1) ℝ)
            G_u K_b B_b K_r B_r h
        let F : Matrix (Fin 1) (CombinedVar (Fin 1) Empty) ℝ := 0
        let dEx :=
          elimDExact M G_b Gdot_b G_r Gdot_r K_b B_b K_r B_r f v₀ φ_b0 φDot_b0 φ_r0 φDot_r0 h
        let dPa := elimDPaper M G_r Gdot_r K_r B_r f v₀ φ_r0 φDot_r0 h
        (1 / 2 : ℝ) * (dEx ⬝ᵥ dEx) = 1 / 8 ∧ (1 / 2 : ℝ) * (dPa ⬝ᵥ dPa) = 0 ∧
        combinedGrad E F dEx 0 (Sum.inl (Sum.inr 0)) = -(3 / 4 : ℝ) ∧
        combinedGrad E F dPa 0 (Sum.inl (Sum.inr 0)) = 0) := by
  let M1 : Matrix (Fin 1) (Fin 1) ℝ := 1; let Z1 : Matrix (Fin 1) (Fin 1) ℝ := 0
  let v0 : Fin 1 → ℝ := 0; let phiB : Fin 1 → ℝ := ![1]
  refine ⟨M1, M1, Z1, M1, Z1, M1, Z1, Z1, M1, v0, v0, phiB, v0, v0, v0, 1, Matrix.PosDef.one,
    ?_, one_pos, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, ?_⟩
  · simpa [M1] using (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
  · have hc : bilateralElimVecC M1 M1 Z1 M1 Z1 v0 v0 phiB v0 1 = ![-1] := by
      ext i; fin_cases i; simp [bilateralElimVecC_def, M1, Z1, v0, phiB]
    have hC : bilateralElimC M1 M1 M1 Z1 1 = (2 : ℝ) • M1 := by
      ext i j; fin_cases i; fin_cases j; simp [bilateralElimC_eq_one_add, M1, Z1]; norm_num
    have hCinv : (bilateralElimC M1 M1 M1 Z1 1)⁻¹ = (1 / 2 : ℝ) • M1 := by
      have hmul : bilateralElimC M1 M1 M1 Z1 1 * ((1 / 2 : ℝ) • M1) = 1 := by
        rw [hC]; ext i j; fin_cases i; fin_cases j; simp [M1]
      exact Matrix.inv_eq_right_inv hmul
    have hdEx : elimDExact M1 M1 Z1 M1 Z1 M1 Z1 Z1 M1 v0 v0 phiB v0 v0 v0 (1 : ℝ) =
        ![-(1 / 2 : ℝ)] := by
      ext i; fin_cases i; rw [elimDExact_def, hCinv, hc]; simp [Matrix.smul_mulVec, M1, Z1, v0]
    have hdPa : elimDPaper M1 M1 Z1 Z1 M1 v0 v0 v0 v0 (1 : ℝ) = 0 := by
      ext i; fin_cases i; simp [elimDPaper_def, M1, Z1, v0]
    have hLam : bilateralElimLambda M1 M1 M1 Z1 (1 : ℝ) = (1 / 2 : ℝ) • M1 := by
      rw [bilateralElimLambda_def, hCinv]
      ext i j; fin_cases i; fin_cases j; simp [bilateralElimD_def, M1, Z1]; norm_num
    have hne : elimDExact M1 M1 Z1 M1 Z1 M1 Z1 Z1 M1 v0 v0 phiB v0 v0 v0 (1 : ℝ) ≠
        elimDPaper M1 M1 Z1 Z1 M1 v0 v0 v0 v0 (1 : ℝ) := by
      intro hEq; have h0 := congrFun hEq 0; rw [hdEx, hdPa] at h0; norm_num at h0
    refine ⟨by rw [hc]; norm_num, by rw [hC]; norm_num, by rw [hdEx]; norm_num,
      by rw [hdPa]; norm_num, hne, ?_⟩
    dsimp only; rw [hdEx, hdPa]
    refine ⟨by simp [dotProduct]; norm_num, by simp, ?_, by simp [combinedGrad_def]⟩
    rw [combinedGrad_def, elimE_def, hLam]
    simp only [Matrix.mulVec_zero, add_zero, Pi.add_apply, Matrix.transpose_add,
      Matrix.add_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
      selectR_def, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, combinedJacobian_inl_inr, Fin.isValue, Matrix.cons_val_zero, M1, Z1]
    norm_num
end BilateralOffsetDiscrepancy

/-! ### Strict Convexity, Friction Cone, Feasibility, and Unique Global Minimizer -/

section FrictionConeSection
variable {ι_c ι_u : Type*}

/-- Three-dimensional Coulomb friction cone predicate: `λ_n ≥ 0` and
`λ_r_i^2 + λ_s_i^2 ≤ μ_i^2 * λ_n_i^2` for each contact `i`. -/
def IsFrictionConeFeasible (μ : ι_c → ℝ) (x : CombinedVar ι_c ι_u → ℝ) : Prop :=
  ∀ i : ι_c, 0 ≤ projN x i ∧ (projR x i) ^ 2 + (projS x i) ^ 2 ≤ (μ i) ^ 2 * (projN x i) ^ 2
lemma isFrictionConeFeasible_def (μ : ι_c → ℝ) (x : CombinedVar ι_c ι_u → ℝ) :
    IsFrictionConeFeasible μ x = (∀ i : ι_c, 0 ≤ projN x i ∧
      (projR x i) ^ 2 + (projS x i) ^ 2 ≤ (μ i) ^ 2 * (projN x i) ^ 2) := rfl
@[simp, grind =] lemma isFrictionConeFeasible_iff {μ : ι_c → ℝ} {x : CombinedVar ι_c ι_u → ℝ} :
    IsFrictionConeFeasible μ x ↔ ∀ i : ι_c, 0 ≤ projN x i ∧
      (projR x i) ^ 2 + (projS x i) ^ 2 ≤ (μ i) ^ 2 * (projN x i) ^ 2 := Iff.rfl

/-- Zero tangential forces with nonnegative normal forces are always friction-cone feasible. -/
theorem isFrictionConeFeasible_mkCombinedVar_zero_tangent (μ : ι_c → ℝ) {lamN : ι_c → ℝ}
    (hN : ∀ i, 0 ≤ lamN i) (lamU : ι_u → ℝ) :
    IsFrictionConeFeasible μ (mkCombinedVar lamN 0 0 lamU) := by
  intro i; refine ⟨hN i, ?_⟩
  simp only [projR_mkCombinedVar, projS_mkCombinedVar, projN_mkCombinedVar, Pi.zero_apply]
  nlinarith [sq_nonneg (μ i * lamN i)]

/-- Two-dimensional specialization: when `projS x = 0` and `∀ i, 0 ≤ μ i`, the quadratic
3D friction cone reduces to the pair of linear inequalities `-μ_i λ_n_i ≤ λ_r_i ≤ μ_i λ_n_i`. -/
theorem isFrictionConeFeasible_2d_iff {μ : ι_c → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {x : CombinedVar ι_c ι_u → ℝ} (hS : projS x = 0) : IsFrictionConeFeasible μ x ↔
      ∀ i : ι_c, 0 ≤ projN x i ∧ -(μ i * projN x i) ≤ projR x i ∧ projR x i ≤ μ i * projN x i := by
  refine forall_congr' fun i ↦ and_congr_right fun hNi ↦ ?_
  have hSi : projS x i = 0 := congrFun hS i
  rw [hSi, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, ← mul_pow, sq_le_sq,
    abs_of_nonneg (mul_nonneg (hμ i) hNi), abs_le]

/-- Frictionless contact: if `μ i = 0`, then both tangential force components vanish at `i`. -/
theorem friction_zero_of_mu_zero {μ : ι_c → ℝ} {x : CombinedVar ι_c ι_u → ℝ}
    (hx : IsFrictionConeFeasible μ x) {i : ι_c} (hμ : μ i = 0) :
    projR x i = 0 ∧ projS x i = 0 := by
  have hle := (hx i).2; rw [hμ] at hle
  have hsum : (projR x i) ^ 2 + (projS x i) ^ 2 ≤ 0 := by simpa using hle
  have hr : (projR x i) ^ 2 = 0 := by nlinarith [sq_nonneg (projR x i), sq_nonneg (projS x i)]
  have hs : (projS x i) ^ 2 = 0 := by nlinarith [sq_nonneg (projR x i), sq_nonneg (projS x i)]
  exact ⟨sq_eq_zero_iff.mp hr, sq_eq_zero_iff.mp hs⟩
end FrictionConeSection

section FeasibleSetTopologyAndConvexity
variable {ι_c ι_u : Type*} [Fintype ι_c] [Fintype ι_u]

/-- Feasible set of the reduced 3D combined QCQP: `A *ᵥ x ≥ q`, `λ_u ≥ 0`, and
`IsFrictionConeFeasible μ x`. -/
def combinedQCQPFeasibleSet (A : Matrix (ι_u ⊕ ι_c) (CombinedVar ι_c ι_u) ℝ)
    (q : ι_u ⊕ ι_c → ℝ) (μ : ι_c → ℝ) : Set (CombinedVar ι_c ι_u → ℝ) :=
  {x | (∀ i, q i ≤ (A *ᵥ x) i) ∧ (∀ i, 0 ≤ projU x i) ∧ IsFrictionConeFeasible μ x}
lemma combinedQCQPFeasibleSet_def (A : Matrix (ι_u ⊕ ι_c) (CombinedVar ι_c ι_u) ℝ)
    (q : ι_u ⊕ ι_c → ℝ) (μ : ι_c → ℝ) : combinedQCQPFeasibleSet A q μ =
      {x | (∀ i, q i ≤ (A *ᵥ x) i) ∧ (∀ i, 0 ≤ projU x i) ∧ IsFrictionConeFeasible μ x} := rfl
@[simp, grind =] lemma mem_combinedQCQPFeasibleSet_iff
    {A : Matrix (ι_u ⊕ ι_c) (CombinedVar ι_c ι_u) ℝ} {q : ι_u ⊕ ι_c → ℝ} {μ : ι_c → ℝ}
    {x : CombinedVar ι_c ι_u → ℝ} : x ∈ combinedQCQPFeasibleSet A q μ ↔
      (∀ i, q i ≤ (A *ᵥ x) i) ∧ (∀ i, 0 ≤ projU x i) ∧ IsFrictionConeFeasible μ x := Iff.rfl

private lemma continuous_mulVec_coord {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    Continuous fun x : n → ℝ ↦ (A *ᵥ x) i :=
  continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- The 3D combined QCQP feasible set is closed. -/
theorem isClosed_combinedQCQPFeasibleSet (A : Matrix (ι_u ⊕ ι_c) (CombinedVar ι_c ι_u) ℝ)
    (q : ι_u ⊕ ι_c → ℝ) (μ : ι_c → ℝ) : IsClosed (combinedQCQPFeasibleSet A q μ) := by
  have hlin : IsClosed {x : CombinedVar ι_c ι_u → ℝ | ∀ i, q i ≤ (A *ᵥ x) i} := by
    rw [show {x : CombinedVar ι_c ι_u → ℝ | ∀ i, q i ≤ (A *ᵥ x) i} =
      ⋂ i : ι_u ⊕ ι_c, {x | q i ≤ (A *ᵥ x) i} by ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_mulVec_coord A i)
  have hu : IsClosed {x : CombinedVar ι_c ι_u → ℝ | ∀ i, 0 ≤ projU x i} := by
    rw [show {x : CombinedVar ι_c ι_u → ℝ | ∀ i, 0 ≤ projU x i} =
      ⋂ i : ι_u, {x | 0 ≤ x (Sum.inr (Sum.inr i))} by ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply _)
  have hcone : IsClosed {x : CombinedVar ι_c ι_u → ℝ | IsFrictionConeFeasible μ x} := by
    rw [show {x : CombinedVar ι_c ι_u → ℝ | IsFrictionConeFeasible μ x} =
      (⋂ i : ι_c, {x | 0 ≤ x (Sum.inl (Sum.inl i))}) ∩ (⋂ i : ι_c,
        {x | (x (Sum.inl (Sum.inr i))) ^ 2 + (x (Sum.inr (Sum.inl i))) ^ 2 ≤
          (μ i) ^ 2 * (x (Sum.inl (Sum.inl i))) ^ 2}) by ext x; simp only [Set.mem_ofPred_eq,
        isFrictionConeFeasible_iff, mem_inter_iff, mem_iInter]; exact ⟨fun h ↦
        ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_iInter fun i ↦ isClosed_le (((continuous_apply (Sum.inl (Sum.inr i))).pow 2).add
        ((continuous_apply (Sum.inr (Sum.inl i))).pow 2))
        (continuous_const.mul ((continuous_apply (Sum.inl (Sum.inl i))).pow 2)))
  exact hlin.inter (hu.inter hcone)

private lemma norm2_triangle_le (r₁ s₁ r₂ s₂ : ℝ) :
    Real.sqrt ((r₁ + r₂) ^ 2 + (s₁ + s₂) ^ 2) ≤
      Real.sqrt (r₁ ^ 2 + s₁ ^ 2) + Real.sqrt (r₂ ^ 2 + s₂ ^ 2) := by
  have hcs : r₁ * r₂ + s₁ * s₂ ≤ Real.sqrt (r₁ ^ 2 + s₁ ^ 2) * Real.sqrt (r₂ ^ 2 + s₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (r₁ * s₂ - s₁ * r₂)]))
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : Real.sqrt (r₁ ^ 2 + s₁ ^ 2) ^ 2 = r₁ ^ 2 + s₁ ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (r₂ ^ 2 + s₂ ^ 2) ^ 2 = r₂ ^ 2 + s₂ ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

private lemma norm2_smul_eq {a : ℝ} (ha : 0 ≤ a) (r s : ℝ) :
    Real.sqrt ((a * r) ^ 2 + (a * s) ^ 2) = a * Real.sqrt (r ^ 2 + s ^ 2) := by
  rw [show (a * r) ^ 2 + (a * s) ^ 2 = a ^ 2 * (r ^ 2 + s ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- The 3D combined QCQP feasible set is convex whenever all friction coefficients satisfy
`0 ≤ μ i`. -/
theorem convex_combinedQCQPFeasibleSet (A : Matrix (ι_u ⊕ ι_c) (CombinedVar ι_c ι_u) ℝ)
    (q : ι_u ⊕ ι_c → ℝ) {μ : ι_c → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    Convex ℝ (combinedQCQPFeasibleSet A q μ) := by
  rintro x ⟨hxA, hxu, hxcone⟩ y ⟨hyA, hyu, hycone⟩ a b ha hb hab
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · calc q i = a * q i + b * q i := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (A *ᵥ x) i + b * (A *ᵥ y) i :=
          add_le_add (mul_le_mul_of_nonneg_left (hxA i) ha) (mul_le_mul_of_nonneg_left (hyA i) hb)
      _ = (A *ᵥ (a • x + b • y)) i := by simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  · simp only [projU_add, projU_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hxu i)) (mul_nonneg hb (hyu i))
  · have hN : 0 ≤ projN (a • x + b • y) i := by
      simp only [projN_add, projN_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hxcone i).1) (mul_nonneg hb (hycone i).1)
    have hxs : Real.sqrt ((projR x i) ^ 2 + (projS x i) ^ 2) ≤ μ i * projN x i := by
      rw [Real.sqrt_le_left (mul_nonneg (hμ i) (hxcone i).1), mul_pow]; exact (hxcone i).2
    have hys : Real.sqrt ((projR y i) ^ 2 + (projS y i) ^ 2) ≤ μ i * projN y i := by
      rw [Real.sqrt_le_left (mul_nonneg (hμ i) (hycone i).1), mul_pow]; exact (hycone i).2
    have htri : Real.sqrt ((projR (a • x + b • y) i) ^ 2 + (projS (a • x + b • y) i) ^ 2) ≤
        μ i * projN (a • x + b • y) i := by
      simp only [projR_add, projR_smul, projS_add, projS_smul, projN_add, projN_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc Real.sqrt ((a * projR x i + b * projR y i) ^ 2 + (a * projS x i + b * projS y i) ^ 2)
          ≤ Real.sqrt ((a * projR x i) ^ 2 + (a * projS x i) ^ 2) +
              Real.sqrt ((b * projR y i) ^ 2 + (b * projS y i) ^ 2) := norm2_triangle_le _ _ _ _
        _ = a * Real.sqrt ((projR x i) ^ 2 + (projS x i) ^ 2) + b * Real.sqrt
              ((projR y i) ^ 2 + (projS y i) ^ 2) := by rw [norm2_smul_eq ha, norm2_smul_eq hb]
        _ ≤ a * (μ i * projN x i) + b * (μ i * projN y i) :=
            add_le_add (mul_le_mul_of_nonneg_left hxs ha) (mul_le_mul_of_nonneg_left hys hb)
        _ = μ i * (a * projN x i + b * projN y i) := by ring
    exact ⟨hN, by
      have hsq := (Real.sqrt_le_left (mul_nonneg (hμ i) hN)).mp htri; rwa [mul_pow] at hsq⟩
end FeasibleSetTopologyAndConvexity

section ConvexityAndSolvability
/-- The diagonal weight matrix `combinedDiagWeight ζ` is positive definite for every `0 < ζ`. -/
theorem posDef_combinedDiagWeight {ι_c ι_u : Type*} [DecidableEq ι_c] [DecidableEq ι_u]
    {ζ : ℝ} (hζ : 0 < ζ) :
    (combinedDiagWeight ζ : Matrix (CombinedVar ι_c ι_u) (CombinedVar ι_c ι_u) ℝ).PosDef := by
  rw [combinedDiagWeight_def, Matrix.posDef_diagonal_iff]
  rintro ((_ | _) | (_ | _)) <;> first | exact hζ | exact one_pos

/-- The reduced 3D combined QCQP Hessian `combinedHessian ζ E F` is positive definite for every
`0 < ζ` and arbitrary matrices `E, F`. -/
theorem posDef_combinedHessian {ι_c ι_u : Type*} [Fintype ι_c] [Finite ι_u]
    [DecidableEq ι_c] [DecidableEq ι_u] {ζ : ℝ} (hζ : 0 < ζ)
    (E F : Matrix ι_c (CombinedVar ι_c ι_u) ℝ) : (combinedHessian ζ E F).PosDef := by
  rw [combinedHessian_def]
  have h1 : ((selectR + E)ᵀ * (selectR + E)).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (selectR + E)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have h2 : ((selectS + F)ᵀ * (selectS + F)).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (selectS + F)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact ((posDef_combinedDiagWeight hζ).add_posSemidef h1).add_posSemidef h2

/-- The reduced 3D combined QCQP objective is strictly convex on `Set.univ` for every `0 < ζ`. -/
theorem strictConvexOn_combinedQCQPObj {ι_c ι_u : Type*} [Fintype ι_c] [Fintype ι_u]
    [DecidableEq ι_c] [DecidableEq ι_u] {ζ : ℝ} (hζ : 0 < ζ)
    (E F : Matrix ι_c (CombinedVar ι_c ι_u) ℝ) (g : CombinedVar ι_c ι_u → ℝ) :
    StrictConvexOn ℝ Set.univ (Optimization.qpObj (combinedHessian ζ E F) g) :=
  Optimization.strictConvexOn_qpObj_of_posDef (posDef_combinedHessian hζ E F) g

private lemma isPMatrix_one_add_diagonal_mul_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (1 + Matrix.diagonal s * P).IsPMatrix := by
  refine Matrix.isPMatrix_of_forall_exists_mul_mulVec_pos fun x hx ↦ ?_
  by_contra hno; push Not at hno
  have hterm : ∀ i : ι, x i ^ 2 + s i * (x i * (P *ᵥ x) i) ≤ 0 := fun i ↦ by
    have hi := hno i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal, Pi.add_apply] at hi; nlinarith
  have hzero : ∀ i : ι, s i = 0 → x i = 0 := fun i hsi ↦ by
    have hi := hterm i; rw [hsi, zero_mul, add_zero] at hi
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  have hcoord : ∀ i : ι, x i * (P *ᵥ x) i ≤ 0 := fun i ↦ by
    rcases eq_or_lt_of_le (hs i) with hsi | hsi
    · rw [hzero i hsi.symm, zero_mul]
    · have hi := hterm i; nlinarith [sq_nonneg (x i)]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hsi : 0 < s i₀ := lt_of_le_of_ne (hs i₀) fun h0 ↦ hi₀ (hzero i₀ h0.symm)
  have hlt : ∑ i : ι, x i * (P *ᵥ x) i < ∑ _i : ι, (0 : ℝ) := Finset.sum_lt_sum
    (fun i _ ↦ hcoord i) ⟨i₀, Finset.mem_univ i₀, by nlinarith [sq_pos_of_ne_zero hi₀, hterm i₀]⟩
  have hnn : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by simpa using hP.dotProduct_mulVec_nonneg x
  linarith [show x ⬝ᵥ (P *ᵥ x) < 0 from by simpa [dotProduct] using hlt]

variable {ι_v ι_b ι_u ι_c : Type*}
  [Fintype ι_v] [Fintype ι_b] [Fintype ι_u] [Fintype ι_c]
  [DecidableEq ι_v] [DecidableEq ι_b] [DecidableEq ι_u] [DecidableEq ι_c]

/-- Unconditional feasibility of the reduced 3D combined QCQP: for any positive definite `M`,
arbitrary constraint Jacobians, nonnegative diagonal stiffness/damping matrices, step size
`h ≥ 0`, friction coefficients `μ`, and arbitrary right-hand side `q`, there exists
a feasible point with zero tangential forces (`projR x = 0`, `projS x = 0`). -/
theorem combinedQCQP_feasible {M : Matrix ι_v ι_v ℝ} (hM : M.PosDef)
    (G_b : Matrix ι_b ι_v ℝ) (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ)
    {k_b b_b : ι_b → ℝ} (hkb : ∀ i, 0 ≤ k_b i) (hbb : ∀ i, 0 ≤ b_b i)
    {k_u b_u : ι_u → ℝ} (hku : ∀ i, 0 ≤ k_u i) (hbu : ∀ i, 0 ≤ b_u i)
    {k_n b_n : ι_c → ℝ} (hkn : ∀ i, 0 ≤ k_n i) (hbn : ∀ i, 0 ≤ b_n i)
    {h : ℝ} (hh : 0 ≤ h) (q : ι_u ⊕ ι_c → ℝ) (μ : ι_c → ℝ) :
    ∃ x ∈ combinedQCQPFeasibleSet
      (combinedConstraintMatrix M G_b G_n G_r G_s G_u (Matrix.diagonal k_b) (Matrix.diagonal b_b)
        (Matrix.diagonal k_u) (Matrix.diagonal b_u) (Matrix.diagonal k_n) (Matrix.diagonal b_n) h)
      q μ, projR x = 0 ∧ projS x = 0 := by
  set Λ := bilateralElimLambda M G_b (Matrix.diagonal k_b) (Matrix.diagonal b_b) h
  have hΛ : Λ.PosDef := posDef_bilateralElimLambda hM G_b hkb hbb hh
  let G_un : Matrix (ι_u ⊕ ι_c) ι_v ℝ := Matrix.of fun r j ↦
    match r with | Sum.inl i => G_u i j | Sum.inr i => G_n i j
  let s : ι_u ⊕ ι_c → ℝ := fun
    | Sum.inl i => h ^ 2 * k_u i + h * b_u i | Sum.inr i => h ^ 2 * k_n i + h * b_n i
  have hs : ∀ r, 0 ≤ s r := fun r ↦ by
    rcases r with i | i
    · dsimp [s]; positivity [hku i, hbu i]
    · dsimp [s]; positivity [hkn i, hbn i]
  let A_un : Matrix (ι_u ⊕ ι_c) (ι_u ⊕ ι_c) ℝ := 1 + Matrix.diagonal s * (G_un * Λ * G_unᵀ)
  obtain ⟨w, hw1, hAw1⟩ := (isPMatrix_one_add_diagonal_mul_posSemidef hs
    (posSemidef_mul_posDef_transpose hΛ G_un)).exists_pos_mulVec_pos
  let t : ℝ := ∑ r : ι_u ⊕ ι_c, max 0 (q r)
  have ht_nn : 0 ≤ t := Finset.sum_nonneg fun r _ ↦ le_max_left 0 (q r)
  have hq_le_t : ∀ r : ι_u ⊕ ι_c, q r ≤ t := fun r ↦ (le_max_right 0 (q r)).trans <|
    Finset.single_le_sum (f := fun j : ι_u ⊕ ι_c ↦ max 0 (q j))
      (fun j _ ↦ le_max_left 0 (q j)) (Finset.mem_univ r)
  let x : CombinedVar ι_c ι_u → ℝ :=
    mkCombinedVar (fun i ↦ t * w (Sum.inr i)) 0 0 (fun i ↦ t * w (Sum.inl i))
  have hGstar_x : (combinedJacobian G_n G_r G_s G_u)ᵀ *ᵥ x = G_unᵀ *ᵥ (t • w) := by
    rw [combinedJacobian_transpose_mulVec]; simp only [x, projN_mkCombinedVar, projR_mkCombinedVar,
      projS_mkCombinedVar, projU_mkCombinedVar, Matrix.mulVec_zero, add_zero]
    ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, G_un, Matrix.of_apply]; ring
  have hmul_step : ∀ r : ι_u ⊕ ι_c,
      t * (A_un *ᵥ w) r = t * w r + s r * ((G_un * Λ * G_unᵀ) *ᵥ (t • w)) r := fun r ↦ by
    have h1 : (A_un *ᵥ (t • w)) r = t * (A_un *ᵥ w) r := by rw [Matrix.mulVec_smul]; rfl
    rw [← h1]; simp only [A_un, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hA_eq : ∀ r : ι_u ⊕ ι_c,
      (combinedConstraintMatrix M G_b G_n G_r G_s G_u (Matrix.diagonal k_b) (Matrix.diagonal b_b)
        (Matrix.diagonal k_u) (Matrix.diagonal b_u) (Matrix.diagonal k_n) (Matrix.diagonal b_n) h
        *ᵥ x) r = t * (A_un *ᵥ w) r := by
    have hproj_u : ∀ i : ι_u,
        (G_u *ᵥ (Λ *ᵥ (G_unᵀ *ᵥ (t • w)))) i = ((G_un * Λ * G_unᵀ) *ᵥ (t • w)) (Sum.inl i) := by
      intro i; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, G_un]
    have hproj_n : ∀ i : ι_c,
        (G_n *ᵥ (Λ *ᵥ (G_unᵀ *ᵥ (t • w)))) i = ((G_un * Λ * G_unᵀ) *ᵥ (t • w)) (Sum.inr i) := by
      intro i; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, G_un]
    rintro (i | i)
    · rw [hmul_step (Sum.inl i), combinedConstraintMatrix_mulVec_inl]
      rw [← hproj_u i, (combined_diag_stiffness hku hbu hh).1,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hGstar_x]
      simp only [Matrix.mulVec_diagonal, x, projU_mkCombinedVar, s]; ring
    · rw [hmul_step (Sum.inr i), combinedConstraintMatrix_mulVec_inr]
      rw [← hproj_n i, (combined_diag_stiffness hkn hbn hh).1,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hGstar_x]
      simp only [Matrix.mulVec_diagonal, x, projN_mkCombinedVar, s]; ring
  refine ⟨x, ⟨fun r ↦ ?_, fun i ↦ ?_, ?_⟩, rfl, rfl⟩
  · rw [hA_eq r]; calc q r ≤ t := hq_le_t r
      _ = t * 1 := (mul_one t).symm
      _ ≤ t * (A_un *ᵥ w) r := mul_le_mul_of_nonneg_left (hAw1 r) ht_nn
  · exact mul_nonneg ht_nn (by linarith [hw1 (Sum.inl i)])
  · exact isFrictionConeFeasible_mkCombinedVar_zero_tangent μ
      (fun i ↦ mul_nonneg ht_nn (by linarith [hw1 (Sum.inr i)])) _

/-- Existence and uniqueness of the global minimizer of the reduced 3D combined QCQP for every
`0 < ζ` and all standing physical positivity/nonnegativity assumptions. -/
theorem existsUnique_combinedQCQPOpt {ζ : ℝ} (hζ : 0 < ζ)
    (E F : Matrix ι_c (CombinedVar ι_c ι_u) ℝ) (g : CombinedVar ι_c ι_u → ℝ)
    {M : Matrix ι_v ι_v ℝ} (hM : M.PosDef) (G_b : Matrix ι_b ι_v ℝ)
    (G_n G_r G_s : Matrix ι_c ι_v ℝ) (G_u : Matrix ι_u ι_v ℝ) {k_b b_b : ι_b → ℝ}
    (hkb : ∀ i, 0 ≤ k_b i) (hbb : ∀ i, 0 ≤ b_b i) {k_u b_u : ι_u → ℝ} (hku : ∀ i, 0 ≤ k_u i)
    (hbu : ∀ i, 0 ≤ b_u i) {k_n b_n : ι_c → ℝ} (hkn : ∀ i, 0 ≤ k_n i) (hbn : ∀ i, 0 ≤ b_n i)
    {h : ℝ} (hh : 0 ≤ h) (q : ι_u ⊕ ι_c → ℝ) {μ : ι_c → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    let A := combinedConstraintMatrix M G_b G_n G_r G_s G_u (Matrix.diagonal k_b)
      (Matrix.diagonal b_b) (Matrix.diagonal k_u) (Matrix.diagonal b_u)
      (Matrix.diagonal k_n) (Matrix.diagonal b_n) h
    ∃! xStar : CombinedVar ι_c ι_u → ℝ, xStar ∈ combinedQCQPFeasibleSet A q μ ∧
      IsMinOn (Optimization.qpObj (combinedHessian ζ E F) g)
        (combinedQCQPFeasibleSet A q μ) xStar := by
  intro A
  obtain ⟨x₀, hx₀, _, _⟩ :=
    combinedQCQP_feasible hM G_b G_n G_r G_s G_u hkb hbb hku hbu hkn hbn hh q μ
  let obj := Optimization.qpObj (combinedHessian ζ E F) g
  let S : Set (CombinedVar ι_c ι_u → ℝ) :=
    combinedQCQPFeasibleSet A q μ ∩ {x | obj x ≤ obj x₀}
  have hS_compact : IsCompact S := (Optimization.isCompact_qpSublevel_of_posDef
    (posDef_combinedHessian hζ E F) g _).inter_left (isClosed_combinedQCQPFeasibleSet A q μ)
  obtain ⟨xStar, hxStarS, hminS⟩ := hS_compact.exists_isMinOn
    (⟨x₀, hx₀, show obj x₀ ≤ obj x₀ from le_rfl⟩)
    (Optimization.continuous_qpObj (combinedHessian ζ E F) g).continuousOn
  have hxStar_min : IsMinOn obj (combinedQCQPFeasibleSet A q μ) xStar := fun y hy ↦ by
    by_cases hle : obj y ≤ obj x₀
    · exact hminS ⟨hy, hle⟩
    · push Not at hle; exact (show obj xStar ≤ obj x₀ from hxStarS.2).trans hle.le
  refine ⟨xStar, ⟨hxStarS.1, hxStar_min⟩, fun y ⟨hy_feas, hy_min⟩ ↦ ?_⟩
  by_contra hne
  have hm_feas : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar ∈ combinedQCQPFeasibleSet A q μ :=
    convex_combinedQCQPFeasibleSet A q hμ hy_feas hxStarS.1 (by norm_num) (by norm_num)
      (by norm_num)
  have hlt : obj ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar) <
      (1 / 2 : ℝ) * obj y + (1 / 2 : ℝ) * obj xStar := by
    simpa [smul_eq_mul] using (strictConvexOn_combinedQCQPObj hζ E F g).2 (Set.mem_univ y)
      (Set.mem_univ xStar) hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
  have heq : obj y = obj xStar := le_antisymm (hy_min hxStarS.1) (hxStar_min hy_feas)
  have hle_m : obj xStar ≤ obj ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar) := hxStar_min hm_feas
  linarith

/-- Non-uniform feasibility witness for the 3D combined QCQP: on a 2-DOF system with `M = I_2`,
full-row-rank `G_n = [[1, 0], [-3, 1]]` (`det G_n = 1`), `G_b = G_u = [0, 1]`, unit diagonal
stiffness `K = I`, zero damping `B = 0`, `h = 1`, `μ = ![1, 1]`, and `q = Sum.elim ![0] ![1, 0]`,
every uniform ray `λ_n = t · 1, λ_u = t · 1, λ_r = λ_s = 0` (`t ≥ 0`) violates row `Sum.inr 0`
since `(A *ᵥ x) (Sum.inr 0) = -t < 1`, whereas `mkCombinedVar ![3, 1] 0 0 ![1]` is feasible. -/
theorem exists_uniform_ray_infeasible_combinedQCQP :
    ∃ (G_b : Matrix (Fin 1) (Fin 2) ℝ) (G_n G_r G_s : Matrix (Fin 2) (Fin 2) ℝ)
      (G_u : Matrix (Fin 1) (Fin 2) ℝ) (q : Fin 1 ⊕ Fin 2 → ℝ) (μ : Fin 2 → ℝ)
      (x_good : CombinedVar (Fin 2) (Fin 1) → ℝ),
      Function.Injective G_nᵀ.mulVec ∧
      let M : Matrix (Fin 2) (Fin 2) ℝ := 1
      (G_n * M⁻¹ * G_nᵀ).PosDef ∧
      let A := combinedConstraintMatrix M G_b G_n G_r G_s G_u 1 0 1 0 1 0 1
      (∀ t : ℝ, 0 ≤ t →
        mkCombinedVar (fun _ ↦ t) 0 0 (fun _ ↦ t) ∉ combinedQCQPFeasibleSet A q μ) ∧
      x_good ∈ combinedQCQPFeasibleSet A q μ := by
  let G_b : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  let G_n : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => -3 | 1, 1 => 1
  let q : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim ![0] ![1, 0]
  let μ : Fin 2 → ℝ := ![1, 1]
  let x_good : CombinedVar (Fin 2) (Fin 1) → ℝ := mkCombinedVar ![3, 1] 0 0 ![1]
  have hG_inj : Function.Injective G_nᵀ.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose,
      Matrix.det_fin_two]
    simp only [G_n, Matrix.of_apply]; norm_num
  have hW_pd : (G_n * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * G_nᵀ).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).inv.conjTranspose_mul_mul_same
        hG_inj
  have hLam : bilateralElimLambda (1 : Matrix (Fin 2) (Fin 2) ℝ) G_b 1 0 1 =
      Matrix.diagonal ![1, 1 / 2] := by
    have h1d : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
      ext i j; simp
    have h0d : (0 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ (0 : ℝ)) := by
      ext i j; simp
    rw [h1d, h0d, bilateralElimLambda_eq_inv Matrix.PosDef.one G_b (fun _ ↦ by norm_num)
      (fun _ ↦ le_rfl) (by norm_num)]
    have hmat : (1 : Matrix (Fin 2) (Fin 2) ℝ) + G_bᵀ * ((1 : ℝ) ^ 2 •
        Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) +
        (1 : ℝ) • Matrix.diagonal (fun _ : Fin 1 ↦ (0 : ℝ))) * G_b = Matrix.diagonal ![1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G_b, Matrix.mul_apply]; norm_num
    rw [hmat]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hA_eval : ∀ (lamN : Fin 2 → ℝ) (lamU : Fin 1 → ℝ),
      let A := combinedConstraintMatrix 1 G_b G_n 0 0 G_b 1 0 1 0 1 0 1
      let x := mkCombinedVar lamN 0 0 lamU
      (A *ᵥ x) (Sum.inl 0) = lamN 1 / 2 + 3 * lamU 0 / 2 ∧
      (A *ᵥ x) (Sum.inr 0) = 2 * lamN 0 - 3 * lamN 1 ∧
      (A *ᵥ x) (Sum.inr 1) = -3 * lamN 0 + (21 / 2) * lamN 1 + lamU 0 / 2 := by
    intro lamN lamU
    refine ⟨?_, ?_⟩ <;> [rw [combinedConstraintMatrix_mulVec_inl];
      (constructor <;> rw [combinedConstraintMatrix_mulVec_inr])] <;>
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, combinedJacobian_transpose_mulVec,
          projR_mkCombinedVar, projS_mkCombinedVar, projN_mkCombinedVar, projU_mkCombinedVar, hLam]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, G_b, G_n]; ring
  refine ⟨G_b, G_n, 0, 0, G_b, q, μ, x_good, hG_inj, hW_pd, ?_, ?_⟩
  · intro t ht hmem
    have h0 := (mem_combinedQCQPFeasibleSet_iff.mp hmem).1 (Sum.inr 0)
    rw [(hA_eval (fun _ ↦ t) (fun _ ↦ t)).2.1] at h0
    have hq0 : q (Sum.inr 0) = 1 := rfl
    linarith
  · rw [mem_combinedQCQPFeasibleSet_iff]
    refine ⟨?_, fun i ↦ by fin_cases i; norm_num [x_good],
      isFrictionConeFeasible_mkCombinedVar_zero_tangent μ
        (fun i ↦ by fin_cases i <;> norm_num) _⟩
    rintro (i | i) <;> fin_cases i
    · dsimp; rw [(hA_eval ![3, 1] ![1]).1]; norm_num [q]
    · dsimp; rw [(hA_eval ![3, 1] ![1]).2.1]; norm_num [q]
    · dsimp; rw [(hA_eval ![3, 1] ![1]).2.2]; norm_num [q]
end ConvexityAndSolvability

/-! ### Hertzian Contact Model, Block-Sparsity Bounds, and Concrete 3D Witness -/

section ModelsAndWitness
/-- Hertzian contact force law `f = E* * √(r * d^3)` for effective modulus `E_star`,
sphere radius `r`, and indentation depth `d`. -/
noncomputable def hertzianForce (E_star r d : ℝ) : ℝ := E_star * Real.sqrt (r * d ^ 3)
lemma hertzianForce_def (E_star r d : ℝ) :
    hertzianForce E_star r d = E_star * Real.sqrt (r * d ^ 3) := rfl
@[simp, grind =] lemma hertzianForce_zero_depth (E_star r : ℝ) : hertzianForce E_star r 0 = 0 := by
  simp [hertzianForce_def]
@[simp, grind =] lemma hertzianForce_zero_radius (E_star d : ℝ) :
    hertzianForce E_star 0 d = 0 := by simp [hertzianForce_def]

/-- Factorization of the Hertzian contact force into pseudo-stiffness `E* * √r` times
nonlinear deformation `d^(3/2)` for `0 ≤ r` and `0 ≤ d`. -/
theorem hertzianForce_eq_stiffness_mul_rpow (E_star : ℝ) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (E_star * Real.sqrt r) * d ^ (3 / 2 : ℝ) = hertzianForce E_star r d := by
  rw [hertzianForce_def, Real.sqrt_mul hr, mul_assoc]; congr 1
  have hpow : d ^ (3 / 2 : ℝ) = Real.sqrt (d ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast d 3, ← Real.rpow_mul hd]; norm_num
  rw [hpow]

/-- Steel-on-rigid-foot Hertzian pseudo-stiffness benchmark: `E* = 10^11` and `r = 1/100`
yield `E* * √r = 10^10`. -/
theorem hertzian_steel_benchmark :
    (10 : ℝ) ^ 11 * Real.sqrt (1 / 100 : ℝ) = (10 : ℝ) ^ 10 := by
  have hsqrt : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  rw [hsqrt]; norm_num

/-- Block-sparsity upper bound for a `3m × 3m` matrix indexed by `Fin m × Fin 3`: if each
block row `i : Fin m` has at most `k` block columns `j : Fin m` containing any nonzero entry
in the `(i, j)` `3 × 3` block, then the total number of nonzero entries is at most `9 * k * m`. -/
theorem card_nonzero_block3_le {m k : ℕ} (H : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℝ)
    (hrow : ∀ i : Fin m,
      (Finset.univ.filter fun j : Fin m ↦ ∃ a b : Fin 3, H (i, a) (j, b) ≠ 0).card ≤ k) :
    (Finset.univ.filter fun p : (Fin m × Fin 3) × (Fin m × Fin 3) ↦ H p.1 p.2 ≠ 0).card ≤
      9 * k * m := by classical
  let nz := Finset.univ.filter fun p : (Fin m × Fin 3) × (Fin m × Fin 3) ↦ H p.1 p.2 ≠ 0
  let supp : Fin m → Finset (Fin m) := fun i ↦
    Finset.univ.filter fun j : Fin m ↦ ∃ a b : Fin 3, H (i, a) (j, b) ≠ 0
  let blk : Fin m → Fin m → Finset ((Fin m × Fin 3) × (Fin m × Fin 3)) := fun i j ↦
    (Finset.univ : Finset (Fin 3)).biUnion fun a ↦
      (Finset.univ : Finset (Fin 3)).image fun b ↦ ((i, a), (j, b))
  let B := Finset.univ.biUnion fun i : Fin m ↦ (supp i).biUnion fun j : Fin m ↦ blk i j
  have hsub : nz ⊆ B := fun ⟨⟨i, a⟩, ⟨j, b⟩⟩ hp ↦ by
    simp only [B, blk, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
    exact ⟨i, j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨a, b, (Finset.mem_filter.mp hp).2⟩⟩,
      a, b, rfl⟩
  have hblk : ∀ i j, (blk i j).card ≤ 9 := fun i j ↦ Finset.card_biUnion_le.trans <| by
    calc ∑ _a : Fin 3, ((Finset.univ : Finset (Fin 3)).image fun b ↦ ((i, _a), (j, b))).card
        ≤ ∑ _a : Fin 3, (Finset.univ : Finset (Fin 3)).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = 9 := by simp
  calc nz.card ≤ B.card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin m, ((supp i).biUnion (blk i)).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin m, ∑ j ∈ supp i, (blk i j).card := Finset.sum_le_sum fun i _ ↦
        Finset.card_biUnion_le
    _ ≤ ∑ i : Fin m, ∑ _j ∈ supp i, 9 := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
        fun j _ ↦ hblk i j
    _ = ∑ i : Fin m, (supp i).card * 9 := by simp
    _ ≤ ∑ _i : Fin m, k * 9 := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right 9 (hrow i)
    _ = 9 * k * m := by simp [Nat.mul_comm]

/-- Sphere-stack sparsity corollary: when each sphere contacts at most `2` others, the `3m × 3m`
Hessian has at most `18 * m` nonzero entries out of `9 * m ^ 2` total entries. -/
theorem card_nonzero_block3_stack_le {m : ℕ} (H : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℝ)
    (hrow : ∀ i : Fin m,
      (Finset.univ.filter fun j : Fin m ↦ ∃ a b : Fin 3, H (i, a) (j, b) ≠ 0).card ≤ 2) :
    (Finset.univ.filter fun p : (Fin m × Fin 3) × (Fin m × Fin 3) ↦ H p.1 p.2 ≠ 0).card ≤
      18 * m ∧ Fintype.card ((Fin m × Fin 3) × (Fin m × Fin 3)) = 9 * m ^ 2 :=
  ⟨by simpa using card_nonzero_block3_le H hrow, by simp [Fintype.card_prod]; ring⟩

/-- Concrete non-degenerate 3D combined QCQP witness with `ι_v = Fin 2`, `ι_b = Fin 1`,
`ι_u = Fin 1`, `ι_c = Fin 1`, `M = 1`, `ζ = 10`, `μ = ![1/2]`, `h = 1/10`, and nonzero
Jacobians, stiffnesses, and dampings, proving existence and uniqueness of the global minimizer. -/
theorem exists_combinedQCQP_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G_b : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let G_u : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
    let G_n : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 1
    let G_r : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
    let G_s : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 2 else 0
    let k_b : Fin 1 → ℝ := ![2]; let b_b : Fin 1 → ℝ := ![1]
    let k_u : Fin 1 → ℝ := ![3]; let b_u : Fin 1 → ℝ := ![1]
    let k_n : Fin 1 → ℝ := ![4]; let b_n : Fin 1 → ℝ := ![1]
    let k_r : Fin 1 → ℝ := ![1]; let b_r : Fin 1 → ℝ := ![2]
    let k_s : Fin 1 → ℝ := ![1]; let b_s : Fin 1 → ℝ := ![2]
    let E := elimE M G_b G_n G_r G_s G_u (Matrix.diagonal k_b) (Matrix.diagonal b_b)
      (Matrix.diagonal k_r) (Matrix.diagonal b_r) (1 / 10 : ℝ)
    let F := elimF M G_b G_n G_r G_s G_u (Matrix.diagonal k_b) (Matrix.diagonal b_b)
      (Matrix.diagonal k_s) (Matrix.diagonal b_s) (1 / 10 : ℝ)
    let g := combinedGrad E F ![1] ![-1]
    let A := combinedConstraintMatrix M G_b G_n G_r G_s G_u (Matrix.diagonal k_b)
      (Matrix.diagonal b_b) (Matrix.diagonal k_u) (Matrix.diagonal b_u)
      (Matrix.diagonal k_n) (Matrix.diagonal b_n) (1 / 10 : ℝ)
    let q : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![2]
    ∃! xStar : CombinedVar (Fin 1) (Fin 1) → ℝ, xStar ∈ combinedQCQPFeasibleSet A q ![1 / 2] ∧
      IsMinOn (Optimization.qpObj (combinedHessian 10 E F) g)
        (combinedQCQPFeasibleSet A q ![1 / 2]) xStar := by
  dsimp only; exact existsUnique_combinedQCQPOpt (by norm_num : (0 : ℝ) < 10) _ _ _
    Matrix.PosDef.one _ _ _ _ _ (fun i ↦ by fin_cases i; norm_num)
    (fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i; norm_num)
    (fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i; norm_num)
    (fun i ↦ by fin_cases i; norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 10) _
    (fun i ↦ by fin_cases i; norm_num)

end ModelsAndWitness
end Papers.arxiv_1905_10828

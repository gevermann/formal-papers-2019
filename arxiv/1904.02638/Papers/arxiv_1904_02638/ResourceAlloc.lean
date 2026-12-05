/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
César A. Uribe, Hoi-To Wai, and Mahnoosh Alizadeh, "Resilient Distributed Optimization Algorithms
for Resource Allocation", arXiv:1904.02638v2, https://arxiv.org/abs/1904.02638v2. Original paper
copyright (c) 2019 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.MonotoneOperator.PerturbedProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Multi-Agent Resource Allocation and Primal-Dual Distributed Optimization

Formalization of Sections 1 and 2 of Uribe, Wai, and Alizadeh, "Resilient Distributed Optimization
Algorithms for Resource Allocation" (`arXiv:1904.02638v2`, `cdc_final_arxiv.tex`):

1. **Multi-agent resource allocation problem** (Eqs. (1)–(2)):
   `avgParam`, `totalUtility`, `IsFeasibleAlloc`, `IsOptimalAlloc`, and
   `IsCompactZeroMemDiamLe` on `EuclideanSpace ℝ (Fin d)` and
   `PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))`.
2. **Regularized Lagrangian and saddle-point operator** (Eq. (P), Eq. (3), Eqs. (5)–(7)):
   `resourceLagrangian`, `regResourceLagrangian`, partial Fréchet derivatives matching Eqs. (5)
   and (6), `(υ / N)`-strong convexity in the primal variables and `υ`-strong concavity in the dual
   variables, `(υ / N)`-strong monotonicity of the primal-dual operator `pddraOp`, and unique
   saddle-point existence.
3. **Primal-dual distributed resource allocation (PD-DRA, Algorithm 1, Eq. (4), Fact 1, Eq. (8))**:
   coordinatewise projections on `primalProductSet` and `dualNonnegSet`, equivalence of the
   PD-DRA iteration `pddraStep` / `pddraIter` with `Optimization.metricProj` on `saddleSet`, and
   linear convergence `fact1_pddra_contraction` / `fact1_pddra_contraction_opt` (with `μ = υ / N`,
   recovering the `1 - 2γυ + γ^2 L_Φ^2` and `1 - υ^2 / L_Φ^2` rates when `N = 1`).

## Main declarations

- `Papers.arxiv_1904_02638.avgParam`, `totalUtility`, `IsFeasibleAlloc`,
  `IsOptimalAlloc`, `IsCompactZeroMemDiamLe`.
- `Papers.arxiv_1904_02638.primalProductSet`, `dualNonnegSet`, `resourceLagrangian`,
  `regResourceLagrangian`, `regResourceGradTheta`, `regResourceGradLambda`, `pddraOp`.
- `Papers.arxiv_1904_02638.hasFDerivAt_regResourceLagrangian_primal`,
  `hasFDerivAt_regResourceLagrangian_dual`, `strongConvexOn_regResourceLagrangian_primal`,
  `strongConvexOn_regResourceLagrangian_dual`, `isStronglyMonotoneOperatorOn_pddraOp`,
  `existsUnique_saddlePoint_regResourceLagrangian`.
- `Papers.arxiv_1904_02638.pddraPrimalStep`, `pddraDualStep`, `pddraStep`,
  `pddraIter`, `metricProj_primalProductSet`, `metricProj_dualNonnegSet`,
  `pddraStep_eq_metricProj`, `fact1_pddra_contraction`, `fact1_pddra_contraction_opt`,
  `fact1_pddra_contraction_fin_one`.

## Source correspondence

From `cdc_final_arxiv.tex` (`arXiv:1904.02638v2`):

- Section 1 (Eqs. (1)–(2)): `avgParam`, `totalUtility`,
  `IsFeasibleAlloc`, `IsOptimalAlloc`, `IsCompactZeroMemDiamLe`.
- Section 2 (Eq. (P), Eqs. (3)–(7), Algorithm 1): `resourceLagrangian`, `regResourceLagrangian`,
  `regResourceGradTheta`, `regResourceGradLambda`, `pddraOp`, `pddraPrimalStep`, `pddraDualStep`,
  `pddraStep`, `pddraIter`.
- Fact 1 (Eq. (8), Koshal–Nedić–Shanbhag Theorem 3.5): `fact1_pddra_contraction`,
  `fact1_pddra_contraction_opt`, `fact1_pddra_contraction_fin_one`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `ErrataWitnesses.lean` for the `υ` vs `υ / N`
strong-monotonicity modulus scaling in Fact 1 when `N ≥ 2` and the sign of `-∇_λ L_υ` in `Φ`.
-/

public section

open Filter Set
open scoped InnerProductSpace

namespace Papers.arxiv_1904_02638

section ProblemSetup

/-- Average parameter vector `(1 / N) • ∑ i : Fin N, θ i` over all `N` agents (`0` if `N = 0`). -/
@[expose] noncomputable def avgParam {N d : ℕ}
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ i : Fin N, θ i

/-- Definitional unfolding of `avgParam`. -/
lemma avgParam_def {N d : ℕ} (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) :
    avgParam θ = (1 / (N : ℝ)) • ∑ i : Fin N, θ i :=
  rfl

/-- Average parameter vector as a continuous linear map on `PiLp 2`. -/
@[expose] noncomputable def avgParamCLM (N d : ℕ) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ i : Fin N, PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i

/-- Evaluation of `avgParamCLM` coincides with `avgParam`. -/
@[simp, grind =]
lemma avgParamCLM_apply {N d : ℕ} (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) :
    avgParamCLM N d θ = avgParam θ := by
  simp [avgParamCLM, avgParam_def, PiLp.proj_apply]

/-- Average objective utility `(1 / N) * ∑ i : Fin N, U i (θ i)` in `\eqref{eq:const}`. -/
@[expose] noncomputable def totalUtility {N d : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, U i (θ i)

/-- Definitional unfolding of `totalUtility`. -/
lemma totalUtility_def {N d : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) :
    totalUtility U θ = (1 / (N : ℝ)) * ∑ i : Fin N, U i (θ i) :=
  rfl

/-- Feasibility for the resource allocation problem `\eqref{eq:const}`: `θ i ∈ C i` for every
agent `i` and `g t (avgParam θ) ≤ 0` for every constraint `t`. -/
@[expose] def IsFeasibleAlloc {N d T : ℕ}
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i : Fin N, θ i ∈ C i) ∧ ∀ t : Fin T, g t (avgParam θ) ≤ 0

/-- Definitional unfolding of `IsFeasibleAlloc`. -/
lemma isFeasibleAlloc_def {N d T : ℕ} (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) :
    IsFeasibleAlloc C g θ = ((∀ i : Fin N, θ i ∈ C i) ∧ ∀ t : Fin T, g t (avgParam θ) ≤ 0) :=
  rfl

/-- Optimality of `θStar` for `\eqref{eq:const}`. -/
@[expose] def IsOptimalAlloc {N d T : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (θStar : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFeasibleAlloc C g θStar ∧
    ∀ θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)),
      IsFeasibleAlloc C g θ → totalUtility U θStar ≤ totalUtility U θ

/-- Compactness, convexity, origin membership `0 ∈ C`, and diameter bound `≤ R` from
`\eqref{eq:Rbd}`. -/
@[expose] def IsCompactZeroMemDiamLe {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) :
    Prop :=
  IsCompact C ∧ Convex ℝ C ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ C ∧
    ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ R

/-- Every element of a set satisfying `IsCompactZeroMemDiamLe C R` has norm at most `R`. -/
theorem norm_le_of_isCompactZeroMemDiamLe {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hC : IsCompactZeroMemDiamLe C R) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ C) :
    ‖x‖ ≤ R := by
  simpa only [sub_zero] using hC.2.2.2 x hx 0 hC.2.2.1

/-- The diameter bound in `IsCompactZeroMemDiamLe C R` implies `0 ≤ R`. -/
theorem nonneg_of_isCompactZeroMemDiamLe {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hC : IsCompactZeroMemDiamLe C R) : 0 ≤ R := by
  simpa using hC.2.2.2 0 hC.2.2.1 0 hC.2.2.1

end ProblemSetup

section ConstraintSetsAndProjections

/-- Cartesian product constraint set `{θ | ∀ i, θ i ∈ C i}` in `PiLp 2`. -/
@[expose] def primalProductSet {ι : Type*} {d : ℕ}
    (C : ι → Set (EuclideanSpace ℝ (Fin d))) :
    Set (PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin d))) :=
  {θ | ∀ i : ι, θ i ∈ C i}

/-- Membership characterization for `primalProductSet`. -/
@[simp, grind =]
lemma mem_primalProductSet_iff {ι : Type*} {d : ℕ}
    {C : ι → Set (EuclideanSpace ℝ (Fin d))}
    {θ : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin d))} :
    θ ∈ primalProductSet C ↔ ∀ i : ι, θ i ∈ C i :=
  Iff.rfl

/-- Nonemptiness of `primalProductSet C` when each `C i` is nonempty. -/
theorem nonempty_primalProductSet {ι : Type*} {d : ℕ}
    {C : ι → Set (EuclideanSpace ℝ (Fin d))} (hC : ∀ i, (C i).Nonempty) :
    (primalProductSet C).Nonempty :=
  ⟨WithLp.toLp 2 (fun i ↦ (hC i).some), fun i ↦ (hC i).some_mem⟩

/-- Closedness of `primalProductSet C` when each `C i` is closed. -/
theorem isClosed_primalProductSet {ι : Type*} {d : ℕ}
    {C : ι → Set (EuclideanSpace ℝ (Fin d))} (hC : ∀ i, IsClosed (C i)) :
    IsClosed (primalProductSet C) := by
  rw [show primalProductSet C = ⋂ i : ι, {θ | θ i ∈ C i} by ext θ; simp]
  exact isClosed_iInter fun i ↦ (hC i).preimage (PiLp.continuous_apply 2 _ i)

/-- Convexity of `primalProductSet C` when each `C i` is convex. -/
theorem convex_primalProductSet {ι : Type*} {d : ℕ}
    {C : ι → Set (EuclideanSpace ℝ (Fin d))} (hC : ∀ i, Convex ℝ (C i)) :
    Convex ℝ (primalProductSet C) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ hC i (hx i) (hy i) ha hb hab

/-- Coordinatewise splitting of `Optimization.metricProj` on `primalProductSet C`. -/
theorem metricProj_primalProductSet {ι : Type*} [Fintype ι] {d : ℕ}
    {C : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hcv : ∀ i, Convex ℝ (C i))
    (θ : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin d))) :
    Optimization.metricProj (primalProductSet C) θ =
      WithLp.toLp 2 (fun i ↦ Optimization.metricProj (C i) (θ i)) := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_primalProductSet hne)
    (isClosed_primalProductSet hcl) (convex_primalProductSet hcv)]
  refine ⟨fun i ↦ Optimization.metricProj_mem (hne i) (hcl i) (hcv i) (θ i), fun w hw ↦ ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simpa only [PiLp.sub_apply, WithLp.ofLp_toLp] using
    Optimization.inner_sub_metricProj_le_zero (hne i) (hcl i) (hcv i) (θ i) (hw i)

/-- Nonnegative dual orthant `ℝ_+^T` in `EuclideanSpace ℝ (Fin T)`. -/
@[expose] def dualNonnegSet (T : ℕ) : Set (EuclideanSpace ℝ (Fin T)) :=
  {lam | ∀ t : Fin T, 0 ≤ lam t}

/-- Membership characterization for `dualNonnegSet`. -/
@[simp, grind =]
lemma mem_dualNonnegSet_iff {T : ℕ} {lam : EuclideanSpace ℝ (Fin T)} :
    lam ∈ dualNonnegSet T ↔ ∀ t : Fin T, 0 ≤ lam t :=
  Iff.rfl

/-- `0` lies in `dualNonnegSet T`, so `dualNonnegSet T` is nonempty. -/
theorem nonempty_dualNonnegSet (T : ℕ) : (dualNonnegSet T).Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

/-- `dualNonnegSet T` is closed. -/
theorem isClosed_dualNonnegSet (T : ℕ) : IsClosed (dualNonnegSet T) := by
  rw [show dualNonnegSet T = ⋂ t : Fin T, {lam : EuclideanSpace ℝ (Fin T) | 0 ≤ lam t} by
    ext lam; simp]
  exact isClosed_iInter fun t ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ t)

/-- `dualNonnegSet T` is convex. -/
theorem convex_dualNonnegSet (T : ℕ) : Convex ℝ (dualNonnegSet T) :=
  fun _ hx _ hy _ _ ha hb _ t ↦ add_nonneg (mul_nonneg ha (hx t)) (mul_nonneg hb (hy t))

/-- Metric projection onto `dualNonnegSet T` equals coordinatewise positive part `[·]_+`. -/
theorem metricProj_dualNonnegSet {T : ℕ} (lam : EuclideanSpace ℝ (Fin T)) :
    Optimization.metricProj (dualNonnegSet T) lam =
      WithLp.toLp 2 (fun t : Fin T ↦ max 0 (lam t)) := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_dualNonnegSet T)
    (isClosed_dualNonnegSet T) (convex_dualNonnegSet T)]
  refine ⟨fun t ↦ le_max_left 0 (lam t), fun w hw ↦ ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, PiLp.sub_apply]
  refine Finset.sum_nonpos fun t _ ↦ ?_
  by_cases ht : lam t ≤ 0
  · rw [max_eq_left ht, sub_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hw t) ht
  · have hlt : 0 < lam t := lt_of_not_ge ht
    rw [max_eq_right hlt.le, sub_self, mul_zero]

end ConstraintSetsAndProjections

section RegularizedLagrangianAndPD

/-- Unregularized Lagrangian `\mathcal{L}` for `\eqref{eq:const}`. -/
@[expose] noncomputable def resourceLagrangian {N d T : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) : ℝ :=
  totalUtility U θ + ∑ t : Fin T, lam t * g t (avgParam θ)

/-- Definitional unfolding of `resourceLagrangian`. -/
lemma resourceLagrangian_def {N d T : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) :
    resourceLagrangian U g θ lam =
      totalUtility U θ + ∑ t : Fin T, lam t * g t (avgParam θ) :=
  rfl

/-- Regularized Lagrangian `\mathcal{L}_υ` in `\eqref{eq:reg}`. -/
@[expose] noncomputable def regResourceLagrangian {N d T : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (υ : ℝ)
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) : ℝ :=
  resourceLagrangian U g θ lam + (υ / (2 * (N : ℝ))) * ‖θ‖ ^ 2 - (υ / 2) * ‖lam‖ ^ 2

/-- Definitional unfolding of `regResourceLagrangian`. -/
lemma regResourceLagrangian_def {N d T : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (υ : ℝ)
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) :
    regResourceLagrangian U g υ θ lam =
      resourceLagrangian U g θ lam + (υ / (2 * (N : ℝ))) * ‖θ‖ ^ 2 - (υ / 2) * ‖lam‖ ^ 2 :=
  rfl

/-- Unfolding of `regResourceLagrangian` matching `\eqref{eq:reg}` componentwise. -/
theorem regResourceLagrangian_eq_sum {N d T : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (υ : ℝ)
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) :
    regResourceLagrangian U g υ θ lam =
      (1 / (N : ℝ)) * ∑ i : Fin N, U i (θ i) +
        ∑ t : Fin T, lam t * g t (avgParam θ) +
        (υ / (2 * (N : ℝ))) * ∑ i : Fin N, ‖θ i‖ ^ 2 -
        (υ / 2) * ∑ t : Fin T, ‖lam t‖ ^ 2 := by
  simp only [regResourceLagrangian, resourceLagrangian, totalUtility_def,
    PiLp.norm_sq_eq_of_L2]

/-- Primal partial gradient `∇_θ \mathcal{L}_υ` in `\eqref{eq:grd_prm}`. -/
@[expose] noncomputable def regResourceGradTheta {N d T : ℕ}
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ : ℝ) (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 fun i : Fin N ↦
    (1 / (N : ℝ)) • (gradU i (θ i) + υ • θ i + ∑ t : Fin T, lam t • gradG t (avgParam θ))

/-- Coordinate evaluation of `regResourceGradTheta`. -/
@[simp, grind =]
lemma regResourceGradTheta_apply {N d T : ℕ}
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ : ℝ) (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) (i : Fin N) :
    regResourceGradTheta gradU gradG υ θ lam i =
      (1 / (N : ℝ)) • (gradU i (θ i) + υ • θ i + ∑ t : Fin T, lam t • gradG t (avgParam θ)) :=
  rfl

/-- Dual partial gradient `∇_λ \mathcal{L}_υ` in `\eqref{eq:grd_lam}`. -/
@[expose] noncomputable def regResourceGradLambda {N d T : ℕ}
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (υ : ℝ)
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun t : Fin T ↦ g t (avgParam θ) - υ * lam t

/-- Coordinate evaluation of `regResourceGradLambda`. -/
@[simp, grind =]
lemma regResourceGradLambda_apply {N d T : ℕ}
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ) (υ : ℝ)
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) (t : Fin T) :
    regResourceGradLambda g υ θ lam t = g t (avgParam θ) - υ * lam t :=
  rfl

/-- Primal partial Fréchet derivative of `regResourceLagrangian` equals
`innerSL ℝ (regResourceGradTheta ...)`. -/
theorem hasFDerivAt_regResourceLagrangian_primal {N d T : ℕ}
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU : ∀ i x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg : ∀ t x, HasFDerivAt (g t) (innerSL ℝ (gradG t x)) x)
    (υ : ℝ) (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (fun θ' ↦ regResourceLagrangian U g υ θ' lam)
      (innerSL ℝ (regResourceGradTheta gradU gradG υ θ lam)) θ := by
  have hU_term :
      HasFDerivAt (fun θ' : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ↦
          (1 / (N : ℝ)) * ∑ i : Fin N, U i (θ' i))
        ((1 / (N : ℝ)) • ∑ i : Fin N,
          (innerSL ℝ (gradU i (θ i))).comp
            (PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i)) θ := by
    have hterm : ∀ i : Fin N,
        HasFDerivAt (fun θ' : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ↦ U i (θ' i))
          ((innerSL ℝ (gradU i (θ i))).comp
            (PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i)) θ := fun i ↦
      (hU i (θ i)).comp θ (PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).hasFDerivAt
    have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun i _ ↦ hterm i
    exact hsum.const_mul (1 / (N : ℝ))
  have hg_term :
      HasFDerivAt (fun θ' : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ↦
          ∑ t : Fin T, lam t * g t (avgParam θ'))
        (∑ t : Fin T, lam t • ((innerSL ℝ (gradG t (avgParam θ))).comp (avgParamCLM N d))) θ := by
    have havg : HasFDerivAt (avgParam (N := N) (d := d)) (avgParamCLM N d) θ :=
      (avgParamCLM N d).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun θ' ↦ (avgParamCLM_apply θ').symm)
    have hterm : ∀ t : Fin T,
        HasFDerivAt (fun θ' : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ↦
            lam t * g t (avgParam θ'))
          (lam t • ((innerSL ℝ (gradG t (avgParam θ))).comp (avgParamCLM N d))) θ := fun t ↦
      ((hg t (avgParam θ)).comp θ havg).const_mul (lam t)
    exact HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin T))) fun t _ ↦ hterm t
  have hreg_term :
      HasFDerivAt (fun θ' : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ↦
          (υ / (2 * (N : ℝ))) * ‖θ'‖ ^ 2)
        ((υ / (2 * (N : ℝ))) • (2 • innerSL ℝ θ)) θ :=
    (hasStrictFDerivAt_norm_sq θ).hasFDerivAt.const_mul (υ / (2 * (N : ℝ)))
  have hfull :
      HasFDerivAt (fun θ' ↦ regResourceLagrangian U g υ θ' lam)
        ((1 / (N : ℝ)) • ∑ i : Fin N,
            (innerSL ℝ (gradU i (θ i))).comp
              (PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i) +
          ∑ t : Fin T, lam t • ((innerSL ℝ (gradG t (avgParam θ))).comp (avgParamCLM N d)) +
          (υ / (2 * (N : ℝ))) • (2 • innerSL ℝ θ)) θ := by
    refine ((hU_term.add hg_term).add
      (hreg_term.sub_const ((υ / 2) * ‖lam‖ ^ 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun θ' ↦ ?_)
    simp [regResourceLagrangian, resourceLagrangian, totalUtility_def]
    ring
  refine hfull.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, PiLp.proj_apply, avgParamCLM_apply, avgParam_def, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hinner_avg : ∀ t : Fin T,
      ⟪gradG t ((1 / (N : ℝ)) • ∑ i : Fin N, θ i), (1 / (N : ℝ)) • ∑ i : Fin N, v i⟫_ℝ =
        (1 / (N : ℝ)) * ∑ i : Fin N,
          ⟪gradG t ((1 / (N : ℝ)) • ∑ j : Fin N, θ j), v i⟫_ℝ := fun t ↦ by
    rw [inner_smul_right, inner_sum]
  simp_rw [hinner_avg]
  have hrhs :
      ∑ i : Fin N, ⟪(regResourceGradTheta gradU gradG υ θ lam).ofLp i, v.ofLp i⟫_ℝ =
        ∑ i : Fin N, (1 / (N : ℝ)) * ⟪gradU i (θ.ofLp i), v.ofLp i⟫_ℝ +
          ∑ i : Fin N, (1 / (N : ℝ)) * (υ * ⟪θ.ofLp i, v.ofLp i⟫_ℝ) +
          ∑ i : Fin N, (1 / (N : ℝ)) * ∑ t : Fin T,
            lam.ofLp t * ⟪gradG t ((1 / (N : ℝ)) • ∑ j : Fin N, θ.ofLp j), v.ofLp i⟫_ℝ := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪regResourceGradTheta gradU gradG υ θ lam i, v i⟫_ℝ = _
    rw [regResourceGradTheta_apply, inner_smul_left, inner_add_left, inner_add_left,
      inner_smul_left, sum_inner]
    simp only [inner_smul_left, RCLike.conj_to_real, avgParam_def]
    ring
  rw [hrhs, Finset.mul_sum, Finset.mul_sum]
  have hterm_g :
      ∑ t : Fin T, lam.ofLp t * ((1 / (N : ℝ)) * ∑ i : Fin N,
          ⟪gradG t ((1 / (N : ℝ)) • ∑ j : Fin N, θ.ofLp j), v.ofLp i⟫_ℝ) =
        ∑ i : Fin N, (1 / (N : ℝ)) * ∑ t : Fin T,
          lam.ofLp t * ⟪gradG t ((1 / (N : ℝ)) • ∑ j : Fin N, θ.ofLp j), v.ofLp i⟫_ℝ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hreg_inner :
      ∑ i : Fin N, (υ / (2 * (N : ℝ))) * (2 * ⟪θ.ofLp i, v.ofLp i⟫_ℝ) =
        ∑ i : Fin N, (1 / (N : ℝ)) * (υ * ⟪θ.ofLp i, v.ofLp i⟫_ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hterm_g, Finset.mul_sum, hreg_inner]
  ring

/-- Dual partial Fréchet derivative of `regResourceLagrangian` equals
`innerSL ℝ (regResourceGradLambda ...)`. -/
theorem hasFDerivAt_regResourceLagrangian_dual {N d T : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (υ : ℝ) (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (fun lam' ↦ regResourceLagrangian U g υ θ lam')
      (innerSL ℝ (regResourceGradLambda g υ θ lam)) lam := by
  let linVec : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 fun t : Fin T ↦ g t (avgParam θ)
  have hlin : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin T) ↦
      ∑ t : Fin T, lam' t * g t (avgParam θ)) (innerSL ℝ linVec) lam := by
    have heq : (fun lam' : EuclideanSpace ℝ (Fin T) ↦ ∑ t : Fin T, lam' t * g t (avgParam θ)) =
        fun lam' ↦ (innerSL ℝ linVec) lam' := by
      ext lam'
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [linVec, star_trivial, dotProduct]
    rw [heq]
    exact (innerSL ℝ linVec).hasFDerivAt
  have hreg : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin T) ↦ (υ / 2) * ‖lam'‖ ^ 2)
      ((υ / 2) • (2 • innerSL ℝ lam)) lam :=
    (hasStrictFDerivAt_norm_sq lam).hasFDerivAt.const_mul (υ / 2)
  have hfull :
      HasFDerivAt (fun lam' ↦ regResourceLagrangian U g υ θ lam')
        ((0 + innerSL ℝ linVec) + (0 - (υ / 2) • (2 • innerSL ℝ lam))) lam := by
    refine (((hasFDerivAt_const (totalUtility U θ) lam).add hlin).add
      ((hasFDerivAt_const ((υ / (2 * (N : ℝ))) * ‖θ‖ ^ 2) lam).sub hreg)).congr_of_eventuallyEq
      (Eventually.of_forall fun lam' ↦ ?_)
    simp [regResourceLagrangian, resourceLagrangian]
    ring
  refine hfull.congr_fderiv ?_
  ext w
  simp only [zero_add, zero_sub, add_apply, neg_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [linVec, regResourceGradLambda, star_trivial, dotProduct, WithLp.ofLp_toLp,
    Finset.mul_sum]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {X : Set E} (hX : Convex ℝ X) {s : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ X (f i)) : ConvexOn ℝ X (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hX
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Primal `(υ / N)`-strong convexity of `regResourceLagrangian` for every dual vector
`lam ∈ dualNonnegSet T`. -/
theorem strongConvexOn_regResourceLagrangian_primal {N d T : ℕ}
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ∀ i, ConvexOn ℝ univ (U i)) (hg : ∀ t, ConvexOn ℝ univ (g t))
    (υ : ℝ) {lam : EuclideanSpace ℝ (Fin T)} (hlam : lam ∈ dualNonnegSet T)
    (X : Set (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))) (hX : Convex ℝ X) :
    StrongConvexOn X (υ / (N : ℝ)) (fun θ ↦ regResourceLagrangian U g υ θ lam) := by
  rw [strongConvexOn_iff_convex]
  have heq :
      (fun θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ↦
          regResourceLagrangian U g υ θ lam - (υ / (N : ℝ)) / 2 * ‖θ‖ ^ 2) =
        fun θ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, U i (θ i) +
          ∑ t : Fin T, lam t * g t (avgParam θ) - (υ / 2) * ‖lam‖ ^ 2 := by
    ext θ
    simp only [regResourceLagrangian, resourceLagrangian, totalUtility_def]
    have hcoef : υ / (2 * (N : ℝ)) * ‖θ‖ ^ 2 - υ / (N : ℝ) / 2 * ‖θ‖ ^ 2 = 0 := by ring
    linarith
  rw [heq]
  have hconv_U : ConvexOn ℝ univ
      (fun θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ↦
        (1 / (N : ℝ)) * ∑ i : Fin N, U i (θ i)) := by
    have hsum : ConvexOn ℝ univ
        (fun θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ↦
          ∑ i : Fin N, U i (θ i)) := by
      refine convexOn_finset_sum convex_univ fun i _ ↦ ?_
      exact (hU i).comp_linearMap
        (PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).toLinearMap
    exact hsum.smul (by positivity)
  have hconv_g : ConvexOn ℝ univ
      (fun θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ↦
        ∑ t : Fin T, lam t * g t (avgParam θ)) := by
    refine convexOn_finset_sum convex_univ fun t _ ↦ ?_
    have hcomp : ConvexOn ℝ univ
        (fun θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ↦ g t (avgParam θ)) := by
      have heq_g : (fun θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ↦
          g t (avgParam θ)) = fun θ ↦ g t ((avgParamCLM N d).toLinearMap θ) := by
        ext θ; simp
      rw [heq_g]
      exact (hg t).comp_linearMap (avgParamCLM N d).toLinearMap
    exact hcomp.smul (hlam t)
  exact ((hconv_U.add hconv_g).subset (subset_univ _) hX).sub (concaveOn_const _ hX)

/-- Dual `υ`-strong convexity of `-regResourceLagrangian` (i.e. `υ`-strong concavity in `lam`). -/
theorem strongConvexOn_regResourceLagrangian_dual {N d T : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (υ : ℝ) (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (Y : Set (EuclideanSpace ℝ (Fin T))) (hY : Convex ℝ Y) :
    StrongConvexOn Y υ (fun lam ↦ -regResourceLagrangian U g υ θ lam) := by
  rw [strongConvexOn_iff_convex]
  let c : ℝ := -(totalUtility U θ + (υ / (2 * (N : ℝ))) * ‖θ‖ ^ 2)
  let Lmap : EuclideanSpace ℝ (Fin T) →ₗ[ℝ] ℝ :=
    { toFun := fun lam ↦ -∑ t : Fin T, lam t * g t (avgParam θ)
      map_add' := fun x y ↦ by
        simp [Finset.sum_add_distrib, add_mul]
        ring
      map_smul' := fun a x ↦ by
        simp [Finset.mul_sum, mul_assoc] }
  have heq :
      (fun lam : EuclideanSpace ℝ (Fin T) ↦
          -regResourceLagrangian U g υ θ lam - υ / 2 * ‖lam‖ ^ 2) =
        fun lam ↦ c + Lmap lam := by
    ext lam
    simp only [regResourceLagrangian, resourceLagrangian, c, Lmap, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  rw [heq]
  exact (convexOn_const c hY).add (Lmap.convexOn hY)

/-- Primal-dual monotone operator `Φ = (∇_θ \mathcal{L}_υ, -∇_λ \mathcal{L}_υ)` for PD-DRA. -/
@[expose] noncomputable def pddraOp {N d T : ℕ}
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ : ℝ) :
    WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin T)) →
      WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin T)) :=
  MonotoneOperator.saddleOp (regResourceGradTheta gradU gradG υ) (regResourceGradLambda g υ)

/-- Primal component of `pddraOp`. -/
@[simp]
lemma pddraOp_fst {N d T : ℕ}
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) :
    (pddraOp gradU g gradG υ z).fst = regResourceGradTheta gradU gradG υ z.fst z.snd :=
  rfl

/-- Dual component of `pddraOp`. -/
@[simp]
lemma pddraOp_snd {N d T : ℕ}
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) :
    (pddraOp gradU g gradG υ z).snd = -regResourceGradLambda g υ z.fst z.snd :=
  rfl

private lemma strongConvexOn_regResourceLagrangian_dual_div {N d T : ℕ} [NeZero N]
    (U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    {υ : ℝ} (hυ : 0 ≤ υ)
    (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) :
    StrongConvexOn (dualNonnegSet T) (υ / (N : ℝ))
      (fun lam ↦ -regResourceLagrangian U g υ θ lam) := by
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  exact (strongConvexOn_regResourceLagrangian_dual U g υ θ (dualNonnegSet T)
    (convex_dualNonnegSet T)).mono (div_le_self hυ hN_ge)

private lemma isVariationalInequalitySol_pddraOp_iff {N d T : ℕ} [NeZero N]
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (g t))
    (hg_grad : ∀ t x, HasFDerivAt (g t) (innerSL ℝ (gradG t x)) x)
    {υ : ℝ} (hυ : 0 ≤ υ)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i, (C i).Nonempty) (hcv : ∀ i, Convex ℝ (C i))
    {zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T)) :
    GameTheory.IsVariationalInequalitySol
        (MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T))
        (pddraOp gradU g gradG υ) zStar ↔
      IsSaddlePointOn (primalProductSet C) (dualNonnegSet T)
        (regResourceLagrangian U g υ) zStar.fst zStar.snd :=
  MonotoneOperator.isVariationalInequalitySol_saddleOp_iff_isSaddlePointOn
    (nonempty_primalProductSet hne) (nonempty_dualNonnegSet T)
    (div_nonneg hυ (Nat.cast_nonneg N))
    (fun _ hlam ↦ strongConvexOn_regResourceLagrangian_primal hU_cv hg_cv υ hlam
      (primalProductSet C) (convex_primalProductSet hcv))
    (fun lam _ θ _ ↦
      (hasFDerivAt_regResourceLagrangian_primal hU_grad hg_grad υ θ lam).hasFDerivWithinAt)
    (fun θ _ ↦ strongConvexOn_regResourceLagrangian_dual_div U g hυ θ)
    (fun θ _ lam _ ↦ (hasFDerivAt_regResourceLagrangian_dual U g υ θ lam).hasFDerivWithinAt)
    hzStar_mem

/-- Strong monotonicity of `pddraOp` with modulus `υ / N` on `saddleSet (primalProductSet C)
(dualNonnegSet T)` for `1 ≤ N` and `0 ≤ υ`. -/
theorem isStronglyMonotoneOperatorOn_pddraOp {N d T : ℕ} [NeZero N]
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (g t))
    (hg_grad : ∀ t x, HasFDerivAt (g t) (innerSL ℝ (gradG t x)) x)
    {υ : ℝ} (hυ : 0 ≤ υ)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hC_cv : ∀ i, Convex ℝ (C i)) :
    GameTheory.IsStronglyMonotoneOperatorOn
      (MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T))
      (υ / (N : ℝ)) (pddraOp gradU g gradG υ) :=
  MonotoneOperator.isStronglyMonotoneOperatorOn_saddleOp
    (L := regResourceLagrangian U g υ)
    (fun _ hlam ↦ strongConvexOn_regResourceLagrangian_primal hU_cv hg_cv υ hlam
      (primalProductSet C) (convex_primalProductSet hC_cv))
    (fun lam _ θ _ ↦
      (hasFDerivAt_regResourceLagrangian_primal hU_grad hg_grad υ θ lam).hasFDerivWithinAt)
    (fun θ _ ↦ strongConvexOn_regResourceLagrangian_dual_div U g hυ θ)
    (fun θ _ lam _ ↦ (hasFDerivAt_regResourceLagrangian_dual U g υ θ lam).hasFDerivWithinAt)

/-- Unique saddle-point existence for the regularized Lagrangian `\mathcal{L}_υ` (`0 < υ`). -/
theorem existsUnique_saddlePoint_regResourceLagrangian {N d T : ℕ} [NeZero N]
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (g t))
    (hg_grad : ∀ t x, HasFDerivAt (g t) (innerSL ℝ (gradG t x)) x)
    {υ L_Φ : ℝ} (hυ : 0 < υ) (hL_Φ : 0 ≤ L_Φ)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    (hlip : ∀ z₁ ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T),
      ∀ z₂ ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T),
      ‖pddraOp gradU g gradG υ z₁ - pddraOp gradU g gradG υ z₂‖ ≤ L_Φ * ‖z₁ - z₂‖) :
    ∃! zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin T)),
      zStar ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T) ∧
        IsSaddlePointOn (primalProductSet C) (dualNonnegSet T)
          (regResourceLagrangian U g υ) zStar.fst zStar.snd := by
  have hμ : 0 < υ / (N : ℝ) := div_pos hυ (Nat.cast_pos.mpr (NeZero.pos N))
  exact MonotoneOperator.existsUnique_isSaddlePointOn_of_strongConvex_strongConcave
    (nonempty_primalProductSet hC_ne) (isClosed_primalProductSet hC_cl)
    (nonempty_dualNonnegSet T) (isClosed_dualNonnegSet T) hμ hL_Φ
    (fun lam hlam ↦ strongConvexOn_regResourceLagrangian_primal hU_cv hg_cv υ hlam
      (primalProductSet C) (convex_primalProductSet hC_cv))
    (fun lam _ θ _ ↦
      (hasFDerivAt_regResourceLagrangian_primal hU_grad hg_grad υ θ lam).hasFDerivWithinAt)
    (fun θ _ ↦ strongConvexOn_regResourceLagrangian_dual_div U g hυ.le θ)
    (fun θ _ lam _ ↦ (hasFDerivAt_regResourceLagrangian_dual U g υ θ lam).hasFDerivWithinAt)
    hlip

end RegularizedLagrangianAndPD

section Algorithm1AndFact1

/-- Primal update `\eqref{eq:pd_prm}` of PD-DRA (Algorithm 1) for agent `i`. -/
@[expose] noncomputable def pddraPrimalStep {N d T : ℕ}
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ) (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  Optimization.metricProj (C i)
    (θ i - γ • regResourceGradTheta gradU gradG υ θ lam i)

/-- Definitional unfolding of `pddraPrimalStep`. -/
lemma pddraPrimalStep_def {N d T : ℕ}
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ) (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) (i : Fin N) :
    pddraPrimalStep C gradU gradG υ γ θ lam i =
      Optimization.metricProj (C i)
        (θ i - γ • regResourceGradTheta gradU gradG υ θ lam i) :=
  rfl

/-- Dual update `\eqref{eq:pd_lam}` of PD-DRA (Algorithm 1) for constraint `t`. -/
@[expose] noncomputable def pddraDualStep {N d T : ℕ}
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (υ γ : ℝ) (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) (t : Fin T) : ℝ :=
  max 0 (lam t + γ * regResourceGradLambda g υ θ lam t)

/-- Definitional unfolding of `pddraDualStep`. -/
lemma pddraDualStep_def {N d T : ℕ}
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (υ γ : ℝ) (θ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin T)) (t : Fin T) :
    pddraDualStep g υ γ θ lam t =
      max 0 (lam t + γ * regResourceGradLambda g υ θ lam t) :=
  rfl

/-- Combined PD-DRA iteration step on `WithLp 2 (PiLp 2 ... × EuclideanSpace ℝ (Fin T))`. -/
@[expose] noncomputable def pddraStep {N d T : ℕ}
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) :
    WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin T)) :=
  WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ pddraPrimalStep C gradU gradG υ γ z.fst z.snd i),
      WithLp.toLp 2 (fun t ↦ pddraDualStep g υ γ z.fst z.snd t))

/-- Primal coordinate evaluation of `pddraStep`. -/
@[simp]
lemma pddraStep_fst_apply {N d T : ℕ}
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) (i : Fin N) :
    (pddraStep C gradU g gradG υ γ z).fst i =
      pddraPrimalStep C gradU gradG υ γ z.fst z.snd i :=
  rfl

/-- Dual coordinate evaluation of `pddraStep`. -/
@[simp]
lemma pddraStep_snd_apply {N d T : ℕ}
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) (t : Fin T) :
    (pddraStep C gradU g gradG υ γ z).snd t =
      pddraDualStep g υ γ z.fst z.snd t :=
  rfl

/-- PD-DRA trajectory starting from `z₀`. -/
@[expose] noncomputable def pddraIter {N d T : ℕ}
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (z₀ : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) :
    ℕ → WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))
  | 0 => z₀
  | k + 1 => pddraStep C gradU g gradG υ γ (pddraIter C gradU g gradG υ γ z₀ k)

/-- Step-0 equation for `pddraIter`. -/
@[simp]
lemma pddraIter_zero {N d T : ℕ}
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (z₀ : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) :
    pddraIter C gradU g gradG υ γ z₀ 0 = z₀ :=
  rfl

/-- Step-`k + 1` recurrence for `pddraIter`. -/
@[simp]
lemma pddraIter_succ {N d T : ℕ}
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (z₀ : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) (k : ℕ) :
    pddraIter C gradU g gradG υ γ z₀ (k + 1) =
      pddraStep C gradU g gradG υ γ (pddraIter C gradU g gradG υ γ z₀ k) :=
  rfl

/-- PD-DRA update coincides with the Hilbert metric projection onto
`saddleSet (primalProductSet C) (dualNonnegSet T)` of `z - γ • pddraOp ... z`. -/
theorem pddraStep_eq_metricProj {N d T : ℕ}
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hcv : ∀ i, Convex ℝ (C i))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) :
    pddraStep C gradU g gradG υ γ z =
      Optimization.metricProj (MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T))
        (z - γ • pddraOp gradU g gradG υ z) := by
  rw [MonotoneOperator.metricProj_saddleSet (nonempty_primalProductSet hne)
    (isClosed_primalProductSet hcl) (convex_primalProductSet hcv)
    (nonempty_dualNonnegSet T) (isClosed_dualNonnegSet T) (convex_dualNonnegSet T)]
  rw [WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd]
  rw [metricProj_primalProductSet hne hcl hcv, metricProj_dualNonnegSet]
  simp only [pddraStep, pddraPrimalStep, pddraDualStep, pddraOp, MonotoneOperator.saddleOp_fst,
    MonotoneOperator.saddleOp_snd]
  congr 1
  refine Prod.ext ?_ ?_
  · ext i
    simp [PiLp.sub_apply, PiLp.smul_apply]
  · ext t
    simp [PiLp.smul_apply, smul_eq_mul]

/-- **Repaired Fact 1 (`\cite[Theorem 3.5]{koshal2011multiuser}`):** for `N ≥ 1` and step size
`0 < γ`, PD-DRA contracts toward the saddle point `zStar` with rate
`1 - 2 * γ * (υ / N) + γ ^ 2 * L_Φ ^ 2`. (For `N ≥ 2`, the primal regularizer
`(υ / (2 * N)) * ∑ i, ‖θ i‖ ^ 2` gives strong-monotonicity modulus `υ / N` rather than `υ`.) -/
theorem fact1_pddra_contraction {N d T : ℕ} [NeZero N]
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (g t))
    (hg_grad : ∀ t x, HasFDerivAt (g t) (innerSL ℝ (gradG t x)) x)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hcv : ∀ i, Convex ℝ (C i))
    {υ L_Φ γ : ℝ} (hυ : 0 ≤ υ) (hL0 : 0 ≤ L_Φ) (hγ : 0 < γ)
    (hlip : ∀ z₁ ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T),
      ∀ z₂ ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T),
      ‖pddraOp gradU g gradG υ z₁ - pddraOp gradU g gradG υ z₂‖ ≤ L_Φ * ‖z₁ - z₂‖)
    {zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T))
    (hzStar_sp : IsSaddlePointOn (primalProductSet C) (dualNonnegSet T)
      (regResourceLagrangian U g υ) zStar.fst zStar.snd)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hz₀ : z₀ ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T)) (k : ℕ) :
    ‖pddraIter C gradU g gradG υ γ z₀ (k + 1) - zStar‖ ^ 2 ≤
      (1 - 2 * γ * (υ / (N : ℝ)) + γ ^ 2 * L_Φ ^ 2) *
        ‖pddraIter C gradU g gradG υ γ z₀ k - zStar‖ ^ 2 := by
  let K := MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T)
  have hKne : K.Nonempty := MonotoneOperator.nonempty_saddleSet
    (nonempty_primalProductSet hne) (nonempty_dualNonnegSet T)
  have hKcl : IsClosed K := MonotoneOperator.isClosed_saddleSet
    (isClosed_primalProductSet hcl) (isClosed_dualNonnegSet T)
  have hKcv : Convex ℝ K := MonotoneOperator.convex_saddleSet
    (convex_primalProductSet hcv) (convex_dualNonnegSet T)
  have hstrong := isStronglyMonotoneOperatorOn_pddraOp hU_cv hU_grad hg_cv hg_grad hυ hcv
  have hsol : GameTheory.IsVariationalInequalitySol K (pddraOp gradU g gradG υ) zStar :=
    (isVariationalInequalitySol_pddraOp_iff hU_cv hU_grad hg_cv hg_grad hυ hne hcv
      hzStar_mem).mpr hzStar_sp
  have hmem : ∀ n, pddraIter C gradU g gradG υ γ z₀ n ∈ K := by
    intro n
    induction n with
    | zero => exact hz₀
    | succ n _ =>
      change pddraStep C gradU g gradG υ γ (pddraIter C gradU g gradG υ γ z₀ n) ∈ K
      rw [pddraStep_eq_metricProj hne hcl hcv]
      exact Optimization.metricProj_mem hKne hKcl hKcv _
  change ‖pddraStep C gradU g gradG υ γ (pddraIter C gradU g gradG υ γ z₀ k) - zStar‖ ^ 2 ≤ _
  rw [pddraStep_eq_metricProj hne hcl hcv]
  exact MonotoneOperator.norm_metricProj_sub_smul_sq_le hKne hKcl hKcv hL0 hstrong hlip
    hsol (hmem k) hγ

/-- Optimal step size `γ = (υ / N) / L_Φ ^ 2` specialization of Repaired Fact 1. -/
theorem fact1_pddra_contraction_opt {N d T : ℕ} [NeZero N]
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (g t))
    (hg_grad : ∀ t x, HasFDerivAt (g t) (innerSL ℝ (gradG t x)) x)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hcv : ∀ i, Convex ℝ (C i))
    {υ L_Φ : ℝ} (hυ : 0 < υ) (hL : 0 < L_Φ)
    (hlip : ∀ z₁ ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T),
      ∀ z₂ ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T),
      ‖pddraOp gradU g gradG υ z₁ - pddraOp gradU g gradG υ z₂‖ ≤ L_Φ * ‖z₁ - z₂‖)
    {zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T))
    (hzStar_sp : IsSaddlePointOn (primalProductSet C) (dualNonnegSet T)
      (regResourceLagrangian U g υ) zStar.fst zStar.snd)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hz₀ : z₀ ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T)) (k : ℕ) :
    let γ := (υ / (N : ℝ)) / L_Φ ^ 2
    ‖pddraIter C gradU g gradG υ γ z₀ (k + 1) - zStar‖ ^ 2 ≤
      (1 - (υ / (N : ℝ)) ^ 2 / L_Φ ^ 2) *
        ‖pddraIter C gradU g gradG υ γ z₀ k - zStar‖ ^ 2 := by
  intro γ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hγ : 0 < γ := div_pos (div_pos hυ hN_pos) (sq_pos_of_pos hL)
  have hstep := fact1_pddra_contraction hU_cv hU_grad hg_cv hg_grad hne hcl hcv hυ.le hL.le hγ
    hlip hzStar_mem hzStar_sp hz₀ k
  have hcoef : 1 - 2 * γ * (υ / (N : ℝ)) + γ ^ 2 * L_Φ ^ 2 =
      1 - (υ / (N : ℝ)) ^ 2 / L_Φ ^ 2 := by
    have hL2 : L_Φ ^ 2 ≠ 0 := pow_ne_zero 2 hL.ne'
    dsimp only [γ]
    field_simp [hL2]
    ring
  rwa [hcoef] at hstep

/-- Exact single-agent (`N = 1`) specialization of Fact 1 recovering the literal `1 - υ^2 / L_Φ^2`
rate of Koshal–Nedić–Shanbhag (`Fact 1`). -/
theorem fact1_pddra_contraction_fin_one {d T : ℕ}
    {U : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (g t))
    (hg_grad : ∀ t x, HasFDerivAt (g t) (innerSL ℝ (gradG t x)) x)
    {C : Fin 1 → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hcv : ∀ i, Convex ℝ (C i))
    {υ L_Φ : ℝ} (hυ : 0 < υ) (hL : 0 < L_Φ)
    (hlip : ∀ z₁ ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T),
      ∀ z₂ ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T),
      ‖pddraOp gradU g gradG υ z₁ - pddraOp gradU g gradG υ z₂‖ ≤ L_Φ * ‖z₁ - z₂‖)
    {zStar : WithLp 2 (PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T))
    (hzStar_sp : IsSaddlePointOn (primalProductSet C) (dualNonnegSet T)
      (regResourceLagrangian U g υ) zStar.fst zStar.snd)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hz₀ : z₀ ∈ MonotoneOperator.saddleSet (primalProductSet C) (dualNonnegSet T)) (k : ℕ) :
    let γ := υ / L_Φ ^ 2
    ‖pddraIter C gradU g gradG υ γ z₀ (k + 1) - zStar‖ ^ 2 ≤
      (1 - υ ^ 2 / L_Φ ^ 2) * ‖pddraIter C gradU g gradG υ γ z₀ k - zStar‖ ^ 2 := by
  simpa using fact1_pddra_contraction_opt hU_cv hU_grad hg_cv hg_grad hne hcl hcv hυ hL
    hlip hzStar_mem hzStar_sp hz₀ k

end Algorithm1AndFact1

end Papers.arxiv_1904_02638

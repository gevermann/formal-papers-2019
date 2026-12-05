module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesus E. Contreras-Ocaña, Yize Chen, Uzma
   Siddiqi, Baosen Zhang, "Non-Wire Alternatives: an Additional Value Stream for Distributed
   Energy Resources", arXiv:1906.01867v1, https://arxiv.org/abs/1906.01867. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Robust.BudgetedUncertainty.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.FinCases

/-!
# Robust Linear Programming Formulation and Bertsimas–Sim Counterpart

This module formalizes the robust optimization model of the non-wire alternatives (NWA) planning
problem under symmetric interval budgeted uncertainty:

1. **Right-hand-side absorption**: embedding an inhomogeneous linear inequality system `A *ᵥ x ≤ b`
   (and right-hand-side uncertainty) into a homogeneous system via `[A, -b]` and `[x, 1]`.
2. **Symmetric interval budgeted uncertainty and robust feasibility**: active uncertain column
   supports `J_i = {j | 0 < ahat i j}`, symmetric budgeted perturbation sets
   `SymmBudgetedPerturbations`, uncertain matrix sets `symmBudgetedMatrixSet`, and robust linear
   feasibility `IsRobustLinearFeasible`.
3. **Exact supremum reduction to `Optimization.budgetPolytope`**: bridging worst-case linear
   perturbations over `SymmBudgetedPerturbations` to `Optimization.budgetPolytope` over both `n`
   and the active support `J_i`, as well as the `sInf` dual form via
   `Optimization.sSup_budgetPolytope_eq_sInf_bertsimasSimDual`.
4. **Bertsimas–Sim deterministic linear counterpart**: repaired LP counterpart constraints
   `IsBertsimasSimWitness`, full equivalence `isRobustLinearFeasible_iff_exists_bertsimasSimWitness`
   proved via `Optimization.exists_extremePoint_and_bertsimasSimDual_eq` and
   `Optimization.bertsimasSim_weak_duality`, optimal value equality, and optimal attainment via
   `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow`.
5. **Monotonicity in the protection level and normalized parameterization**: antitone feasibility
   and monotone optimal value in `Γ`, nominal (`Γ = 0`) and full-box (`|J_i| ≤ Γ i`) endpoints,
   and the scalar protection parameterization `γ ∈ [0, 1]` (`nominal ± halfWidth · γ`).
6. **Nontrivial `Fin 2` witnesses**: explicit `2 × 2` witnesses with mixed signs, unequal active
   supports across rows, fractional budget `Γ = 3 / 2`, tight primal/dual optimality, and
   infeasibility under a tightened right-hand side.

## Main declarations

- `Papers.arxiv_1906_01867.rhsAbsorbMatrix`, `Papers.arxiv_1906_01867.rhsAbsorbVec`,
  `Papers.arxiv_1906_01867.rhsAbsorbHalfWidth`,
  `Papers.arxiv_1906_01867.sum_le_iff_rhsAbsorb_le_zero`,
  `Papers.arxiv_1906_01867.forall_mulVec_le_iff_rhsAbsorb_nonpos`.
- `Papers.arxiv_1906_01867.activeDeviationSet`,
  `Papers.arxiv_1906_01867.SymmBudgetedPerturbations`,
  `Papers.arxiv_1906_01867.symmBudgetedMatrixSet`,
  `Papers.arxiv_1906_01867.IsRobustLinearFeasible`.
- `Papers.arxiv_1906_01867.forall_mem_symmBudgetedPerturbations_iff_forall_mem_budgetPolytope`,
  `Papers.arxiv_1906_01867.forall_mem_symmBudgetedPerturbations_iff_sSup_budgetPolytope_le`,
  `Papers.arxiv_1906_01867.forall_mem_symmBudgetedPerturbations_iff_sSup_activeDeviationSet_le`,
  `Papers.arxiv_1906_01867.forall_mem_symmBudgetedPerturbations_iff_sInf_bertsimasSimDual_le`.
- `Papers.arxiv_1906_01867.IsBertsimasSimWitness`,
  `Papers.arxiv_1906_01867.isRobustLinearFeasible_iff_exists_bertsimasSimWitness`,
  `Papers.arxiv_1906_01867.IsRobustLinearOptimal`,
  `Papers.arxiv_1906_01867.IsBertsimasSimOptimal`,
  `Papers.arxiv_1906_01867.isRobustLinearOptimal_iff_exists_isBertsimasSimOptimal`,
  `Papers.arxiv_1906_01867.sInf_robustObj_eq_sInf_bertsimasSimObj`,
  `Papers.arxiv_1906_01867.exists_isBertsimasSimOptimal_of_bddBelow`,
  `Papers.arxiv_1906_01867.exists_isRobustLinearOptimal_of_bddBelow`.
- `Papers.arxiv_1906_01867.isRobustLinearFeasible_anti_budget`,
  `Papers.arxiv_1906_01867.sInf_robustObj_mono_budget`,
  `Papers.arxiv_1906_01867.isRobustLinearFeasible_zero_budget_iff`,
  `Papers.arxiv_1906_01867.isRobustLinearFeasible_of_card_le_budget_iff`,
  `Papers.arxiv_1906_01867.scaledInterval`, `Papers.arxiv_1906_01867.scaledMatrixSet`,
  `Papers.arxiv_1906_01867.normalizedBudget`.

## Source correspondence

- `NWAs_planning.tex`, Section IV.B: robust formulation of the NWA planning problem under
  uncertain load, solar irradiation, and energy efficiency reductions.
- `CaseStudy.tex`, Section VI.B: scalar protection parameter `Γ ∈ [0, 1]`, `50 ± 5 · Γ` interval
  scaling, and monotonicity of conservative costs.
- `Appendices.tex`, Appendix C: compact LP (Eq. (11)), RHS absorption `[A, -b] [x, π]ᵀ ≤ 0`,
  active index set `J_i`, and repaired Bertsimas–Sim deterministic counterpart (Eq. (12)).

## Formalization Notes

In `Appendices.tex` Appendix C, the first constraint of Eq. (12) (Eq. (12b)) writes the realized
coefficient `a_{i,j}` and an unsummed term `p_{i,j}` in place of the nominal coefficient
`ā_{i,j}` and the sum `∑_{j ∈ J_i} p_{i,j}`. `IsBertsimasSimWitness` formalizes the repaired
Bertsimas–Sim counterpart so that equivalence with `IsRobustLinearFeasible` holds. See
`README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_1906_01867

/-! ### Right-hand-side absorption -/

section RhsAbsorption

variable {m n : Type*}

/-- Augmented matrix `[A, -b]` absorbing the right-hand side `b` into column `none` of
`Option n`. -/
def rhsAbsorbMatrix (A : Matrix m n ℝ) (b : m → ℝ) : Matrix m (Option n) ℝ :=
  Matrix.of fun i j ↦ Option.elim j (-b i) (A i)

lemma rhsAbsorbMatrix_def (A : Matrix m n ℝ) (b : m → ℝ) :
    rhsAbsorbMatrix A b = Matrix.of fun i j ↦ Option.elim j (-b i) (A i) := rfl

@[simp, grind =]
lemma rhsAbsorbMatrix_apply (A : Matrix m n ℝ) (b : m → ℝ) (i : m) (j : Option n) :
    rhsAbsorbMatrix A b i j = Option.elim j (-b i) (A i) := rfl

/-- Augmented decision vector `[x, π]ᵀ` indexed by `Option n`, placing `π` at `none`. -/
def rhsAbsorbVec (x : n → ℝ) (π : ℝ) : Option n → ℝ := fun j ↦ Option.elim j π x

lemma rhsAbsorbVec_def (x : n → ℝ) (π : ℝ) :
    rhsAbsorbVec x π = fun j ↦ Option.elim j π x := rfl

@[simp, grind =]
lemma rhsAbsorbVec_apply (x : n → ℝ) (π : ℝ) (j : Option n) :
    rhsAbsorbVec x π j = Option.elim j π x := rfl

/-- Augmented perturbation half-width matrix `[ahat, bhat]` placing right-hand-side half-width
`bhat i` at `none`. -/
def rhsAbsorbHalfWidth (ahat : Matrix m n ℝ) (bhat : m → ℝ) : Matrix m (Option n) ℝ :=
  Matrix.of fun i j ↦ Option.elim j (bhat i) (ahat i)

lemma rhsAbsorbHalfWidth_def (ahat : Matrix m n ℝ) (bhat : m → ℝ) :
    rhsAbsorbHalfWidth ahat bhat = Matrix.of fun i j ↦ Option.elim j (bhat i) (ahat i) := rfl

@[simp, grind =]
lemma rhsAbsorbHalfWidth_apply (ahat : Matrix m n ℝ) (bhat : m → ℝ) (i : m) (j : Option n) :
    rhsAbsorbHalfWidth ahat bhat i j = Option.elim j (bhat i) (ahat i) := rfl

variable [Fintype n]

/-- Evaluating the augmented product `[A, -b] *ᵥ [x, π]ᵀ` at row `i` equals `(A *ᵥ x) i - b i * π`.
-/
theorem rhsAbsorbMatrix_mulVec (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (π : ℝ) (i : m) :
    (rhsAbsorbMatrix A b *ᵥ rhsAbsorbVec x π) i = (A *ᵥ x) i - b i * π := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, rhsAbsorbMatrix_apply,
    rhsAbsorbVec_apply, Option.elim_none, Option.elim_some]
  ring

/-- Row-wise right-hand-side absorption: `∑ j, a i j * x j ≤ b i` holds iff the homogeneous
inequality `∑ j : Option n, Option.elim j (-b i) (a i) * Option.elim j 1 x ≤ 0` holds. -/
theorem sum_le_iff_rhsAbsorb_le_zero (a : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (i : m) :
    (∑ j, a i j * x j ≤ b i) ↔
      (∑ j : Option n, Option.elim j (-b i) (a i) * Option.elim j 1 x ≤ 0) := by
  have hEq : (∑ j : Option n, Option.elim j (-b i) (a i) * Option.elim j 1 x) =
      (∑ j, a i j * x j) - b i := by
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]
    ring
  rw [hEq, sub_nonpos]

/-- System-wide right-hand-side absorption: `A *ᵥ x ≤ b` holds coordinatewise iff
`(rhsAbsorbMatrix A b *ᵥ rhsAbsorbVec x 1) i ≤ 0` for all `i`. -/
theorem forall_mulVec_le_iff_rhsAbsorb_nonpos (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    (∀ i, (A *ᵥ x) i ≤ b i) ↔ (∀ i, (rhsAbsorbMatrix A b *ᵥ rhsAbsorbVec x 1) i ≤ 0) :=
  forall_congr' fun i ↦ by
    rw [rhsAbsorbMatrix_mulVec, mul_one, sub_nonpos]

/-- Uncertain right-hand-side absorption identity: perturbing `[abar, -bbar]` by `[ahat, bhat]`
and `η : Option n → ℝ` turns the homogeneous inequality into `∑ j, (abar i j + ahat i j * η j) *
x j ≤ bbar i - bhat i * η none`. -/
theorem rhsAbsorb_uncertain_row_identity (abar ahat : Matrix m n ℝ) (bbar bhat : m → ℝ)
    (x : n → ℝ) (η : Option n → ℝ) (i : m) :
    (∑ j : Option n,
        (rhsAbsorbMatrix abar bbar i j + rhsAbsorbHalfWidth ahat bhat i j * η j) *
          rhsAbsorbVec x 1 j ≤ 0) ↔
      (∑ j, (abar i j + ahat i j * η (some j)) * x j ≤ bbar i - bhat i * η none) := by
  have hEq :
      (∑ j : Option n,
          (rhsAbsorbMatrix abar bbar i j + rhsAbsorbHalfWidth ahat bhat i j * η j) *
            rhsAbsorbVec x 1 j) =
        (∑ j, (abar i j + ahat i j * η (some j)) * x j) - (bbar i - bhat i * η none) := by
    simp only [Fintype.sum_option, rhsAbsorbMatrix_apply, rhsAbsorbHalfWidth_apply,
      rhsAbsorbVec_apply, Option.elim_none, Option.elim_some]
    ring
  rw [hEq, sub_nonpos]

end RhsAbsorption

/-! ### Active deviation supports, symmetric budgeted perturbations, and robust feasibility -/

section PerturbationsAndFeasibility

variable {m n : Type*} [Fintype n]

/-- Active uncertain coordinate set `J_i = {j | 0 < ahat i j}` for constraint row `i`. -/
noncomputable def activeDeviationSet (ahat : Matrix m n ℝ) (i : m) : Finset n :=
  let _ := Classical.decPred fun j ↦ 0 < ahat i j
  Finset.univ.filter (fun j ↦ 0 < ahat i j)

lemma activeDeviationSet_def (ahat : Matrix m n ℝ) (i : m) :
    activeDeviationSet ahat i =
      let _ := Classical.decPred fun j ↦ 0 < ahat i j
      Finset.univ.filter (fun j ↦ 0 < ahat i j) := rfl

@[simp, grind =]
lemma mem_activeDeviationSet_iff {ahat : Matrix m n ℝ} {i : m} {j : n} :
    j ∈ activeDeviationSet ahat i ↔ 0 < ahat i j := by
  simp [activeDeviationSet]

/-- When all perturbation half-widths are nonnegative, coordinates outside `activeDeviationSet`
have zero half-width. -/
theorem ahat_eq_zero_of_not_mem_activeDeviationSet {ahat : Matrix m n ℝ} {i : m}
    (h_ahat : ∀ j, 0 ≤ ahat i j) {j : n} (hj : j ∉ activeDeviationSet ahat i) :
    ahat i j = 0 := by
  rw [mem_activeDeviationSet_iff, not_lt] at hj
  exact le_antisymm hj (h_ahat j)

/-- Sums vanishing outside `activeDeviationSet ahat i` coincide with their restriction to
`activeDeviationSet ahat i`. -/
theorem sum_activeDeviationSet_eq_univ {ahat : Matrix m n ℝ} {i : m} (f : n → ℝ)
    (hf : ∀ j, j ∉ activeDeviationSet ahat i → f j = 0) :
    ∑ j ∈ activeDeviationSet ahat i, f j = ∑ j, f j := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ activeDeviationSet ahat i) f]
  have h1 : (Finset.univ.filter fun j ↦ j ∈ activeDeviationSet ahat i) =
      activeDeviationSet ahat i := by
    ext j; simp
  have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ activeDeviationSet ahat i), f j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ hf j (Finset.mem_filter.mp hj).2
  rw [h1, h2, add_zero]

/-- Symmetric interval budgeted perturbation set for constraint row `i`: vectors `η : n → ℝ`
satisfying `|η j| ≤ 1` for every `j` and `∑ j ∈ activeDeviationSet ahat i, |η j| ≤ Γ i`. -/
def SymmBudgetedPerturbations (ahat : Matrix m n ℝ) (Γ : m → ℝ) (i : m) : Set (n → ℝ) :=
  {η | (∀ j, |η j| ≤ 1) ∧ ∑ j ∈ activeDeviationSet ahat i, |η j| ≤ Γ i}

lemma symmBudgetedPerturbations_def (ahat : Matrix m n ℝ) (Γ : m → ℝ) (i : m) :
    SymmBudgetedPerturbations ahat Γ i =
      {η | (∀ j, |η j| ≤ 1) ∧ ∑ j ∈ activeDeviationSet ahat i, |η j| ≤ Γ i} := rfl

@[simp, grind =]
lemma mem_symmBudgetedPerturbations_iff {ahat : Matrix m n ℝ} {Γ : m → ℝ} {i : m} {η : n → ℝ} :
    η ∈ SymmBudgetedPerturbations ahat Γ i ↔
      (∀ j, |η j| ≤ 1) ∧ ∑ j ∈ activeDeviationSet ahat i, |η j| ≤ Γ i := Iff.rfl

/-- The zero perturbation belongs to `SymmBudgetedPerturbations ahat Γ i` iff `0 ≤ Γ i`. -/
theorem zero_mem_symmBudgetedPerturbations_iff {ahat : Matrix m n ℝ} {Γ : m → ℝ} {i : m} :
    (0 : n → ℝ) ∈ SymmBudgetedPerturbations ahat Γ i ↔ 0 ≤ Γ i := by
  simp [mem_symmBudgetedPerturbations_iff]

/-- `SymmBudgetedPerturbations` is symmetric under negation. -/
theorem neg_mem_symmBudgetedPerturbations_iff {ahat : Matrix m n ℝ} {Γ : m → ℝ} {i : m}
    {η : n → ℝ} :
    -η ∈ SymmBudgetedPerturbations ahat Γ i ↔ η ∈ SymmBudgetedPerturbations ahat Γ i := by
  simp [mem_symmBudgetedPerturbations_iff]

/-- `SymmBudgetedPerturbations ahat Γ i` is nonempty iff `0 ≤ Γ i`. -/
theorem symmBudgetedPerturbations_nonempty_iff {ahat : Matrix m n ℝ} {Γ : m → ℝ} {i : m} :
    (SymmBudgetedPerturbations ahat Γ i).Nonempty ↔ 0 ≤ Γ i :=
  ⟨fun ⟨_, _, hsum⟩ ↦ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hsum,
    fun hΓ ↦ ⟨0, zero_mem_symmBudgetedPerturbations_iff.mpr hΓ⟩⟩

/-- Increasing the budget `Γ i` enlarges `SymmBudgetedPerturbations ahat Γ i`. -/
theorem symmBudgetedPerturbations_mono_budget {ahat : Matrix m n ℝ} {Γ₁ Γ₂ : m → ℝ} {i : m}
    (h : Γ₁ i ≤ Γ₂ i) :
    SymmBudgetedPerturbations ahat Γ₁ i ⊆ SymmBudgetedPerturbations ahat Γ₂ i :=
  fun _ hη ↦ ⟨hη.1, hη.2.trans h⟩

/-- `SymmBudgetedPerturbations ahat Γ i` is convex. -/
theorem convex_symmBudgetedPerturbations (ahat : Matrix m n ℝ) (Γ : m → ℝ) (i : m) :
    Convex ℝ (SymmBudgetedPerturbations ahat Γ i) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * u j + b * v j|
        ≤ |a * u j| + |b * v j| := abs_add_le _ _
      _ = a * |u j| + b * |v j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hu.1 j) ha) (mul_le_mul_of_nonneg_left (hv.1 j) hb)
      _ = 1 := by linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j ∈ activeDeviationSet ahat i, |a * u j + b * v j|
        ≤ ∑ j ∈ activeDeviationSet ahat i, (a * |u j| + b * |v j|) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc |a * u j + b * v j|
              ≤ |a * u j| + |b * v j| := abs_add_le _ _
            _ = a * |u j| + b * |v j| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * ∑ j ∈ activeDeviationSet ahat i, |u j| +
            b * ∑ j ∈ activeDeviationSet ahat i, |v j| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * Γ i + b * Γ i := add_le_add
          (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
      _ = Γ i := by linear_combination Γ i * hab

/-- Every symmetric budgeted perturbation places the realized entry `abar i j + ahat i j * η j`
inside the symmetric interval `[abar i j - ahat i j, abar i j + ahat i j]`. -/
theorem entry_mem_Icc_of_mem_symmBudgetedPerturbations {abar ahat : Matrix m n ℝ} {Γ : m → ℝ}
    {i : m} {j : n} {η : n → ℝ} (h_ahat : 0 ≤ ahat i j)
    (hη : η ∈ SymmBudgetedPerturbations ahat Γ i) :
    abar i j + ahat i j * η j ∈ Set.Icc (abar i j - ahat i j) (abar i j + ahat i j) := by
  obtain ⟨h1, h2⟩ := abs_le.mp (hη.1 j)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Row-wise uncertain matrix set associated with nominal matrix `abar`, half-width matrix `ahat`,
and constraint budgets `Γ`. -/
def symmBudgetedMatrixSet (abar ahat : Matrix m n ℝ) (Γ : m → ℝ) : Set (Matrix m n ℝ) :=
  {A | ∀ i, ∃ η ∈ SymmBudgetedPerturbations ahat Γ i, ∀ j, A i j = abar i j + ahat i j * η j}

lemma symmBudgetedMatrixSet_def (abar ahat : Matrix m n ℝ) (Γ : m → ℝ) :
    symmBudgetedMatrixSet abar ahat Γ =
      {A | ∀ i, ∃ η ∈ SymmBudgetedPerturbations ahat Γ i,
        ∀ j, A i j = abar i j + ahat i j * η j} := rfl

@[simp, grind =]
lemma mem_symmBudgetedMatrixSet_iff {abar ahat A : Matrix m n ℝ} {Γ : m → ℝ} :
    A ∈ symmBudgetedMatrixSet abar ahat Γ ↔
      ∀ i, ∃ η ∈ SymmBudgetedPerturbations ahat Γ i,
        ∀ j, A i j = abar i j + ahat i j * η j := Iff.rfl

/-- Robust feasibility of `x : n → ℝ` for the uncertain linear system `(abar, ahat, b, Γ)`:
every row constraint `∑ j, (abar i j + ahat i j * η j) * x j ≤ b i` holds for all symmetric
budgeted perturbations `η ∈ SymmBudgetedPerturbations ahat Γ i`. -/
def IsRobustLinearFeasible (abar ahat : Matrix m n ℝ) (b Γ : m → ℝ) (x : n → ℝ) : Prop :=
  ∀ i, ∀ η ∈ SymmBudgetedPerturbations ahat Γ i, ∑ j, (abar i j + ahat i j * η j) * x j ≤ b i

lemma isRobustLinearFeasible_def (abar ahat : Matrix m n ℝ) (b Γ : m → ℝ) (x : n → ℝ) :
    IsRobustLinearFeasible abar ahat b Γ x =
      (∀ i, ∀ η ∈ SymmBudgetedPerturbations ahat Γ i,
        ∑ j, (abar i j + ahat i j * η j) * x j ≤ b i) := rfl

@[simp, grind =]
lemma isRobustLinearFeasible_iff {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x : n → ℝ} :
    IsRobustLinearFeasible abar ahat b Γ x ↔
      ∀ i, ∀ η ∈ SymmBudgetedPerturbations ahat Γ i,
        ∑ j, (abar i j + ahat i j * η j) * x j ≤ b i := Iff.rfl

/-- A robustly feasible vector satisfies every perturbed row inequality. -/
theorem IsRobustLinearFeasible.le_of_mem {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x : n → ℝ}
    (hx : IsRobustLinearFeasible abar ahat b Γ x) (i : m) {η : n → ℝ}
    (hη : η ∈ SymmBudgetedPerturbations ahat Γ i) :
    ∑ j, (abar i j + ahat i j * η j) * x j ≤ b i :=
  hx i η hη

/-- When every constraint budget `Γ i` is nonnegative, `IsRobustLinearFeasible` is equivalent to
satisfying `(A *ᵥ x) i ≤ b i` for every matrix `A ∈ symmBudgetedMatrixSet abar ahat Γ`. -/
theorem isRobustLinearFeasible_iff_forall_mem_symmBudgetedMatrixSet
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x : n → ℝ} (hΓ : ∀ i, 0 ≤ Γ i) :
    IsRobustLinearFeasible abar ahat b Γ x ↔
      ∀ A ∈ symmBudgetedMatrixSet abar ahat Γ, ∀ i, (A *ᵥ x) i ≤ b i := by
  classical
  constructor
  · intro hx A hA i
    obtain ⟨η, hη, hrow⟩ := hA i
    simpa [Matrix.mulVec, dotProduct, hrow] using hx i η hη
  · intro hM i₀ η₀ hη₀
    let A : Matrix m n ℝ := Matrix.of fun i j ↦
      if i = i₀ then abar i j + ahat i j * η₀ j else abar i j
    have hA : A ∈ symmBudgetedMatrixSet abar ahat Γ := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        exact ⟨η₀, hη₀, fun j ↦ by simp [A]⟩
      · exact ⟨0, zero_mem_symmBudgetedPerturbations_iff.mpr (hΓ i),
          fun j ↦ by simp [A, hi]⟩
    have hle := hM A hA i₀
    simpa [A, Matrix.mulVec, dotProduct] using hle

end PerturbationsAndFeasibility

/-! ### Exact supremum reduction to `Optimization.budgetPolytope` and dual form -/

section SupremumReduction

variable {m n : Type*} [Fintype n]

private lemma sum_perturbed_row_eq (abar ahat : Matrix m n ℝ) (x η : n → ℝ) (i : m) :
    ∑ j, (abar i j + ahat i j * η j) * x j =
      (∑ j, abar i j * x j) + ∑ j, (ahat i j * x j) * η j := by
  calc ∑ j, (abar i j + ahat i j * η j) * x j
      = ∑ j, (abar i j * x j + (ahat i j * x j) * η j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j, abar i j * x j) + ∑ j, (ahat i j * x j) * η j := Finset.sum_add_distrib

/-- Exact row-wise bridge between symmetric perturbations in `SymmBudgetedPerturbations ahat Γ i`
and nonnegative budget vectors in `Optimization.budgetPolytope n (Γ i)`. -/
theorem forall_mem_symmBudgetedPerturbations_iff_forall_mem_budgetPolytope
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x : n → ℝ} {i : m}
    (h_ahat : ∀ j, 0 ≤ ahat i j) :
    (∀ η ∈ SymmBudgetedPerturbations ahat Γ i,
        ∑ j, (abar i j + ahat i j * η j) * x j ≤ b i) ↔
      (∀ δ ∈ Optimization.budgetPolytope n (Γ i),
        (∑ j, abar i j * x j) + ∑ j, (ahat i j * |x j|) * δ j ≤ b i) := by
  classical
  constructor
  · intro h δ hδ
    let η : n → ℝ := fun j ↦ if 0 ≤ x j then δ j else -δ j
    have hη_abs : ∀ j, |η j| = δ j := fun j ↦ by
      dsimp [η]
      split_ifs
      · exact abs_of_nonneg (hδ.1 j).1
      · rw [abs_neg, abs_of_nonneg (hδ.1 j).1]
    have hη_mem : η ∈ SymmBudgetedPerturbations ahat Γ i := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [hη_abs j]; exact (hδ.1 j).2
      · calc ∑ j ∈ activeDeviationSet ahat i, |η j|
            = ∑ j ∈ activeDeviationSet ahat i, δ j := Finset.sum_congr rfl fun j _ ↦ hη_abs j
          _ ≤ ∑ j : n, δ j := Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hδ.1 j).1
          _ ≤ Γ i := hδ.2
    have hsum : ∑ j, (ahat i j * x j) * η j = ∑ j, (ahat i j * |x j|) * δ j :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp [η]
        split_ifs with hx
        · rw [abs_of_nonneg hx]
        · rw [abs_of_neg (not_le.mp hx)]
          ring
    have hi := h η hη_mem
    rwa [sum_perturbed_row_eq, hsum] at hi
  · intro h η hη
    let δ : n → ℝ := fun j ↦ if j ∈ activeDeviationSet ahat i then |η j| else 0
    have hδ_mem : δ ∈ Optimization.budgetPolytope n (Γ i) := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp [δ]
        split_ifs
        · exact ⟨abs_nonneg _, hη.1 j⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · calc ∑ j : n, δ j
            = ∑ j ∈ activeDeviationSet ahat i, |η j| := by
              simp only [δ, Finset.sum_ite_mem, Finset.univ_inter]
          _ ≤ Γ i := hη.2
    have hle : ∑ j, (ahat i j * x j) * η j ≤ ∑ j, (ahat i j * |x j|) * δ j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j ∈ activeDeviationSet ahat i
      · have hδj : δ j = |η j| := by simp only [δ, hj, ↓reduceIte]
        rw [hδj, mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (h_ahat j)
        calc x j * η j ≤ |x j * η j| := le_abs_self _
          _ = |x j| * |η j| := abs_mul _ _
      · have ha0 : ahat i j = 0 := ahat_eq_zero_of_not_mem_activeDeviationSet h_ahat hj
        rw [ha0]
        simp
    rw [sum_perturbed_row_eq]
    exact (add_le_add_right hle _).trans (h δ hδ_mem)

/-- Restricting `Optimization.budgetPolytope` from the full column index `n` to the active
deviation support `activeDeviationSet ahat i` preserves the set of linear objective values of
`fun j ↦ ahat i j * |x j|`. -/
theorem image_budgetPolytope_activeDeviationSet_eq
    {ahat : Matrix m n ℝ} (x : n → ℝ) (Γ : m → ℝ) {i : m} (h_ahat : ∀ j, 0 ≤ ahat i j) :
    ((fun δ : activeDeviationSet ahat i → ℝ ↦
        ∑ j, (ahat i j.1 * |x j.1|) * δ j) ''
        Optimization.budgetPolytope (activeDeviationSet ahat i) (Γ i)) =
      ((fun δ : n → ℝ ↦ ∑ j, (ahat i j * |x j|) * δ j) ''
        Optimization.budgetPolytope n (Γ i)) := by
  classical
  ext r
  simp only [Set.mem_image, Optimization.mem_budgetPolytope_iff]
  constructor
  · rintro ⟨δ', ⟨hbox', hsum'⟩, rfl⟩
    let δ : n → ℝ := fun j ↦ if hj : j ∈ activeDeviationSet ahat i then δ' ⟨j, hj⟩ else 0
    refine ⟨δ, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · dsimp [δ]
      split_ifs with hj
      · exact hbox' ⟨j, hj⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · calc ∑ j : n, δ j
          = ∑ j ∈ activeDeviationSet ahat i, δ j :=
            (sum_activeDeviationSet_eq_univ δ fun j hj ↦ by
              simp only [δ, hj, ↓reduceDIte]).symm
        _ = ∑ j : activeDeviationSet ahat i, δ' j := by
            rw [← Finset.sum_coe_sort (activeDeviationSet ahat i)]
            exact Finset.sum_congr rfl fun j _ ↦ by simp only [δ, j.2, ↓reduceDIte]
        _ ≤ Γ i := hsum'
    · calc ∑ j : n, (ahat i j * |x j|) * δ j
          = ∑ j ∈ activeDeviationSet ahat i, (ahat i j * |x j|) * δ j :=
            (sum_activeDeviationSet_eq_univ _ fun j hj ↦ by
              rw [ahat_eq_zero_of_not_mem_activeDeviationSet h_ahat hj]; simp).symm
        _ = ∑ j : activeDeviationSet ahat i, (ahat i j.1 * |x j.1|) * δ' j := by
            rw [← Finset.sum_coe_sort (activeDeviationSet ahat i)]
            exact Finset.sum_congr rfl fun j _ ↦ by simp only [δ, j.2, ↓reduceDIte]
  · rintro ⟨δ, ⟨hbox, hsum⟩, rfl⟩
    refine ⟨fun j ↦ δ j.1, ⟨fun j ↦ hbox j.1, ?_⟩, ?_⟩
    · calc ∑ j : activeDeviationSet ahat i, δ j.1
          = ∑ j ∈ activeDeviationSet ahat i, δ j :=
            Finset.sum_coe_sort (activeDeviationSet ahat i) δ
        _ ≤ ∑ j : n, δ j := Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hbox j).1
        _ ≤ Γ i := hsum
    · calc ∑ j : activeDeviationSet ahat i, (ahat i j.1 * |x j.1|) * δ j.1
          = ∑ j ∈ activeDeviationSet ahat i, (ahat i j * |x j|) * δ j :=
            Finset.sum_coe_sort (activeDeviationSet ahat i) fun j ↦ (ahat i j * |x j|) * δ j
        _ = ∑ j : n, (ahat i j * |x j|) * δ j :=
            sum_activeDeviationSet_eq_univ _ fun j hj ↦ by
              rw [ahat_eq_zero_of_not_mem_activeDeviationSet h_ahat hj]; simp

/-- Exact supremum equality between the active-support and full-column budgeted polytopes. -/
theorem sSup_budgetPolytope_activeDeviationSet_eq
    {ahat : Matrix m n ℝ} (x : n → ℝ) (Γ : m → ℝ) {i : m} (h_ahat : ∀ j, 0 ≤ ahat i j) :
    sSup ((fun δ : activeDeviationSet ahat i → ℝ ↦
        ∑ j, (ahat i j.1 * |x j.1|) * δ j) ''
        Optimization.budgetPolytope (activeDeviationSet ahat i) (Γ i)) =
      sSup ((fun δ : n → ℝ ↦ ∑ j, (ahat i j * |x j|) * δ j) ''
        Optimization.budgetPolytope n (Γ i)) := by
  rw [image_budgetPolytope_activeDeviationSet_eq x Γ h_ahat]

/-- Exact row-wise supremum reduction over `Optimization.budgetPolytope n (Γ i)`. -/
theorem forall_mem_symmBudgetedPerturbations_iff_sSup_budgetPolytope_le
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x : n → ℝ} {i : m}
    (h_ahat : ∀ j, 0 ≤ ahat i j) (hΓ : 0 ≤ Γ i) :
    (∀ η ∈ SymmBudgetedPerturbations ahat Γ i,
        ∑ j, (abar i j + ahat i j * η j) * x j ≤ b i) ↔
      (∑ j, abar i j * x j) +
        sSup ((fun δ ↦ ∑ j, (ahat i j * |x j|) * δ j) ''
          Optimization.budgetPolytope n (Γ i)) ≤ b i := by
  rw [forall_mem_symmBudgetedPerturbations_iff_forall_mem_budgetPolytope h_ahat]
  obtain ⟨δStar, hδStar_ext, hmax⟩ :=
    Optimization.exists_mem_extremePoints_budgetPolytope_isGreatest hΓ
      (fun j ↦ ahat i j * |x j|)
  rw [hmax.csSup_eq]
  constructor
  · intro h
    exact h δStar (extremePoints_subset hδStar_ext)
  · intro h δ hδ
    have hle : ∑ j, (ahat i j * |x j|) * δ j ≤ ∑ j, (ahat i j * |x j|) * δStar j :=
      hmax.2 ⟨δ, hδ, rfl⟩
    linarith

/-- Active-support version of the exact supremum reduction over
`Optimization.budgetPolytope (activeDeviationSet ahat i) (Γ i)`. -/
theorem forall_mem_symmBudgetedPerturbations_iff_sSup_activeDeviationSet_le
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x : n → ℝ} {i : m}
    (h_ahat : ∀ j, 0 ≤ ahat i j) (hΓ : 0 ≤ Γ i) :
    (∀ η ∈ SymmBudgetedPerturbations ahat Γ i,
        ∑ j, (abar i j + ahat i j * η j) * x j ≤ b i) ↔
      (∑ j, abar i j * x j) +
        sSup ((fun δ : activeDeviationSet ahat i → ℝ ↦
            ∑ j, (ahat i j.1 * |x j.1|) * δ j) ''
          Optimization.budgetPolytope (activeDeviationSet ahat i) (Γ i)) ≤ b i := by
  rw [sSup_budgetPolytope_activeDeviationSet_eq x Γ h_ahat]
  exact forall_mem_symmBudgetedPerturbations_iff_sSup_budgetPolytope_le h_ahat hΓ

/-- Dual `sInf` characterization of a robust row constraint via
`Optimization.sSup_budgetPolytope_eq_sInf_bertsimasSimDual`. -/
theorem forall_mem_symmBudgetedPerturbations_iff_sInf_bertsimasSimDual_le
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x : n → ℝ} {i : m}
    (h_ahat : ∀ j, 0 ≤ ahat i j) (hΓ : 0 ≤ Γ i) :
    (∀ η ∈ SymmBudgetedPerturbations ahat Γ i,
        ∑ j, (abar i j + ahat i j * η j) * x j ≤ b i) ↔
      (∑ j, abar i j * x j) +
        sInf ((fun pq : ℝ × (n → ℝ) ↦ Γ i * pq.1 + ∑ j, pq.2 j) ''
          {pq | Optimization.IsBertsimasSimDualFeasible
            (fun j ↦ ahat i j * |x j|) pq.1 pq.2}) ≤ b i := by
  rw [forall_mem_symmBudgetedPerturbations_iff_sSup_budgetPolytope_le h_ahat hΓ,
    Optimization.sSup_budgetPolytope_eq_sInf_bertsimasSimDual hΓ]

/-- Global supremum characterization of `IsRobustLinearFeasible`. -/
theorem isRobustLinearFeasible_iff_forall_sSup_le
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x : n → ℝ}
    (h_ahat : ∀ i j, 0 ≤ ahat i j) (hΓ : ∀ i, 0 ≤ Γ i) :
    IsRobustLinearFeasible abar ahat b Γ x ↔
      ∀ i, (∑ j, abar i j * x j) +
        sSup ((fun δ ↦ ∑ j, (ahat i j * |x j|) * δ j) ''
          Optimization.budgetPolytope n (Γ i)) ≤ b i :=
  forall_congr' fun i ↦
    forall_mem_symmBudgetedPerturbations_iff_sSup_budgetPolytope_le (h_ahat i) (hΓ i)

end SupremumReduction

/-! ### Bertsimas–Sim deterministic LP counterpart and strong equivalence -/

section BertsimasSimCounterpart

variable {m n : Type*} [Fintype n]

/-- Repaired Bertsimas–Sim deterministic LP counterpart feasibility predicate for `(x, y, z, p)`:
- nominal term plus protection dual cost `z i * Γ i + ∑ j ∈ J_i, p i j` is at most `b i`,
- `ahat i j * y j ≤ z i + p i j` for all `j ∈ activeDeviationSet ahat i`,
- `-y j ≤ x j ≤ y j` for all `j`, and `p i j ≥ 0` (`j ∈ J_i`), `y j ≥ 0`, `z i ≥ 0`. -/
def IsBertsimasSimWitness (abar ahat : Matrix m n ℝ) (b Γ : m → ℝ)
    (x y : n → ℝ) (z : m → ℝ) (p : m → n → ℝ) : Prop :=
  (∀ i, (∑ j, abar i j * x j) + z i * Γ i + ∑ j ∈ activeDeviationSet ahat i, p i j ≤ b i) ∧
  (∀ i, ∀ j ∈ activeDeviationSet ahat i, ahat i j * y j ≤ z i + p i j) ∧
  (∀ j, -y j ≤ x j ∧ x j ≤ y j) ∧
  (∀ i, ∀ j ∈ activeDeviationSet ahat i, 0 ≤ p i j) ∧
  (∀ j, 0 ≤ y j) ∧
  (∀ i, 0 ≤ z i)

lemma isBertsimasSimWitness_def (abar ahat : Matrix m n ℝ) (b Γ : m → ℝ)
    (x y : n → ℝ) (z : m → ℝ) (p : m → n → ℝ) :
    IsBertsimasSimWitness abar ahat b Γ x y z p =
      ((∀ i, (∑ j, abar i j * x j) + z i * Γ i +
          ∑ j ∈ activeDeviationSet ahat i, p i j ≤ b i) ∧
        (∀ i, ∀ j ∈ activeDeviationSet ahat i, ahat i j * y j ≤ z i + p i j) ∧
        (∀ j, -y j ≤ x j ∧ x j ≤ y j) ∧
        (∀ i, ∀ j ∈ activeDeviationSet ahat i, 0 ≤ p i j) ∧
        (∀ j, 0 ≤ y j) ∧
        (∀ i, 0 ≤ z i)) := rfl

@[simp, grind =]
lemma isBertsimasSimWitness_iff {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ}
    {x y : n → ℝ} {z : m → ℝ} {p : m → n → ℝ} :
    IsBertsimasSimWitness abar ahat b Γ x y z p ↔
      (∀ i, (∑ j, abar i j * x j) + z i * Γ i +
          ∑ j ∈ activeDeviationSet ahat i, p i j ≤ b i) ∧
        (∀ i, ∀ j ∈ activeDeviationSet ahat i, ahat i j * y j ≤ z i + p i j) ∧
        (∀ j, -y j ≤ x j ∧ x j ≤ y j) ∧
        (∀ i, ∀ j ∈ activeDeviationSet ahat i, 0 ≤ p i j) ∧
        (∀ j, 0 ≤ y j) ∧
        (∀ i, 0 ≤ z i) := Iff.rfl

section Projections
variable {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x y : n → ℝ} {z : m → ℝ} {p : m → n → ℝ}

/-- Row inequality constraint of a Bertsimas–Sim witness. -/
theorem IsBertsimasSimWitness.constraint_le (hw : IsBertsimasSimWitness abar ahat b Γ x y z p)
    (i : m) :
    (∑ j, abar i j * x j) + z i * Γ i + ∑ j ∈ activeDeviationSet ahat i, p i j ≤ b i :=
  hw.1 i

/-- Dual envelope inequality `ahat i j * y j ≤ z i + p i j` on `activeDeviationSet ahat i`. -/
theorem IsBertsimasSimWitness.dual_le (hw : IsBertsimasSimWitness abar ahat b Γ x y z p)
    (i : m) {j : n} (hj : j ∈ activeDeviationSet ahat i) :
    ahat i j * y j ≤ z i + p i j :=
  hw.2.1 i j hj

/-- Absolute value domination `|x j| ≤ y j` for a Bertsimas–Sim witness. -/
theorem IsBertsimasSimWitness.abs_le_y (hw : IsBertsimasSimWitness abar ahat b Γ x y z p)
    (j : n) : |x j| ≤ y j :=
  _root_.abs_le.mpr (hw.2.2.1 j)

/-- Nonnegativity of `p i j` on `activeDeviationSet ahat i`. -/
theorem IsBertsimasSimWitness.p_nonneg (hw : IsBertsimasSimWitness abar ahat b Γ x y z p)
    (i : m) {j : n} (hj : j ∈ activeDeviationSet ahat i) : 0 ≤ p i j :=
  hw.2.2.2.1 i j hj

/-- Nonnegativity of `y j`. -/
theorem IsBertsimasSimWitness.y_nonneg (hw : IsBertsimasSimWitness abar ahat b Γ x y z p)
    (j : n) : 0 ≤ y j :=
  hw.2.2.2.2.1 j

/-- Nonnegativity of `z i`. -/
theorem IsBertsimasSimWitness.z_nonneg (hw : IsBertsimasSimWitness abar ahat b Γ x y z p)
    (i : m) : 0 ≤ z i :=
  hw.2.2.2.2.2 i

end Projections

/-- **Exact Bertsimas–Sim LP Reformulation**: when `0 ≤ ahat i j` and `0 ≤ Γ i`, `x` is robustly
feasible iff there exist auxiliary variables `(y, z, p)` satisfying `IsBertsimasSimWitness`. -/
theorem isRobustLinearFeasible_iff_exists_bertsimasSimWitness
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x : n → ℝ}
    (h_ahat : ∀ i j, 0 ≤ ahat i j) (hΓ : ∀ i, 0 ≤ Γ i) :
    IsRobustLinearFeasible abar ahat b Γ x ↔
      ∃ y z p, IsBertsimasSimWitness abar ahat b Γ x y z p := by
  classical
  constructor
  · intro hx
    have hrow : ∀ i : m, ∃ π : ℝ, ∃ q : n → ℝ,
        Optimization.IsBertsimasSimDualFeasible (fun j ↦ ahat i j * |x j|) π q ∧
          (∑ j, abar i j * x j) + π * Γ i + ∑ j ∈ activeDeviationSet ahat i, q j ≤ b i := by
      intro i
      obtain ⟨δStar, hδStar_ext, πStar, qStar, hdual, hEq⟩ :=
        Optimization.exists_extremePoint_and_bertsimasSimDual_eq (hΓ i)
          (fun j ↦ ahat i j * |x j|)
      have hfeas_row :=
        (forall_mem_symmBudgetedPerturbations_iff_forall_mem_budgetPolytope (h_ahat i)).mp
          (hx i) δStar (extremePoints_subset hδStar_ext)
      have hsub : ∑ j ∈ activeDeviationSet ahat i, qStar j ≤ ∑ j : n, qStar j :=
        Finset.sum_le_univ_sum_of_nonneg hdual.2.1
      refine ⟨πStar, qStar, hdual, ?_⟩
      linarith [hEq]
    choose z p hp_dual hp_row using hrow
    refine ⟨fun j ↦ |x j|, z, p, hp_row, fun i j _ ↦ (hp_dual i).2.2 j,
      fun j ↦ ⟨neg_abs_le (x j), le_abs_self (x j)⟩, fun i j _ ↦ (hp_dual i).2.1 j,
      fun j ↦ abs_nonneg (x j), fun i ↦ (hp_dual i).1⟩
  · rintro ⟨y, z, p, hw⟩ i
    rw [forall_mem_symmBudgetedPerturbations_iff_forall_mem_budgetPolytope (h_ahat i)]
    intro δ hδ
    let q : n → ℝ := fun j ↦ if j ∈ activeDeviationSet ahat i then p i j else 0
    have hdual : Optimization.IsBertsimasSimDualFeasible (fun j ↦ ahat i j * |x j|) (z i) q := by
      refine ⟨hw.z_nonneg i, fun j ↦ ?_, fun j ↦ ?_⟩
      · dsimp [q]
        split_ifs with hj
        · exact hw.p_nonneg i hj
        · exact le_rfl
      · by_cases hj : j ∈ activeDeviationSet ahat i
        · have h1 : ahat i j * |x j| ≤ ahat i j * y j :=
            mul_le_mul_of_nonneg_left (hw.abs_le_y j) (h_ahat i j)
          have h2 : ahat i j * y j ≤ z i + p i j := hw.dual_le i hj
          have hq : q j = p i j := by simp only [q, hj, ↓reduceIte]
          rw [hq]
          exact h1.trans h2
        · have ha0 : ahat i j = 0 := ahat_eq_zero_of_not_mem_activeDeviationSet (h_ahat i) hj
          have hq : q j = 0 := by simp only [q, hj, ↓reduceIte]
          dsimp only
          rw [ha0, hq, zero_mul, add_zero]
          exact hw.z_nonneg i
    have hweak := Optimization.bertsimasSim_weak_duality hδ hdual
    have hq_sum : ∑ j : n, q j = ∑ j ∈ activeDeviationSet ahat i, p i j := by
      simp only [q, Finset.sum_ite_mem, Finset.univ_inter]
    have hrow := hw.constraint_le i
    linarith

/-- Optimality of `x` for the robust LP `min {c ⬝ᵥ x | IsRobustLinearFeasible abar ahat b Γ x}`.
-/
def IsRobustLinearOptimal (abar ahat : Matrix m n ℝ) (b Γ : m → ℝ) (c x : n → ℝ) : Prop :=
  IsRobustLinearFeasible abar ahat b Γ x ∧
    ∀ x', IsRobustLinearFeasible abar ahat b Γ x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isRobustLinearOptimal_def (abar ahat : Matrix m n ℝ) (b Γ : m → ℝ) (c x : n → ℝ) :
    IsRobustLinearOptimal abar ahat b Γ c x =
      (IsRobustLinearFeasible abar ahat b Γ x ∧
        ∀ x', IsRobustLinearFeasible abar ahat b Γ x' → c ⬝ᵥ x ≤ c ⬝ᵥ x') := rfl

@[simp, grind =]
lemma isRobustLinearOptimal_iff {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {c x : n → ℝ} :
    IsRobustLinearOptimal abar ahat b Γ c x ↔
      IsRobustLinearFeasible abar ahat b Γ x ∧
        ∀ x', IsRobustLinearFeasible abar ahat b Γ x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' := Iff.rfl

/-- Optimality of `(x, y, z, p)` for the Bertsimas–Sim deterministic LP counterpart. -/
def IsBertsimasSimOptimal (abar ahat : Matrix m n ℝ) (b Γ : m → ℝ)
    (c x y : n → ℝ) (z : m → ℝ) (p : m → n → ℝ) : Prop :=
  IsBertsimasSimWitness abar ahat b Γ x y z p ∧
    ∀ x' y' z' p', IsBertsimasSimWitness abar ahat b Γ x' y' z' p' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isBertsimasSimOptimal_def (abar ahat : Matrix m n ℝ) (b Γ : m → ℝ)
    (c x y : n → ℝ) (z : m → ℝ) (p : m → n → ℝ) :
    IsBertsimasSimOptimal abar ahat b Γ c x y z p =
      (IsBertsimasSimWitness abar ahat b Γ x y z p ∧
        ∀ x' y' z' p',
          IsBertsimasSimWitness abar ahat b Γ x' y' z' p' → c ⬝ᵥ x ≤ c ⬝ᵥ x') := rfl

@[simp, grind =]
lemma isBertsimasSimOptimal_iff {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ}
    {c x y : n → ℝ} {z : m → ℝ} {p : m → n → ℝ} :
    IsBertsimasSimOptimal abar ahat b Γ c x y z p ↔
      IsBertsimasSimWitness abar ahat b Γ x y z p ∧
        ∀ x' y' z' p',
          IsBertsimasSimWitness abar ahat b Γ x' y' z' p' → c ⬝ᵥ x ≤ c ⬝ᵥ x' := Iff.rfl

/-- Exact equivalence of robust LP optimal solutions and Bertsimas–Sim LP optimal solutions. -/
theorem isRobustLinearOptimal_iff_exists_isBertsimasSimOptimal
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {c x : n → ℝ}
    (h_ahat : ∀ i j, 0 ≤ ahat i j) (hΓ : ∀ i, 0 ≤ Γ i) :
    IsRobustLinearOptimal abar ahat b Γ c x ↔
      ∃ y z p, IsBertsimasSimOptimal abar ahat b Γ c x y z p := by
  constructor
  · rintro ⟨hx, hopt⟩
    obtain ⟨y, z, p, hw⟩ :=
      (isRobustLinearFeasible_iff_exists_bertsimasSimWitness h_ahat hΓ).mp hx
    refine ⟨y, z, p, hw, fun x' y' z' p' hw' ↦ hopt x' ?_⟩
    exact (isRobustLinearFeasible_iff_exists_bertsimasSimWitness h_ahat hΓ).mpr ⟨y', z', p', hw'⟩
  · rintro ⟨y, z, p, hw, hopt⟩
    refine ⟨(isRobustLinearFeasible_iff_exists_bertsimasSimWitness h_ahat hΓ).mpr
      ⟨y, z, p, hw⟩, fun x' hx' ↦ ?_⟩
    obtain ⟨y', z', p', hw'⟩ :=
      (isRobustLinearFeasible_iff_exists_bertsimasSimWitness h_ahat hΓ).mp hx'
    exact hopt x' y' z' p' hw'

/-- Exact equality of optimal objective infima between the robust LP and its Bertsimas–Sim
deterministic LP counterpart. -/
theorem sInf_robustObj_eq_sInf_bertsimasSimObj
    {abar ahat : Matrix m n ℝ} (b Γ : m → ℝ) (c : n → ℝ)
    (h_ahat : ∀ i j, 0 ≤ ahat i j) (hΓ : ∀ i, 0 ≤ Γ i) :
    sInf ((c ⬝ᵥ ·) '' {x | IsRobustLinearFeasible abar ahat b Γ x}) =
      sInf ((fun w : (n → ℝ) × (n → ℝ) × (m → ℝ) × (m → n → ℝ) ↦ c ⬝ᵥ w.1) ''
        {w | IsBertsimasSimWitness abar ahat b Γ w.1 w.2.1 w.2.2.1 w.2.2.2}) := by
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, z, p, hw⟩ :=
      (isRobustLinearFeasible_iff_exists_bertsimasSimWitness h_ahat hΓ).mp hx
    exact ⟨(x, y, z, p), hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.1, (isRobustLinearFeasible_iff_exists_bertsimasSimWitness h_ahat hΓ).mpr
      ⟨w.2.1, w.2.2.1, w.2.2.2, hw⟩, rfl⟩

section StrongDualityAttainment

private def bsRhs (b : m → ℝ) : (m ⊕ (m × n) ⊕ n) → ℝ :=
  Sum.elim (-b) (Sum.elim 0 0)

private def bsCost (c : n → ℝ) : (n ⊕ n ⊕ m ⊕ (m × n)) → ℝ :=
  Sum.elim c (Sum.elim (-c) (Sum.elim 0 0))

private lemma bsCost_dotProduct [Fintype m] (c : n → ℝ)
    (w : (n ⊕ n ⊕ m ⊕ (m × n)) → ℝ) :
    bsCost (m := m) c ⬝ᵥ w = c ⬝ᵥ fun j ↦ w (.inl j) - w (.inr (.inl j)) := by
  simp only [bsCost, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

section Helpers

variable [Fintype m] [DecidableEq n]

private noncomputable def bsRowMatrix (abar ahat : Matrix m n ℝ) (Γ : m → ℝ) :
    Matrix (m ⊕ (m × n) ⊕ n) (n ⊕ n ⊕ m ⊕ (m × n)) ℝ :=
  let _ := Classical.decEq m
  Matrix.of fun row col ↦
    match row, col with
    | .inl i, .inl j => -abar i j
    | .inl i, .inr (.inl j) => abar i j
    | .inl i, .inr (.inr (.inl i')) => if i' = i then -Γ i else 0
    | .inl i, .inr (.inr (.inr (i', j'))) =>
        if i' = i ∧ j' ∈ activeDeviationSet ahat i then -1 else 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl (i, j)), .inr (.inl j') =>
        if j ∈ activeDeviationSet ahat i ∧ j' = j then -ahat i j else 0
    | .inr (.inl (i, j)), .inr (.inr (.inl i')) =>
        if j ∈ activeDeviationSet ahat i ∧ i' = i then 1 else 0
    | .inr (.inl (i, j)), .inr (.inr (.inr (i', j'))) =>
        if j ∈ activeDeviationSet ahat i ∧ (i', j') = (i, j) then 1 else 0
    | .inr (.inr j), .inl j' => if j' = j then -1 else 0
    | .inr (.inr j), .inr (.inl j') => if j' = j then 2 else 0
    | .inr (.inr _), .inr (.inr _) => 0

private lemma bsRowMatrix_mulVec_inl (abar ahat : Matrix m n ℝ) (Γ : m → ℝ)
    (w : (n ⊕ n ⊕ m ⊕ (m × n)) → ℝ) (i : m) :
    (bsRowMatrix abar ahat Γ *ᵥ w) (.inl i) =
      -(∑ j, abar i j * (w (.inl j) - w (.inr (.inl j)))) -
        w (.inr (.inr (.inl i))) * Γ i -
        ∑ j ∈ activeDeviationSet ahat i, w (.inr (.inr (.inr (i, j)))) := by
  classical
  simp only [bsRowMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
  have h1 : ∑ j : n, -abar i j * w (.inl j) + ∑ j : n, abar i j * w (.inr (.inl j)) =
      -(∑ j : n, abar i j * (w (.inl j) - w (.inr (.inl j)))) := by
    simp only [mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
    ring
  have h2 : ∑ i' : m, (if i' = i then -Γ i else 0) * w (.inr (.inr (.inl i'))) =
      -(w (.inr (.inr (.inl i))) * Γ i) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have h3 : ∑ p : m × n,
      (if p.1 = i ∧ p.2 ∈ activeDeviationSet ahat i then (-1 : ℝ) else 0) *
        w (.inr (.inr (.inr p))) =
      -(∑ j ∈ activeDeviationSet ahat i, w (.inr (.inr (.inr (i, j))))) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i' : m,
        (∑ j : n, (if i' = i ∧ j ∈ activeDeviationSet ahat i then (-1 : ℝ) else 0) *
          w (.inr (.inr (.inr (i', j))))) =
        if i' = i then -(∑ j ∈ activeDeviationSet ahat i, w (.inr (.inr (.inr (i, j)))))
        else 0 := fun i' ↦ by
      by_cases hi : i' = i
      · subst hi
        simp only [true_and, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_mem,
          Finset.univ_inter, Finset.sum_neg_distrib, ↓reduceIte]
      · simp [hi]
    rw [Finset.sum_congr rfl fun i' _ ↦ hinner i']
    simp
  linarith

private lemma bsRowMatrix_mulVec_inr_inl (abar ahat : Matrix m n ℝ) (Γ : m → ℝ)
    (w : (n ⊕ n ⊕ m ⊕ (m × n)) → ℝ) (i : m) (j : n) :
    (bsRowMatrix abar ahat Γ *ᵥ w) (.inr (.inl (i, j))) =
      if j ∈ activeDeviationSet ahat i then
        w (.inr (.inr (.inl i))) + w (.inr (.inr (.inr (i, j)))) -
          ahat i j * w (.inr (.inl j))
      else 0 := by
  classical
  simp only [bsRowMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    zero_mul, Finset.sum_const_zero, zero_add]
  by_cases hj : j ∈ activeDeviationSet ahat i
  · have h1 : ∑ j' : n, (if j ∈ activeDeviationSet ahat i ∧ j' = j then -ahat i j else 0) *
        w (.inr (.inl j')) = -(ahat i j * w (.inr (.inl j))) := by
      simp only [hj, true_and, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have h2 : ∑ i' : m, (if j ∈ activeDeviationSet ahat i ∧ i' = i then (1 : ℝ) else 0) *
        w (.inr (.inr (.inl i'))) = w (.inr (.inr (.inl i))) := by
      simp only [hj, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    have h3 : ∑ p : m × n,
        (if j ∈ activeDeviationSet ahat i ∧ p = (i, j) then (1 : ℝ) else 0) *
          w (.inr (.inr (.inr p))) = w (.inr (.inr (.inr (i, j)))) := by
      simp only [hj, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    rw [h1, h2, h3]
    simp only [hj, ↓reduceIte]
    ring
  · simp only [hj, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]

private lemma bsRowMatrix_mulVec_inr_inr (abar ahat : Matrix m n ℝ) (Γ : m → ℝ)
    (w : (n ⊕ n ⊕ m ⊕ (m × n)) → ℝ) (j : n) :
    (bsRowMatrix abar ahat Γ *ᵥ w) (.inr (.inr j)) =
      2 * w (.inr (.inl j)) - w (.inl j) := by
  classical
  simp only [bsRowMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

private lemma isIneqPrimalFeasible_bsRowMatrix_to_witness
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {w : (n ⊕ n ⊕ m ⊕ (m × n)) → ℝ}
    (hw : LinearProgramming.IsIneqPrimalFeasible (bsRowMatrix abar ahat Γ) (bsRhs b) w) :
    IsBertsimasSimWitness abar ahat b Γ
      (fun j ↦ w (.inl j) - w (.inr (.inl j)))
      (fun j ↦ w (.inr (.inl j)))
      (fun i ↦ w (.inr (.inr (.inl i))))
      (fun i j ↦ w (.inr (.inr (.inr (i, j))))) := by
  refine ⟨fun i ↦ ?_, fun i j hj ↦ ?_, fun j ↦ ⟨?_, ?_⟩, fun i j _ ↦ ?_, fun j ↦ ?_,
    fun i ↦ ?_⟩
  · have hi := hw.le_mulVec (.inl i)
    rw [bsRowMatrix_mulVec_inl] at hi
    dsimp [bsRhs] at hi
    linarith
  · have hij := hw.le_mulVec (.inr (.inl (i, j)))
    rw [bsRowMatrix_mulVec_inr_inl] at hij
    simp only [hj, ↓reduceIte, bsRhs, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply] at hij
    linarith
  · linarith [hw.nonneg (.inl j)]
  · have hj := hw.le_mulVec (.inr (.inr j))
    rw [bsRowMatrix_mulVec_inr_inr] at hj
    dsimp [bsRhs] at hj
    linarith
  · exact hw.nonneg (.inr (.inr (.inr (i, j))))
  · exact hw.nonneg (.inr (.inl j))
  · exact hw.nonneg (.inr (.inr (.inl i)))

private lemma witness_to_isIneqPrimalFeasible_bsRowMatrix
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {x y : n → ℝ} {z : m → ℝ} {p : m → n → ℝ}
    (hw : IsBertsimasSimWitness abar ahat b Γ x y z p) :
    LinearProgramming.IsIneqPrimalFeasible (bsRowMatrix abar ahat Γ) (bsRhs b)
      (Sum.elim (fun j ↦ x j + y j) (Sum.elim y (Sum.elim z
        (fun ij ↦ if ij.2 ∈ activeDeviationSet ahat ij.1 then p ij.1 ij.2 else 0)))) := by
  let w : (n ⊕ n ⊕ m ⊕ (m × n)) → ℝ :=
    Sum.elim (fun j ↦ x j + y j) (Sum.elim y (Sum.elim z
      (fun ij ↦ if ij.2 ∈ activeDeviationSet ahat ij.1 then p ij.1 ij.2 else 0)))
  have hw_inl : ∀ j, w (.inl j) = x j + y j := fun _ ↦ rfl
  have hw_y : ∀ j, w (.inr (.inl j)) = y j := fun _ ↦ rfl
  have hw_z : ∀ i, w (.inr (.inr (.inl i))) = z i := fun _ ↦ rfl
  have hw_p : ∀ i j, w (.inr (.inr (.inr (i, j)))) =
      if j ∈ activeDeviationSet ahat i then p i j else 0 := fun _ _ ↦ rfl
  have hrhs_inl : ∀ i, bsRhs (n := n) b (.inl i) = -b i := fun _ ↦ rfl
  have hrhs_inrl : ∀ p, bsRhs (n := n) b (.inr (.inl p)) = 0 := fun _ ↦ rfl
  have hrhs_inrr : ∀ j, bsRhs (n := n) b (.inr (.inr j)) = 0 := fun _ ↦ rfl
  change LinearProgramming.IsIneqPrimalFeasible (bsRowMatrix abar ahat Γ) (bsRhs b) w
  refine ⟨?_, ?_⟩
  · rintro (i | ⟨i, j⟩ | j)
    · rw [bsRowMatrix_mulVec_inl, hrhs_inl, hw_z]
      have hsum : ∑ j : n, abar i j * (w (.inl j) - w (.inr (.inl j))) = ∑ j, abar i j * x j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hw_inl, hw_y]; ring
      have hp : ∑ j ∈ activeDeviationSet ahat i, w (.inr (.inr (.inr (i, j)))) =
          ∑ j ∈ activeDeviationSet ahat i, p i j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hw_p]; simp only [hj, ↓reduceIte]
      rw [hsum, hp]
      linarith [hw.constraint_le i]
    · rw [bsRowMatrix_mulVec_inr_inl, hrhs_inrl]
      split_ifs with hj
      · rw [hw_z, hw_p, hw_y]; simp only [hj, ↓reduceIte]
        linarith [hw.dual_le i hj]
      · exact le_rfl
    · rw [bsRowMatrix_mulVec_inr_inr, hrhs_inrr, hw_y, hw_inl]
      linarith [(hw.2.2.1 j).2]
  · rintro (j | j | i | ⟨i, j⟩)
    · rw [hw_inl]; linarith [(hw.2.2.1 j).1]
    · rw [hw_y]; exact hw.y_nonneg j
    · rw [hw_z]; exact hw.z_nonneg i
    · rw [hw_p]
      split_ifs with hj
      · exact hw.p_nonneg i hj
      · exact le_rfl

end Helpers

/-- **Optimal attainment for the Bertsimas–Sim LP counterpart**: if a robust LP is feasible and its
objective `c ⬝ᵥ x` is bounded below on the robust feasible set, then there exists an optimal
Bertsimas–Sim solution `(xStar, yStar, zStar, pStar)`. -/
theorem exists_isBertsimasSimOptimal_of_bddBelow [Finite m]
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {c : n → ℝ}
    (h_ahat : ∀ i j, 0 ≤ ahat i j) (hΓ : ∀ i, 0 ≤ Γ i)
    (hfeas : ∃ x, IsRobustLinearFeasible abar ahat b Γ x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsRobustLinearFeasible abar ahat b Γ x})) :
    ∃ x y z p, IsBertsimasSimOptimal abar ahat b Γ c x y z p := by
  classical
  let _ := Fintype.ofFinite m
  obtain ⟨x₀, hx₀⟩ := hfeas
  obtain ⟨y₀, z₀, p₀, hw₀⟩ :=
    (isRobustLinearFeasible_iff_exists_bertsimasSimWitness h_ahat hΓ).mp hx₀
  have hP : ∃ w, LinearProgramming.IsIneqPrimalFeasible (bsRowMatrix abar ahat Γ) (bsRhs b) w :=
    ⟨_, witness_to_isIneqPrimalFeasible_bsRowMatrix hw₀⟩
  obtain ⟨L, hL⟩ := hbdd
  have hbdd' : BddBelow
      ((bsCost (m := m) c ⬝ᵥ ·) ''
        {w | LinearProgramming.IsIneqPrimalFeasible (bsRowMatrix abar ahat Γ) (bsRhs b) w}) := by
    refine ⟨L, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [bsCost_dotProduct]
    have hbw := isIneqPrimalFeasible_bsRowMatrix_to_witness hw
    have hrx := (isRobustLinearFeasible_iff_exists_bertsimasSimWitness h_ahat hΓ).mpr
      ⟨_, _, _, hbw⟩
    exact hL ⟨_, hrx, rfl⟩
  obtain ⟨wStar, _, hwOpt, -, -⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hP hbdd'
  refine ⟨fun j ↦ wStar (.inl j) - wStar (.inr (.inl j)), fun j ↦ wStar (.inr (.inl j)),
    fun i ↦ wStar (.inr (.inr (.inl i))), fun i j ↦ wStar (.inr (.inr (.inr (i, j)))),
    isIneqPrimalFeasible_bsRowMatrix_to_witness hwOpt.isIneqPrimalFeasible, ?_⟩
  intro x' y' z' p' hw'
  have hle := hwOpt.le_dotProduct (witness_to_isIneqPrimalFeasible_bsRowMatrix hw')
  rw [bsCost_dotProduct, bsCost_dotProduct] at hle
  simpa using hle

/-- **Optimal attainment for the robust LP**: if a robust LP is feasible and its objective is
bounded below on the robust feasible set, then it attains an optimal solution `xStar`. -/
theorem exists_isRobustLinearOptimal_of_bddBelow [Finite m]
    {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ} {c : n → ℝ}
    (h_ahat : ∀ i j, 0 ≤ ahat i j) (hΓ : ∀ i, 0 ≤ Γ i)
    (hfeas : ∃ x, IsRobustLinearFeasible abar ahat b Γ x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsRobustLinearFeasible abar ahat b Γ x})) :
    ∃ x, IsRobustLinearOptimal abar ahat b Γ c x := by
  obtain ⟨x, y, z, p, hopt⟩ :=
    exists_isBertsimasSimOptimal_of_bddBelow h_ahat hΓ hfeas hbdd
  exact ⟨x, (isRobustLinearOptimal_iff_exists_isBertsimasSimOptimal h_ahat hΓ).mpr
    ⟨y, z, p, hopt⟩⟩

end StrongDualityAttainment

end BertsimasSimCounterpart

/-! ### Monotonicity in protection level `Γ`, endpoints, and normalized parameterization -/

section MonotonicityAndCaseStudy

variable {m n : Type*} [Fintype n]

/-- Increasing the constraint protection budgets `Γ₁ ≤ Γ₂` shrinks the robust feasible set. -/
theorem isRobustLinearFeasible_anti_budget {abar ahat : Matrix m n ℝ} {b Γ₁ Γ₂ : m → ℝ}
    {x : n → ℝ} (hΓ : ∀ i, Γ₁ i ≤ Γ₂ i) :
    IsRobustLinearFeasible abar ahat b Γ₂ x → IsRobustLinearFeasible abar ahat b Γ₁ x :=
  fun hx i η hη ↦ hx i η (symmBudgetedPerturbations_mono_budget (hΓ i) hη)

/-- Increasing the constraint protection budgets `Γ₁ ≤ Γ₂` cannot decrease the optimal robust
objective value. -/
theorem sInf_robustObj_mono_budget {abar ahat : Matrix m n ℝ} {b Γ₁ Γ₂ : m → ℝ} {c : n → ℝ}
    (hΓ : ∀ i, Γ₁ i ≤ Γ₂ i)
    (hfeas₂ : ∃ x, IsRobustLinearFeasible abar ahat b Γ₂ x)
    (hbdd₁ : BddBelow ((c ⬝ᵥ ·) '' {x | IsRobustLinearFeasible abar ahat b Γ₁ x})) :
    sInf ((c ⬝ᵥ ·) '' {x | IsRobustLinearFeasible abar ahat b Γ₁ x}) ≤
      sInf ((c ⬝ᵥ ·) '' {x | IsRobustLinearFeasible abar ahat b Γ₂ x}) := by
  obtain ⟨x₂, hx₂⟩ := hfeas₂
  refine csInf_le_csInf hbdd₁ ⟨c ⬝ᵥ x₂, x₂, hx₂, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, isRobustLinearFeasible_anti_budget hΓ hx, rfl⟩

/-- At zero protection budgets `Γ = 0` (with `0 ≤ ahat`), robust feasibility collapses to the
deterministic nominal linear constraints `∀ i, ∑ j, abar i j * x j ≤ b i`. -/
theorem isRobustLinearFeasible_zero_budget_iff {abar ahat : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} (h_ahat : ∀ i j, 0 ≤ ahat i j) :
    IsRobustLinearFeasible abar ahat b 0 x ↔ ∀ i, ∑ j, abar i j * x j ≤ b i := by
  refine forall_congr' fun i ↦ ?_
  rw [forall_mem_symmBudgetedPerturbations_iff_forall_mem_budgetPolytope (h_ahat i)]
  simp [Optimization.budgetPolytope_zero]

/-- Whenever every protection budget satisfies `(activeDeviationSet ahat i).card ≤ Γ i`, the
budget cap is redundant and robust feasibility equals worst-case box feasibility over
`[abar - ahat, abar + ahat]`. -/
theorem isRobustLinearFeasible_of_card_le_budget_iff {abar ahat : Matrix m n ℝ} {b Γ : m → ℝ}
    {x : n → ℝ} (h_ahat : ∀ i j, 0 ≤ ahat i j)
    (hΓ : ∀ i, ((activeDeviationSet ahat i).card : ℝ) ≤ Γ i) :
    IsRobustLinearFeasible abar ahat b Γ x ↔
      ∀ i, (∑ j, abar i j * x j) + ∑ j, ahat i j * |x j| ≤ b i := by
  classical
  refine forall_congr' fun i ↦ ?_
  rw [forall_mem_symmBudgetedPerturbations_iff_forall_mem_budgetPolytope (h_ahat i)]
  constructor
  · intro h
    let δ : n → ℝ := fun j ↦ if j ∈ activeDeviationSet ahat i then 1 else 0
    have hδ : δ ∈ Optimization.budgetPolytope n (Γ i) := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp [δ]; split_ifs <;> norm_num
      · calc ∑ j : n, δ j
            = ((activeDeviationSet ahat i).card : ℝ) := by
              simp only [δ, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
                mul_one]
          _ ≤ Γ i := hΓ i
    have hsum : ∑ j, (ahat i j * |x j|) * δ j = ∑ j, ahat i j * |x j| := by
      calc ∑ j, (ahat i j * |x j|) * δ j
          = ∑ j ∈ activeDeviationSet ahat i, ahat i j * |x j| := by
            simp only [δ, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ j, ahat i j * |x j| := sum_activeDeviationSet_eq_univ _ fun j hj ↦ by
            rw [ahat_eq_zero_of_not_mem_activeDeviationSet (h_ahat i) hj]; simp
    have hi := h δ hδ
    rwa [hsum] at hi
  · intro h δ hδ
    have hle : ∑ j, (ahat i j * |x j|) * δ j ≤ ∑ j, ahat i j * |x j| :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_of_le_one_right (mul_nonneg (h_ahat i j) (abs_nonneg _)) (hδ.1 j).2
    linarith [h]

end MonotonicityAndCaseStudy

section ScaledIntervals

variable {m n : Type*}

/-- Scaled symmetric interval `[nominal - halfWidth * γ, nominal + halfWidth * γ]` associated with
the scalar protection parameter `γ ∈ [0, 1]`. -/
def scaledInterval (nominal halfWidth γ : ℝ) : Set ℝ :=
  Set.Icc (nominal - halfWidth * γ) (nominal + halfWidth * γ)

lemma scaledInterval_def (nominal halfWidth γ : ℝ) :
    scaledInterval nominal halfWidth γ =
      Set.Icc (nominal - halfWidth * γ) (nominal + halfWidth * γ) := rfl

@[simp, grind =]
lemma mem_scaledInterval_iff {nominal halfWidth γ v : ℝ} :
    v ∈ scaledInterval nominal halfWidth γ ↔
      nominal - halfWidth * γ ≤ v ∧ v ≤ nominal + halfWidth * γ := Iff.rfl

/-- Increasing the scalar protection level `γ` widens `scaledInterval` when `0 ≤ halfWidth`. -/
theorem scaledInterval_mono (nominal : ℝ) {halfWidth γ₁ γ₂ : ℝ}
    (hhw : 0 ≤ halfWidth) (hγ : γ₁ ≤ γ₂) :
    scaledInterval nominal halfWidth γ₁ ⊆ scaledInterval nominal halfWidth γ₂ := by
  intro v hv
  have hmul : halfWidth * γ₁ ≤ halfWidth * γ₂ := mul_le_mul_of_nonneg_left hγ hhw
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

/-- At `γ = 0`, `scaledInterval nominal halfWidth 0` reduces to the singleton `{nominal}`. -/
theorem scaledInterval_zero (nominal halfWidth : ℝ) :
    scaledInterval nominal halfWidth 0 = {nominal} := by
  simp [scaledInterval_def]

/-- At `γ = 1`, `scaledInterval nominal halfWidth 1` is the full box `[nominal - halfWidth,
nominal + halfWidth]`. -/
theorem scaledInterval_one (nominal halfWidth : ℝ) :
    scaledInterval nominal halfWidth 1 = Set.Icc (nominal - halfWidth) (nominal + halfWidth) := by
  simp [scaledInterval_def]

/-- Matrix box of entries lying in `scaledInterval (abar i j) (ahat i j) γ`. -/
def scaledMatrixSet (abar ahat : Matrix m n ℝ) (γ : ℝ) : Set (Matrix m n ℝ) :=
  {A | ∀ i j, A i j ∈ scaledInterval (abar i j) (ahat i j) γ}

lemma scaledMatrixSet_def (abar ahat : Matrix m n ℝ) (γ : ℝ) :
    scaledMatrixSet abar ahat γ =
      {A | ∀ i j, A i j ∈ scaledInterval (abar i j) (ahat i j) γ} := rfl

@[simp, grind =]
lemma mem_scaledMatrixSet_iff {abar ahat A : Matrix m n ℝ} {γ : ℝ} :
    A ∈ scaledMatrixSet abar ahat γ ↔
      ∀ i j, A i j ∈ scaledInterval (abar i j) (ahat i j) γ := Iff.rfl

/-- `scaledMatrixSet` is monotone in `γ` when all half-widths are nonnegative. -/
theorem scaledMatrixSet_mono (abar : Matrix m n ℝ) {ahat : Matrix m n ℝ} {γ₁ γ₂ : ℝ}
    (h_ahat : ∀ i j, 0 ≤ ahat i j) (hγ : γ₁ ≤ γ₂) :
    scaledMatrixSet abar ahat γ₁ ⊆ scaledMatrixSet abar ahat γ₂ :=
  fun _ hA i j ↦ scaledInterval_mono (abar i j) (h_ahat i j) hγ (hA i j)

/-- At `γ = 0`, `scaledMatrixSet abar ahat 0` is the nominal singleton `{abar}`. -/
theorem scaledMatrixSet_zero (abar ahat : Matrix m n ℝ) :
    scaledMatrixSet abar ahat 0 = {abar} := by
  ext A
  simp [scaledMatrixSet_def, scaledInterval_zero, Matrix.ext_iff]

/-- At `γ = 1`, `scaledMatrixSet abar ahat 1` is the full matrix box
`[abar - ahat, abar + ahat]`. -/
theorem scaledMatrixSet_one (abar ahat : Matrix m n ℝ) :
    scaledMatrixSet abar ahat 1 =
      {A | ∀ i j, A i j ∈ Set.Icc (abar i j - ahat i j) (abar i j + ahat i j)} := by
  ext A
  simp [scaledMatrixSet_def, scaledInterval_one]

end ScaledIntervals

section NormalizedBudget

variable {m n : Type*} [Fintype n]

/-- Feasibility across all realizations in `scaledMatrixSet abar ahat γ` equals the explicit
worst-case inequality `(∑ j, abar i j * x j) + γ * ∑ j, ahat i j * |x j| ≤ b i` whenever
`0 ≤ γ` and `0 ≤ ahat`. -/
theorem forall_mem_scaledMatrixSet_iff {abar ahat : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    {γ : ℝ} (h_ahat : ∀ i j, 0 ≤ ahat i j) (hγ : 0 ≤ γ) :
    (∀ A ∈ scaledMatrixSet abar ahat γ, ∀ i, (A *ᵥ x) i ≤ b i) ↔
      ∀ i, (∑ j, abar i j * x j) + γ * ∑ j, ahat i j * |x j| ≤ b i := by
  classical
  constructor
  · intro h i
    let A : Matrix m n ℝ := Matrix.of fun i' j ↦
      if 0 ≤ x j then abar i' j + ahat i' j * γ else abar i' j - ahat i' j * γ
    have hA : A ∈ scaledMatrixSet abar ahat γ := fun i' j ↦ by
      have hmul : 0 ≤ ahat i' j * γ := mul_nonneg (h_ahat i' j) hγ
      dsimp [A]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hAi := h A hA i
    have hsum : (A *ᵥ x) i = (∑ j, abar i j * x j) + γ * ∑ j, ahat i j * |x j| := by
      have h1 : ∀ j : n, A i j * x j = abar i j * x j + γ * (ahat i j * |x j|) := fun j ↦ by
        dsimp [A]
        split_ifs with hx
        · rw [abs_of_nonneg hx]; ring
        · rw [abs_of_neg (not_le.mp hx)]; ring
      simp [Matrix.mulVec, dotProduct, h1, Finset.sum_add_distrib, Finset.mul_sum]
    rwa [hsum] at hAi
  · intro h A hA i
    have hrow : (A *ᵥ x) i ≤ (∑ j, abar i j * x j) + γ * ∑ j, ahat i j * |x j| := by
      have hsum : (A *ᵥ x) i =
          (∑ j, abar i j * x j) + ∑ j, (A i j - abar i j) * x j := by
        calc (A *ᵥ x) i = ∑ j, (abar i j * x j + (A i j - abar i j) * x j) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ j, abar i j * x j) + ∑ j, (A i j - abar i j) * x j := Finset.sum_add_distrib
      have hdev : ∑ j, (A i j - abar i j) * x j ≤ γ * ∑ j, ahat i j * |x j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        obtain ⟨hlo, hhi⟩ := hA i j
        have habs : |A i j - abar i j| ≤ ahat i j * γ :=
          _root_.abs_le.mpr ⟨by linarith, by linarith⟩
        calc (A i j - abar i j) * x j
            ≤ |(A i j - abar i j) * x j| := le_abs_self _
          _ = |A i j - abar i j| * |x j| := abs_mul _ _
          _ ≤ (ahat i j * γ) * |x j| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          _ = γ * (ahat i j * |x j|) := by ring
      linarith
    exact hrow.trans (h i)

/-- Normalized row budget `γ * |(activeDeviationSet ahat i)|` mapping a scalar protection level
`γ ∈ [0, 1]` to `[0, |J_i|]`. -/
noncomputable def normalizedBudget (ahat : Matrix m n ℝ) (γ : ℝ) (i : m) : ℝ :=
  γ * ((activeDeviationSet ahat i).card : ℝ)

lemma normalizedBudget_def (ahat : Matrix m n ℝ) (γ : ℝ) (i : m) :
    normalizedBudget ahat γ i = γ * ((activeDeviationSet ahat i).card : ℝ) := rfl

lemma normalizedBudget_nonneg (ahat : Matrix m n ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (i : m) :
    0 ≤ normalizedBudget ahat γ i :=
  mul_nonneg hγ (Nat.cast_nonneg _)

/-- Increasing the scalar protection level `γ₁ ≤ γ₂` shrinks the robust feasible set under
`normalizedBudget`. -/
theorem isRobustLinearFeasible_normalizedBudget_anti {abar ahat : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    IsRobustLinearFeasible abar ahat b (normalizedBudget ahat γ₂) x →
      IsRobustLinearFeasible abar ahat b (normalizedBudget ahat γ₁) x :=
  isRobustLinearFeasible_anti_budget fun _ ↦
    mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)

/-- At `γ = 0`, `IsRobustLinearFeasible` with `normalizedBudget ahat 0` reduces to the
deterministic nominal constraints. -/
theorem isRobustLinearFeasible_normalizedBudget_zero {abar ahat : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} (h_ahat : ∀ i j, 0 ≤ ahat i j) :
    IsRobustLinearFeasible abar ahat b (normalizedBudget ahat 0) x ↔
      ∀ i, ∑ j, abar i j * x j ≤ b i := by
  have h0 : normalizedBudget ahat 0 = 0 := funext fun _ ↦ by simp [normalizedBudget]
  rw [h0]
  exact isRobustLinearFeasible_zero_budget_iff h_ahat

/-- At `γ = 1`, `IsRobustLinearFeasible` with `normalizedBudget ahat 1` equals full worst-case box
feasibility over `[abar - ahat, abar + ahat]`. -/
theorem isRobustLinearFeasible_normalizedBudget_one {abar ahat : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} (h_ahat : ∀ i j, 0 ≤ ahat i j) :
    IsRobustLinearFeasible abar ahat b (normalizedBudget ahat 1) x ↔
      ∀ i, (∑ j, abar i j * x j) + ∑ j, ahat i j * |x j| ≤ b i :=
  isRobustLinearFeasible_of_card_le_budget_iff h_ahat fun _ ↦ by
    simp [normalizedBudget]

/-- Case-study interval sanity check: for nominal `50` and half-width `5`, protection levels
`0`, `0.5`, and `1` yield `{50}`, `[47.5, 52.5]`, and `[45, 55]`. -/
theorem caseStudy_load_interval_witness :
    scaledInterval 50 5 0 = {50} ∧
      scaledInterval 50 5 (1 / 2) = Set.Icc (47.5 : ℝ) 52.5 ∧
      scaledInterval 50 5 1 = Set.Icc (45 : ℝ) 55 := by
  refine ⟨scaledInterval_zero 50 5, ?_, ?_⟩
  · norm_num [scaledInterval_def]
  · norm_num [scaledInterval_def]

end NormalizedBudget

/-! ### Nontrivial `Fin 2` witnesses -/

section Fin2Witnesses

private lemma fin2_eta_mem {ahat : Matrix (Fin 2) (Fin 2) ℝ} {Γ η : Fin 2 → ℝ}
    {i : Fin 2} (h1 : ∀ j, |η j| ≤ 1) (hsum : ∑ j : Fin 2, |η j| ≤ Γ i) :
    η ∈ SymmBudgetedPerturbations ahat Γ i :=
  ⟨h1, (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans hsum⟩

/-- Active deviation supports, explicit `IsBertsimasSimWitness`, robust feasibility, and tight
worst-case perturbation realization on a `2 × 2` system with fractional budget `Γ = 3 / 2`. -/
theorem fin2_bertsimasSim_feasible_and_activeSupport_witnesses :
    let abar : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![-1, 3]]
    let ahat : Matrix (Fin 2) (Fin 2) ℝ := ![![4, 1], ![0, 4]]
    let b : Fin 2 → ℝ := ![5, 1]
    let Γ : Fin 2 → ℝ := fun _ ↦ (3 / 2 : ℝ)
    let x : Fin 2 → ℝ := ![1, -2]
    let y : Fin 2 → ℝ := ![1, 2]
    let z : Fin 2 → ℝ := ![2, 0]
    let p : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 8]]
    activeDeviationSet ahat 0 = ({0, 1} : Finset (Fin 2)) ∧
      activeDeviationSet ahat 1 = ({1} : Finset (Fin 2)) ∧
      IsBertsimasSimWitness abar ahat b Γ x y z p ∧
      IsRobustLinearFeasible abar ahat b Γ x ∧
      (∑ j : Fin 2, (abar 0 j + ahat 0 j * (![1, -(1 / 2)] : Fin 2 → ℝ) j) * x j = b 0) := by
  intro abar ahat b Γ x y z p
  have hact0 : activeDeviationSet ahat 0 = ({0, 1} : Finset (Fin 2)) := by
    ext j
    fin_cases j <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_activeDeviationSet_iff] <;>
      norm_num [ahat]
  have hact1 : activeDeviationSet ahat 1 = ({1} : Finset (Fin 2)) := by
    ext j
    fin_cases j <;>
      simp only [Finset.mem_singleton, mem_activeDeviationSet_iff] <;>
      norm_num [ahat]
  have hw : IsBertsimasSimWitness abar ahat b Γ x y z p := by
    refine ⟨fun i ↦ ?_, fun i j hj ↦ ?_, fun j ↦ ?_, fun i j _ ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · change (∑ j, abar 0 j * x j) + z 0 * Γ 0 +
            ∑ j ∈ activeDeviationSet ahat 0, p 0 j ≤ b 0
        rw [hact0, Fin.sum_univ_two, Finset.sum_pair (by decide)]
        norm_num [abar, b, Γ, x, z, p]
      · change (∑ j, abar 1 j * x j) + z 1 * Γ 1 +
            ∑ j ∈ activeDeviationSet ahat 1, p 1 j ≤ b 1
        rw [hact1, Fin.sum_univ_two, Finset.sum_singleton]
        norm_num [abar, b, Γ, x, z, p]
    · fin_cases i <;> fin_cases j <;> simp [ahat] at hj <;> norm_num [ahat, y, z, p]
    · fin_cases j <;> norm_num [x, y]
    · fin_cases i <;> fin_cases j <;> norm_num [p]
    · fin_cases j <;> norm_num [y]
    · fin_cases i <;> norm_num [z]
  have h_ahat : ∀ i j : Fin 2, 0 ≤ ahat i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ahat]
  have hΓ : ∀ i : Fin 2, 0 ≤ Γ i := fun _ ↦ by norm_num [Γ]
  refine ⟨hact0, hact1, hw, ?_, ?_⟩
  · exact (isRobustLinearFeasible_iff_exists_bertsimasSimWitness h_ahat hΓ).mpr ⟨y, z, p, hw⟩
  · rw [Fin.sum_univ_two]; norm_num [abar, ahat, b, x]

/-- Optimality and tightness witnesses on the `2 × 2` system: `x = ![1, -2]` is
`IsRobustLinearOptimal` and `(x, y, z, p)` is `IsBertsimasSimOptimal` for `c = ![-10, 1]`
attaining `-12`, while tightening `b 0` from `5` to `4` renders `x` robustly infeasible. -/
theorem fin2_robust_optimal_and_tightness_witnesses :
    let abar : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![-1, 3]]
    let ahat : Matrix (Fin 2) (Fin 2) ℝ := ![![4, 1], ![0, 4]]
    let b : Fin 2 → ℝ := ![5, 1]
    let bTight : Fin 2 → ℝ := ![4, 1]
    let Γ : Fin 2 → ℝ := fun _ ↦ (3 / 2 : ℝ)
    let c : Fin 2 → ℝ := ![-10, 1]
    let x : Fin 2 → ℝ := ![1, -2]
    let y : Fin 2 → ℝ := ![1, 2]
    let z : Fin 2 → ℝ := ![2, 0]
    let p : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 8]]
    IsRobustLinearOptimal abar ahat b Γ c x ∧
      IsBertsimasSimOptimal abar ahat b Γ c x y z p ∧
      c ⬝ᵥ x = -12 ∧
      ¬ IsRobustLinearFeasible abar ahat bTight Γ x ∧
      ¬ ∃ y' z' p', IsBertsimasSimWitness abar ahat bTight Γ x y' z' p' := by
  intro abar ahat b bTight Γ c x y z p
  have hbase := fin2_bertsimasSim_feasible_and_activeSupport_witnesses
  dsimp only at hbase
  have hη0 : (![1, -(1 / 2)] : Fin 2 → ℝ) ∈ SymmBudgetedPerturbations ahat Γ 0 :=
    fin2_eta_mem (fun j ↦ by fin_cases j <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num [Γ])
  have hη1 : (![0, -1] : Fin 2 → ℝ) ∈ SymmBudgetedPerturbations ahat Γ 1 :=
    fin2_eta_mem (fun j ↦ by fin_cases j <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num [Γ])
  have h_ahat : ∀ i j : Fin 2, 0 ≤ ahat i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ahat]
  have hΓ : ∀ i : Fin 2, 0 ≤ Γ i := fun _ ↦ by norm_num [Γ]
  have hoptR : IsRobustLinearOptimal abar ahat b Γ c x := by
    refine ⟨hbase.2.2.2.1, fun x' hx' ↦ ?_⟩
    have h0 := hx'.le_of_mem 0 hη0
    have h1 := hx'.le_of_mem 1 hη1
    rw [Fin.sum_univ_two] at h0 h1
    norm_num [abar, ahat, b] at h0 h1
    simp only [dotProduct, Fin.sum_univ_two, c, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith
  have hnotR : ¬ IsRobustLinearFeasible abar ahat bTight Γ x := by
    intro h
    have h0 := h.le_of_mem 0 hη0
    rw [Fin.sum_univ_two] at h0
    norm_num [abar, ahat, x, bTight] at h0
  refine ⟨hoptR, ⟨hbase.2.2.1, fun x' y' z' p' hw' ↦ hoptR.2 x' ?_⟩, ?_, hnotR, ?_⟩
  · exact (isRobustLinearFeasible_iff_exists_bertsimasSimWitness h_ahat hΓ).mpr ⟨y', z', p', hw'⟩
  · simp [dotProduct, Fin.sum_univ_two, c, x]
    norm_num
  · rintro ⟨y', z', p', hw'⟩
    exact hnotR
      ((isRobustLinearFeasible_iff_exists_bertsimasSimWitness h_ahat hΓ).mpr ⟨y', z', p', hw'⟩)

end Fin2Witnesses

end Papers.arxiv_1906_01867

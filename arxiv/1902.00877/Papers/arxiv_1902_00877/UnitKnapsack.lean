module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vittorio Latorre, "Topology Optimization with Bilevel Knapsack: An Efficient 51 Lines MATLAB Code",
arXiv:1902.00877 (v1), https://arxiv.org/abs/1902.00877v1. Original paper copyright (c) 2019
Vittorio Latorre, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Optimization.Combinatorial.Greedy
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unit-Weight 0–1 Knapsack Subproblem and Sensitivity Analysis for Topology Optimization

This module formalizes the upper-level binary knapsack subproblem, SIMP versus quadratic
sensitivity invariance on binary designs, descending-sort greedy optimality, the sign discrepancy
in the printed unit-weight reformulation, and the sorting and query-complexity bounds for
Vittorio Latorre, *"Topology Optimization with Bilevel Knapsack: An Efficient 51 Lines MATLAB
Code"*, `arXiv:1902.00877v1`.

## Main declarations

- **Weighted and unit-weight 0–1 knapsack formulations**:
  `Papers.arxiv_1902_00877.IsWeightedKnapsackFeasible`,
  `Papers.arxiv_1902_00877.IsUnitKnapsackFeasible`,
  `Papers.arxiv_1902_00877.knapsackLinearObj`,
  `Papers.arxiv_1902_00877.solidSupport`,
  `Papers.arxiv_1902_00877.isWeightedKnapsackFeasible_const_one_iff`,
  `Papers.arxiv_1902_00877.knapsackLinearObj_eq_sum_solidSupport`,
  `Papers.arxiv_1902_00877.sum_eq_card_solidSupport_of_isBinaryVec`,
  `Papers.arxiv_1902_00877.isUnitKnapsackFeasible_iff_card_le_natFloor`,
  `Papers.arxiv_1902_00877.isUnitKnapsackFeasible_zero`,
  `Papers.arxiv_1902_00877.isUnitKnapsackFeasible_one`,
  `Papers.arxiv_1902_00877.lpFractionalityRate_eq_zero_of_isUnitKnapsackFeasible`,
  `Papers.arxiv_1902_00877.lpFractionalityRate_pos_of_mem_Ioo`.
- **Descending-sort greedy top-`K` solver and global optimality**:
  `Papers.arxiv_1902_00877.greedyTopKDesign`,
  `Papers.arxiv_1902_00877.greedyUnitKnapsackDesign`,
  `Papers.arxiv_1902_00877.isBinaryVec_greedyTopKDesign`,
  `Papers.arxiv_1902_00877.isBinaryVec_greedyUnitKnapsackDesign`,
  `Papers.arxiv_1902_00877.solidSupport_greedyTopKDesign_eq_chainPrefix`,
  `Papers.arxiv_1902_00877.card_solidSupport_greedyTopKDesign`,
  `Papers.arxiv_1902_00877.sum_greedyTopKDesign`,
  `Papers.arxiv_1902_00877.isUnitKnapsackFeasible_greedyUnitKnapsackDesign`,
  `Papers.arxiv_1902_00877.knapsackLinearObj_le_greedyTopKDesign_of_card_eq`,
  `Papers.arxiv_1902_00877.knapsackLinearObj_le_greedyTopKDesign_of_sum_eq`,
  `Papers.arxiv_1902_00877.knapsackLinearObj_le_greedyUnitKnapsackDesign`,
  `Papers.arxiv_1902_00877.isMaxOn_knapsackLinearObj_greedyUnitKnapsackDesign`,
  `Papers.arxiv_1902_00877.exists_antitone_greedyUnitKnapsackDesign_optimal`,
  `Papers.arxiv_1902_00877.knapsackLinearObj_neg`,
  `Papers.arxiv_1902_00877.isMinOn_knapsackLinearObj_iff_isMaxOn_neg`,
  `Papers.arxiv_1902_00877.isMinOn_knapsackLinearObj_greedyUnitKnapsackDesign_of_nonpos`.
- **Binary `p > 1` penalization invariance and `p = 1` density erasure**:
  `Papers.arxiv_1902_00877.simpSensitivity`,
  `Papers.arxiv_1902_00877.quadSensitivity`,
  `Papers.arxiv_1902_00877.simpSensitivity_two_eq_quadSensitivity`,
  `Papers.arxiv_1902_00877.simpSensitivity_one_eq_half_strain`,
  `Papers.arxiv_1902_00877.rpow_eq_self_of_isBinary`,
  `Papers.arxiv_1902_00877.simpSensitivity_eq_half_mul_quadSensitivity_of_isBinaryVec`,
  `Papers.arxiv_1902_00877.knapsackLinearObj_smul`,
  `Papers.arxiv_1902_00877.isMaxOn_knapsackLinearObj_smul_iff`,
  `Papers.arxiv_1902_00877.isMinOn_knapsackLinearObj_smul_iff`,
  `Papers.arxiv_1902_00877.isMaxOn_simpSensitivity_iff_quadSensitivity`,
  `Papers.arxiv_1902_00877.isMinOn_neg_simpSensitivity_iff_quadSensitivity`,
  `Papers.arxiv_1902_00877.isMaxOn_unitKnapsack_simpSensitivity_iff_quadSensitivity`,
  `Papers.arxiv_1902_00877.isMinOn_unitKnapsack_neg_simpSensitivity_iff_quadSensitivity`.
- **Printed sign discrepancy and sorting/query complexity**:
  `Papers.arxiv_1902_00877.knapsackLinearObj_nonpos_of_neg_coeff`,
  `Papers.arxiv_1902_00877.knapsackLinearObj_eq_zero_iff_of_neg_coeff`,
  `Papers.arxiv_1902_00877.unique_zero_maximizer_of_neg_coeff`,
  `Papers.arxiv_1902_00877.greedyUnitKnapsackDesign_lt_zero_of_neg_coeff`,
  `Papers.arxiv_1902_00877.insertDesc`,
  `Papers.arxiv_1902_00877.insertDescComparisons`,
  `Papers.arxiv_1902_00877.insertionSortDesc`,
  `Papers.arxiv_1902_00877.insertionSortComparisons`,
  `Papers.arxiv_1902_00877.insertionSortDesc_perm`,
  `Papers.arxiv_1902_00877.length_insertionSortDesc`,
  `Papers.arxiv_1902_00877.pairwise_ge_insertionSortDesc`,
  `Papers.arxiv_1902_00877.insertionSortComparisons_le_sq`,
  `Papers.arxiv_1902_00877.not_exists_sublinear_query_unitKnapsack_solver`.

## Source correspondence

- **Section 1 (hard `{0, 1}` void-solid designs vs. fractional densities, lines 73–85) &
  Section 5.2 (lines 444–445)**:
  `lpFractionalityRate_eq_zero_of_isUnitKnapsackFeasible`,
  `lpFractionalityRate_pos_of_mem_Ioo`.
- **Section 2, Eq. (2) (weighted upper-level 0–1 knapsack constraint, line 121)**:
  `IsWeightedKnapsackFeasible`, `knapsackLinearObj`, `solidSupport`,
  `isWeightedKnapsackFeasible_const_one_iff`.
- **Section 2, Eq. (4) & Eq. (5) (adjoint sensitivity for exponent `p`,
  `p > 1` binary invariance, `p = 1` density erasure, and `p = 2` specialization,
  lines 147–155)**:
  `simpSensitivity`, `quadSensitivity`, `simpSensitivity_two_eq_quadSensitivity`,
  `simpSensitivity_one_eq_half_strain`, `rpow_eq_self_of_isBinary`,
  `simpSensitivity_eq_half_mul_quadSensitivity_of_isBinaryVec`,
  `isMaxOn_simpSensitivity_iff_quadSensitivity`,
  `isMinOn_neg_simpSensitivity_iff_quadSensitivity`.
- **Section 2, Eq. (6) (same-size elements unit-weight knapsack problem,
  lines 160–169)**:
  `IsUnitKnapsackFeasible`, `sum_eq_card_solidSupport_of_isBinaryVec`,
  `isUnitKnapsackFeasible_iff_card_le_natFloor`,
  `unique_zero_maximizer_of_neg_coeff`,
  `greedyUnitKnapsackDesign_lt_zero_of_neg_coeff`.
- **Section 3 (descending-sort greedy upper-level solver and runtime discussion,
  lines 196–199)**:
  `greedyTopKDesign`, `greedyUnitKnapsackDesign`,
  `knapsackLinearObj_le_greedyTopKDesign_of_card_eq`,
  `knapsackLinearObj_le_greedyUnitKnapsackDesign`,
  `isMaxOn_knapsackLinearObj_greedyUnitKnapsackDesign`,
  `exists_antitone_greedyUnitKnapsackDesign_optimal`,
  `isMinOn_knapsackLinearObj_greedyUnitKnapsackDesign_of_nonpos`,
  `insertionSortDesc`, `insertionSortComparisons`,
  `insertionSortComparisons_le_sq`,
  `not_exists_sublinear_query_unitKnapsack_solver`.

## Formalization Notes

1. **Sign convention in Eq. (6) (`arXiv:1902.00877v1`, Section 2, lines 160–169)**:
   Line 160 defines $c_e = -\rho_e \mathbf{u}_e^T \mathbf{K}_e \mathbf{u}_e < 0$ for minimizing
   $\Phi(\mathbf{u}, \boldsymbol\rho) = \sum_{e=1}^n c_e(\mathbf{u})\rho_e$ in Eq. (2),
   whereas Eq. (6) flips $\min$ to $\max \sum_{e=1}^n c_e(\mathbf{u})\rho_e$ without
   negating $c_e$. Under $c_e < 0$ and $V \ge 0$, literal maximization of $\sum_e c_e \rho_e$ over
   binary designs has the all-void vector $\boldsymbol\rho = 0$ as its unique global maximizer,
   strictly dominating the descending-sort top-$K$ design whenever $n \ge 1$ and $V \ge 1$
   (`unique_zero_maximizer_of_neg_coeff`, `greedyUnitKnapsackDesign_lt_zero_of_neg_coeff`).
   Maximizing positive element strain energies $w_e = -c_e \ge 0$ (equivalently minimizing
   $\sum_e c_e \rho_e$) recovers the exact greedy top-$K$ optimum described in Section 3
   (`isMaxOn_knapsackLinearObj_greedyUnitKnapsackDesign`,
   `isMinOn_knapsackLinearObj_greedyUnitKnapsackDesign_of_nonpos`).
2. **Complexity terminology for same-size 0–1 knapsack (`arXiv:1902.00877v1`, Abstract line 59,
   Section 1 line 77, Section 3 lines 196 and 199)**:
   The text refers to solving the same-size 0–1 knapsack subproblem via sorting in
   "sub-polynomial time" (contrasting with NP-hardness of general weighted 0–1 knapsack). For $n$
   independent element sensitivities, comparison sorting runs in polynomial time
   (`insertionSortComparisons_le_sq`), while any deterministic algorithm querying fewer than $n$
   coordinates fails to find a global maximizer on some strictly positive instance whenever
   $1 \le K < n$ (`not_exists_sublinear_query_unitKnapsack_solver`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1902_00877

/-! ### Weighted and unit-weight 0–1 knapsack formulations -/

section KnapsackFormulations

variable {E : Type*} [Fintype E]

/-- Feasibility for the weighted 0–1 knapsack constraint: `ρ` is binary and its volume-weighted
sum `∑ e, v e * ρ e` does not exceed the prescribed budget `V`. -/
def IsWeightedKnapsackFeasible (v : E → ℝ) (V : ℝ) (ρ : E → ℝ) : Prop :=
  Optimization.IsBinaryVec ρ ∧ ∑ e : E, v e * ρ e ≤ V

lemma isWeightedKnapsackFeasible_def (v : E → ℝ) (V : ℝ) (ρ : E → ℝ) :
    IsWeightedKnapsackFeasible v V ρ =
      (Optimization.IsBinaryVec ρ ∧ ∑ e : E, v e * ρ e ≤ V) := by rfl

@[simp, grind =]
lemma isWeightedKnapsackFeasible_iff {v : E → ℝ} {V : ℝ} {ρ : E → ℝ} :
    IsWeightedKnapsackFeasible v V ρ ↔ Optimization.IsBinaryVec ρ ∧ ∑ e : E, v e * ρ e ≤ V :=
  Iff.rfl

/-- Feasibility for the unit-weight (same-size elements) 0–1 knapsack constraint: `ρ` is binary
and `∑ e, ρ e ≤ V`. -/
def IsUnitKnapsackFeasible (V : ℝ) (ρ : E → ℝ) : Prop :=
  Optimization.IsBinaryVec ρ ∧ ∑ e : E, ρ e ≤ V

lemma isUnitKnapsackFeasible_def (V : ℝ) (ρ : E → ℝ) :
    IsUnitKnapsackFeasible V ρ = (Optimization.IsBinaryVec ρ ∧ ∑ e : E, ρ e ≤ V) := by rfl

@[simp, grind =]
lemma isUnitKnapsackFeasible_iff {V : ℝ} {ρ : E → ℝ} :
    IsUnitKnapsackFeasible V ρ ↔ Optimization.IsBinaryVec ρ ∧ ∑ e : E, ρ e ≤ V := Iff.rfl

/-- Linear knapsack objective functional `∑ e, c e * ρ e` over finite element index type `E`. -/
def knapsackLinearObj (c : E → ℝ) (ρ : E → ℝ) : ℝ :=
  ∑ e : E, c e * ρ e

lemma knapsackLinearObj_def (c : E → ℝ) (ρ : E → ℝ) :
    knapsackLinearObj c ρ = ∑ e : E, c e * ρ e := by rfl

@[simp, grind =]
lemma knapsackLinearObj_apply (c : E → ℝ) (ρ : E → ℝ) :
    knapsackLinearObj c ρ = ∑ e : E, c e * ρ e := by rfl

/-- Finite support `{e : E | ρ e = 1}` of solid elements in a design vector `ρ`. -/
noncomputable def solidSupport (ρ : E → ℝ) : Finset E :=
  @Finset.filter E (fun e ↦ ρ e = 1) (Classical.decPred _) Finset.univ

lemma solidSupport_def (ρ : E → ℝ) :
    solidSupport ρ = @Finset.filter E (fun e ↦ ρ e = 1) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_solidSupport_iff {ρ : E → ℝ} {e : E} :
    e ∈ solidSupport ρ ↔ ρ e = 1 := by
  simp [solidSupport]

/-- Weighted 0–1 knapsack feasibility with unit element volumes `v = fun _ ↦ 1` coincides with
`IsUnitKnapsackFeasible`. -/
theorem isWeightedKnapsackFeasible_const_one_iff {V : ℝ} {ρ : E → ℝ} :
    IsWeightedKnapsackFeasible (fun _ ↦ (1 : ℝ)) V ρ ↔ IsUnitKnapsackFeasible V ρ := by
  simp

/-- On any binary design `ρ`, the linear objective `knapsackLinearObj c ρ` equals the sum of `c`
over `solidSupport ρ`. -/
theorem knapsackLinearObj_eq_sum_solidSupport (c : E → ℝ) {ρ : E → ℝ}
    (hρ : Optimization.IsBinaryVec ρ) :
    knapsackLinearObj c ρ = ∑ e ∈ solidSupport ρ, c e := by
  rw [knapsackLinearObj_apply, solidSupport_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases (Optimization.isBinary_iff _).mp (Optimization.isBinaryVec_iff.mp hρ e) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For any binary design `ρ`, the total mass `∑ e, ρ e` equals the cardinality of
`solidSupport ρ`. -/
theorem sum_eq_card_solidSupport_of_isBinaryVec {ρ : E → ℝ} (hρ : Optimization.IsBinaryVec ρ) :
    ∑ e : E, ρ e = ((solidSupport ρ).card : ℝ) := by
  have h := knapsackLinearObj_eq_sum_solidSupport (fun _ ↦ (1 : ℝ)) hρ
  simpa using h

/-- For nonnegative volume budget `0 ≤ V`, unit-weight 0–1 knapsack feasibility is equivalent to
binarity of `ρ` together with `(solidSupport ρ).card ≤ ⌊V⌋₊`. -/
theorem isUnitKnapsackFeasible_iff_card_le_natFloor {V : ℝ} {ρ : E → ℝ} (hV : 0 ≤ V) :
    IsUnitKnapsackFeasible V ρ ↔ Optimization.IsBinaryVec ρ ∧ (solidSupport ρ).card ≤ ⌊V⌋₊ := by
  rw [isUnitKnapsackFeasible_iff]
  refine ⟨fun ⟨hρ, hSum⟩ ↦ ⟨hρ, ?_⟩, fun ⟨hρ, hCard⟩ ↦ ⟨hρ, ?_⟩⟩
  · rw [sum_eq_card_solidSupport_of_isBinaryVec hρ] at hSum
    exact (Nat.le_floor_iff hV).mpr hSum
  · rw [sum_eq_card_solidSupport_of_isBinaryVec hρ]
    exact (Nat.le_floor_iff hV).mp hCard

/-- The all-void design `0` is unit-knapsack feasible whenever `0 ≤ V`. -/
theorem isUnitKnapsackFeasible_zero {V : ℝ} (hV : 0 ≤ V) :
    IsUnitKnapsackFeasible V (0 : E → ℝ) :=
  ⟨Optimization.isBinaryVec_zero, by simpa using hV⟩

/-- The all-solid design `1` is unit-knapsack feasible whenever `(Fintype.card E : ℝ) ≤ V`. -/
theorem isUnitKnapsackFeasible_one {V : ℝ} (hV : (Fintype.card E : ℝ) ≤ V) :
    IsUnitKnapsackFeasible V (1 : E → ℝ) :=
  ⟨Optimization.isBinaryVec_one, by simpa using hV⟩

/-- Every unit-knapsack feasible design is purely void-solid and therefore has zero LP
fractionality rate (`lpFractionalityRate ρ = 0`). -/
theorem lpFractionalityRate_eq_zero_of_isUnitKnapsackFeasible {V : ℝ} {ρ : E → ℝ}
    (h : IsUnitKnapsackFeasible V ρ) :
    Optimization.lpFractionalityRate ρ = 0 := by
  rcases isEmpty_or_nonempty E with hEmpty | hNonempty
  · simp [Optimization.lpFractionalityRate_apply, Fintype.card_eq_zero]
  · exact Optimization.lpFractionalityRate_eq_zero_iff_isBinaryVec.mpr h.1

/-- Any continuous density vector possessing at least one intermediate gray element
`0 < ρ e ∧ ρ e < 1` has strictly positive LP fractionality rate. -/
theorem lpFractionalityRate_pos_of_mem_Ioo {ρ : E → ℝ} (h : ∃ e : E, 0 < ρ e ∧ ρ e < 1) :
    0 < Optimization.lpFractionalityRate ρ := by
  rcases h with ⟨e, he0, he1⟩
  have hNonempty : Nonempty E := ⟨e⟩
  have hNotBin : ¬ Optimization.IsBinary (ρ e) := by
    rw [Optimization.isBinary_iff]
    rintro (h0 | h1) <;> linarith
  have hMem : e ∈ Optimization.fractionalCoords ρ :=
    Optimization.mem_fractionalCoords_iff.mpr hNotBin
  have hCardPos : 0 < (Optimization.fractionalCoords ρ).card := Finset.card_pos.mpr ⟨e, hMem⟩
  rw [Optimization.lpFractionalityRate_apply]
  exact div_pos (Nat.cast_pos.mpr hCardPos) (Nat.cast_pos.mpr Fintype.card_pos)

end KnapsackFormulations

/-! ### Descending-sort greedy top-`K` solver and global optimality -/

section GreedyDefs

variable {E : Type*} {n : ℕ}

/-- Greedy top-`K` binary design along enumeration `σ : Fin n ≃ E`, setting the first `K`
elements in `σ`-order to `1` and all remaining elements to `0`. -/
def greedyTopKDesign (σ : Fin n ≃ E) (K : ℕ) (e : E) : ℝ :=
  if (σ.symm e).val < K then 1 else 0

lemma greedyTopKDesign_def (σ : Fin n ≃ E) (K : ℕ) (e : E) :
    greedyTopKDesign σ K e = if (σ.symm e).val < K then 1 else 0 := by rfl

@[simp, grind =]
lemma greedyTopKDesign_apply (σ : Fin n ≃ E) (K : ℕ) (e : E) :
    greedyTopKDesign σ K e = if (σ.symm e).val < K then 1 else 0 := by rfl

/-- Greedy unit-weight 0–1 knapsack design for volume budget `V` along enumeration `σ : Fin n ≃ E`,
selecting the first `min n ⌊V⌋₊` elements. -/
noncomputable def greedyUnitKnapsackDesign (σ : Fin n ≃ E) (V : ℝ) : E → ℝ :=
  greedyTopKDesign σ (min n ⌊V⌋₊)

lemma greedyUnitKnapsackDesign_def (σ : Fin n ≃ E) (V : ℝ) :
    greedyUnitKnapsackDesign σ V = greedyTopKDesign σ (min n ⌊V⌋₊) := by rfl

@[simp, grind =]
lemma greedyUnitKnapsackDesign_apply (σ : Fin n ≃ E) (V : ℝ) (e : E) :
    greedyUnitKnapsackDesign σ V e = if (σ.symm e).val < min n ⌊V⌋₊ then 1 else 0 := by rfl

private lemma greedyTopKDesign_min_left (σ : Fin n ≃ E) (K : ℕ) :
    greedyTopKDesign σ (min n K) = greedyTopKDesign σ K := by
  ext e
  simp only [greedyTopKDesign_apply, lt_min_iff]
  have hlt : (σ.symm e).val < n := (σ.symm e).isLt
  simp [hlt]

/-- Every `greedyTopKDesign σ K` is a binary `{0, 1}` vector. -/
theorem isBinaryVec_greedyTopKDesign (σ : Fin n ≃ E) (K : ℕ) :
    Optimization.IsBinaryVec (greedyTopKDesign σ K) :=
  Optimization.isBinaryVec_iff.mpr fun e ↦ Optimization.isBinary_ite ((σ.symm e).val < K)

/-- Every `greedyUnitKnapsackDesign σ V` is a binary `{0, 1}` vector. -/
theorem isBinaryVec_greedyUnitKnapsackDesign (σ : Fin n ≃ E) (V : ℝ) :
    Optimization.IsBinaryVec (greedyUnitKnapsackDesign σ V) :=
  isBinaryVec_greedyTopKDesign σ (min n ⌊V⌋₊)

private lemma sum_chainPrefix_greedyTopKDesign {K : ℕ} (σ : Fin n ≃ E) (hK : K ≤ n)
    (r : Fin (n + 1)) :
    ∑ e ∈ chainPrefix σ r, greedyTopKDesign σ K e = ((min r.val K : ℕ) : ℝ) := by
  classical
  have hFilter : (chainPrefix σ r).filter (fun e ↦ (σ.symm e).val < K) =
      chainPrefix σ ⟨min r.val K, Nat.lt_succ_of_le (le_trans (Nat.min_le_right _ _) hK)⟩ := by
    ext e
    simp [mem_chainPrefix_iff, lt_min_iff]
  simp only [greedyTopKDesign_apply, ← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul,
    mul_one, card_chainPrefix]

end GreedyDefs

section GreedyOptimality

variable {E : Type*} [Fintype E]

/-- When `K ≤ n`, the solid support of `greedyTopKDesign σ K` coincides with the `K`-th
enumeration prefix `chainPrefix σ ⟨K, Nat.lt_succ_of_le hK⟩`. -/
theorem solidSupport_greedyTopKDesign_eq_chainPrefix {n K : ℕ} (σ : Fin n ≃ E) (hK : K ≤ n) :
    solidSupport (greedyTopKDesign σ K) = chainPrefix σ ⟨K, Nat.lt_succ_of_le hK⟩ := by
  ext e
  simp

/-- The number of solid elements in `greedyTopKDesign σ K` equals `min n K`. -/
theorem card_solidSupport_greedyTopKDesign {n : ℕ} (σ : Fin n ≃ E) (K : ℕ) :
    (solidSupport (greedyTopKDesign σ K)).card = min n K := by
  rw [← greedyTopKDesign_min_left σ K,
    solidSupport_greedyTopKDesign_eq_chainPrefix σ (Nat.min_le_left n K), card_chainPrefix]

/-- The total mass `∑ e, greedyTopKDesign σ K e` equals `(min n K : ℝ)`. -/
theorem sum_greedyTopKDesign {n : ℕ} (σ : Fin n ≃ E) (K : ℕ) :
    ∑ e : E, greedyTopKDesign σ K e = ((min n K : ℕ) : ℝ) := by
  rw [sum_eq_card_solidSupport_of_isBinaryVec (isBinaryVec_greedyTopKDesign σ K),
    card_solidSupport_greedyTopKDesign]

/-- For any nonnegative budget `0 ≤ V`, `greedyUnitKnapsackDesign σ V` is feasible for the
unit-weight 0–1 knapsack problem. -/
theorem isUnitKnapsackFeasible_greedyUnitKnapsackDesign {n : ℕ} (σ : Fin n ≃ E) {V : ℝ}
    (hV : 0 ≤ V) :
    IsUnitKnapsackFeasible V (greedyUnitKnapsackDesign σ V) := by
  refine ⟨isBinaryVec_greedyUnitKnapsackDesign σ V, ?_⟩
  rw [greedyUnitKnapsackDesign_def, sum_greedyTopKDesign]
  have hMin : min n (min n ⌊V⌋₊) ≤ ⌊V⌋₊ := le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  exact le_trans (Nat.cast_le.mpr hMin) (Nat.floor_le hV)

private lemma sum_chainPrefix_le_greedyTopKDesign {n K : ℕ} (σ : Fin n ≃ E) (hK : K ≤ n)
    {ρ : E → ℝ} (hρ : Optimization.IsBinaryVec ρ) (hTot : ∑ e : E, ρ e ≤ (K : ℝ))
    (r : Fin (n + 1)) :
    ∑ e ∈ chainPrefix σ r, ρ e ≤ ∑ e ∈ chainPrefix σ r, greedyTopKDesign σ K e := by
  rw [sum_chainPrefix_greedyTopKDesign σ hK r, Nat.cast_min]
  have hUnit := hρ.isUnitIntervalVec
  have hLeR : ∑ e ∈ chainPrefix σ r, ρ e ≤ (r.val : ℝ) := by
    calc
      ∑ e ∈ chainPrefix σ r, ρ e ≤ ∑ _e ∈ chainPrefix σ r, (1 : ℝ) :=
        Finset.sum_le_sum fun e _ ↦ (Optimization.isUnitIntervalVec_iff.mp hUnit e).2
      _ = (r.val : ℝ) := by simp [card_chainPrefix]
  have hLeK : ∑ e ∈ chainPrefix σ r, ρ e ≤ (K : ℝ) := by
    refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun e ↦ ?_) hTot
    exact (Optimization.isUnitIntervalVec_iff.mp hUnit e).1
  exact le_min hLeR hLeK

/-- Exact-sum global optimality of `greedyTopKDesign` for arbitrary signed weights `w : E → ℝ`:
if `σ` orders `w` nonincreasingly (`Antitone (w ∘ σ)`), `K ≤ n`, and `ρ` is binary with
`∑ e, ρ e = K`, then `knapsackLinearObj w ρ ≤ knapsackLinearObj w (greedyTopKDesign σ K)`. -/
theorem knapsackLinearObj_le_greedyTopKDesign_of_sum_eq {n K : ℕ} {w ρ : E → ℝ}
    {σ : Fin n ≃ E} (hwσ : Antitone (w ∘ σ)) (hK : K ≤ n) (hρ : Optimization.IsBinaryVec ρ)
    (hSum : ∑ e : E, ρ e = (K : ℝ)) :
    knapsackLinearObj w ρ ≤ knapsackLinearObj w (greedyTopKDesign σ K) := by
  rw [knapsackLinearObj_apply, knapsackLinearObj_apply]
  cases n with
  | zero =>
    have : IsEmpty E := σ.symm.isEmpty
    simp
  | succ m =>
    have hGreedySum : ∑ e : E, greedyTopKDesign σ K e = (K : ℝ) := by
      rw [sum_greedyTopKDesign, Nat.min_eq_right hK]
    rw [sum_mul_eq_sum_sub_mul_chainPrefix σ w ρ,
      sum_mul_eq_sum_sub_mul_chainPrefix σ w (greedyTopKDesign σ K), hSum, hGreedySum]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
    exact mul_le_mul_of_nonneg_left
      (sum_chainPrefix_le_greedyTopKDesign σ hK hρ hSum.le j.castSucc.succ)
      (sub_nonneg.mpr (hwσ (Fin.castSucc_le_succ j)))

/-- Exact-cardinality global optimality of `greedyTopKDesign` for arbitrary signed weights
`w : E → ℝ`: if `Antitone (w ∘ σ)`, `K ≤ n`, and `ρ` is binary with `(solidSupport ρ).card = K`,
then `knapsackLinearObj w ρ ≤ knapsackLinearObj w (greedyTopKDesign σ K)`. -/
theorem knapsackLinearObj_le_greedyTopKDesign_of_card_eq {n K : ℕ} {w ρ : E → ℝ}
    {σ : Fin n ≃ E} (hwσ : Antitone (w ∘ σ)) (hK : K ≤ n) (hρ : Optimization.IsBinaryVec ρ)
    (hCard : (solidSupport ρ).card = K) :
    knapsackLinearObj w ρ ≤ knapsackLinearObj w (greedyTopKDesign σ K) := by
  refine knapsackLinearObj_le_greedyTopKDesign_of_sum_eq hwσ hK hρ ?_
  rw [sum_eq_card_solidSupport_of_isBinaryVec hρ, hCard]

/-- Global upper bound of `greedyUnitKnapsackDesign` on the unit-weight 0–1 knapsack problem for
nonnegative profits `w ≥ 0` and budget `0 ≤ V` sorted nonincreasingly by `σ`. -/
theorem knapsackLinearObj_le_greedyUnitKnapsackDesign {n : ℕ} {w ρ : E → ℝ} {σ : Fin n ≃ E}
    {V : ℝ} (hwσ : Antitone (w ∘ σ)) (hw : ∀ e, 0 ≤ w e) (hV : 0 ≤ V)
    (hFeas : IsUnitKnapsackFeasible V ρ) :
    knapsackLinearObj w ρ ≤ knapsackLinearObj w (greedyUnitKnapsackDesign σ V) := by
  rw [greedyUnitKnapsackDesign_def, knapsackLinearObj_apply, knapsackLinearObj_apply]
  cases n with
  | zero =>
    have : IsEmpty E := σ.symm.isEmpty
    simp
  | succ m =>
    let K : ℕ := min (m + 1) ⌊V⌋₊
    have hK : K ≤ m + 1 := Nat.min_le_left _ _
    have hCardN : (solidSupport ρ).card ≤ m + 1 := by
      calc
        (solidSupport ρ).card ≤ Fintype.card E := Finset.card_le_univ _
        _ = m + 1 := by simpa using (Fintype.card_congr σ).symm
    have hCardV : (solidSupport ρ).card ≤ ⌊V⌋₊ :=
      ((isUnitKnapsackFeasible_iff_card_le_natFloor hV).mp hFeas).2
    have hTot : ∑ e : E, ρ e ≤ (K : ℝ) := by
      rw [sum_eq_card_solidSupport_of_isBinaryVec hFeas.1]
      exact Nat.cast_le.mpr (le_min hCardN hCardV)
    have hGreedySum : ∑ e : E, greedyTopKDesign σ K e = (K : ℝ) := by
      rw [sum_greedyTopKDesign, Nat.min_eq_right hK]
    rw [sum_mul_eq_sum_sub_mul_chainPrefix σ w ρ,
      sum_mul_eq_sum_sub_mul_chainPrefix σ w (greedyTopKDesign σ K), hGreedySum]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_)
      (mul_le_mul_of_nonneg_left hTot (hw (σ (Fin.last m))))
    exact mul_le_mul_of_nonneg_left
      (sum_chainPrefix_le_greedyTopKDesign σ hK hFeas.1 hTot j.castSucc.succ)
      (sub_nonneg.mpr (hwσ (Fin.castSucc_le_succ j)))

/-- When `σ` sorts nonnegative profits `w ≥ 0` nonincreasingly and `0 ≤ V`,
`greedyUnitKnapsackDesign σ V` globally maximizes `knapsackLinearObj w` over
`{ρ | IsUnitKnapsackFeasible V ρ}`. -/
theorem isMaxOn_knapsackLinearObj_greedyUnitKnapsackDesign {n : ℕ} {w : E → ℝ} {σ : Fin n ≃ E}
    {V : ℝ} (hwσ : Antitone (w ∘ σ)) (hw : ∀ e, 0 ≤ w e) (hV : 0 ≤ V) :
    IsMaxOn (knapsackLinearObj w) {ρ | IsUnitKnapsackFeasible V ρ}
      (greedyUnitKnapsackDesign σ V) :=
  fun _ hFeas ↦ knapsackLinearObj_le_greedyUnitKnapsackDesign hwσ hw hV hFeas

/-- Existence of a descending-sorted global maximizer for the unit-weight 0–1 knapsack problem
whenever `∀ e, 0 ≤ w e` and `0 ≤ V`. -/
theorem exists_antitone_greedyUnitKnapsackDesign_optimal {w : E → ℝ} {V : ℝ} (hw : ∀ e, 0 ≤ w e)
    (hV : 0 ≤ V) :
    ∃ σ : Fin (Fintype.card E) ≃ E, Antitone (w ∘ σ) ∧
      IsUnitKnapsackFeasible V (greedyUnitKnapsackDesign σ V) ∧
      IsMaxOn (knapsackLinearObj w) {ρ | IsUnitKnapsackFeasible V ρ}
        (greedyUnitKnapsackDesign σ V) := by
  rcases exists_equiv_antitone w with ⟨σ, hwσ⟩
  exact ⟨σ, hwσ, isUnitKnapsackFeasible_greedyUnitKnapsackDesign σ hV,
    isMaxOn_knapsackLinearObj_greedyUnitKnapsackDesign hwσ hw hV⟩

/-- Negating the linear objective vector negates `knapsackLinearObj`. -/
theorem knapsackLinearObj_neg (c ρ : E → ℝ) :
    knapsackLinearObj (-c) ρ = -knapsackLinearObj c ρ := by
  simp [knapsackLinearObj_apply, Finset.sum_neg_distrib]

/-- Minimizing `knapsackLinearObj c` on `S` is equivalent to maximizing `knapsackLinearObj (-c)`
on `S`. -/
theorem isMinOn_knapsackLinearObj_iff_isMaxOn_neg {c : E → ℝ} {S : Set (E → ℝ)} {ρ : E → ℝ} :
    IsMinOn (knapsackLinearObj c) S ρ ↔ IsMaxOn (knapsackLinearObj (-c)) S ρ := by
  rw [isMinOn_iff, isMaxOn_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [knapsackLinearObj_neg, knapsackLinearObj_neg, neg_le_neg_iff]
    exact h x hx
  · have h' := h x hx
    rwa [knapsackLinearObj_neg, knapsackLinearObj_neg, neg_le_neg_iff] at h'

/-- Minimization form for nonpositive sensitivity costs `c ≤ 0`: when `Antitone ((-c) ∘ σ)` and
`0 ≤ V`, `greedyUnitKnapsackDesign σ V` globally minimizes `knapsackLinearObj c` over
`{ρ | IsUnitKnapsackFeasible V ρ}`. -/
theorem isMinOn_knapsackLinearObj_greedyUnitKnapsackDesign_of_nonpos {n : ℕ} {c : E → ℝ}
    {σ : Fin n ≃ E} {V : ℝ} (hc : ∀ e, c e ≤ 0) (hcσ : Antitone ((-c) ∘ σ)) (hV : 0 ≤ V) :
    IsMinOn (knapsackLinearObj c) {ρ | IsUnitKnapsackFeasible V ρ}
      (greedyUnitKnapsackDesign σ V) :=
  isMinOn_knapsackLinearObj_iff_isMaxOn_neg.mpr <|
    isMaxOn_knapsackLinearObj_greedyUnitKnapsackDesign hcσ
      (fun e ↦ neg_nonneg.mpr (hc e)) hV

end GreedyOptimality

/-! ### Binary `p > 1` penalization invariance and `p = 1` density erasure -/

section PenalizationPointwise

variable {E : Type*}

/-- Elementwise SIMP adjoint sensitivity `(1 / 2) * p * (ρ e) ^ (p - 1) * q e` for penalization
exponent `p : ℝ` and element strain quadratic form `q : E → ℝ`. -/
noncomputable def simpSensitivity (p : ℝ) (q ρ : E → ℝ) (e : E) : ℝ :=
  (1 / 2 : ℝ) * p * (ρ e) ^ (p - 1) * q e

lemma simpSensitivity_def (p : ℝ) (q ρ : E → ℝ) (e : E) :
    simpSensitivity p q ρ e = (1 / 2 : ℝ) * p * (ρ e) ^ (p - 1) * q e := by rfl

@[simp, grind =]
lemma simpSensitivity_apply (p : ℝ) (q ρ : E → ℝ) (e : E) :
    simpSensitivity p q ρ e = (1 / 2 : ℝ) * p * (ρ e) ^ (p - 1) * q e := by rfl

/-- Elementwise `p = 2` sensitivity `ρ e * q e` retaining linear dependence on element density. -/
def quadSensitivity (q ρ : E → ℝ) (e : E) : ℝ :=
  ρ e * q e

lemma quadSensitivity_def (q ρ : E → ℝ) (e : E) :
    quadSensitivity q ρ e = ρ e * q e := by rfl

@[simp, grind =]
lemma quadSensitivity_apply (q ρ : E → ℝ) (e : E) :
    quadSensitivity q ρ e = ρ e * q e := by rfl

/-- At exponent `p = 2`, `simpSensitivity 2 q ρ` coincides with `quadSensitivity q ρ`. -/
theorem simpSensitivity_two_eq_quadSensitivity (q ρ : E → ℝ) :
    simpSensitivity 2 q ρ = quadSensitivity q ρ := by
  ext e
  simp only [simpSensitivity_apply, quadSensitivity_apply]
  norm_num

/-- At exponent `p = 1`, `simpSensitivity 1 q ρ e = (1 / 2) * q e`, erasing all explicit
dependence on the current design density `ρ`. -/
theorem simpSensitivity_one_eq_half_strain (q ρ : E → ℝ) (e : E) :
    simpSensitivity 1 q ρ e = (1 / 2 : ℝ) * q e := by
  simp

/-- Any binary scalar `x ∈ {0, 1}` is invariant under positive real powers `0 < r`. -/
theorem rpow_eq_self_of_isBinary {x r : ℝ} (hx : Optimization.IsBinary x) (hr : 0 < r) :
    x ^ r = x := by
  rcases (Optimization.isBinary_iff _).mp hx with rfl | rfl
  · exact Real.zero_rpow hr.ne'
  · exact Real.one_rpow r

/-- On any binary design `ρ` and any penalization exponent `1 < p`, `simpSensitivity p q ρ e`
equals the positive scalar multiple `(p / 2) * quadSensitivity q ρ e`. -/
theorem simpSensitivity_eq_half_mul_quadSensitivity_of_isBinaryVec {p : ℝ} {q ρ : E → ℝ}
    (e : E) (hρ : Optimization.IsBinaryVec ρ) (hp : 1 < p) :
    simpSensitivity p q ρ e = (p / 2) * quadSensitivity q ρ e := by
  rw [simpSensitivity_apply, quadSensitivity_apply,
    rpow_eq_self_of_isBinary (Optimization.isBinaryVec_iff.mp hρ e) (sub_pos.mpr hp)]
  ring

end PenalizationPointwise

section PenalizationObjectiveInvariance

variable {E : Type*} [Fintype E]

/-- Scaling the coefficient vector by `α : ℝ` scales `knapsackLinearObj` by `α`. -/
theorem knapsackLinearObj_smul (α : ℝ) (w ρ : E → ℝ) :
    knapsackLinearObj (α • w) ρ = α * knapsackLinearObj w ρ := by
  simp only [knapsackLinearObj_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Positive scalar invariance of `IsMaxOn` for `knapsackLinearObj`. -/
theorem isMaxOn_knapsackLinearObj_smul_iff {α : ℝ} (hα : 0 < α) {w : E → ℝ}
    {S : Set (E → ℝ)} {ρ : E → ℝ} :
    IsMaxOn (knapsackLinearObj (α • w)) S ρ ↔ IsMaxOn (knapsackLinearObj w) S ρ := by
  simp only [isMaxOn_iff, knapsackLinearObj_smul, mul_le_mul_iff_right₀ hα]

/-- Positive scalar invariance of `IsMinOn` for `knapsackLinearObj`. -/
theorem isMinOn_knapsackLinearObj_smul_iff {α : ℝ} (hα : 0 < α) {w : E → ℝ}
    {S : Set (E → ℝ)} {ρ : E → ℝ} :
    IsMinOn (knapsackLinearObj (α • w)) S ρ ↔ IsMinOn (knapsackLinearObj w) S ρ := by
  simp only [isMinOn_iff, knapsackLinearObj_smul, mul_le_mul_iff_right₀ hα]

/-- Binary `p > 1` penalization invariance (maximization form on weighted 0–1 knapsack): when the
reference design `ρ` is binary and `1 < p`, global maximizers of `simpSensitivity p q ρ` over
`{x | IsWeightedKnapsackFeasible v V x}` are identical to those of `quadSensitivity q ρ`. -/
theorem isMaxOn_simpSensitivity_iff_quadSensitivity {p V : ℝ} {v q ρ ρ' : E → ℝ}
    (hρ : Optimization.IsBinaryVec ρ) (hp : 1 < p) :
    IsMaxOn (knapsackLinearObj (simpSensitivity p q ρ)) {x | IsWeightedKnapsackFeasible v V x} ρ' ↔
      IsMaxOn (knapsackLinearObj (quadSensitivity q ρ))
        {x | IsWeightedKnapsackFeasible v V x} ρ' := by
  have hEq : simpSensitivity p q ρ = (p / 2) • quadSensitivity q ρ := by
    ext e
    exact simpSensitivity_eq_half_mul_quadSensitivity_of_isBinaryVec e hρ hp
  rw [hEq, isMaxOn_knapsackLinearObj_smul_iff (by linarith)]

/-- Binary `p > 1` penalization invariance (minimization form on weighted 0–1 knapsack): when the
reference design `ρ` is binary and `1 < p`, global minimizers of `-simpSensitivity p q ρ` over
`{x | IsWeightedKnapsackFeasible v V x}` are identical to those of `-quadSensitivity q ρ`. -/
theorem isMinOn_neg_simpSensitivity_iff_quadSensitivity {p V : ℝ} {v q ρ ρ' : E → ℝ}
    (hρ : Optimization.IsBinaryVec ρ) (hp : 1 < p) :
    IsMinOn (knapsackLinearObj (-simpSensitivity p q ρ))
        {x | IsWeightedKnapsackFeasible v V x} ρ' ↔
      IsMinOn (knapsackLinearObj (-quadSensitivity q ρ))
        {x | IsWeightedKnapsackFeasible v V x} ρ' := by
  rw [isMinOn_knapsackLinearObj_iff_isMaxOn_neg, isMinOn_knapsackLinearObj_iff_isMaxOn_neg,
    neg_neg, neg_neg]
  exact isMaxOn_simpSensitivity_iff_quadSensitivity hρ hp

/-- Binary `p > 1` penalization invariance on the unit-weight 0–1 knapsack feasible set
(maximization form). -/
theorem isMaxOn_unitKnapsack_simpSensitivity_iff_quadSensitivity {p V : ℝ} {q ρ ρ' : E → ℝ}
    (hρ : Optimization.IsBinaryVec ρ) (hp : 1 < p) :
    IsMaxOn (knapsackLinearObj (simpSensitivity p q ρ)) {x | IsUnitKnapsackFeasible V x} ρ' ↔
      IsMaxOn (knapsackLinearObj (quadSensitivity q ρ)) {x | IsUnitKnapsackFeasible V x} ρ' := by
  simpa only [isWeightedKnapsackFeasible_const_one_iff] using
    isMaxOn_simpSensitivity_iff_quadSensitivity (v := fun _ ↦ (1 : ℝ)) (V := V) (ρ' := ρ') hρ hp

/-- Binary `p > 1` penalization invariance on the unit-weight 0–1 knapsack feasible set
(minimization form). -/
theorem isMinOn_unitKnapsack_neg_simpSensitivity_iff_quadSensitivity {p V : ℝ} {q ρ ρ' : E → ℝ}
    (hρ : Optimization.IsBinaryVec ρ) (hp : 1 < p) :
    IsMinOn (knapsackLinearObj (-simpSensitivity p q ρ)) {x | IsUnitKnapsackFeasible V x} ρ' ↔
      IsMinOn (knapsackLinearObj (-quadSensitivity q ρ)) {x | IsUnitKnapsackFeasible V x} ρ' := by
  simpa only [isWeightedKnapsackFeasible_const_one_iff] using
    isMinOn_neg_simpSensitivity_iff_quadSensitivity (v := fun _ ↦ (1 : ℝ)) (V := V) (ρ' := ρ') hρ hp

end PenalizationObjectiveInvariance

/-! ### Sign discrepancy on negative coefficients and sorting/query complexity -/

section SignDiscrepancy

variable {E : Type*} [Fintype E]

/-- Under strictly negative coefficients `∀ e, c e < 0`, every binary design has nonpositive
linear objective `knapsackLinearObj c ρ ≤ 0`. -/
theorem knapsackLinearObj_nonpos_of_neg_coeff {c ρ : E → ℝ} (hc : ∀ e : E, c e < 0)
    (hρ : Optimization.IsBinaryVec ρ) :
    knapsackLinearObj c ρ ≤ 0 := by
  rw [knapsackLinearObj_eq_sum_solidSupport c hρ]
  exact Finset.sum_nonpos fun e _ ↦ (hc e).le

/-- Under strictly negative coefficients `∀ e, c e < 0`, a binary design achieves
`knapsackLinearObj c ρ = 0` if and only if `ρ = 0`. -/
theorem knapsackLinearObj_eq_zero_iff_of_neg_coeff {c ρ : E → ℝ} (hc : ∀ e : E, c e < 0)
    (hρ : Optimization.IsBinaryVec ρ) :
    knapsackLinearObj c ρ = 0 ↔ ρ = 0 := by
  refine ⟨fun hEq ↦ ?_, fun hZero ↦ by simp [hZero]⟩
  rw [knapsackLinearObj_eq_sum_solidSupport c hρ] at hEq
  have hEmpty : solidSupport ρ = ∅ := by
    by_contra hNe
    rcases Finset.nonempty_iff_ne_empty.mpr hNe with ⟨e₀, he₀⟩
    have hLt : ∑ e ∈ solidSupport ρ, c e < 0 :=
      Finset.sum_neg (fun e _ ↦ hc e) ⟨e₀, he₀⟩
    linarith
  ext e
  rcases (Optimization.isBinary_iff _).mp (Optimization.isBinaryVec_iff.mp hρ e) with h0 | h1
  · exact h0
  · have hMem : e ∈ solidSupport ρ := mem_solidSupport_iff.mpr h1
    rw [hEmpty] at hMem
    exact False.elim (Finset.notMem_empty e hMem)

/-- When `∀ e, c e < 0` and `0 ≤ V`, the all-void vector `0 : E → ℝ` is the unique feasible
global maximizer of `knapsackLinearObj c` over `{ρ | IsUnitKnapsackFeasible V ρ}`. -/
theorem unique_zero_maximizer_of_neg_coeff {c : E → ℝ} {V : ℝ}
    (hc : ∀ e : E, c e < 0) (hV : 0 ≤ V) :
    IsUnitKnapsackFeasible V (0 : E → ℝ) ∧
      IsMaxOn (knapsackLinearObj c) {ρ | IsUnitKnapsackFeasible V ρ} 0 ∧
      ∀ ρ : E → ℝ, IsUnitKnapsackFeasible V ρ →
        knapsackLinearObj c ρ ≤ 0 ∧
          (knapsackLinearObj c ρ = 0 ↔ ρ = 0) ∧
          (IsMaxOn (knapsackLinearObj c) {ρ' | IsUnitKnapsackFeasible V ρ'} ρ ↔ ρ = 0) := by
  have hFeas0 : IsUnitKnapsackFeasible V (0 : E → ℝ) := isUnitKnapsackFeasible_zero hV
  have hObj0 : knapsackLinearObj c (0 : E → ℝ) = 0 := by simp
  have hMax0 : IsMaxOn (knapsackLinearObj c) {ρ | IsUnitKnapsackFeasible V ρ} 0 :=
    isMaxOn_iff.mpr fun ρ hρ ↦ hObj0 ▸ knapsackLinearObj_nonpos_of_neg_coeff hc hρ.1
  refine ⟨hFeas0, hMax0, fun ρ hFeas ↦ ?_⟩
  have hNonpos : knapsackLinearObj c ρ ≤ 0 := knapsackLinearObj_nonpos_of_neg_coeff hc hFeas.1
  have hEqIff : knapsackLinearObj c ρ = 0 ↔ ρ = 0 :=
    knapsackLinearObj_eq_zero_iff_of_neg_coeff hc hFeas.1
  refine ⟨hNonpos, hEqIff, ⟨fun hMax ↦ ?_, fun hZero ↦ hZero ▸ hMax0⟩⟩
  have hGe0 : 0 ≤ knapsackLinearObj c ρ := by
    have h0 := isMaxOn_iff.mp hMax 0 hFeas0
    rwa [hObj0] at h0
  exact hEqIff.mp (le_antisymm hNonpos hGe0)

/-- Whenever `∀ e, c e < 0`, `1 ≤ n`, and `1 ≤ V`, the descending-sort greedy design has strictly
smaller `knapsackLinearObj c` value than the all-void design `0`. -/
theorem greedyUnitKnapsackDesign_lt_zero_of_neg_coeff {n : ℕ} {c : E → ℝ} {V : ℝ}
    (σ : Fin n ≃ E) (hc : ∀ e : E, c e < 0) (hn : 1 ≤ n) (hV : 1 ≤ V) :
    knapsackLinearObj c (greedyUnitKnapsackDesign σ V) < knapsackLinearObj c 0 := by
  have hBin := isBinaryVec_greedyUnitKnapsackDesign σ V
  have hLe : knapsackLinearObj c (greedyUnitKnapsackDesign σ V) ≤ 0 :=
    knapsackLinearObj_nonpos_of_neg_coeff hc hBin
  have hFloor : 1 ≤ ⌊V⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num [hV])
  have hMin : 1 ≤ min n ⌊V⌋₊ := le_min hn hFloor
  let i₀ : Fin n := ⟨0, hn⟩
  have hAt : greedyUnitKnapsackDesign σ V (σ i₀) = 1 := by
    rw [greedyUnitKnapsackDesign_apply, Equiv.symm_apply_apply]
    exact ite_eq_left hMin
  have hNeZero : greedyUnitKnapsackDesign σ V ≠ 0 := fun hEq ↦ by
    rw [hEq, Pi.zero_apply] at hAt
    norm_num at hAt
  have hNeObj : knapsackLinearObj c (greedyUnitKnapsackDesign σ V) ≠ 0 :=
    mt (knapsackLinearObj_eq_zero_iff_of_neg_coeff hc hBin).mp hNeZero
  simpa using lt_of_le_of_ne hLe hNeObj

end SignDiscrepancy

section SortingAndQueryComplexity

/-- Insert a real number `x` into a descending-sorted list `l : List ℝ` at the first position
satisfying `x ≥ y`. -/
noncomputable def insertDesc (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | y :: ys => @ite _ (x ≥ y) (Classical.propDecidable _) (x :: y :: ys) (y :: insertDesc x ys)

lemma insertDesc_def (x : ℝ) (l : List ℝ) :
    insertDesc x l = match l with
      | [] => [x]
      | y :: ys =>
        @ite _ (x ≥ y) (Classical.propDecidable _) (x :: y :: ys) (y :: insertDesc x ys) := by
  cases l <;> rfl

@[simp, grind =]
lemma insertDesc_nil (x : ℝ) : insertDesc x [] = [x] := by rfl

lemma insertDesc_cons (x y : ℝ) (ys : List ℝ) :
    insertDesc x (y :: ys) =
      @ite _ (x ≥ y) (Classical.propDecidable _) (x :: y :: ys) (y :: insertDesc x ys) := by rfl

/-- Exact number of elementwise `≥`-comparisons performed by `insertDesc x l`. -/
noncomputable def insertDescComparisons (x : ℝ) : List ℝ → ℕ
  | [] => 0
  | y :: ys => @ite _ (x ≥ y) (Classical.propDecidable _) 1 (insertDescComparisons x ys + 1)

lemma insertDescComparisons_def (x : ℝ) (l : List ℝ) :
    insertDescComparisons x l = match l with
      | [] => 0
      | y :: ys =>
        @ite _ (x ≥ y) (Classical.propDecidable _) 1 (insertDescComparisons x ys + 1) := by
  cases l <;> rfl

@[simp, grind =]
lemma insertDescComparisons_nil (x : ℝ) : insertDescComparisons x [] = 0 := by rfl

lemma insertDescComparisons_cons (x y : ℝ) (ys : List ℝ) :
    insertDescComparisons x (y :: ys) =
      @ite _ (x ≥ y) (Classical.propDecidable _) 1 (insertDescComparisons x ys + 1) := by rfl

/-- Inserting one element into `l : List ℝ` performs at most `l.length` comparisons. -/
theorem insertDescComparisons_le_length (x : ℝ) (l : List ℝ) :
    insertDescComparisons x l ≤ l.length := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [insertDescComparisons_cons]
    by_cases h : x ≥ y
    · rw [ite_eq_left h]
      exact Nat.succ_le_succ (Nat.zero_le _)
    · rw [ite_eq_right h]
      exact Nat.succ_le_succ ih

/-- Descending insertion sort on `List ℝ`. -/
noncomputable def insertionSortDesc : List ℝ → List ℝ
  | [] => []
  | x :: xs => insertDesc x (insertionSortDesc xs)

lemma insertionSortDesc_def (l : List ℝ) :
    insertionSortDesc l = match l with
      | [] => []
      | x :: xs => insertDesc x (insertionSortDesc xs) := by
  cases l <;> rfl

@[simp, grind =]
lemma insertionSortDesc_nil : insertionSortDesc [] = [] := by rfl

@[simp, grind =]
lemma insertionSortDesc_cons (x : ℝ) (xs : List ℝ) :
    insertionSortDesc (x :: xs) = insertDesc x (insertionSortDesc xs) := by rfl

/-- Total elementwise comparisons performed across recursive calls of `insertionSortDesc l`. -/
noncomputable def insertionSortComparisons : List ℝ → ℕ
  | [] => 0
  | x :: xs => insertionSortComparisons xs + insertDescComparisons x (insertionSortDesc xs)

lemma insertionSortComparisons_def (l : List ℝ) :
    insertionSortComparisons l = match l with
      | [] => 0
      | x :: xs =>
        insertionSortComparisons xs + insertDescComparisons x (insertionSortDesc xs) := by
  cases l <;> rfl

@[simp, grind =]
lemma insertionSortComparisons_nil : insertionSortComparisons [] = 0 := by rfl

@[simp, grind =]
lemma insertionSortComparisons_cons (x : ℝ) (xs : List ℝ) :
    insertionSortComparisons (x :: xs) =
      insertionSortComparisons xs + insertDescComparisons x (insertionSortDesc xs) := by rfl

private lemma insertDesc_perm (x : ℝ) (l : List ℝ) : (insertDesc x l).Perm (x :: l) := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [insertDesc_cons]
    by_cases h : x ≥ y
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact (ih.cons y).trans (List.Perm.swap x y ys)

/-- `insertionSortDesc l` is a permutation of `l`. -/
theorem insertionSortDesc_perm (l : List ℝ) : (insertionSortDesc l).Perm l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    exact (insertDesc_perm x (insertionSortDesc xs)).trans (ih.cons x)

/-- `insertionSortDesc l` preserves list length. -/
@[simp, grind =]
theorem length_insertionSortDesc (l : List ℝ) : (insertionSortDesc l).length = l.length :=
  (insertionSortDesc_perm l).length_eq

private lemma pairwise_ge_insertDesc (x : ℝ) {l : List ℝ} (hl : l.Pairwise (· ≥ ·)) :
    (insertDesc x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [insertDesc_cons]
    rcases List.pairwise_cons.mp hl with ⟨hy, hys⟩
    by_cases hxy : x ≥ y
    · rw [ite_eq_left hxy]
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hl⟩
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hxy
      · exact le_trans (hy z hmem) hxy
    · rw [ite_eq_right hxy]
      have hyx : y ≥ x := le_of_not_ge hxy
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih hys⟩
      rcases List.mem_cons.mp ((insertDesc_perm x ys).subset hz) with rfl | hmem
      · exact hyx
      · exact hy z hmem

/-- `insertionSortDesc l` is sorted in nonincreasing order (`List.Pairwise (· ≥ ·)`). -/
theorem pairwise_ge_insertionSortDesc (l : List ℝ) : (insertionSortDesc l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    exact pairwise_ge_insertDesc x ih

/-- Polynomial comparison upper bound: `insertionSortComparisons l ≤ l.length ^ 2`. -/
theorem insertionSortComparisons_le_sq (l : List ℝ) :
    insertionSortComparisons l ≤ l.length ^ 2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [insertionSortComparisons_cons, List.length_cons]
    have hIns : insertDescComparisons x (insertionSortDesc xs) ≤ xs.length := by
      simpa using insertDescComparisons_le_length x (insertionSortDesc xs)
    calc
      insertionSortComparisons xs + insertDescComparisons x (insertionSortDesc xs) ≤
          xs.length ^ 2 + xs.length := add_le_add ih hIns
      _ ≤ (xs.length + 1) ^ 2 := by nlinarith

private lemma indicatorDesign_feasible {n K : ℕ} {S : Finset (Fin n)} (hCard : S.card = K) :
    IsUnitKnapsackFeasible (K : ℝ) (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0) := by
  refine ⟨Optimization.isBinaryVec_iff.mpr fun i ↦ Optimization.isBinary_ite (i ∈ S), ?_⟩
  simp [hCard]

/-- Linear query-complexity lower bound for the unit-weight 0–1 knapsack problem: when `2 ≤ n`
and `1 ≤ K < n`, no deterministic algorithm inspecting fewer than `n` coordinates (`Q.card < n`)
can return a feasible global maximizer on every strictly positive profit vector `w : Fin n → ℝ`. -/
theorem not_exists_sublinear_query_unitKnapsack_solver {n K : ℕ} {Q : Finset (Fin n)}
    (hn : 2 ≤ n) (hK_pos : 1 ≤ K) (hK_lt : K < n) (hQ : Q.card < n)
    (alg : (Q → ℝ) → (Fin n → ℝ)) :
    ∃ w : Fin n → ℝ, (∀ i : Fin n, 0 < w i) ∧
      ¬ (IsUnitKnapsackFeasible (K : ℝ) (alg (fun i : Q ↦ w i.1)) ∧
        IsMaxOn (knapsackLinearObj w) {ρ | IsUnitKnapsackFeasible (K : ℝ) ρ}
          (alg (fun i : Q ↦ w i.1))) := by
  have hUnivCard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hNotUniv : Q ≠ Finset.univ := fun hEq ↦ by
    rw [hEq, hUnivCard] at hQ
    exact lt_irrefl n hQ
  obtain ⟨j₀, hj₀NotMem⟩ : ∃ j₀ : Fin n, j₀ ∉ Q := by
    by_contra hAll
    push Not at hAll
    exact hNotUniv (Finset.eq_univ_iff_forall.mpr hAll)
  let q₀ : Q → ℝ := fun _ ↦ 2
  let ρ₀ : Fin n → ℝ := alg q₀
  have hEraseCard : ((Finset.univ : Finset (Fin n)).erase j₀).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), hUnivCard]
  have hErasePos : 1 ≤ ((Finset.univ : Finset (Fin n)).erase j₀).card := by
    rw [hEraseCard]
    omega
  by_cases hFeas : IsUnitKnapsackFeasible (K : ℝ) ρ₀
  · have hCardLe : (solidSupport ρ₀).card ≤ K := by
      simpa using ((isUnitKnapsackFeasible_iff_card_le_natFloor (Nat.cast_nonneg K)).mp hFeas).2
    rcases (Optimization.isBinary_iff _).mp (Optimization.isBinaryVec_iff.mp hFeas.1 j₀) with
      hj0 | hj1
    · -- `ρ₀ j₀ = 0`: boost `j₀` to profit `3` while keeping all other coordinates at `2`.
      let w : Fin n → ℝ := fun i ↦ if i = j₀ then 3 else 2
      have hwPos : ∀ i : Fin n, 0 < w i := fun i ↦ by dsimp [w]; split_ifs <;> norm_num
      have hRestr : (fun i : Q ↦ w i.1) = q₀ := by
        ext ⟨i, hi⟩
        have hne : i ≠ j₀ := fun hEq ↦ hj₀NotMem (hEq ▸ hi)
        simp [w, q₀, hne]
      have hSubCard : K - 1 ≤ ((Finset.univ : Finset (Fin n)).erase j₀).card := by
        linarith [hErasePos, Nat.sub_le_sub_right hK_lt.le 1, hEraseCard]
      obtain ⟨T, hTSub, hTCard⟩ := Finset.exists_subset_card_eq hSubCard
      have hj₀NotT : j₀ ∉ T := fun hMem ↦ (Finset.mem_erase.mp (hTSub hMem)).1 rfl
      let S : Finset (Fin n) := insert j₀ T
      have hSCard : S.card = K := by
        rw [Finset.card_insert_of_notMem hj₀NotT, hTCard]
        omega
      let ρStar : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0
      have hStarFeas : IsUnitKnapsackFeasible (K : ℝ) ρStar := indicatorDesign_feasible hSCard
      have hObjAlg : knapsackLinearObj w ρ₀ ≤ 2 * (K : ℝ) := by
        rw [knapsackLinearObj_eq_sum_solidSupport w hFeas.1]
        have hOn : ∀ i ∈ solidSupport ρ₀, w i = 2 := fun i hi ↦ by
          have hne : i ≠ j₀ := fun hEq ↦ by
            have h1 : ρ₀ j₀ = 1 := hEq ▸ mem_solidSupport_iff.mp hi
            linarith
          simp [w, hne]
        rw [Finset.sum_congr rfl hOn, Finset.sum_const, nsmul_eq_mul]
        have hCast : ((solidSupport ρ₀).card : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hCardLe
        linarith
      have hObjStar : knapsackLinearObj w ρStar = 2 * (K : ℝ) + 1 := by
        have hSupStar : solidSupport ρStar = S := by ext i; simp [ρStar]
        rw [knapsackLinearObj_eq_sum_solidSupport w hStarFeas.1, hSupStar,
          Finset.sum_insert hj₀NotT]
        have hOnT : ∀ i ∈ T, w i = 2 := fun i hi ↦ by
          simp [w, (Finset.mem_erase.mp (hTSub hi)).1]
        rw [Finset.sum_congr rfl hOnT, Finset.sum_const, nsmul_eq_mul, hTCard]
        simp only [w, ↓reduceIte, Nat.cast_sub hK_pos, Nat.cast_one]
        ring
      refine ⟨w, hwPos, ?_⟩
      rw [hRestr]
      rintro ⟨-, hMax⟩
      have hLe := isMaxOn_iff.mp hMax ρStar hStarFeas
      linarith
    · -- `ρ₀ j₀ = 1`: drop `j₀` to profit `1` while keeping all other coordinates at `2`.
      let w : Fin n → ℝ := fun i ↦ if i = j₀ then 1 else 2
      have hwPos : ∀ i : Fin n, 0 < w i := fun i ↦ by dsimp [w]; split_ifs <;> norm_num
      have hRestr : (fun i : Q ↦ w i.1) = q₀ := by
        ext ⟨i, hi⟩
        have hne : i ≠ j₀ := fun hEq ↦ hj₀NotMem (hEq ▸ hi)
        simp [w, q₀, hne]
      have hSubCard : K ≤ ((Finset.univ : Finset (Fin n)).erase j₀).card := by
        rw [hEraseCard]
        omega
      obtain ⟨S, hSSub, hSCard⟩ := Finset.exists_subset_card_eq hSubCard
      let ρStar : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0
      have hStarFeas : IsUnitKnapsackFeasible (K : ℝ) ρStar := indicatorDesign_feasible hSCard
      have hj₀Mem : j₀ ∈ solidSupport ρ₀ := mem_solidSupport_iff.mpr hj1
      have hEraseSupCard : ((solidSupport ρ₀).erase j₀).card ≤ K - 1 := by
        have h := Finset.card_erase_of_mem hj₀Mem
        omega
      have hObjAlg : knapsackLinearObj w ρ₀ ≤ 2 * (K : ℝ) - 1 := by
        rw [knapsackLinearObj_eq_sum_solidSupport w hFeas.1,
          ← Finset.insert_erase hj₀Mem, Finset.sum_insert (Finset.notMem_erase j₀ _)]
        have hOn : ∀ i ∈ (solidSupport ρ₀).erase j₀, w i = 2 := fun i hi ↦ by
          simp [w, (Finset.mem_erase.mp hi).1]
        rw [Finset.sum_congr rfl hOn, Finset.sum_const, nsmul_eq_mul]
        have hCast : (((solidSupport ρ₀).erase j₀).card : ℝ) ≤ ((K - 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hEraseSupCard
        simp only [w, ↓reduceIte]
        rw [Nat.cast_sub hK_pos, Nat.cast_one] at hCast
        linarith
      have hObjStar : knapsackLinearObj w ρStar = 2 * (K : ℝ) := by
        have hSupStar : solidSupport ρStar = S := by ext i; simp [ρStar]
        rw [knapsackLinearObj_eq_sum_solidSupport w hStarFeas.1, hSupStar]
        have hOnS : ∀ i ∈ S, w i = 2 := fun i hi ↦ by
          simp [w, (Finset.mem_erase.mp (hSSub hi)).1]
        rw [Finset.sum_congr rfl hOnS, Finset.sum_const, nsmul_eq_mul, hSCard]
        ring
      refine ⟨w, hwPos, ?_⟩
      rw [hRestr]
      rintro ⟨-, hMax⟩
      have hLe := isMaxOn_iff.mp hMax ρStar hStarFeas
      linarith
  · refine ⟨fun _ ↦ 2, fun _ ↦ by norm_num, ?_⟩
    rintro ⟨hFeas', -⟩
    exact hFeas hFeas'

end SortingAndQueryComplexity

end Papers.arxiv_1902_00877

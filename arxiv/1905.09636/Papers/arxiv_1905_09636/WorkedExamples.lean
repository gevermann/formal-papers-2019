module

public import Papers.arxiv_1905_09636.UnsortedVariant
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Concrete Worked Trajectories and Non-Vacuity Witnesses

This module instantiates Grothmann's Phase-I Simplex algorithm (`arXiv:1905.09636v1`) on concrete
non-degenerate linear programs over `ℚ` and `ℝ`:

1. **Multi-step feasible trajectory over `ℚ` (`worked_feasible_trajectory_rat`)**: starting from
   the infeasible column base `J₀ = (2, 3)` for `A = [[1, 1, -1, 0], [0, 1, 0, -1]]`, `b = [1, 2]`,
   Grothmann's rule pivots through `(0, 3) → (0, 1) → (1, 2)` (re-inserting column `2` after
   removing it at step 0) and terminates at step `3` with `x = [0, 2, 1, 0]`.
2. **Unsorted-basis trajectory over `ℚ` (`worked_unsorted_trajectory_rat`)**: starting from the
   genuinely unsorted column base `B₀ = (3, 2)` with `B₀.sort = J₀`, `unsortedRunSteps` terminates
   at step `3` with the same feasible solution `x = [0, 2, 1, 0]`.
3. **Infeasibility certificate over `ℝ` (`worked_infeasible_certificate_real`)**: for
   `x₀ + x₁ = -1, x ≥ 0`, Step 2 fails immediately and certifies primal infeasibility.

## Main declarations

- `Papers.arxiv_1905_09636.worked_feasible_trajectory_rat`.
- `Papers.arxiv_1905_09636.worked_unsorted_trajectory_rat`.
- `Papers.arxiv_1905_09636.worked_infeasible_certificate_real`.

## Source correspondence

Source `main.tex` (`arXiv:1905.09636v1`):
- Non-vacuity and concrete verification of Section 2 (lines 87–213) on full-rank `2 × 4` and
  `1 × 2` linear programs.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1905_09636

private lemma orderEmbOfFin_pair {n : ℕ} {a b : Fin n} (hab : a < b)
    {s : Finset (Fin n)} (hs_eq : s = {a, b}) (hs_card : s.card = 2) :
    s.orderEmbOfFin hs_card 0 = a ∧ s.orderEmbOfFin hs_card 1 = b := by
  have h0_mem : s.orderEmbOfFin hs_card 0 ∈ ({a, b} : Finset (Fin n)) :=
    hs_eq ▸ Finset.orderEmbOfFin_mem s hs_card 0
  have h1_mem : s.orderEmbOfFin hs_card 1 ∈ ({a, b} : Finset (Fin n)) :=
    hs_eq ▸ Finset.orderEmbOfFin_mem s hs_card 1
  have hlt : s.orderEmbOfFin hs_card 0 < s.orderEmbOfFin hs_card 1 :=
    (s.orderEmbOfFin hs_card).strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem h1_mem
  rcases h0_mem with h0 | h0 <;> rcases h1_mem with h1 | h1
  · rw [h0, h1] at hlt
    exact False.elim (lt_irrefl a hlt)
  · exact ⟨h0, h1⟩
  · rw [h0, h1] at hlt
    exact False.elim (lt_asymm hab hlt)
  · rw [h0, h1] at hlt
    exact False.elim (lt_irrefl b hlt)

/-- Concrete `2 × 4` constraint matrix over `ℚ` used for worked multi-step trajectories. -/
def exFeasA : Matrix (Fin 2) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => -1
    | 0, 3 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 0
    | 1, 3 => -1

/-- Concrete right-hand side `b = [1, 2]` over `ℚ`. -/
def exFeasB : Fin 2 → ℚ := ![1, 2]

/-- Initial infeasible sorted column base `J₀ = (2, 3)` for `exFeasA`. -/
def exFeasJ0 : ColumnBase exFeasA where
  toEmb :=
    { toFun := ![2, 3]
      inj' := by decide
      map_rel_iff' := by decide }
  isUnit_det := by
    change IsUnit (exFeasA.submatrix id ![2, 3]).det
    have hdet : (exFeasA.submatrix id ![2, 3]).det = 1 := by
      simp [exFeasA, Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_one

/-- Initial unsorted column base `B₀ = (3, 2)` for `exFeasA` sorting to `exFeasJ0`. -/
def exFeasB0Unsorted : UnsortedColumnBase exFeasA where
  toFun := ![3, 2]
  injective := by decide
  isUnit_det := by
    have hdet : (exFeasA.submatrix id ![3, 2]).det = -1 := by
      simp [exFeasA, Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_one.neg

private lemma exFeasB0Unsorted_sort : exFeasB0Unsorted.sort = exFeasJ0 := by
  apply ColumnBase.support_injective
  have hsupp : exFeasB0Unsorted.support = ({2, 3} : Finset (Fin 4)) := by
    ext c
    simp only [UnsortedColumnBase.mem_support_iff, Set.mem_range, exFeasB0Unsorted,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases c <;> decide
  ext c
  simp only [UnsortedColumnBase.sort_support, ColumnBase.mem_support_iff, Set.mem_range]
  rw [hsupp]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases c <;> decide

/-- Concrete multi-step trajectory over `ℚ`: starting from the infeasible initial column base
`J₀ = (2, 3)` for `A = [[1, 1, -1, 0], [0, 1, 0, -1]]`, `b = [1, 2]`, Grothmann's rule pivots
through `(0, 3) → (0, 1) → (1, 2)` (re-inserting column `2` after removing it at step 0) and
terminates with the basic feasible solution `x = [0, 2, 1, 0]`. -/
theorem worked_feasible_trajectory_rat :
    ∃ x : Fin 4 → ℚ,
      runSteps exFeasA exFeasB exFeasJ0 3 = .feasible x ∧
      IsPrimalFeasible exFeasA exFeasB x := by
  let J3 : ColumnBase exFeasA :=
    { toEmb :=
        { toFun := ![1, 2]
          inj' := by decide
          map_rel_iff' := by decide }
      isUnit_det := by
        change IsUnit (exFeasA.submatrix id ![1, 2]).det
        have hdet : (exFeasA.submatrix id ![1, 2]).det = 1 := by
          simp [exFeasA, Matrix.det_fin_two]
        rw [hdet]
        exact isUnit_one }
  have hJ3_feas :
      IsPrimalFeasible exFeasA exFeasB (basicSolution exFeasA exFeasB J3) := by
    have hmul := mulVec_basicSolution exFeasA exFeasB J3
    rw [isPrimalFeasible_iff]
    refine ⟨hmul, ?_⟩
    have hinv : (baseSubmatrix J3)⁻¹ = Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -1
        | 1, 1 => 1 := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J3, exFeasA, Matrix.mul_apply, Fin.sum_univ_two]
    have htb0 : tildeB exFeasA exFeasB J3 0 = 2 := by
      simp [tildeB_def, hinv, exFeasB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have htb1 : tildeB exFeasA exFeasB J3 1 = 1 := by
      simp [tildeB_def, hinv, exFeasB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    intro j
    fin_cases j
    · rw [basicSolution_apply_of_notMem_range]
      simp [J3]
    · exact (basicSolution_apply_base exFeasA exFeasB J3 0).symm ▸ (htb0 ▸ by norm_num)
    · exact (basicSolution_apply_base exFeasA exFeasB J3 1).symm ▸ (htb1 ▸ by norm_num)
    · rw [basicSolution_apply_of_notMem_range]
      simp [J3]
  have hstep0 : ∃ J1, step exFeasA exFeasB exFeasJ0 = .next J1 ∧ J1.toEmb =
      { toFun := ![0, 3], inj' := by decide, map_rel_iff' := by decide } := by
    have hinv0 : (baseSubmatrix exFeasJ0)⁻¹ = Matrix.of fun i j : Fin 2 ↦
        if i = j then -1 else 0 := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [exFeasJ0, exFeasA, Matrix.mul_apply]
    have htb0 : tildeB exFeasA exFeasB exFeasJ0 0 = -1 := by
      simp [tildeB_def, hinv0, exFeasB, Matrix.mulVec, dotProduct]
    have hr0 : (negBasicRows exFeasA exFeasB exFeasJ0).Nonempty := ⟨0, by simp [htb0]⟩
    have hpr0 : pivotRow exFeasA exFeasB exFeasJ0 hr0 = 0 := by
      apply le_antisymm
      · exact pivotRow_le hr0 (by simp [htb0])
      · exact Fin.zero_le _
    have hta00 : tildeA exFeasA exFeasJ0 0 0 = -1 := by
      rw [tildeA_def, hinv0]
      simp [exFeasA, Matrix.mul_apply]
    have hc0 : (negPivotCols exFeasA exFeasJ0 0).Nonempty := ⟨0, by simp [hta00]⟩
    have hpc0 : pivotCol exFeasA exFeasJ0 0 hc0 = 0 := by
      apply le_antisymm
      · exact pivotCol_le hc0 (by simp [hta00])
      · exact Fin.zero_le _
    let J1 := exchangeColumnBase exFeasA exFeasJ0 0 0 (by simp [hta00])
    rw [← hpr0] at hc0
    refine ⟨J1, ?_, ?_⟩
    · rw [step_eq_next_of_nonempty hr0 hc0]
      simp [J1, hpr0, hpc0]
    · have hsupp : J1.support = ({0, 3} : Finset (Fin 4)) := by
        ext c
        simp only [J1, exchangeColumnBase_support, ColumnBase.mem_support_iff, Set.mem_range,
          Finset.mem_insert, Finset.mem_erase, exFeasJ0]
        fin_cases c <;> decide
      have hpair := orderEmbOfFin_pair (by decide : (0 : Fin 4) < 3) hsupp J1.card_support
      have hemb : J1.toEmb = J1.support.orderEmbOfFin J1.card_support :=
        Finset.orderEmbOfFin_unique' J1.card_support (fun r ↦
          (ColumnBase.mem_support_iff _).2 ⟨r, rfl⟩)
      ext idx
      rw [hemb]
      fin_cases idx
      · exact congrArg Fin.val hpair.1
      · exact congrArg Fin.val hpair.2
  obtain ⟨J1, hstep0_eq, hJ1_emb⟩ := hstep0
  have hstep1 : ∃ J2, step exFeasA exFeasB J1 = .next J2 ∧ J2.toEmb =
      { toFun := ![0, 1], inj' := by decide, map_rel_iff' := by decide } := by
    have hinv1 : (baseSubmatrix J1)⁻¹ = Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1
        | 1, 1 => -1
        | _, _ => 0 := by
      apply Matrix.inv_eq_right_inv
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        baseSubmatrix_apply, hJ1_emb]
      fin_cases i <;> fin_cases j <;> simp [exFeasA]
    have htb1_0 : tildeB exFeasA exFeasB J1 0 = 1 := by
      simp [tildeB_def, hinv1, exFeasB, Matrix.mulVec, dotProduct]
    have htb1_1 : tildeB exFeasA exFeasB J1 1 = -2 := by
      simp [tildeB_def, hinv1, exFeasB, Matrix.mulVec, dotProduct]
    have hr1 : (negBasicRows exFeasA exFeasB J1).Nonempty := ⟨1, by simp [htb1_1]⟩
    have hpr1 : pivotRow exFeasA exFeasB J1 hr1 = 1 := by
      apply le_antisymm
      · exact pivotRow_le hr1 (by simp [htb1_1])
      · have hne0 : (pivotRow exFeasA exFeasB J1 hr1).val ≠ 0 := by
          intro h0
          have h0' : pivotRow exFeasA exFeasB J1 hr1 = 0 := Fin.ext h0
          have hneg := pivotRow_tildeB_neg exFeasA exFeasB J1 hr1
          rw [h0', htb1_0] at hneg
          norm_num at hneg
        have hlt := (pivotRow exFeasA exFeasB J1 hr1).isLt
        change 1 ≤ (pivotRow exFeasA exFeasB J1 hr1).val
        omega
    have hta1_10 : tildeA exFeasA J1 1 0 = 0 := by
      rw [tildeA_def, hinv1]
      simp [exFeasA, Matrix.mul_apply, Fin.sum_univ_two]
    have hta1_11 : tildeA exFeasA J1 1 1 = -1 := by
      rw [tildeA_def, hinv1]
      simp [exFeasA, Matrix.mul_apply, Fin.sum_univ_two]
    have hc1 : (negPivotCols exFeasA J1 1).Nonempty := ⟨1, by simp [hta1_11]⟩
    have hpc1 : pivotCol exFeasA J1 1 hc1 = 1 := by
      apply le_antisymm
      · exact pivotCol_le hc1 (by simp [hta1_11])
      · have hne0 : pivotCol exFeasA J1 1 hc1 ≠ 0 := by
          intro h0
          have hneg := pivotCol_tildeA_neg exFeasA J1 1 hc1
          rw [h0, hta1_10] at hneg
          norm_num at hneg
        exact Fin.pos_of_ne_zero hne0
    let J2 := exchangeColumnBase exFeasA J1 1 1 (by simp [hta1_11])
    rw [← hpr1] at hc1
    refine ⟨J2, ?_, ?_⟩
    · rw [step_eq_next_of_nonempty hr1 hc1]
      simp [J2, hpr1, hpc1]
    · have hsupp : J2.support = ({0, 1} : Finset (Fin 4)) := by
        ext c
        simp only [J2, exchangeColumnBase_support, ColumnBase.mem_support_iff, Set.mem_range,
          Finset.mem_insert, Finset.mem_erase, hJ1_emb]
        fin_cases c <;> decide
      have hpair := orderEmbOfFin_pair (by decide : (0 : Fin 4) < 1) hsupp J2.card_support
      have hemb : J2.toEmb = J2.support.orderEmbOfFin J2.card_support :=
        Finset.orderEmbOfFin_unique' J2.card_support (fun r ↦
          (ColumnBase.mem_support_iff _).2 ⟨r, rfl⟩)
      ext idx
      rw [hemb]
      fin_cases idx
      · exact congrArg Fin.val hpair.1
      · exact congrArg Fin.val hpair.2
  obtain ⟨J2, hstep1_eq, hJ2_emb⟩ := hstep1
  have hstep2 : step exFeasA exFeasB J2 = .next J3 := by
    have hinv2 : (baseSubmatrix J2)⁻¹ = Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => -1
        | 1, 0 => 0
        | 1, 1 => 1 := by
      apply Matrix.inv_eq_right_inv
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        baseSubmatrix_apply, hJ2_emb]
      fin_cases i <;> fin_cases j <;> simp [exFeasA]
    have htb2_0 : tildeB exFeasA exFeasB J2 0 = -1 := by
      simp [tildeB_def, hinv2, exFeasB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hr2 : (negBasicRows exFeasA exFeasB J2).Nonempty := ⟨0, by simp [htb2_0]⟩
    have hpr2 : pivotRow exFeasA exFeasB J2 hr2 = 0 := by
      apply le_antisymm
      · exact pivotRow_le hr2 (by simp [htb2_0])
      · exact Fin.zero_le _
    have hta2_00 : tildeA exFeasA J2 0 0 = 1 := by
      rw [tildeA_def, hinv2]
      simp [exFeasA, Matrix.mul_apply, Fin.sum_univ_two]
    have hta2_01 : tildeA exFeasA J2 0 1 = 0 := by
      rw [tildeA_def, hinv2]
      simp [exFeasA, Matrix.mul_apply, Fin.sum_univ_two]
    have hta2_02 : tildeA exFeasA J2 0 2 = -1 := by
      rw [tildeA_def, hinv2]
      simp [exFeasA, Matrix.mul_apply, Fin.sum_univ_two]
    have hc2 : (negPivotCols exFeasA J2 0).Nonempty := ⟨2, by simp [hta2_02]⟩
    have hpc2 : pivotCol exFeasA J2 0 hc2 = 2 := by
      apply le_antisymm
      · exact pivotCol_le hc2 (by simp [hta2_02])
      · have hne0 : (pivotCol exFeasA J2 0 hc2).val ≠ 0 := by
          intro h0
          have h0' : pivotCol exFeasA J2 0 hc2 = 0 := Fin.ext h0
          have hneg := pivotCol_tildeA_neg exFeasA J2 0 hc2
          rw [h0', hta2_00] at hneg
          norm_num at hneg
        have hne1 : (pivotCol exFeasA J2 0 hc2).val ≠ 1 := by
          intro h1
          have h1' : pivotCol exFeasA J2 0 hc2 = 1 := Fin.ext h1
          have hneg := pivotCol_tildeA_neg exFeasA J2 0 hc2
          rw [h1', hta2_01] at hneg
          norm_num at hneg
        have hlt := (pivotCol exFeasA J2 0 hc2).isLt
        change 2 ≤ (pivotCol exFeasA J2 0 hc2).val
        omega
    rw [← hpr2] at hc2
    rw [step_eq_next_of_nonempty hr2 hc2]
    congr 1
    apply ColumnBase.support_injective
    simp only [exchangeColumnBase_support, hpr2, hpc2]
    ext c
    simp only [ColumnBase.mem_support_iff, Set.mem_range, Finset.mem_insert, Finset.mem_erase,
      hJ2_emb, J3]
    fin_cases c <;> decide
  have hstep3 : step exFeasA exFeasB J3 = .feasible (basicSolution exFeasA exFeasB J3) := by
    apply step_eq_feasible_of_empty
    rw [Finset.not_nonempty_iff_eq_empty, negBasicRows_eq_empty_iff_isPrimalFeasible]
    exact hJ3_feas
  refine ⟨basicSolution exFeasA exFeasB J3, ?_, hJ3_feas⟩
  simp only [runSteps_succ, runSteps_zero, hstep0_eq, hstep1_eq, hstep2, hstep3]

/-- Concrete unsorted-basis trajectory over `ℚ`: starting from the non-monotone basis `B₀ = (3, 2)`
for `exFeasA`, `unsortedRunSteps` terminates in `3` steps with a primal feasible solution. -/
theorem worked_unsorted_trajectory_rat :
    ∃ x : Fin 4 → ℚ,
      unsortedRunSteps exFeasA exFeasB exFeasB0Unsorted 3 = .feasible x ∧
      IsPrimalFeasible exFeasA exFeasB x := by
  obtain ⟨x, hrun, hfeas⟩ := worked_feasible_trajectory_rat
  have hcomm := unsortedRunSteps_comm_sort exFeasA exFeasB exFeasB0Unsorted 3
  rw [exFeasB0Unsorted_sort, hrun] at hcomm
  cases hres : unsortedRunSteps exFeasA exFeasB exFeasB0Unsorted 3 with
  | feasible y =>
    rw [hres] at hcomm
    cases hcomm
    exact ⟨x, rfl, hfeas⟩
  | infeasible =>
    rw [hres] at hcomm
    cases hcomm
  | next B' =>
    rw [hres] at hcomm
    cases hcomm

/-- Concrete `1 × 2` constraint matrix `[1, 1]` over `ℝ` for infeasibility verification. -/
def exInfeasA : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

/-- Concrete right-hand side `b = [-1]` over `ℝ`. -/
def exInfeasB : Fin 1 → ℝ := ![-1]

/-- Initial column base `J₀ = (0)` for `exInfeasA`. -/
def exInfeasJ0 : ColumnBase exInfeasA where
  toEmb :=
    { toFun := ![0]
      inj' := by decide
      map_rel_iff' := by decide }
  isUnit_det := by
    change IsUnit (exInfeasA.submatrix id ![0]).det
    have hdet : (exInfeasA.submatrix id ![0]).det = 1 := by
      simp [exInfeasA]
    rw [hdet]
    exact isUnit_one

/-- Concrete infeasibility detection over `ℝ`: for `x₀ + x₁ = -1, x ≥ 0`, Step 2 fails on the
first step (`step = .infeasible`) and certifies that no primal feasible solution exists. -/
theorem worked_infeasible_certificate_real :
    runSteps exInfeasA exInfeasB exInfeasJ0 0 = .infeasible ∧
      ¬ ∃ x : Fin 2 → ℝ, IsPrimalFeasible exInfeasA exInfeasB x := by
  have hinv : (baseSubmatrix exInfeasJ0)⁻¹ = 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    simp [exInfeasJ0, exInfeasA]
  have htb : tildeB exInfeasA exInfeasB exInfeasJ0 0 = -1 := by
    simp [tildeB_def, hinv, exInfeasB, Matrix.mulVec, dotProduct]
  have hr : (negBasicRows exInfeasA exInfeasB exInfeasJ0).Nonempty := ⟨0, by simp [htb]⟩
  have hpr : pivotRow exInfeasA exInfeasB exInfeasJ0 hr = 0 := Fin.eq_zero _
  have hc : ¬ (negPivotCols exInfeasA exInfeasJ0 0).Nonempty := by
    simp only [mem_negPivotCols_iff, Finset.Nonempty, not_exists, not_lt]
    intro j
    rw [tildeA_def, hinv]
    fin_cases j <;> simp [exInfeasA]
  have hstep : step exInfeasA exInfeasB exInfeasJ0 = .infeasible := by
    apply step_eq_infeasible_of_empty hr
    rwa [hpr]
  exact ⟨by simpa [runSteps_zero] using hstep, step_infeasible_not_exists_isPrimalFeasible hstep⟩

end Papers.arxiv_1905_09636

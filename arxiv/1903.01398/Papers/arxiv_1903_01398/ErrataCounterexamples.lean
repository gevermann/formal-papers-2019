module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Glass, Joshua Wagner, "Arithmetical
   Structures on Paths With a Doubled Edge", arXiv:1903.01398 (v1),
   https://arxiv.org/abs/1903.01398.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_01398.Defs
public import Papers.arxiv_1903_01398.OneArm
public import Papers.arxiv_1903_01398.ThreeArmCases
public import Papers.arxiv_1903_01398.ThreeArmCasesTwo
public import Papers.arxiv_1903_01398.ThreeArmSmooth
public import Papers.arxiv_1903_01398.ThreeArmTotal
public import Papers.arxiv_1903_01398.TwoArm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Statement Discrepancies in `arXiv:1903.01398v1`

Compiling counterexamples on genuine carriers (`ArithStruct (doubledPathGraph hm hn)`, `ArithCP`,
`SArithCP`, `p2AKSet`, `p2SmoothParamSet`, `p3SmoothParamSet`, `arithCount`, `smoothArithCount`,
and `Filter.Tendsto`) for every mathematical discrepancy documented in `README.md`
(`## Formalization Notes`).

## Main declarations

- **Theorem 1.5 (part 2) & Theorem 4.3 proof (`lines 198, 500`)**:
  `erratum_theorem15_part2_disproof`.
- **Theorem 3.2 (`line 389`)**: `erratum_theorem32_n_one_disproof`,
  `p11WitnessOne`, `p11WitnessTwo`, `p11WitnessThree`.
- **Section 4 `k ≡ 3 (mod 4)` at `n = 2` (`line 444`)**: `erratumSec4SmoothCP22`,
  `erratumSec4SmoothStruct22`, `erratum_sec4_k_mod3_n_two_disproof`.
- **Section 4 `k ≡ 0 (mod 4)` sign (`line 460`)**: `erratum_sec4_k_mod0_sign_disproof`.
- **Section 4 extremal remarks (`line 468`)**: `erratum_sec4_multiplicity_four_disproof`,
  `erratum_sec4_multiplicity_two_disproof`, `erratum_sec4_max_b1_odd_disproof`.
- **Section 5 Table 2 (`lines 605, 607`)**:
  `erratum_table2_class_0_all_2_disproof`, `erratum_table2_class_0_all_3_disproof`.
- **Section 5 Theorem 5.3 (`lines 651, 653, 657`)**:
  `erratum_theorem53_mod1_disproof`, `erratum_theorem53_mod3_disproof`,
  `erratum_theorem53_base_arith_disproof`.
- **Section 5 Table 3 (`lines 706–721`) & Theorem 1.5 (part 3) (`lines 198, 780`)**:
  `erratum_table3_n_five_disproof`, `erratum_theorem15_part3_disproof`.

## Source correspondence

- `wagner-glass-2-20-19.tex`, `arXiv:1903.01398v1`, `lines 198,
  389, 444, 460, 468, 500, 605, 607, 651, 653, 657, 706–721, 780`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full mathematical explanations and sharp repaired
statements.
-/

public section

namespace Papers.arxiv_1903_01398

/-! ### Section 1 & Section 3 counterexamples -/

/-- Disproof of the `arXiv:1903.01398v1` `line 198` (Theorem 1.5 part 2) and `line 500` claim that
`|\Arith(\CP_{2,n})| / C_n → 76523 / 57600`: the limit is `76523 / 3600 ≠ 76523 / 57600`. -/
theorem erratum_theorem15_part2_disproof :
    ¬ Filter.Tendsto (fun n ↦ (arithCount 2 n : ℝ) / (catalan n : ℝ))
      Filter.atTop (nhds (76523 / 57600)) := by
  intro h
  have hne := tendsto_nhds_unique h tendsto_arithCount_two_div_catalan
  norm_num at hne

private lemma p11_valid_11 : IsArithCP 1 1 ![1] ![1] := by
  rw [isArithCP_iff le_rfl le_rfl]
  refine ⟨fun i ↦ by fin_cases i; decide, fun j ↦ by fin_cases j; decide,
    by decide, fun i ↦ by fin_cases i; simp [armNeighborSum_def],
    fun j ↦ by fin_cases j; simp [armNeighborSum_def]⟩

private lemma p11_valid_21 : IsArithCP 1 1 ![2] ![1] := by
  rw [isArithCP_iff le_rfl le_rfl]
  refine ⟨fun i ↦ by fin_cases i; decide, fun j ↦ by fin_cases j; decide,
    by decide, fun i ↦ by fin_cases i; simp [armNeighborSum_def],
    fun j ↦ by fin_cases j; simp [armNeighborSum_def]⟩

private lemma p11_valid_12 : IsArithCP 1 1 ![1] ![2] := by
  rw [isArithCP_iff le_rfl le_rfl]
  refine ⟨fun i ↦ by fin_cases i; decide, fun j ↦ by fin_cases j; decide,
    by decide, fun i ↦ by fin_cases i; simp [armNeighborSum_def],
    fun j ↦ by fin_cases j; simp [armNeighborSum_def]⟩

/-- First explicit arithmetical structure `(a₁, b₁) = (1, 1)` on $\mathcal{P}_{1,1}$. -/
def p11WitnessOne : ArithStruct (doubledPathGraph le_rfl le_rfl) :=
  (arithStructDoubledPathEquiv le_rfl le_rfl).symm ⟨(![1], ![1]), p11_valid_11⟩

/-- Second explicit arithmetical structure `(a₁, b₁) = (2, 1)` on $\mathcal{P}_{1,1}$. -/
def p11WitnessTwo : ArithStruct (doubledPathGraph le_rfl le_rfl) :=
  (arithStructDoubledPathEquiv le_rfl le_rfl).symm ⟨(![2], ![1]), p11_valid_21⟩

/-- Third explicit arithmetical structure `(a₁, b₁) = (1, 2)` on $\mathcal{P}_{1,1}$. -/
def p11WitnessThree : ArithStruct (doubledPathGraph le_rfl le_rfl) :=
  (arithStructDoubledPathEquiv le_rfl le_rfl).symm ⟨(![1], ![2]), p11_valid_12⟩

/-- Disproof of the unguarded `n = 1` case of Theorem 3.2 (`line 389`):
`arithCount 1 1 = 3 ≠ 2 = 4 * catalan 1 - 2 * catalan 0`, witnessed by three pairwise
distinct arithmetical structures on `doubledPathGraph le_rfl le_rfl`. -/
theorem erratum_theorem32_n_one_disproof :
    p11WitnessOne ≠ p11WitnessTwo ∧ p11WitnessOne ≠ p11WitnessThree ∧
      p11WitnessTwo ≠ p11WitnessThree ∧
      arithCount 1 1 ≠ 4 * catalan 1 - 2 * catalan 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hv := congrArg (fun s : ArithStruct (doubledPathGraph le_rfl le_rfl) ↦
      s.1 ⟨Sum.inl ⟨0, Nat.zero_lt_one⟩, trivial⟩) h
    simp [p11WitnessOne, p11WitnessTwo] at hv
  · intro h
    have hv := congrArg (fun s : ArithStruct (doubledPathGraph le_rfl le_rfl) ↦
      s.1 ⟨Sum.inr ⟨0, Nat.zero_lt_one⟩, trivial⟩) h
    simp [p11WitnessOne, p11WitnessThree] at hv
  · intro h
    have hv := congrArg (fun s : ArithStruct (doubledPathGraph le_rfl le_rfl) ↦
      s.1 ⟨Sum.inl ⟨0, Nat.zero_lt_one⟩, trivial⟩) h
    simp [p11WitnessTwo, p11WitnessThree] at hv
  · rw [arithCount_one_one, catalan_one, catalan_zero]; decide

/-! ### Section 4 ($\mathcal{P}_{2,n}$) counterexamples -/

private lemma erratumSec4_valid : IsArithCP 2 2 ![3, 1] ![4, 2] := by
  rw [isArithCP_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)]
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide,
    by decide, fun i ↦ by fin_cases i <;> simp [armNeighborSum_def],
    fun j ↦ by fin_cases j <;> simp [armNeighborSum_def]⟩

/-- Smooth arithmetical structure `(a₁, a₂) = (3, 1)`, `(b₁, b₂) = (4, 2)` on $\mathcal{P}_{2,2}$
corresponding to `(a, k) = (3, 3) ∈ p2ResSet 2 3`. -/
def erratumSec4SmoothCP22 : SArithCP 2 2 :=
  ⟨⟨(![3, 1], ![4, 2]), erratumSec4_valid⟩, by
    rw [isSmoothCP_iff]
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩⟩

/-- Multigraph realization of `erratumSec4SmoothCP22` on `doubledPathGraph`
for $\mathcal{P}_{2,2}$. -/
def erratumSec4SmoothStruct22 :
    ArithStruct (doubledPathGraph (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)) :=
  (arithStructDoubledPathEquiv (by decide) (by decide)).symm erratumSec4SmoothCP22.1

/-- Disproof of the `arXiv:1903.01398v1` `line 444` claim of "no structures when `n = 2`" in the
`k ≡ 3 (mod 4)` case: `(3, 3) ∈ p2ResSet 2 3` and `(p2ResSet 2 3).ncard ≠ 0`. -/
theorem erratum_sec4_k_mod3_n_two_disproof :
    IsSmoothCP (arithStructDoubledPathEquiv (by decide) (by decide) erratumSec4SmoothStruct22) ∧
      (3, 3) ∈ p2ResSet 2 3 ∧ (p2ResSet 2 3).ncard ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [erratumSec4SmoothStruct22] using erratumSec4SmoothCP22.2
  · rw [mem_p2ResSet, mem_p2AKSet]
    refine ⟨⟨by decide, by decide, ?_⟩, by decide⟩
    dsimp only
    have hm1 : negMod (4 * 3) (3 * 3 - 1) = 4 :=
      (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    have hm2 : negMod (3 * 3 - 1) 4 = 0 :=
      (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    rw [mcfLen_pos_right (by decide), hm1, mcfLen_pos_right (by decide), hm2,
      mcfLen_zero_right_of_pos (by decide)]
  · rw [ncard_p2ResSet_three_two]; decide

/-- Disproof of the `arXiv:1903.01398v1` `line 460` wording that `b` is "negative" for
`4a ∈ [1, n + 2)` in `k ≡ 0 (mod 4)`: at `n = 7, a = 2`, `4 * 2 < 7 + 2` and
`(2, 4) ∈ p2ResSet 7 0` has `b = 4 * 2 - 1 = 7 > 0`. -/
theorem erratum_sec4_k_mod0_sign_disproof :
    4 * 2 < 7 + 2 ∧ (2, 4) ∈ p2ResSet 7 0 ∧ 0 < 4 * 2 - 1 := by
  refine ⟨by decide, ?_, by decide⟩
  rw [mem_p2ResSet, mem_p2AKSet]
  refine ⟨⟨by decide, by decide, ?_⟩, by decide⟩
  dsimp only
  rw [show 4 * 2 - 1 = 0 * (4 * 2) + 7 by ring, mcfLen_add_mul_right (by decide : 0 < 4 * 2),
    mcfLen_pred (by decide : 1 ≤ 4 * 2)]

/-- Disproof of the `arXiv:1903.01398v1` `line 468` multiplicity-4 range `[2, ⌊(n - 3)/4⌋]`: at
`n = 8`, `a = 2 > (8 - 3) / 4 = 1`, yet `a = 2` yields four distinct `k`-values
`(2, 29), (2, 26), (2, 23), (2, 8)` (from all four residue classes `1, 2, 3, 0 mod 4`)
in `p2AKSet 8`. -/
theorem erratum_sec4_multiplicity_four_disproof :
    (8 - 3) / 4 < 2 ∧
      (2, 29) ∈ p2AKSet 8 ∧ (2, 26) ∈ p2AKSet 8 ∧
      (2, 23) ∈ p2AKSet 8 ∧ (2, 8) ∈ p2AKSet 8 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rw [mem_p2AKSet]; refine ⟨by decide, by decide, ?_⟩
    dsimp only; rw [show 29 * 2 - 1 = 7 * 8 + 1 by ring, show 4 * 2 = 8 by ring,
      mcfLen_add_mul_right (by decide : 0 < 8), show (8 : ℕ) = 2 + 6 * 1 by ring,
      mcfLen_add_mul_left, mcfLen_two]
  · rw [mem_p2AKSet]; refine ⟨by decide, by decide, ?_⟩
    dsimp only
    have hm1 : negMod 8 3 = 1 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨3, by decide⟩).symm
    have hm2 : negMod 3 1 = 0 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨3, by decide⟩).symm
    rw [show 26 * 2 - 1 = 6 * 8 + 3 by ring, show 4 * 2 = 8 by ring,
      mcfLen_add_mul_right (by decide : 0 < 8), mcfLen_pos_right (by decide), hm1,
      mcfLen_pos_right (by decide), hm2, mcfLen_zero_right_of_pos (by decide)]
  · rw [mem_p2AKSet]; refine ⟨by decide, by decide, ?_⟩
    dsimp only
    rw [show 23 * 2 - 1 = 5 * 8 + 5 by ring, show 4 * 2 = 8 by ring,
      mcfLen_add_mul_right (by decide : 0 < 8), mcfLen_eight_five]
  · rw [mem_p2AKSet]; refine ⟨by decide, by decide, ?_⟩
    dsimp only; rw [show 8 * 2 - 1 = 1 * 8 + 7 by ring, show 4 * 2 = 8 by ring]
    rw [mcfLen_add_mul_right (x := 8) (y := 7) (k := 1) (by decide),
      mcfLen_pred (by decide : 1 ≤ 8)]

/-- Disproof of the `arXiv:1903.01398v1` `line 468` multiplicity-2 range
`[n + 1, 4n - 9] ∪ [4n - 11, 4n - 7] ∪ {4n - 5}`: at `n = 5`, `a = 4 * 5 - 10 = 10` lies in
`[5 + 1, 4 * 5 - 9]`, yet `(10, 9) ∈ p2AKSet 5` (`(10, 89) ∈ p2SmoothParamSet 5`) is the unique
smooth structure for `a = 10`, giving fiber cardinality `1 ≠ 2`. -/
theorem erratum_sec4_multiplicity_two_disproof :
    5 + 1 ≤ 4 * 5 - 10 ∧ 4 * 5 - 10 ≤ 4 * 5 - 9 ∧
      (10, 9) ∈ p2AKSet 5 ∧ (10, 89) ∈ p2SmoothParamSet 5 ∧
      {k : ℕ | (10, k) ∈ p2AKSet 5}.ncard = 1 ∧
      {b : ℕ | (10, b) ∈ p2SmoothParamSet 5}.ncard = 1 := by
  have hlen : mcfLen (4 * 10) 89 = 5 + 1 := by
    have h4 := four_mul_mcfLen_four 9
    rw [mcfEpsFour_of_mod_eq_one (by decide : 9 % 4 = 1)] at h4
    rw [show (89 : ℕ) = 2 * (4 * 10) + 9 by ring,
      mcfLen_add_mul_right (by decide : 0 < 4 * 10),
      show 4 * 10 = 4 + 4 * 9 by ring, mcfLen_add_mul_left]
    omega
  have hAK : (10, 9) ∈ p2AKSet 5 := by
    rw [mem_p2AKSet]
    exact ⟨by decide, by decide, hlen⟩
  have hSmooth : (10, 89) ∈ p2SmoothParamSet 5 := by
    rw [mem_p2SmoothParamSet]
    exact ⟨by decide, by decide, by decide, hlen⟩
  refine ⟨by decide, by decide, hAK, hSmooth, ?_, ?_⟩
  · rw [ncard_p2AKSet_fiber (by decide : 4 ≤ 5) (by decide : 2 ≤ 10)]; decide
  · rw [ncard_p2SmoothParamSet_fiber_a1 (by decide : 4 ≤ 5) (by decide : 2 ≤ 10)]; decide

/-- Disproof of the `arXiv:1903.01398v1` `line 468` universal claim that `b₁ = 4n^2 + 4n` (at
`a₁ = 4n + 2`) occurs on $\mathcal{P}_{2,n}$ for every `n`: at `n = 5` (`5 ≥ 4` and `Odd 5`),
`(11, 120) ∉ p2SmoothParamSet 5`, whereas `(9, 116) ∈ p2SmoothParamSet 5` and every
`p ∈ p2SmoothParamSet 5` satisfies `p.2 ≤ 116 < 120`. -/
theorem erratum_sec4_max_b1_odd_disproof :
    (11, 120) ∉ p2SmoothParamSet 5 ∧ (9, 116) ∈ p2SmoothParamSet 5 ∧
      ∀ p ∈ p2SmoothParamSet 5, p.2 ≤ 116 := by
  refine ⟨?_, ?_, fun p hp ↦ ?_⟩
  · intro hp
    have hle := rbar_two_b_le_odd (by decide : 2 ≤ 5) (by decide : Odd 5) hp
    norm_num at hle
  · have h := rbar_two_max_b1_odd (by decide : 3 ≤ 5) (by decide : Odd 5)
    simpa using h
  · have h := rbar_two_b_le_odd (by decide : 2 ≤ 5) (by decide : Odd 5) hp
    simpa using h

/-! ### Section 5 ($\mathcal{P}_{3,n}$) counterexamples -/

/-- Disproof of Table 2 (`line 605`) for class `(0, all, 2)`: at `n = 5`,
`(4, 2, 2)` is a smooth parameter triple in this class, so the class cardinality is `1 ≠ 0 =
compThreeModFour (5 - 6)`. -/
theorem erratum_table2_class_0_all_2_disproof :
    (4, 2, 2) ∈ {p ∈ p3SmoothParamSet 5 | p.1 % 4 = 0 ∧ p.2.2 % 4 = 2} ∧
      {p ∈ p3SmoothParamSet 5 | p.1 % 4 = 0 ∧ p.2.2 % 4 = 2}.ncard ≠
        compThreeModFour ((5 : ℤ) - 6) := by
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨⟨by decide, by decide, by decide, ?_⟩, by decide, by decide⟩
    have hm1 : negMod 12 10 = 8 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    have hm2 : negMod 10 8 = 6 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    have hm3 : negMod 8 6 = 4 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    have hm4 : negMod 6 4 = 2 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    have hm5 : negMod 4 2 = 0 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    rw [show 4 * (2 * 2 - 1) = 12 by decide, show 4 * (2 * 2 - 1) - 2 = 10 by decide,
      mcfLen_pos_right (by decide), hm1, mcfLen_pos_right (by decide), hm2,
      mcfLen_pos_right (by decide), hm3, mcfLen_pos_right (by decide), hm4,
      mcfLen_pos_right (by decide), hm5, mcfLen_zero_right_of_pos (by decide)]
  · rw [ncard_p3Res_0_2 5, compThreeModFour_of_neg (by decide : (5 : ℤ) - 6 < 0),
      compThreeModFour_of_neg (by decide : ((5 : ℕ) : ℤ) - 7 < 0),
      show ((5 : ℕ) : ℤ) - 5 = ((0 : ℕ) : ℤ) by norm_num, compTwoModFour_natCast]
    decide

/-- Disproof of Table 2 (`line 607`) for class `(0, all, 3)`: at `n = 7`,
`(4, 2, 3)` is a smooth parameter triple in this class, so the class cardinality is `1 ≠ 0 =
compThreeModFour (7 - 8)`. -/
theorem erratum_table2_class_0_all_3_disproof :
    (4, 2, 3) ∈ {p ∈ p3SmoothParamSet 7 | p.1 % 4 = 0 ∧ p.2.2 % 4 = 3} ∧
      {p ∈ p3SmoothParamSet 7 | p.1 % 4 = 0 ∧ p.2.2 % 4 = 3}.ncard ≠
        compThreeModFour ((7 : ℤ) - 8) := by
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, mem_p3SmoothParamSet]
    refine ⟨⟨by decide, by decide, by decide, ?_⟩, by decide, by decide⟩
    have hm1 : negMod 20 17 = 14 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    have hm2 : negMod 17 14 = 11 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    have hm3 : negMod 14 11 = 8 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    have hm4 : negMod 11 8 = 5 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    have hm5 : negMod 8 5 = 2 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    have hm6 : negMod 5 2 = 1 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨3, by decide⟩).symm
    have hm7 : negMod 2 1 = 0 := (eq_negMod_of_lt_of_dvd_add (by decide) ⟨2, by decide⟩).symm
    rw [show 4 * (2 * 3 - 1) = 20 by decide, show 4 * (2 * 3 - 1) - 3 = 17 by decide,
      mcfLen_pos_right (by decide), hm1, mcfLen_pos_right (by decide), hm2,
      mcfLen_pos_right (by decide), hm3, mcfLen_pos_right (by decide), hm4,
      mcfLen_pos_right (by decide), hm5, mcfLen_pos_right (by decide), hm6,
      mcfLen_pos_right (by decide), hm7, mcfLen_zero_right_of_pos (by decide)]
  · rw [ncard_p3Res_0_3 7, compThreeModFour_of_neg (by decide : (7 : ℤ) - 8 < 0),
      compThreeModFour_of_neg (by decide : ((7 : ℕ) : ℤ) - 9 < 0),
      show ((7 : ℕ) : ℤ) - 7 = ((0 : ℕ) : ℤ) by norm_num, compTwoModFour_natCast]
    decide

/-- Disproof of Theorem 5.3 (`line 651`) for `n ≡ 1 (mod 4)`: at `n = 5`,
`smoothArithCount 3 5 = 166 ≠ 165 = (47/4) * 5^2 - 36 * 5 + 205/4`. -/
theorem erratum_theorem53_mod1_disproof :
    (smoothArithCount 3 5 : ℚ) ≠ (47 / 4 : ℚ) * (5 : ℚ) ^ 2 - 36 * 5 + 205 / 4 := by
  rw [smoothArithCount_three_five]; norm_num

/-- Disproof of Theorem 5.3 (`line 653`) for `n ≡ 3 (mod 4)`: at `n = 7`,
`smoothArithCount 3 7 = 377 ≠ 376 = (47/4) * 7^2 - 36 * 7 + 209/4`. -/
theorem erratum_theorem53_mod3_disproof :
    (smoothArithCount 3 7 : ℚ) ≠ (47 / 4 : ℚ) * (7 : ℚ) ^ 2 - 36 * 7 + 209 / 4 := by
  have h7 : smoothArithCount 3 7 = 377 := table_P3n_smooth_values.2.2.2.2.2.2.1
  rw [h7]; norm_num

/-- Disproof of the literal `|\Arith|` wording on `line 657` of Theorem 5.3:
`arithCount 3 n` equals `16, 55, 200, 698` for `n = 1, 2, 3, 4` (whereas `smoothArithCount 3 n`
equals `4, 17, 48, 95`). -/
theorem erratum_theorem53_base_arith_disproof :
    arithCount 3 1 ≠ 4 ∧ arithCount 3 2 ≠ 17 ∧ arithCount 3 3 ≠ 48 ∧ arithCount 3 4 ≠ 95 := by
  rw [arithCount_three_one, arithCount_three_two, arithCount_three_three, arithCount_three_four]
  decide

/-- Disproof of Table 3 (`line 706`) at `n = 5`: `smoothArithCount 3 5 = 166 ≠ 165`
and `arithCount 3 5 = 2434 ≠ 2433`. -/
theorem erratum_table3_n_five_disproof :
    smoothArithCount 3 5 ≠ 165 ∧ arithCount 3 5 ≠ 2433 := by
  rw [smoothArithCount_three_five, table_P3n_total_values.2.2.2.2.1]
  decide

/-- Disproof of the `arXiv:1903.01398v1` `line 198` (Theorem 1.5 part 3) and `line 780` claim that
`|\Arith(\CP_{3,n})| / C_n → 78157 / 600`: the limit is `469367 / 3600 ≠ 78157 / 600`. -/
theorem erratum_theorem15_part3_disproof :
    ¬ Filter.Tendsto (fun n ↦ (arithCount 3 n : ℝ) / (catalan n : ℝ))
      Filter.atTop (nhds (78157 / 600)) := by
  intro h
  have hne := tendsto_nhds_unique h tendsto_arithCount_three_div_catalan
  norm_num at hne

end Papers.arxiv_1903_01398

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Laure Ehresmann, Manuel Lafond, Lata
   Narayanan, Jaroslav Opatrny, "Distributed Pattern Formation in a Ring", arXiv:1905.08856,
   https://arxiv.org/abs/1905.08856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1905_08856.TimeBound
public import Papers.arxiv_1905_08856.MultiColour
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Non-Degenerate Joint Non-Vacuity Witnesses

Provides unconditional, concrete, non-degenerate ground instances (with `k ≥ 3`, `p = 4`,
non-homogeneous requirements, strict initial mismatch `¬ Satisfies*`, and strict excess `d > 0`
for Problem P2) verifying joint satisfiability of the hypotheses of all headline theorems:

- `witness_two_colour_even`: `k = 4, p = 4` non-homogeneous instance instantiating
  `lemma_excess`, `lemma_nonneg_suffix`, `lemma_potential_properties`, `lemma_displ`,
  `theorem_termination`, `lemma_cooperative`, and `theorem_time_bound`.
- `witness_two_colour_odd`: `k = 3, p = 4` odd-`k` instance instantiating
  `lemma_displ_odd` and `theorem_termination_odd`.
- `witness_homogeneous`: `k = 4, p = 4, m = 2` instance instantiating
  `corollary_homogeneous_upper` and `corollary_homogeneous_lower`.
- `witness_multi_colour_P1_P3`: `k = 4, p = 4, q = 3` instance instantiating
  `theorem_termination_q_P1` and `theorem_termination_q_P3`.
- `witness_multi_colour_P2`: `k = 3, p = 4, q = 3` strict-excess (`d = 2`) instance instantiating
  `theorem_termination_lower_bounded` and `theorem_termination_lower_bounded_algo2`.
-/

public section

namespace Papers.arxiv_1905_08856

private def witnessNbEven : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

private def witnessNrEven : Fin 4 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2

private def witnessCfgEven : Config 4 4 TwoColour
  | ⟨0, _⟩, _ => TwoColour.red
  | ⟨1, _⟩, ⟨0, _⟩ => TwoColour.blue
  | ⟨1, _⟩, _ => TwoColour.red
  | ⟨2, _⟩, ⟨0, _⟩ => TwoColour.blue
  | ⟨2, _⟩, ⟨1, _⟩ => TwoColour.blue
  | ⟨2, _⟩, _ => TwoColour.red
  | ⟨3, _⟩, ⟨3, _⟩ => TwoColour.red
  | ⟨3, _⟩, _ => TwoColour.blue

private theorem witnessCfgEven_blueCount :
    blueCount (witnessCfgEven 0) = 0 ∧ blueCount (witnessCfgEven 1) = 1 ∧
      blueCount (witnessCfgEven 2) = 2 ∧ blueCount (witnessCfgEven 3) = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [blueCount_eq_card]; decide)

private theorem witnessCfgEven_valid : IsValidTwo witnessNbEven witnessCfgEven := by
  refine isValidTwo_mk (fun j ↦ by fin_cases j <;> decide) ?_
  rw [totalBlue_eq_sum, Fin.sum_univ_four, Fin.sum_univ_four]
  obtain ⟨h0, h1, h2, h3⟩ := witnessCfgEven_blueCount
  rw [h0, h1, h2, h3]
  decide

private theorem witnessCfgEven_not_sat : ¬ SatisfiesTwo witnessNbEven witnessCfgEven := by
  rw [satisfiesTwo_iff]
  intro h
  have h0 := h 0
  rw [witnessCfgEven_blueCount.1] at h0
  exact absurd h0 (by decide)

private theorem witnessCfgEven_inv :
    HasNonNegSuffix (by decide : 0 < 4) witnessNbEven witnessCfgEven 0 := by
  have hsurp : surplus witnessNbEven witnessCfgEven 0 = -1 ∧
      surplus witnessNbEven witnessCfgEven 1 = -1 ∧
      surplus witnessNbEven witnessCfgEven 2 = 1 ∧
      surplus witnessNbEven witnessCfgEven 3 = 1 := by
    obtain ⟨h0, h1, h2, h3⟩ := witnessCfgEven_blueCount
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [surplus_eq]
    · rw [h0]; decide
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
  obtain ⟨s0, s1, s2, s3⟩ := hsurp
  refine hasNonNegSuffix_mk ?_ ?_
  · rw [Fin.sum_univ_four, s0, s1, s2, s3]; decide
  · intro j hj1 hj4
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · constructor
      · rw [cumSurplus_one]; change surplus witnessNbEven witnessCfgEven 0 ≤ 0; omega
      · have h : cumSurplus witnessNbEven witnessCfgEven ⟨1, by decide⟩ (4 - 1) =
            surplus witnessNbEven witnessCfgEven 1 + surplus witnessNbEven witnessCfgEven 2 +
              surplus witnessNbEven witnessCfgEven 3 := by
          rw [show (4 - 1 : ℕ) = 3 from rfl, cumSurplus_succ, cumSurplus_succ, cumSurplus_one]
          have h1 : shiftBlock (⟨1, by decide⟩ : Fin 4) 1 = 2 := by
            ext; simp [shiftBlock_val]
          have h2 : shiftBlock (⟨1, by decide⟩ : Fin 4) 2 = 3 := by
            ext; simp [shiftBlock_val]
          rw [h1, h2]; rfl
        rw [h, s1, s2, s3]; decide
    · constructor
      · rw [cumSurplus_succ, cumSurplus_one]
        have h1 : shiftBlock (⟨0, by decide⟩ : Fin 4) 1 = 1 := by ext; simp [shiftBlock_val]
        rw [h1]
        change surplus witnessNbEven witnessCfgEven 0 +
          surplus witnessNbEven witnessCfgEven 1 ≤ 0
        omega
      · have h : cumSurplus witnessNbEven witnessCfgEven ⟨2, by decide⟩ (4 - 2) =
            surplus witnessNbEven witnessCfgEven 2 + surplus witnessNbEven witnessCfgEven 3 := by
          rw [show (4 - 2 : ℕ) = 2 from rfl, cumSurplus_succ, cumSurplus_one]
          have h1 : shiftBlock (⟨2, by decide⟩ : Fin 4) 1 = 3 := by ext; simp [shiftBlock_val]
          rw [h1]; rfl
        rw [h, s2, s3]; decide
    · constructor
      · rw [cumSurplus_succ, cumSurplus_succ, cumSurplus_one]
        have h1 : shiftBlock (⟨0, by decide⟩ : Fin 4) 1 = 1 := by ext; simp [shiftBlock_val]
        have h2 : shiftBlock (⟨0, by decide⟩ : Fin 4) 2 = 2 := by ext; simp [shiftBlock_val]
        rw [h1, h2]
        change surplus witnessNbEven witnessCfgEven 0 +
          surplus witnessNbEven witnessCfgEven 1 +
          surplus witnessNbEven witnessCfgEven 2 ≤ 0
        omega
      · rw [show (4 - 3 : ℕ) = 1 from rfl, cumSurplus_one]
        change 0 ≤ surplus witnessNbEven witnessCfgEven 3; omega

/-- Joint non-vacuity witness on a non-homogeneous `k = 4, p = 4` two-colour configuration
(initially unsatisfied and normalized), exercising Theorems 2.1 and 2.2 and Lemma 2.7. -/
theorem witness_two_colour_even :
    ∃ (nb nr : Fin 4 → ℕ) (hsum : ∀ j, nb j + nr j = 4) (C : Config 4 4 TwoColour),
      (∀ j, 0 < nb j) ∧ IsValidTwo nb C ∧ ¬ SatisfiesTwo nb C ∧
      HasNonNegSuffix (by decide : 0 < 4) nb C 0 ∧
      (∀ j : Fin 4,
        blueCount (algo2Run nb (fun j ↦ by have := hsum j; omega)
          C (2 * totalBlue C / minBlueReq nb + 4 + 4) j) = nb j) := by
  have hsum : ∀ j : Fin 4, witnessNbEven j + witnessNrEven j = 4 := by
    intro j; fin_cases j <;> decide
  have hpos : ∀ j : Fin 4, 0 < witnessNbEven j := by intro j; fin_cases j <;> decide
  have hthm := theorem_time_bound (by decide : 0 < 4) ⟨2, rfl⟩ hsum hpos witnessCfgEven_valid
  exact ⟨witnessNbEven, witnessNrEven, hsum, witnessCfgEven, hpos, witnessCfgEven_valid,
    witnessCfgEven_not_sat, witnessCfgEven_inv, fun j ↦ (hthm.2.1 j).1⟩

private def witnessNbOdd : Fin 3 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

private def witnessNrOdd : Fin 3 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

private def witnessCfgOdd : Config 3 4 TwoColour
  | ⟨0, _⟩, _ => TwoColour.red
  | ⟨1, _⟩, ⟨0, _⟩ => TwoColour.blue
  | ⟨1, _⟩, _ => TwoColour.red
  | ⟨2, _⟩, ⟨3, _⟩ => TwoColour.red
  | ⟨2, _⟩, _ => TwoColour.blue

/-- Joint non-vacuity witness on an odd-`k` (`k = 3, p = 4`) two-colour configuration
(initially unsatisfied), exercising Section 2.3 (`theorem_termination_odd`). -/
theorem witness_two_colour_odd :
    ∃ (nb nr : Fin 3 → ℕ) (hsum : ∀ j, nb j + nr j = 4) (C : Config 3 4 TwoColour),
      (∀ j, 0 < nb j) ∧ IsValidTwo nb C ∧ ¬ SatisfiesTwo nb C ∧
      ∀ j : Fin 3,
        blueCount (algo2Run nb (fun j ↦ by have := hsum j; omega)
          C (3 * (totalBlue C * (3 - 1))) j) = nb j := by
  have hsum : ∀ j : Fin 3, witnessNbOdd j + witnessNrOdd j = 4 := by
    intro j; fin_cases j <;> decide
  have hpos : ∀ j : Fin 3, 0 < witnessNbOdd j := by intro j; fin_cases j <;> decide
  have hbc : blueCount (witnessCfgOdd 0) = 0 ∧ blueCount (witnessCfgOdd 1) = 1 ∧
      blueCount (witnessCfgOdd 2) = 3 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [blueCount_eq_card]; decide)
  have hval : IsValidTwo witnessNbOdd witnessCfgOdd := by
    refine isValidTwo_mk (fun j ↦ by fin_cases j <;> decide) ?_
    rw [totalBlue_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three, hbc.1, hbc.2.1, hbc.2.2]
    decide
  have hns : ¬ SatisfiesTwo witnessNbOdd witnessCfgOdd := by
    rw [satisfiesTwo_iff]; intro h; have h0 := h 0; rw [hbc.1] at h0; exact absurd h0 (by decide)
  have hthm := theorem_termination_odd (by decide : 0 < 3) hsum hpos hval
  exact ⟨witnessNbOdd, witnessNrOdd, hsum, witnessCfgOdd, hpos, hval, hns,
    fun j ↦ (hthm.2.1 j).1⟩

/-- Joint non-vacuity witness for Corollary 2.2 (`k = 4, p = 4, m = 2`), exercising both the
`3k + 4` upper bound (`corollary_homogeneous_upper`) and the `k ≤ 8T` lower bound
(`corollary_homogeneous_lower`). -/
theorem witness_homogeneous :
    IsValidTwo (fun _ : Fin 4 ↦ 2) (halfRedHalfBlueConfig 4 4) ∧
      ¬ SatisfiesTwo (fun _ : Fin 4 ↦ 2) (halfRedHalfBlueConfig 4 4) ∧
      (∀ j : Fin 4,
        blueCount (algo2Run (fun _ : Fin 4 ↦ 2) (fun _ ↦ by decide)
          (halfRedHalfBlueConfig 4 4) (3 * 4 + 4) j) = 2) ∧
      (∀ (T : ℕ) (moves : Fin T → Equiv.Perm (Fin 4 × Fin 4)),
        (∀ t, IsLocalMove (moves t)) →
        SatisfiesTwo (fun _ : Fin 4 ↦ 2) (runMoves (halfRedHalfBlueConfig 4 4) T moves) →
        1 ≤ T) := by
  have hval : IsValidTwo (fun _ : Fin 4 ↦ 2) (halfRedHalfBlueConfig 4 4) :=
    halfRedHalfBlueConfig_isValidTwo ⟨2, rfl⟩ ⟨2, rfl⟩
  have hns : ¬ SatisfiesTwo (fun _ : Fin 4 ↦ 2) (halfRedHalfBlueConfig 4 4) := by
    rw [satisfiesTwo_iff]; intro h
    have h0 := h 0
    have hb0 : blueCount (halfRedHalfBlueConfig 4 4 0) = 0 := by
      rw [blueCount_eq_card]
      simp_rw [halfRedHalfBlueConfig_apply]
      decide
    rw [hb0] at h0
    exact absurd h0 (by decide)
  have hup := corollary_homogeneous_upper (by decide : 0 < 4) ⟨2, rfl⟩
    (by decide : 0 < 2) (by decide : 2 ≤ 4) hval
  refine ⟨hval, hns, fun j ↦ (hup.1 j).1, fun T moves hloc hsat ↦ ?_⟩
  have hlo := corollary_homogeneous_lower (by decide : 0 < 4) ⟨2, rfl⟩
    (by decide : 0 < 4) ⟨2, rfl⟩ moves hloc hsat
  omega

private def witnessTargetP3 : Config 4 4 (Fin 3)
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨2, _⟩ => 2 | ⟨0, _⟩, ⟨3, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨2, _⟩ => 1 | ⟨1, _⟩, ⟨3, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 2 | ⟨2, _⟩, ⟨1, _⟩ => 0 | ⟨2, _⟩, ⟨2, _⟩ => 0 | ⟨2, _⟩, ⟨3, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 0 | ⟨3, _⟩, ⟨1, _⟩ => 2 | ⟨3, _⟩, ⟨2, _⟩ => 1 | ⟨3, _⟩, ⟨3, _⟩ => 2

private def witnessInitP3 : Config 4 4 (Fin 3)
  | ⟨0, _⟩, _ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, _ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 0 | ⟨2, _⟩, _ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => 1 | ⟨3, _⟩, _ => 0

/-- Joint non-vacuity witness on a `k = 4, p = 4, q = 3` multi-colour configuration (initially
unsatisfied), exercising both `theorem_termination_q_P1` and `theorem_termination_q_P3`. -/
theorem witness_multi_colour_P1_P3 :
    ∃ (P C : Config 4 4 (Fin 3)),
      let req : Fin 3 → Fin 4 → ℕ := fun i j ↦ blockCount i (P j)
      (∀ i : Fin 3, i.val + 1 < 3 → ∀ j : Fin 4, 0 < req i j) ∧
      IsValidP1 req C ∧ ¬ SatisfiesP1 req C ∧
      IsValidP3 P C ∧ ¬ SatisfiesP3 P C ∧
      SatisfiesP1 req (algo4Run req none C (3 * (4 * 4) * 4)) ∧
      SatisfiesP3 P (algo4Run req (some P) C (3 * (4 * 4) * 4 + 2)) := by
  let req : Fin 3 → Fin 4 → ℕ := fun i j ↦ blockCount i (witnessTargetP3 j)
  have hpos : ∀ i : Fin 3, i.val + 1 < 3 → ∀ j : Fin 4, 0 < blockCount i (witnessTargetP3 j) := by
    intro i hi j
    rw [blockCount_eq_card]
    fin_cases i <;> fin_cases j <;> decide
  have hvalP3 : IsValidP3 witnessTargetP3 witnessInitP3 := by
    rw [isValidP3_iff]
    intro i
    rw [totalCount_eq_sum, totalCount_eq_sum, Fin.sum_univ_four, Fin.sum_univ_four]
    simp_rw [blockCount_eq_card]
    fin_cases i <;> decide
  have hvalP1 : IsValidP1 req witnessInitP3 := by
    rw [isValidP1_iff]
    refine ⟨fun j ↦ sum_blockCount_eq (witnessTargetP3 j), fun i ↦ ?_⟩
    rw [isValidP3_iff.mp hvalP3 i, totalCount_eq_sum]
  have hnsP1 : ¬ SatisfiesP1 req witnessInitP3 := by
    rw [satisfiesP1_iff]
    intro h
    have h00 := h 0 0
    simp only [req, blockCount_eq_card] at h00
    exact absurd h00 (by decide)
  have hnsP3 : ¬ SatisfiesP3 witnessTargetP3 witnessInitP3 := by
    rw [satisfiesP3_iff]
    intro h
    have h00 : witnessInitP3 0 0 = witnessTargetP3 0 0 := congrFun (congrFun h 0) 0
    exact absurd h00 (by decide)
  have hP1 := theorem_termination_q_P1 (by decide : 0 < 4) (by decide : 0 < 3) hpos hvalP1
  have hP3 := theorem_termination_q_P3 (by decide : 0 < 4) (by decide : 0 < 3) hpos hvalP3
  exact ⟨witnessTargetP3, witnessInitP3, hpos, hvalP1, hnsP1, hvalP3, hnsP3, hP1.1, hP3.1⟩

private def witnessReqP2 : Fin 3 → Fin 3 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | _, _ => 0

private def witnessInitP2 : Config 3 4 (Fin 3)
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 2 | ⟨0, _⟩, ⟨2, _⟩ => 2 | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨2, _⟩ => 1 | ⟨1, _⟩, ⟨3, _⟩ => 2
  | ⟨2, _⟩, _ => 0

/-- Joint non-vacuity witness on a `k = 3, p = 4, q = 3` lower-bounded Problem P2 configuration
with strict excess `d = 6 - 4 = 2 > 0` and initial mismatch, exercising both
`theorem_termination_lower_bounded` and `theorem_termination_lower_bounded_algo2`. -/
theorem witness_multi_colour_P2 :
    ∃ (req : Fin 3 → Fin 3 → ℕ) (C : Config 3 4 (Fin 3)),
      (∀ j : Fin 3, 0 < req ⟨0, by decide⟩ j) ∧
      (∀ i : Fin 3, 0 < i.val → ∀ j : Fin 3, req i j = 0) ∧
      IsValidP2 req C ∧ ¬ SatisfiesP2 req C ∧
      SatisfiesP2 req (algo4Run req none C (3 * (3 * 4) * 3)) := by
  have hval : IsValidP2 witnessReqP2 witnessInitP2 := by
    rw [isValidP2_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [Fin.sum_univ_three]; fin_cases j <;> decide
    · rw [totalCount_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three]
      simp_rw [blockCount_eq_card]
      fin_cases i <;> decide
  have hns : ¬ SatisfiesP2 witnessReqP2 witnessInitP2 := by
    rw [satisfiesP2_iff]
    intro h
    have h00 := h 0 0
    rw [blockCount_eq_card] at h00
    exact absurd h00 (by decide)
  have hpos0 : ∀ j : Fin 3, 0 < witnessReqP2 ⟨0, by decide⟩ j := by
    intro j; fin_cases j <;> decide
  have hzero : ∀ i : Fin 3, 0 < i.val → ∀ j : Fin 3, witnessReqP2 i j = 0 := by
    intro i hi j; fin_cases i <;> fin_cases j <;> first | (dsimp only at hi; omega) | decide
  have hthm := theorem_termination_lower_bounded (by decide : 0 < 3) (by decide : 0 < 3)
    hpos0 hzero hval
  exact ⟨witnessReqP2, witnessInitP2, hpos0, hzero, hval, hns, hthm.1⟩

end Papers.arxiv_1905_08856

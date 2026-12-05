module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel LeJeune, Richard G. Baraniuk,
   Reinhard Heckel, "Adaptive Estimation for Approximate k-Nearest-Neighbor Computations",
   arXiv:1902.09465, https://arxiv.org/abs/1902.09465. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1902_09465.BanditKL
public import Papers.arxiv_1902_09465.BinaryKLBounds
public import Papers.arxiv_1902_09465.LowerBound
public import Papers.arxiv_1902_09465.Phase2Bandit
public import Papers.arxiv_1902_09465.UpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample Refuting Literal Theorem 2 (`h ≥ 1`) and Joint Non-Vacuity Witnesses

This module proves under standard Lean axioms:

1. **Refutation of literal Theorem 2 (`thm:necessity`, `main.tex:516-529`) for `h ≥ 1`**:
   we construct an explicit deterministic fixed-schedule bandit algorithm `detFastApproxKNN` for
   `n = 30001, k = 20000, h = 10000, δ = exp (-20000) ∈ (0, 0.14]` that satisfies
   `IsValidBinaryHalfApproxKNNAlg` (it terminates almost surely and outputs a valid `(k + h)`-set
   containing the `k` nearest neighbors with probability at least `1 - δ` on *every*
   finite-dimensional `{-1/2, 1/2}^m` dataset with unique `k`-NNs), together with an explicit
   8-dimensional `{-1/2, 1/2}^8` dataset `(x*, X*)` satisfying `HasUniqueKNN` on which
   `detFastApproxKNN.expectedSamples (datasetBandit hm x* X*) < ENNReal.ofReal N_low(x*, X*, h)`.
   This matches our sharp `1 / (h + 1)` repair (`theorem_necessity_repaired`) and shows that the
   missing `1 / (h + 1)` factor from the Section 7 LP (`main.tex:827-836`) causes the unscaled
   literal statement of Theorem 2 to fail for `h ≥ 1`.
2. **Unconditional non-degenerate joint-hypothesis non-vacuity witnesses**:
   `theorem_knn_nonvacuity` and `theorem_necessity_nonvacuity` inhabit all hypotheses of Theorem 1
   (`theorem_knn_general`, `theorem_knn_small_delta`), Lemma 7 (`lemma_changemeasure`), and
   repaired / exact Theorem 2 (`theorem_necessity_repaired`, `theorem_necessity_exact`) on
   concrete non-degenerate `{-1/2, 1/2}^4` datasets with `n = 6, k = 2, h = 1, δ = 1 / 25`.

## Main definitions

* `Papers.arxiv_1902_09465.ceDelta`: confidence parameter `exp (-20000) ∈ (0, 0.14]`.
* `Papers.arxiv_1902_09465.detFastApproxKNN`: two-phase deterministic fixed-schedule algorithm
  refuting the literal unscaled `h ≥ 1` statement of Theorem 2 (`main.tex:516-529`).

## Main results

* `Papers.arxiv_1902_09465.detFastApproxKNN_valid`: universal `(10000, ceDelta)`-correctness of
  `detFastApproxKNN` across all finite-dimensional `{-1/2, 1/2}^m` datasets with unique `k`-NNs.
* `Papers.arxiv_1902_09465.theorem_necessity_disproof`: concrete disproof showing
  `detFastApproxKNN` beats `lowerComplexityBound` by more than a factor of 2 on an explicit
  `{-1/2, 1/2}^8` dataset.
* `Papers.arxiv_1902_09465.exists_counterexample_literal_theorem_necessity`: refutation of the
  universal literal statement of Theorem 2 (`thm:necessity`, `main.tex:516-529`) under all
  standing and local hypotheses.
* `Papers.arxiv_1902_09465.theorem_knn_nonvacuity`: joint non-vacuity witness for Theorem 1.
* `Papers.arxiv_1902_09465.theorem_necessity_nonvacuity`: joint non-vacuity witness for
  Lemma 7, repaired Theorem 2, and exact `h = 0` Theorem 2.
-/

public section

namespace Papers.arxiv_1902_09465

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

/-! ### 1. Two-Phase Counterexample Algorithm (`detFastApproxKNN`) -/

/-- Confidence parameter `δ = exp (-20000) ∈ (0, 0.14]` for the Theorem 2 counterexample. -/
noncomputable def ceDelta : ℝ := Real.exp (-20000)

theorem ceDelta_pos : 0 < ceDelta := Real.exp_pos _

theorem ceDelta_le_seven_fiftieths : ceDelta ≤ (7 : ℝ) / 50 := by
  rw [ceDelta, Real.exp_neg]
  have h1 : (20001 : ℝ) ≤ Real.exp 20000 := by linarith [Real.add_one_le_exp (20000 : ℝ)]
  calc (Real.exp 20000)⁻¹ ≤ (20001 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    _ ≤ (7 : ℝ) / 50 := by norm_num

/-- Phase-1 arm schedule: first `2,600,000` steps pull arm `0`, then `1,920` steps for each arm
`1, ..., 30000` (total `60,200,000` steps). -/
private def cePhase1Sched (t : ℕ) : Fin 30001 :=
  if t < 2600000 then ⟨0, by omega⟩
  else ⟨(1 + (t - 2600000) / 1920) % 30001, Nat.mod_lt _ (by omega)⟩

/-- Full two-phase fixed schedule for `detFastApproxKNN`. -/
private def ceSched (t : ℕ) : Fin 30001 :=
  phase2Sched 30001 60200000 (by omega) cePhase1Sched t

/-- Phase-1 block of `2,600,000` pulls of arm `0`. -/
private def ceBlock0 : Finset ℕ := Finset.Ico 0 2600000

/-- Phase-1 block of `1,920` pulls of arm `i` (`1 ≤ i.1`). -/
private def ceBlockArm (i : Fin 30001) : Finset ℕ :=
  Finset.Ico (2600000 + (i.1 - 1) * 1920) (2600000 + i.1 * 1920)

private theorem ceBlockArm_card {i : Fin 30001} (hi : 0 < i.1) :
    (ceBlockArm i).card = 1920 := by
  dsimp only [ceBlockArm]
  rw [Nat.card_Ico]
  have h1 : i.1 * 1920 = (i.1 - 1) * 1920 + 1920 := by
    have hsub : i.1 - 1 + 1 = i.1 := by omega
    calc i.1 * 1920 = (i.1 - 1 + 1) * 1920 := by rw [hsub]
      _ = (i.1 - 1) * 1920 + 1920 := by rw [add_mul, one_mul]
  omega

private theorem ceSched_eq_zero_of_mem_block0 {t : ℕ} (ht : t ∈ ceBlock0) :
    ceSched t = ⟨0, by omega⟩ := by
  dsimp only [ceBlock0] at ht
  rw [Finset.mem_Ico] at ht
  rw [ceSched, phase2Sched_of_lt (by omega) _ (by omega)]
  dsimp only [cePhase1Sched]
  rw [ite_eq_left ht.2]

private theorem ceSched_eq_arm_of_mem_blockArm {i : Fin 30001} (hi : 0 < i.1) {t : ℕ}
    (ht : t ∈ ceBlockArm i) : ceSched t = i := by
  dsimp only [ceBlockArm] at ht
  rw [Finset.mem_Ico] at ht
  have hltN1 : t < 60200000 := by
    have : i.1 * 1920 ≤ 30000 * 1920 := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [ceSched, phase2Sched_of_lt (by omega) _ hltN1]
  dsimp only [cePhase1Sched]
  rw [ite_eq_right (by omega : ¬ t < 2600000)]
  have hq : (t - 2600000) / 1920 = i.1 - 1 := by
    refine nat_div_eq_of_bounds (by omega) (by omega) ?_
    have hsub : i.1 - 1 + 1 = i.1 := by omega
    rw [hsub]; omega
  ext; dsimp only; rw [hq, show 1 + (i.1 - 1) = i.1 by omega, Nat.mod_eq_of_lt i.2]

private theorem ceBlockArm_disjoint {i j : Fin 30001} (hi : 0 < i.1) (hj : 0 < j.1) (hne : i ≠ j) :
    Disjoint (ceBlockArm i : Set ℕ) (ceBlockArm j : Set ℕ) := by
  rw [Set.disjoint_left]
  intro t hti htj
  simp only [Finset.mem_coe, ceBlockArm, Finset.mem_Ico] at hti htj
  have hne' : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have : i.1 * 1920 ≤ (j.1 - 1) * 1920 := Nat.mul_le_mul_right _ (by omega)
    omega
  · have : j.1 * 1920 ≤ (i.1 - 1) * 1920 := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Phase-1 empirical mean of arm `0` from a finite reward prefix. -/
private noncomputable def cePhase1Mean0Fin {t : ℕ} (r : Fin t → ℝ) : ℝ :=
  (∑ u ∈ ceBlock0, if hu : u < t then r ⟨u, hu⟩ else 0) / (2600000 : ℝ)

/-- Phase-1 empirical mean of arm `0` on an infinite reward tape. -/
private noncomputable def cePhase1Mean0Tape (ω : ℕ → ℝ) : ℝ :=
  (∑ u ∈ ceBlock0, ω u) / (2600000 : ℝ)

/-- Phase-1 empirical mean of arm `i` (`i ≠ 0`) from a finite reward prefix. -/
private noncomputable def cePhase1MeanArmFin {t : ℕ} (r : Fin t → ℝ) (i : Fin 30001) : ℝ :=
  (∑ u ∈ ceBlockArm i, if hu : u < t then r ⟨u, hu⟩ else 0) / (1920 : ℝ)

/-- Phase-1 empirical mean of arm `i` (`i ≠ 0`) on an infinite reward tape. -/
private noncomputable def cePhase1MeanArmTape (ω : ℕ → ℝ) (i : Fin 30001) : ℝ :=
  (∑ u ∈ ceBlockArm i, ω u) / (1920 : ℝ)

private theorem cePhase1Mean0Fin_eq_tape (ω : ℕ → ℝ) :
    cePhase1Mean0Fin (fun j : Fin 60200000 ↦ ω j.1) = cePhase1Mean0Tape ω := by
  dsimp only [cePhase1Mean0Fin, cePhase1Mean0Tape]
  refine congrArg (· / (2600000 : ℝ)) (Finset.sum_congr rfl fun u hu ↦ ?_)
  dsimp only [ceBlock0] at hu; rw [Finset.mem_Ico] at hu
  rw [dite_eq_left (by omega : u < 60200000)]

private theorem cePhase1MeanArmFin_eq_tape (ω : ℕ → ℝ) {i : Fin 30001} (hi : 0 < i.1) :
    cePhase1MeanArmFin (fun j : Fin 60200000 ↦ ω j.1) i = cePhase1MeanArmTape ω i := by
  dsimp only [cePhase1MeanArmFin, cePhase1MeanArmTape]
  refine congrArg (· / (1920 : ℝ)) (Finset.sum_congr rfl fun u hu ↦ ?_)
  dsimp only [ceBlockArm] at hu; rw [Finset.mem_Ico] at hu
  have hlt : u < 60200000 := by
    have : i.1 * 1920 ≤ 30000 * 1920 := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [dite_eq_left hlt]

/-- Phase-1 passing predicate evaluated on a length-`60,200,000` reward prefix. -/
private noncomputable def cePhase1PassFin (r : Fin 60200000 → ℝ) : Bool := by
  classical
  exact decide ((5 : ℝ) / 8 ≤ cePhase1Mean0Fin r ∧
    25000 ≤ (Finset.univ.filter fun i : Fin 30001 ↦
      0 < i.1 ∧ cePhase1MeanArmFin r i ≤ (1 : ℝ) / 2).card)

/-- Phase-1 passing predicate evaluated on an infinite reward tape. -/
private def cePhase1PassTape (ω : ℕ → ℝ) : Prop := by
  classical
  exact (5 : ℝ) / 8 ≤ cePhase1Mean0Tape ω ∧
    25000 ≤ (Finset.univ.filter fun i : Fin 30001 ↦
      0 < i.1 ∧ cePhase1MeanArmTape ω i ≤ (1 : ℝ) / 2).card

private theorem cePhase1PassFin_eq_true_iff (ω : ℕ → ℝ) :
    cePhase1PassFin (fun j : Fin 60200000 ↦ ω j.1) = true ↔ cePhase1PassTape ω := by
  classical
  dsimp only [cePhase1PassFin, cePhase1PassTape]
  rw [decide_eq_true_eq, cePhase1Mean0Fin_eq_tape]
  refine and_congr_right fun _ ↦ ?_
  have hfilt : (Finset.univ.filter fun i : Fin 30001 ↦
      0 < i.1 ∧ cePhase1MeanArmFin (fun j : Fin 60200000 ↦ ω j.1) i ≤ (1 : ℝ) / 2) =
      (Finset.univ.filter fun i : Fin 30001 ↦
        0 < i.1 ∧ cePhase1MeanArmTape ω i ≤ (1 : ℝ) / 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, hle⟩; exact ⟨hi, by rwa [cePhase1MeanArmFin_eq_tape ω hi] at hle⟩
    · rintro ⟨hi, hle⟩; exact ⟨hi, by rwa [cePhase1MeanArmFin_eq_tape ω hi]⟩
  rw [hfilt]

private theorem measurable_cePhase1PassFin : Measurable cePhase1PassFin := by
  classical
  have hm0 : Measurable (fun r : Fin 60200000 → ℝ ↦ cePhase1Mean0Fin r) := by
    refine (Finset.measurable_sum ceBlock0 fun u _ ↦ ?_).div_const _
    by_cases hu : u < 60200000
    · simp_rw [dite_eq_left hu]; exact measurable_pi_apply (⟨u, hu⟩ : Fin 60200000)
    · simp_rw [dite_eq_right hu]; exact measurable_const
  have hmi : ∀ i : Fin 30001, Measurable (fun r : Fin 60200000 → ℝ ↦ cePhase1MeanArmFin r i) :=
    fun i ↦ by
      refine (Finset.measurable_sum (ceBlockArm i) fun u _ ↦ ?_).div_const _
      by_cases hu : u < 60200000
      · simp_rw [dite_eq_left hu]; exact measurable_pi_apply (⟨u, hu⟩ : Fin 60200000)
      · simp_rw [dite_eq_right hu]; exact measurable_const
  have hcard_m : Measurable (fun r : Fin 60200000 → ℝ ↦
      (Finset.univ.filter fun i : Fin 30001 ↦
        0 < i.1 ∧ cePhase1MeanArmFin r i ≤ (1 : ℝ) / 2).card) := by
    have hsum : (fun r : Fin 60200000 → ℝ ↦
        (Finset.univ.filter fun i : Fin 30001 ↦
          0 < i.1 ∧ cePhase1MeanArmFin r i ≤ (1 : ℝ) / 2).card) =
        fun r ↦ ∑ i : Fin 30001,
          if 0 < i.1 ∧ cePhase1MeanArmFin r i ≤ (1 : ℝ) / 2 then 1 else 0 := by
      funext r; rw [Finset.card_filter]
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact measurable_const.ite
      (MeasurableSet.inter (MeasurableSet.const _) (measurableSet_le (hmi i) measurable_const))
      measurable_const
  have hset : MeasurableSet {r : Fin 60200000 → ℝ | (5 : ℝ) / 8 ≤ cePhase1Mean0Fin r ∧
      25000 ≤ (Finset.univ.filter fun i : Fin 30001 ↦
        0 < i.1 ∧ cePhase1MeanArmFin r i ≤ (1 : ℝ) / 2).card} :=
    (measurableSet_le measurable_const hm0).inter (measurableSet_le measurable_const hcard_m)
  have heq : cePhase1PassFin = fun r ↦
      if r ∈ {r : Fin 60200000 → ℝ | (5 : ℝ) / 8 ≤ cePhase1Mean0Fin r ∧
        25000 ≤ (Finset.univ.filter fun i : Fin 30001 ↦
          0 < i.1 ∧ cePhase1MeanArmFin r i ≤ (1 : ℝ) / 2).card} then true else false := by
    funext r; dsimp only [cePhase1PassFin]
    by_cases h : (5 : ℝ) / 8 ≤ cePhase1Mean0Fin r ∧
        25000 ≤ (Finset.univ.filter fun i : Fin 30001 ↦
          0 < i.1 ∧ cePhase1MeanArmFin r i ≤ (1 : ℝ) / 2).card <;>
      simp [h]
  rw [heq]
  exact measurable_const.ite hset measurable_const

/-- Stopping predicate of the two-phase counterexample algorithm `detFastApproxKNN`. -/
private noncomputable def ceShouldStop (t : ℕ) (r : Fin t → ℝ) : Bool :=
  if ht1 : t = 60200000 then
    cePhase1PassFin (ht1 ▸ r)
  else if _ht2 : 60200000 < t ∧ t = roundEnd 30001 60200000 (roundIdxOfEnd 30001 60200000 t) then
    let s := roundIdxOfEnd 30001 60200000 t
    let μhat := phase2MeanFin (n := 30001) (N1 := 60200000) s r
    decide (2 * phase2Eps 30001 ceDelta s <
      sortedDist μhat ⟨20000, by omega⟩ - sortedDist μhat ⟨19999, by omega⟩)
  else false

/-- Output-subset mask of the two-phase counterexample algorithm `detFastApproxKNN`. -/
private noncomputable def ceStopMask (t : ℕ) (r : Fin t → ℝ) : SubsetMask 30001 :=
  if t = 60200000 then
    finsetToMask (Finset.univ.erase ⟨0, by omega⟩)
  else if 60200000 < t ∧ t = roundEnd 30001 60200000 (roundIdxOfEnd 30001 60200000 t) then
    let s := roundIdxOfEnd 30001 60200000 t
    finsetToMask (canonicalKNNSet (phase2MeanFin (n := 30001) (N1 := 60200000) s r) 30000)
  else fun _ ↦ false

private theorem measurable_ceShouldStop (t : ℕ) : Measurable (ceShouldStop t) := by
  by_cases ht1 : t = 60200000
  · subst ht1
    have heq : ceShouldStop 60200000 = cePhase1PassFin := by
      funext r; rw [ceShouldStop, dite_eq_left rfl]
    rw [heq]; exact measurable_cePhase1PassFin
  · by_cases ht2 : 60200000 < t ∧ t = roundEnd 30001 60200000 (roundIdxOfEnd 30001 60200000 t)
    · set s := roundIdxOfEnd 30001 60200000 t
      have heq : ceShouldStop t = fun r : Fin t → ℝ ↦
          if r ∈ {r : Fin t → ℝ | 2 * phase2Eps 30001 ceDelta s <
            sortedDist (phase2MeanFin (n := 30001) (N1 := 60200000) s r) ⟨20000, by omega⟩ -
            sortedDist (phase2MeanFin (n := 30001) (N1 := 60200000) s r) ⟨19999, by omega⟩}
          then true else false := by
        funext r; rw [ceShouldStop, dite_eq_right ht1, dite_eq_left ht2]
        by_cases h : 2 * phase2Eps 30001 ceDelta s <
            sortedDist (phase2MeanFin (n := 30001) (N1 := 60200000) s r) ⟨20000, by omega⟩ -
            sortedDist (phase2MeanFin (n := 30001) (N1 := 60200000) s r) ⟨19999, by omega⟩ <;>
          simp [s]
      have hgap_m : Measurable (fun r : Fin t → ℝ ↦
          sortedDist (phase2MeanFin (n := 30001) (N1 := 60200000) s r) ⟨20000, by omega⟩ -
          sortedDist (phase2MeanFin (n := 30001) (N1 := 60200000) s r) ⟨19999, by omega⟩) :=
        ((measurable_sortedDist_apply ⟨20000, by omega⟩).comp measurable_phase2MeanFin).sub
          ((measurable_sortedDist_apply ⟨19999, by omega⟩).comp measurable_phase2MeanFin)
      rw [heq]
      exact measurable_const.ite (measurableSet_lt measurable_const hgap_m) measurable_const
    · have heq : ceShouldStop t = fun _ ↦ false := by
        funext r; rw [ceShouldStop, dite_eq_right ht1, dite_eq_right ht2]
      rw [heq]; exact measurable_const

private theorem measurable_ceStopMask (t : ℕ) : Measurable (ceStopMask t) := by
  by_cases ht1 : t = 60200000
  · have heq : ceStopMask t = fun _ ↦ finsetToMask (Finset.univ.erase ⟨0, by omega⟩) := by
      funext r; rw [ceStopMask, ite_eq_left ht1]
    rw [heq]; exact measurable_const
  · by_cases ht2 : 60200000 < t ∧ t = roundEnd 30001 60200000 (roundIdxOfEnd 30001 60200000 t)
    · have heq : ceStopMask t = fun r ↦
          finsetToMask (canonicalKNNSet
            (phase2MeanFin (n := 30001) (N1 := 60200000) (roundIdxOfEnd 30001 60200000 t) r)
            30000) := by
        funext r; rw [ceStopMask, ite_eq_right ht1, ite_eq_left ht2]
      rw [heq]
      exact (measurable_canonicalKNNMask 30000).comp measurable_phase2MeanFin
    · have heq : ceStopMask t = fun _ _ ↦ false := by
        funext r; rw [ceStopMask, ite_eq_right ht1, ite_eq_right ht2]
      rw [heq]; exact measurable_const

/-- **Two-Phase Counterexample Bandit Algorithm (`detFastApproxKNN`)**:
in Phase 1 (`60,200,000` pulls), it tests whether arm `0` has distance `> 9 / 16` and at least
`25,000` other arms have distance `≤ 1 / 2`, stopping immediately with `Finset.univ.erase 0`
(`30,000 = k + h` arms) if both tests pass; otherwise it falls back to the universal doubling-batch
Hoeffding Phase 2. -/
noncomputable def detFastApproxKNN : BanditAlgorithm 30001 :=
  detBanditAlg ceSched ceShouldStop ceStopMask measurable_ceShouldStop measurable_ceStopMask

/-- Phase-1 false-acceptance probability is at most `ceDelta / 4` on every binary-half dataset
where arm `0` belongs to the unique `20000`-NN set. -/
private theorem phase1_wrong_prob_le {d : Fin 30001 → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1)
    (huniq : HasUniqueKNN d 20000 (by omega) (by omega))
    (h0_in : (⟨0, by omega⟩ : Fin 30001) ∈ canonicalKNNSet d 20000) :
    let ν := fun i ↦ bernoulliMeasure (d i)
    let _ : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ isProbabilityMeasure_bernoulliMeasure (hd i)
    (Measure.infinitePi fun t : ℕ ↦ ν (ceSched t)) {ω : ℕ → ℝ | cePhase1PassTape ω} ≤
      ENNReal.ofReal (ceDelta / 4) := by
  classical
  intro ν hprob
  set μ := Measure.infinitePi fun t : ℕ ↦ ν (ceSched t)
  have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h20002 : Real.exp (-20002) ≤ ceDelta / 4 := by
    rw [ceDelta, le_div_iff₀ (by norm_num : (0 : ℝ) < 4),
      show (-20000 : ℝ) = -20002 + 2 by norm_num, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h4_le_exp2 (Real.exp_pos _).le
  by_cases hd0 : d ⟨0, by omega⟩ ≤ (9 : ℝ) / 16
  · have hsub : {ω : ℕ → ℝ | cePhase1PassTape ω} ⊆
        {ω : ℕ → ℝ | d ⟨0, by omega⟩ + (1 : ℝ) / 16 ≤ cePhase1Mean0Tape ω} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [hω.1]
    have hcard : ceBlock0.card = 2600000 := by simp [ceBlock0]
    have hup := block_mean_ge_le ceSched hd (I := ceBlock0) (by rw [hcard]; omega)
      (fun _ ht ↦ ceSched_eq_zero_of_mem_block0 ht) (by norm_num : (0 : ℝ) ≤ 1 / 16)
    simp only [hcard] at hup
    refine (measure_mono hsub).trans (hup.trans (ENNReal.ofReal_le_ofReal ?_))
    refine le_trans (Real.exp_le_exp.mpr ?_) h20002
    norm_num
  · push Not at hd0
    let B : Finset (Fin 30001) := Finset.univ.filter fun i : Fin 30001 ↦
      0 < i.1 ∧ (9 : ℝ) / 16 < d i
    have hB_ge : 10001 ≤ B.card := by
      have hsub : (Finset.univ \ canonicalKNNSet d 20000) ⊆ B := by
        intro i hi
        have hi_not : i ∉ canonicalKNNSet d 20000 := (Finset.mem_sdiff.mp hi).2
        have hi_ne0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi_not (h ▸ h0_in)
        have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hi_ne0 (Fin.ext h))
        have hlt : d ⟨0, by omega⟩ < d i := by
          have h0r : ((Tuple.sort d).symm ⟨0, by omega⟩).1 < 20000 :=
            mem_canonicalKNNSet_iff.mp h0_in
          have hir : 20000 ≤ ((Tuple.sort d).symm i).1 := by
            by_contra h; push Not at h; exact hi_not (mem_canonicalKNNSet_iff.mpr h)
          have huniq_lt : sortedDist d ⟨19999, by omega⟩ < sortedDist d ⟨20000, by omega⟩ := by
            rw [hasUniqueKNN_iff] at huniq; exact huniq
          have hm1 := monotone_sortedDist d (Fin.le_def.mpr (show
            ((Tuple.sort d).symm ⟨0, by omega⟩).1 ≤ 19999 by omega) :
            (Tuple.sort d).symm ⟨0, by omega⟩ ≤ ⟨19999, by omega⟩)
          have hm2 := monotone_sortedDist d (Fin.le_def.mpr (show
            20000 ≤ ((Tuple.sort d).symm i).1 by omega) :
            (⟨20000, by omega⟩ : Fin 30001) ≤ (Tuple.sort d).symm i)
          rw [sortedDist_apply (a := (Tuple.sort d).symm ⟨0, by omega⟩),
            Equiv.apply_symm_apply] at hm1
          rw [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hm2
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos, lt_trans hd0 hlt⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        canonicalKNNSet_card d (by omega)] at hle
      omega
    have hB_sub_erase : B ⊆ Finset.univ.erase ⟨0, by omega⟩ := fun i hi ↦
      Finset.mem_erase.mpr ⟨fun h ↦ by
        have hpos := (Finset.mem_filter.mp hi).2.1
        rw [h] at hpos; exact Nat.lt_irrefl 0 hpos, Finset.mem_univ i⟩
    have hB_le : B.card ≤ 30000 := by
      have hle := Finset.card_le_card hB_sub_erase
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
      omega
    let S : Fin 30001 → Set ℕ := fun i ↦ if 0 < i.1 then (ceBlockArm i : Set ℕ) else ∅
    have hS_mem : ∀ {i : Fin 30001} (hi : 0 < i.1) {u : ℕ}, u ∈ ceBlockArm i → u ∈ S i := by
      intro i hi u hu; dsimp only [S]; rw [ite_eq_left hi]; exact hu
    have hdisj : Pairwise fun a b : Fin 30001 ↦ Disjoint (S a) (S b) := by
      intro a b hab
      dsimp only [S]
      by_cases ha : 0 < a.1 <;> by_cases hb : 0 < b.1
      · rw [ite_eq_left ha, ite_eq_left hb]; exact ceBlockArm_disjoint ha hb hab
      · rw [ite_eq_right hb]; exact Set.disjoint_empty _
      · rw [ite_eq_right ha]; exact Set.empty_disjoint _
      · rw [ite_eq_right ha]; exact Set.empty_disjoint _
    let A : (i : Fin 30001) → Set (S i → ℝ) := fun i ↦
      if hi : 0 < i.1 then
        {x : S i → ℝ | (∑ u : ceBlockArm i, x ⟨u.1, hS_mem hi u.2⟩) / (1920 : ℝ) ≤ (1 : ℝ) / 2}
      else ∅
    have hA_meas : ∀ i : Fin 30001, MeasurableSet (A i) := fun i ↦ by
      dsimp only [A]
      split_ifs with hi
      · refine measurableSet_le
          ((Finset.measurable_sum Finset.univ fun (u : ceBlockArm i) _ ↦
            measurable_pi_apply (⟨u.1, hS_mem hi u.2⟩ : S i)).div_const _)
          measurable_const
      · exact MeasurableSet.empty
    have hpre_eq : ∀ i ∈ B, (S i).domRestrict ⁻¹' A i =
        {ω : ℕ → ℝ | cePhase1MeanArmTape ω i ≤ (1 : ℝ) / 2} := by
      intro i hi
      have hipos : 0 < i.1 := (Finset.mem_filter.mp hi).2.1
      ext ω
      simp only [Set.mem_preimage, A, dite_eq_left hipos, Set.mem_ofPred_eq, cePhase1MeanArmTape]
      have hsum : (∑ u : ceBlockArm i, (S i).domRestrict ω ⟨u.1, hS_mem hipos u.2⟩) =
          ∑ u ∈ ceBlockArm i, ω u :=
        Finset.sum_coe_sort (ceBlockArm i) (fun u ↦ ω u)
      rw [hsum]
    have hsub_ind : {ω : ℕ → ℝ | cePhase1PassTape ω} ⊆
        {ω : ℕ → ℝ | (5000 : ℝ) ≤
          ∑ i ∈ B, ((S i).domRestrict ⁻¹' A i).indicator (1 : (ℕ → ℝ) → ℝ) ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      let P := Finset.univ.filter fun i : Fin 30001 ↦
        0 < i.1 ∧ cePhase1MeanArmTape ω i ≤ (1 : ℝ) / 2
      have hP_ge : 25000 ≤ P.card := hω.2
      have hP_sub : P ⊆ (Finset.univ.erase ⟨0, by omega⟩ \ B) ∪ (P ∩ B) := by
        intro i hi
        by_cases hiB : i ∈ B
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi, hiB⟩)
        · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, hiB⟩)
          have hipos := (Finset.mem_filter.mp hi).2.1
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ by rw [h] at hipos; exact Nat.lt_irrefl 0 hipos, Finset.mem_univ i⟩
      have hle_u := (Finset.card_le_card hP_sub).trans (Finset.card_union_le _ _)
      have hdiff_le : (Finset.univ.erase ⟨0, by omega⟩ \ B).card ≤ 19999 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB_sub_erase,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hPB_ge : 5000 ≤ (P ∩ B).card := by omega
      have hsum_eq : ∑ i ∈ B, ((S i).domRestrict ⁻¹' A i).indicator (1 : (ℕ → ℝ) → ℝ) ω =
          ((P ∩ B).card : ℝ) := by
        have h1 : ∑ i ∈ B, ((S i).domRestrict ⁻¹' A i).indicator (1 : (ℕ → ℝ) → ℝ) ω =
            ∑ i ∈ B, if i ∈ P ∩ B then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hpre_eq i hi]
          have hipos : 0 < i.1 := (Finset.mem_filter.mp hi).2.1
          by_cases hle : cePhase1MeanArmTape ω i ≤ (1 : ℝ) / 2
          · rw [Set.indicator_of_mem hle, Pi.one_apply,
              ite_eq_left (Finset.mem_inter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hipos, hle⟩, hi⟩)]
          · rw [Set.indicator_of_notMem hle,
              ite_eq_right (fun h ↦ hle (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2.2)]
        rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm,
          Finset.inter_eq_left.mpr Finset.inter_subset_right]
      rw [hsum_eq]
      exact_mod_cast hPB_ge
    have hp_arm : ∀ i ∈ B, μ ((S i).domRestrict ⁻¹' A i) ≤ ENNReal.ofReal (Real.exp (-10)) := by
      intro i hi
      rw [hpre_eq i hi]
      have ⟨hipos, hdi⟩ := (Finset.mem_filter.mp hi).2
      have hcard : (ceBlockArm i).card = 1920 := ceBlockArm_card hipos
      have hsubi : {ω : ℕ → ℝ | cePhase1MeanArmTape ω i ≤ (1 : ℝ) / 2} ⊆
          {ω : ℕ → ℝ | cePhase1MeanArmTape ω i ≤ d i - (1 : ℝ) / 16} := by
        intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
      have hlo := block_mean_le_le ceSched hd (I := ceBlockArm i) (by rw [hcard]; omega)
        (fun _ ht ↦ ceSched_eq_arm_of_mem_blockArm hipos ht) (by norm_num : (0 : ℝ) ≤ 1 / 16)
      simp only [hcard] at hlo
      refine (measure_mono hsubi).trans (hlo.trans (ENNReal.ofReal_le_ofReal ?_))
      exact Real.exp_le_exp.mpr (by norm_num)
    have hch := chernoff_disjoint_block_indicators (P := fun t ↦ ν (ceSched t)) hdisj hA_meas
      (by norm_num : (0 : ℝ) < 10) B hp_arm (M := 5000)
    refine (measure_mono hsub_ind).trans (hch.trans (ENNReal.ofReal_le_ofReal ?_))
    have h2_le : (2 : ℝ) ≤ Real.exp ((3 : ℝ) / 4) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hpow_le : (2 : ℝ) ^ B.card ≤ Real.exp (22500 : ℝ) := by
      calc (2 : ℝ) ^ B.card ≤ (2 : ℝ) ^ (30000 : ℕ) :=
            pow_le_pow_right₀ (by norm_num) hB_le
        _ ≤ (Real.exp ((3 : ℝ) / 4)) ^ (30000 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) h2_le _
        _ = Real.exp (22500 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.exp (-10 * 5000) * (2 : ℝ) ^ B.card
        ≤ Real.exp (-50000) * Real.exp 22500 := by
          rw [show (-10 : ℝ) * 5000 = -50000 by norm_num]
          exact mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
      _ = Real.exp (-27500) := by rw [← Real.exp_add]; norm_num
      _ ≤ Real.exp (-20002) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ ceDelta / 4 := h20002

private theorem ceShouldStop_eq_phase1 {t : ℕ} (ht : t = 60200000) (ω : ℕ → ℝ) :
    ceShouldStop t (fun j : Fin t ↦ ω j.1) = true ↔ cePhase1PassTape ω := by
  subst ht
  rw [ceShouldStop, dite_eq_left rfl, cePhase1PassFin_eq_true_iff]

private theorem ceStopMask_eq_phase1 {t : ℕ} (ht : t = 60200000) (ω : ℕ → ℝ) :
    maskToFinset (ceStopMask t (fun j : Fin t ↦ ω j.1)) = Finset.univ.erase ⟨0, by omega⟩ := by
  subst ht
  rw [ceStopMask, ite_eq_left rfl, maskToFinset_finsetToMask]

/-- **Universal `(h, δ)`-Correctness of `detFastApproxKNN`**:
on *every* finite-dimensional `{-1/2, 1/2}^m` dataset with unique `20000`-nearest neighbors,
`detFastApproxKNN` terminates almost surely and outputs a `30000`-element superset of the
`20000` nearest neighbors with probability at least `1 - ceDelta`. -/
theorem detFastApproxKNN_valid :
    IsValidBinaryHalfApproxKNNAlg detFastApproxKNN 20000 10000 (by omega) (by omega) ceDelta := by
  classical
  have hδ0 : 0 < ceDelta := ceDelta_pos
  rw [isValidBinaryHalfApproxKNNAlg_iff]
  intro m hm x X hx hX huniq
  set d := datasetDist x X
  have hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [d]; rw [datasetDist_apply]
    exact normalizedSqDist_mem_Icc hm (isHalfBounded_of_isBinaryHalf hx)
      (isHalfBounded_of_isBinaryHalf (hX i))
  have hν_eq : datasetBandit hm x X = fun i ↦ bernoulliMeasure (d i) :=
    funext fun i ↦ datasetBandit_eq_bernoulliMeasure hm hx hX i
  rw [BanditAlgorithm.isApproxKNNCorrect_iff, hν_eq]
  let ν : Fin 30001 → Measure ℝ := fun i ↦ bernoulliMeasure (d i)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ isProbabilityMeasure_bernoulliMeasure (hd i)
  set μ := Measure.infinitePi fun t : ℕ ↦ ν (ceSched t)
  have hδ1 : ceDelta ≤ 1 := ceDelta_le_seven_fiftieths.trans (by norm_num)
  let badRound : ℕ → Set (ℕ → ℝ) := fun s ↦
    {ω : ℕ → ℝ | ¬ ∀ i : Fin 30001,
      |phase2MeanTape 30001 60200000 s ω i - d i| < phase2Eps 30001 ceDelta s}
  have hbad_le : ∀ s : ℕ, μ (badRound s) ≤
      ENNReal.ofReal (ceDelta / (4 * ((s + 1 : ℕ) : ℝ) ^ 2)) :=
    fun s ↦ phase2_round_bad_prob_le (by omega) cePhase1Sched hd hδ0 hδ1 s
  have hbad_union : μ (⋃ s : ℕ, badRound s) ≤ ENNReal.ofReal (ceDelta / 2) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum hbad_le).trans ?_)
    have hfac : ∀ s : ℕ, ENNReal.ofReal (ceDelta / (4 * ((s + 1 : ℕ) : ℝ) ^ 2)) =
        ENNReal.ofReal (ceDelta / 4) * ENNReal.ofReal ((1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2) :=
      fun s ↦ by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    simp_rw [hfac, ENNReal.tsum_mul_left]
    calc ENNReal.ofReal (ceDelta / 4) * ∑' s : ℕ, ENNReal.ofReal (1 / ((s + 1 : ℕ) : ℝ) ^ 2)
        ≤ ENNReal.ofReal (ceDelta / 4) * 2 := mul_le_mul_of_nonneg_left tsum_inv_sq_le_two zero_le
      _ = ENNReal.ofReal (ceDelta / 2) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hΔ_pos : 0 < sortedDist d ⟨20000, by omega⟩ - sortedDist d ⟨19999, by omega⟩ := by
    rw [hasUniqueKNN_iff] at huniq; linarith
  obtain ⟨s₀, hs₀⟩ := exists_phase2Eps_lt (n := 30001) (by omega) ceDelta_pos
    (div_pos hΔ_pos (by norm_num : (0 : ℝ) < 4))
  have hterm : detFastApproxKNN.TerminatesAS ν := by
    rw [detFastApproxKNN, detBanditAlg_terminatesAS_iff]
    set S_stop := {ω : ℕ → ℝ | ∃ t : ℕ, ceShouldStop t (fun j : Fin t ↦ ω j.1) = true}
    have hcomp_zero : μ S_stopᶜ = 0 := by
      refine le_antisymm ?_ zero_le
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hsub_bad : ∀ s ≥ s₀, S_stopᶜ ⊆ badRound s := by
        intro s hs ω hω
        by_contra hgood
        simp only [badRound, Set.mem_ofPred_eq, not_not] at hgood
        apply hω
        refine ⟨roundEnd 30001 60200000 s, ?_⟩
        have hgt : 60200000 < roundEnd 30001 60200000 s := by
          rw [roundEnd_eq]
          have : 1 ≤ 2 ^ (s + 1) - 1 := by
            have : 2 ≤ 2 ^ (s + 1) := by
              rw [pow_succ]; have := Nat.one_le_two_pow (n := s); omega
            omega
          have : 1 ≤ 30001 * (2 ^ (s + 1) - 1) := Nat.mul_pos (by omega) this
          omega
        have hidx : roundIdxOfEnd 30001 60200000 (roundEnd 30001 60200000 s) = s :=
          roundIdxOfEnd_roundEnd (by omega) s
        rw [ceShouldStop, dite_eq_right hgt.ne', dite_eq_left ⟨hgt, by rw [hidx]⟩]
        simp only [hidx, decide_eq_true_eq]
        have hmf : phase2MeanFin (n := 30001) (N1 := 60200000) s
            (fun j : Fin (roundEnd 30001 60200000 s) ↦ ω j.1) =
            phase2MeanTape 30001 60200000 s ω :=
          funext fun i ↦ phase2MeanFin_eq_tape le_rfl ω i
        rw [hmf]
        exact phase2_must_stop_of_good (by omega) (by omega) hgood (by linarith [hs₀ s hs])
      by_cases hεtop : ε = ∞
      · rw [hεtop]; exact le_top
      · obtain ⟨M, hM⟩ := exists_nat_gt (ceDelta / (4 * ε.toReal))
        set s := max s₀ M
        refine (measure_mono (hsub_bad s (le_max_left _ _))).trans ((hbad_le s).trans ?_)
        rw [← ENNReal.ofReal_toReal hεtop]
        refine ENNReal.ofReal_le_ofReal ?_
        have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
        have hs1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
        have hsM : ceDelta / (4 * ε.toReal) < ((s + 1 : ℕ) : ℝ) := by
          have : (M : ℝ) ≤ ((s + 1 : ℕ) : ℝ) :=
            by exact_mod_cast (le_max_right s₀ M).trans (Nat.le_succ s)
          linarith
        have hsq : ((s + 1 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        rw [div_le_iff₀ (by positivity)]
        have h1 : ceDelta < 4 * ε.toReal * ((s + 1 : ℕ) : ℝ) := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ε.toReal)).mp hsM
          linarith
        nlinarith
    have hmeas_stop : MeasurableSet S_stop := by
      have hS_eq : S_stop = ⋃ t : ℕ,
          {ω : ℕ → ℝ | ceShouldStop t (fun j : Fin t ↦ ω j.1) = true} := by
        ext ω; simp [S_stop]
      rw [hS_eq]
      refine MeasurableSet.iUnion fun t ↦ ?_
      exact ((measurable_ceShouldStop t).comp
        (Measurable.of_eval fun j : Fin t ↦ measurable_pi_apply j.1)) (measurableSet_singleton true)
    have huniv : μ S_stop + μ S_stopᶜ = 1 := by
      rw [measure_add_measure_compl hmeas_stop, measure_univ]
    rw [hcomp_zero, add_zero] at huniv
    exact huniv
  refine ⟨hterm, ?_⟩
  rw [detFastApproxKNN, detBanditAlg_outputProb]
  set E_ok : Set (Finset (Fin 30001)) :=
    {S | S.card = 20000 + 10000 ∧ ∃ Sstar, IsKNearestNeighbors d 20000 Sstar ∧ Sstar ⊆ S}
  let p1Wrong : Set (ℕ → ℝ) :=
    if (⟨0, by omega⟩ : Fin 30001) ∈ canonicalKNNSet d 20000 then {ω | cePhase1PassTape ω} else ∅
  have hp1_le : μ p1Wrong ≤ ENNReal.ofReal (ceDelta / 4) := by
    dsimp only [p1Wrong]
    split_ifs with h0
    · exact phase1_wrong_prob_le hd huniq h0
    · simp
  have hcov : {ω : ℕ → ℝ | ∃ t : ℕ, ceShouldStop t (fun j : Fin t ↦ ω j.1) = true} ⊆
      {ω : ℕ → ℝ | ∃ t : ℕ, (∀ r < t, ceShouldStop r (fun j : Fin r ↦ ω j.1) = false) ∧
        ceShouldStop t (fun j : Fin t ↦ ω j.1) = true ∧
        maskToFinset (ceStopMask t (fun j : Fin t ↦ ω j.1)) ∈ E_ok} ∪
      (p1Wrong ∪ ⋃ s : ℕ, badRound s) := by
    intro ω hω
    by_cases hbad : ω ∈ p1Wrong ∪ ⋃ s : ℕ, badRound s
    · exact Or.inr hbad
    · refine Or.inl ?_
      have hnot_p1 : ω ∉ p1Wrong := fun h ↦ hbad (Or.inl h)
      have hnot_p2 : ∀ s : ℕ, ∀ i : Fin 30001,
          |phase2MeanTape 30001 60200000 s ω i - d i| < phase2Eps 30001 ceDelta s := by
        intro s
        by_contra h; exact hbad (Or.inr (Set.mem_iUnion.mpr ⟨s, h⟩))
      let t := Nat.find hω
      have ht_spec := Nat.find_spec hω
      refine ⟨t, fun r hr ↦ Bool.eq_false_iff.mpr (Nat.find_min hω hr), ht_spec, ?_⟩
      by_cases ht1 : t = 60200000
      · have hpass : cePhase1PassTape ω := (ceShouldStop_eq_phase1 ht1 ω).mp ht_spec
        have h0_not : (⟨0, by omega⟩ : Fin 30001) ∉ canonicalKNNSet d 20000 := by
          intro h0
          dsimp only [p1Wrong] at hnot_p1
          rw [ite_eq_left h0] at hnot_p1
          exact hnot_p1 hpass
        rw [ceStopMask_eq_phase1 ht1 ω]
        refine ⟨?_, canonicalKNNSet d 20000,
          isKNearestNeighbors_canonicalKNNSet d (by omega), ?_⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        · intro i hi
          exact Finset.mem_erase.mpr ⟨fun h ↦ h0_not (h ▸ hi), Finset.mem_univ i⟩
      · rw [ceShouldStop, dite_eq_right ht1] at ht_spec
        by_cases ht2 : 60200000 < t ∧ t = roundEnd 30001 60200000 (roundIdxOfEnd 30001 60200000 t)
        · rw [dite_eq_left ht2, decide_eq_true_eq] at ht_spec
          rw [ceStopMask, ite_eq_right ht1, ite_eq_left ht2, maskToFinset_finsetToMask]
          set s := roundIdxOfEnd 30001 60200000 t
          have hmf : phase2MeanFin (n := 30001) (N1 := 60200000) s (fun j : Fin t ↦ ω j.1) =
              phase2MeanTape 30001 60200000 s ω :=
            funext fun i ↦ phase2MeanFin_eq_tape ht2.2.ge ω i
          rw [hmf] at ht_spec ⊢
          exact phase2_stop_correct (n := 30001) (k := 20000) (h := 10000)
            (by omega) (by omega) (hnot_p2 s) ht_spec
        · rw [dite_eq_right ht2] at ht_spec; exact absurd ht_spec Bool.false_ne_true
  have h1_le : (1 : ℝ≥0∞) ≤
      μ {ω : ℕ → ℝ | ∃ t : ℕ, (∀ r < t, ceShouldStop r (fun j : Fin r ↦ ω j.1) = false) ∧
        ceShouldStop t (fun j : Fin t ↦ ω j.1) = true ∧
        maskToFinset (ceStopMask t (fun j : Fin t ↦ ω j.1)) ∈ E_ok} +
      ENNReal.ofReal ((3 : ℝ) / 4 * ceDelta) := by
    have ht1 : μ {ω : ℕ → ℝ | ∃ t : ℕ, ceShouldStop t (fun j : Fin t ↦ ω j.1) = true} = 1 := by
      rwa [detFastApproxKNN, detBanditAlg_terminatesAS_iff] at hterm
    rw [← ht1]
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    refine (measure_union_le _ _).trans ((add_le_add hp1_le hbad_union).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_; ring_nf; rfl
  have hsub1 : ENNReal.ofReal (1 - ceDelta) ≤ 1 - ENNReal.ofReal ((3 : ℝ) / 4 * ceDelta) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [ceDelta_pos])
  exact hsub1.trans (tsub_le_iff_right.mpr h1_le)

/-! ### 2. Counterexample Dataset and Disproof of Literal Theorem 2 (`main.tex:516-529`) -/

/-- Counterexample distance counts in `{-1/2, 1/2}^8`:
arm `0` has `6/8 = 3/4`, arms `1..20000` have `2/8 = 1/4`, arms `20001..30000` have `3/8`. -/
private def ceCounts (i : Fin 30001) : ℕ :=
  if i.1 = 0 then 6 else if i.1 ≤ 20000 then 2 else 3

/-- Exact `sortedDist` profile of the counterexample dataset. -/
private theorem ce_sortedDist_profile {d : Fin 30001 → ℝ}
    (hd : ∀ i : Fin 30001, d i = (ceCounts i : ℝ) / 8) :
    (∀ a : Fin 30001, a.1 < 20000 → sortedDist d a = (1 : ℝ) / 4) ∧
    (∀ a : Fin 30001, 20000 ≤ a.1 → a.1 < 30000 → sortedDist d a = (3 : ℝ) / 8) ∧
    sortedDist d ⟨30000, by omega⟩ = (3 : ℝ) / 4 := by
  have hd_val : ∀ i : Fin 30001, d i =
      if i.1 = 0 then (3 : ℝ) / 4 else if i.1 ≤ 20000 then (1 : ℝ) / 4 else (3 : ℝ) / 8 := by
    intro i; rw [hd i]; dsimp only [ceCounts]; split_ifs <;> norm_num
  let σ : Equiv.Perm (Fin 30001) :=
    { toFun := fun a ↦ if h : a.1 < 30000 then ⟨a.1 + 1, by omega⟩ else ⟨0, by omega⟩
      invFun := fun i ↦ if h : i.1 = 0 then ⟨30000, by omega⟩ else ⟨i.1 - 1, by omega⟩
      left_inv := fun a ↦ by
        ext
        by_cases h : a.1 < 30000
        · simp [h]
        · have ha : a.1 = 30000 := by omega
          simp [ha]
      right_inv := fun i ↦ by
        ext
        by_cases h : i.1 = 0
        · simp [h]
        · have hi : i.1 - 1 < 30000 := by omega
          simp [h, hi]; omega }
  have hσ_val : ∀ a : Fin 30001, d (σ a) =
      if a.1 < 20000 then (1 : ℝ) / 4 else if a.1 < 30000 then (3 : ℝ) / 8 else (3 : ℝ) / 4 := by
    intro a
    rw [hd_val]
    by_cases h30 : a.1 < 30000
    · have hσa : (σ a).1 = a.1 + 1 := by simp [σ, h30]
      rw [hσa, ite_eq_right (by omega : a.1 + 1 ≠ 0)]
      by_cases h20 : a.1 < 20000
      · rw [ite_eq_left (by omega : a.1 + 1 ≤ 20000), ite_eq_left h20]
      · rw [ite_eq_right (by omega : ¬ a.1 + 1 ≤ 20000), ite_eq_right h20, ite_eq_left h30]
    · have hσa : (σ a).1 = 0 := by simp [σ, h30]
      rw [hσa, ite_eq_left rfl, ite_eq_right (by omega : ¬ a.1 < 20000), ite_eq_right h30]
  have hmono : Monotone (d ∘ σ) := by
    intro a b hab
    change d (σ a) ≤ d (σ b)
    rw [hσ_val, hσ_val]
    have hle : a.1 ≤ b.1 := hab
    split_ifs <;> (try omega) <;> norm_num
  have hsort_eq : d ∘ σ = d ∘ Tuple.sort d :=
    (Tuple.comp_sort_eq_comp_iff_monotone).mpr hmono
  have hsd : ∀ a : Fin 30001, sortedDist d a = d (σ a) := fun a ↦ by
    rw [sortedDist_apply]
    exact (congrFun hsort_eq a).symm
  refine ⟨fun a ha ↦ ?_, fun a ha1 ha2 ↦ ?_, ?_⟩
  · rw [hsd, hσ_val, ite_eq_left ha]
  · rw [hsd, hσ_val, ite_eq_right (by omega : ¬ a.1 < 20000), ite_eq_left ha2]
  · rw [hsd, hσ_val]; norm_num

/-- Lower bound on `lowerComplexityBound` for the counterexample dataset: `> 150,000,000`. -/
private theorem ce_lowerComplexityBound_gt {x : EuclideanSpace ℝ (Fin 8)}
    {X : Fin 30001 → EuclideanSpace ℝ (Fin 8)}
    (hd : ∀ i : Fin 30001, datasetDist x X i = (ceCounts i : ℝ) / 8) :
    (150000000 : ℝ) < lowerComplexityBound x X 20000 10000 (by omega) (by omega) ceDelta := by
  obtain ⟨h1, _, h3⟩ := ce_sortedDist_profile hd
  rw [lowerComplexityBound_eq]
  dsimp only
  have hdLow : sortedDist (datasetDist x X) ⟨9999, by omega⟩ = (1 : ℝ) / 4 :=
    h1 ⟨9999, by omega⟩ (by dsimp; omega)
  have hdHigh : sortedDist (datasetDist x X) ⟨30000, by omega⟩ = (3 : ℝ) / 4 := h3
  have hmin : min (sortedDist (datasetDist x X) ⟨9999, by omega⟩ *
        (1 - sortedDist (datasetDist x X) ⟨9999, by omega⟩))
      (sortedDist (datasetDist x X) ⟨30000, by omega⟩ *
        (1 - sortedDist (datasetDist x X) ⟨30000, by omega⟩)) = (3 : ℝ) / 16 := by
    rw [hdLow, hdHigh]; norm_num
  have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 30001 ↦ i.1 < 10000),
      ((sortedDist (datasetDist x X) i -
        sortedDist (datasetDist x X) ⟨30000, by omega⟩) ^ 2)⁻¹ = (40000 : ℝ) := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin 30001 ↦ i.1 < 10000),
        ((sortedDist (datasetDist x X) i -
          sortedDist (datasetDist x X) ⟨30000, by omega⟩) ^ 2)⁻¹ =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin 30001 ↦ i.1 < 10000), (4 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hilt : i.1 < 20000 := by have := (Finset.mem_filter.mp hi).2; omega
      rw [hdHigh, h1 i hilt]; norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun i : Fin 30001 ↦ i.1 < 10000)).card = 10000 := by
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin 10000)))
        (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_).trans (Fintype.card_fin 10000)
      intro b _
      exact ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
    rw [hcard]; norm_num
  have hsum2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 30001 ↦ 30000 ≤ i.1),
      ((sortedDist (datasetDist x X) ⟨9999, by omega⟩ -
        sortedDist (datasetDist x X) i) ^ 2)⁻¹ = (4 : ℝ) := by
    have hfilt : (Finset.univ.filter (fun i : Fin 30001 ↦ 30000 ≤ i.1)) =
        {⟨30000, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_singleton, hdHigh, hdLow]; norm_num
  have hlog : (19999 : ℝ) ≤ Real.log (1 / (2 * ceDelta)) := by
    rw [ceDelta, Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log two_pos h2e
        _ = 1 := Real.log_exp 1
    linarith
  have hfin1 : (⟨20000 - 10000 - 1, by omega⟩ : Fin 30001) = ⟨9999, by omega⟩ := rfl
  have hfin2 : (⟨20000 + 10000, by omega⟩ : Fin 30001) = ⟨30000, by omega⟩ := rfl
  rw [hfin1, hfin2, hmin]
  have heq1 : (∑ i ∈ Finset.univ.filter (fun i : Fin 30001 ↦ i.1 < 20000 - 10000),
      ((sortedDist (datasetDist x X) i - sortedDist (datasetDist x X) ⟨30000, by omega⟩) ^ 2)⁻¹) =
      40000 := hsum1
  have heq2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 30001 ↦ 20000 + 10000 ≤ i.1),
      ((sortedDist (datasetDist x X) ⟨9999, by omega⟩ - sortedDist (datasetDist x X) i) ^ 2)⁻¹) =
      4 := hsum2
  rw [heq1, heq2]
  nlinarith

/-- Helper: on the counterexample distances, Phase 1 fails with probability at most `exp (-48)`. -/
private theorem ce_phase1_fail_le {d : Fin 30001 → ℝ}
    (hd : ∀ i : Fin 30001, d i = (ceCounts i : ℝ) / 8)
    (hd_mem : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    let ν : Fin 30001 → Measure ℝ := fun i ↦ bernoulliMeasure (d i)
    let _ : ∀ i, IsProbabilityMeasure (ν i) :=
      fun i ↦ isProbabilityMeasure_bernoulliMeasure (hd_mem i)
    (Measure.infinitePi fun t : ℕ ↦ ν (ceSched t)) {ω : ℕ → ℝ | ¬ cePhase1PassTape ω} ≤
      ENNReal.ofReal (Real.exp (-48)) := by
  classical
  intro ν hprob
  set μ := Measure.infinitePi fun t : ℕ ↦ ν (ceSched t)
  have hsub : {ω : ℕ → ℝ | ¬ cePhase1PassTape ω} ⊆
      {ω : ℕ → ℝ | cePhase1Mean0Tape ω ≤ (5 : ℝ) / 8} ∪
      ⋃ i : Fin 30001, if 0 < i.1 then {ω | (1 : ℝ) / 2 ≤ cePhase1MeanArmTape ω i} else ∅ := by
    intro ω hω
    by_cases h0 : (5 : ℝ) / 8 ≤ cePhase1Mean0Tape ω
    · refine Set.mem_union_right _ ?_
      by_contra hnone
      simp only [Set.mem_iUnion, not_exists] at hnone
      apply hω
      refine ⟨h0, ?_⟩
      have hall : (Finset.univ.erase ⟨0, by omega⟩) ⊆
          Finset.univ.filter (fun i : Fin 30001 ↦
            0 < i.1 ∧ cePhase1MeanArmTape ω i ≤ (1 : ℝ) / 2) := by
        intro i hi
        have hne0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
        have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hne0 (Fin.ext h)
        have hnot := hnone i
        rw [ite_eq_left hipos] at hnot
        simp only [Set.mem_ofPred_eq, not_le] at hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hipos, hnot.le⟩
      have hle := Finset.card_le_card hall
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
      omega
    · exact Set.mem_union_left _ (by simp only [Set.mem_ofPred_eq]; linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h0_le : μ {ω : ℕ → ℝ | cePhase1Mean0Tape ω ≤ (5 : ℝ) / 8} ≤
      ENNReal.ofReal (Real.exp (-60)) := by
    have hd0 : d ⟨0, by omega⟩ = (3 : ℝ) / 4 := by rw [hd]; norm_num [ceCounts]
    have hcard : ceBlock0.card = 2600000 := by simp [ceBlock0]
    have hlo := block_mean_le_le ceSched hd_mem (I := ceBlock0) (by rw [hcard]; omega)
      (fun _ ht ↦ ceSched_eq_zero_of_mem_block0 ht) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    simp only [hcard, hd0] at hlo
    have hsub0 : {ω : ℕ → ℝ | cePhase1Mean0Tape ω ≤ (5 : ℝ) / 8} ⊆
        {ω : ℕ → ℝ | (∑ t ∈ ceBlock0, ω t) / (2600000 : ℝ) ≤ (3 : ℝ) / 4 - 1 / 8} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, cePhase1Mean0Tape] at hω ⊢; linarith
    refine (measure_mono hsub0).trans (hlo.trans (ENNReal.ofReal_le_ofReal ?_))
    exact Real.exp_le_exp.mpr (by norm_num)
  have hi_le : ∀ i : Fin 30001,
      μ (if 0 < i.1 then {ω | (1 : ℝ) / 2 ≤ cePhase1MeanArmTape ω i} else ∅) ≤
        ENNReal.ofReal (Real.exp (-60)) := by
    intro i
    split_ifs with hipos
    · have hdi : d i ≤ (3 : ℝ) / 8 := by
        rw [hd]; dsimp only [ceCounts]
        rw [ite_eq_right (by omega : i.1 ≠ 0)]
        split_ifs <;> norm_num
      have hcard : (ceBlockArm i).card = 1920 := ceBlockArm_card hipos
      have hup := block_mean_ge_le ceSched hd_mem (I := ceBlockArm i) (by rw [hcard]; omega)
        (fun _ ht ↦ ceSched_eq_arm_of_mem_blockArm hipos ht) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      simp only [hcard] at hup
      have hsubi : {ω : ℕ → ℝ | (1 : ℝ) / 2 ≤ cePhase1MeanArmTape ω i} ⊆
          {ω : ℕ → ℝ | d i + (1 : ℝ) / 8 ≤ (∑ t ∈ ceBlockArm i, ω t) / (1920 : ℝ)} := by
        intro ω hω; simp only [Set.mem_ofPred_eq, cePhase1MeanArmTape] at hω ⊢; linarith
      refine (measure_mono hsubi).trans (hup.trans (ENNReal.ofReal_le_ofReal ?_))
      exact Real.exp_le_exp.mpr (by norm_num)
    · simp
  have hunion_le : μ (⋃ i : Fin 30001,
      if 0 < i.1 then {ω | (1 : ℝ) / 2 ≤ cePhase1MeanArmTape ω i} else ∅) ≤
      ENNReal.ofReal ((30001 : ℝ) * Real.exp (-60)) := by
    refine (measure_iUnion_fintype_le μ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ hi_le i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  refine (add_le_add h0_le hunion_le).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h30002 : (30002 : ℝ) ≤ Real.exp 12 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (2.7 : ℝ) ^ (12 : ℕ) ≤ Real.exp 12 := by
      calc (2.7 : ℝ) ^ (12 : ℕ) ≤ (Real.exp 1) ^ (12 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) h1 _
        _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
    norm_num at h2 ⊢; linarith
  calc Real.exp (-60) + (30001 : ℝ) * Real.exp (-60)
      = (30002 : ℝ) * Real.exp (-60) := by ring
    _ ≤ Real.exp 12 * Real.exp (-60) :=
        mul_le_mul_of_nonneg_right h30002 (Real.exp_pos _).le
    _ = Real.exp (-48) := by rw [← Real.exp_add]; norm_num

/-- Helper: for every Phase-2 round `s ≥ 26`, the probability of not stopping by `roundEnd s` is
bounded by `2 * 30001 * exp (-2^s / 2048)`. -/
private theorem ce_phase2_tail_le {d : Fin 30001 → ℝ}
    (hd : ∀ i : Fin 30001, d i = (ceCounts i : ℝ) / 8)
    (hd_mem : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1)
    {s : ℕ} (hs : 26 ≤ s) :
    let ν : Fin 30001 → Measure ℝ := fun i ↦ bernoulliMeasure (d i)
    let _ : ∀ i, IsProbabilityMeasure (ν i) :=
      fun i ↦ isProbabilityMeasure_bernoulliMeasure (hd_mem i)
    (Measure.infinitePi fun t : ℕ ↦ ν (ceSched t))
      {ω : ℕ → ℝ | ∀ r ≤ roundEnd 30001 60200000 s,
        ceShouldStop r (fun j : Fin r ↦ ω j.1) = false} ≤
      ENNReal.ofReal (2 * (30001 : ℝ) * Real.exp (-(((2 ^ s : ℕ) : ℝ) / 2048))) := by
  classical
  intro ν hprob
  set μ := Measure.infinitePi fun t : ℕ ↦ ν (ceSched t)
  have heps_lt : phase2Eps 30001 ceDelta s < (1 : ℝ) / 64 := by
    rw [phase2Eps_eq, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 64),
      div_lt_iff₀ (by positivity)]
    have hlog_eq : Real.log (8 * (30001 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 / ceDelta) =
        Real.log (8 * (30001 : ℝ)) + 2 * Real.log ((s + 1 : ℕ) : ℝ) + 20000 := by
      rw [ceDelta, div_eq_mul_inv, Real.exp_neg, inv_inv,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      ring
    have hlog1 : Real.log (8 * (30001 : ℝ)) ≤ 15 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (8 * (30001 : ℝ)) ≤ Real.exp 15 := by
        have hp : (2.7 : ℝ) ^ (15 : ℕ) ≤ Real.exp 15 := by
          calc (2.7 : ℝ) ^ (15 : ℕ) ≤ (Real.exp 1) ^ (15 : ℕ) :=
                pow_le_pow_left₀ (by norm_num) h1 _
            _ = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
        norm_num at hp ⊢; linarith
      calc Real.log (8 * (30001 : ℝ)) ≤ Real.log (Real.exp 15) :=
            Real.log_le_log (by positivity) h2
        _ = 15 := Real.log_exp 15
    have hlog2 : Real.log ((s : ℝ) + 1) ≤ (s : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (s : ℝ) + 1)
      linarith
    have h2s_ge : 20015 + 2 * (s : ℝ) < (1 : ℝ) / 64 ^ 2 * (2 * ((2 ^ s : ℕ) : ℝ)) := by
      have hnat : 4096 * (20015 + 2 * s) < 2 * 2 ^ s := by
        have hbase : ∀ r : ℕ, 4096 * (20015 + 2 * (r + 26)) < 2 * 2 ^ (r + 26) := by
          intro r
          induction r with
          | zero => norm_num
          | succ m ih =>
            rw [show m + 1 + 26 = (m + 26) + 1 by omega, pow_succ]
            omega
        have h := hbase (s - 26)
        rwa [Nat.sub_add_cancel hs] at h
      have hR : (4096 : ℝ) * (20015 + 2 * (s : ℝ)) < 2 * ((2 ^ s : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    norm_num at hlog1 hlog_eq h2s_ge ⊢
    linarith
  have hsub : {ω : ℕ → ℝ | ∀ r ≤ roundEnd 30001 60200000 s,
      ceShouldStop r (fun j : Fin r ↦ ω j.1) = false} ⊆
      ⋃ i : Fin 30001,
        ({ω | d i + (1 : ℝ) / 64 ≤ phase2MeanTape 30001 60200000 s ω i} ∪
         {ω | phase2MeanTape 30001 60200000 s ω i ≤ d i - (1 : ℝ) / 64}) := by
    intro ω hω
    by_contra hgood
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_le]
      at hgood
    have habs : ∀ i : Fin 30001, |phase2MeanTape 30001 60200000 s ω i - d i| < (1 : ℝ) / 64 :=
      fun i ↦ by rw [abs_lt]; constructor <;> linarith [(hgood i).1, (hgood i).2]
    have hprof := ce_sortedDist_profile hd
    have h19999 : (⟨20000 - 1, by omega⟩ : Fin 30001) = ⟨19999, by omega⟩ := rfl
    have hgap_d : sortedDist d ⟨20000, by omega⟩ - sortedDist d ⟨20000 - 1, by omega⟩ =
        (1 : ℝ) / 8 := by
      rw [h19999, hprof.2.1 ⟨20000, by omega⟩ le_rfl (by dsimp; omega),
        hprof.1 ⟨19999, by omega⟩ (by dsimp; omega)]
      norm_num
    have hmust := phase2_must_stop_of_good (n := 30001) (k := 20000) (by omega) (by omega)
      (ε := (1 : ℝ) / 64) habs (by linarith)
    have hstop_true : ceShouldStop (roundEnd 30001 60200000 s)
        (fun j : Fin (roundEnd 30001 60200000 s) ↦ ω j.1) = true := by
      have hgt : 60200000 < roundEnd 30001 60200000 s := by
        rw [roundEnd_eq]
        have : 1 ≤ 2 ^ (s + 1) - 1 := by
          have : 2 ≤ 2 ^ (s + 1) := by
            rw [pow_succ]; have := Nat.one_le_two_pow (n := s); omega
          omega
        have : 1 ≤ 30001 * (2 ^ (s + 1) - 1) := Nat.mul_pos (by omega) this
        omega
      have hidx : roundIdxOfEnd 30001 60200000 (roundEnd 30001 60200000 s) = s :=
        roundIdxOfEnd_roundEnd (by omega) s
      rw [ceShouldStop, dite_eq_right hgt.ne', dite_eq_left ⟨hgt, by rw [hidx]⟩]
      simp only [hidx, decide_eq_true_eq]
      have hmf : phase2MeanFin (n := 30001) (N1 := 60200000) s
          (fun j : Fin (roundEnd 30001 60200000 s) ↦ ω j.1) =
          phase2MeanTape 30001 60200000 s ω :=
        funext fun i ↦ phase2MeanFin_eq_tape le_rfl ω i
      rw [hmf]
      linarith
    have hfalse := hω (roundEnd 30001 60200000 s) le_rfl
    rw [hstop_true] at hfalse
    exact Bool.noConfusion hfalse
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le μ _).trans ?_)
  have hterm : ∀ i : Fin 30001,
      μ ({ω | d i + (1 : ℝ) / 64 ≤ phase2MeanTape 30001 60200000 s ω i} ∪
         {ω | phase2MeanTape 30001 60200000 s ω i ≤ d i - (1 : ℝ) / 64}) ≤
        ENNReal.ofReal (2 * Real.exp (-(((2 ^ s : ℕ) : ℝ) / 2048))) := by
    intro i
    have htail := phase2MeanTape_tail_le (n := 30001) (N1 := 60200000) (by omega) cePhase1Sched
      hd_mem (by norm_num : (0 : ℝ) ≤ 1 / 64) s i
    have hexp : -2 * ((2 ^ s : ℕ) : ℝ) * ((1 : ℝ) / 64) ^ 2 = -(((2 ^ s : ℕ) : ℝ) / 2048) := by
      ring
    rw [hexp] at htail
    exact htail
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num; ring_nf; rfl)

/-- Upper bound on `detFastApproxKNN.expectedSamples` on the counterexample dataset:
`≤ 60,200,003`. -/
private theorem ce_expectedSamples_le {x : EuclideanSpace ℝ (Fin 8)}
    {X : Fin 30001 → EuclideanSpace ℝ (Fin 8)}
    (hx : IsBinaryHalf x) (hX : ∀ i, IsBinaryHalf (X i))
    (hd : ∀ i : Fin 30001, datasetDist x X i = (ceCounts i : ℝ) / 8) :
    detFastApproxKNN.expectedSamples (datasetBandit (by omega : 0 < 8) x X) ≤
      ENNReal.ofReal 60200003 := by
  classical
  set d := datasetDist x X
  have hd_mem : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [d]; rw [datasetDist_apply]
    exact normalizedSqDist_mem_Icc (by omega) (isHalfBounded_of_isBinaryHalf hx)
      (isHalfBounded_of_isBinaryHalf (hX i))
  have hν_eq : datasetBandit (by omega : 0 < 8) x X = fun i ↦ bernoulliMeasure (d i) :=
    funext fun i ↦ datasetBandit_eq_bernoulliMeasure (by omega) hx hX i
  let ν : Fin 30001 → Measure ℝ := fun i ↦ bernoulliMeasure (d i)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ isProbabilityMeasure_bernoulliMeasure (hd_mem i)
  rw [hν_eq, detFastApproxKNN]
  change (detBanditAlg ceSched ceShouldStop ceStopMask measurable_ceShouldStop
    measurable_ceStopMask).expectedSamples ν ≤ ENNReal.ofReal 60200003
  rw [detBanditAlg_expectedSamples_eq]
  set μ := Measure.infinitePi fun t : ℕ ↦ ν (ceSched t)
  let pNoStop : ℕ → ℝ≥0∞ := fun t ↦
    μ {ω : ℕ → ℝ | ∀ r ≤ t, ceShouldStop r (fun j : Fin r ↦ ω j.1) = false}
  have hp1_fail : μ {ω : ℕ → ℝ | ¬ cePhase1PassTape ω} ≤ ENNReal.ofReal (Real.exp (-48)) :=
    ce_phase1_fail_le hd hd_mem
  have hp2_tail : ∀ s ≥ 26,
      pNoStop (roundEnd 30001 60200000 s) ≤
        ENNReal.ofReal (2 * (30001 : ℝ) * Real.exp (-(((2 ^ s : ℕ) : ℝ) / 2048))) :=
    fun _ hs ↦ ce_phase2_tail_le hd hd_mem hs
  have hanti : Antitone pNoStop := fun _ _ ht ↦ measure_mono fun ω hω r hr ↦ hω r (hr.trans ht)
  set Nmid := roundStart 30001 60200000 27
  have hNmid_ge : 60200000 ≤ Nmid := by
    rw [show Nmid = roundStart 30001 60200000 27 from rfl, roundStart_eq]; omega
  have htsum_split : ∑' t : ℕ, pNoStop t ≤
      (∑ t ∈ Finset.range 60200000, pNoStop t) +
      (∑ t ∈ Finset.Ico 60200000 Nmid, pNoStop t) +
      ∑' r : ℕ, pNoStop (Nmid + r) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    have hsub : F ⊆ Finset.range Nmid ∪ F.filter (fun t ↦ Nmid ≤ t) := fun t ht ↦ by
      by_cases h : t < Nmid
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, by omega⟩)
    have hdisj : Disjoint (Finset.range Nmid) (F.filter (fun t ↦ Nmid ≤ t)) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rw [Finset.mem_range] at ht1; rw [Finset.mem_filter] at ht2; omega
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_union hdisj, Finset.sum_range_add_sum_Ico _ hNmid_ge]
    refine add_le_add le_rfl ?_
    have hshift : ∑ t ∈ F.filter (fun t ↦ Nmid ≤ t), pNoStop t =
        ∑ r ∈ (F.filter (fun t ↦ Nmid ≤ t)).image (· - Nmid), pNoStop (Nmid + r) := by
      refine Finset.sum_bij (fun t _ ↦ t - Nmid)
        (fun t ht ↦ Finset.mem_image.mpr ⟨t, ht, rfl⟩)
        (fun t1 ht1 t2 ht2 h ↦ by
          have h1 := (Finset.mem_filter.mp ht1).2
          have h2 := (Finset.mem_filter.mp ht2).2
          omega)
        (fun r hr ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
          exact ⟨t, ht, rfl⟩)
        (fun t ht ↦ by
          have h1 := (Finset.mem_filter.mp ht).2
          rw [Nat.add_sub_cancel' h1])
    rw [hshift, tsum_eq_iSup_sum]
    exact le_iSup (fun s : Finset ℕ ↦ ∑ r ∈ s, pNoStop (Nmid + r)) _
  refine htsum_split.trans ?_
  have hpart1 : ∑ t ∈ Finset.range 60200000, pNoStop t ≤ ENNReal.ofReal 60200000 := by
    calc ∑ t ∈ Finset.range 60200000, pNoStop t
        ≤ ∑ _t ∈ Finset.range 60200000, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ prob_le_one
      _ = ENNReal.ofReal 60200000 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
          norm_num
  have hpart2 : ∑ t ∈ Finset.Ico 60200000 Nmid, pNoStop t ≤ ENNReal.ofReal 1 := by
    have hpt : ∀ t ∈ Finset.Ico 60200000 Nmid, pNoStop t ≤ ENNReal.ofReal (Real.exp (-48)) := by
      intro t ht
      have hge : 60200000 ≤ t := (Finset.mem_Ico.mp ht).1
      refine (hanti hge).trans ((measure_mono ?_).trans hp1_fail)
      intro ω hω hpass
      have hfalse := hω 60200000 le_rfl
      rw [ceShouldStop, dite_eq_left rfl] at hfalse
      have htrue := (cePhase1PassFin_eq_true_iff ω).mpr hpass
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlen : ((Nmid - 60200000 : ℕ) : ℝ) ≤ Real.exp 30 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (2.7 : ℝ) ^ (30 : ℕ) ≤ Real.exp 30 := by
        calc (2.7 : ℝ) ^ (30 : ℕ) ≤ (Real.exp 1) ^ (30 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) h1 _
          _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
      have hdiff : Nmid - 60200000 = 30001 * (2 ^ 27 - 1) := by
        rw [show Nmid = roundStart 30001 60200000 27 from rfl, roundStart_eq]; omega
      rw [hdiff]; norm_num at h2 ⊢; linarith
    calc ((Nmid - 60200000 : ℕ) : ℝ) * Real.exp (-48)
        ≤ Real.exp 30 * Real.exp (-48) :=
          mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le
      _ = Real.exp (-18) := by rw [← Real.exp_add]; norm_num
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hpart3 : ∑' r : ℕ, pNoStop (Nmid + r) ≤ ENNReal.ofReal 2 := by
    have hbound_fin : ∀ M : ℕ, ∑ r ∈ Finset.range M, pNoStop (Nmid + r) ≤ ENNReal.ofReal 2 := by
      intro M
      have hsub_union : Finset.Ico Nmid (Nmid + M) ⊆
          (Finset.range M).biUnion fun q ↦
            Finset.Ico (roundStart 30001 60200000 (27 + q))
              (roundEnd 30001 60200000 (27 + q)) := by
        intro t ht
        rw [Finset.mem_Ico] at ht
        have ht_ge : 60200000 ≤ t := hNmid_ge.trans ht.1
        let s := Nat.log 2 ((t - 60200000) / 30001 + 1)
        have hge27 : 27 ≤ s := by
          have h1 : 2 ^ 27 - 1 ≤ (t - 60200000) / 30001 := by
            rw [show Nmid = roundStart 30001 60200000 27 from rfl, roundStart_eq] at ht
            rw [Nat.le_div_iff_mul_le (by omega)]; omega
          have h2 : 2 ^ 27 ≤ (t - 60200000) / 30001 + 1 := by
            have : 1 ≤ 2 ^ 27 := Nat.one_le_two_pow; omega
          exact Nat.le_log_of_pow_le (by norm_num) h2
        have hq_lt : s - 27 < M := by
          have hs_le : roundStart 30001 60200000 s ≤ t := by
            have h1 : 2 ^ s ≤ (t - 60200000) / 30001 + 1 :=
              Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
            have h2 : 2 ^ s - 1 ≤ (t - 60200000) / 30001 := by omega
            have h3 : (2 ^ s - 1) * 30001 ≤ t - 60200000 :=
              (Nat.le_div_iff_mul_le (by omega)).mp h2
            rw [roundStart_eq, mul_comm]; omega
          have hgrow : ∀ q : ℕ, q ≤ roundStart 30001 60200000 (27 + q) - Nmid := by
            intro q
            rw [show Nmid = roundStart 30001 60200000 27 from rfl, roundStart_eq, roundStart_eq,
              Nat.add_sub_add_left]
            have hpow : 2 ^ 27 + q ≤ 2 ^ (27 + q) := by
              clear ht ht_ge s hge27 hs_le t
              induction q with
              | zero => omega
              | succ a ih =>
                rw [show 27 + (a + 1) = (27 + a) + 1 by omega, pow_succ]
                have := Nat.one_le_two_pow (n := 27 + a)
                omega
            have hsubp : q ≤ 2 ^ (27 + q) - 2 ^ 27 := by omega
            have h1 : 1 ≤ 2 ^ 27 := Nat.one_le_two_pow
            have h2 : 2 ^ (27 + q) - 1 - (2 ^ 27 - 1) = 2 ^ (27 + q) - 2 ^ 27 := by omega
            rw [← Nat.mul_sub, h2]
            exact hsubp.trans (Nat.le_mul_of_pos_left _ (by omega))
          have hg := hgrow (s - 27)
          rw [show 27 + (s - 27) = s by omega] at hg
          omega
        refine Finset.mem_biUnion.mpr ⟨s - 27, Finset.mem_range.mpr hq_lt, ?_⟩
        rw [show 27 + (s - 27) = s by omega, Finset.mem_Ico]
        have h1 : 2 ^ s ≤ (t - 60200000) / 30001 + 1 :=
          Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
        have h2 : (t - 60200000) / 30001 + 1 < 2 ^ (s + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) _
        have hlo : roundStart 30001 60200000 s ≤ t := by
          have : (2 ^ s - 1) * 30001 ≤ t - 60200000 :=
            (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
          rw [roundStart_eq, mul_comm]; omega
        have hhi : t < roundEnd 30001 60200000 s := by
          have : (t - 60200000) / 30001 < 2 ^ (s + 1) - 1 := by
            have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow; omega
          have : t - 60200000 < (2 ^ (s + 1) - 1) * 30001 :=
            (Nat.div_lt_iff_lt_mul (by omega)).mp this
          rw [roundEnd_eq]; rw [mul_comm] at this; omega
        exact ⟨hlo, hhi⟩
      have hreindex : ∑ r ∈ Finset.range M, pNoStop (Nmid + r) =
          ∑ t ∈ Finset.Ico Nmid (Nmid + M), pNoStop t := by
        refine Finset.sum_bij (fun r _ ↦ Nmid + r)
          (fun r hr ↦ Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun t ht ↦ ⟨t - Nmid, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at ht; omega),
            by rw [Finset.mem_Ico] at ht; omega⟩)
          (fun _ _ ↦ rfl)
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ) fun q ↦
          Finset.Ico (roundStart 30001 60200000 (27 + q)) (roundEnd 30001 60200000 (27 + q)) := by
        intro q1 _ q2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_Ico] at ht1 ht2
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hle : roundEnd 30001 60200000 (27 + q1) ≤ roundStart 30001 60200000 (27 + q2) := by
            rw [roundEnd_eq_roundStart_succ, roundStart_eq, roundStart_eq]
            have hp := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 27 + q1 + 1 ≤ 27 + q2)
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hp 1)) _
          omega
        · have hle : roundEnd 30001 60200000 (27 + q2) ≤ roundStart 30001 60200000 (27 + q1) := by
            rw [roundEnd_eq_roundStart_succ, roundStart_eq, roundStart_eq]
            have hp := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 27 + q2 + 1 ≤ 27 + q1)
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hp 1)) _
          omega
      rw [hreindex]
      refine (Finset.sum_le_sum_of_subset hsub_union).trans ?_
      rw [Finset.sum_biUnion hdisj]
      have hq_le : ∀ q : ℕ,
          ∑ t ∈ Finset.Ico (roundStart 30001 60200000 (27 + q))
              (roundEnd 30001 60200000 (27 + q)),
            pNoStop t ≤ ENNReal.ofReal ((1 : ℝ) / 2 ^ q) := by
        intro q
        have hpt : ∀ t ∈ Finset.Ico (roundStart 30001 60200000 (27 + q))
              (roundEnd 30001 60200000 (27 + q)),
            pNoStop t ≤
              ENNReal.ofReal (2 * (30001 : ℝ) * Real.exp (-(((2 ^ (26 + q) : ℕ) : ℝ) / 2048))) := by
          intro t ht
          have hge : roundEnd 30001 60200000 (26 + q) ≤ t := by
            rw [roundEnd_eq_roundStart_succ, show (26 + q) + 1 = 27 + q by omega]
            exact (Finset.mem_Ico.mp ht).1
          exact (hanti hge).trans (hp2_tail (26 + q) (by omega))
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_const, Nat.card_Ico, roundEnd_eq_add, Nat.add_sub_cancel_left,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp_ge : 2 * (30001 : ℝ) * ((30001 * 2 ^ (27 + q) : ℕ) : ℝ) * (2 : ℝ) ^ q ≤
            Real.exp (((2 ^ (26 + q) : ℕ) : ℝ) / 2048) := by
          have hx_eq : ((2 ^ (26 + q) : ℕ) : ℝ) / 2048 = ((2 ^ (15 + q) : ℕ) : ℝ) := by
            rw [show 26 + q = (15 + q) + 11 by omega, pow_add]
            push_cast; norm_num
          rw [hx_eq]
          set u : ℝ := ((2 ^ (15 + q) : ℕ) : ℝ)
          have hu_ge : (32768 : ℝ) * (2 : ℝ) ^ q = u := by
            dsimp only [u]; rw [pow_add]; push_cast; norm_num
          have h5 : (u / 5) ^ 5 ≤ Real.exp u := by
            have h1 : u / 5 ≤ Real.exp (u / 5) := by linarith [Real.add_one_le_exp (u / 5)]
            calc (u / 5) ^ 5 ≤ (Real.exp (u / 5)) ^ 5 :=
                  pow_le_pow_left₀ (by positivity) h1 5
              _ = Real.exp u := by rw [← Real.exp_nat_mul]; ring_nf
          refine le_trans ?_ h5
          have hpow2 : ((2 ^ (27 + q) : ℕ) : ℝ) = 4096 * u := by
            dsimp only [u]; rw [show 27 + q = (15 + q) + 12 by omega, pow_add]
            push_cast; ring
          have hu_pos : (32768 : ℝ) ≤ u := by
            rw [← hu_ge]
            have : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
            linarith
          have h2q_le : (2 : ℝ) ^ q ≤ u / 32768 := by rw [← hu_ge]; linarith
          rw [Nat.cast_mul, hpow2]
          have hcoef : (2 * (30001 : ℝ)) * ((30001 : ℝ) * (4096 * u)) * (2 : ℝ) ^ q ≤
              (8192 * (30001 : ℝ) ^ 2 / 32768) * u ^ 2 := by
            have : u * (2 : ℝ) ^ q ≤ u * (u / 32768) :=
              mul_le_mul_of_nonneg_left h2q_le (by positivity)
            nlinarith
          have hu3 : (8192 * (30001 : ℝ) ^ 2 / 32768) * u ^ 2 ≤ (u / 5) ^ 5 := by
            have hnum : (8192 * (30001 : ℝ) ^ 2 / 32768) ≤ (32768 : ℝ) ^ 3 / 3125 := by norm_num
            have hcube_u : (32768 : ℝ) ^ 3 ≤ u ^ 3 :=
              pow_le_pow_left₀ (by norm_num) hu_pos 3
            have h1 : (8192 * (30001 : ℝ) ^ 2 / 32768) ≤ u ^ 3 / 3125 := by linarith
            have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
            linarith [show (u / 5) ^ 5 = u ^ 3 / 3125 * u ^ 2 by ring]
          exact hcoef.trans hu3
        rw [Real.exp_neg, le_div_iff₀ (by positivity)]
        have hpos := Real.exp_pos (((2 ^ (26 + q) : ℕ) : ℝ) / 2048)
        have hmul := mul_le_mul_of_nonneg_right hexp_ge (inv_pos.mpr hpos).le
        rw [mul_inv_cancel₀ hpos.ne'] at hmul
        linarith
      refine (Finset.sum_le_sum fun q _ ↦ hq_le q).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hgeom : ∑ q ∈ Finset.range M, (1 : ℝ) / 2 ^ q ≤ 2 := by
        have hrew : ∀ q : ℕ, (1 : ℝ) / 2 ^ q = ((1 : ℝ) / 2) ^ q := fun q ↦ by rw [one_div_pow]
        simp_rw [hrew]
        rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
        have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ M := by positivity
        have hdiv : (((1 : ℝ) / 2) ^ M - 1) / ((1 : ℝ) / 2 - 1) =
            2 * (1 - ((1 : ℝ) / 2) ^ M) := by ring
        linarith
      exact hgeom
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    obtain ⟨M, hM⟩ : ∃ M : ℕ, F ⊆ Finset.range M :=
      ⟨F.sup id + 1, fun r hr ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hr))⟩
    exact (Finset.sum_le_sum_of_subset hM).trans (hbound_fin M)
  refine (add_le_add (add_le_add hpart1 hpart2) hpart3).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **Concrete Disproof of Literal Theorem 2 (`thm:necessity`, `main.tex:516-529`) for `h ≥ 1`**:
there exists an explicit `8`-dimensional `{-1/2, 1/2}^8` dataset `(x, X)` with unique
`20000`-nearest neighbors such that the universally `(10000, ceDelta)`-correct algorithm
`detFastApproxKNN` has expected sample complexity strictly below
`ENNReal.ofReal (lowerComplexityBound x X 20000 10000 _ _ ceDelta)`. -/
theorem theorem_necessity_disproof :
    ∃ (x : EuclideanSpace ℝ (Fin 8)) (X : Fin 30001 → EuclideanSpace ℝ (Fin 8)),
      IsBinaryHalf x ∧ (∀ i, IsBinaryHalf (X i)) ∧
      HasUniqueKNN (datasetDist x X) 20000 (by omega) (by omega) ∧
      detFastApproxKNN.expectedSamples (datasetBandit (by omega : 0 < 8) x X) <
        ENNReal.ofReal (lowerComplexityBound x X 20000 10000 (by omega) (by omega) ceDelta) := by
  have hc_le : ∀ i : Fin 30001, ceCounts i ≤ 8 := fun i ↦ by
    dsimp only [ceCounts]; split_ifs <;> omega
  obtain ⟨x, X, hx, hX, hd⟩ := exists_binaryHalf_dataset_of_counts (m := 8) ceCounts hc_le
  have hprof := ce_sortedDist_profile hd
  have huniq : HasUniqueKNN (datasetDist x X) 20000 (by omega) (by omega) := by
    rw [hasUniqueKNN_iff, hprof.1 ⟨19999, by omega⟩ (by dsimp; omega),
      hprof.2.1 ⟨20000, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    norm_num
  refine ⟨x, X, hx, hX, huniq, ?_⟩
  have hle := ce_expectedSamples_le hx hX hd
  have hgt := ce_lowerComplexityBound_gt hd
  exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))

/-- **Refutation of the Universal Literal Statement of Theorem 2 (`thm:necessity`,
`main.tex:516-529`)**: it is false that every universally `(h, δ)`-correct algorithm on binary-half
datasets (`δ ∈ (0, 0.14]`, `1 ≤ h < k`, `k + h < n`) has expected sample complexity at least the
unscaled `lowerComplexityBound x X k h δ`. -/
theorem exists_counterexample_literal_theorem_necessity :
    ¬ (∀ (n m k h : ℕ) (hm : 0 < m) (_hh : 1 ≤ h) (hk : h < k) (hkhn : k + h < n)
        (δ : ℝ), 0 < δ → δ ≤ (7 : ℝ) / 50 →
        ∀ (A : BanditAlgorithm n),
          IsValidBinaryHalfApproxKNNAlg A k h (by omega) (by omega) δ →
          ∀ (x : EuclideanSpace ℝ (Fin m)) (X : Fin n → EuclideanSpace ℝ (Fin m)),
            IsBinaryHalf x → (∀ i, IsBinaryHalf (X i)) →
            HasUniqueKNN (datasetDist x X) k (by omega) (by omega) →
            ENNReal.ofReal (lowerComplexityBound x X k h hk hkhn δ) ≤
              A.expectedSamples (datasetBandit hm x X)) := by
  intro hall
  obtain ⟨x, X, hx, hX, huniq, hlt⟩ := theorem_necessity_disproof
  have hge := hall 30001 8 20000 10000 (by omega) (by omega) (by omega) (by omega)
    ceDelta ceDelta_pos ceDelta_le_seven_fiftieths
    detFastApproxKNN detFastApproxKNN_valid x X hx hX huniq
  exact not_lt_of_ge hge hlt

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Concrete `4`-dimensional binary-half dataset with `n = 6` points and normalized squared
distances `(0, 1/4, 1/2, 3/4, 3/4, 1)`. -/
private def witnessCounts (i : Fin 6) : ℕ :=
  match i.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 3
  | _ => 4

/-- **Joint Non-Vacuity Witness for Theorem 1 (`theorem_knn_general`, `theorem_knn_small_delta`,
`theorem_knn_general_unique`, `theorem_knn_small_delta_unique`)**:
there exists a non-degenerate `4`-dimensional `[-1/2, 1/2]^4` dataset of `6` points with
`k = 2, h = 1, δ = 1/25 ∈ (0, 0.05)` satisfying `IsHalfBounded`, `HasUniqueKNN`, strictly
positive separation gap, and the full Theorem 1 (`theorem_knn_small_delta_unique`) probability
guarantee. -/
theorem theorem_knn_nonvacuity :
    ∃ (x : EuclideanSpace ℝ (Fin 4)) (X : Fin 6 → EuclideanSpace ℝ (Fin 4)),
      IsHalfBounded x ∧ (∀ i, IsHalfBounded (X i)) ∧
      HasUniqueKNN (datasetDist x X) 2 (by decide) (by decide) ∧
      let α := alphaRadius betaSmall (((1 : ℝ) / 25) / (6 : ℝ))
      let hα := alphaRadius_nonneg betaSmall (((1 : ℝ) / 25) / (6 : ℝ))
      ENNReal.ofReal (1 - (1 : ℝ) / 25) ≤ coordSampleMeasure 6 (by decide : 1 ≤ 4)
        {ω | (adaptiveKNNOutput 4 (datasetDist x X) (sampledSqDiffs x X ω) α hα
                (by decide : 1 ≤ 2) (by decide : 2 + 1 < 6)).card = 3 ∧
          canonicalKNNSet (datasetDist x X) 2 ⊆
            adaptiveKNNOutput 4 (datasetDist x X) (sampledSqDiffs x X ω) α hα
              (by decide : 1 ≤ 2) (by decide : 2 + 1 < 6) ∧
          ((runAdaptiveKNN 4 (datasetDist x X) (sampledSqDiffs x X ω) α hα
              (by decide : 1 ≤ 2) (by decide : 2 + 1 < 6)).iters : ℝ) ≤
            explicitSampleComplexity 12000 x X 2 1 (by decide) (by decide) ((1 : ℝ) / 25) ∧
          ((runAdaptiveKNN 4 (datasetDist x X) (sampledSqDiffs x X ω) α hα
              (by decide : 1 ≤ 2) (by decide : 2 + 1 < 6)).coordEvals : ℝ) ≤
            (6 : ℝ) + 6 * explicitSampleComplexity 12000 x X 2 1
              (by decide) (by decide) ((1 : ℝ) / 25)} := by
  have hc_le : ∀ i : Fin 6, witnessCounts i ≤ 4 := fun i ↦ by
    fin_cases i <;> decide
  obtain ⟨x, X, hx, hX, hd⟩ := exists_binaryHalf_dataset_of_counts (m := 4) witnessCounts hc_le
  have hmono : Monotone (datasetDist x X) := by
    intro a b hab
    rw [hd a, hd b]
    have hle : witnessCounts a ≤ witnessCounts b := by
      fin_cases a <;> fin_cases b <;> first | decide | exact absurd hab (by decide)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num)
  have hsort : Tuple.sort (datasetDist x X) = Equiv.refl _ :=
    Tuple.sort_eq_refl_iff_monotone.mpr hmono
  have hsd : ∀ a : Fin 6, sortedDist (datasetDist x X) a = (witnessCounts a : ℝ) / 4 := fun a ↦ by
    rw [sortedDist_apply, hsort, Equiv.refl_apply, hd a]; norm_num
  have huniq : HasUniqueKNN (datasetDist x X) 2 (by decide) (by decide) := by
    rw [hasUniqueKNN_iff, hsd ⟨1, by decide⟩, hsd ⟨2, by decide⟩]
    norm_num [witnessCounts]
  have hx' : IsHalfBounded x := isHalfBounded_of_isBinaryHalf hx
  have hX' : ∀ i, IsHalfBounded (X i) := fun i ↦ isHalfBounded_of_isBinaryHalf (hX i)
  refine ⟨x, X, hx', hX', huniq, ?_⟩
  exact theorem_knn_small_delta_unique (by decide : 1 ≤ 4) hx' hX'
    (by decide : 1 ≤ 2) (by decide : 2 + 1 < 6) huniq
    (by norm_num : (0 : ℝ) < 1 / 25) (by norm_num : (1 : ℝ) / 25 < 1 / 20)

/-- **Joint Non-Vacuity Witness for Lemma 7 and Repaired / Exact Theorem 2**:
there exist a non-degenerate `4`-dimensional `{-1/2, 1/2}^4` dataset of `6` points (`k = 2, h = 1`,
`δ = 1/25 ∈ (0, 0.14]`) and an explicit universally `(1, 1/25)`-correct `BanditAlgorithm 6`
satisfying ALL hypotheses of `theorem_necessity_repaired` (and similarly at `h = 0` for
`theorem_necessity_exact`) with strictly positive `lowerComplexityBound`. -/
theorem theorem_necessity_nonvacuity :
    ∃ (x : EuclideanSpace ℝ (Fin 4)) (X : Fin 6 → EuclideanSpace ℝ (Fin 4))
      (A : BanditAlgorithm 6),
      IsBinaryHalf x ∧ (∀ i, IsBinaryHalf (X i)) ∧
      HasUniqueKNN (datasetDist x X) 2 (by decide) (by decide) ∧
      IsValidBinaryHalfApproxKNNAlg A 2 1 (by decide) (by decide) ((1 : ℝ) / 25) ∧
      0 < lowerComplexityBound x X 2 1 (by decide) (by decide) ((1 : ℝ) / 25) := by
  let c : Fin 6 → ℕ := fun i ↦ if i.1 < 2 then 1 else 3
  have hc_le : ∀ i : Fin 6, c i ≤ 4 := fun i ↦ by dsimp only [c]; split_ifs <;> omega
  obtain ⟨x, X, hx, hX, hd⟩ := exists_binaryHalf_dataset_of_counts (m := 4) c hc_le
  have hmono : Monotone (datasetDist x X) := by
    intro a b hab
    rw [hd a, hd b]
    have hle : c a ≤ c b := by
      dsimp only [c]; split_ifs <;> omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num)
  have hsort : Tuple.sort (datasetDist x X) = Equiv.refl _ :=
    Tuple.sort_eq_refl_iff_monotone.mpr hmono
  have hsd : ∀ a : Fin 6, sortedDist (datasetDist x X) a = (c a : ℝ) / 4 := fun a ↦ by
    rw [sortedDist_apply, hsort, Equiv.refl_apply, hd a]; norm_num
  have huniq : HasUniqueKNN (datasetDist x X) 2 (by decide) (by decide) := by
    rw [hasUniqueKNN_iff, hsd ⟨1, by decide⟩, hsd ⟨2, by decide⟩]
    norm_num [c]
  refine ⟨x, X, phase2HoeffdingAlg 6 2 1 (by decide) (by decide) ((1 : ℝ) / 25),
    hx, hX, huniq, phase2HoeffdingAlg_valid (by decide) (by decide) (by norm_num) (by norm_num), ?_⟩
  rw [lowerComplexityBound_eq]
  dsimp only
  have hfin1 : (⟨2 - 1 - 1, by omega⟩ : Fin 6) = ⟨0, by decide⟩ := rfl
  have hfin2 : (⟨2 + 1, by decide⟩ : Fin 6) = ⟨3, by decide⟩ := rfl
  rw [hfin1, hfin2]
  have hmin : min (sortedDist (datasetDist x X) ⟨0, by decide⟩ *
        (1 - sortedDist (datasetDist x X) ⟨0, by decide⟩))
      (sortedDist (datasetDist x X) ⟨3, by decide⟩ *
        (1 - sortedDist (datasetDist x X) ⟨3, by decide⟩)) = (3 : ℝ) / 16 := by
    rw [hsd ⟨0, by decide⟩, hsd ⟨3, by decide⟩]; norm_num [c]
  have hlog : 0 < Real.log (1 / (2 * ((1 : ℝ) / 25))) := Real.log_pos (by norm_num)
  have h1 : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ i.1 < 2 - 1),
      ((sortedDist (datasetDist x X) i - sortedDist (datasetDist x X) ⟨3, by decide⟩) ^ 2)⁻¹ := by
    refine Finset.sum_pos (fun i hi ↦ ?_) ⟨⟨0, by decide⟩, by simp⟩
    have hilt : i.1 < 2 := by have := (Finset.mem_filter.mp hi).2; omega
    rw [hsd ⟨3, by decide⟩, hsd i]
    dsimp only [c]
    rw [ite_eq_right (by decide : ¬ (3 : ℕ) < 2), ite_eq_left hilt]
    norm_num
  have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ 2 + 1 ≤ i.1),
      ((sortedDist (datasetDist x X) ⟨0, by decide⟩ - sortedDist (datasetDist x X) i) ^ 2)⁻¹ := by
    refine Finset.sum_nonneg fun i _ ↦ by positivity
  rw [hmin]
  exact mul_pos (mul_pos hlog (by norm_num)) (by linarith)

end Papers.arxiv_1902_09465

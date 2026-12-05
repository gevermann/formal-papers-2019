module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Amplification with One NP
   Oracle Query", lipics-icalp-2019-96, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.96.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_96.Defs
public import Papers.lipics_icalp_2019_96.TwoSidedSepOddDT

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Papers.lipics_icalp_2019_96.OracleLifting
import Papers.lipics_icalp_2019_96.PrefixWeightOracle
import Papers.lipics_icalp_2019_96.SeparationTools

/-!
# One-Sided Error Separation (Theorem 3) and Zero-Sided Error `k = 4` (Theorem 2(iii))

This module proves both the one-sided error separation of **Theorem 3** and the `k = 4` zero-sided
error separation of **Theorem 2(iii)** of Watson (ICALP 2019), using the shared 4-point two-chain
partial Boolean function `twoLadderFn 2`:

* `Papers.«lipics-icalp-2019-96».theorem3_dt_sep`:
  `RP_{1/2}^{NP[1]dt} ⊈ RP_{>1/2}^{NP[1]dt}`.
* `Papers.«lipics-icalp-2019-96».theorem3_relativized_sep`:
  `∃ A, RP_{1/2}^{NP[1], A} ⊈ RP_{>1/2}^{NP[1], A}`.
* `Papers.«lipics-icalp-2019-96».theorem2_iii_k4_dt`:
  `ZPP_{1/4}^{NP[1]dt} ⊈ ZPP_{>1/4}^{NP[1]dt}`.
* `Papers.«lipics-icalp-2019-96».theorem2_iii_k4_relativized`:
  `∃ A, ZPP_{1/4}^{NP[1], A} ⊈ ZPP_{>1/4}^{NP[1], A}`.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped BigOperators

public section

/-! ### Shared Two-Chain Helpers on `twoLadderFn 2` -/

private def tcEmbU (N : ℕ) (p : Fin (N / 4)) : Fin N := ⟨4 * p.val, by omega⟩
private def tcEmbX (N : ℕ) (p : Fin (N / 4)) : Fin N := ⟨4 * p.val + 1, by omega⟩
private def tcEmbV (N : ℕ) (p : Fin (N / 4)) : Fin N := ⟨4 * p.val + 2, by omega⟩

private theorem tcEmbX_inj (N : ℕ) : Function.Injective (tcEmbX N) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp only [tcEmbX] at this; omega)

private def tcA0 (N : ℕ) (π : Fin 3 → Fin (N / 4)) : Fin N → Bool :=
  fun j => decide (j = tcEmbU N (π 0))

private def tcA1 (N : ℕ) (π : Fin 3 → Fin (N / 4)) : Fin N → Bool :=
  fun j => decide (j = tcEmbU N (π 0) ∨ j = tcEmbX N (π 2))

private def tcB0 (N : ℕ) (π : Fin 3 → Fin (N / 4)) : Fin N → Bool :=
  fun j => decide (j = tcEmbV N (π 1))

private def tcB1 (N : ℕ) (π : Fin 3 → Fin (N / 4)) : Fin N → Bool :=
  fun j => decide (j = tcEmbV N (π 1) ∨ j = tcEmbX N (π 2))

private theorem tc_four_dom {N : ℕ} (π : Fin 3 → Fin (N / 4)) :
    (tcA0 N π ∈ (twoLadderFn 2 N).dom ∧ (twoLadderFn 2 N).val (tcA0 N π) = false) ∧
    (tcA1 N π ∈ (twoLadderFn 2 N).dom ∧ (twoLadderFn 2 N).val (tcA1 N π) = true) ∧
    (tcB0 N π ∈ (twoLadderFn 2 N).dom ∧ (twoLadderFn 2 N).val (tcB0 N π) = true) ∧
    (tcB1 N π ∈ (twoLadderFn 2 N).dom ∧ (twoLadderFn 2 N).val (tcB1 N π) = false) := by
  have hsingle : ∀ (r : ℕ) (j₀ : Fin N) (hr : j₀.val % 4 = r),
      (Finset.univ.filter fun j : Fin N => j.val % 4 = r ∧ j = j₀).card = 1 := by
    intro r j₀ hr
    have hset : (Finset.univ.filter fun j : Fin N => j.val % 4 = r ∧ j = j₀) = {j₀} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩
    rw [hset, Finset.card_singleton]
  have hempty : ∀ (r : ℕ) (j₀ : Fin N) (hr : j₀.val % 4 ≠ r),
      (Finset.univ.filter fun j : Fin N => j.val % 4 = r ∧ j = j₀).card = 0 := by
    intro r j₀ hr
    rw [Finset.card_eq_zero]; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨h1, rfl⟩; exact hr h1
  have hA0 : twoLadderWtU (tcA0 N π) = 1 ∧ twoLadderWtV (tcA0 N π) = 0 ∧
      twoLadderWtX (tcA0 N π) = 0 ∧ twoLadderWtY (tcA0 N π) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [twoLadderWtU_eq]
      simpa only [tcA0, decide_eq_true_eq] using
        hsingle 0 (tcEmbU N (π 0)) (by dsimp [tcEmbU]; omega)
    · rw [twoLadderWtV_eq]
      simpa only [tcA0, decide_eq_true_eq] using
        hempty 2 (tcEmbU N (π 0)) (by dsimp [tcEmbU]; omega)
    · rw [twoLadderWtX_eq]
      simpa only [tcA0, decide_eq_true_eq] using
        hempty 1 (tcEmbU N (π 0)) (by dsimp [tcEmbU]; omega)
    · rw [twoLadderWtY_eq]
      simpa only [tcA0, decide_eq_true_eq] using
        hempty 3 (tcEmbU N (π 0)) (by dsimp [tcEmbU]; omega)
  have hA1 : twoLadderWtU (tcA1 N π) = 1 ∧ twoLadderWtV (tcA1 N π) = 0 ∧
      twoLadderWtX (tcA1 N π) = 1 ∧ twoLadderWtY (tcA1 N π) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [twoLadderWtU_eq]
      have hset : (Finset.univ.filter fun j : Fin N => j.val % 4 = 0 ∧ tcA1 N π j = true) =
          {tcEmbU N (π 0)} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          tcA1, decide_eq_true_eq]
        constructor
        · rintro ⟨hm, h | rfl⟩
          · exact h
          · dsimp [tcEmbX] at hm; omega
        · rintro rfl; exact ⟨by dsimp [tcEmbU]; omega, Or.inl rfl⟩
      rw [hset, Finset.card_singleton]
    · rw [twoLadderWtV_eq, Finset.card_eq_zero]; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        tcA1, decide_eq_true_eq]
      rintro ⟨hm, rfl | rfl⟩ <;> [dsimp [tcEmbU] at hm; dsimp [tcEmbX] at hm] <;> omega
    · rw [twoLadderWtX_eq]
      have hset : (Finset.univ.filter fun j : Fin N => j.val % 4 = 1 ∧ tcA1 N π j = true) =
          {tcEmbX N (π 2)} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          tcA1, decide_eq_true_eq]
        constructor
        · rintro ⟨hm, rfl | h⟩
          · dsimp [tcEmbU] at hm; omega
          · exact h
        · rintro rfl; exact ⟨by dsimp [tcEmbX]; omega, Or.inr rfl⟩
      rw [hset, Finset.card_singleton]
    · rw [twoLadderWtY_eq, Finset.card_eq_zero]; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        tcA1, decide_eq_true_eq]
      rintro ⟨hm, rfl | rfl⟩ <;> [dsimp [tcEmbU] at hm; dsimp [tcEmbX] at hm] <;> omega
  have hB0 : twoLadderWtU (tcB0 N π) = 0 ∧ twoLadderWtV (tcB0 N π) = 1 ∧
      twoLadderWtX (tcB0 N π) = 0 ∧ twoLadderWtY (tcB0 N π) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [twoLadderWtU_eq]
      simpa only [tcB0, decide_eq_true_eq] using
        hempty 0 (tcEmbV N (π 1)) (by dsimp [tcEmbV]; omega)
    · rw [twoLadderWtV_eq]
      simpa only [tcB0, decide_eq_true_eq] using
        hsingle 2 (tcEmbV N (π 1)) (by dsimp [tcEmbV]; omega)
    · rw [twoLadderWtX_eq]
      simpa only [tcB0, decide_eq_true_eq] using
        hempty 1 (tcEmbV N (π 1)) (by dsimp [tcEmbV]; omega)
    · rw [twoLadderWtY_eq]
      simpa only [tcB0, decide_eq_true_eq] using
        hempty 3 (tcEmbV N (π 1)) (by dsimp [tcEmbV]; omega)
  have hB1 : twoLadderWtU (tcB1 N π) = 0 ∧ twoLadderWtV (tcB1 N π) = 1 ∧
      twoLadderWtX (tcB1 N π) = 1 ∧ twoLadderWtY (tcB1 N π) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [twoLadderWtU_eq, Finset.card_eq_zero]; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        tcB1, decide_eq_true_eq]
      rintro ⟨hm, rfl | rfl⟩ <;> [dsimp [tcEmbV] at hm; dsimp [tcEmbX] at hm] <;> omega
    · rw [twoLadderWtV_eq]
      have hset : (Finset.univ.filter fun j : Fin N => j.val % 4 = 2 ∧ tcB1 N π j = true) =
          {tcEmbV N (π 1)} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          tcB1, decide_eq_true_eq]
        constructor
        · rintro ⟨hm, h | rfl⟩
          · exact h
          · dsimp [tcEmbX] at hm; omega
        · rintro rfl; exact ⟨by dsimp [tcEmbV]; omega, Or.inl rfl⟩
      rw [hset, Finset.card_singleton]
    · rw [twoLadderWtX_eq]
      have hset : (Finset.univ.filter fun j : Fin N => j.val % 4 = 1 ∧ tcB1 N π j = true) =
          {tcEmbX N (π 2)} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          tcB1, decide_eq_true_eq]
        constructor
        · rintro ⟨hm, rfl | h⟩
          · dsimp [tcEmbV] at hm; omega
          · exact h
        · rintro rfl; exact ⟨by dsimp [tcEmbX]; omega, Or.inr rfl⟩
      rw [hset, Finset.card_singleton]
    · rw [twoLadderWtY_eq, Finset.card_eq_zero]; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        tcB1, decide_eq_true_eq]
      rintro ⟨hm, rfl | rfl⟩ <;> [dsimp [tcEmbV] at hm; dsimp [tcEmbX] at hm] <;> omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mem_twoLadderFn_dom_iff]; exact ⟨0, by omega, Or.inl ⟨hA0.1, hA0.2.1⟩, hA0.2.2.1, hA0.2.2.2⟩
  · rw [twoLadderFn_val_eq, hA0.1, hA0.2.1, hA0.2.2.1, hA0.2.2.2]; decide
  · rw [mem_twoLadderFn_dom_iff]; exact ⟨1, by omega, Or.inl ⟨hA1.1, hA1.2.1⟩, hA1.2.2.1, hA1.2.2.2⟩
  · rw [twoLadderFn_val_eq, hA1.1, hA1.2.1, hA1.2.2.1, hA1.2.2.2]; decide
  · rw [mem_twoLadderFn_dom_iff]; exact ⟨0, by omega, Or.inr ⟨hB0.1, hB0.2.1⟩, hB0.2.2.1, hB0.2.2.2⟩
  · rw [twoLadderFn_val_eq, hB0.1, hB0.2.1, hB0.2.2.1, hB0.2.2.2]; decide
  · rw [mem_twoLadderFn_dom_iff]; exact ⟨1, by omega, Or.inr ⟨hB1.1, hB1.2.1⟩, hB1.2.2.1, hB1.2.2.2⟩
  · rw [twoLadderFn_val_eq, hB1.1, hB1.2.1, hB1.2.2.1, hB1.2.2.2]; decide

private abbrev tcGood {N : ℕ} {β : Type*} (t : NPOracleDTree (Fin N) 1 β)
    (π : Fin 3 → Fin (N / 4)) : Prop :=
  tcEmbU N (π 0) ∉ allZeroPath t ∧
  tcEmbV N (π 1) ∉ allZeroPath t ∧
  tcEmbX N (π 2) ∉ allZeroPath t ∧
  (((allZeroLeaf t).dnfs 0).eval (tcA0 N π) = true →
    ((allZeroLeaf t).dnfs 0).eval (tcA1 N π) = true) ∧
  (((allZeroLeaf t).dnfs 0).eval (tcB0 N π) = true →
    ((allZeroLeaf t).dnfs 0).eval (tcB1 N π) = true)

private theorem tc_bad_card_le {N : ℕ} {β : Type*} (t : NPOracleDTree (Fin N) 1 β) :
    (Finset.univ.filter fun π : Fin 3 → Fin (N / 4) =>
      Function.Injective π ∧ ¬ tcGood t π).card ≤
      3 * (t.depth + npOracleDTreeMaxWidth t) * (N / 4) ^ 2 := by
  classical
  let m := N / 4
  let S : Finset (Fin m) :=
    ((allZeroPath t).filter fun j : Fin N => j.val / 4 < m).attach.image
      fun ⟨j, hj⟩ => ⟨j.val / 4, (Finset.mem_filter.mp hj).2⟩
  have hS_card : S.card ≤ t.depth :=
    (Finset.card_image_le).trans
      (by rw [Finset.card_attach]; exact (Finset.card_filter_le _ _).trans (card_allZeroPath_le t))
  have hhit_mem : ∀ p : Fin m,
      (tcEmbU N p ∈ allZeroPath t ∨ tcEmbV N p ∈ allZeroPath t ∨ tcEmbX N p ∈ allZeroPath t) →
      p ∈ S := by
    intro p hp
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    rcases hp with h | h | h
    · refine ⟨tcEmbU N p, Finset.mem_filter.mpr ⟨h, by dsimp [tcEmbU]; omega⟩, ?_⟩
      ext; dsimp [tcEmbU]; omega
    · refine ⟨tcEmbV N p, Finset.mem_filter.mpr ⟨h, by dsimp [tcEmbV]; omega⟩, ?_⟩
      ext; dsimp [tcEmbV]; omega
    · refine ⟨tcEmbX N p, Finset.mem_filter.mpr ⟨h, by dsimp [tcEmbX]; omega⟩, ?_⟩
      ext; dsimp [tcEmbX]; omega
  let BPath := Finset.univ.filter fun π : Fin 3 → Fin m => ∃ r : Fin 3, π r ∈ S
  let BA := Finset.univ.filter fun π : Fin 3 → Fin m =>
    Function.Injective π ∧
    ((allZeroLeaf t).dnfs 0).eval (tcA0 N π) = true ∧
    ((allZeroLeaf t).dnfs 0).eval (tcA1 N π) = false
  let BB := Finset.univ.filter fun π : Fin 3 → Fin m =>
    Function.Injective π ∧
    ((allZeroLeaf t).dnfs 0).eval (tcB0 N π) = true ∧
    ((allZeroLeaf t).dnfs 0).eval (tcB1 N π) = false
  have hsub : (Finset.univ.filter fun π : Fin 3 → Fin m =>
      Function.Injective π ∧ ¬ tcGood t π) ⊆
      BPath ∪ (BA ∪ BB) := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      BPath, BA, BB, not_or, not_exists, not_and] at hnot
    apply hπ.2
    refine ⟨fun h => hnot.1 0 (hhit_mem _ (Or.inl h)),
      fun h => hnot.1 1 (hhit_mem _ (Or.inr (Or.inl h))),
      fun h => hnot.1 2 (hhit_mem _ (Or.inr (Or.inr h))),
      fun h => Bool.eq_true_of_not_eq_false (hnot.2.1 hπ.1 h),
      fun h => Bool.eq_true_of_not_eq_false (hnot.2.2 hπ.1 h)⟩
  have hBPath : BPath.card ≤ 3 * t.depth * m ^ 2 := by
    have h1 := card_hits_finset_le 3 m S
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS_card))
  have hBA : BA.card ≤ npOracleDTreeMaxWidth t * m ^ 2 := by
    have h1 := card_monotone_fail_le 3 m 2 (tcEmbX N) (tcEmbX_inj N) (tcA0 N) (tcA1 N)
      (fun π π' hne => by funext j; simp [tcA0, hne 0 (by decide)])
      (fun π _ j hj => by simp [tcA0, tcA1, hj])
      ((allZeroLeaf t).dnfs 0)
    exact h1.trans (Nat.mul_le_mul_right _
      ((NPOracleLeaf.dnfWidth_le_maxWidth (allZeroLeaf t) 0).trans (allZeroLeaf_maxWidth_le t)))
  have hBB : BB.card ≤ npOracleDTreeMaxWidth t * m ^ 2 := by
    have h1 := card_monotone_fail_le 3 m 2 (tcEmbX N) (tcEmbX_inj N) (tcB0 N) (tcB1 N)
      (fun π π' hne => by funext j; simp [tcB0, hne 1 (by decide)])
      (fun π _ j hj => by simp [tcB0, tcB1, hj])
      ((allZeroLeaf t).dnfs 0)
    exact h1.trans (Nat.mul_le_mul_right _
      ((NPOracleLeaf.dnfWidth_le_maxWidth (allZeroLeaf t) 0).trans (allZeroLeaf_maxWidth_le t)))
  have hcard := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hsum : 3 * t.depth * m ^ 2 + (npOracleDTreeMaxWidth t * m ^ 2 +
      npOracleDTreeMaxWidth t * m ^ 2) ≤ 3 * (t.depth + npOracleDTreeMaxWidth t) * m ^ 2 := by
    nlinarith
  exact hcard.trans ((Nat.add_le_add hBPath (Nat.add_le_add hBA hBB)).trans hsum)

private theorem tc_eval_allZero {N : ℕ} {β : Type*} (t : NPOracleDTree (Fin N) 1 β)
    {π : Fin 3 → Fin (N / 4)} (hU : tcEmbU N (π 0) ∉ allZeroPath t)
    (hV : tcEmbV N (π 1) ∉ allZeroPath t) (hX : tcEmbX N (π 2) ∉ allZeroPath t) :
    let leaf := allZeroLeaf t
    npOracleDTreeEval t (tcA0 N π) = leaf.out (fun _ => (leaf.dnfs 0).eval (tcA0 N π)) ∧
    npOracleDTreeEval t (tcA1 N π) = leaf.out (fun _ => (leaf.dnfs 0).eval (tcA1 N π)) ∧
    npOracleDTreeEval t (tcB0 N π) = leaf.out (fun _ => (leaf.dnfs 0).eval (tcB0 N π)) ∧
    npOracleDTreeEval t (tcB1 N π) = leaf.out (fun _ => (leaf.dnfs 0).eval (tcB1 N π)) := by
  intro leaf
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [npOracleDTreeEval_eq, eval_eq_allZeroLeaf_of_false t]
  · simp only [leaf, NPOracleLeaf.eval_eq]; congr 1; funext i; fin_cases i; rfl
  · intro j hj; simp only [tcA0, decide_eq_false_iff_not]; exact fun h => hU (h ▸ hj)
  · simp only [leaf, NPOracleLeaf.eval_eq]; congr 1; funext i; fin_cases i; rfl
  · intro j hj; simp only [tcA1, decide_eq_false_iff_not, not_or]
    exact ⟨fun h => hU (h ▸ hj), fun h => hX (h ▸ hj)⟩
  · simp only [leaf, NPOracleLeaf.eval_eq]; congr 1; funext i; fin_cases i; rfl
  · intro j hj; simp only [tcB0, decide_eq_false_iff_not]; exact fun h => hV (h ▸ hj)
  · simp only [leaf, NPOracleLeaf.eval_eq]; congr 1; funext i; fin_cases i; rfl
  · intro j hj; simp only [tcB1, decide_eq_false_iff_not, not_or]
    exact ⟨fun h => hV (h ▸ hj), fun h => hX (h ▸ hj)⟩

private theorem rp_leaf_bound (o0 o1 a0 a1 b0 b1 : Bool)
    (hMA : a0 = true → a1 = true) (hMB : b0 = true → b1 = true)
    (h0 : (if a0 then o1 else o0) = false) (h1 : (if b1 then o1 else o0) = false) :
    (if (if a1 then o1 else o0) = true then (1 : ℕ) else 0) +
    (if (if b0 then o1 else o0) = true then 1 else 0) ≤ 1 := by
  cases o0 <;> cases o1 <;> cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp_all

private theorem zpp_leaf_bound (o0 o1 : Option Bool) (a0 a1 b0 b1 : Bool)
    (hMA : a0 = true → a1 = true) (hMB : b0 = true → b1 = true)
    (hzA0 : (if a0 then o1 else o0) ≠ some true)
    (hzA1 : (if a1 then o1 else o0) ≠ some false)
    (hzB0 : (if b0 then o1 else o0) ≠ some false)
    (hzB1 : (if b1 then o1 else o0) ≠ some true) :
    (if (if a0 then o1 else o0).isSome then (1 : ℕ) else 0) +
    (if (if a1 then o1 else o0).isSome then 1 else 0) +
    (if (if b0 then o1 else o0).isSome then 1 else 0) +
    (if (if b1 then o1 else o0).isSome then 1 else 0) ≤ 1 := by
  revert hMA hMB hzA0 hzA1 hzB0 hzB1
  rcases o0 with _ | (_ | _) <;> rcases o1 with _ | (_ | _) <;>
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

private theorem tc_lb_of_score {N B : ℕ} {δ : ℝ} {β : Type*}
    (hB : 1 ≤ B) (hN : 144 ≤ N) (T : RandNPOracleDTree (Fin N) 1 β)
    (score : Fin T.size → (Fin 3 → Fin (N / 4)) → ℕ)
    (hlb : ∀ π : Fin 3 → Fin (N / 4), Function.Injective π →
      (1 + (B : ℝ) * δ) * (T.size : ℝ) ≤ ((∑ s : Fin T.size, score s π : ℕ) : ℝ))
    (hleB : ∀ s π, score s π ≤ B)
    (hgood : ∀ s π, tcGood (T.tree s) π → score s π ≤ 1) :
    δ * (N : ℝ) ≤ 60 * (T.cost : ℝ) := by
  classical
  by_cases hδ : δ ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ (Nat.cast_nonneg N)).trans (by positivity)
  push Not at hδ
  let m := N / 4
  have hm36 : 36 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  let Inj : Finset (Fin 3 → Fin m) := Finset.univ.filter fun π => Function.Injective π
  let Total : ℕ := ∑ π ∈ Inj, ∑ s : Fin T.size, score s π
  have hTotal_lb : (1 + (B : ℝ) * δ) * (T.size : ℝ) * (Inj.card : ℝ) ≤ (Total : ℝ) := by
    have hsum : ∑ _ ∈ Inj, (1 + (B : ℝ) * δ) * (T.size : ℝ) ≤
        ∑ π ∈ Inj, ((∑ s : Fin T.size, score s π : ℕ) : ℝ) :=
      Finset.sum_le_sum fun π hπ => hlb π (Finset.mem_filter.mp hπ).2
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    have hrhs : (∑ π ∈ Inj, ((∑ s : Fin T.size, score s π : ℕ) : ℝ)) = (Total : ℝ) := by
      dsimp only [Total]; push_cast; rfl
    rw [hrhs] at hsum; linarith
  have hTotal_ub : Total ≤ T.size * (Inj.card + 3 * B * T.cost * m ^ 2) := by
    rw [show Total = ∑ s : Fin T.size, ∑ π ∈ Inj, score s π from Finset.sum_comm]
    have hper_s : ∀ s : Fin T.size,
        (∑ π ∈ Inj, score s π) ≤ Inj.card + 3 * B * T.cost * m ^ 2 := by
      intro s
      have hpi : ∀ π ∈ Inj, score s π ≤ 1 + if tcGood (T.tree s) π then 0 else B := by
        intro π _
        by_cases hg : tcGood (T.tree s) π
        · rw [ite_eq_left_iff.mpr fun h => absurd hg h, add_zero]; exact hgood s π hg
        · rw [ite_eq_right_iff.mpr fun h => absurd h hg]; have := hleB s π; omega
      have hsum := Finset.sum_le_sum hpi
      conv_rhs at hsum => rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have hbad : (∑ π ∈ Inj, if tcGood (T.tree s) π then (0 : ℕ) else B) ≤
          3 * B * T.cost * m ^ 2 := by
        have h1 : (∑ π ∈ Inj, if tcGood (T.tree s) π then (0 : ℕ) else B) =
            B * (Inj.filter fun π => ¬ tcGood (T.tree s) π).card := by
          rw [Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ => by split_ifs <;> simp
        rw [h1]
        have hfilt : (Inj.filter fun π => ¬ tcGood (T.tree s) π) =
            Finset.univ.filter fun π : Fin 3 → Fin m =>
              Function.Injective π ∧ ¬ tcGood (T.tree s) π := by
          ext π; simp [Inj]
        rw [hfilt]
        have htc : (Finset.univ.filter fun π : Fin 3 → Fin m =>
            Function.Injective π ∧ ¬ tcGood (T.tree s) π).card ≤
            3 * ((T.tree s).depth + npOracleDTreeMaxWidth (T.tree s)) * m ^ 2 := by
          exact tc_bad_card_le (T.tree s)
        have hcost := T.tree_cost_le s
        calc B * (Finset.univ.filter fun π : Fin 3 → Fin m =>
                Function.Injective π ∧ ¬ tcGood (T.tree s) π).card
            ≤ B * (3 * ((T.tree s).depth + npOracleDTreeMaxWidth (T.tree s)) * m ^ 2) :=
              Nat.mul_le_mul_left B htc
          _ = 3 * B * ((T.tree s).depth + npOracleDTreeMaxWidth (T.tree s)) * m ^ 2 := by ring
          _ ≤ 3 * B * T.cost * m ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (3 * B) hcost)
      omega
    calc ∑ s : Fin T.size, ∑ π ∈ Inj, score s π
        ≤ ∑ _ : Fin T.size, (Inj.card + 3 * B * T.cost * m ^ 2) :=
          Finset.sum_le_sum fun s _ => hper_s s
      _ = T.size * (Inj.card + 3 * B * T.cost * m ^ 2) := by simp
  have hInj_ge : m ^ 3 ≤ 2 * Inj.card := by
    have hnot : (Finset.univ.filter fun π : Fin 3 → Fin m => ¬ Function.Injective π).card ≤
        9 * m ^ 2 := card_not_injective_le 3 m
    have hpart : Inj.card + (Finset.univ.filter fun π : Fin 3 → Fin m =>
        ¬ Function.Injective π).card = m ^ 3 := by
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 3 → Fin m))) (fun π => Function.Injective π)
      simpa only [Inj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this
    have hpow : m ^ 3 = m * m ^ 2 := by ring
    nlinarith
  have hTotal_ubR : (Total : ℝ) ≤
      (T.size : ℝ) * ((Inj.card : ℝ) + 3 * (B : ℝ) * (T.cost : ℝ) * (m : ℝ) ^ 2) := by
    exact_mod_cast hTotal_ub
  have htrans := hTotal_lb.trans hTotal_ubR
  have hsz_pos : (0 : ℝ) < (T.size : ℝ) := Nat.cast_pos.mpr T.size_pos
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hInj_geR : (m : ℝ) ^ 3 ≤ 2 * (Inj.card : ℝ) := by exact_mod_cast hInj_ge
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hN_le : (N : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast (by omega : N ≤ 5 * m)
  generalize (Inj.card : ℝ) = cInj at htrans hInj_geR
  generalize (T.size : ℝ) = sz at htrans hsz_pos
  generalize (T.cost : ℝ) = tc at htrans ⊢
  generalize (m : ℝ) = mr at htrans hInj_geR hm_posR hN_le
  have hcomb : sz * ((B : ℝ) * δ * cInj) ≤ sz * (3 * (B : ℝ) * tc * mr ^ 2) := by linarith
  have hstep1 : (B : ℝ) * (δ * cInj) ≤ (B : ℝ) * (3 * tc * mr ^ 2) := by
    have := le_of_mul_le_mul_left hcomb hsz_pos; linarith
  have hstep1' : δ * cInj ≤ 3 * tc * mr ^ 2 := le_of_mul_le_mul_left hstep1 hB_pos
  have hm2_pos : (0 : ℝ) < mr ^ 2 := pow_pos hm_posR 2
  have hstep2 : δ * mr ≤ 6 * tc := by
    have h1 : mr ^ 2 * (δ * mr) ≤ mr ^ 2 * (6 * tc) := by nlinarith
    exact le_of_mul_le_mul_left h1 hm2_pos
  nlinarith

private theorem natToBits_prefix2_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j : ℕ) (b₀ b₁ : Bool) :
    [b₀, b₁] <+: natToBits ℓ j ↔
      (j % 2 == 1) = b₀ ∧ ((j / 2) % 2 == 1) = b₁ := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 2 := ⟨ℓ - 2, by omega⟩
  simp only [natToBits_succ, List.cons_prefix_cons, List.nil_prefix, and_true, eq_comm]

private theorem twoLadder2_prefixCountGe_iff (A : Set (List Bool)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (prefixCountGe A ℓ [false, false] 1 ↔ 1 ≤ twoLadderWtU (sliceOfOracle A ℓ)) ∧
    (prefixCountGe A ℓ [true, false] 1 ↔ 1 ≤ twoLadderWtX (sliceOfOracle A ℓ)) ∧
    (prefixCountGe A ℓ [false, true] 1 ↔ 1 ≤ twoLadderWtV (sliceOfOracle A ℓ)) := by
  classical
  have hgen : ∀ (b₀ b₁ : Bool) (rem : ℕ),
      (∀ n : ℕ, ((n % 2 == 1) = b₀ ∧ ((n / 2) % 2 == 1) = b₁) ↔ n % 4 = rem) →
      (Finset.univ.filter fun j : Fin (2 ^ ℓ) =>
        [b₀, b₁] <+: natToBits ℓ j.val ∧ natToBits ℓ j.val ∈ A) =
      (Finset.univ.filter fun j : Fin (2 ^ ℓ) =>
        j.val % 4 = rem ∧ sliceOfOracle A ℓ j = true) := by
    intro b₀ b₁ rem hiff
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceOfOracle_eq_true_iff,
      natToBits_prefix2_iff hℓ, hiff]
  refine ⟨?_, ?_, ?_⟩
  · rw [prefixCountGe_iff, twoLadderWtU_eq, hgen false false 0]
    intro n
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;>
      simp [h, show n % 2 = (n % 4) % 2 by omega, show (n / 2) % 2 = (n % 4) / 2 by omega]
  · rw [prefixCountGe_iff, twoLadderWtX_eq, hgen true false 1]
    intro n
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;>
      simp [h, show n % 2 = (n % 4) % 2 by omega, show (n / 2) % 2 = (n % 4) / 2 by omega]
  · rw [prefixCountGe_iff, twoLadderWtV_eq, hgen false true 2]
    intro n
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;>
      simp [h, show n % 2 = (n % 4) % 2 by omega, show (n / 2) % 2 = (n % 4) / 2 by omega]

private theorem twoLadder2_nil_not_mem (A : Set (List Bool)) :
    ([] : List Bool) ∉ unarySliceLang A (twoLadderFn 2) := by
  rw [show ([] : List Bool) = List.replicate 0 true from rfl, replicate_mem_unarySliceLang_iff,
    twoLadderFn_val_eq, decide_eq_true_eq]
  have hV : twoLadderWtV (sliceOfOracle A 0) = 0 := by
    rw [twoLadderWtV_eq, Finset.card_eq_zero]; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := j.isLt; omega
  have hX : twoLadderWtX (sliceOfOracle A 0) = 0 := by
    rw [twoLadderWtX_eq, Finset.card_eq_zero]; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := j.isLt; omega
  omega

private theorem twoLadder2_len1_iff (A : Set (List Bool))
    (hdom : sliceOfOracle A 1 ∈ (twoLadderFn 2 (2 ^ 1)).dom) :
    ([true] : List Bool) ∈ unarySliceLang A (twoLadderFn 2) ↔
      encPrefixWeightQuery ([true], (([true], 1), ([], 0)), (([true], 1), ([], 0))) ∈
        prefixWeightNP A 1 := by
  classical
  rw [show ([true] : List Bool) = List.replicate 1 true from rfl,
    replicate_mem_unarySliceLang_iff, encPrefixWeightQuery_mem_prefixWeightNP_iff,
    prefixWeightHolds_iff, or_self, prefixClauseHolds_iff, twoLadderFn_val_eq,
    decide_eq_true_eq]
  rw [mem_twoLadderFn_dom_iff] at hdom
  obtain ⟨r₀, hr₀, hUV, hX, hY⟩ := hdom
  have hV0 : twoLadderWtV (sliceOfOracle A 1) = 0 := by
    rw [twoLadderWtV_eq, Finset.card_eq_zero]; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := j.isLt; omega
  have hY0 : twoLadderWtY (sliceOfOracle A 1) = 0 := by
    rw [twoLadderWtY_eq, Finset.card_eq_zero]; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := j.isLt; omega
  have hU1 : twoLadderWtU (sliceOfOracle A 1) = 1 := by
    rcases hUV with ⟨hU, _⟩ | ⟨_, hV⟩ <;> omega
  have hpref : prefixCountGe A 1 [true] 1 ↔ 1 ≤ twoLadderWtX (sliceOfOracle A 1) := by
    rw [prefixCountGe_iff, twoLadderWtX_eq]
    suffices hset : (Finset.univ.filter fun j : Fin (2 ^ 1) =>
        [true] <+: natToBits 1 j.val ∧ natToBits 1 j.val ∈ A) =
      (Finset.univ.filter fun j : Fin (2 ^ 1) =>
        j.val % 4 = 1 ∧ sliceOfOracle A 1 j = true) by rw [hset]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceOfOracle_eq_true_iff]
    have hj := j.isLt
    have hcas : j.val = 0 ∨ j.val = 1 := by omega
    rcases hcas with hj0 | hj1
    · simp [hj0, natToBits_succ, natToBits_zero]
    · simp [hj1, natToBits_succ, natToBits_zero]
  change (twoLadderWtU (sliceOfOracle A 1) = 1 ∧
      twoLadderWtX (sliceOfOracle A 1) = twoLadderWtY (sliceOfOracle A 1) + 1 ∨
    twoLadderWtV (sliceOfOracle A 1) = 1 ∧
      twoLadderWtX (sliceOfOracle A 1) = twoLadderWtY (sliceOfOracle A 1)) ↔
    (1 ≤ 1 ∧ 0 ≤ 1 ∧ prefixCountGe A 1 [true] 1 ∧ prefixCountGe A 1 [] 0)
  rw [hpref, hU1, hV0, hY0]
  have hXle : twoLadderWtX (sliceOfOracle A 1) ≤ 1 := by omega
  constructor
  · intro hx; exact ⟨le_rfl, Nat.zero_le 1, by omega, prefixCountGe_zero A 1 []⟩
  · intro hc; left; exact ⟨rfl, by omega⟩

private theorem computableInPolyTime_snd_getD (k : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => p.2.getD k false)
      (encPair encBits encBits) encBool := by
  have hp2 : ComputableInPolyTime Prod.snd (encPair encBits encBits) encBits :=
    ComputableInPolyTime.snd _ _
  have hdrop := ComputableInPolyTime.bitsDropWithInput hp2 (ComputableInPolyTime.const k)
  have htake := ComputableInPolyTime.bitsTakeWithInput hdrop (ComputableInPolyTime.const 1)
  have hbeq : ComputableInPolyTime
      (fun p : List Bool × List Bool => !((p.2.drop k).take 1 != [true]))
      (encPair encBits encBits) encBool :=
    (ComputableInPolyTime.of_finite Bool.not).comp
      (ComputableInPolyTime.bne htake (ComputableInPolyTime.const [true]))
  convert hbeq using 1
  funext ⟨_, s⟩
  dsimp only
  by_cases hk : k < s.length
  · have h1 : (s.drop k).take 1 = [s[k]] := by
      refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    cases s[k] <;> rfl
  · have h1 : (s.drop k).take 1 = [] := by
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-! ### Theorem 3 Separation: `RP_{1/2}^{NP[1]} ⊈ RP_{>1/2}^{NP[1]}` -/

/-- Decision-tree upper bound for **Theorem 3**: `RP_{1/2}^{NP[1]dt}(twoLadderFn 2 N) ≤ 2`. -/
theorem twoLadder2_rp_ub (N : ℕ) :
    rpNPdtCost 1 (1 / 2) (twoLadderFn 2 N) ≤ (2 : ℕ) := by
  let SU : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val % 4 = 0
  let SX : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val % 4 = 1
  have hSU : ∀ α : Fin N → Bool, (SU.filter fun j => α j = true).card = twoLadderWtU α := by
    intro α; rw [twoLadderWtU_eq]; congr 1; ext j; simp [SU]
  have hSX : ∀ α : Fin N → Bool, (SX.filter fun j => α j = true).card = twoLadderWtX α := by
    intro α; rw [twoLadderWtX_eq]; congr 1; ext j; simp [SX]
  let φ0 : DNF (Fin N) := andDNF (thresholdDNF SU 1) (thresholdDNF SX 1)
  let φ1 : DNF (Fin N) := thresholdDNF SU 1 ++ thresholdDNF SX 1
  have heval0 : ∀ α : Fin N → Bool,
      φ0.eval α = decide (1 ≤ twoLadderWtU α ∧ 1 ≤ twoLadderWtX α) := by
    intro α
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [φ0, eval_andDNF, Bool.and_eq_true, eval_thresholdDNF_iff, hSU, hSX]
  have heval1 : ∀ α : Fin N → Bool,
      φ1.eval α = decide (1 ≤ twoLadderWtU α ∨ 1 ≤ twoLadderWtX α) := by
    intro α
    rw [Bool.eq_iff_iff, decide_eq_true_eq, DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨t, ht, he⟩
      rcases List.mem_append.mp ht with h1 | h2
      · left; rw [← hSU, ← eval_thresholdDNF_iff, DNF.eval_eq_true_iff]; exact ⟨t, h1, he⟩
      · right; rw [← hSX, ← eval_thresholdDNF_iff, DNF.eval_eq_true_iff]; exact ⟨t, h2, he⟩
    · rintro (h1 | h2)
      · rw [← hSU, ← eval_thresholdDNF_iff, DNF.eval_eq_true_iff] at h1
        obtain ⟨t, ht, he⟩ := h1; exact ⟨t, List.mem_append_left _ ht, he⟩
      · rw [← hSX, ← eval_thresholdDNF_iff, DNF.eval_eq_true_iff] at h2
        obtain ⟨t, ht, he⟩ := h2; exact ⟨t, List.mem_append_right _ ht, he⟩
  let T : RandNPOracleDTree (Fin N) 1 Bool :=
    { size := 2
      size_pos := by decide
      tree := fun s =>
        if s.val = 0 then .leaf ⟨fun _ => φ0, fun b => b 0⟩
        else .leaf ⟨fun _ => φ1, fun b => !b 0⟩ }
  have hcomp : T.ComputesRP (1 / 2) (twoLadderFn 2 N) := by
    intro α hα
    rw [mem_twoLadderFn_dom_iff] at hα
    obtain ⟨r, hr, hUV, hX, hY⟩ := hα
    constructor
    · intro hval s
      rw [twoLadderFn_val_eq, decide_eq_false_iff_not] at hval
      fin_cases s
      · simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
          ↓reduceIte, heval0, decide_eq_false_iff_not]
        rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> omega
      · simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
          one_ne_zero, ↓reduceIte, heval1, Bool.not_eq_false', decide_eq_true_eq]
        rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> omega
    · intro hval
      rw [twoLadderFn_val_eq, decide_eq_true_eq] at hval
      have hge1 : 1 ≤ (Finset.univ.filter fun s : Fin 2 =>
          npOracleDTreeEval (T.tree s) α = true).card := by
        rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩
        · refine Finset.card_pos.mpr ⟨⟨0, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
            ↓reduceIte, heval0, decide_eq_true_eq]
          omega
        · refine Finset.card_pos.mpr ⟨⟨1, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
            one_ne_zero, ↓reduceIte, heval1, Bool.not_eq_true', decide_eq_false_iff_not]
          omega
      change (1 : ℝ) / 2 * (2 : ℕ) ≤ _
      have hgeR : (1 : ℝ) ≤ ((Finset.univ.filter fun s : Fin 2 =>
          npOracleDTreeEval (T.tree s) α = true).card : ℝ) := by exact_mod_cast hge1
      push_cast; linarith
  have hcost : T.cost ≤ 2 := by
    have hh : T.height ≤ 0 := by
      rw [RandNPOracleDTree.height_le_iff]; intro s; fin_cases s <;> rfl
    have hw : T.maxWidth ≤ 2 := by
      rw [RandNPOracleDTree.maxWidth_le_iff]; intro s; fin_cases s
      · simp only [T, npOracleDTreeMaxWidth_leaf, NPOracleLeaf.maxWidth_le_iff, ↓reduceIte]
        intro _; exact (dnfWidth_andDNF_le _ _).trans
          (Nat.add_le_add (dnfWidth_thresholdDNF_le SU 1) (dnfWidth_thresholdDNF_le SX 1))
      · simp only [T, npOracleDTreeMaxWidth_leaf, NPOracleLeaf.maxWidth_le_iff, one_ne_zero,
          ↓reduceIte]
        intro _; rw [dnfWidth_le_iff]; intro t ht
        rcases List.mem_append.mp ht with h1 | h2
        · exact (length_le_dnfWidth h1).trans ((dnfWidth_thresholdDNF_le SU 1).trans (by decide))
        · exact (length_le_dnfWidth h2).trans ((dnfWidth_thresholdDNF_le SX 1).trans (by decide))
    rw [RandNPOracleDTree.cost_eq]; omega
  exact (rpNPdtCost_le T hcomp).trans (Nat.cast_le.mpr hcost)

/-- Decision-tree lower bound for **Theorem 3**: for `N ≥ 144`, every
`RP_{1/2 + δ}^{NP[1]}` decision tree for `twoLadderFn 2 N` has cost `Ω(δ N)`. -/
theorem twoLadder2_rp_lb {N : ℕ} {δ : ℝ} (hN : 144 ≤ N)
    (T : RandNPOracleDTree (Fin N) 1 Bool)
    (hT : T.ComputesRP (1 / 2 + δ) (twoLadderFn 2 N)) :
    δ * (N : ℝ) ≤ 60 * (T.cost : ℝ) := by
  classical
  refine tc_lb_of_score (B := 2) (by decide) hN T
    (fun s π =>
      (if npOracleDTreeEval (T.tree s) (tcA1 N π) = true then 1 else 0) +
      (if npOracleDTreeEval (T.tree s) (tcB0 N π) = true then 1 else 0)) ?_ ?_ ?_
  · intro π _
    have hdom := tc_four_dom π
    have h1 := (hT (tcA1 N π) hdom.2.1.1).2 hdom.2.1.2
    have h2 := (hT (tcB0 N π) hdom.2.2.1.1).2 hdom.2.2.1.2
    have hsum : (∑ s : Fin T.size,
        ((if npOracleDTreeEval (T.tree s) (tcA1 N π) = true then 1 else 0) +
         (if npOracleDTreeEval (T.tree s) (tcB0 N π) = true then 1 else 0))) =
        (Finset.univ.filter fun s => npOracleDTreeEval (T.tree s) (tcA1 N π) = true).card +
        (Finset.univ.filter fun s => npOracleDTreeEval (T.tree s) (tcB0 N π) = true).card := by
      rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
    rw [hsum]; push_cast; linarith
  · intro s π; split_ifs <;> omega
  · intro s π ⟨hU, hV, hX, hMA, hMB⟩
    let t := T.tree s
    let leaf := allZeroLeaf t
    have hdom := tc_four_dom π
    obtain ⟨hevA0, hevA1, hevB0, hevB1⟩ := tc_eval_allZero t hU hV hX
    have hA0f : leaf.out (fun _ => (leaf.dnfs 0).eval (tcA0 N π)) = false := by
      rw [← hevA0]; exact (hT (tcA0 N π) hdom.1.1).1 hdom.1.2 s
    have hB1f : leaf.out (fun _ => (leaf.dnfs 0).eval (tcB1 N π)) = false := by
      rw [← hevB1]; exact (hT (tcB1 N π) hdom.2.2.2.1).1 hdom.2.2.2.2 s
    have hout_eq : ∀ b : Bool, leaf.out (fun _ => b) =
        if b then leaf.out (fun _ => true) else leaf.out (fun _ => false) := by
      intro b; cases b <;> rfl
    rw [hevA1, hevB0, hout_eq ((leaf.dnfs 0).eval (tcA1 N π)),
      hout_eq ((leaf.dnfs 0).eval (tcB0 N π))]
    rw [hout_eq ((leaf.dnfs 0).eval (tcA0 N π))] at hA0f
    rw [hout_eq ((leaf.dnfs 0).eval (tcB1 N π))] at hB1f
    dsimp only [leaf, t] at hA0f hB1f ⊢
    exact rp_leaf_bound ((allZeroLeaf (T.tree s)).out (fun _ => false))
      ((allZeroLeaf (T.tree s)).out (fun _ => true)) _ _ _ _ hMA hMB hA0f hB1f

/-- **Theorem 3 (Decision-Tree Separation)** (Watson, ICALP 2019):
`RP_{1/2}^{NP[1]dt} ⊈ RP_{>1/2}^{NP[1]dt}`. -/
theorem theorem3_dt_sep :
    ¬ (RPNPdt 1 (fun _ => 1 / 2) ⊆ RPNPdtAbove 1 (1 / 2)) := by
  intro hsub
  have hmem : twoLadderFn 2 ∈ RPNPdt 1 (fun _ => 1 / 2) := by
    rw [mem_RPNPdt_iff]
    refine ⟨1, 2, fun N hN => ?_⟩
    have hlog : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
    exact (twoLadder2_rp_ub N).trans (Nat.cast_le.mpr (by simp; omega))
  have habove := hsub hmem
  rw [mem_RPNPdtAbove_iff] at habove
  obtain ⟨c, N₀, hdt⟩ := habove
  rw [mem_RPNPdt_iff] at hdt
  obtain ⟨C, N₁, hbound⟩ := hdt
  obtain ⟨ℓ, hℓge, hℓgt⟩ := exists_large_two_pow_gt_deg 60 C c (max (max N₀ N₁) 144)
  let N := 2 ^ ℓ
  have hℓ_ge0 : max (max N₀ N₁) 144 ≤ ℓ := (le_max_left _ _).trans hℓge
  have hℓ2 : 2 ≤ ℓ := (le_max_right _ _).trans hℓge
  have h2ge : ℓ ≤ N := le_of_lt Nat.lt_two_pow_self
  have hN0 : N₀ ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans hℓ_ge0)).trans h2ge
  have hN1 : N₁ ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans hℓ_ge0)).trans h2ge
  have hN144 : 144 ≤ N := ((le_max_right _ _).trans hℓ_ge0).trans h2ge
  have hlogN : Nat.log 2 N = ℓ := Nat.log_pow (by decide) ℓ
  have hcost := hbound N hN1
  have hnotlt : ¬ N < N₀ := by omega
  simp only [hnotlt, ↓reduceIte, hlogN] at hcost
  have hlb : (((ℓ + 1) ^ C + 1 : ℕ) : ℕ∞) ≤
      rpNPdtCost 1 (1 / 2 + ((ℓ : ℝ) ^ c)⁻¹) (twoLadderFn 2 N) := by
    refine le_rpNPdtCost fun T hT => ?_
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlb0 := twoLadder2_rp_lb hN144 T hT
    have hpos : (0 : ℝ) < (ℓ : ℝ) ^ c := by positivity
    have hmul := mul_le_mul_of_nonneg_right hlb0 (le_of_lt hpos)
    rw [mul_comm (((ℓ : ℝ) ^ c)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at hmul
    have hle_nat : N ≤ 60 * T.cost * ℓ ^ c := by exact_mod_cast hmul
    by_contra hlt
    have hTle : T.cost ≤ (ℓ + 1) ^ C := by omega
    have hle_big : 60 * T.cost * ℓ ^ c ≤ 60 * ((ℓ + 1) ^ C + 1) * (ℓ ^ c + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 60 (hTle.trans (Nat.le_succ _))) (Nat.le_succ _)
    omega
  have hle_nat := Nat.cast_le.mp (hlb.trans hcost)
  omega

/-- If every oracle slice lies in `(twoLadderFn 2 (2 ^ ℓ)).dom`, then
`unarySliceLang A (twoLadderFn 2) ∈ RP_{1/2}^{NP[1], A}`. -/
private theorem unarySliceLang_twoLadder2_mem_RPNP (A : Set (List Bool))
    (hA : ∀ ℓ, sliceOfOracle A ℓ ∈ (twoLadderFn 2 (2 ^ ℓ)).dom) :
    unarySliceLang A (twoLadderFn 2) ∈ RPNPWithOracle A 1 (fun _ => 1 / 2) := by
  classical
  let r : Polynomial ℕ := Polynomial.C 1
  let L' : Set (List Bool) := prefixWeightNP A 1
  have hL' : L' ∈ NPWithOracle A encBits := prefixWeightNP_mem_NPWithOracle A 1
  let mkPlan (x : List Bool) (c₁ c₂ : PrefixClause) (out : (Fin 1 → Bool) → Bool) :
      QueryPlan 1 Bool :=
    (fun _ => encPrefixWeightQuery (x, c₁, c₂), out)
  let c0 : PrefixClause := (([false, false], 1), ([true, false], 1))
  let c1a : PrefixClause := (([false, false], 1), ([], 0))
  let c1b : PrefixClause := (([true, false], 1), ([], 0))
  let cLen1 : PrefixClause := (([true], 1), ([], 0))
  let M : List Bool × List Bool → QueryPlan 1 Bool := fun p =>
    if p.1 != List.replicate p.1.length true then (fun _ => [], fun _ => false)
    else if p.1.length == 0 then (fun _ => [], fun _ => false)
    else if p.1.length == 1 then mkPlan p.1 cLen1 cLen1 (fun a => a 0)
    else if p.2.getD 0 false then mkPlan p.1 c1a c1b (fun a => !a 0)
    else mkPlan p.1 c0 c0 (fun a => a 0)
  have hM : ComputableInPolyTimeWithOracle A M (encPair encBits encBits)
      (encQueryPlan 1 encBool) := by
    have hM_pure : ComputableInPolyTime M (encPair encBits encBits)
        (encQueryPlan 1 encBool) := by
      have hp1 : ComputableInPolyTime Prod.fst (encPair encBits encBits) encBits :=
        ComputableInPolyTime.fst _ _
      have hp2 : ComputableInPolyTime Prod.snd (encPair encBits encBits) encBits :=
        ComputableInPolyTime.snd _ _
      have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
          (encPair encBits encBits) encUnary := ComputableInPolyTime.length_bits.comp hp1
      have hmk : ∀ (d₁ d₂ : PrefixClause) (out : (Fin 1 → Bool) → Bool),
          ComputableInPolyTime (fun p : List Bool × List Bool => mkPlan p.1 d₁ d₂ out)
            (encPair encBits encBits) (encQueryPlan 1 encBool) := by
        intro d₁ d₂ out
        have hq : ComputableInPolyTime (fun p : List Bool × List Bool =>
            encPrefixWeightQuery (p.1, d₁, d₂)) (encPair encBits encBits) encBits :=
          ComputableInPolyTime.encoding_comp (hp1.prod (ComputableInPolyTime.const (d₁, d₂)))
        exact (ComputableInPolyTime.pi fun _ => hq).prod (ComputableInPolyTime.const out)
      have hne_rep : ComputableInPolyTime
          (fun p : List Bool × List Bool => p.1 != List.replicate p.1.length true)
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.bne hp1 ((ComputableInPolyTime.bitsReplicate true).comp hlen)
      have hlen0 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length == 0)
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 0)
      have hlen1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length == 1)
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 1)
      have hbit0 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.getD 0 false)
          (encPair encBits encBits) encBool := computableInPolyTime_snd_getD 0
      exact ComputableInPolyTime.ite' hne_rep
        (ComputableInPolyTime.const (fun _ => [], fun _ => false))
        (ComputableInPolyTime.ite' hlen0
          (ComputableInPolyTime.const (fun _ => [], fun _ => false))
          (ComputableInPolyTime.ite' hlen1
            (hmk cLen1 cLen1 (fun a => a 0))
            (ComputableInPolyTime.ite' hbit0
              (hmk c1a c1b (fun a => !a 0))
              (hmk c0 c0 (fun a => a 0)))))
    exact hM_pure.computableInPolyTimeWithOracle A
  rw [mem_RPNPWithOracle_iff]
  refine ⟨r, M, L', hM, hL', fun x => ?_⟩
  by_cases hrep : x ≠ List.replicate x.length true
  · have hne : (x != List.replicate x.length true) = true := bne_iff_ne.mpr hrep
    have hnotmem : x ∉ unarySliceLang A (twoLadderFn 2) := fun hm =>
      hrep ((mem_unarySliceLang_iff A (twoLadderFn 2) x).mp hm).1
    refine ⟨fun _ s => by simp only [M, hne, ↓reduceIte, evalQueryPlan_eq L'],
      fun hm => absurd hm hnotmem⟩
  · push Not at hrep
    by_cases h0 : x.length = 0
    · have hnil : x = [] := List.length_eq_zero_iff.mp h0
      subst hnil
      refine ⟨fun _ s => by simp only [M, List.length_nil, List.replicate_zero, bne_self_eq_false,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalQueryPlan_eq L'],
        fun hm => absurd hm (twoLadder2_nil_not_mem A)⟩
    · by_cases h1 : x.length = 1
      · have hx1 : x = [true] := by
          have := hrep; rw [h1] at this; exact this
        subst hx1
        have hmem_iff := twoLadder2_len1_iff A (hA 1)
        have hev : ∀ s : BitString (r.eval 1),
            evalQueryPlan L' (M ([true], List.ofFn s)) =
              decide (([true] : List Bool) ∈ unarySliceLang A (twoLadderFn 2)) := by
          intro s
          simp only [M, mkPlan, List.length_singleton, List.replicate_one, bne_self_eq_false,
            beq_self_eq_true, show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            evalQueryPlan_eq L']
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact hmem_iff.symm
        constructor
        · intro hnm s; rw [hev s, decide_eq_false hnm]
        · intro hm
          have hall : acceptCount (fun p => evalQueryPlan L' (M p)) [true] (r.eval 1) =
              2 ^ (r.eval 1) := by
            rw [acceptCount]
            have hfilt : (Finset.univ.filter fun s : BitString (r.eval 1) =>
                evalQueryPlan L' (M ([true], List.ofFn s)) = true) = Finset.univ := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hev s,
                decide_eq_true hm]
            rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          rw [List.length_singleton, hall, Nat.cast_pow, Nat.cast_ofNat]
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval 1) by positivity]
      · -- General case `ℓ = x.length ≥ 2`: exact 1-coin protocol!
        let ℓ := x.length
        have hℓ2 : 2 ≤ ℓ := by omega
        have hx_eq : x = List.replicate ℓ true := hrep
        let α := sliceOfOracle A ℓ
        have hdom : α ∈ (twoLadderFn 2 (2 ^ ℓ)).dom := hA ℓ
        rw [mem_twoLadderFn_dom_iff] at hdom
        obtain ⟨r₀, hr₀, hUV, hX, hY⟩ := hdom
        have ⟨hU_iff, hX_iff, _⟩ := twoLadder2_prefixCountGe_iff A hℓ2
        have hmemL : x ∈ unarySliceLang A (twoLadderFn 2) ↔
            (twoLadderFn 2 (2 ^ ℓ)).val α = true := by
          conv_lhs => rw [hx_eq]
          exact replicate_mem_unarySliceLang_iff A (twoLadderFn 2) ℓ
        have hne_rep : (x != List.replicate x.length true) = false := bne_eq_false_iff_eq.mpr hx_eq
        have hlen0 : (x.length == 0) = false := beq_false_of_ne (by omega)
        have hlen1 : (x.length == 1) = false := beq_false_of_ne (by omega)
        have hget0 : ∀ s : BitString (r.eval ℓ),
            (List.ofFn s).getD 0 false = s ⟨0, by simp [r]⟩ := by
          intro s
          have hlt : 0 < (List.ofFn s).length := by simp [r]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
            List.getElem_ofFn]
        have hev_false : ∀ s : BitString (r.eval ℓ), s ⟨0, by simp [r]⟩ = false →
            evalQueryPlan L' (M (x, List.ofFn s)) =
              decide (1 ≤ twoLadderWtU α ∧ 1 ≤ twoLadderWtX α) := by
          intro s hs0
          have hget : (List.ofFn s).getD 0 false = false := by rw [hget0, hs0]
          simp only [M, mkPlan, hne_rep, hlen0, hlen1, hget, Bool.false_eq_true, ↓reduceIte,
            evalQueryPlan_eq L']
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
            encPrefixWeightQuery_mem_prefixWeightNP_iff, prefixWeightHolds_iff, or_self,
            prefixClauseHolds_iff]
          dsimp only [c0]
          change (1 ≤ 1 ∧ 1 ≤ 1 ∧ prefixCountGe A ℓ [false, false] 1 ∧
            prefixCountGe A ℓ [true, false] 1) ↔ _
          rw [hU_iff, hX_iff]
          exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨le_rfl, le_rfl, h.1, h.2⟩⟩
        have hev_true : ∀ s : BitString (r.eval ℓ), s ⟨0, by simp [r]⟩ = true →
            evalQueryPlan L' (M (x, List.ofFn s)) =
              !(decide (1 ≤ twoLadderWtU α ∨ 1 ≤ twoLadderWtX α)) := by
          intro s hs0
          have hget : (List.ofFn s).getD 0 false = true := by rw [hget0, hs0]
          simp only [M, mkPlan, hne_rep, hlen0, hlen1, hget, Bool.false_eq_true, ↓reduceIte,
            evalQueryPlan_eq L']
          congr 1
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
            encPrefixWeightQuery_mem_prefixWeightNP_iff, prefixWeightHolds_iff,
            prefixClauseHolds_iff, prefixClauseHolds_iff]
          dsimp only [c1a, c1b]
          change ((1 ≤ 1 ∧ 0 ≤ 1 ∧ prefixCountGe A ℓ [false, false] 1 ∧ prefixCountGe A ℓ [] 0) ∨
            (1 ≤ 1 ∧ 0 ≤ 1 ∧ prefixCountGe A ℓ [true, false] 1 ∧ prefixCountGe A ℓ [] 0)) ↔ _
          rw [hU_iff, hX_iff]
          have h0p := prefixCountGe_zero A ℓ []
          exact ⟨fun h => h.elim (fun h1 => Or.inl h1.2.2.1) (fun h2 => Or.inr h2.2.2.1),
            fun h => h.elim (fun h1 => Or.inl ⟨le_rfl, Nat.zero_le 1, h1, h0p⟩)
              (fun h2 => Or.inr ⟨le_rfl, Nat.zero_le 1, h2, h0p⟩)⟩
        constructor
        · intro hnm s
          have hval : (twoLadderFn 2 (2 ^ ℓ)).val α = false :=
            Bool.eq_false_iff.mpr fun ht => hnm (hmemL.mpr ht)
          rw [twoLadderFn_val_eq, decide_eq_false_iff_not] at hval
          cases hs0 : s ⟨0, by simp [r]⟩
          · rw [hev_false s hs0, decide_eq_false_iff_not]
            rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> omega
          · rw [hev_true s hs0, Bool.not_eq_false', decide_eq_true_eq]
            rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> omega
        · intro hm
          have hval := hmemL.mp hm
          rw [twoLadderFn_val_eq, decide_eq_true_eq] at hval
          have hge1 : 1 ≤ acceptCount (fun p => evalQueryPlan L' (M p)) x (r.eval ℓ) := by
            rw [acceptCount]
            rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩
            · refine Finset.card_pos.mpr ⟨fun _ => false, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hev_false _ rfl, decide_eq_true_eq]; omega
            · refine Finset.card_pos.mpr ⟨fun _ => true, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hev_true _ rfl, Bool.not_eq_true', decide_eq_false_iff_not]; omega
          have hr1 : r.eval ℓ = 1 := by simp [r]
          change (1 : ℝ) / 2 * (2 : ℝ) ^ (r.eval ℓ) ≤ _
          rw [hr1, pow_one]; rw [hr1] at hge1
          have : (1 : ℝ) ≤ (acceptCount (fun p => evalQueryPlan L' (M p)) x 1 : ℝ) := by
            exact_mod_cast hge1
          linarith

/-- **Theorem 3 (Relativized Oracle Separation)** (Watson, ICALP 2019):
there exists an oracle `A` such that `RP_{1/2}^{NP[1], A} ⊈ RP_{>1/2}^{NP[1], A}`. -/
theorem theorem3_relativized_sep :
    ∃ A : Set (List Bool),
      ¬ (RPNPWithOracle A 1 (fun _ => 1 / 2) ⊆ RPNPAboveWithOracle A 1 (1 / 2)) := by
  obtain ⟨A, hAdom, hnotAbove⟩ := exists_oracle_not_mem_RPNPAbove (q := 1) (ε := 1 / 2)
    (twoLadderFn 2) (fun ℓ => twoLadderDefault (2 ^ ℓ))
    (fun ℓ => twoLadderDefault_mem_dom (by decide) Nat.one_le_two_pow)
    fun P cAdv N₀ => by
      obtain ⟨ℓ, hℓge, hℓgt⟩ := exists_large_two_pow_gt_poly P 60 cAdv (max (max N₀ 2) 144)
      have h2ge : ℓ ≤ 2 ^ ℓ := le_of_lt Nat.lt_two_pow_self
      have hn0 : N₀ ≤ ℓ := (le_max_left _ _).trans ((le_max_left _ _).trans hℓge)
      have hℓ2 : 2 ≤ ℓ := (le_max_right _ _).trans ((le_max_left _ _).trans hℓge)
      have hN144 : 144 ≤ 2 ^ ℓ := ((le_max_right _ _).trans hℓge).trans h2ge
      refine ⟨ℓ, hn0, fun T hTcost hTcomp => ?_⟩
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlb := twoLadder2_rp_lb hN144 T hTcomp
      have hpos : (0 : ℝ) < (ℓ : ℝ) ^ cAdv := by positivity
      have hmul := mul_le_mul_of_nonneg_right hlb (le_of_lt hpos)
      rw [mul_comm (((ℓ : ℝ) ^ cAdv)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos),
        mul_one] at hmul
      have hle_nat : 2 ^ ℓ ≤ 60 * T.cost * ℓ ^ cAdv := by exact_mod_cast hmul
      have hle_big : 60 * T.cost * ℓ ^ cAdv ≤ 60 * (P.eval ℓ + 1) * (ℓ ^ cAdv + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 60 (hTcost.trans (Nat.le_succ _))) (Nat.le_succ _)
      omega
  exact ⟨A, fun hsub => hnotAbove (hsub (unarySliceLang_twoLadder2_mem_RPNP A hAdom))⟩

/-! ### Theorem 2(iii) (`k = 4`): `ZPP_{1/4}^{NP[1]} ⊈ ZPP_{>1/4}^{NP[1]}` -/

/-- Decision-tree upper bound for **Theorem 2(iii)** (`k = 4`):
`ZPP_{1/4}^{NP[1]dt}(twoLadderFn 2 N) ≤ 2`. -/
theorem twoLadder2_zpp_ub (N : ℕ) :
    zppNPdtCost 1 (1 / 4) (twoLadderFn 2 N) ≤ (2 : ℕ) := by
  let SU : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val % 4 = 0
  let SX : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val % 4 = 1
  let SV : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val % 4 = 2
  have hSU : ∀ α : Fin N → Bool, (SU.filter fun j => α j = true).card = twoLadderWtU α := by
    intro α; rw [twoLadderWtU_eq]; congr 1; ext j; simp [SU]
  have hSX : ∀ α : Fin N → Bool, (SX.filter fun j => α j = true).card = twoLadderWtX α := by
    intro α; rw [twoLadderWtX_eq]; congr 1; ext j; simp [SX]
  have hSV : ∀ α : Fin N → Bool, (SV.filter fun j => α j = true).card = twoLadderWtV α := by
    intro α; rw [twoLadderWtV_eq]; congr 1; ext j; simp [SV]
  let φ0 : DNF (Fin N) := thresholdDNF SV 1 ++ thresholdDNF SX 1
  let φ1 : DNF (Fin N) := andDNF (thresholdDNF SU 1) (thresholdDNF SX 1)
  let φ2 : DNF (Fin N) := thresholdDNF SU 1 ++ thresholdDNF SX 1
  let φ3 : DNF (Fin N) := andDNF (thresholdDNF SV 1) (thresholdDNF SX 1)
  have hor : ∀ (S₁ S₂ : Finset (Fin N)) (α : Fin N → Bool),
      (thresholdDNF S₁ 1 ++ thresholdDNF S₂ 1).eval α =
        decide (1 ≤ (S₁.filter fun j => α j = true).card ∨
          1 ≤ (S₂.filter fun j => α j = true).card) := by
    intro S₁ S₂ α
    rw [Bool.eq_iff_iff, decide_eq_true_eq, DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨t, ht, he⟩
      rcases List.mem_append.mp ht with h1 | h2
      · left; rw [← eval_thresholdDNF_iff, DNF.eval_eq_true_iff]; exact ⟨t, h1, he⟩
      · right; rw [← eval_thresholdDNF_iff, DNF.eval_eq_true_iff]; exact ⟨t, h2, he⟩
    · rintro (h1 | h2)
      · rw [← eval_thresholdDNF_iff, DNF.eval_eq_true_iff] at h1
        obtain ⟨t, ht, he⟩ := h1; exact ⟨t, List.mem_append_left _ ht, he⟩
      · rw [← eval_thresholdDNF_iff, DNF.eval_eq_true_iff] at h2
        obtain ⟨t, ht, he⟩ := h2; exact ⟨t, List.mem_append_right _ ht, he⟩
  have hev0 : ∀ α, φ0.eval α = decide (1 ≤ twoLadderWtV α ∨ 1 ≤ twoLadderWtX α) := fun α => by
    simpa only [hSV, hSX] using hor SV SX α
  have hev1 : ∀ α, φ1.eval α = decide (1 ≤ twoLadderWtU α ∧ 1 ≤ twoLadderWtX α) := fun α => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [φ1, eval_andDNF, Bool.and_eq_true, eval_thresholdDNF_iff, hSU, hSX]
  have hev2 : ∀ α, φ2.eval α = decide (1 ≤ twoLadderWtU α ∨ 1 ≤ twoLadderWtX α) := fun α => by
    simpa only [hSU, hSX] using hor SU SX α
  have hev3 : ∀ α, φ3.eval α = decide (1 ≤ twoLadderWtV α ∧ 1 ≤ twoLadderWtX α) := fun α => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [φ3, eval_andDNF, Bool.and_eq_true, eval_thresholdDNF_iff, hSV, hSX]
  let T : RandNPOracleDTree (Fin N) 1 (Option Bool) :=
    { size := 4
      size_pos := by decide
      tree := fun s =>
        if s.val = 0 then .leaf ⟨fun _ => φ0, fun b => if b 0 then none else some false⟩
        else if s.val = 1 then .leaf ⟨fun _ => φ1, fun b => if b 0 then some true else none⟩
        else if s.val = 2 then .leaf ⟨fun _ => φ2, fun b => if b 0 then none else some true⟩
        else .leaf ⟨fun _ => φ3, fun b => if b 0 then some false else none⟩ }
  have hcomp : T.ComputesZPP (1 / 4) (twoLadderFn 2 N) := by
    intro α hα
    rw [mem_twoLadderFn_dom_iff] at hα
    obtain ⟨r, hr, hUV, hX, hY⟩ := hα
    constructor
    · intro s b hs
      rw [twoLadderFn_val_eq]
      fin_cases s
      · simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
          ↓reduceIte, hev0] at hs
        cases hc : decide (1 ≤ twoLadderWtV α ∨ 1 ≤ twoLadderWtX α)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
          subst hs; rw [decide_eq_false_iff_not] at hc
          rw [eq_comm, decide_eq_false_iff_not]; rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> omega
        · simp [hc] at hs
      · simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
          one_ne_zero, ↓reduceIte, hev1] at hs
        cases hc : decide (1 ≤ twoLadderWtU α ∧ 1 ≤ twoLadderWtX α)
        · simp [hc] at hs
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hs
          subst hs; rw [decide_eq_true_eq] at hc
          rw [eq_comm, decide_eq_true_eq]; rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> omega
      · simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
          OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hev2] at hs
        cases hc : decide (1 ≤ twoLadderWtU α ∨ 1 ≤ twoLadderWtX α)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
          subst hs; rw [decide_eq_false_iff_not] at hc
          rw [eq_comm, decide_eq_true_eq]; rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> omega
        · simp [hc] at hs
      · simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
          OfNat.ofNat_ne_zero, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
          ↓reduceIte, hev3] at hs
        cases hc : decide (1 ≤ twoLadderWtV α ∧ 1 ≤ twoLadderWtX α)
        · simp [hc] at hs
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hs
          subst hs; rw [decide_eq_true_eq] at hc
          rw [eq_comm, decide_eq_false_iff_not]; rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> omega
    · have hge1 : 1 ≤ (Finset.univ.filter fun s : Fin 4 =>
          (npOracleDTreeEval (T.tree s) α).isSome).card := by
        rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩
        · have hr01 : r = 0 ∨ r = 1 := by omega
          rcases hr01 with rfl | rfl
          · refine Finset.card_pos.mpr
              ⟨⟨0, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
              ↓reduceIte, hev0]
            have : decide (1 ≤ twoLadderWtV α ∨ 1 ≤ twoLadderWtX α) = false := by
              rw [decide_eq_false_iff_not]; omega
            simp [this]
          · refine Finset.card_pos.mpr
              ⟨⟨1, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
              one_ne_zero, ↓reduceIte, hev1]
            have : decide (1 ≤ twoLadderWtU α ∧ 1 ≤ twoLadderWtX α) = true := by
              rw [decide_eq_true_eq]; omega
            simp [this]
        · have hr01 : r = 0 ∨ r = 1 := by omega
          rcases hr01 with rfl | rfl
          · refine Finset.card_pos.mpr
              ⟨⟨2, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
              OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hev2]
            have : decide (1 ≤ twoLadderWtU α ∨ 1 ≤ twoLadderWtX α) = false := by
              rw [decide_eq_false_iff_not]; omega
            simp [this]
          · refine Finset.card_pos.mpr
              ⟨⟨3, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
              OfNat.ofNat_ne_zero, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
              ↓reduceIte, hev3]
            have : decide (1 ≤ twoLadderWtV α ∧ 1 ≤ twoLadderWtX α) = true := by
              rw [decide_eq_true_eq]; omega
            simp [this]
      change (1 : ℝ) / 4 * (4 : ℕ) ≤ _
      have hgeR : (1 : ℝ) ≤ ((Finset.univ.filter fun s : Fin 4 =>
          (npOracleDTreeEval (T.tree s) α).isSome).card : ℝ) := by exact_mod_cast hge1
      push_cast; linarith
  have hcost : T.cost ≤ 2 := by
    have hh : T.height ≤ 0 := by
      rw [RandNPOracleDTree.height_le_iff]; intro s; fin_cases s <;> rfl
    have hw : T.maxWidth ≤ 2 := by
      rw [RandNPOracleDTree.maxWidth_le_iff]; intro s; fin_cases s
      · simp only [T, npOracleDTreeMaxWidth_leaf, NPOracleLeaf.maxWidth_le_iff, ↓reduceIte]
        intro _; rw [dnfWidth_le_iff]; intro t ht
        rcases List.mem_append.mp ht with h1 | h2
        · exact (length_le_dnfWidth h1).trans ((dnfWidth_thresholdDNF_le SV 1).trans (by decide))
        · exact (length_le_dnfWidth h2).trans ((dnfWidth_thresholdDNF_le SX 1).trans (by decide))
      · simp only [T, npOracleDTreeMaxWidth_leaf, NPOracleLeaf.maxWidth_le_iff, one_ne_zero,
          ↓reduceIte]
        intro _; exact (dnfWidth_andDNF_le _ _).trans
          (Nat.add_le_add (dnfWidth_thresholdDNF_le SU 1) (dnfWidth_thresholdDNF_le SX 1))
      · simp only [T, npOracleDTreeMaxWidth_leaf, NPOracleLeaf.maxWidth_le_iff, OfNat.ofNat_ne_zero,
          show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        intro _; rw [dnfWidth_le_iff]; intro t ht
        rcases List.mem_append.mp ht with h1 | h2
        · exact (length_le_dnfWidth h1).trans ((dnfWidth_thresholdDNF_le SU 1).trans (by decide))
        · exact (length_le_dnfWidth h2).trans ((dnfWidth_thresholdDNF_le SX 1).trans (by decide))
      · simp only [T, npOracleDTreeMaxWidth_leaf, NPOracleLeaf.maxWidth_le_iff,
          OfNat.ofNat_ne_zero, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
        intro _; exact (dnfWidth_andDNF_le _ _).trans
          (Nat.add_le_add (dnfWidth_thresholdDNF_le SV 1) (dnfWidth_thresholdDNF_le SX 1))
    rw [RandNPOracleDTree.cost_eq]; omega
  exact (zppNPdtCost_le T hcomp).trans (Nat.cast_le.mpr hcost)

/-- Decision-tree lower bound for **Theorem 2(iii)** (`k = 4`): for `δ > 0` and `N ≥ 144`, every
`ZPP_{1/4 + δ}^{NP[1]}` decision tree for `twoLadderFn 2 N` has cost `Ω(δ N)`. -/
theorem twoLadder2_zpp_lb {N : ℕ} {δ : ℝ} (hN : 144 ≤ N)
    (T : RandNPOracleDTree (Fin N) 1 (Option Bool))
    (hT : T.ComputesZPP (1 / 4 + δ) (twoLadderFn 2 N)) :
    δ * (N : ℝ) ≤ 60 * (T.cost : ℝ) := by
  classical
  refine tc_lb_of_score (B := 4) (by decide) hN T
    (fun s π =>
      (if (npOracleDTreeEval (T.tree s) (tcA0 N π)).isSome then 1 else 0) +
      (if (npOracleDTreeEval (T.tree s) (tcA1 N π)).isSome then 1 else 0) +
      (if (npOracleDTreeEval (T.tree s) (tcB0 N π)).isSome then 1 else 0) +
      (if (npOracleDTreeEval (T.tree s) (tcB1 N π)).isSome then 1 else 0)) ?_ ?_ ?_
  · intro π _
    have hdom := tc_four_dom π
    have h0 := (hT (tcA0 N π) hdom.1.1).2
    have h1 := (hT (tcA1 N π) hdom.2.1.1).2
    have h2 := (hT (tcB0 N π) hdom.2.2.1.1).2
    have h3 := (hT (tcB1 N π) hdom.2.2.2.1).2
    have hsum : (∑ s : Fin T.size,
        ((if (npOracleDTreeEval (T.tree s) (tcA0 N π)).isSome then 1 else 0) +
         (if (npOracleDTreeEval (T.tree s) (tcA1 N π)).isSome then 1 else 0) +
         (if (npOracleDTreeEval (T.tree s) (tcB0 N π)).isSome then 1 else 0) +
         (if (npOracleDTreeEval (T.tree s) (tcB1 N π)).isSome then 1 else 0))) =
        (Finset.univ.filter fun s => (npOracleDTreeEval (T.tree s) (tcA0 N π)).isSome).card +
        (Finset.univ.filter fun s => (npOracleDTreeEval (T.tree s) (tcA1 N π)).isSome).card +
        (Finset.univ.filter fun s => (npOracleDTreeEval (T.tree s) (tcB0 N π)).isSome).card +
        (Finset.univ.filter fun s => (npOracleDTreeEval (T.tree s) (tcB1 N π)).isSome).card := by
      simp only [Finset.sum_add_distrib, Finset.card_filter]
    rw [hsum]; push_cast; linarith
  · intro s π; split_ifs <;> omega
  · intro s π ⟨hU, hV, hX, hMA, hMB⟩
    let t := T.tree s
    let leaf := allZeroLeaf t
    have hdom := tc_four_dom π
    obtain ⟨hevA0, hevA1, hevB0, hevB1⟩ := tc_eval_allZero t hU hV hX
    have hzA0 : leaf.out (fun _ => (leaf.dnfs 0).eval (tcA0 N π)) ≠ some true := fun hb => by
      rw [← hevA0] at hb
      have := (hT (tcA0 N π) hdom.1.1).1 s true hb; rw [hdom.1.2] at this; cases this
    have hzA1 : leaf.out (fun _ => (leaf.dnfs 0).eval (tcA1 N π)) ≠ some false := fun hb => by
      rw [← hevA1] at hb
      have := (hT (tcA1 N π) hdom.2.1.1).1 s false hb; rw [hdom.2.1.2] at this; cases this
    have hzB0 : leaf.out (fun _ => (leaf.dnfs 0).eval (tcB0 N π)) ≠ some false := fun hb => by
      rw [← hevB0] at hb
      have := (hT (tcB0 N π) hdom.2.2.1.1).1 s false hb; rw [hdom.2.2.1.2] at this; cases this
    have hzB1 : leaf.out (fun _ => (leaf.dnfs 0).eval (tcB1 N π)) ≠ some true := fun hb => by
      rw [← hevB1] at hb
      have := (hT (tcB1 N π) hdom.2.2.2.1).1 s true hb; rw [hdom.2.2.2.2] at this; cases this
    have hout_eq : ∀ b : Bool, leaf.out (fun _ => b) =
        if b then leaf.out (fun _ => true) else leaf.out (fun _ => false) := by
      intro b; cases b <;> rfl
    rw [hevA0, hevA1, hevB0, hevB1, hout_eq ((leaf.dnfs 0).eval (tcA0 N π)),
      hout_eq ((leaf.dnfs 0).eval (tcA1 N π)), hout_eq ((leaf.dnfs 0).eval (tcB0 N π)),
      hout_eq ((leaf.dnfs 0).eval (tcB1 N π))]
    rw [hout_eq ((leaf.dnfs 0).eval (tcA0 N π))] at hzA0
    rw [hout_eq ((leaf.dnfs 0).eval (tcA1 N π))] at hzA1
    rw [hout_eq ((leaf.dnfs 0).eval (tcB0 N π))] at hzB0
    rw [hout_eq ((leaf.dnfs 0).eval (tcB1 N π))] at hzB1
    dsimp only [leaf, t] at hzA0 hzA1 hzB0 hzB1 ⊢
    exact zpp_leaf_bound ((allZeroLeaf (T.tree s)).out (fun _ => false))
      ((allZeroLeaf (T.tree s)).out (fun _ => true)) _ _ _ _ hMA hMB hzA0 hzA1 hzB0 hzB1

/-- **Theorem 2(iii) (`k = 4`, Decision-Tree Separation)** (Watson, ICALP 2019):
`ZPP_{1/4}^{NP[1]dt} ⊈ ZPP_{>1/4}^{NP[1]dt}`. -/
theorem theorem2_iii_k4_dt :
    ¬ (ZPPNPdt 1 (fun _ => 1 / 4) ⊆ ZPPNPdtAbove 1 (1 / 4)) := by
  intro hsub
  have hmem : twoLadderFn 2 ∈ ZPPNPdt 1 (fun _ => 1 / 4) := by
    rw [mem_ZPPNPdt_iff]
    refine ⟨1, 2, fun N hN => ?_⟩
    have hlog : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
    exact (twoLadder2_zpp_ub N).trans (Nat.cast_le.mpr (by simp; omega))
  have habove := hsub hmem
  rw [mem_ZPPNPdtAbove_iff] at habove
  obtain ⟨c, N₀, hdt⟩ := habove
  rw [mem_ZPPNPdt_iff] at hdt
  obtain ⟨C, N₁, hbound⟩ := hdt
  obtain ⟨ℓ, hℓge, hℓgt⟩ := exists_large_two_pow_gt_deg 60 C c (max (max N₀ N₁) 144)
  let N := 2 ^ ℓ
  have hℓ_ge0 : max (max N₀ N₁) 144 ≤ ℓ := (le_max_left _ _).trans hℓge
  have hℓ2 : 2 ≤ ℓ := (le_max_right _ _).trans hℓge
  have h2ge : ℓ ≤ N := le_of_lt Nat.lt_two_pow_self
  have hN0 : N₀ ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans hℓ_ge0)).trans h2ge
  have hN1 : N₁ ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans hℓ_ge0)).trans h2ge
  have hN144 : 144 ≤ N := ((le_max_right _ _).trans hℓ_ge0).trans h2ge
  have hlogN : Nat.log 2 N = ℓ := Nat.log_pow (by decide) ℓ
  have hcost := hbound N hN1
  have hnotlt : ¬ N < N₀ := by omega
  simp only [hnotlt, ↓reduceIte, hlogN] at hcost
  have hlb : (((ℓ + 1) ^ C + 1 : ℕ) : ℕ∞) ≤
      zppNPdtCost 1 (1 / 4 + ((ℓ : ℝ) ^ c)⁻¹) (twoLadderFn 2 N) := by
    refine le_zppNPdtCost fun T hT => ?_
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlb0 := twoLadder2_zpp_lb hN144 T hT
    have hpos : (0 : ℝ) < (ℓ : ℝ) ^ c := by positivity
    have hmul := mul_le_mul_of_nonneg_right hlb0 (le_of_lt hpos)
    rw [mul_comm (((ℓ : ℝ) ^ c)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at hmul
    have hle_nat : N ≤ 60 * T.cost * ℓ ^ c := by exact_mod_cast hmul
    by_contra hlt
    have hTle : T.cost ≤ (ℓ + 1) ^ C := by omega
    have hle_big : 60 * T.cost * ℓ ^ c ≤ 60 * ((ℓ + 1) ^ C + 1) * (ℓ ^ c + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 60 (hTle.trans (Nat.le_succ _))) (Nat.le_succ _)
    omega
  have hle_nat := Nat.cast_le.mp (hlb.trans hcost)
  omega

/-- If every oracle slice lies in `(twoLadderFn 2 (2 ^ ℓ)).dom`, then
`unarySliceLang A (twoLadderFn 2) ∈ ZPP_{1/4}^{NP[1], A}`. -/
private theorem unarySliceLang_twoLadder2_mem_ZPPNP (A : Set (List Bool))
    (hA : ∀ ℓ, sliceOfOracle A ℓ ∈ (twoLadderFn 2 (2 ^ ℓ)).dom) :
    unarySliceLang A (twoLadderFn 2) ∈ ZPPNPWithOracle A 1 (fun _ => 1 / 4) := by
  classical
  let r : Polynomial ℕ := Polynomial.C 2
  let L' : Set (List Bool) := prefixWeightNP A 1
  have hL' : L' ∈ NPWithOracle A encBits := prefixWeightNP_mem_NPWithOracle A 1
  let mkPlan (x : List Bool) (c₁ c₂ : PrefixClause) (out : (Fin 1 → Bool) → Option Bool) :
      QueryPlan 1 (Option Bool) :=
    (fun _ => encPrefixWeightQuery (x, c₁, c₂), out)
  let c0a : PrefixClause := (([false, true], 1), ([], 0))
  let c0b : PrefixClause := (([true, false], 1), ([], 0))
  let c1 : PrefixClause := (([false, false], 1), ([true, false], 1))
  let c2a : PrefixClause := (([false, false], 1), ([], 0))
  let c2b : PrefixClause := (([true, false], 1), ([], 0))
  let c3 : PrefixClause := (([false, true], 1), ([true, false], 1))
  let cLen1 : PrefixClause := (([true], 1), ([], 0))
  let M : List Bool × List Bool → QueryPlan 1 (Option Bool) := fun p =>
    if p.1 != List.replicate p.1.length true then (fun _ => [], fun _ => some false)
    else if p.1.length == 0 then (fun _ => [], fun _ => some false)
    else if p.1.length == 1 then mkPlan p.1 cLen1 cLen1 (fun a => some (a 0))
    else if p.2.getD 0 false then
      if p.2.getD 1 false then mkPlan p.1 c3 c3 (fun a => if a 0 then some false else none)
      else mkPlan p.1 c2a c2b (fun a => if a 0 then none else some true)
    else
      if p.2.getD 1 false then mkPlan p.1 c1 c1 (fun a => if a 0 then some true else none)
      else mkPlan p.1 c0a c0b (fun a => if a 0 then none else some false)
  have hM : ComputableInPolyTimeWithOracle A M (encPair encBits encBits)
      (encQueryPlan 1 (encOption encBool)) := by
    have hM_pure : ComputableInPolyTime M (encPair encBits encBits)
        (encQueryPlan 1 (encOption encBool)) := by
      have hp1 : ComputableInPolyTime Prod.fst (encPair encBits encBits) encBits :=
        ComputableInPolyTime.fst _ _
      have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
          (encPair encBits encBits) encUnary := ComputableInPolyTime.length_bits.comp hp1
      have hmk : ∀ (d₁ d₂ : PrefixClause) (out : (Fin 1 → Bool) → Option Bool),
          ComputableInPolyTime (fun p : List Bool × List Bool => mkPlan p.1 d₁ d₂ out)
            (encPair encBits encBits) (encQueryPlan 1 (encOption encBool)) := by
        intro d₁ d₂ out
        have hq : ComputableInPolyTime (fun p : List Bool × List Bool =>
            encPrefixWeightQuery (p.1, d₁, d₂)) (encPair encBits encBits) encBits :=
          ComputableInPolyTime.encoding_comp (hp1.prod (ComputableInPolyTime.const (d₁, d₂)))
        exact (ComputableInPolyTime.pi fun _ => hq).prod (ComputableInPolyTime.const out)
      have hne_rep : ComputableInPolyTime
          (fun p : List Bool × List Bool => p.1 != List.replicate p.1.length true)
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.bne hp1 ((ComputableInPolyTime.bitsReplicate true).comp hlen)
      have hlen0 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length == 0)
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 0)
      have hlen1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length == 1)
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 1)
      exact ComputableInPolyTime.ite' hne_rep
        (ComputableInPolyTime.const (fun _ => [], fun _ => some false))
        (ComputableInPolyTime.ite' hlen0
          (ComputableInPolyTime.const (fun _ => [], fun _ => some false))
          (ComputableInPolyTime.ite' hlen1
            (hmk cLen1 cLen1 (fun a => some (a 0)))
            (ComputableInPolyTime.ite' (computableInPolyTime_snd_getD 0)
              (ComputableInPolyTime.ite' (computableInPolyTime_snd_getD 1)
                (hmk c3 c3 (fun a => if a 0 then some false else none))
                (hmk c2a c2b (fun a => if a 0 then none else some true)))
              (ComputableInPolyTime.ite' (computableInPolyTime_snd_getD 1)
                (hmk c1 c1 (fun a => if a 0 then some true else none))
                (hmk c0a c0b (fun a => if a 0 then none else some false))))))
    exact hM_pure.computableInPolyTimeWithOracle A
  rw [mem_ZPPNPWithOracle_iff]
  refine ⟨r, M, L', hM, hL', fun x => ?_⟩
  by_cases hrep : x ≠ List.replicate x.length true
  · have hne : (x != List.replicate x.length true) = true := bne_iff_ne.mpr hrep
    have hnotmem : x ∉ unarySliceLang A (twoLadderFn 2) := fun hm =>
      hrep ((mem_unarySliceLang_iff A (twoLadderFn 2) x).mp hm).1
    constructor
    · intro s b hb
      simp only [M, hne, ↓reduceIte, evalQueryPlan_eq L'] at hb
      cases hb; simp [hnotmem]
    · have hall : acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval x.length) =
          2 ^ (r.eval x.length) := by
        rw [acceptCount]
        have hfilt : (Finset.univ.filter fun s : BitString (r.eval x.length) =>
            (evalQueryPlan L' (M (x, List.ofFn s))).isSome = true) = Finset.univ := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, hne,
            ↓reduceIte, evalQueryPlan_eq L', Option.isSome_some]
        rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [hall, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval x.length) by positivity]
  · push Not at hrep
    by_cases h0 : x.length = 0
    · have hnil : x = [] := List.length_eq_zero_iff.mp h0
      subst hnil
      constructor
      · intro s b hb
        simp only [M, List.length_nil, List.replicate_zero, bne_self_eq_false, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, evalQueryPlan_eq L'] at hb
        cases hb; simp [twoLadder2_nil_not_mem A]
      · have hall : acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) [] (r.eval 0) =
            2 ^ (r.eval 0) := by
          rw [acceptCount]
          have hfilt : (Finset.univ.filter fun s : BitString (r.eval 0) =>
              (evalQueryPlan L' (M ([], List.ofFn s))).isSome = true) = Finset.univ := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, M,
              List.length_nil, List.replicate_zero, bne_self_eq_false, beq_self_eq_true,
              Bool.false_eq_true, ↓reduceIte, evalQueryPlan_eq L', Option.isSome_some]
          rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [List.length_nil, hall, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval 0) by positivity]
    · by_cases h1 : x.length = 1
      · have hx1 : x = [true] := by have := hrep; rw [h1] at this; exact this
        subst hx1
        have hmem_iff := twoLadder2_len1_iff A (hA 1)
        have hev : ∀ s : BitString (r.eval 1),
            evalQueryPlan L' (M ([true], List.ofFn s)) =
              some (decide (([true] : List Bool) ∈ unarySliceLang A (twoLadderFn 2))) := by
          intro s
          simp only [M, mkPlan, List.length_singleton, List.replicate_one, bne_self_eq_false,
            beq_self_eq_true, show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            evalQueryPlan_eq L']
          congr 1
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact hmem_iff.symm
        constructor
        · intro s b hb
          rw [hev s] at hb; cases hb; exact decide_eq_true_iff
        · have hall : acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) [true] (r.eval 1) =
              2 ^ (r.eval 1) := by
            rw [acceptCount]
            have hfilt : (Finset.univ.filter fun s : BitString (r.eval 1) =>
                (evalQueryPlan L' (M ([true], List.ofFn s))).isSome = true) = Finset.univ := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                hev s, Option.isSome_some]
            rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          rw [List.length_singleton, hall, Nat.cast_pow, Nat.cast_ofNat]
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval 1) by positivity]
      · -- General case `ℓ = x.length ≥ 2`: exact 2-coin ZPP protocol!
        let ℓ := x.length
        have hℓ2 : 2 ≤ ℓ := by omega
        have hx_eq : x = List.replicate ℓ true := hrep
        let α := sliceOfOracle A ℓ
        have hdom : α ∈ (twoLadderFn 2 (2 ^ ℓ)).dom := hA ℓ
        rw [mem_twoLadderFn_dom_iff] at hdom
        obtain ⟨r₀, hr₀, hUV, hX, hY⟩ := hdom
        have ⟨hU_iff, hX_iff, hV_iff⟩ := twoLadder2_prefixCountGe_iff A hℓ2
        have hmemL : x ∈ unarySliceLang A (twoLadderFn 2) ↔
            (twoLadderFn 2 (2 ^ ℓ)).val α = true := by
          conv_lhs => rw [hx_eq]
          exact replicate_mem_unarySliceLang_iff A (twoLadderFn 2) ℓ
        have hne_rep : (x != List.replicate x.length true) = false := bne_eq_false_iff_eq.mpr hx_eq
        have hlen0 : (x.length == 0) = false := beq_false_of_ne (by omega)
        have hlen1 : (x.length == 1) = false := beq_false_of_ne (by omega)
        have h0p := prefixCountGe_zero A ℓ []
        have hq0 : encPrefixWeightQuery (x, c0a, c0b) ∈ L' ↔
            1 ≤ twoLadderWtV α ∨ 1 ≤ twoLadderWtX α := by
          rw [encPrefixWeightQuery_mem_prefixWeightNP_iff, prefixWeightHolds_iff,
            prefixClauseHolds_iff, prefixClauseHolds_iff]
          dsimp only [c0a, c0b]
          change ((1 ≤ 1 ∧ 0 ≤ 1 ∧ prefixCountGe A ℓ [false, true] 1 ∧ prefixCountGe A ℓ [] 0) ∨
            (1 ≤ 1 ∧ 0 ≤ 1 ∧ prefixCountGe A ℓ [true, false] 1 ∧ prefixCountGe A ℓ [] 0)) ↔ _
          rw [hV_iff, hX_iff]
          exact ⟨fun h => h.elim (fun h1 => Or.inl h1.2.2.1) (fun h2 => Or.inr h2.2.2.1),
            fun h => h.elim (fun h1 => Or.inl ⟨le_rfl, Nat.zero_le 1, h1, h0p⟩)
              (fun h2 => Or.inr ⟨le_rfl, Nat.zero_le 1, h2, h0p⟩)⟩
        have hq1 : encPrefixWeightQuery (x, c1, c1) ∈ L' ↔
            1 ≤ twoLadderWtU α ∧ 1 ≤ twoLadderWtX α := by
          rw [encPrefixWeightQuery_mem_prefixWeightNP_iff, prefixWeightHolds_iff, or_self,
            prefixClauseHolds_iff]
          dsimp only [c1]
          change (1 ≤ 1 ∧ 1 ≤ 1 ∧ prefixCountGe A ℓ [false, false] 1 ∧
            prefixCountGe A ℓ [true, false] 1) ↔ _
          rw [hU_iff, hX_iff]
          exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨le_rfl, le_rfl, h.1, h.2⟩⟩
        have hq2 : encPrefixWeightQuery (x, c2a, c2b) ∈ L' ↔
            1 ≤ twoLadderWtU α ∨ 1 ≤ twoLadderWtX α := by
          rw [encPrefixWeightQuery_mem_prefixWeightNP_iff, prefixWeightHolds_iff,
            prefixClauseHolds_iff, prefixClauseHolds_iff]
          dsimp only [c2a, c2b]
          change ((1 ≤ 1 ∧ 0 ≤ 1 ∧ prefixCountGe A ℓ [false, false] 1 ∧ prefixCountGe A ℓ [] 0) ∨
            (1 ≤ 1 ∧ 0 ≤ 1 ∧ prefixCountGe A ℓ [true, false] 1 ∧ prefixCountGe A ℓ [] 0)) ↔ _
          rw [hU_iff, hX_iff]
          exact ⟨fun h => h.elim (fun h1 => Or.inl h1.2.2.1) (fun h2 => Or.inr h2.2.2.1),
            fun h => h.elim (fun h1 => Or.inl ⟨le_rfl, Nat.zero_le 1, h1, h0p⟩)
              (fun h2 => Or.inr ⟨le_rfl, Nat.zero_le 1, h2, h0p⟩)⟩
        have hq3 : encPrefixWeightQuery (x, c3, c3) ∈ L' ↔
            1 ≤ twoLadderWtV α ∧ 1 ≤ twoLadderWtX α := by
          rw [encPrefixWeightQuery_mem_prefixWeightNP_iff, prefixWeightHolds_iff, or_self,
            prefixClauseHolds_iff]
          dsimp only [c3]
          change (1 ≤ 1 ∧ 1 ≤ 1 ∧ prefixCountGe A ℓ [false, true] 1 ∧
            prefixCountGe A ℓ [true, false] 1) ↔ _
          rw [hV_iff, hX_iff]
          exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨le_rfl, le_rfl, h.1, h.2⟩⟩
        have hget0 : ∀ s : BitString (r.eval ℓ),
            (List.ofFn s).getD 0 false = s ⟨0, by simp [r]⟩ := fun s => by
          have hlt : 0 < (List.ofFn s).length := by simp [r]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
            List.getElem_ofFn]
        have hget1 : ∀ s : BitString (r.eval ℓ),
            (List.ofFn s).getD 1 false = s ⟨1, by simp [r]⟩ := fun s => by
          have hlt : 1 < (List.ofFn s).length := by simp [r]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
            List.getElem_ofFn]
        constructor
        · intro s b hb
          rw [hmemL, twoLadderFn_val_eq, decide_eq_true_eq]
          simp only [M, mkPlan, hne_rep, hlen0, hlen1, hget0 s, hget1 s,
            Bool.false_eq_true, ↓reduceIte] at hb
          cases hs0 : s ⟨0, by simp [r]⟩ <;> cases hs1 : s ⟨1, by simp [r]⟩ <;>
            simp only [hs0, hs1, Bool.false_eq_true, ↓reduceIte, evalQueryPlan_eq L'] at hb
          · cases hc : decide (encPrefixWeightQuery (x, c0a, c0b) ∈ L')
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
              subst hb; rw [decide_eq_false_iff_not, hq0] at hc
              simp only [Bool.false_eq_true, false_iff]
              rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> omega
            · simp only [hc, ↓reduceIte] at hb; cases hb
          · cases hc : decide (encPrefixWeightQuery (x, c1, c1) ∈ L')
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hb; cases hb
            · simp only [hc, ↓reduceIte, Option.some.injEq] at hb
              subst hb; rw [decide_eq_true_eq, hq1] at hc
              simp only [true_iff]; rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> omega
          · cases hc : decide (encPrefixWeightQuery (x, c2a, c2b) ∈ L')
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
              subst hb; rw [decide_eq_false_iff_not, hq2] at hc
              simp only [true_iff]; rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> omega
            · simp only [hc, ↓reduceIte] at hb; cases hb
          · cases hc : decide (encPrefixWeightQuery (x, c3, c3) ∈ L')
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hb; cases hb
            · simp only [hc, ↓reduceIte, Option.some.injEq] at hb
              subst hb; rw [decide_eq_true_eq, hq3] at hc
              simp only [Bool.false_eq_true, false_iff]
              rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> omega
        · have hge1 : 1 ≤ acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval ℓ) := by
            rw [acceptCount]
            have hr01 : r₀ = 0 ∨ r₀ = 1 := by omega
            rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩ <;> rcases hr01 with rfl | rfl
            · refine Finset.card_pos.mpr
                ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              have hc : decide (encPrefixWeightQuery (x, c0a, c0b) ∈ L') = false := by
                rw [decide_eq_false_iff_not, hq0]; omega
              simp only [M, mkPlan, hne_rep, hlen0, hlen1, hget0, hget1,
                Bool.false_eq_true, ↓reduceIte, evalQueryPlan_eq L', hc, Option.isSome_some]
            · refine Finset.card_pos.mpr
                ⟨fun i => decide (i.val = 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              have hc : decide (encPrefixWeightQuery (x, c1, c1) ∈ L') = true := by
                rw [decide_eq_true_eq, hq1]; omega
              simp only [M, mkPlan, hne_rep, hlen0, hlen1, hget0, hget1,
                show decide ((0 : ℕ) = 1) = false from rfl, decide_true,
                Bool.false_eq_true, ↓reduceIte, evalQueryPlan_eq L', hc, Option.isSome_some]
            · refine Finset.card_pos.mpr
                ⟨fun i => decide (i.val = 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              have hc : decide (encPrefixWeightQuery (x, c2a, c2b) ∈ L') = false := by
                rw [decide_eq_false_iff_not, hq2]; omega
              simp only [M, mkPlan, hne_rep, hlen0, hlen1, hget0, hget1,
                decide_true, show decide ((1 : ℕ) = 0) = false from rfl,
                Bool.false_eq_true, ↓reduceIte, evalQueryPlan_eq L', hc, Option.isSome_some]
            · refine Finset.card_pos.mpr
                ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              have hc : decide (encPrefixWeightQuery (x, c3, c3) ∈ L') = true := by
                rw [decide_eq_true_eq, hq3]; omega
              simp only [M, mkPlan, hne_rep, hlen0, hlen1, hget0, hget1,
                Bool.false_eq_true, ↓reduceIte, evalQueryPlan_eq L', hc, Option.isSome_some]
          have hr2 : r.eval ℓ = 2 := by simp [r]
          change (1 : ℝ) / 4 * (2 : ℝ) ^ (r.eval ℓ) ≤ _
          rw [hr2]; rw [hr2] at hge1
          have : (1 : ℝ) ≤
              (acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x 2 : ℝ) := by
            exact_mod_cast hge1
          linarith

/-- **Theorem 2(iii) (`k = 4`, Relativized Oracle Separation)** (Watson, ICALP 2019):
there exists an oracle `A` such that `ZPP_{1/4}^{NP[1], A} ⊈ ZPP_{>1/4}^{NP[1], A}`. -/
theorem theorem2_iii_k4_relativized :
    ∃ A : Set (List Bool),
      ¬ (ZPPNPWithOracle A 1 (fun _ => 1 / 4) ⊆ ZPPNPAboveWithOracle A 1 (1 / 4)) := by
  obtain ⟨A, hAdom, hnotAbove⟩ := exists_oracle_not_mem_ZPPNPAbove (q := 1) (ε := 1 / 4)
    (twoLadderFn 2) (fun ℓ => twoLadderDefault (2 ^ ℓ))
    (fun ℓ => twoLadderDefault_mem_dom (by decide) Nat.one_le_two_pow)
    fun P cAdv N₀ => by
      obtain ⟨ℓ, hℓge, hℓgt⟩ := exists_large_two_pow_gt_poly P 60 cAdv (max (max N₀ 2) 144)
      have h2ge : ℓ ≤ 2 ^ ℓ := le_of_lt Nat.lt_two_pow_self
      have hn0 : N₀ ≤ ℓ := (le_max_left _ _).trans ((le_max_left _ _).trans hℓge)
      have hℓ2 : 2 ≤ ℓ := (le_max_right _ _).trans ((le_max_left _ _).trans hℓge)
      have hN144 : 144 ≤ 2 ^ ℓ := ((le_max_right _ _).trans hℓge).trans h2ge
      refine ⟨ℓ, hn0, fun T hTcost hTcomp => ?_⟩
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlb := twoLadder2_zpp_lb hN144 T hTcomp
      have hpos : (0 : ℝ) < (ℓ : ℝ) ^ cAdv := by positivity
      have hmul := mul_le_mul_of_nonneg_right hlb (le_of_lt hpos)
      rw [mul_comm (((ℓ : ℝ) ^ cAdv)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos),
        mul_one] at hmul
      have hle_nat : 2 ^ ℓ ≤ 60 * T.cost * ℓ ^ cAdv := by exact_mod_cast hmul
      have hle_big : 60 * T.cost * ℓ ^ cAdv ≤ 60 * (P.eval ℓ + 1) * (ℓ ^ cAdv + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 60 (hTcost.trans (Nat.le_succ _))) (Nat.le_succ _)
      omega
  exact ⟨A, fun hsub => hnotAbove (hsub (unarySliceLang_twoLadder2_mem_ZPPNP A hAdom))⟩

end

end Papers.lipics_icalp_2019_96

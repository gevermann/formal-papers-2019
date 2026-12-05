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
public import Papers.lipics_icalp_2019_96.OneAndZeroSep4
public import Papers.lipics_icalp_2019_96.OneSidedInclusions
public import Papers.lipics_icalp_2019_96.TwoSidedInclusions
public import Papers.lipics_icalp_2019_96.TwoSidedSepEven
public import Papers.lipics_icalp_2019_96.TwoSidedSepEvenDT
public import Papers.lipics_icalp_2019_96.TwoSidedSepOdd
public import Papers.lipics_icalp_2019_96.TwoSidedSepOddDT
public import Papers.lipics_icalp_2019_96.ZeroSidedBoost
public import Papers.lipics_icalp_2019_96.ZeroSidedInclusions
public import Papers.lipics_icalp_2019_96.ZeroSidedPart2
public import Papers.lipics_icalp_2019_96.ZeroSidedSep2
public import Papers.lipics_icalp_2019_96.ZeroSidedSep2DT
public import Papers.lipics_icalp_2019_96.ZeroSidedSep3
public import Papers.lipics_icalp_2019_96.ZeroSidedSep3DT
public import Papers.lipics_icalp_2019_96.ZeroSidedSep3LB

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Headline Theorems and Non-Vacuity Witnesses

This module re-exports unified statements of **Theorems 1, 2, and 3** of Thomas Watson,
*Amplification with One NP Oracle Query* (LIPIcs ICALP 2019,
DOI `10.4230/LIPIcs.ICALP.2019.96`), together with unconditional non-degenerate joint non-vacuity
witnesses for all complexity classes and promise decision-tree families used in the paper.

## Main results

* `Papers.«lipics-icalp-2019-96».theorem1_two_sided`: complete Theorem 1 (inclusions and tight
  relativized separations for all `1 ≤ q ≤ k` in both the odd-`q` and even-`q, k` regimes).
* `Papers.«lipics-icalp-2019-96».theorem2_zero_sided`: complete Theorem 2 (inclusions for `k = 4`
  and `1 ≤ k ≤ 3`, exact `q / k` "moreover" strengthening for `q < k ≥ 3`, and tight relativized
  separations for `q = 1`, `1 ≤ k ≤ 4`).
* `Papers.«lipics-icalp-2019-96».theorem3_one_sided`: complete Theorem 3 (one-sided inclusions
  `RP_{>1/2}^{NP[1]} ⊆ RP_{1>}^{NP[1]}`, `RP_{>0}^{NP[1]} ⊆ RP_{1/2}^{NP[1]} ∩ RP_{1>}^{NP||[2]}`,
  and tight relativized separation `RP_{1/2}^{NP[1]} ⊈ RP_{>1/2}^{NP[1]}`).
* `Papers.«lipics-icalp-2019-96».nonvacuity_classes_nontrivial`,
  `Papers.«lipics-icalp-2019-96».nonvacuity_ladderFn_nondegenerate`,
  `Papers.«lipics-icalp-2019-96».nonvacuity_twoLadderFn_nondegenerate`,
  `Papers.«lipics-icalp-2019-96».nonvacuity_zpp2Fn_nondegenerate`,
  `Papers.«lipics-icalp-2019-96».nonvacuity_zpp3Fn_nondegenerate`:
  unconditional non-degenerate intended-domain witnesses.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

public section

/-! ### Unified Headline Theorems -/

/-- **Theorem 1 (Two-sided error)** (Watson, ICALP 2019): for all integers `1 ≤ q ≤ k`,
1. If `q` is odd: `BPP_{>1/(k+1)}^{NP[1]} ⊆ BPP_{q/k>}^{NP||[q]}` (for all `k ≥ q`, both
   unrelativized and relative to every oracle) and `BPP_{1/k}^{NP[1]} ⊈ BPP_{>q/k}^{NP||[q]}`
   relative to an oracle.
2. If `q` and `k` are even: `BPP_{>1/(k+1)}^{NP[1]} ⊆ BPP_{q/k>}^{NP||[q]}` and
   `BPP_{1/(k-1)}^{NP[1]} ⊈ BPP_{>q/k}^{NP||[q]}` relative to an oracle. -/
theorem theorem1_two_sided {q k : ℕ} (hq1 : 1 ≤ q) (hqk : q ≤ k) :
    (Odd q →
      BPPNPAbove 1 (1 / ((k : ℝ) + 1)) ⊆ BPPNPBelow q ((q : ℝ) / (k : ℝ)) ∧
      ∃ A : Set (List Bool),
        ¬ (BPPNPWithOracle A 1 (fun _ => 1 / (k : ℝ)) ⊆
          BPPNPAboveWithOracle A q ((q : ℝ) / (k : ℝ)))) ∧
    (Even q → Even k →
      BPPNPAbove 1 (1 / ((k : ℝ) + 1)) ⊆ BPPNPBelow q ((q : ℝ) / (k : ℝ)) ∧
      ∃ A : Set (List Bool),
        ¬ (BPPNPWithOracle A 1 (fun _ => 1 / ((k : ℝ) - 1)) ⊆
          BPPNPAboveWithOracle A q ((q : ℝ) / (k : ℝ)))) := by
  refine ⟨fun hq_odd => ⟨?_, theorem1_iv_relativized hq1 hqk⟩,
    fun hq_even hk_even => ⟨theorem1_ii k q hk_even hq1 hqk,
      theorem1_iii_relativized hq1 hqk hq_even hk_even⟩⟩
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · exact theorem1_ii k q hk_even hq1 hqk
  · exact theorem1_i k q hk_odd hq_odd hq1 hqk

/-- **Theorem 2 (Zero-sided error)** (Watson, ICALP 2019): for all integers `1 ≤ q ≤ k ≤ 4`,
1. If `k = 4`: `ZPP_{>0}^{NP[1]} ⊆ ZPP_{q/4>}^{NP||[q]}` (and `⊆ ZPP_{q/4}^{NP||[q]}` for `q < 4`).
2. If `k ≤ 3`: `ZPP_{>1/(k+1)}^{NP[1]} ⊆ ZPP_{q/k>}^{NP||[q]}` (and `⊆ ZPP_{q/3}^{NP||[q]}`
   when `k = 3` and `q < 3`).
3. For `q = 1` (all `1 ≤ k ≤ 4`): `ZPP_{1/k}^{NP[1]} ⊈ ZPP_{>1/k}^{NP[1]}` relative to an oracle.
-/
theorem theorem2_zero_sided {q k : ℕ} (hq1 : 1 ≤ q) (hqk : q ≤ k) (hk4 : k ≤ 4) :
    (k = 4 → ZPPNPAbove 1 0 ⊆ ZPPNPBelow q ((q : ℝ) / (k : ℝ))) ∧
    (k ≤ 3 → ZPPNPAbove 1 (1 / ((k : ℝ) + 1)) ⊆ ZPPNPBelow q ((q : ℝ) / (k : ℝ))) ∧
    (q < k → 3 ≤ k →
      (k = 4 → ZPPNPAbove 1 0 ⊆ ZPPNP q (fun _ => (q : ℝ) / (k : ℝ))) ∧
      (k = 3 → ZPPNPAbove 1 (1 / 4) ⊆ ZPPNP q (fun _ => (q : ℝ) / (k : ℝ)))) ∧
    (q = 1 → ∃ A : Set (List Bool),
      ¬ (ZPPNPWithOracle A 1 (fun _ => 1 / (k : ℝ)) ⊆
        ZPPNPAboveWithOracle A 1 (1 / (k : ℝ)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; exact theorem2_i hq1 hqk
  · intro hk3; exact theorem2_ii hq1 hqk hk3
  · intro hlt _
    refine ⟨?_, ?_⟩
    · rintro rfl; exact theorem2_i_exact hq1 hlt
    · rintro rfl
      have hq12 : q = 1 ∨ q = 2 := by omega
      exact theorem2_ii_moreover hq12
  · intro _; exact theorem2_iii_relativized (le_trans hq1 hqk) hk4

/-- **Theorem 3 (One-sided error)** (Watson, ICALP 2019):
1. `RP_{>1/2}^{NP[1]} ⊆ RP_{1>}^{NP[1]}`.
2. `RP_{>0}^{NP[1]} ⊆ RP_{1/2}^{NP[1]} ∩ RP_{1>}^{NP||[2]}`.
3. `RP_{1/2}^{NP[1]} ⊈ RP_{>1/2}^{NP[1]}` relative to an oracle. -/
theorem theorem3_one_sided :
    RPNPAbove 1 (1 / 2) ⊆ RPNPBelow 1 1 ∧
    RPNPAbove 1 0 ⊆ RPNP 1 (fun _ => 1 / 2) ∩ RPNPBelow 2 1 ∧
    ∃ A : Set (List Bool),
      ¬ (RPNPWithOracle A 1 (fun _ => 1 / 2) ⊆ RPNPAboveWithOracle A 1 (1 / 2)) :=
  ⟨theorem3_rp_gt_half,
   fun _ hL => ⟨theorem3_rp_gt_zero_half hL, theorem3_rp_gt_zero_two_queries hL⟩,
   theorem3_relativized_sep⟩

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- **Non-vacuity of `BPPNPWithOracle`, `RPNPWithOracle`, and `ZPPNPWithOracle`**: for every
oracle `A` and query budget `q : ℕ`, the nontrivial language `L = {x | x.head? = some true}`
(containing `[true]` and excluding `[false]`) belongs simultaneously to `ZPP_1^{NP||[q], A}`,
`RP_1^{NP||[q], A}`, and `BPP_1^{NP||[q], A}`. -/
theorem nonvacuity_classes_nontrivial (A : Set (List Bool)) (q : ℕ) :
    let L : Set (List Bool) := {x | x.head? = some true}
    [true] ∈ L ∧ [false] ∉ L ∧
      L ∈ ZPPNPWithOracle A q (fun _ => 1) ∧
      L ∈ RPNPWithOracle A q (fun _ => 1) ∧
      L ∈ BPPNPWithOracle A q (fun _ => 1) := by
  classical
  let L : Set (List Bool) := {x | x.head? = some true}
  have hmem_iff : ∀ x : List Bool, (List.take 1 x == [true]) = true ↔ x ∈ L := by
    intro x
    cases x with
    | nil => simp [L]
    | cons b bs => cases b <;> simp [L]
  have hf : ComputableInPolyTime (fun p : List Bool × List Bool => List.take 1 p.1 == [true])
      (encPair encBits encBits) encBool :=
    ComputableInPolyTime.beq
      (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.fst encBits encBits)
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const [true])
  let Mz : List Bool × List Bool → QueryPlan q (Option Bool) := fun p =>
    (fun _ => [],
      if (List.take 1 p.1 == [true]) then (fun _ => some true) else (fun _ => some false))
  let Mb : List Bool × List Bool → QueryPlan q Bool := fun p =>
    (fun _ => [], if (List.take 1 p.1 == [true]) then (fun _ => true) else (fun _ => false))
  have hMz : ComputableInPolyTimeWithOracle A Mz (encPair encBits encBits)
      (encQueryPlan q (encOption encBool)) := by
    have hplain : ComputableInPolyTime Mz (encPair encBits encBits)
        (encQueryPlan q (encOption encBool)) :=
      (ComputableInPolyTime.const (fun _ : Fin q => ([] : List Bool))).prod
        (ComputableInPolyTime.ite' hf
          (ComputableInPolyTime.const (fun _ : Fin q → Bool => some true))
          (ComputableInPolyTime.const (fun _ : Fin q → Bool => some false)))
    exact hplain.computableInPolyTimeWithOracle A
  have hMb : ComputableInPolyTimeWithOracle A Mb (encPair encBits encBits)
      (encQueryPlan q encBool) := by
    have hplain : ComputableInPolyTime Mb (encPair encBits encBits)
        (encQueryPlan q encBool) :=
      (ComputableInPolyTime.const (fun _ : Fin q => ([] : List Bool))).prod
        (ComputableInPolyTime.ite' hf
          (ComputableInPolyTime.const (fun _ : Fin q → Bool => true))
          (ComputableInPolyTime.const (fun _ : Fin q → Bool => false)))
    exact hplain.computableInPolyTimeWithOracle A
  have hZPP : L ∈ ZPPNPWithOracle A q (fun _ => 1) := by
    rw [mem_ZPPNPWithOracle_iff]
    refine ⟨0, Mz, ∅, hMz, NP_subset_NPWithOracle A encBits (P_subset_NP empty_mem_P), fun x => ?_⟩
    refine ⟨?_, ?_⟩
    · intro s b hb
      dsimp only [Mz] at hb
      by_cases hx : (List.take 1 x == [true]) = true
      · simp only [hx, ↓reduceIte, evalQueryPlan_const, Option.some.injEq] at hb
        subst hb; simp [(hmem_iff x).mp hx]
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, evalQueryPlan_const,
          Option.some.injEq] at hb
        subst hb; simp [mt (hmem_iff x).mpr hx]
    · have hfilt : (Finset.univ.filter fun s : BitString ((0 : Polynomial ℕ).eval x.length) =>
          (evalQueryPlan (∅ : Set (List Bool)) (Mz (x, List.ofFn s))).isSome = true) =
          Finset.univ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Mz]
        split_ifs <;> simp
      rw [acceptCount, hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Polynomial.eval_zero]
      norm_num
  have hRP : L ∈ RPNPWithOracle A q (fun _ => 1) :=
    ZPPNPWithOracle_subset_RPNPWithOracle hZPP
  have hBPP : L ∈ BPPNPWithOracle A q (fun _ => 1) := by
    rw [mem_BPPNPWithOracle_iff]
    refine ⟨0, Mb, ∅, hMb, NP_subset_NPWithOracle A encBits (P_subset_NP empty_mem_P), fun x => ?_⟩
    have hfilt : (Finset.univ.filter fun s : BitString ((0 : Polynomial ℕ).eval x.length) =>
        bppCorrect Mb ∅ L (x, List.ofFn s) = true) = Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bppCorrect_eq_true_iff, Mb]
      by_cases hx : (List.take 1 x == [true]) = true
      · simp [hx, (hmem_iff x).mp hx]
      · simp [hx, mt (hmem_iff x).mpr hx]
    rw [acceptCount, hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Polynomial.eval_zero]
    norm_num
  exact ⟨rfl, by simp, hZPP, hRP, hBPP⟩

/-- **Non-vacuity of `ladderFn`**: for every `k ≥ 2` and `N ≥ 2`, `(ladderFn k N).dom` contains
both a `0`-input and a `1`-input. -/
theorem nonvacuity_ladderFn_nondegenerate {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) :
    (∃ α ∈ (ladderFn k N).dom, (ladderFn k N).val α = false) ∧
    (∃ β ∈ (ladderFn k N).dom, (ladderFn k N).val β = true) := by
  refine ⟨⟨fun _ => false, allFalse_mem_ladderFn_dom hk N, ?_⟩,
    ⟨fun j => decide (j.val = 0), ?_, ?_⟩⟩
  · simp [ladderFn_val_eq, ladderWtX_eq, ladderWtY_eq]
  · rw [mem_ladderFn_dom_iff]; left
    have hX : ladderWtX (fun j : Fin N => decide (j.val = 0)) = 1 := by
      rw [ladderWtX_eq]
      have hset : (Finset.univ.filter fun j : Fin N =>
          j.val % 2 = 0 ∧ decide (j.val = 0) = true) = {⟨0, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          decide_eq_true_eq, Fin.ext_iff]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [hset, Finset.card_singleton]
    have hY : ladderWtY (fun j : Fin N => decide (j.val = 0)) = 0 := by
      rw [ladderWtY_eq, Finset.card_eq_zero]; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.notMem_empty, iff_false]
      omega
    omega
  · rw [ladderFn_val_eq, decide_eq_true_eq]
    have hX : ladderWtX (fun j : Fin N => decide (j.val = 0)) = 1 := by
      rw [ladderWtX_eq]
      have hset : (Finset.univ.filter fun j : Fin N =>
          j.val % 2 = 0 ∧ decide (j.val = 0) = true) = {⟨0, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          decide_eq_true_eq, Fin.ext_iff]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [hset, Finset.card_singleton]
    have hY : ladderWtY (fun j : Fin N => decide (j.val = 0)) = 0 := by
      rw [ladderWtY_eq, Finset.card_eq_zero]; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.notMem_empty, iff_false]
      omega
    omega

/-- **Non-vacuity of `twoLadderFn`**: for every `k ≥ 1` and `N ≥ 4`, `(twoLadderFn k N).dom`
contains both a `0`-input and a `1`-input. -/
theorem nonvacuity_twoLadderFn_nondegenerate {k N : ℕ} (hk : 1 ≤ k) (hN : 4 ≤ N) :
    (∃ α ∈ (twoLadderFn k N).dom, (twoLadderFn k N).val α = false) ∧
    (∃ β ∈ (twoLadderFn k N).dom, (twoLadderFn k N).val β = true) := by
  have hsingle : ∀ (r : ℕ) (j₀ : Fin N) (hr : j₀.val % 4 = r),
      (Finset.univ.filter fun j : Fin N => j.val % 4 = r ∧ decide (j.val = j₀.val) = true).card =
        1 := by
    intro r j₀ hr
    have hset : (Finset.univ.filter fun j : Fin N =>
        j.val % 4 = r ∧ decide (j.val = j₀.val) = true) = {j₀} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_singleton, Fin.ext_iff]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩
    rw [hset, Finset.card_singleton]
  have hempty : ∀ (r : ℕ) (j₀ : Fin N) (hr : j₀.val % 4 ≠ r),
      (Finset.univ.filter fun j : Fin N => j.val % 4 = r ∧ decide (j.val = j₀.val) = true).card =
        0 := by
    intro r j₀ hr
    rw [Finset.card_eq_zero]; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩; exact hr (h2 ▸ h1)
  let j0 : Fin N := ⟨0, by omega⟩
  let j2 : Fin N := ⟨2, by omega⟩
  refine ⟨⟨fun j => decide (j.val = j0.val), ?_, ?_⟩,
    ⟨fun j => decide (j.val = j2.val), ?_, ?_⟩⟩
  · rw [mem_twoLadderFn_dom_iff]
    refine ⟨0, by omega, Or.inl ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [twoLadderWtU_eq]; exact hsingle 0 j0 rfl
    · rw [twoLadderWtV_eq]; exact hempty 2 j0 (by dsimp only [j0]; decide)
    · rw [twoLadderWtX_eq]; exact hempty 1 j0 (by dsimp only [j0]; decide)
    · rw [twoLadderWtY_eq]; exact hempty 3 j0 (by dsimp only [j0]; decide)
  · rw [twoLadderFn_val_eq, twoLadderWtU_eq, twoLadderWtV_eq, twoLadderWtX_eq, twoLadderWtY_eq,
      hsingle 0 j0 rfl, hempty 2 j0 (by dsimp only [j0]; decide),
      hempty 1 j0 (by dsimp only [j0]; decide), hempty 3 j0 (by dsimp only [j0]; decide)]
    decide
  · rw [mem_twoLadderFn_dom_iff]
    refine ⟨0, by omega, Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [twoLadderWtU_eq]; exact hempty 0 j2 (by dsimp only [j2]; decide)
    · rw [twoLadderWtV_eq]; exact hsingle 2 j2 rfl
    · rw [twoLadderWtX_eq]; exact hempty 1 j2 (by dsimp only [j2]; decide)
    · rw [twoLadderWtY_eq]; exact hempty 3 j2 (by dsimp only [j2]; decide)
  · rw [twoLadderFn_val_eq, twoLadderWtU_eq, twoLadderWtV_eq, twoLadderWtX_eq, twoLadderWtY_eq,
      hempty 0 j2 (by dsimp only [j2]; decide), hsingle 2 j2 rfl,
      hempty 1 j2 (by dsimp only [j2]; decide), hempty 3 j2 (by dsimp only [j2]; decide)]
    decide

/-- **Non-vacuity of `zpp2Fn`**: for every `N` with `8 ≤ Nat.log 2 N`, `(zpp2Fn N).dom` contains
both a `0`-input and a `1`-input. -/
theorem nonvacuity_zpp2Fn_nondegenerate {N : ℕ} (hℓ : 8 ≤ Nat.log 2 N) :
    (∃ α ∈ (zpp2Fn N).dom, (zpp2Fn N).val α = false) ∧
    (∃ β ∈ (zpp2Fn N).dom, (zpp2Fn N).val β = true) := by
  have hnot_const : ∀ b : Bool, ¬ ∀ α ∈ (zpp2Fn N).dom, (zpp2Fn N).val α = b := by
    intro b hall
    let T : RandNPOracleDTree (Fin N) 1 (Option Bool) :=
      { size := 1
        size_pos := Nat.one_pos
        tree := fun _ => .leaf ⟨fun _ => [], fun _ => some b⟩ }
    have hT : T.ComputesZPP (1 / 2 + 1 / 2) (zpp2Fn N) := by
      intro α hα
      refine ⟨fun _ c hc => ?_, ?_⟩
      · simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq, Option.some.injEq] at hc
        rw [← hc, hall α hα]
      · have hfilt : (Finset.univ.filter fun s : Fin T.size =>
            (npOracleDTreeEval (T.tree s) α).isSome = true) = Finset.univ := by
          ext s; simp [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq]
        rw [hfilt, Finset.card_univ, Fintype.card_fin]; dsimp only [T]; norm_num
    have hlb := zpp2_lb hℓ (by norm_num : (0 : ℝ) < 1 / 2) T hT
    have hh : T.height ≤ 0 :=
      RandNPOracleDTree.height_le_iff.mpr fun _ => by simp [T]
    have hw : T.maxWidth ≤ 0 :=
      RandNPOracleDTree.maxWidth_le_iff.mpr fun _ =>
        NPOracleLeaf.maxWidth_le_iff.mpr fun _ =>
          dnfWidth_le_iff.mpr fun _ ht => by cases ht
    have hcost : T.cost = 0 := by rw [RandNPOracleDTree.cost_eq]; omega
    rw [hcost] at hlb
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (Nat.log 2 N / 4 - 1) := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · by_contra h; push Not at h
    exact hnot_const true fun α hα => Bool.eq_true_of_not_eq_false (h α hα)
  · by_contra h; push Not at h
    exact hnot_const false fun α hα => Bool.eq_false_of_not_eq_true (h α hα)

/-- **Non-vacuity of `zpp3Fn`**: for every `N` with `12 ≤ Nat.log 2 N`, `(zpp3Fn N).dom` contains
both a `0`-input and a `1`-input. -/
theorem nonvacuity_zpp3Fn_nondegenerate {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) :
    (∃ α ∈ (zpp3Fn N).dom, (zpp3Fn N).val α = false) ∧
    (∃ β ∈ (zpp3Fn N).dom, (zpp3Fn N).val β = true) := by
  have hnot_const : ∀ b : Bool, ¬ ∀ α ∈ (zpp3Fn N).dom, (zpp3Fn N).val α = b := by
    intro b hall
    let T : RandNPOracleDTree (Fin N) 1 (Option Bool) :=
      { size := 1
        size_pos := Nat.one_pos
        tree := fun _ => .leaf ⟨fun _ => [], fun _ => some b⟩ }
    have hT : T.ComputesZPP (1 / 3 + 2 / 3) (zpp3Fn N) := by
      intro α hα
      refine ⟨fun _ c hc => ?_, ?_⟩
      · simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq, Option.some.injEq] at hc
        rw [← hc, hall α hα]
      · have hfilt : (Finset.univ.filter fun s : Fin T.size =>
            (npOracleDTreeEval (T.tree s) α).isSome = true) = Finset.univ := by
          ext s; simp [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq]
        rw [hfilt, Finset.card_univ, Fintype.card_fin]; dsimp only [T]; norm_num
    have hlb := zpp3_lb hℓ (by norm_num : (0 : ℝ) < 2 / 3) T hT
    have hh : T.height ≤ 0 :=
      RandNPOracleDTree.height_le_iff.mpr fun _ => by simp [T]
    have hw : T.maxWidth ≤ 0 :=
      RandNPOracleDTree.maxWidth_le_iff.mpr fun _ =>
        NPOracleLeaf.maxWidth_le_iff.mpr fun _ =>
          dnfWidth_le_iff.mpr fun _ ht => by cases ht
    have hcost : T.cost = 0 := by rw [RandNPOracleDTree.cost_eq]; omega
    rw [hcost] at hlb
    have hpos : (0 : ℝ) < (2 / 3 : ℝ) * (2 : ℝ) ^ (Nat.log 2 N / 4 - 2) := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · by_contra h; push Not at h
    exact hnot_const true fun α hα => Bool.eq_true_of_not_eq_false (h α hα)
  · by_contra h; push Not at h
    exact hnot_const false fun α hα => Bool.eq_false_of_not_eq_true (h α hα)

end

end Papers.lipics_icalp_2019_96

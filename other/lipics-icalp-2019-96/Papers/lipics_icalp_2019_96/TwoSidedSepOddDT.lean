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

import Mathlib.Data.Finset.Card
import Papers.lipics_icalp_2019_96.SeparationTools

/-!
# Decision-Tree Two-Sided Error Separation for Odd `q` (Theorem 1(iv))

This module defines the `k`-rung two-ladder partial Boolean function `twoLadderFn k N` and proves:

* `Papers.«lipics-icalp-2019-96».twoLadder_ub`:
  `BPP_{1/k}^{NP[1]dt}(twoLadderFn k N) ≤ (k + 1) / 2 + 1`.
* `Papers.«lipics-icalp-2019-96».twoLadder_lb`:
  `BPP_{q/k + δ}^{NP||[q]dt}(twoLadderFn k N) ≥ Ω(δ N)` for `1 ≤ q < k`.
* `Papers.«lipics-icalp-2019-96».theorem1_iv_dt`:
  `BPP_{1/k}^{NP[1]dt} ⊈ BPP_{>q/k}^{NP||[q]dt}` for all `1 ≤ q ≤ k` (including all odd `q`).
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Logic.PL
open scoped BigOperators

public section

/-! ### The Two-Ladder Partial Boolean Function -/

/-- Hamming weight of the `U`-coordinates (`j % 4 = 0`) of `α : Fin N → Bool`. -/
def twoLadderWtU {N : ℕ} (α : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin N => j.val % 4 = 0 ∧ α j = true).card

/-- Characterization of `twoLadderWtU`. -/
theorem twoLadderWtU_eq {N : ℕ} (α : Fin N → Bool) :
    twoLadderWtU α =
      (Finset.univ.filter fun j : Fin N => j.val % 4 = 0 ∧ α j = true).card := by rfl

/-- Hamming weight of the `X`-coordinates (`j % 4 = 1`) of `α : Fin N → Bool`. -/
def twoLadderWtX {N : ℕ} (α : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin N => j.val % 4 = 1 ∧ α j = true).card

/-- Characterization of `twoLadderWtX`. -/
theorem twoLadderWtX_eq {N : ℕ} (α : Fin N → Bool) :
    twoLadderWtX α =
      (Finset.univ.filter fun j : Fin N => j.val % 4 = 1 ∧ α j = true).card := by rfl

/-- Hamming weight of the `V`-coordinates (`j % 4 = 2`) of `α : Fin N → Bool`. -/
def twoLadderWtV {N : ℕ} (α : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin N => j.val % 4 = 2 ∧ α j = true).card

/-- Characterization of `twoLadderWtV`. -/
theorem twoLadderWtV_eq {N : ℕ} (α : Fin N → Bool) :
    twoLadderWtV α =
      (Finset.univ.filter fun j : Fin N => j.val % 4 = 2 ∧ α j = true).card := by rfl

/-- Hamming weight of the `Y`-coordinates (`j % 4 = 3`) of `α : Fin N → Bool`. -/
def twoLadderWtY {N : ℕ} (α : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin N => j.val % 4 = 3 ∧ α j = true).card

/-- Characterization of `twoLadderWtY`. -/
theorem twoLadderWtY_eq {N : ℕ} (α : Fin N → Bool) :
    twoLadderWtY α =
      (Finset.univ.filter fun j : Fin N => j.val % 4 = 3 ∧ α j = true).card := by rfl

/-- The `k`-rung two-ladder partial Boolean function on `Fin N` for Theorem 1(iv):
each valid input lies on rung `r < k` of either the Plus copy (`wtU = 1, wtV = 0`, output
`r % 2 = 1`) or the Minus copy (`wtU = 0, wtV = 1`, output `r % 2 = 0`), with
`wtX = (r + 1) / 2` and `wtY = r / 2`. -/
def twoLadderFn (k N : ℕ) : PartialBoolFn (Fin N) where
  dom := {α | ∃ r < k,
    ((twoLadderWtU α = 1 ∧ twoLadderWtV α = 0) ∨
      (twoLadderWtU α = 0 ∧ twoLadderWtV α = 1)) ∧
    twoLadderWtX α = (r + 1) / 2 ∧ twoLadderWtY α = r / 2}
  val α := decide ((twoLadderWtU α = 1 ∧ twoLadderWtX α = twoLadderWtY α + 1) ∨
    (twoLadderWtV α = 1 ∧ twoLadderWtX α = twoLadderWtY α))

/-- Domain membership characterization for `twoLadderFn`. -/
theorem mem_twoLadderFn_dom_iff {k N : ℕ} {α : Fin N → Bool} :
    α ∈ (twoLadderFn k N).dom ↔
      ∃ r < k,
        ((twoLadderWtU α = 1 ∧ twoLadderWtV α = 0) ∨
          (twoLadderWtU α = 0 ∧ twoLadderWtV α = 1)) ∧
        twoLadderWtX α = (r + 1) / 2 ∧ twoLadderWtY α = r / 2 := by rfl

/-- Value characterization for `twoLadderFn`. -/
theorem twoLadderFn_val_eq (k N : ℕ) (α : Fin N → Bool) :
    (twoLadderFn k N).val α =
      decide ((twoLadderWtU α = 1 ∧ twoLadderWtX α = twoLadderWtY α + 1) ∨
        (twoLadderWtV α = 1 ∧ twoLadderWtX α = twoLadderWtY α)) := by rfl

/-- Default valid input in `(twoLadderFn k N).dom` whenever `1 ≤ k` and `1 ≤ N`:
sets only coordinate `0` (`U`-block, rung `r = 0`). -/
def twoLadderDefault (N : ℕ) : Fin N → Bool := fun j => decide (j.val = 0)

/-- `twoLadderDefault N` lies in `(twoLadderFn k N).dom` for `1 ≤ k` and `1 ≤ N`. -/
theorem twoLadderDefault_mem_dom {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    twoLadderDefault N ∈ (twoLadderFn k N).dom := by
  rw [mem_twoLadderFn_dom_iff]
  refine ⟨0, hk, Or.inl ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [twoLadderWtU_eq]
    have hset : (Finset.univ.filter fun j : Fin N =>
        j.val % 4 = 0 ∧ twoLadderDefault N j = true) = {⟨0, hN⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        twoLadderDefault, decide_eq_true_eq, Fin.ext_iff]
      constructor
      · intro h; exact h.2
      · intro h; simp [h]
    rw [hset, Finset.card_singleton]
  · rw [twoLadderWtV_eq, Finset.card_eq_zero]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      twoLadderDefault, decide_eq_true_eq]
    omega
  · rw [twoLadderWtX_eq, Finset.card_eq_zero]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      twoLadderDefault, decide_eq_true_eq]
    omega
  · rw [twoLadderWtY_eq, Finset.card_eq_zero]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      twoLadderDefault, decide_eq_true_eq]
    omega

/-! ### Decision-Tree Upper Bound -/

/-- For every `1 ≤ k` and `N : ℕ`,
`BPP_{1/k}^{NP[1]dt}(twoLadderFn k N) ≤ (k + 1) / 2 + 1`. -/
theorem twoLadder_ub {k N : ℕ} (hk : 1 ≤ k) :
    bppNPdtCost 1 (1 / (k : ℝ)) (twoLadderFn k N) ≤ ((k + 1) / 2 + 1 : ℕ) := by
  let SU : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val % 4 = 0
  let SX : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val % 4 = 1
  let SV : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val % 4 = 2
  let SY : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val % 4 = 3
  let dnfP (r : ℕ) : DNF (Fin N) :=
    if k ≤ r then []
    else if r = 0 then thresholdDNF SU 1
    else if r % 2 = 1 then andDNF (thresholdDNF SU 1) (thresholdDNF SX ((r + 1) / 2))
    else andDNF (thresholdDNF SU 1) (thresholdDNF SY (r / 2))
  let dnfM (r : ℕ) : DNF (Fin N) :=
    if k ≤ r then []
    else if r = 0 then thresholdDNF SV 1
    else if r % 2 = 1 then andDNF (thresholdDNF SV 1) (thresholdDNF SX ((r + 1) / 2))
    else andDNF (thresholdDNF SV 1) (thresholdDNF SY (r / 2))
  have hdnf_append : ∀ (φ ψ : DNF (Fin N)) (α : Fin N → Bool),
      (φ ++ ψ).eval α = (φ.eval α || ψ.eval α) := by
    intro φ ψ α
    rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, Bool.or_eq_true, DNF.eval_eq_true_iff,
      DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨t, ht, he⟩
      rcases List.mem_append.mp ht with h1 | h2
      · exact Or.inl ⟨t, h1, he⟩
      · exact Or.inr ⟨t, h2, he⟩
    · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
      · exact ⟨t, List.mem_append_left _ ht, he⟩
      · exact ⟨t, List.mem_append_right _ ht, he⟩
  have hwidth_append : ∀ (φ ψ : DNF (Fin N)) (B : ℕ),
      dnfWidth φ ≤ B → dnfWidth ψ ≤ B → dnfWidth (φ ++ ψ) ≤ B := by
    intro φ ψ B hφ hψ
    rw [dnfWidth_le_iff] at hφ hψ ⊢
    intro t ht
    rcases List.mem_append.mp ht with h1 | h2
    · exact hφ t h1
    · exact hψ t h2
  have hwidthP : ∀ r : ℕ, dnfWidth (dnfP r) ≤ (k + 1) / 2 + 1 := by
    intro r
    dsimp only [dnfP]
    split_ifs with h1 h2 h3
    · rw [dnfWidth_le_iff]; intro _ hm; cases hm
    · exact (dnfWidth_thresholdDNF_le SU 1).trans (by omega)
    · exact (dnfWidth_andDNF_le _ _).trans
        ((Nat.add_le_add (dnfWidth_thresholdDNF_le SU 1)
          (dnfWidth_thresholdDNF_le SX ((r + 1) / 2))).trans (by omega))
    · exact (dnfWidth_andDNF_le _ _).trans
        ((Nat.add_le_add (dnfWidth_thresholdDNF_le SU 1)
          (dnfWidth_thresholdDNF_le SY (r / 2))).trans (by omega))
  have hwidthM : ∀ r : ℕ, dnfWidth (dnfM r) ≤ (k + 1) / 2 + 1 := by
    intro r
    dsimp only [dnfM]
    split_ifs with h1 h2 h3
    · rw [dnfWidth_le_iff]; intro _ hm; cases hm
    · exact (dnfWidth_thresholdDNF_le SV 1).trans (by omega)
    · exact (dnfWidth_andDNF_le _ _).trans
        ((Nat.add_le_add (dnfWidth_thresholdDNF_le SV 1)
          (dnfWidth_thresholdDNF_le SX ((r + 1) / 2))).trans (by omega))
    · exact (dnfWidth_andDNF_le _ _).trans
        ((Nat.add_le_add (dnfWidth_thresholdDNF_le SV 1)
          (dnfWidth_thresholdDNF_le SY (r / 2))).trans (by omega))
  have hSU : ∀ α : Fin N → Bool, (SU.filter fun j => α j = true).card = twoLadderWtU α := by
    intro α; rw [twoLadderWtU_eq]; congr 1; ext j; simp [SU]
  have hSX : ∀ α : Fin N → Bool, (SX.filter fun j => α j = true).card = twoLadderWtX α := by
    intro α; rw [twoLadderWtX_eq]; congr 1; ext j; simp [SX]
  have hSV : ∀ α : Fin N → Bool, (SV.filter fun j => α j = true).card = twoLadderWtV α := by
    intro α; rw [twoLadderWtV_eq]; congr 1; ext j; simp [SV]
  have hSY : ∀ α : Fin N → Bool, (SY.filter fun j => α j = true).card = twoLadderWtY α := by
    intro α; rw [twoLadderWtY_eq]; congr 1; ext j; simp [SY]
  have hevalP_pos : ∀ {α : Fin N → Bool} {r₀ : ℕ}, r₀ < k →
      twoLadderWtU α = 1 → twoLadderWtX α = (r₀ + 1) / 2 → twoLadderWtY α = r₀ / 2 →
      ∀ r : ℕ, (dnfP r).eval α = decide (r ≤ r₀) := by
    intro α r₀ hr₀ hU hX hY r
    dsimp only [dnfP]
    split_ifs with h1 h2 h3
    · rw [Bool.eq_iff_iff, decide_eq_true_eq, DNF.eval_eq_true_iff]
      simp only [List.not_mem_nil, false_and, exists_false, false_iff]; omega
    · rw [Bool.eq_iff_iff, eval_thresholdDNF_iff, hSU, hU, decide_eq_true_eq]; omega
    · rw [eval_andDNF, Bool.eq_iff_iff, Bool.and_eq_true, eval_thresholdDNF_iff,
        eval_thresholdDNF_iff, hSU, hSX, hU, hX, decide_eq_true_eq]
      omega
    · rw [eval_andDNF, Bool.eq_iff_iff, Bool.and_eq_true, eval_thresholdDNF_iff,
        eval_thresholdDNF_iff, hSU, hSY, hU, hY, decide_eq_true_eq]
      omega
  have hevalP_neg : ∀ {α : Fin N → Bool}, twoLadderWtU α = 0 →
      ∀ r : ℕ, (dnfP r).eval α = false := by
    intro α hU r
    dsimp only [dnfP]
    split_ifs with h1 h2 h3
    · rw [Bool.eq_false_iff, ne_eq, DNF.eval_eq_true_iff]; simp
    · rw [Bool.eq_false_iff, ne_eq, eval_thresholdDNF_iff, hSU, hU]; omega
    · rw [eval_andDNF, Bool.eq_false_iff, ne_eq, Bool.and_eq_true, eval_thresholdDNF_iff,
        hSU, hU]; omega
    · rw [eval_andDNF, Bool.eq_false_iff, ne_eq, Bool.and_eq_true, eval_thresholdDNF_iff,
        hSU, hU]; omega
  have hevalM_pos : ∀ {α : Fin N → Bool} {r₀ : ℕ}, r₀ < k →
      twoLadderWtV α = 1 → twoLadderWtX α = (r₀ + 1) / 2 → twoLadderWtY α = r₀ / 2 →
      ∀ r : ℕ, (dnfM r).eval α = decide (r ≤ r₀) := by
    intro α r₀ hr₀ hV hX hY r
    dsimp only [dnfM]
    split_ifs with h1 h2 h3
    · rw [Bool.eq_iff_iff, decide_eq_true_eq, DNF.eval_eq_true_iff]
      simp only [List.not_mem_nil, false_and, exists_false, false_iff]; omega
    · rw [Bool.eq_iff_iff, eval_thresholdDNF_iff, hSV, hV, decide_eq_true_eq]; omega
    · rw [eval_andDNF, Bool.eq_iff_iff, Bool.and_eq_true, eval_thresholdDNF_iff,
        eval_thresholdDNF_iff, hSV, hSX, hV, hX, decide_eq_true_eq]
      omega
    · rw [eval_andDNF, Bool.eq_iff_iff, Bool.and_eq_true, eval_thresholdDNF_iff,
        eval_thresholdDNF_iff, hSV, hSY, hV, hY, decide_eq_true_eq]
      omega
  have hevalM_neg : ∀ {α : Fin N → Bool}, twoLadderWtV α = 0 →
      ∀ r : ℕ, (dnfM r).eval α = false := by
    intro α hV r
    dsimp only [dnfM]
    split_ifs with h1 h2 h3
    · rw [Bool.eq_false_iff, ne_eq, DNF.eval_eq_true_iff]; simp
    · rw [Bool.eq_false_iff, ne_eq, eval_thresholdDNF_iff, hSV, hV]; omega
    · rw [eval_andDNF, Bool.eq_false_iff, ne_eq, Bool.and_eq_true, eval_thresholdDNF_iff,
        hSV, hV]; omega
    · rw [eval_andDNF, Bool.eq_false_iff, ne_eq, Bool.and_eq_true, eval_thresholdDNF_iff,
        hSV, hV]; omega
  let T : RandNPOracleDTree (Fin N) 1 Bool :=
    { size := 2 * k
      size_pos := by omega
      tree := fun idx =>
        if idx.val < k then
          let s := idx.val
          .leaf ⟨fun _ => dnfP (s + 1) ++ dnfM s,
            fun b => if s % 2 = 0 then b 0 else !b 0⟩
        else
          let s := idx.val - k
          .leaf ⟨fun _ => dnfP s ++ dnfM (s + 1),
            fun b => if s % 2 = 0 then !b 0 else b 0⟩ }
  have hcomp : T.ComputesBPP (1 / (k : ℝ)) (twoLadderFn k N) := by
    intro α hα
    rw [mem_twoLadderFn_dom_iff] at hα
    obtain ⟨r₀, hr₀, hUV, hX, hY⟩ := hα
    -- Split `Fin (2 * k)` into Set 1 (`s`) and Set 2 (`k + s`) over `s : Fin k`.
    have hcard_eq : (Finset.univ.filter fun idx : Fin (2 * k) =>
        npOracleDTreeEval (T.tree idx) α = (twoLadderFn k N).val α).card = k + 1 := by
      let f1 (s : Fin k) : Bool :=
        npOracleDTreeEval (T.tree ⟨s.val, show s.val < 2 * k by omega⟩) α
      let f2 (s : Fin k) : Bool :=
        npOracleDTreeEval (T.tree ⟨k + s.val, show k + s.val < 2 * k by omega⟩) α
      have hsplit : (Finset.univ.filter fun idx : Fin (2 * k) =>
          npOracleDTreeEval (T.tree idx) α = (twoLadderFn k N).val α).card =
          ∑ s : Fin k, ((if f1 s = (twoLadderFn k N).val α then 1 else 0) +
            (if f2 s = (twoLadderFn k N).val α then 1 else 0)) := by
        rw [Finset.card_filter]
        let e : Fin (2 * k) ≃ Bool × Fin k :=
          { toFun := fun idx => if h : idx.val < k then (false, ⟨idx.val, h⟩)
              else (true, ⟨idx.val - k, by omega⟩)
            invFun := fun p => if p.1 then ⟨k + p.2.val, by omega⟩ else ⟨p.2.val, by omega⟩
            left_inv := fun idx => by
              by_cases h : idx.val < k
              · simp [h]
              · simp only [h, ↓reduceDIte, ↓reduceIte]
                ext; dsimp only; omega
            right_inv := fun ⟨b, s⟩ => by
              cases b
              · simp [s.isLt]
              · have h1 : ¬ (k + s.val < k) := by omega
                simp [h1] }
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, e, Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte,
          f1, f2]
        rw [add_comm, ← Finset.sum_add_distrib]
      have hpair : ∀ s : Fin k,
          (if f1 s = (twoLadderFn k N).val α then (1 : ℕ) else 0) +
          (if f2 s = (twoLadderFn k N).val α then 1 else 0) =
            if s.val = r₀ then 2 else 1 := by
        intro s
        have hnot_add : ∀ (b t : Bool),
            (if b = t then (1 : ℕ) else 0) + (if (!b) = t then 1 else 0) = 1 := by
          intro b t; cases b <;> cases t <;> rfl
        have hf1 : f1 s = (if s.val % 2 = 0 then ((dnfP (s.val + 1)).eval α || (dnfM s.val).eval α)
            else !((dnfP (s.val + 1)).eval α || (dnfM s.val).eval α)) := by
          simp only [f1, T, s.isLt, ↓reduceIte, npOracleDTreeEval_leaf,
            NPOracleLeaf.eval_eq, hdnf_append]
        have hf2 : f2 s = (if s.val % 2 = 0 then !((dnfP s.val).eval α || (dnfM (s.val + 1)).eval α)
            else ((dnfP s.val).eval α || (dnfM (s.val + 1)).eval α)) := by
          have hnot : ¬ (k + s.val < k) := by omega
          have hsub : k + s.val - k = s.val := by omega
          simp only [f2, T, hnot, ↓reduceIte, hsub, npOracleDTreeEval_leaf,
            NPOracleLeaf.eval_eq, hdnf_append]
        rw [hf1, hf2]
        rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩
        · have hval : (twoLadderFn k N).val α = decide (r₀ % 2 = 1) := by
            rw [twoLadderFn_val_eq, decide_eq_decide]; omega
          rw [hval, hevalP_pos hr₀ hU hX hY, hevalP_pos hr₀ hU hX hY,
            hevalM_neg hV, hevalM_neg hV]
          simp only [Bool.or_false]
          rcases lt_trichotomy s.val r₀ with hlt | heq | hgt
          · have h1 : decide (s.val + 1 ≤ r₀) = true := decide_eq_true (by omega)
            have h2 : decide (s.val ≤ r₀) = true := decide_eq_true (by omega)
            have hne : s.val ≠ r₀ := by omega
            rw [h1, h2, ite_eq_right_iff.mpr fun h => absurd h hne]
            by_cases hs : s.val % 2 = 0
            · simp only [hs, ↓reduceIte]; exact hnot_add true _
            · simp only [hs, ↓reduceIte]; exact hnot_add false _
          · have h1 : decide (s.val + 1 ≤ r₀) = false := decide_eq_false (by omega)
            have h2 : decide (s.val ≤ r₀) = true := decide_eq_true (by omega)
            rw [h1, h2, ite_eq_left_iff.mpr fun h => absurd heq h]
            by_cases hs : s.val % 2 = 0
            · have : decide (r₀ % 2 = 1) = false := decide_eq_false (by omega)
              simp only [hs, ↓reduceIte, this]; rfl
            · have : decide (r₀ % 2 = 1) = true := decide_eq_true (by omega)
              simp only [hs, ↓reduceIte, this]; rfl
          · have h1 : decide (s.val + 1 ≤ r₀) = false := decide_eq_false (by omega)
            have h2 : decide (s.val ≤ r₀) = false := decide_eq_false (by omega)
            have hne : s.val ≠ r₀ := by omega
            rw [h1, h2, ite_eq_right_iff.mpr fun h => absurd h hne]
            by_cases hs : s.val % 2 = 0
            · simp only [hs, ↓reduceIte]; exact hnot_add false _
            · simp only [hs, ↓reduceIte]; exact hnot_add true _
        · have hval : (twoLadderFn k N).val α = decide (r₀ % 2 = 0) := by
            rw [twoLadderFn_val_eq, decide_eq_decide]; omega
          rw [hval, hevalP_neg hU, hevalP_neg hU,
            hevalM_pos hr₀ hV hX hY, hevalM_pos hr₀ hV hX hY]
          simp only [Bool.false_or]
          rcases lt_trichotomy s.val r₀ with hlt | heq | hgt
          · have h1 : decide (s.val + 1 ≤ r₀) = true := decide_eq_true (by omega)
            have h2 : decide (s.val ≤ r₀) = true := decide_eq_true (by omega)
            have hne : s.val ≠ r₀ := by omega
            rw [h1, h2, ite_eq_right_iff.mpr fun h => absurd h hne]
            by_cases hs : s.val % 2 = 0
            · simp only [hs, ↓reduceIte]; exact hnot_add true _
            · simp only [hs, ↓reduceIte]; exact hnot_add false _
          · have h1 : decide (s.val + 1 ≤ r₀) = false := decide_eq_false (by omega)
            have h2 : decide (s.val ≤ r₀) = true := decide_eq_true (by omega)
            rw [h1, h2, ite_eq_left_iff.mpr fun h => absurd heq h]
            by_cases hs : s.val % 2 = 0
            · have : decide (r₀ % 2 = 0) = true := decide_eq_true (by omega)
              simp only [hs, ↓reduceIte, this]; rfl
            · have : decide (r₀ % 2 = 0) = false := decide_eq_false (by omega)
              simp only [hs, ↓reduceIte, this]; rfl
          · have h1 : decide (s.val + 1 ≤ r₀) = false := decide_eq_false (by omega)
            have h2 : decide (s.val ≤ r₀) = false := decide_eq_false (by omega)
            have hne : s.val ≠ r₀ := by omega
            rw [h1, h2, ite_eq_right_iff.mpr fun h => absurd h hne]
            by_cases hs : s.val % 2 = 0
            · simp only [hs, ↓reduceIte]; exact hnot_add false _
            · simp only [hs, ↓reduceIte]; exact hnot_add true _
      rw [hsplit]
      calc ∑ s : Fin k, ((if f1 s = (twoLadderFn k N).val α then 1 else 0) +
              (if f2 s = (twoLadderFn k N).val α then 1 else 0))
          = ∑ s : Fin k, (if s.val = r₀ then 2 else 1) := Finset.sum_congr rfl fun s _ => hpair s
        _ = ∑ s : Fin k, (1 + if s = ⟨r₀, hr₀⟩ then 1 else 0) :=
            Finset.sum_congr rfl fun s _ => by
              by_cases h : s.val = r₀
              · have he : s = ⟨r₀, hr₀⟩ := Fin.ext h
                simp [he]
              · have hne : s ≠ ⟨r₀, hr₀⟩ := fun he => h (congrArg Fin.val he)
                simp [h, hne]
        _ = k + 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one, Finset.sum_ite_eq',
              ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ _) h]
    change ((1 : ℝ) / 2 + 1 / 2 * (1 / (k : ℝ))) * (2 * k : ℕ) ≤ _
    rw [hcard_eq]
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    push_cast
    field_simp [ne_of_gt hkpos]
    linarith
  have hcost : T.cost ≤ (k + 1) / 2 + 1 := by
    have hh : T.height ≤ 0 := by
      rw [RandNPOracleDTree.height_le_iff]
      intro idx; dsimp only [T]
      by_cases h : idx.val < k <;> simp only [h, ↓reduceIte] <;> rfl
    have hw : T.maxWidth ≤ (k + 1) / 2 + 1 := by
      rw [RandNPOracleDTree.maxWidth_le_iff]
      intro idx; dsimp only [T]
      by_cases h : idx.val < k
      · simp only [h, ↓reduceIte, npOracleDTreeMaxWidth_leaf, NPOracleLeaf.maxWidth_le_iff]
        intro _; exact hwidth_append _ _ _ (hwidthP _) (hwidthM _)
      · simp only [h, ↓reduceIte, npOracleDTreeMaxWidth_leaf, NPOracleLeaf.maxWidth_le_iff]
        intro _; exact hwidth_append _ _ _ (hwidthP _) (hwidthM _)
    rw [RandNPOracleDTree.cost_eq]; omega
  exact (bppNPdtCost_le T hcomp).trans (Nat.cast_le.mpr hcost)

/-! ### Decision-Tree Lower Bound -/

private def tlEmbU (N : ℕ) (p : Fin (N / 4)) : Fin N := ⟨4 * p.val, by omega⟩
private def tlEmbX (N : ℕ) (p : Fin (N / 4)) : Fin N := ⟨4 * p.val + 1, by omega⟩
private def tlEmbV (N : ℕ) (p : Fin (N / 4)) : Fin N := ⟨4 * p.val + 2, by omega⟩
private def tlEmbY (N : ℕ) (p : Fin (N / 4)) : Fin N := ⟨4 * p.val + 3, by omega⟩
private def tlEmbStep (N t : ℕ) (p : Fin (N / 4)) : Fin N :=
  if t % 2 = 0 then tlEmbX N p else tlEmbY N p

private def tlRungP (k N : ℕ) (π : Fin (k + 1) → Fin (N / 4)) (r : ℕ) : Fin N → Bool :=
  fun j => decide (j = tlEmbU N (π ⟨0, Nat.zero_lt_succ k⟩) ∨
    ∃ t : Fin (k - 1), t.val < r ∧ j = tlEmbStep N t.val (π ⟨t.val + 2, by omega⟩))

private def tlRungM (k N : ℕ) (hk2 : 2 ≤ k) (π : Fin (k + 1) → Fin (N / 4)) (r : ℕ) :
    Fin N → Bool :=
  fun j => decide (j = tlEmbV N (π ⟨1, by omega⟩) ∨
    ∃ t : Fin (k - 1), t.val < r ∧ j = tlEmbStep N t.val (π ⟨t.val + 2, by omega⟩))

private theorem tlEmbStep_inj (N t : ℕ) : Function.Injective (tlEmbStep N t) := fun a b h => by
  have hv := congrArg Fin.val h
  dsimp only [tlEmbStep, tlEmbX, tlEmbY] at hv
  split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by omega))

private theorem tlRungP_dom {k N : ℕ} (hk2 : 2 ≤ k) (π : Fin (k + 1) → Fin (N / 4))
    (hπ : Function.Injective π) (r : Fin k) :
    tlRungP k N π r.val ∈ (twoLadderFn k N).dom ∧
    (twoLadderFn k N).val (tlRungP k N π r.val) = decide (r.val % 2 = 1) := by
  classical
  have hrlt : r.val < k := r.isLt
  have hX : twoLadderWtX (tlRungP k N π r.val) = (r.val + 1) / 2 := by
    rw [twoLadderWtX_eq]
    have hbij : (Finset.univ.filter fun j : Fin N =>
          j.val % 4 = 1 ∧ tlRungP k N π r.val j = true).card =
        (Finset.range ((r.val + 1) / 2)).card := by
      refine (Finset.card_bij
        (fun u hu => tlEmbX N (π ⟨2 * u + 2, by rw [Finset.mem_range] at hu; omega⟩))
        ?_ ?_ ?_).symm
      · intro u hu
        rw [Finset.mem_range] at hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, tlRungP, decide_eq_true_eq]
        refine ⟨by dsimp [tlEmbX]; omega, Or.inr ⟨⟨2 * u, by omega⟩, by dsimp only; omega, ?_⟩⟩
        simp [tlEmbStep]
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_range] at hu₁ hu₂
        have hv := congrArg Fin.val heq
        dsimp only [tlEmbX] at hv
        have hp : π ⟨2 * u₁ + 2, by omega⟩ = π ⟨2 * u₂ + 2, by omega⟩ := Fin.ext (by omega)
        have := congrArg Fin.val (hπ hp); dsimp at this; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, tlRungP, decide_eq_true_eq] at hj
        rcases hj.2 with rfl | ⟨t, ht, rfl⟩
        · dsimp only [tlEmbU] at hj; omega
        · have hteven : t.val % 2 = 0 := by
            by_contra hodd
            have hm := hj.1; dsimp only [tlEmbStep, tlEmbX, tlEmbY] at hm
            simp only [hodd, ↓reduceIte] at hm; omega
          refine ⟨t.val / 2, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only [tlEmbStep]; simp only [hteven, ↓reduceIte]
          congr 2; ext; dsimp; omega
    rw [hbij, Finset.card_range]
  have hY : twoLadderWtY (tlRungP k N π r.val) = r.val / 2 := by
    rw [twoLadderWtY_eq]
    have hbij : (Finset.univ.filter fun j : Fin N =>
          j.val % 4 = 3 ∧ tlRungP k N π r.val j = true).card =
        (Finset.range (r.val / 2)).card := by
      refine (Finset.card_bij
        (fun u hu => tlEmbY N (π ⟨2 * u + 1 + 2, by rw [Finset.mem_range] at hu; omega⟩))
        ?_ ?_ ?_).symm
      · intro u hu
        rw [Finset.mem_range] at hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, tlRungP, decide_eq_true_eq]
        refine ⟨by dsimp [tlEmbY]; omega, Or.inr ⟨⟨2 * u + 1, by omega⟩, by dsimp only; omega, ?_⟩⟩
        simp [tlEmbStep]
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_range] at hu₁ hu₂
        have hv := congrArg Fin.val heq
        dsimp only [tlEmbY] at hv
        have hp : π ⟨2 * u₁ + 1 + 2, by omega⟩ = π ⟨2 * u₂ + 1 + 2, by omega⟩ :=
          Fin.ext (by omega)
        have := congrArg Fin.val (hπ hp); dsimp at this; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, tlRungP, decide_eq_true_eq] at hj
        rcases hj.2 with rfl | ⟨t, ht, rfl⟩
        · dsimp only [tlEmbU] at hj; omega
        · have htodd : ¬ (t.val % 2 = 0) := by
            intro hev
            have hm := hj.1; dsimp only [tlEmbStep, tlEmbX, tlEmbY] at hm
            simp only [hev, ↓reduceIte] at hm; omega
          refine ⟨t.val / 2, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only [tlEmbStep]; simp only [htodd, ↓reduceIte]
          congr 2; ext; dsimp; omega
    rw [hbij, Finset.card_range]
  have hU : twoLadderWtU (tlRungP k N π r.val) = 1 := by
    rw [twoLadderWtU_eq]
    have hset : (Finset.univ.filter fun j : Fin N =>
        j.val % 4 = 0 ∧ tlRungP k N π r.val j = true) =
        {tlEmbU N (π ⟨0, Nat.zero_lt_succ k⟩)} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        tlRungP, decide_eq_true_eq]
      constructor
      · rintro ⟨hmod, h | ⟨t, _, rfl⟩⟩
        · exact h
        · dsimp only [tlEmbStep, tlEmbX, tlEmbY] at hmod
          split_ifs at hmod <;> (dsimp only at hmod; omega)
      · rintro rfl; exact ⟨by dsimp [tlEmbU]; omega, Or.inl rfl⟩
    rw [hset, Finset.card_singleton]
  have hV : twoLadderWtV (tlRungP k N π r.val) = 0 := by
    rw [twoLadderWtV_eq, Finset.card_eq_zero]; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      tlRungP, decide_eq_true_eq]
    rintro ⟨hmod, rfl | ⟨t, _, rfl⟩⟩
    · dsimp only [tlEmbU] at hmod; omega
    · dsimp only [tlEmbStep, tlEmbX, tlEmbY] at hmod
      split_ifs at hmod <;> (dsimp only at hmod; omega)
  refine ⟨?_, ?_⟩
  · rw [mem_twoLadderFn_dom_iff]; exact ⟨r.val, r.isLt, Or.inl ⟨hU, hV⟩, hX, hY⟩
  · rw [twoLadderFn_val_eq, hU, hV, hX, hY, decide_eq_decide]; omega

private theorem tlRungM_dom {k N : ℕ} (hk2 : 2 ≤ k) (π : Fin (k + 1) → Fin (N / 4))
    (hπ : Function.Injective π) (r : Fin k) :
    tlRungM k N hk2 π r.val ∈ (twoLadderFn k N).dom ∧
    (twoLadderFn k N).val (tlRungM k N hk2 π r.val) = decide (r.val % 2 = 0) := by
  classical
  have hrlt : r.val < k := r.isLt
  have hX : twoLadderWtX (tlRungM k N hk2 π r.val) = (r.val + 1) / 2 := by
    rw [twoLadderWtX_eq]
    have hbij : (Finset.univ.filter fun j : Fin N =>
          j.val % 4 = 1 ∧ tlRungM k N hk2 π r.val j = true).card =
        (Finset.range ((r.val + 1) / 2)).card := by
      refine (Finset.card_bij
        (fun u hu => tlEmbX N (π ⟨2 * u + 2, by rw [Finset.mem_range] at hu; omega⟩))
        ?_ ?_ ?_).symm
      · intro u hu
        rw [Finset.mem_range] at hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, tlRungM, decide_eq_true_eq]
        refine ⟨by dsimp [tlEmbX]; omega, Or.inr ⟨⟨2 * u, by omega⟩, by dsimp only; omega, ?_⟩⟩
        simp [tlEmbStep]
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_range] at hu₁ hu₂
        have hv := congrArg Fin.val heq
        dsimp only [tlEmbX] at hv
        have hp : π ⟨2 * u₁ + 2, by omega⟩ = π ⟨2 * u₂ + 2, by omega⟩ := Fin.ext (by omega)
        have := congrArg Fin.val (hπ hp); dsimp at this; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, tlRungM, decide_eq_true_eq] at hj
        rcases hj.2 with rfl | ⟨t, ht, rfl⟩
        · dsimp only [tlEmbV] at hj; omega
        · have hteven : t.val % 2 = 0 := by
            by_contra hodd
            have hm := hj.1; dsimp only [tlEmbStep, tlEmbX, tlEmbY] at hm
            simp only [hodd, ↓reduceIte] at hm; omega
          refine ⟨t.val / 2, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only [tlEmbStep]; simp only [hteven, ↓reduceIte]
          congr 2; ext; dsimp; omega
    rw [hbij, Finset.card_range]
  have hY : twoLadderWtY (tlRungM k N hk2 π r.val) = r.val / 2 := by
    rw [twoLadderWtY_eq]
    have hbij : (Finset.univ.filter fun j : Fin N =>
          j.val % 4 = 3 ∧ tlRungM k N hk2 π r.val j = true).card =
        (Finset.range (r.val / 2)).card := by
      refine (Finset.card_bij
        (fun u hu => tlEmbY N (π ⟨2 * u + 1 + 2, by rw [Finset.mem_range] at hu; omega⟩))
        ?_ ?_ ?_).symm
      · intro u hu
        rw [Finset.mem_range] at hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, tlRungM, decide_eq_true_eq]
        refine ⟨by dsimp [tlEmbY]; omega, Or.inr ⟨⟨2 * u + 1, by omega⟩, by dsimp only; omega, ?_⟩⟩
        simp [tlEmbStep]
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_range] at hu₁ hu₂
        have hv := congrArg Fin.val heq
        dsimp only [tlEmbY] at hv
        have hp : π ⟨2 * u₁ + 1 + 2, by omega⟩ = π ⟨2 * u₂ + 1 + 2, by omega⟩ :=
          Fin.ext (by omega)
        have := congrArg Fin.val (hπ hp); dsimp at this; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, tlRungM, decide_eq_true_eq] at hj
        rcases hj.2 with rfl | ⟨t, ht, rfl⟩
        · dsimp only [tlEmbV] at hj; omega
        · have htodd : ¬ (t.val % 2 = 0) := by
            intro hev
            have hm := hj.1; dsimp only [tlEmbStep, tlEmbX, tlEmbY] at hm
            simp only [hev, ↓reduceIte] at hm; omega
          refine ⟨t.val / 2, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only [tlEmbStep]; simp only [htodd, ↓reduceIte]
          congr 2; ext; dsimp; omega
    rw [hbij, Finset.card_range]
  have hU : twoLadderWtU (tlRungM k N hk2 π r.val) = 0 := by
    rw [twoLadderWtU_eq, Finset.card_eq_zero]; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      tlRungM, decide_eq_true_eq]
    rintro ⟨hmod, rfl | ⟨t, _, rfl⟩⟩
    · dsimp only [tlEmbV] at hmod; omega
    · dsimp only [tlEmbStep, tlEmbX, tlEmbY] at hmod
      split_ifs at hmod <;> (dsimp only at hmod; omega)
  have hV : twoLadderWtV (tlRungM k N hk2 π r.val) = 1 := by
    rw [twoLadderWtV_eq]
    have hset : (Finset.univ.filter fun j : Fin N =>
        j.val % 4 = 2 ∧ tlRungM k N hk2 π r.val j = true) = {tlEmbV N (π ⟨1, by omega⟩)} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        tlRungM, decide_eq_true_eq]
      constructor
      · rintro ⟨hmod, h | ⟨t, _, rfl⟩⟩
        · exact h
        · dsimp only [tlEmbStep, tlEmbX, tlEmbY] at hmod
          split_ifs at hmod <;> (dsimp only at hmod; omega)
      · rintro rfl; exact ⟨by dsimp [tlEmbV]; omega, Or.inl rfl⟩
    rw [hset, Finset.card_singleton]
  refine ⟨?_, ?_⟩
  · rw [mem_twoLadderFn_dom_iff]; exact ⟨r.val, r.isLt, Or.inr ⟨hU, hV⟩, hX, hY⟩
  · rw [twoLadderFn_val_eq, hU, hV, hX, hY, decide_eq_decide]; omega

/-- **Theorem 1(iv) Decision-Tree Lower Bound**: for all `1 ≤ q < k`, `δ > 0`, and
`N ≥ 16 * (k + 1) ^ 2`, every `BPP_{q/k + δ}^{NP||[q]}` decision tree computing `twoLadderFn k N`
has cost `Ω(δ N / (k * q))`. -/
theorem twoLadder_lb {q k N : ℕ} (hq1 : 1 ≤ q) (hqk : q < k) {δ : ℝ} (hδ : 0 < δ)
    (hN : 16 * (k + 1) ^ 2 ≤ N)
    (T : RandNPOracleDTree (Fin N) q Bool)
    (hT : T.ComputesBPP ((q : ℝ) / (k : ℝ) + δ) (twoLadderFn k N)) :
    δ * (N : ℝ) ≤ 40 * ((k + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ) := by
  classical
  have hk2 : 2 ≤ k := by omega
  let m := N / 4
  have hm_ge : 4 * (k + 1) ^ 2 ≤ m := by omega
  have hm_pos : 0 < m := by nlinarith
  have hm3 : 3 ≤ m := by nlinarith
  let good (t : NPOracleDTree (Fin N) q Bool) (π : Fin (k + 1) → Fin m) : Prop :=
    tlEmbU N (π ⟨0, by omega⟩) ∉ allZeroPath t ∧
    tlEmbV N (π ⟨1, by omega⟩) ∉ allZeroPath t ∧
    (∀ r : Fin (k - 1), tlEmbStep N r.val (π ⟨r.val + 2, by omega⟩) ∉ allZeroPath t) ∧
    (∀ (r : Fin (k - 1)) (i : Fin q),
      ((allZeroLeaf t).dnfs i).eval (tlRungP k N π r.val) = true →
        ((allZeroLeaf t).dnfs i).eval (tlRungP k N π (r.val + 1)) = true) ∧
    (∀ (r : Fin (k - 1)) (i : Fin q),
      ((allZeroLeaf t).dnfs i).eval (tlRungM k N hk2 π r.val) = true →
        ((allZeroLeaf t).dnfs i).eval (tlRungM k N hk2 π (r.val + 1)) = true)
  let Inj : Finset (Fin (k + 1) → Fin m) :=
    Finset.univ.filter fun π => Function.Injective π
  have hbad_le : ∀ t : NPOracleDTree (Fin N) q Bool,
      (Inj.filter fun π => ¬ good t π).card ≤
        (k + 1) * (2 * q + 1) * (t.depth + npOracleDTreeMaxWidth t) * m ^ k := by
    intro t
    let S : Finset (Fin m) :=
      ((allZeroPath t).filter fun j : Fin N => j.val / 4 < m).attach.image
        fun ⟨j, hj⟩ => ⟨j.val / 4, (Finset.mem_filter.mp hj).2⟩
    have hS_card : S.card ≤ t.depth :=
      (Finset.card_image_le).trans
        (by
          rw [Finset.card_attach]
          exact (Finset.card_filter_le _ _).trans (card_allZeroPath_le t))
    have hhit_mem : ∀ p : Fin m,
        (tlEmbU N p ∈ allZeroPath t ∨ tlEmbV N p ∈ allZeroPath t ∨
          tlEmbX N p ∈ allZeroPath t ∨ tlEmbY N p ∈ allZeroPath t) → p ∈ S := by
      intro p hp
      simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      rcases hp with h | h | h | h
      · refine ⟨tlEmbU N p, Finset.mem_filter.mpr ⟨h, by dsimp [tlEmbU]; omega⟩, ?_⟩
        ext; dsimp [tlEmbU]; omega
      · refine ⟨tlEmbV N p, Finset.mem_filter.mpr ⟨h, by dsimp [tlEmbV]; omega⟩, ?_⟩
        ext; dsimp [tlEmbV]; omega
      · refine ⟨tlEmbX N p, Finset.mem_filter.mpr ⟨h, by dsimp [tlEmbX]; omega⟩, ?_⟩
        ext; dsimp [tlEmbX]; omega
      · refine ⟨tlEmbY N p, Finset.mem_filter.mpr ⟨h, by dsimp [tlEmbY]; omega⟩, ?_⟩
        ext; dsimp [tlEmbY]; omega
    let BPath := Finset.univ.filter fun π : Fin (k + 1) → Fin m => ∃ r : Fin (k + 1), π r ∈ S
    let BP (r : Fin (k - 1)) (i : Fin q) := Finset.univ.filter fun π : Fin (k + 1) → Fin m =>
      Function.Injective π ∧
      ((allZeroLeaf t).dnfs i).eval (tlRungP k N π r.val) = true ∧
      ((allZeroLeaf t).dnfs i).eval (tlRungP k N π (r.val + 1)) = false
    let BM (r : Fin (k - 1)) (i : Fin q) := Finset.univ.filter fun π : Fin (k + 1) → Fin m =>
      Function.Injective π ∧
      ((allZeroLeaf t).dnfs i).eval (tlRungM k N hk2 π r.val) = true ∧
      ((allZeroLeaf t).dnfs i).eval (tlRungM k N hk2 π (r.val + 1)) = false
    have hsub : (Inj.filter fun π => ¬ good t π) ⊆
        BPath ∪ ((Finset.univ.biUnion fun r => Finset.univ.biUnion fun i => BP r i) ∪
          (Finset.univ.biUnion fun r => Finset.univ.biUnion fun i => BM r i)) := by
      intro π hπ
      simp only [Inj, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      by_contra hnot
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, BPath, BP, BM, not_or, not_exists, not_and] at hnot
      apply hπ.2
      refine ⟨fun h => hnot.1 ⟨0, by omega⟩ (hhit_mem _ (Or.inl h)),
        fun h => hnot.1 ⟨1, by omega⟩ (hhit_mem _ (Or.inr (Or.inl h))),
        fun r h => hnot.1 ⟨r.val + 2, by omega⟩ (hhit_mem _ ?_),
        fun r i h1 => Bool.eq_true_of_not_eq_false (hnot.2.1 r i hπ.1 h1),
        fun r i h1 => Bool.eq_true_of_not_eq_false (hnot.2.2 r i hπ.1 h1)⟩
      dsimp only [tlEmbStep] at h; split_ifs at h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have hBPath : BPath.card ≤ (k + 1) * t.depth * m ^ k := by
      have h1 := card_hits_finset_le (k + 1) m S
      simp only [Nat.add_sub_cancel] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS_card))
    have hBP : (Finset.univ.biUnion fun r => Finset.univ.biUnion fun i => BP r i).card ≤
        (k - 1) * q * (npOracleDTreeMaxWidth t * m ^ k) := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ r : Fin (k - 1), (Finset.univ.biUnion fun i => BP r i).card
          ≤ ∑ _ : Fin (k - 1), q * (npOracleDTreeMaxWidth t * m ^ k) := by
            refine Finset.sum_le_sum fun r _ => (Finset.card_biUnion_le).trans ?_
            calc ∑ i : Fin q, (BP r i).card
                ≤ ∑ _ : Fin q, npOracleDTreeMaxWidth t * m ^ k := Finset.sum_le_sum fun i _ => by
                  have hindep : ∀ π π' : Fin (k + 1) → Fin m,
                      (∀ u ≠ (⟨r.val + 2, by omega⟩ : Fin (k + 1)), π u = π' u) →
                      tlRungP k N π r.val = tlRungP k N π' r.val := by
                    intro π π' hne; funext j; simp only [tlRungP]; congr 1; apply propext
                    have h0 : π ⟨0, Nat.zero_lt_succ k⟩ = π' ⟨0, Nat.zero_lt_succ k⟩ := hne _ (by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    rw [h0]
                    refine or_congr Iff.rfl (exists_congr fun u => and_congr_right fun hu => ?_)
                    have h1 : π ⟨u.val + 2, by omega⟩ = π' ⟨u.val + 2, by omega⟩ := hne _ (by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    rw [h1]
                  have hstep : ∀ π : Fin (k + 1) → Fin m, Function.Injective π →
                      ∀ j : Fin N, j ≠ tlEmbStep N r.val (π ⟨r.val + 2, by omega⟩) →
                        tlRungP k N π r.val j = tlRungP k N π (r.val + 1) j := by
                    intro π _ j hj
                    simp only [tlRungP, decide_eq_decide]
                    constructor
                    · rintro (h | ⟨u, hu, he⟩)
                      · exact Or.inl h
                      · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, he⟩
                    · rintro (h | ⟨u, hu, he⟩)
                      · exact Or.inl h
                      · refine Or.inr ⟨u, ?_, he⟩
                        by_cases hur : u.val = r.val
                        · have hue : u = r := Fin.ext hur
                          subst hue; exact absurd he hj
                        · omega
                  have h1 := card_monotone_fail_le (k + 1) m ⟨r.val + 2, by omega⟩
                    (tlEmbStep N r.val) (tlEmbStep_inj N r.val)
                    (fun π => tlRungP k N π r.val) (fun π => tlRungP k N π (r.val + 1))
                    hindep hstep ((allZeroLeaf t).dnfs i)
                  simp only [Nat.add_sub_cancel] at h1
                  exact h1.trans (Nat.mul_le_mul_right _
                    ((NPOracleLeaf.dnfWidth_le_maxWidth (allZeroLeaf t) i).trans
                      (allZeroLeaf_maxWidth_le t)))
              _ = q * (npOracleDTreeMaxWidth t * m ^ k) := by simp
        _ = (k - 1) * q * (npOracleDTreeMaxWidth t * m ^ k) := by simp [mul_assoc]
    have hBM : (Finset.univ.biUnion fun r => Finset.univ.biUnion fun i => BM r i).card ≤
        (k - 1) * q * (npOracleDTreeMaxWidth t * m ^ k) := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ r : Fin (k - 1), (Finset.univ.biUnion fun i => BM r i).card
          ≤ ∑ _ : Fin (k - 1), q * (npOracleDTreeMaxWidth t * m ^ k) := by
            refine Finset.sum_le_sum fun r _ => (Finset.card_biUnion_le).trans ?_
            calc ∑ i : Fin q, (BM r i).card
                ≤ ∑ _ : Fin q, npOracleDTreeMaxWidth t * m ^ k := Finset.sum_le_sum fun i _ => by
                  have hindep : ∀ π π' : Fin (k + 1) → Fin m,
                      (∀ u ≠ (⟨r.val + 2, by omega⟩ : Fin (k + 1)), π u = π' u) →
                      tlRungM k N hk2 π r.val = tlRungM k N hk2 π' r.val := by
                    intro π π' hne; funext j; simp only [tlRungM]; congr 1; apply propext
                    have h1 : π ⟨1, by omega⟩ = π' ⟨1, by omega⟩ := hne _ (by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    rw [h1]
                    refine or_congr Iff.rfl (exists_congr fun u => and_congr_right fun hu => ?_)
                    have hu' : π ⟨u.val + 2, by omega⟩ = π' ⟨u.val + 2, by omega⟩ := hne _ (by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    rw [hu']
                  have hstep : ∀ π : Fin (k + 1) → Fin m, Function.Injective π →
                      ∀ j : Fin N, j ≠ tlEmbStep N r.val (π ⟨r.val + 2, by omega⟩) →
                        tlRungM k N hk2 π r.val j = tlRungM k N hk2 π (r.val + 1) j := by
                    intro π _ j hj
                    simp only [tlRungM, decide_eq_decide]
                    constructor
                    · rintro (h | ⟨u, hu, he⟩)
                      · exact Or.inl h
                      · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, he⟩
                    · rintro (h | ⟨u, hu, he⟩)
                      · exact Or.inl h
                      · refine Or.inr ⟨u, ?_, he⟩
                        by_cases hur : u.val = r.val
                        · have hue : u = r := Fin.ext hur
                          subst hue; exact absurd he hj
                        · omega
                  have h1 := card_monotone_fail_le (k + 1) m ⟨r.val + 2, by omega⟩
                    (tlEmbStep N r.val) (tlEmbStep_inj N r.val)
                    (fun π => tlRungM k N hk2 π r.val) (fun π => tlRungM k N hk2 π (r.val + 1))
                    hindep hstep ((allZeroLeaf t).dnfs i)
                  simp only [Nat.add_sub_cancel] at h1
                  exact h1.trans (Nat.mul_le_mul_right _
                    ((NPOracleLeaf.dnfWidth_le_maxWidth (allZeroLeaf t) i).trans
                      (allZeroLeaf_maxWidth_le t)))
              _ = q * (npOracleDTreeMaxWidth t * m ^ k) := by simp
        _ = (k - 1) * q * (npOracleDTreeMaxWidth t * m ^ k) := by simp [mul_assoc]
    have hcard := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hsum_le : (k + 1) * t.depth * m ^ k +
        ((k - 1) * q * (npOracleDTreeMaxWidth t * m ^ k) +
         (k - 1) * q * (npOracleDTreeMaxWidth t * m ^ k)) ≤
        (k + 1) * (2 * q + 1) * (t.depth + npOracleDTreeMaxWidth t) * m ^ k := by
      have hk1 : k - 1 ≤ k + 1 := by omega
      have h1a : (k + 1) * t.depth ≤ (k + 1) * (2 * q + 1) * t.depth :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      have h1b : 2 * (k - 1) * q ≤ (k + 1) * (2 * q + 1) := by
        calc 2 * (k - 1) * q = (k - 1) * (2 * q) := by ring
          _ ≤ (k + 1) * (2 * q + 1) := Nat.mul_le_mul hk1 (by omega)
      have h1 : (k + 1) * t.depth + (2 * (k - 1) * q) * npOracleDTreeMaxWidth t ≤
          (k + 1) * (2 * q + 1) * (t.depth + npOracleDTreeMaxWidth t) := by
        rw [Nat.mul_add]
        exact Nat.add_le_add h1a (Nat.mul_le_mul_right _ h1b)
      calc (k + 1) * t.depth * m ^ k +
            ((k - 1) * q * (npOracleDTreeMaxWidth t * m ^ k) +
             (k - 1) * q * (npOracleDTreeMaxWidth t * m ^ k))
          = ((k + 1) * t.depth + (2 * (k - 1) * q) * npOracleDTreeMaxWidth t) * m ^ k := by ring
        _ ≤ ((k + 1) * (2 * q + 1) * (t.depth + npOracleDTreeMaxWidth t)) * m ^ k :=
            Nat.mul_le_mul_right _ h1
    exact hcard.trans ((Nat.add_le_add hBPath (Nat.add_le_add hBP hBM)).trans hsum_le)
  -- Good-tuple bound via `monotone_two_ladder_bound`!
  have hgood_bound : ∀ (t : NPOracleDTree (Fin N) q Bool) (π : Fin (k + 1) → Fin m),
      Function.Injective π → good t π →
      (Finset.univ.filter fun r : Fin k =>
        npOracleDTreeEval t (tlRungP k N π r.val) =
          (twoLadderFn k N).val (tlRungP k N π r.val)).card +
      (Finset.univ.filter fun r : Fin k =>
        npOracleDTreeEval t (tlRungM k N hk2 π r.val) =
          (twoLadderFn k N).val (tlRungM k N hk2 π r.val)).card ≤
        k + q := by
    intro t π hπ ⟨hU0, hV0, hS0, hMP, hMM⟩
    let leaf := allZeroLeaf t
    let φP : Fin k → Fin q → Bool := fun r i => (leaf.dnfs i).eval (tlRungP k N π r.val)
    let φM : Fin k → Fin q → Bool := fun r i => (leaf.dnfs i).eval (tlRungM k N hk2 π r.val)
    have hevalP : ∀ r : Fin k, npOracleDTreeEval t (tlRungP k N π r.val) = leaf.out (φP r) := by
      intro r
      rw [npOracleDTreeEval_eq, eval_eq_allZeroLeaf_of_false t]
      · rfl
      · intro j hj
        simp only [tlRungP, decide_eq_false_iff_not, not_or, not_exists]
        refine ⟨fun heq => hU0 (heq ▸ hj), fun u ⟨_, heq⟩ => hS0 u (heq ▸ hj)⟩
    have hevalM : ∀ r : Fin k, npOracleDTreeEval t (tlRungM k N hk2 π r.val) = leaf.out (φM r) := by
      intro r
      rw [npOracleDTreeEval_eq, eval_eq_allZeroLeaf_of_false t]
      · rfl
      · intro j hj
        simp only [tlRungM, decide_eq_false_iff_not, not_or, not_exists]
        refine ⟨fun heq => hV0 (heq ▸ hj), fun u ⟨_, heq⟩ => hS0 u (heq ▸ hj)⟩
    have hmonoP : ∀ r₁ r₂ : Fin k, r₁.val ≤ r₂.val → ∀ i : Fin q,
        φP r₁ i = true → φP r₂ i = true := by
      intro r₁ r₂ hle i h1
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hgen : ∀ n (hn : r₁.val + n < k), φP ⟨r₁.val + n, hn⟩ i = true := by
        intro n
        induction n with
        | zero => intro hn; simpa using h1
        | succ n ih =>
          intro hn
          exact hMP ⟨r₁.val + n, by omega⟩ i (ih (by omega))
      have heq : r₂ = ⟨r₁.val + d, by omega⟩ := Fin.ext hd
      rw [heq]; exact hgen d (by omega)
    have hmonoM : ∀ r₁ r₂ : Fin k, r₁.val ≤ r₂.val → ∀ i : Fin q,
        φM r₁ i = true → φM r₂ i = true := by
      intro r₁ r₂ hle i h1
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hgen : ∀ n (hn : r₁.val + n < k), φM ⟨r₁.val + n, hn⟩ i = true := by
        intro n
        induction n with
        | zero => intro hn; simpa using h1
        | succ n ih =>
          intro hn
          exact hMM ⟨r₁.val + n, by omega⟩ i (ih (by omega))
      have heq : r₂ = ⟨r₁.val + d, by omega⟩ := Fin.ext hd
      rw [heq]; exact hgen d (by omega)
    have hEqP : (Finset.univ.filter fun r : Fin k =>
        npOracleDTreeEval t (tlRungP k N π r.val) = (twoLadderFn k N).val (tlRungP k N π r.val)) =
        (Finset.univ.filter fun r : Fin k => leaf.out (φP r) = decide (r.val % 2 = 1)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hevalP r,
        (tlRungP_dom hk2 π hπ r).2]
    have hEqM : (Finset.univ.filter fun r : Fin k =>
        npOracleDTreeEval t (tlRungM k N hk2 π r.val) =
          (twoLadderFn k N).val (tlRungM k N hk2 π r.val)) =
        (Finset.univ.filter fun r : Fin k => leaf.out (φM r) = decide (r.val % 2 = 0)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hevalM r,
        (tlRungM_dom hk2 π hπ r).2]
    rw [hEqP, hEqM]
    exact monotone_two_ladder_bound hq1 φP φM hmonoP hmonoM leaf.out
  -- Double-count over injective tuples `Inj`.
  let Total : ℕ := ∑ π ∈ Inj, ∑ r : Fin k,
    ((Finset.univ.filter fun s : Fin T.size =>
        npOracleDTreeEval (T.tree s) (tlRungP k N π r.val) =
          (twoLadderFn k N).val (tlRungP k N π r.val)).card +
     (Finset.univ.filter fun s : Fin T.size =>
        npOracleDTreeEval (T.tree s) (tlRungM k N hk2 π r.val) =
          (twoLadderFn k N).val (tlRungM k N hk2 π r.val)).card)
  have hTotal_lb : ((1 : ℝ) / 2 + 1 / 2 * ((q : ℝ) / (k : ℝ) + δ)) * (T.size : ℝ) *
      (2 * (k : ℝ)) * (Inj.card : ℝ) ≤ (Total : ℝ) := by
    have hstep : ∀ π ∈ Inj, ∀ r : Fin k,
        2 * (((1 : ℝ) / 2 + 1 / 2 * ((q : ℝ) / (k : ℝ) + δ)) * (T.size : ℝ)) ≤
        (((Finset.univ.filter fun s : Fin T.size =>
            npOracleDTreeEval (T.tree s) (tlRungP k N π r.val) =
              (twoLadderFn k N).val (tlRungP k N π r.val)).card +
          (Finset.univ.filter fun s : Fin T.size =>
            npOracleDTreeEval (T.tree s) (tlRungM k N hk2 π r.val) =
              (twoLadderFn k N).val (tlRungM k N hk2 π r.val)).card : ℕ) : ℝ) := by
      intro π hπ r
      have hπ_inj : Function.Injective π := (Finset.mem_filter.mp hπ).2
      have h1 := hT (tlRungP k N π r.val) (tlRungP_dom hk2 π hπ_inj r).1
      have h2 := hT (tlRungM k N hk2 π r.val) (tlRungM_dom hk2 π hπ_inj r).1
      push_cast; linarith
    have hsum := Finset.sum_le_sum fun π (hπ : π ∈ Inj) =>
      Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin k))) => hstep π hπ r
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hrhs : (∑ π ∈ Inj, ∑ r : Fin k,
        (((Finset.univ.filter fun s : Fin T.size =>
            npOracleDTreeEval (T.tree s) (tlRungP k N π r.val) =
              (twoLadderFn k N).val (tlRungP k N π r.val)).card +
          (Finset.univ.filter fun s : Fin T.size =>
            npOracleDTreeEval (T.tree s) (tlRungM k N hk2 π r.val) =
              (twoLadderFn k N).val (tlRungM k N hk2 π r.val)).card : ℕ) : ℝ)) = (Total : ℝ) := by
      dsimp only [Total]; push_cast; rfl
    rw [hrhs] at hsum
    linarith
  have hTotal_ub : Total ≤ T.size * ((k + q) * Inj.card +
      2 * k * ((k + 1) * (2 * q + 1) * T.cost * m ^ k)) := by
    have hswap : Total = ∑ s : Fin T.size, ∑ π ∈ Inj,
        ((Finset.univ.filter fun r : Fin k =>
            npOracleDTreeEval (T.tree s) (tlRungP k N π r.val) =
              (twoLadderFn k N).val (tlRungP k N π r.val)).card +
         (Finset.univ.filter fun r : Fin k =>
            npOracleDTreeEval (T.tree s) (tlRungM k N hk2 π r.val) =
              (twoLadderFn k N).val (tlRungM k N hk2 π r.val)).card) := by
      dsimp only [Total]
      have hinner : ∀ π ∈ Inj,
          (∑ r : Fin k,
            ((Finset.univ.filter fun s : Fin T.size =>
                npOracleDTreeEval (T.tree s) (tlRungP k N π r.val) =
                  (twoLadderFn k N).val (tlRungP k N π r.val)).card +
             (Finset.univ.filter fun s : Fin T.size =>
                npOracleDTreeEval (T.tree s) (tlRungM k N hk2 π r.val) =
                  (twoLadderFn k N).val (tlRungM k N hk2 π r.val)).card)) =
          ∑ s : Fin T.size,
            ((Finset.univ.filter fun r : Fin k =>
                npOracleDTreeEval (T.tree s) (tlRungP k N π r.val) =
                  (twoLadderFn k N).val (tlRungP k N π r.val)).card +
             (Finset.univ.filter fun r : Fin k =>
                npOracleDTreeEval (T.tree s) (tlRungM k N hk2 π r.val) =
                  (twoLadderFn k N).val (tlRungM k N hk2 π r.val)).card) := by
        intro π _
        simp only [Finset.sum_add_distrib, Finset.card_filter]
        exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    rw [hswap]
    have hper_s : ∀ s : Fin T.size,
        (∑ π ∈ Inj,
          ((Finset.univ.filter fun r : Fin k =>
              npOracleDTreeEval (T.tree s) (tlRungP k N π r.val) =
                (twoLadderFn k N).val (tlRungP k N π r.val)).card +
           (Finset.univ.filter fun r : Fin k =>
              npOracleDTreeEval (T.tree s) (tlRungM k N hk2 π r.val) =
                (twoLadderFn k N).val (tlRungM k N hk2 π r.val)).card)) ≤
          (k + q) * Inj.card + 2 * k * ((k + 1) * (2 * q + 1) * T.cost * m ^ k) := by
      intro s
      let t := T.tree s
      have ht_cost : t.depth + npOracleDTreeMaxWidth t ≤ T.cost := T.tree_cost_le s
      have hpi : ∀ π ∈ Inj,
          (Finset.univ.filter fun r : Fin k =>
              npOracleDTreeEval t (tlRungP k N π r.val) =
                (twoLadderFn k N).val (tlRungP k N π r.val)).card +
          (Finset.univ.filter fun r : Fin k =>
              npOracleDTreeEval t (tlRungM k N hk2 π r.val) =
                (twoLadderFn k N).val (tlRungM k N hk2 π r.val)).card ≤
            (k + q) + if good t π then 0 else 2 * k := by
        intro π hπ
        by_cases hg : good t π
        · simp only [hg, ↓reduceIte, add_zero]
          exact hgood_bound t π (Finset.mem_filter.mp hπ).2 hg
        · simp only [hg, ↓reduceIte]
          have h1 : (Finset.univ.filter fun r : Fin k =>
              npOracleDTreeEval t (tlRungP k N π r.val) =
                (twoLadderFn k N).val (tlRungP k N π r.val)).card ≤ k :=
            (Finset.card_filter_le _ _).trans (by simp)
          have h2 : (Finset.univ.filter fun r : Fin k =>
              npOracleDTreeEval t (tlRungM k N hk2 π r.val) =
                (twoLadderFn k N).val (tlRungM k N hk2 π r.val)).card ≤ k :=
            (Finset.card_filter_le _ _).trans (by simp)
          omega
      have hsum := Finset.sum_le_sum hpi
      conv_rhs at hsum =>
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm Inj.card (k + q)]
      have hbad_sum : (∑ π ∈ Inj, if good t π then (0 : ℕ) else 2 * k) ≤
          2 * k * ((k + 1) * (2 * q + 1) * T.cost * m ^ k) := by
        have h1 : (∑ π ∈ Inj, if good t π then (0 : ℕ) else 2 * k) =
            2 * k * (Inj.filter fun π => ¬ good t π).card := by
          rw [Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ => by split_ifs <;> simp
        rw [h1]
        exact Nat.mul_le_mul_left _ ((hbad_le t).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht_cost)))
      exact hsum.trans (Nat.add_le_add_left hbad_sum _)
    calc ∑ s : Fin T.size, _
        ≤ ∑ _ : Fin T.size, ((k + q) * Inj.card +
            2 * k * ((k + 1) * (2 * q + 1) * T.cost * m ^ k)) :=
          Finset.sum_le_sum fun s _ => hper_s s
      _ = T.size * ((k + q) * Inj.card + 2 * k * ((k + 1) * (2 * q + 1) * T.cost * m ^ k)) := by
          simp
  -- `Inj.card ≥ m^(k+1) / 2`.
  have hInj_ge : m ^ (k + 1) ≤ 2 * Inj.card := by
    have hnot : (Finset.univ.filter fun π : Fin (k + 1) → Fin m =>
        ¬ Function.Injective π).card ≤ (k + 1) * (k + 1) * m ^ k := by
      have h2 := card_not_injective_le (k + 1) m
      simpa only [Nat.add_sub_cancel] using h2
    have hpart : Inj.card + (Finset.univ.filter fun π : Fin (k + 1) → Fin m =>
        ¬ Function.Injective π).card = m ^ (k + 1) := by
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (k + 1) → Fin m))) (fun π => Function.Injective π)
      simpa only [Inj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this
    have hpow : m ^ (k + 1) = m * m ^ k := pow_succ' m k
    have h2le : 2 * ((k + 1) * (k + 1)) ≤ m := by nlinarith
    have hnot2 : 2 * (Finset.univ.filter fun π : Fin (k + 1) → Fin m =>
        ¬ Function.Injective π).card ≤ m ^ (k + 1) := by
      calc 2 * _ ≤ 2 * ((k + 1) * (k + 1) * m ^ k) := Nat.mul_le_mul_left 2 hnot
        _ = (2 * ((k + 1) * (k + 1))) * m ^ k := by ring
        _ ≤ m * m ^ k := Nat.mul_le_mul_right _ h2le
        _ = m ^ (k + 1) := hpow.symm
    omega
  -- Combine lower and upper bounds on `Total`.
  have hTotal_ubR : (Total : ℝ) ≤ (T.size : ℝ) * (((k : ℝ) + (q : ℝ)) * (Inj.card : ℝ) +
      2 * (k : ℝ) * (((k + 1 : ℕ) : ℝ) * ((2 * q + 1 : ℕ) : ℝ) * (T.cost : ℝ) *
        (m : ℝ) ^ k)) := by
    exact_mod_cast hTotal_ub
  have hsz_pos : (0 : ℝ) < (T.size : ℝ) := Nat.cast_pos.mpr T.size_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep1 : δ * (k : ℝ) * (Inj.card : ℝ) ≤
      2 * (k : ℝ) * (((k + 1 : ℕ) : ℝ) * ((2 * q + 1 : ℕ) : ℝ) * (T.cost : ℝ) *
        (m : ℝ) ^ k) := by
    have hlb2 : ((k : ℝ) + (q : ℝ) + δ * (k : ℝ)) * (T.size : ℝ) * (Inj.card : ℝ) ≤
        (Total : ℝ) := by
      have heq : ((k : ℝ) + (q : ℝ) + δ * (k : ℝ)) * (T.size : ℝ) * (Inj.card : ℝ) =
          ((1 : ℝ) / 2 + 1 / 2 * ((q : ℝ) / (k : ℝ) + δ)) * (T.size : ℝ) *
            (2 * (k : ℝ)) * (Inj.card : ℝ) := by
        field_simp [ne_of_gt hk_pos]; ring
      rw [heq]; exact hTotal_lb
    have hcomb : (T.size : ℝ) * (δ * (k : ℝ) * (Inj.card : ℝ)) ≤
        (T.size : ℝ) * (2 * (k : ℝ) * (((k + 1 : ℕ) : ℝ) * ((2 * q + 1 : ℕ) : ℝ) *
          (T.cost : ℝ) * (m : ℝ) ^ k)) := by linarith
    exact le_of_mul_le_mul_left hcomb hsz_pos
  have hstep2 : δ * (Inj.card : ℝ) ≤
      2 * (((k + 1 : ℕ) : ℝ) * ((2 * q + 1 : ℕ) : ℝ) * (T.cost : ℝ) * (m : ℝ) ^ k) := by
    have : (k : ℝ) * (δ * (Inj.card : ℝ)) ≤
        (k : ℝ) * (2 * (((k + 1 : ℕ) : ℝ) * ((2 * q + 1 : ℕ) : ℝ) *
          (T.cost : ℝ) * (m : ℝ) ^ k)) := by linarith
    exact le_of_mul_le_mul_left this hk_pos
  have hInj_geR : (m : ℝ) ^ (k + 1) ≤ 2 * (Inj.card : ℝ) := by exact_mod_cast hInj_ge
  have hpowR : (m : ℝ) ^ (k + 1) = (m : ℝ) * (m : ℝ) ^ k := pow_succ' (m : ℝ) k
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hm_pos) k
  have h2q : ((2 * q + 1 : ℕ) : ℝ) ≤ 2 * ((q + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * q + 1 ≤ 2 * (q + 2))
  have hstep3 : δ * (m : ℝ) ≤ 8 * ((k + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ) := by
    have h1 : δ * ((m : ℝ) * (m : ℝ) ^ k) ≤
        4 * (((k + 1 : ℕ) : ℝ) * ((2 * q + 1 : ℕ) : ℝ) * (T.cost : ℝ) * (m : ℝ) ^ k) := by
      nlinarith
    have hnonneg : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (T.cost : ℝ) * (m : ℝ) ^ k := by positivity
    have h2 : (m : ℝ) ^ k * (δ * (m : ℝ)) ≤
        (m : ℝ) ^ k * (8 * ((k + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * (T.cost : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_left h2 hpow_pos
  have hN_le : (N : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast (by omega : N ≤ 5 * m)
  nlinarith

/-! ### Theorem 1(iv): Decision-Tree Separation -/

/-- **Theorem 1(iv) (Decision-Tree Separation)** (Watson, ICALP 2019):
for all integers `1 ≤ q ≤ k` (in particular, all odd `q`),
`BPP_{1/k}^{NP[1]dt} ⊈ BPP_{>q/k}^{NP||[q]dt}`. -/
theorem theorem1_iv_dt {q k : ℕ} (hq1 : 1 ≤ q) (hqk : q ≤ k) :
    ¬ (BPPNPdt 1 (fun _ => 1 / (k : ℝ)) ⊆ BPPNPdtAbove q ((q : ℝ) / (k : ℝ))) := by
  have hk1 : 1 ≤ k := hq1.trans hqk
  by_cases hqeq : q = k
  · subst hqeq
    intro hsub
    have hconst : (fun N => (⟨Set.univ, fun _ => false⟩ : PartialBoolFn (Fin N))) ∈
        BPPNPdt 1 (fun _ => 1 / (q : ℝ)) := by
      rw [mem_BPPNPdt_iff]
      refine ⟨1, 0, fun N _ => ?_⟩
      let T : RandNPOracleDTree (Fin N) 1 Bool :=
        ⟨1, Nat.one_pos, fun _ => .leaf ⟨fun _ => [], fun _ => false⟩⟩
      have hcomp : T.ComputesBPP (1 / (q : ℝ)) ⟨Set.univ, fun _ => false⟩ := by
        intro α _
        have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hinv : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        simp only [T, npOracleDTreeEval_leaf, NPOracleLeaf.eval_eq,
          Finset.filter_true, Finset.card_univ, Fintype.card_fin, Nat.cast_one, mul_one]
        linarith
      have hT0 : T.cost ≤ 0 := by
        have hh0 : T.height ≤ 0 := by
          rw [RandNPOracleDTree.height_le_iff]; intro _; rfl
        have hw0 : T.maxWidth ≤ 0 := by
          rw [RandNPOracleDTree.maxWidth_le_iff]; intro _
          simp only [T, npOracleDTreeMaxWidth_leaf, NPOracleLeaf.maxWidth_le_iff]
          intro _; rw [dnfWidth_le_iff]; intro _ hm; cases hm
        rw [RandNPOracleDTree.cost_eq]; omega
      exact (bppNPdtCost_le T hcomp).trans (Nat.cast_le.mpr (hT0.trans (Nat.zero_le _)))
    have habove := hsub hconst
    rw [mem_BPPNPdtAbove_iff] at habove
    obtain ⟨c, N₀, hdt⟩ := habove
    rw [mem_BPPNPdt_iff] at hdt
    obtain ⟨C, N₁, hbound⟩ := hdt
    let n := max (max N₀ N₁) 2
    have hn_ge0 : N₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
    have hn_ge1 : N₁ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
    have hn2 : 2 ≤ n := le_max_right _ _
    have hcost := hbound n hn_ge1
    have hnotlt : ¬ n < N₀ := by omega
    simp only [hnotlt, ↓reduceIte] at hcost
    have hdiv1 : (q : ℝ) / (q : ℝ) = 1 := div_self (by positivity)
    rw [hdiv1] at hcost
    have hlb : (((Nat.log 2 n + 1) ^ C + 1 : ℕ) : ℕ∞) ≤
        bppNPdtCost q (1 + ((Nat.log 2 n : ℝ) ^ c)⁻¹)
          (⟨Set.univ, fun _ => false⟩ : PartialBoolFn (Fin n)) := by
      refine le_bppNPdtCost fun T hT => ?_
      exfalso
      have h0 := hT (fun _ => false) (Set.mem_univ _)
      have hle_sz : ((Finset.univ.filter fun s : Fin T.size =>
          npOracleDTreeEval (T.tree s) (fun _ => false) = false).card : ℝ) ≤ (T.size : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have hlog_pos : (0 : ℝ) < (Nat.log 2 n : ℝ) := by
        have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
        exact_mod_cast (by omega : 0 < Nat.log 2 n)
      have hinv_pos : (0 : ℝ) < ((Nat.log 2 n : ℝ) ^ c)⁻¹ := by positivity
      have hsz_pos : (0 : ℝ) < (T.size : ℝ) := Nat.cast_pos.mpr T.size_pos
      nlinarith
    have hle_nat := Nat.cast_le.mp (hlb.trans hcost)
    omega
  · have hqlt : q < k := lt_of_le_of_ne hqk hqeq
    intro hsub
    have hmem : twoLadderFn k ∈ BPPNPdt 1 (fun _ => 1 / (k : ℝ)) := by
      rw [mem_BPPNPdt_iff]
      refine ⟨(k + 1) / 2 + 1, 2, fun N hN => ?_⟩
      have h1 : bppNPdtCost 1 (1 / (k : ℝ)) (twoLadderFn k N) ≤ ((k + 1) / 2 + 1 : ℕ) :=
        twoLadder_ub hk1
      have hlog : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
      have hpow : (k + 1) / 2 + 1 ≤ (Nat.log 2 N + 1) ^ ((k + 1) / 2 + 1) := by
        have h2 : (2 : ℕ) ^ ((k + 1) / 2 + 1) ≤ (Nat.log 2 N + 1) ^ ((k + 1) / 2 + 1) :=
          Nat.pow_le_pow_left (by omega) _
        exact (le_of_lt Nat.lt_two_pow_self).trans h2
      exact h1.trans (Nat.cast_le.mpr hpow)
    have habove := hsub hmem
    rw [mem_BPPNPdtAbove_iff] at habove
    obtain ⟨c, N₀, hdt⟩ := habove
    rw [mem_BPPNPdt_iff] at hdt
    obtain ⟨C, N₁, hbound⟩ := hdt
    obtain ⟨ℓ, hℓge, hℓgt⟩ := exists_large_two_pow_gt_deg
      (40 * (k + 1) * (q + 2)) C c (max (max N₀ N₁) (16 * (k + 1) ^ 2))
    let N := 2 ^ ℓ
    have hℓ_ge0 : max (max N₀ N₁) (16 * (k + 1) ^ 2) ≤ ℓ := (le_max_left _ _).trans hℓge
    have hℓ2 : 2 ≤ ℓ := (le_max_right _ _).trans hℓge
    have h2ge : ℓ ≤ N := le_of_lt Nat.lt_two_pow_self
    have hN0 : N₀ ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans hℓ_ge0)).trans h2ge
    have hN1 : N₁ ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans hℓ_ge0)).trans h2ge
    have hN16 : 16 * (k + 1) ^ 2 ≤ N := ((le_max_right _ _).trans hℓ_ge0).trans h2ge
    have hlogN : Nat.log 2 N = ℓ := Nat.log_pow (by decide) ℓ
    have hcost := hbound N hN1
    have hnotlt : ¬ N < N₀ := by omega
    simp only [hnotlt, ↓reduceIte, hlogN] at hcost
    have hlb : (((ℓ + 1) ^ C + 1 : ℕ) : ℕ∞) ≤
        bppNPdtCost q ((q : ℝ) / (k : ℝ) + ((ℓ : ℝ) ^ c)⁻¹) (twoLadderFn k N) := by
      refine le_bppNPdtCost fun T hT => ?_
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hδpos : (0 : ℝ) < ((ℓ : ℝ) ^ c)⁻¹ := by positivity
      have hlb0 := twoLadder_lb hq1 hqlt hδpos hN16 T hT
      have hpos : (0 : ℝ) < (ℓ : ℝ) ^ c := by positivity
      have hmul := mul_le_mul_of_nonneg_right hlb0 (le_of_lt hpos)
      rw [mul_comm (((ℓ : ℝ) ^ c)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at hmul
      have hle_nat : N ≤ 40 * (k + 1) * (q + 2) * T.cost * ℓ ^ c := by exact_mod_cast hmul
      by_contra hlt
      have hTle : T.cost ≤ (ℓ + 1) ^ C := by omega
      have hle_big : 40 * (k + 1) * (q + 2) * T.cost * ℓ ^ c ≤
          40 * (k + 1) * (q + 2) * ((ℓ + 1) ^ C + 1) * (ℓ ^ c + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (hTle.trans (Nat.le_succ _))) (Nat.le_succ _)
      omega
    have hle_nat := Nat.cast_le.mp (hlb.trans hcost)
    omega

end

end Papers.lipics_icalp_2019_96

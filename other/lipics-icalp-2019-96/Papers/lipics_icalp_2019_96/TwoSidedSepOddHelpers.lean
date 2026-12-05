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
public import Papers.lipics_icalp_2019_96.PrefixWeightOracle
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
import Papers.lipics_icalp_2019_96.SeparationTools

/-!
# Helpers for the Relativized Two-Sided Error Separation (Theorem 1(iv))

This module collects the binary-prefix decoding, prefix-weight clause, and exact-binary-coin
`k = 2` upper-bound helpers used by `TwoSidedSepOdd` to lift the two-ladder decision-tree
separation to **Theorem 1(iv)** of Watson (ICALP 2019).
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped BigOperators

public section

/-- Factor any positive integer `n ≥ 1` as `2 ^ a * d` with `d` odd. -/
theorem exists_pow2_mul_odd (n : ℕ) (hn : 1 ≤ n) :
    ∃ a d : ℕ, Odd d ∧ 2 ^ a * d = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, ⟨n / 2, by omega⟩, by simp⟩
    · have hhalf : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨a, d, hd, hprod⟩ := ih (n / 2) hlt hhalf
      refine ⟨a + 1, d, hd, ?_⟩
      rw [pow_succ', mul_assoc, hprod]; omega

/-- Decode the first `a` bits of a bit string (LSB-first) as an element of `Fin (2 ^ a)`. -/
@[expose]
def lsbFin : (a : ℕ) → List Bool → Fin (2 ^ a)
  | 0, _ => ⟨0, by decide⟩
  | a + 1, bs =>
    let bit : ℕ := if bs.getD 0 false then 1 else 0
    let rest : Fin (2 ^ a) := lsbFin a (bs.drop 1)
    ⟨bit + 2 * rest.val, by
      have hbit : bit ≤ 1 := by dsimp [bit]; split_ifs <;> omega
      have := rest.isLt; rw [pow_succ']; omega⟩

/-- Encode `v : Fin (2 ^ a)` as an `a`-bit LSB-first `BitString`. -/
@[expose]
def finToBitString (a : ℕ) (v : Fin (2 ^ a)) : BitString a :=
  fun i => (natToBits a v.val)[i.val]'(by rw [length_natToBits]; exact i.isLt)

theorem ofFn_finToBitString (a : ℕ) (v : Fin (2 ^ a)) :
    List.ofFn (finToBitString a v) = natToBits a v.val := by
  refine List.ext_getElem (by rw [List.length_ofFn, length_natToBits]) fun i hi _ => ?_
  rw [List.length_ofFn] at hi
  simp [finToBitString]

theorem lsbFin_ofFn {a : ℕ} (s : BitString a) :
    (lsbFin a (List.ofFn s)).val = lsbToNat (List.ofFn s) := by
  induction a with
  | zero => simp [lsbFin, lsbToNat_nil]
  | succ a ih =>
    rw [List.ofFn_succ]
    simp only [lsbFin, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, lsbToNat_cons]
    rw [ih (fun i => s i.succ)]

theorem lsbFin_ofFn_finToBitString (a : ℕ) (v : Fin (2 ^ a)) :
    lsbFin a (List.ofFn (finToBitString a v)) = v := by
  apply Fin.ext
  rw [lsbFin_ofFn, ofFn_finToBitString, lsbToNat_natToBits v.isLt]

theorem finToBitString_lsbFin (a : ℕ) (s : BitString a) :
    finToBitString a (lsbFin a (List.ofFn s)) = s := by
  have hlist : List.ofFn (finToBitString a (lsbFin a (List.ofFn s))) = List.ofFn s := by
    rw [ofFn_finToBitString, lsbFin_ofFn]
    have h := natToBits_lsbToNat (List.ofFn s)
    rwa [List.length_ofFn] at h
  funext i
  have h1 := congrArg (fun l => l.getD i.val false) hlist
  have hlt1 : i.val < (List.ofFn (finToBitString a (lsbFin a (List.ofFn s)))).length := by simp
  have hlt2 : i.val < (List.ofFn s).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
    Option.getD_some, Option.getD_some, List.getElem_ofFn, List.getElem_ofFn] at h1
  exact h1

theorem card_filter_lsbFin_eq (a : ℕ) (v : Fin (2 ^ a)) :
    (Finset.univ.filter fun s : BitString a => lsbFin a (List.ofFn s) = v).card = 1 := by
  have hset : (Finset.univ.filter fun s : BitString a => lsbFin a (List.ofFn s) = v) =
      {finToBitString a v} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hs => by rw [← hs, finToBitString_lsbFin],
      fun hs => hs ▸ lsbFin_ofFn_finToBitString a v⟩
  rw [hset, Finset.card_singleton]

theorem computableInPolyTime_lsbFin (a : ℕ) :
    ComputableInPolyTime (lsbFin a) encBits (encFinite (Fin (2 ^ a))) := by
  induction a with
  | zero => exact ComputableInPolyTime.const (⟨0, by decide⟩ : Fin 1)
  | succ a ih =>
    have hbit : ComputableInPolyTime (fun bs : List Bool => bs.getD 0 false) encBits encBool := by
      have htake : ComputableInPolyTime (fun bs : List Bool => bs.take 1) encBits encBits :=
        ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.id' (encIn := encBits))
          (ComputableInPolyTime.const 1)
      have hbeq : ComputableInPolyTime (fun bs : List Bool => !(bs.take 1 != [true]))
          encBits encBool :=
        (ComputableInPolyTime.of_finite Bool.not).comp
          (ComputableInPolyTime.bne htake (ComputableInPolyTime.const [true]))
      convert hbeq using 1
      funext bs; cases bs with
      | nil => rfl
      | cons b _ => cases b <;> rfl
    have hdrop : ComputableInPolyTime (fun bs : List Bool => bs.drop 1) encBits encBits :=
      ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.id' (encIn := encBits))
        (ComputableInPolyTime.const 1)
    have hrest : ComputableInPolyTime (fun bs : List Bool => lsbFin a (bs.drop 1))
        encBits (encFinite (Fin (2 ^ a))) := ih.comp hdrop
    have hcomb : ComputableInPolyTime
        (fun p : Bool × Fin (2 ^ a) =>
          (⟨(if p.1 then 1 else 0) + 2 * p.2.val, by
            have := p.2.isLt; rw [pow_succ']; split_ifs <;> omega⟩ : Fin (2 ^ (a + 1))))
        (encPair encBool (encFinite (Fin (2 ^ a)))) (encFinite (Fin (2 ^ (a + 1)))) :=
      ComputableInPolyTime.of_finite _
    exact hcomb.comp (hbit.prod hrest)

/-- Finite-index case dispatch preserves polynomial-time computability. -/
theorem computableInPolyTime_finBranch {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {K : ℕ} (hK : 0 < K) (idxFn : α → Fin K)
    (hidxFn : ComputableInPolyTime idxFn encIn (encFinite (Fin K)))
    (sel : Fin K → α → β) (hsel : ∀ j : Fin K, ComputableInPolyTime (sel j) encIn encOut) :
    ComputableInPolyTime (fun i => sel (idxFn i) i) encIn encOut := by
  have haux : ∀ (l : List (Fin K)) (dflt : Fin K),
      ComputableInPolyTime (fun i =>
        l.foldr (fun j acc => if idxFn i == j then sel j i else acc) (sel dflt i))
        encIn encOut := by
    intro l dflt
    induction l with
    | nil => exact hsel dflt
    | cons j tl ih =>
      have hcmp : ComputableInPolyTime (fun x : Fin K => x == j) (encFinite (Fin K)) encBool :=
        ComputableInPolyTime.of_finite _
      exact ComputableInPolyTime.ite' (hcmp.comp hidxFn) (hsel j) ih
  have hfold := haux (List.finRange K) ⟨0, hK⟩
  convert hfold using 1
  funext i
  have hgen : ∀ (l : List (Fin K)) (y dflt : Fin K), y ∈ l →
      l.foldr (fun j acc => if y == j then sel j i else acc) (sel dflt i) = sel y i := by
    intro l y dflt hl
    induction l with
    | nil => cases hl
    | cons j tl ih =>
      simp only [List.foldr_cons]
      by_cases hyj : y = j
      · subst hyj; simp
      · rw [beq_false_of_ne hyj]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih ((List.mem_cons.mp hl).resolve_left hyj)
  exact (hgen _ _ _ (List.mem_finRange _)).symm

theorem natToBits_eq_cons₂ {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) :
    natToBits ℓ n = (n % 2 == 1) :: ((n / 2) % 2 == 1) :: natToBits (ℓ - 2) (n / 2 / 2) := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 2 := ⟨ℓ - 2, by omega⟩
  rfl

private theorem natToBits_prefix2_iff' {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j : ℕ) (b₀ b₁ : Bool) :
    [b₀, b₁] <+: natToBits ℓ j ↔
      (j % 2 == 1) = b₀ ∧ ((j / 2) % 2 == 1) = b₁ := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 2 := ⟨ℓ - 2, by omega⟩
  simp only [natToBits_succ, List.cons_prefix_cons, List.nil_prefix, and_true, eq_comm]

theorem twoLadder_prefixCount_iff (A : Set (List Bool)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (thr : ℕ) :
    (prefixCountGe A ℓ [false, false] thr ↔ thr ≤ twoLadderWtU (sliceOfOracle A ℓ)) ∧
    (prefixCountGe A ℓ [true, false] thr ↔ thr ≤ twoLadderWtX (sliceOfOracle A ℓ)) ∧
    (prefixCountGe A ℓ [false, true] thr ↔ thr ≤ twoLadderWtV (sliceOfOracle A ℓ)) ∧
    (prefixCountGe A ℓ [true, true] thr ↔ thr ≤ twoLadderWtY (sliceOfOracle A ℓ)) := by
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
      natToBits_prefix2_iff' hℓ, hiff]
  have hmod4 : ∀ (b₀ b₁ : Bool) (rem : ℕ),
      (∀ r : Fin 4, ((r.val % 2 == 1) = b₀ ∧ ((r.val / 2) % 2 == 1) = b₁) ↔ r.val = rem) →
      ∀ n : ℕ, ((n % 2 == 1) = b₀ ∧ ((n / 2) % 2 == 1) = b₁) ↔ n % 4 = rem := by
    intro b₀ b₁ rem hr n
    have h1 : n % 2 = (n % 4) % 2 := by omega
    have h2 : (n / 2) % 2 = ((n % 4) / 2) % 2 := by omega
    rw [h1, h2]
    exact hr ⟨n % 4, Nat.mod_lt n (by decide)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [prefixCountGe_iff, twoLadderWtU_eq, hgen false false 0 (hmod4 false false 0 (by decide))]
  · rw [prefixCountGe_iff, twoLadderWtX_eq, hgen true false 1 (hmod4 true false 1 (by decide))]
  · rw [prefixCountGe_iff, twoLadderWtV_eq, hgen false true 2 (hmod4 false true 2 (by decide))]
  · rw [prefixCountGe_iff, twoLadderWtY_eq, hgen true true 3 (hmod4 true true 3 (by decide))]

theorem twoLadder_nil_not_mem (k : ℕ) (A : Set (List Bool)) :
    ([] : List Bool) ∉ unarySliceLang A (twoLadderFn k) := by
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

theorem twoLadder_len1_iff {k B : ℕ} (hB : 1 ≤ B) (A : Set (List Bool))
    (hdom : sliceOfOracle A 1 ∈ (twoLadderFn k (2 ^ 1)).dom) :
    ([true] : List Bool) ∈ unarySliceLang A (twoLadderFn k) ↔
      encPrefixWeightQuery ([true], (([true], 1), ([], 0)), (([true], 1), ([], 0))) ∈
        prefixWeightNP A B := by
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
  have hXle : twoLadderWtX (sliceOfOracle A 1) ≤ 1 := by
    rw [twoLadderWtX_eq]
    have hsub : (Finset.univ.filter fun j : Fin (2 ^ 1) =>
        j.val % 4 = 1 ∧ sliceOfOracle A 1 j = true) ⊆ {⟨1, by decide⟩} := by
      intro j hj
      have hjmod : j.val % 4 = 1 := (Finset.mem_filter.mp hj).2.1
      have hjlt : j.val < 2 := j.isLt
      rw [Finset.mem_singleton]
      exact Fin.ext (by change j.val = 1; omega)
    exact (Finset.card_le_card hsub).trans (by simp)
  change (twoLadderWtU (sliceOfOracle A 1) = 1 ∧
      twoLadderWtX (sliceOfOracle A 1) = twoLadderWtY (sliceOfOracle A 1) + 1 ∨
    twoLadderWtV (sliceOfOracle A 1) = 1 ∧
      twoLadderWtX (sliceOfOracle A 1) = twoLadderWtY (sliceOfOracle A 1)) ↔
    (1 ≤ B ∧ 0 ≤ B ∧ prefixCountGe A 1 [true] 1 ∧ prefixCountGe A 1 [] 0)
  rw [hpref, hU1, hV0, hY0]
  constructor
  · intro hx; rcases hx with ⟨_, h⟩ | ⟨h, _⟩ <;>
      exact ⟨hB, Nat.zero_le B, by omega, prefixCountGe_zero A 1 []⟩
  · rintro ⟨_, _, hge, _⟩; left; exact ⟨rfl, by omega⟩

theorem twoLadderWtX_pos_of_mem (A : Set (List Bool)) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ)
    (sa : BitString (ℓ - 2)) (hmem : (true :: false :: List.ofFn sa) ∈ A) :
    1 ≤ twoLadderWtX (sliceOfOracle A ℓ) := by
  rw [twoLadderWtX_eq]
  have hj : (⟨1 + 4 * lsbToNat (List.ofFn sa), by
      have := lsbToNat_lt (List.ofFn sa); rw [List.length_ofFn] at this
      have hℓeq : ℓ = (ℓ - 2) + 2 := by omega
      have hpow : 2 ^ ℓ = 4 * 2 ^ (ℓ - 2) := by
        calc 2 ^ ℓ = 2 ^ ((ℓ - 2) + 2) := by rw [← hℓeq]
          _ = 4 * 2 ^ (ℓ - 2) := by rw [pow_add]; ring
      omega⟩ : Fin (2 ^ ℓ)) ∈ Finset.univ.filter fun j : Fin (2 ^ ℓ) =>
        j.val % 4 = 1 ∧ sliceOfOracle A ℓ j = true := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceOfOracle_eq_true_iff]
    refine ⟨by omega, ?_⟩
    have hnat : natToBits ℓ (1 + 4 * lsbToNat (List.ofFn sa)) = true :: false :: List.ofFn sa := by
      rw [natToBits_eq_cons₂ hℓ2]
      have h1 : ((1 + 4 * lsbToNat (List.ofFn sa)) % 2 == 1) = true := by
        have : (1 + 4 * lsbToNat (List.ofFn sa)) % 2 = 1 := by omega
        simp [this]
      have h2 : (((1 + 4 * lsbToNat (List.ofFn sa)) / 2) % 2 == 1) = false := by
        have : (1 + 4 * lsbToNat (List.ofFn sa)) / 2 % 2 = 0 := by omega
        simp [this]
      have h3 : (1 + 4 * lsbToNat (List.ofFn sa)) / 2 / 2 = lsbToNat (List.ofFn sa) := by omega
      have hinv := natToBits_lsbToNat (List.ofFn sa)
      rw [List.length_ofFn] at hinv
      rw [h1, h2, h3, hinv]
    rwa [hnat]
  exact Finset.card_pos.mpr ⟨_, hj⟩

/-- Prefix-weight clause encoding `wt(U) ≥ 1 ∧ rung ≥ r` for the `+` chain of `twoLadderFn k`. -/
@[expose]
def tlClauseP (k r : ℕ) : PrefixClause :=
  if k ≤ r then (([false, false], 2), ([], 0))
  else if r = 0 then (([false, false], 1), ([], 0))
  else if r % 2 = 1 then (([false, false], 1), ([true, false], (r + 1) / 2))
  else (([false, false], 1), ([true, true], r / 2))

/-- Prefix-weight clause encoding `wt(V) ≥ 1 ∧ rung ≥ r` for the `-` chain of `twoLadderFn k`. -/
@[expose]
def tlClauseM (k r : ℕ) : PrefixClause :=
  if k ≤ r then (([false, true], 2), ([], 0))
  else if r = 0 then (([false, true], 1), ([], 0))
  else if r % 2 = 1 then (([false, true], 1), ([true, false], (r + 1) / 2))
  else (([false, true], 1), ([true, true], r / 2))

theorem tlClauseP_holds_iff {k ℓ r₀ : ℕ} (hk2 : 2 ≤ k) (hℓ2 : 2 ≤ ℓ) (hr₀ : r₀ < k)
    (A : Set (List Bool))
    (hX : twoLadderWtX (sliceOfOracle A ℓ) = (r₀ + 1) / 2)
    (hY : twoLadderWtY (sliceOfOracle A ℓ) = r₀ / 2)
    (hU : twoLadderWtU (sliceOfOracle A ℓ) = 1 ∨ twoLadderWtU (sliceOfOracle A ℓ) = 0)
    (r : ℕ) :
    prefixClauseHolds A ((k + 1) / 2 + 1) ℓ (tlClauseP k r) ↔
      (twoLadderWtU (sliceOfOracle A ℓ) = 1 ∧ r ≤ r₀) := by
  dsimp only [tlClauseP]
  split_ifs with h1 h2 h3
  · rw [prefixClauseHolds_iff]; dsimp only
    rw [(twoLadder_prefixCount_iff A hℓ2 2).1]
    constructor
    · rintro ⟨_, _, h2u, _⟩; rcases hU with hU | hU <;> omega
    · rintro ⟨_, hrr⟩; omega
  · rw [prefixClauseHolds_iff]; dsimp only
    rw [(twoLadder_prefixCount_iff A hℓ2 1).1]
    have h0 := prefixCountGe_zero A ℓ []
    constructor
    · rintro ⟨_, _, h1u, _⟩; rcases hU with hU | hU <;> omega
    · rintro ⟨hU1, _⟩; exact ⟨by omega, Nat.zero_le _, by omega, h0⟩
  · rw [prefixClauseHolds_iff]; dsimp only
    rw [(twoLadder_prefixCount_iff A hℓ2 1).1, (twoLadder_prefixCount_iff A hℓ2 _).2.1, hX]
    constructor
    · rintro ⟨_, _, h1u, hrx⟩; rcases hU with hU | hU <;> omega
    · rintro ⟨hU1, hrr⟩; exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [prefixClauseHolds_iff]; dsimp only
    rw [(twoLadder_prefixCount_iff A hℓ2 1).1, (twoLadder_prefixCount_iff A hℓ2 _).2.2.2, hY]
    constructor
    · rintro ⟨_, _, h1u, hry⟩; rcases hU with hU | hU <;> omega
    · rintro ⟨hU1, hrr⟩; exact ⟨by omega, by omega, by omega, by omega⟩

theorem tlClauseM_holds_iff {k ℓ r₀ : ℕ} (hk2 : 2 ≤ k) (hℓ2 : 2 ≤ ℓ) (hr₀ : r₀ < k)
    (A : Set (List Bool))
    (hX : twoLadderWtX (sliceOfOracle A ℓ) = (r₀ + 1) / 2)
    (hY : twoLadderWtY (sliceOfOracle A ℓ) = r₀ / 2)
    (hV : twoLadderWtV (sliceOfOracle A ℓ) = 1 ∨ twoLadderWtV (sliceOfOracle A ℓ) = 0)
    (r : ℕ) :
    prefixClauseHolds A ((k + 1) / 2 + 1) ℓ (tlClauseM k r) ↔
      (twoLadderWtV (sliceOfOracle A ℓ) = 1 ∧ r ≤ r₀) := by
  dsimp only [tlClauseM]
  split_ifs with h1 h2 h3
  · rw [prefixClauseHolds_iff]; dsimp only
    rw [(twoLadder_prefixCount_iff A hℓ2 2).2.2.1]
    constructor
    · rintro ⟨_, _, h2v, _⟩; rcases hV with hV | hV <;> omega
    · rintro ⟨_, hrr⟩; omega
  · rw [prefixClauseHolds_iff]; dsimp only
    rw [(twoLadder_prefixCount_iff A hℓ2 1).2.2.1]
    have h0 := prefixCountGe_zero A ℓ []
    constructor
    · rintro ⟨_, _, h1v, _⟩; rcases hV with hV | hV <;> omega
    · rintro ⟨hV1, _⟩; exact ⟨by omega, Nat.zero_le _, by omega, h0⟩
  · rw [prefixClauseHolds_iff]; dsimp only
    rw [(twoLadder_prefixCount_iff A hℓ2 1).2.2.1, (twoLadder_prefixCount_iff A hℓ2 _).2.1, hX]
    constructor
    · rintro ⟨_, _, h1v, hrx⟩; rcases hV with hV | hV <;> omega
    · rintro ⟨hV1, hrr⟩; exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [prefixClauseHolds_iff]; dsimp only
    rw [(twoLadder_prefixCount_iff A hℓ2 1).2.2.1, (twoLadder_prefixCount_iff A hℓ2 _).2.2.2, hY]
    constructor
    · rintro ⟨_, _, h1v, hry⟩; rcases hV with hV | hV <;> omega
    · rintro ⟨hV1, hrr⟩; exact ⟨by omega, by omega, by omega, by omega⟩

theorem tlPair_card_eq {K : ℕ} {r₀ : ℕ} (hr₀ : r₀ < K) (isPlus : Bool) (shift : Bool) :
    let target : Bool :=
      if shift then (if isPlus then decide (r₀ % 2 = 0) else decide (r₀ % 2 = 1))
      else (if isPlus then decide (r₀ % 2 = 1) else decide (r₀ % 2 = 0))
    (Finset.univ.filter fun idx : Fin (2 * K) =>
      (if idx.val < K then
        let s := idx.val
        let qv := if isPlus then decide (s + 1 ≤ r₀) else decide (s ≤ r₀)
        let flip := if shift then decide (s % 2 = 0) else decide (s % 2 = 1)
        (if flip then !qv else qv) = target
      else
        let s := idx.val - K
        let qv := if isPlus then decide (s ≤ r₀) else decide (s + 1 ≤ r₀)
        let flip := if shift then decide (s % 2 = 1) else decide (s % 2 = 0)
        (if flip then !qv else qv) = target)).card = K + 1 := by
  intro target
  have hnot_add : ∀ (b t : Bool),
      (if b = t then (1 : ℕ) else 0) + (if (!b) = t then 1 else 0) = 1 := by
    intro b t; cases b <;> cases t <;> rfl
  let f1 (s : Fin K) : Bool :=
    let qv := if isPlus then decide (s.val + 1 ≤ r₀) else decide (s.val ≤ r₀)
    if (if shift then decide (s.val % 2 = 0) else decide (s.val % 2 = 1)) then !qv else qv
  let f2 (s : Fin K) : Bool :=
    let qv := if isPlus then decide (s.val ≤ r₀) else decide (s.val + 1 ≤ r₀)
    if (if shift then decide (s.val % 2 = 1) else decide (s.val % 2 = 0)) then !qv else qv
  let e : Fin (2 * K) ≃ Bool × Fin K :=
    { toFun := fun idx => if h : idx.val < K then (false, ⟨idx.val, h⟩)
        else (true, ⟨idx.val - K, by omega⟩)
      invFun := fun p => if p.1 then ⟨K + p.2.val, by omega⟩ else ⟨p.2.val, by omega⟩
      left_inv := fun idx => by
        by_cases h : idx.val < K
        · simp [h]
        · simp only [h, ↓reduceDIte, ↓reduceIte]; ext; dsimp only; omega
      right_inv := fun ⟨b, s⟩ => by
        cases b
        · simp [s.isLt]
        · have h1 : ¬ (K + s.val < K) := by omega
          simp [h1] }
  rw [Finset.card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte]
  rw [add_comm, ← Finset.sum_add_distrib]
  have hpair : ∀ s : Fin K,
      (if f1 s = target then (1 : ℕ) else 0) + (if f2 s = target then 1 else 0) =
        1 + if s = ⟨r₀, hr₀⟩ then 1 else 0 := by
    intro s
    dsimp only [f1, f2, target]
    rcases lt_trichotomy s.val r₀ with hlt | heq | hgt
    · have h1 : decide (s.val + 1 ≤ r₀) = true := decide_eq_true (by omega)
      have h2 : decide (s.val ≤ r₀) = true := decide_eq_true (by omega)
      have hne : s ≠ ⟨r₀, hr₀⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right_iff.mpr fun h => absurd h hne, add_zero]
      by_cases hs : s.val % 2 = 0
      · have h0 : decide (s.val % 2 = 0) = true := decide_eq_true hs
        have h1' : decide (s.val % 2 = 1) = false := decide_eq_false (by omega)
        cases isPlus <;> cases shift <;>
          simp only [h1, h2, h0, h1', Bool.false_eq_true, ↓reduceIte]
        all_goals first | exact hnot_add true _ | exact hnot_add false _
      · have h0 : decide (s.val % 2 = 0) = false := decide_eq_false hs
        have h1' : decide (s.val % 2 = 1) = true := decide_eq_true (by omega)
        cases isPlus <;> cases shift <;>
          simp only [h1, h2, h0, h1', Bool.false_eq_true, ↓reduceIte]
        all_goals first | exact hnot_add true _ | exact hnot_add false _
    · have hse : s = ⟨r₀, hr₀⟩ := Fin.ext heq
      simp only [hse, ↓reduceIte]
      by_cases hr0 : r₀ % 2 = 0
      · cases isPlus <;> cases shift <;> simp [hr0]
      · have hr1 : r₀ % 2 = 1 := by omega
        cases isPlus <;> cases shift <;> simp [hr1]
    · have h1 : decide (s.val + 1 ≤ r₀) = false := decide_eq_false (by omega)
      have h2 : decide (s.val ≤ r₀) = false := decide_eq_false (by omega)
      have hne : s ≠ ⟨r₀, hr₀⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right_iff.mpr fun h => absurd h hne, add_zero]
      by_cases hs : s.val % 2 = 0
      · have h0 : decide (s.val % 2 = 0) = true := decide_eq_true hs
        have h1' : decide (s.val % 2 = 1) = false := decide_eq_false (by omega)
        cases isPlus <;> cases shift <;>
          simp only [h1, h2, h0, h1', Bool.false_eq_true, ↓reduceIte]
        all_goals first | exact hnot_add true _ | exact hnot_add false _
      · have h0 : decide (s.val % 2 = 0) = false := decide_eq_false hs
        have h1' : decide (s.val % 2 = 1) = true := decide_eq_true (by omega)
        cases isPlus <;> cases shift <;>
          simp only [h1, h2, h0, h1', Bool.false_eq_true, ↓reduceIte]
        all_goals first | exact hnot_add true _ | exact hnot_add false _
  calc ∑ s : Fin K, _
      = ∑ s : Fin K, (1 + if s = ⟨r₀, hr₀⟩ then 1 else 0) :=
        Finset.sum_congr rfl fun s _ => by
          have hltK : s.val < K := s.isLt
          have hnotK : ¬ (K + s.val < K) := by omega
          have hsub : K + s.val - K = s.val := by omega
          simp only [hltK, hnotK, hsub, ↓reduceIte]
          exact hpair s
    _ = K + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ _) h]

theorem two_pow_ge_mul_odd {k ℓ ϕ : ℕ} (hk3 : 3 ≤ k) (hℓ2 : 2 ≤ ℓ) (hϕ : 1 ≤ ϕ) :
    (k - 1) * (k + 1) * 2 ^ (ℓ - 2) ≤ 2 ^ (ϕ * (4 * ℓ + 4 * k + 4)) - 1 := by
  have hpow_ge : 2 ^ (4 * ℓ + 4 * k + 4) ≤ 2 ^ (ϕ * (4 * ℓ + 4 * k + 4)) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hϕ)
  have hk_sq : (k - 1) * (k + 1) < 2 ^ (4 * k + 4) := by
    have h1 : (k + 1) * (k + 1) < 2 ^ (4 * k + 4) := by
      clear hk3 hℓ2 hϕ hpow_ge
      induction k with
      | zero => decide
      | succ k ih =>
        have hstep : (k + 2) * (k + 2) ≤ 16 * ((k + 1) * (k + 1)) := by nlinarith
        have hpow : 2 ^ (4 * (k + 1) + 4) = 16 * 2 ^ (4 * k + 4) := by
          rw [show 4 * (k + 1) + 4 = (4 * k + 4) + 4 by omega, pow_add]; ring
        linarith
    have h2 : (k - 1) * (k + 1) ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have h2ℓ : 2 ^ (ℓ - 2) ≤ 2 ^ (4 * ℓ) := Nat.pow_le_pow_right (by decide) (by omega)
  have hprod : (k - 1) * (k + 1) * 2 ^ (ℓ - 2) < 2 ^ (4 * ℓ + 4 * k + 4) := by
    calc (k - 1) * (k + 1) * 2 ^ (ℓ - 2)
        ≤ (k - 1) * (k + 1) * 2 ^ (4 * ℓ) := Nat.mul_le_mul_left _ h2ℓ
      _ < 2 ^ (4 * k + 4) * 2 ^ (4 * ℓ) :=
          Nat.mul_lt_mul_of_pos_right hk_sq (Nat.two_pow_pos (4 * ℓ))
      _ = 2 ^ (4 * ℓ + 4 * k + 4) := by
          rw [← pow_add, show (4 * k + 4) + 4 * ℓ = 4 * ℓ + 4 * k + 4 by omega]
  omega

/-- Exact 2-coin `BPP_{1/2}^{NP[1], A}` upper bound for `unarySliceLang A (twoLadderFn 2)`. -/
theorem unarySliceLang_twoLadder2_mem_BPPNP (A : Set (List Bool))
    (hA : ∀ ℓ, sliceOfOracle A ℓ ∈ (twoLadderFn 2 (2 ^ ℓ)).dom) :
    unarySliceLang A (twoLadderFn 2) ∈ BPPNPWithOracle A 1 (fun _ => 1 / 2) := by
  classical
  let r : Polynomial ℕ := Polynomial.C 2
  let L' : Set (List Bool) := prefixWeightNP A 2
  have hL' : L' ∈ NPWithOracle A encBits := prefixWeightNP_mem_NPWithOracle A 2
  let mkPlan (x : List Bool) (c₁ c₂ : PrefixClause) (negOut : Bool) : QueryPlan 1 Bool :=
    (fun _ => encPrefixWeightQuery (x, c₁, c₂), fun a => if negOut then !a 0 else a 0)
  let cLen1 : PrefixClause := (([true], 1), ([], 0))
  let M : List Bool × List Bool → QueryPlan 1 Bool := fun p =>
    if p.1 != List.replicate p.1.length true then (fun _ => [], fun _ => false)
    else if p.1.length == 0 then (fun _ => [], fun _ => false)
    else if p.1.length == 1 then mkPlan p.1 cLen1 cLen1 false
    else
      let idx := lsbFin 2 p.2
      if idx.val < 2 then
        let s := idx.val
        mkPlan p.1 (tlClauseP 2 (s + 1)) (tlClauseM 2 s) (decide (s % 2 = 1))
      else
        let s := idx.val - 2
        mkPlan p.1 (tlClauseP 2 s) (tlClauseM 2 (s + 1)) (decide (s % 2 = 0))
  have hM : ComputableInPolyTimeWithOracle A M (encPair encBits encBits)
      (encQueryPlan 1 encBool) := by
    have hM_pure : ComputableInPolyTime M (encPair encBits encBits) (encQueryPlan 1 encBool) := by
      have hp1 : ComputableInPolyTime Prod.fst (encPair encBits encBits) encBits :=
        ComputableInPolyTime.fst _ _
      have hp2 : ComputableInPolyTime Prod.snd (encPair encBits encBits) encBits :=
        ComputableInPolyTime.snd _ _
      have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
          (encPair encBits encBits) encUnary := ComputableInPolyTime.length_bits.comp hp1
      have hmk : ∀ (d₁ d₂ : PrefixClause) (negOut : Bool),
          ComputableInPolyTime (fun p : List Bool × List Bool => mkPlan p.1 d₁ d₂ negOut)
            (encPair encBits encBits) (encQueryPlan 1 encBool) := by
        intro d₁ d₂ negOut
        have hq : ComputableInPolyTime (fun p : List Bool × List Bool =>
            encPrefixWeightQuery (p.1, d₁, d₂)) (encPair encBits encBits) encBits :=
          ComputableInPolyTime.encoding_comp (hp1.prod (ComputableInPolyTime.const (d₁, d₂)))
        exact (ComputableInPolyTime.pi fun _ => hq).prod (ComputableInPolyTime.const _)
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
      have hidx : ComputableInPolyTime (fun p : List Bool × List Bool => lsbFin 2 p.2)
          (encPair encBits encBits) (encFinite (Fin 4)) := (computableInPolyTime_lsbFin 2).comp hp2
      let sel (j : Fin 4) (p : List Bool × List Bool) : QueryPlan 1 Bool :=
        if j.val < 2 then
          mkPlan p.1 (tlClauseP 2 (j.val + 1)) (tlClauseM 2 j.val) (decide (j.val % 2 = 1))
        else mkPlan p.1 (tlClauseP 2 (j.val - 2)) (tlClauseM 2 (j.val - 2 + 1))
          (decide ((j.val - 2) % 2 = 0))
      have hsel : ∀ j : Fin 4, ComputableInPolyTime (sel j) (encPair encBits encBits)
          (encQueryPlan 1 encBool) := fun j => by
        dsimp only [sel]; split_ifs <;> exact hmk _ _ _
      have hbranch : ComputableInPolyTime (fun p : List Bool × List Bool => sel (lsbFin 2 p.2) p)
          (encPair encBits encBits) (encQueryPlan 1 encBool) :=
        computableInPolyTime_finBranch (by decide) _ hidx sel hsel
      exact ComputableInPolyTime.ite' hne_rep
        (ComputableInPolyTime.const (fun _ => [], fun _ => false))
        (ComputableInPolyTime.ite' hlen0
          (ComputableInPolyTime.const (fun _ => [], fun _ => false))
          (ComputableInPolyTime.ite' hlen1 (hmk cLen1 cLen1 false) hbranch))
    exact hM_pure.computableInPolyTimeWithOracle A
  rw [mem_BPPNPWithOracle_iff]
  refine ⟨r, M, L', hM, hL', fun x => ?_⟩
  by_cases hrep : x ≠ List.replicate x.length true
  · have hne : (x != List.replicate x.length true) = true := bne_iff_ne.mpr hrep
    have hnotmem : x ∉ unarySliceLang A (twoLadderFn 2) := fun hm =>
      hrep ((mem_unarySliceLang_iff A (twoLadderFn 2) x).mp hm).1
    have hall : acceptCount (bppCorrect M L' (unarySliceLang A (twoLadderFn 2))) x
        (r.eval x.length) = 2 ^ (r.eval x.length) := by
      rw [acceptCount]
      have hfilt : (Finset.univ.filter fun s : BitString (r.eval x.length) =>
          bppCorrect M L' (unarySliceLang A (twoLadderFn 2)) (x, List.ofFn s) = true) =
          Finset.univ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [bppCorrect_eq_true_iff]
        simp only [M, hne, ↓reduceIte, evalQueryPlan_eq L', decide_eq_false hnotmem]
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hall, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval x.length) by positivity]
  · push Not at hrep
    by_cases h0 : x.length = 0
    · have hnil : x = [] := List.length_eq_zero_iff.mp h0
      subst hnil
      have hall : acceptCount (bppCorrect M L' (unarySliceLang A (twoLadderFn 2))) [] (r.eval 0) =
          2 ^ (r.eval 0) := by
        rw [acceptCount]
        have hfilt : (Finset.univ.filter fun s : BitString (r.eval 0) =>
            bppCorrect M L' (unarySliceLang A (twoLadderFn 2)) ([], List.ofFn s) = true) =
            Finset.univ := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [bppCorrect_eq_true_iff]
          simp only [M, List.length_nil, List.replicate_zero, bne_self_eq_false, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte, evalQueryPlan_eq L',
            decide_eq_false (twoLadder_nil_not_mem 2 A)]
        rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [List.length_nil, hall, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval 0) by positivity]
    · by_cases h1 : x.length = 1
      · have hx1 : x = [true] := by have := hrep; rw [h1] at this; exact this
        subst hx1
        have hmem_iff := twoLadder_len1_iff (k := 2) (B := 2) (by decide) A (hA 1)
        have hall : acceptCount (bppCorrect M L' (unarySliceLang A (twoLadderFn 2))) [true]
            (r.eval 1) = 2 ^ (r.eval 1) := by
          rw [acceptCount]
          have hfilt : (Finset.univ.filter fun s : BitString (r.eval 1) =>
              bppCorrect M L' (unarySliceLang A (twoLadderFn 2)) ([true], List.ofFn s) = true) =
              Finset.univ := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rw [bppCorrect_eq_true_iff]
            simp only [M, mkPlan, List.length_singleton, List.replicate_one, bne_self_eq_false,
              beq_self_eq_true, show ((1 : ℕ) == 0) = false from rfl, Bool.false_eq_true,
              ↓reduceIte, evalQueryPlan_eq L']
            rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
            exact hmem_iff.symm
          rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [List.length_singleton, hall, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval 1) by positivity]
      · -- General case `ℓ ≥ 2`: exact 2-coin (4-outcome) protocol giving `3 / 4`!
        let ℓ := x.length
        have hℓ2 : 2 ≤ ℓ := by omega
        have hx_eq : x = List.replicate ℓ true := hrep
        let α := sliceOfOracle A ℓ
        have hdom : α ∈ (twoLadderFn 2 (2 ^ ℓ)).dom := hA ℓ
        rw [mem_twoLadderFn_dom_iff] at hdom
        obtain ⟨r₀, hr₀, hUV, hX, hY⟩ := hdom
        have hmemL : x ∈ unarySliceLang A (twoLadderFn 2) ↔
            (twoLadderFn 2 (2 ^ ℓ)).val α = true := by
          conv_lhs => rw [hx_eq]
          exact replicate_mem_unarySliceLang_iff A (twoLadderFn 2) ℓ
        have hne_rep : (x != List.replicate x.length true) = false := bne_eq_false_iff_eq.mpr hx_eq
        have hlen0 : (x.length == 0) = false := beq_false_of_ne (by omega)
        have hlen1 : (x.length == 1) = false := beq_false_of_ne (by omega)
        have hU01 : twoLadderWtU α = 1 ∨ twoLadderWtU α = 0 := by
          rcases hUV with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
        have hV01 : twoLadderWtV α = 1 ∨ twoLadderWtV α = 0 := by
          rcases hUV with ⟨_, h1⟩ | ⟨_, h1⟩ <;> [exact Or.inr h1; exact Or.inl h1]
        let isPlus : Bool := decide (twoLadderWtU α = 1)
        have hval_eq : (twoLadderFn 2 (2 ^ ℓ)).val α =
            if isPlus then decide (r₀ % 2 = 1) else decide (r₀ % 2 = 0) := by
          rw [twoLadderFn_val_eq]
          rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩
          · simp only [isPlus, hU, hV, hX, hY, decide_true, ↓reduceIte, decide_eq_decide]
            constructor
            · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> omega
            · intro h; left; exact ⟨trivial, by omega⟩
          · simp only [isPlus, hU, hV, hX, hY, show decide ((0 : ℕ) = 1) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, decide_eq_decide]
            constructor
            · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega
            · intro h; right; exact ⟨trivial, by omega⟩
        have hq_iff : ∀ r₁ r₂ : ℕ,
            encPrefixWeightQuery (x, tlClauseP 2 r₁, tlClauseM 2 r₂) ∈ L' ↔
              (if isPlus then r₁ ≤ r₀ else r₂ ≤ r₀) := by
          intro r₁ r₂
          rw [encPrefixWeightQuery_mem_prefixWeightNP_iff, prefixWeightHolds_iff]
          change prefixClauseHolds A ((2 + 1) / 2 + 1) ℓ (tlClauseP 2 r₁) ∨
            prefixClauseHolds A ((2 + 1) / 2 + 1) ℓ (tlClauseM 2 r₂) ↔ _
          have hP := tlClauseP_holds_iff (k := 2) (by decide) hℓ2 hr₀ A hX hY hU01 r₁
          have hM' := tlClauseM_holds_iff (k := 2) (by decide) hℓ2 hr₀ A hX hY hV01 r₂
          change prefixClauseHolds A ((2 + 1) / 2 + 1) ℓ (tlClauseP 2 r₁) ↔
            (twoLadderWtU α = 1 ∧ r₁ ≤ r₀) at hP
          change prefixClauseHolds A ((2 + 1) / 2 + 1) ℓ (tlClauseM 2 r₂) ↔
            (twoLadderWtV α = 1 ∧ r₂ ≤ r₀) at hM'
          rw [hP, hM']
          rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩
          · simp [isPlus, hU, hV]
          · simp [isPlus, hU, hV]
        have hacc3 : acceptCount (bppCorrect M L' (unarySliceLang A (twoLadderFn 2))) x
            (r.eval ℓ) = 3 := by
          have hr2 : r.eval ℓ = 2 := by simp [r]
          rw [acceptCount, hr2]
          have hpred : ∀ s : BitString 2,
              bppCorrect M L' (unarySliceLang A (twoLadderFn 2)) (x, List.ofFn s) = true ↔
                (let idx := lsbFin 2 (List.ofFn s)
                 if idx.val < 2 then
                   let t := idx.val
                   let qv := if isPlus then decide (t + 1 ≤ r₀) else decide (t ≤ r₀)
                   (if decide (t % 2 = 1) then !qv else qv) =
                     (if isPlus then decide (r₀ % 2 = 1) else decide (r₀ % 2 = 0))
                 else
                   let t := idx.val - 2
                   let qv := if isPlus then decide (t ≤ r₀) else decide (t + 1 ≤ r₀)
                   (if decide (t % 2 = 0) then !qv else qv) =
                     (if isPlus then decide (r₀ % 2 = 1) else decide (r₀ % 2 = 0))) := by
            intro s
            rw [bppCorrect_eq_true_iff]
            have hdecL : decide (x ∈ unarySliceLang A (twoLadderFn 2)) =
                if isPlus then decide (r₀ % 2 = 1) else decide (r₀ % 2 = 0) := by
              rw [← hval_eq, Bool.eq_iff_iff, decide_eq_true_eq]; exact hmemL
            rw [hdecL]
            simp only [M, hne_rep, hlen0, hlen1, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt : (lsbFin 2 (List.ofFn s)).val < 2
            · simp only [hlt, ↓reduceIte, mkPlan, evalQueryPlan_eq L']
              have hq : decide (encPrefixWeightQuery (x,
                  tlClauseP 2 ((lsbFin 2 (List.ofFn s)).val + 1),
                  tlClauseM 2 (lsbFin 2 (List.ofFn s)).val) ∈ L') =
                  if isPlus then decide ((lsbFin 2 (List.ofFn s)).val + 1 ≤ r₀)
                  else decide ((lsbFin 2 (List.ofFn s)).val ≤ r₀) := by
                rw [Bool.eq_iff_iff, decide_eq_true_eq, hq_iff]
                cases isPlus <;> simp
              rw [hq]
            · simp only [hlt, ↓reduceIte, mkPlan, evalQueryPlan_eq L']
              have hq : decide (encPrefixWeightQuery (x,
                  tlClauseP 2 ((lsbFin 2 (List.ofFn s)).val - 2),
                  tlClauseM 2 ((lsbFin 2 (List.ofFn s)).val - 2 + 1)) ∈ L') =
                  if isPlus then decide ((lsbFin 2 (List.ofFn s)).val - 2 ≤ r₀)
                  else decide ((lsbFin 2 (List.ofFn s)).val - 2 + 1 ≤ r₀) := by
                rw [Bool.eq_iff_iff, decide_eq_true_eq, hq_iff]
                cases isPlus <;> simp
              rw [hq]
          have hcard_bij : (Finset.univ.filter fun s : BitString 2 =>
              bppCorrect M L' (unarySliceLang A (twoLadderFn 2)) (x, List.ofFn s) = true).card =
              (Finset.univ.filter fun idx : Fin 4 =>
                (if idx.val < 2 then
                  let s := idx.val
                  let qv := if isPlus then decide (s + 1 ≤ r₀) else decide (s ≤ r₀)
                  (if decide (s % 2 = 1) then !qv else qv) =
                    (if isPlus then decide (r₀ % 2 = 1) else decide (r₀ % 2 = 0))
                else
                  let s := idx.val - 2
                  let qv := if isPlus then decide (s ≤ r₀) else decide (s + 1 ≤ r₀)
                  (if decide (s % 2 = 0) then !qv else qv) =
                    (if isPlus then decide (r₀ % 2 = 1) else decide (r₀ % 2 = 0)))).card := by
            rw [← Fintype.card_subtype, ← Fintype.card_subtype]
            refine Fintype.card_congr
              { toFun := fun ⟨s, hs⟩ => ⟨lsbFin 2 (List.ofFn s), (hpred s).mp hs⟩
                invFun := fun ⟨idx, hidx⟩ => ⟨finToBitString 2 idx,
                  (hpred _).mpr (by rwa [lsbFin_ofFn_finToBitString])⟩
                left_inv := fun ⟨s, _⟩ => Subtype.ext (finToBitString_lsbFin 2 s)
                right_inv := fun ⟨idx, _⟩ => Subtype.ext (lsbFin_ofFn_finToBitString 2 idx) }
          rw [hcard_bij]
          simpa only [Bool.false_eq_true, ↓reduceIte] using tlPair_card_eq hr₀ isPlus false
        have hr2 : r.eval ℓ = 2 := by simp [r]
        change ((1 : ℝ) / 2 + 1 / 2 * (1 / 2)) * (2 : ℝ) ^ (r.eval ℓ) ≤ _
        rw [hacc3, hr2]
        norm_num

end

end Papers.lipics_icalp_2019_96

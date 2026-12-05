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
import Papers.lipics_icalp_2019_96.Sampling
import Papers.lipics_icalp_2019_96.OneSidedInclusions
import Papers.lipics_icalp_2019_96.ZeroSidedInclusions
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.BitString.List
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Zero-Sided Error Amplification for `k = 3` (Theorem 2(ii) "Moreover")

This module formalizes the "moreover" strengthening of Theorem 2(ii) (Section 4.1.2 and full
version [6] of Watson, ICALP 2019): for `q ∈ {1, 2}`,
`ZPP_{>1/4}^{NP[1], A} ⊆ ZPP_{q/3}^{NP||[q], A}`.

The proof combines:
1. A witness-guessing stage (using `E` random bits, `0` oracle queries) that succeeds with
   probability `≥ 2^{-E}` whenever any seed produces an `a = true` (or `id`/`neg`) YES-query to
   `padNP L'`;
2. When no witness hits, sampling `m = 64 * n^{2c} * (2*E + 15)` seeds, dropping the smallest of
   the four plan types `{00, 01, 10, 11}`, and ordering the remaining 3 types so all `a = false`
   types occupy the surplus residue slots of `sampleMod 3` on `2*s` or `2*s + 1` bits (`s = E + 4`),
   yielding exact success probability `≥ q / 3`.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Turing.MultiTapeTM

section Helpers

private theorem card_filter_bitString_cast {a b : ℕ} (h : a = b) (P : List Bool → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun s : BitString a => P (List.ofFn s)).card =
      (Finset.univ.filter fun y : BitString b => P (List.ofFn y)).card := by
  subst h; rfl

/-- Exact fiber cardinality of `u ↦ sampleMod 3 ((List.ofFn u).take (2 * s))` on
`BitString (2 * s + 1)`: index `0` gets `(2^(2s+1) + 4) / 3` and indices `1, 2` get
`(2^(2s+1) - 2) / 3`. -/
private theorem three_mul_card_sampleMod3_take_even (s : ℕ) (j : Fin 3) :
    3 * ((Finset.univ.filter fun u : BitString (2 * s + 1) =>
      sampleMod 3 (by decide) ((List.ofFn u).take (2 * s)) = j).card : ℝ) =
      (2 : ℝ) ^ (2 * s + 1) + if j.val = 0 then 4 else -2 := by
  have hsplit := card_filter_bitString_add (2 * s) 1
    (fun a _ => sampleMod 3 (by decide) (List.ofFn a) = j)
  have hceq : (Finset.univ.filter fun u : BitString (2 * s + 1) =>
      sampleMod 3 (by decide) ((List.ofFn u).take (2 * s)) = j).card =
      2 * (Finset.univ.filter fun a : BitString (2 * s) =>
        sampleMod 3 (by decide) (List.ofFn a) = j).card := by
    have h1 : (Finset.univ.filter fun u : BitString (2 * s + 1) =>
        sampleMod 3 (by decide) ((List.ofFn u).take (2 * s)) = j).card =
        ∑ a : BitString (2 * s), (Finset.univ.filter fun _ : BitString 1 =>
          sampleMod 3 (by decide) (List.ofFn a) = j).card := by
      refine Eq.trans ?_ hsplit
      congr 1; ext u
      have hsf : Fin.append (fun i => u (Fin.castAdd 1 i)) (fun k => u (Fin.natAdd (2 * s) k)) =
          u := funext fun i => Fin.addCases (fun _ => by simp [Fin.append_left])
        (fun _ => by simp [Fin.append_right]) i
      have htake : (List.ofFn u).take (2 * s) = List.ofFn (fun i => u (Fin.castAdd 1 i)) := by
        conv_lhs => rw [← hsf]
        exact take_ofFn_fin_append _ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake]
    rw [h1]
    calc ∑ a : BitString (2 * s), (Finset.univ.filter fun _ : BitString 1 =>
            sampleMod 3 (by decide) (List.ofFn a) = j).card
        = ∑ a : BitString (2 * s),
            if sampleMod 3 (by decide) (List.ofFn a) = j then 2 else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs with h
          · simp [h, Fintype.card_bool]
          · simp [h]
      _ = 2 * (Finset.univ.filter fun a : BitString (2 * s) =>
            sampleMod 3 (by decide) (List.ofFn a) = j).card := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hceq, Nat.cast_mul, Nat.cast_ofNat]
  have he := three_mul_card_sampleMod_three_even s j
  have hpow : (2 : ℝ) ^ (2 * s + 1) = 2 * (2 : ℝ) ^ (2 * s) := by rw [pow_succ']
  split_ifs at he ⊢ <;> linarith

/-- Select an ordered triple `P : List (Bool × Bool)` (dropping the minimum of `n00, n01, n10, n11`)
with `useOdd : Bool` choosing whether to sample mod `3` on `2*s + 1` (`true`) or `2*s` (`false`)
bits, so every `a = false` element of `P` receives a strictly positive bias above `q/3`. -/
private def selectP3Ordered (q n00 n01 n10 n11 : ℕ) : List (Bool × Bool) × Bool :=
  if decide (n00 ≤ n01) && decide (n00 ≤ n10) && decide (n00 ≤ n11) then
    if q == 1 then ([(false, true), (true, false), (true, true)], false)
    else ([(true, false), (true, true), (false, true)], true)
  else if decide (n01 ≤ n10) && decide (n01 ≤ n11) then
    if q == 1 then ([(false, false), (true, false), (true, true)], false)
    else ([(true, false), (true, true), (false, false)], true)
  else if decide (n10 ≤ n11) then
    if q == 1 then ([(false, false), (false, true), (true, true)], true)
    else ([(true, true), (false, false), (false, true)], false)
  else
    if q == 1 then ([(false, false), (false, true), (true, false)], true)
    else ([(true, false), (false, false), (false, true)], false)

/-- Query selection from an ordered triple `P` given `j : Fin 3`: for `q = 1`, query `P[j]`; for
`q = 2`, drop `P[j]` and query `P[(j + 1) % 3], P[(j + 2) % 3]`. -/
private def pickQ3 (q : ℕ) (P : List (Bool × Bool)) (j : Fin 3) (i : Fin q) : Bool × Bool :=
  if q == 1 then P.getD j.val (false, false)
  else P.getD ((j.val + i.val + 1) % 3) (false, false)

/-- Membership in `selectP3Ordered` coincides with membership in `selectP 3`. -/
private theorem mem_selectP3Ordered_iff {q : ℕ} (hq : q = 1 ∨ q = 2) (n00 n01 n10 n11 : ℕ)
    (ab : Bool × Bool) :
    ab ∈ (selectP3Ordered q n00 n01 n10 n11).1 ↔ ab ∈ selectP 3 n00 n01 n10 n11 := by
  rcases hq with rfl | rfl <;>
    (simp only [selectP3Ordered, selectP_three]; split_ifs <;>
      simp [or_comm, or_left_comm, or_assoc])

private theorem selectP3Ordered_length {q : ℕ} (hq : q = 1 ∨ q = 2) (n00 n01 n10 n11 : ℕ) :
    (selectP3Ordered q n00 n01 n10 n11).1.length = 3 := by
  rcases hq with rfl | rfl <;> (simp only [selectP3Ordered]; split_ifs <;> rfl)

/-- Every slot `(q ∈ {1, 2}, idx : Fin 3)` is covered by `pickQ3` for at least
`(q * 2^(2s+1) - 4) / 3` random strings `u : BitString (2 * s + 1)`, and every `a = false` slot
in `selectP3Ordered` is covered for at least `(q * 2^(2s+1) + 1) / 3` random strings. -/
private theorem three_mul_card_pickQ3_hit {q : ℕ} (hq : q = 1 ∨ q = 2) (s : ℕ)
    (n00 n01 n10 n11 : ℕ) (idx : Fin 3) :
    let res := selectP3Ordered q n00 n01 n10 n11
    let P := res.1
    let useOdd := res.2
    let jOf (u : BitString (2 * s + 1)) : Fin 3 :=
      if useOdd then sampleMod 3 (by decide) (List.ofFn u)
      else sampleMod 3 (by decide) ((List.ofFn u).take (2 * s))
    let cnt := (Finset.univ.filter fun u : BitString (2 * s + 1) =>
      ∃ i : Fin q,
        (if q == 1 then (jOf u).val else ((jOf u).val + i.val + 1) % 3) = idx.val).card
    (q : ℝ) * (2 : ℝ) ^ (2 * s + 1) - 4 ≤ 3 * (cnt : ℝ) ∧
      ((P.getD idx.val (false, false)).1 = false →
        (q : ℝ) * (2 : ℝ) ^ (2 * s + 1) + 1 ≤ 3 * (cnt : ℝ)) := by
  intro res P useOdd jOf cnt
  have hslot_iff : ∀ u : BitString (2 * s + 1),
      (∃ i : Fin q,
        (if q == 1 then (jOf u).val else ((jOf u).val + i.val + 1) % 3) = idx.val) ↔
      (if q == 1 then jOf u = idx else jOf u ≠ idx) := by
    intro u
    rcases hq with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨_, hi⟩; exact Fin.ext hi
      · intro h; exact ⟨⟨0, by decide⟩, congrArg Fin.val h⟩
    · simp only [show ((2 : ℕ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨i, hi⟩ heq
        rw [heq] at hi
        fin_cases idx <;> fin_cases i <;> simp at hi
      · intro hne
        have hidx := idx.isLt
        have hj := (jOf u).isLt
        have hne' : (jOf u).val ≠ idx.val := fun h => hne (Fin.ext h)
        by_cases h0 : ((jOf u).val + 0 + 1) % 3 = idx.val
        · exact ⟨⟨0, by decide⟩, h0⟩
        · exact ⟨⟨1, by decide⟩, by dsimp only; omega⟩
  have hcnt_eq : cnt = (Finset.univ.filter fun u : BitString (2 * s + 1) =>
      if q == 1 then jOf u = idx else jOf u ≠ idx).card := by
    dsimp only [cnt]; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hslot_iff u
  have hcompl_card : ∀ (j : Fin 3),
      (Finset.univ.filter fun u : BitString (2 * s + 1) => jOf u ≠ j).card +
      (Finset.univ.filter fun u : BitString (2 * s + 1) => jOf u = j).card = 2 ^ (2 * s + 1) := by
    intro j
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString (2 * s + 1)))) (fun u => jOf u = j)
    have huniv : (Finset.univ : Finset (BitString (2 * s + 1))).card = 2 ^ (2 * s + 1) := by
      simp [Fintype.card_bool]
    simpa only [ne_eq, huniv, add_comm] using h
  have h3eq : 3 * ((Finset.univ.filter fun u : BitString (2 * s + 1) => jOf u = idx).card : ℝ) =
      (2 : ℝ) ^ (2 * s + 1) +
        if useOdd then (if idx.val < 2 then 1 else -2) else (if idx.val = 0 then 4 else -2) := by
    cases hu : useOdd
    · simp only [jOf, hu, Bool.false_eq_true, ↓reduceIte]
      exact three_mul_card_sampleMod3_take_even s idx
    · simp only [jOf, hu, ↓reduceIte]
      exact three_mul_card_sampleMod_three_odd s idx
  have h3cnt : 3 * (cnt : ℝ) =
      if q == 1 then
        (2 : ℝ) ^ (2 * s + 1) +
          if useOdd then (if idx.val < 2 then 1 else -2) else (if idx.val = 0 then 4 else -2)
      else
        2 * (2 : ℝ) ^ (2 * s + 1) -
          (if useOdd then (if idx.val < 2 then 1 else -2)
           else (if idx.val = 0 then 4 else -2)) := by
    rw [hcnt_eq]
    rcases hq with rfl | rfl
    · simpa using h3eq
    · simp only [show ((2 : ℕ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      have hcR : ((Finset.univ.filter fun u : BitString (2 * s + 1) => jOf u ≠ idx).card : ℝ) +
          ((Finset.univ.filter fun u : BitString (2 * s + 1) => jOf u = idx).card : ℝ) =
          (2 : ℝ) ^ (2 * s + 1) := by exact_mod_cast hcompl_card idx
      linarith
  constructor
  · rw [h3cnt]
    rcases hq with rfl | rfl <;>
      (simp only [beq_self_eq_true, show ((2 : ℕ) == 1) = false by decide, Bool.false_eq_true,
        ↓reduceIte, Nat.cast_one, Nat.cast_ofNat, one_mul];
       cases useOdd <;> fin_cases idx <;> simp <;> linarith)
  · intro hfalse
    rw [h3cnt]
    dsimp only [P, useOdd, res] at hfalse ⊢
    rcases hq with rfl | rfl <;>
      (simp only [selectP3Ordered, beq_self_eq_true, show ((2 : ℕ) == 1) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat, one_mul] at hfalse ⊢;
       cases h1 : (decide (n00 ≤ n01) && decide (n00 ≤ n10) && decide (n00 ≤ n11)) <;>
         simp only [h1, Bool.false_eq_true, ↓reduceIte] at hfalse ⊢
       · cases h2 : (decide (n01 ≤ n10) && decide (n01 ≤ n11)) <;>
           simp only [h2, Bool.false_eq_true, ↓reduceIte] at hfalse ⊢
         · cases h3 : decide (n10 ≤ n11) <;>
             simp only [h3, Bool.false_eq_true, ↓reduceIte] at hfalse ⊢
           · fin_cases idx <;> simp at hfalse ⊢
           · fin_cases idx <;> simp at hfalse ⊢
         · fin_cases idx <;> simp at hfalse ⊢
       · fin_cases idx <;> simp at hfalse ⊢)

end Helpers

public section

/-- **Theorem 2(ii) "moreover" (relativized)**: For `q ∈ {1, 2}`,
`ZPP_{>1/4}^{NP[1], A} ⊆ ZPP_{q/3}^{NP||[q], A}`. -/
theorem theorem2_ii_moreover_relativized (A : Set (List Bool)) {q : ℕ} (hq : q = 1 ∨ q = 2) :
    ZPPNPAboveWithOracle A 1 (1 / 4) ⊆ ZPPNPWithOracle A q (fun _ => (q : ℝ) / 3) := by
  classical
  have hq1 : 1 ≤ q := by rcases hq with rfl | rfl <;> decide
  have hq2 : q ≤ 2 := by rcases hq with rfl | rfl <;> decide
  intro L hL
  rw [mem_ZPPNPAboveWithOracle_iff] at hL
  obtain ⟨c, N₀, hL⟩ := hL
  rw [mem_ZPPNPWithOracle_iff] at hL
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hL
  let L'' : Set (List Bool) := padNP L'
  have hL'' : L'' ∈ NPWithOracle A encBits := padNP_mem_NPWithOracle hL'
  obtain ⟨p'', V'', hV'', hL''_spec⟩ := padNP_mem_NPWithOracle hL'
  let M₁ : List Bool × List Bool → QueryPlan 1 (Option Bool) := fun p => elimConstPlanOpt (M p)
  have hM₁ : ComputableInPolyTimeWithOracle A M₁ (encPair encBits encBits)
      (encQueryPlan 1 (encOption encBool)) := hM.map computableInPolyTime_elimConstPlanOpt
  have hM₁q : ComputableInPolyTimeWithOracle A (fun p : List Bool × List Bool => (M₁ p).1 0)
      (encPair encBits encBits) encBits :=
    hM₁.map ((ComputableInPolyTime.pi_apply encBits 0).comp (ComputableInPolyTime.fst _ _))
  obtain ⟨cB, dB, hBbound⟩ := ComputableInPolyTimeWithOracle.exists_output_length_bound hM₁q
  let BPoly : Polynomial ℕ :=
    Polynomial.C cB * (Polynomial.C 2 * Polynomial.X + r + Polynomial.C 3) ^ dB
  have hquery_len : ∀ (x : List Bool) (s : BitString (r.eval x.length)),
      ((M₁ (x, List.ofFn s)).1 0).length ≤ BPoly.eval x.length := by
    intro x s
    have hb := hBbound (x, List.ofFn s)
    simp only [encBits, Function.Embedding.refl_apply, length_encPair, List.length_ofFn] at hb
    have hbase : 2 * x.length + 1 + r.eval x.length + 1 ≤
        2 * x.length + r.eval x.length + 3 := by omega
    have hpow := Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hbase dB)
    refine hb.trans (hpow.trans_eq ?_)
    simp [BPoly]
  let WPoly : Polynomial ℕ := p''.comp BPoly
  let EPoly : Polynomial ℕ := r + WPoly
  let N₁ : ℕ := max N₀ 1
  refine mem_ZPPNPWithOracle_of_ge N₁ (fun _ _ => by
    have : (q : ℝ) ≤ 2 := Nat.cast_le.mpr hq2
    linarith) ?_
  -- Stage 1: witness-guessing function `hitOpt (x, ew) : Option Bool` (0 NP queries!)
  let hitOpt : List Bool × List Bool → Option Bool := fun p =>
    let x := p.1
    let ew := p.2
    let rn := r.eval x.length
    let pl := M₁ (x, ew.take rn)
    if V'' (pl.1 0, (ew.drop rn).take (p''.eval (pl.1 0).length)) then pl.2 (fun _ => true)
    else none
  have hhitOpt : ComputableInPolyTimeWithOracle A hitOpt (encPair encBits encBits)
      (encOption encBool) := by
    have harg1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => (p.1, p.2.take (r.eval p.1.length)))
        (encPair encBits encBits) (encPair encBits encBits) := by
      have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
          (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
      have hrn :=
        (ComputableInPolyTime.unary_eval r).comp (ComputableInPolyTime.length_bits.comp hx)
      exact hx.prod (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _) hrn)
    have hstep1 : ComputableInPolyTimeWithOracle A
        (fun p : List Bool × List Bool => M₁ (p.1, p.2.take (r.eval p.1.length)))
        (encPair encBits encBits) (encQueryPlan 1 (encOption encBool)) := hM₁.preprocess harg1
    have hstep2 : ComputableInPolyTimeWithOracle A
        (fun pair : (List Bool × List Bool) × QueryPlan 1 (Option Bool) =>
          let x := pair.1.1
          let ew := pair.1.2
          let pl := pair.2
          if V'' (pl.1 0, (ew.drop (r.eval x.length)).take (p''.eval (pl.1 0).length)) then
            pl.2 (fun _ => true)
          else none)
        (encPair (encPair encBits encBits) (encQueryPlan 1 (encOption encBool)))
        (encOption encBool) := by
      let encP := encPair (encPair encBits encBits) (encQueryPlan 1 (encOption encBool))
      have hpl : ComputableInPolyTime
          (fun pair : (List Bool × List Bool) × QueryPlan 1 (Option Bool) => pair.2)
          encP (encQueryPlan 1 (encOption encBool)) := ComputableInPolyTime.snd _ _
      have hx : ComputableInPolyTime
          (fun pair : (List Bool × List Bool) × QueryPlan 1 (Option Bool) => pair.1.1)
          encP encBits := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hew : ComputableInPolyTime
          (fun pair : (List Bool × List Bool) × QueryPlan 1 (Option Bool) => pair.1.2)
          encP encBits := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hz : ComputableInPolyTime
          (fun pair : (List Bool × List Bool) × QueryPlan 1 (Option Bool) => pair.2.1 0)
          encP encBits :=
        ((ComputableInPolyTime.pi_apply encBits 0).comp (ComputableInPolyTime.fst _ _)).comp hpl
      have hrn :=
        (ComputableInPolyTime.unary_eval r).comp (ComputableInPolyTime.length_bits.comp hx)
      have hdrop := ComputableInPolyTime.bitsDropWithInput hew hrn
      have hwlen :=
        (ComputableInPolyTime.unary_eval p'').comp (ComputableInPolyTime.length_bits.comp hz)
      have hVarg : ComputableInPolyTime
          (fun pair : (List Bool × List Bool) × QueryPlan 1 (Option Bool) =>
            (pair.2.1 0, (pair.1.2.drop (r.eval pair.1.1.length)).take
              (p''.eval (pair.2.1 0).length)))
          encP (encPair encBits encBits) :=
        hz.prod (ComputableInPolyTime.bitsTakeWithInput hdrop hwlen)
      have hVrun := hV''.preprocess hVarg
      have hval1 : ComputableInPolyTime
          (fun pair : (List Bool × List Bool) × QueryPlan 1 (Option Bool) =>
            pair.2.2 (fun _ => true)) encP (encOption encBool) :=
        ((ComputableInPolyTime.pi_apply (encOption encBool) (fun _ : Fin 1 => true)).comp
          (ComputableInPolyTime.snd _ _)).comp hpl
      exact hVrun.map_with
        (g := fun pair res => if res then pair.2.2 (fun _ => true) else none)
        (ComputableInPolyTime.ite' (ComputableInPolyTime.snd encP encBool)
          (hval1.comp (ComputableInPolyTime.fst encP encBool))
          (ComputableInPolyTime.const none))
    exact ComputableInPolyTimeWithOracle.bind_with
      (f := fun p : List Bool × List Bool => M₁ (p.1, p.2.take (r.eval p.1.length)))
      (g := fun (p : List Bool × List Bool) (pl : QueryPlan 1 (Option Bool)) =>
        if V'' (pl.1 0, (p.2.drop (r.eval p.1.length)).take (p''.eval (pl.1 0).length)) then
          pl.2 (fun _ => true)
        else none)
      hstep1 hstep2
  have hhitOpt_sound : ∀ (x ew : List Bool) (b : Bool),
      ew.length = EPoly.eval x.length → hitOpt (x, ew) = some b → (b = true ↔ x ∈ L) := by
    intro x ew b hew hht
    dsimp only [hitOpt] at hht
    cases hV : V'' ((M₁ (x, ew.take (r.eval x.length))).1 0,
      (ew.drop (r.eval x.length)).take
        (p''.eval ((M₁ (x, ew.take (r.eval x.length))).1 0).length))
    · simp [hV] at hht
    · simp only [hV, ↓reduceIte] at hht
      have hE_eq : EPoly.eval x.length = r.eval x.length + WPoly.eval x.length := by simp [EPoly]
      have htlen : (ew.take (r.eval x.length)).length = r.eval x.length := by
        rw [List.length_take]; omega
      let s : BitString (r.eval x.length) := fun i => (ew.take (r.eval x.length))[i]'(by omega)
      have hs_eq : List.ofFn s = ew.take (r.eval x.length) :=
        List.ext_getElem (by simp [htlen]) fun _ _ _ => by simp [s]
      have hp''le : p''.eval ((M₁ (x, List.ofFn s)).1 0).length ≤ WPoly.eval x.length := by
        simpa [WPoly, Polynomial.eval_comp] using poly_eval_mono p'' (hquery_len x s)
      have hdroplen : (ew.drop (r.eval x.length)).length = WPoly.eval x.length := by
        rw [List.length_drop]; omega
      have hw_in : (M₁ (x, List.ofFn s)).1 0 ∈ L'' := by
        rw [hL''_spec]
        refine ⟨(ew.drop (r.eval x.length)).take (p''.eval ((M₁ (x, List.ofFn s)).1 0).length),
          by
            simp only [encBits, Function.Embedding.refl_apply, List.length_take, hdroplen]
            exact Nat.min_eq_left hp''le,
          by rw [hs_eq]; exact hV⟩
      have heval : evalQueryPlan L' (M (x, List.ofFn s)) = some b := by
        rw [← evalQueryPlan_elimConstPlanOpt L', evalQueryPlan_eq L'']
        have hfn : (fun i : Fin 1 => decide ((M₁ (x, List.ofFn s)).1 i ∈ L'')) =
            fun _ => true := funext fun i => by
          rw [Subsingleton.elim i 0, decide_eq_true_eq]; exact hw_in
        rw [hfn, hs_eq]; exact hht
      exact (hdec x).1 s b heval
  have hexistsHit_of_true_seed : ∀ (x : List Bool) (s : BitString (r.eval x.length)) (b : Bool),
      (M₁ (x, List.ofFn s)).2 (fun _ => true) = some b →
      (M₁ (x, List.ofFn s)).1 0 ∈ L'' →
      ∃ ew : BitString (EPoly.eval x.length), hitOpt (x, List.ofFn ew) = some b := by
    intro x s b hpl hmem
    have hE_eq : EPoly.eval x.length = r.eval x.length + WPoly.eval x.length := by simp [EPoly]
    rw [hL''_spec] at hmem
    obtain ⟨w, hwLen, hVw⟩ := hmem
    simp only [encBits, Function.Embedding.refl_apply] at hwLen
    have hp''le : p''.eval ((M₁ (x, List.ofFn s)).1 0).length ≤ WPoly.eval x.length := by
      simpa [WPoly, Polynomial.eval_comp] using poly_eval_mono p'' (hquery_len x s)
    let ewL : List Bool := List.ofFn s ++ w ++
      List.replicate (WPoly.eval x.length - p''.eval ((M₁ (x, List.ofFn s)).1 0).length) false
    have hewLen : ewL.length = EPoly.eval x.length := by
      simp only [ewL, List.length_append, List.length_ofFn, List.length_replicate, hwLen]; omega
    let ew : BitString (EPoly.eval x.length) := fun i => ewL[i]'(by omega)
    have hew_eq : List.ofFn ew = ewL :=
      List.ext_getElem (by simp [hewLen]) fun _ _ _ => by simp [ew]
    refine ⟨ew, ?_⟩
    rw [hew_eq]
    have hlen_s : (List.ofFn s).length = r.eval x.length := List.length_ofFn
    have htake : ewL.take (r.eval x.length) = List.ofFn s := by
      simp only [ewL, List.append_assoc,
        List.take_append_of_le_length (by omega : r.eval x.length ≤ (List.ofFn s).length),
        List.take_of_length_le (by omega : (List.ofFn s).length ≤ r.eval x.length)]
    have hdrop : ewL.drop (r.eval x.length) = w ++
        List.replicate (WPoly.eval x.length - p''.eval ((M₁ (x, List.ofFn s)).1 0).length)
          false := by
      simp only [ewL, List.append_assoc,
        List.drop_append_of_le_length (by omega : r.eval x.length ≤ (List.ofFn s).length),
        List.drop_of_length_le (by omega : (List.ofFn s).length ≤ r.eval x.length),
        List.nil_append]
    have hwtake : (ewL.drop (r.eval x.length)).take (p''.eval ((M₁ (x, List.ofFn s)).1 0).length) =
        w := by
      rw [hdrop, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    simp only [hitOpt, htake, hwtake, hVw, ↓reduceIte, hpl]
  -- Stage 2: sampling + parity-ordered `sampleMod 3`
  let L_ora : Set (List Bool) := taggedUnionNP L'' (thresholdNPBits L'')
  have hL_ora : L_ora ∈ NPWithOracle A encBits :=
    taggedUnionNP_mem_NPWithOracle hL'' (thresholdNPBits_mem_NPWithOracle hL'')
  let sPoly : Polynomial ℕ := EPoly + Polynomial.C 4
  let tPoly : Polynomial ℕ := Polynomial.C 2 * sPoly + Polynomial.C 1
  let mPoly : Polynomial ℕ :=
    Polynomial.C 64 * Polynomial.X ^ (2 * c) * (Polynomial.C 2 * EPoly + Polynomial.C 15)
  let rNew : Polynomial ℕ := (EPoly + mPoly * r) + tPoly
  let mkPairs : List Bool × List Bool → List (List Bool × List Bool) := fun p =>
    let n := p.1.length
    let E := EPoly.eval n
    let m := mPoly.eval n
    let rn := r.eval n
    (BitString.listRows m rn ((p.2.drop E).take (m * rn))).map (fun s => (p.1, s))
  let queryForAB (plans : List (QueryPlan 1 (Option Bool))) (ab : Bool × Bool) : List Bool :=
    let zs := (plans.filter fun pl => !isFullPlanOpt pl && (typeOfPlanOpt pl == ab)).map fun pl =>
      pl.1 0
    if ab.1 then true :: encThresholdQuery (zs, 1)
    else true :: encThresholdQuery (zs, zs.length)
  let cntOf (plans : List (QueryPlan 1 (Option Bool))) (ab : Bool × Bool) : ℕ :=
    (plans.filter fun pl => !isFullPlanOpt pl && (typeOfPlanOpt pl == ab)).length
  let postPlan :
      (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) →
        QueryPlan q (Option Bool) :=
    fun ⟨⟨hOpt, plans⟩, ⟨jOdd, jEven⟩⟩ =>
      match hOpt with
      | some b => (fun _ => [], fun _ => some b)
      | none =>
        match plans.find? (fun pl => isFullPlanOpt pl) with
        | some pl =>
          (fun _ => false :: pl.1 0, fun ans => pl.2 (fun _ => ans ⟨0, hq1⟩))
        | none =>
          let res := selectP3Ordered q (cntOf plans (false, false)) (cntOf plans (false, true))
            (cntOf plans (true, false)) (cntOf plans (true, true))
          let P := res.1
          let j := if res.2 then jOdd else jEven
          let Q : Fin q → Bool × Bool := fun i => pickQ3 q P j i
          (fun i => queryForAB plans (Q i),
            fun ans =>
              match (List.finRange q).find? (fun i => ans i == (Q i).1) with
              | some i => some (Q i).2
              | none => none)
  let jPair (p : List Bool × List Bool) : Fin 3 × Fin 3 :=
    let n := p.1.length
    let u := (p.2.drop (EPoly.eval n + mPoly.eval n * r.eval n)).take (tPoly.eval n)
    (sampleMod 3 (by decide) u, sampleMod 3 (by decide) (u.take (2 * sPoly.eval n)))
  let MNew : List Bool × List Bool → QueryPlan q (Option Bool) := fun p =>
    postPlan ((hitOpt (p.1, p.2.take (EPoly.eval p.1.length)), (mkPairs p).map M₁), jPair p)
  have hmkPairs : ComputableInPolyTime mkPairs
      (encPair encBits encBits) (encList (encPair encBits encBits)) := by
    have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hc : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hn := ComputableInPolyTime.length_bits.comp hx
    have hE := (ComputableInPolyTime.unary_eval EPoly).comp hn
    have hm' := (ComputableInPolyTime.unary_eval mPoly).comp hn
    have hr' := (ComputableInPolyTime.unary_eval r).comp hn
    have hslice := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hc hE) (ComputableInPolyTime.unary_mul' hm' hr')
    have hrows := ComputableInPolyTime.bitsRowsWithInput hm' hr' hslice
    exact ComputableInPolyTime.mapWithInput hrows
      ((hx.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hpostPlan : ComputableInPolyTime postPlan
      (encPair (encPair (encOption encBool) (encList (encQueryPlan 1 (encOption encBool))))
        (encPair (encFinite (Fin 3)) (encFinite (Fin 3))))
      (encQueryPlan q (encOption encBool)) := by
    let encPlans := encList (encQueryPlan 1 (encOption encBool))
    let encIn := encPair (encPair (encOption encBool) encPlans)
      (encPair (encFinite (Fin 3)) (encFinite (Fin 3)))
    have hhOpt : ComputableInPolyTime
        (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) => z.1.1)
        encIn (encOption encBool) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hplans : ComputableInPolyTime
        (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) => z.1.2)
        encIn encPlans :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hjOdd : ComputableInPolyTime
        (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) => z.2.1)
        encIn (encFinite (Fin 3)) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hjEven : ComputableInPolyTime
        (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) => z.2.2)
        encIn (encFinite (Fin 3)) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hhasHit := ComputableInPolyTime.optionIsSome hhOpt
    have hbrHit : ComputableInPolyTime
        (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) =>
          ((fun _ : Fin q => ([] : List Bool)), fun _ : Fin q → Bool => z.1.1))
        encIn (encQueryPlan q (encOption encBool)) :=
      (ComputableInPolyTime.const _).prod (ComputableInPolyTime.pi fun _ => hhOpt)
    have hfind : ComputableInPolyTime
        (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) =>
          z.1.2.find? (fun pl => isFullPlanOpt pl))
        encIn (encOption (encQueryPlan 1 (encOption encBool))) :=
      ComputableInPolyTime.findWithInput hplans
        (computableInPolyTime_isFullPlanOpt.comp (ComputableInPolyTime.snd _ _))
    have hhasFull := ComputableInPolyTime.optionIsSome hfind
    let dfltPlan : QueryPlan 1 (Option Bool) := (fun _ => [], fun _ => none)
    have hfullPlan := ComputableInPolyTime.optionGetDWithInput hfind
      (ComputableInPolyTime.const dfltPlan)
    have hbrFull : ComputableInPolyTime
        (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) =>
          let pl := (z.1.2.find? (fun pl => isFullPlanOpt pl)).getD dfltPlan
          ((fun _ : Fin q => false :: pl.1 0),
            fun ans : Fin q → Bool => pl.2 (fun _ => ans ⟨0, hq1⟩)))
        encIn (encQueryPlan q (encOption encBool)) := by
      refine (ComputableInPolyTime.pi fun _ => ?_).prod (ComputableInPolyTime.pi fun ans => ?_)
      · have hq0 := ((ComputableInPolyTime.pi_apply encBits 0).comp
          (ComputableInPolyTime.fst _ _)).comp hfullPlan
        exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false]) hq0
      · exact ((ComputableInPolyTime.pi_apply (encOption encBool) (fun _ => ans ⟨0, hq1⟩)).comp
          (ComputableInPolyTime.snd _ _)).comp hfullPlan
    have hqAB : ∀ ab : Bool × Bool, ComputableInPolyTime
        (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) =>
          queryForAB z.1.2 ab) encIn encBits := by
      intro ab
      have hzs := (computableInPolyTime_extractABQueries ab).comp hplans
      cases ha : ab.1
      · have hq := (ComputableInPolyTime.of_eq (encIn := encThresholdQuery) (encOut := encBits)
          fun _ => rfl).comp (hzs.prod ((ComputableInPolyTime.length_list encBits).comp hzs))
        simpa [queryForAB, ha] using
          ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hq
      · have hq := (ComputableInPolyTime.of_eq (encIn := encThresholdQuery) (encOut := encBits)
          fun _ => rfl).comp (hzs.prod (ComputableInPolyTime.const 1))
        simpa [queryForAB, ha] using
          ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hq
    have hcnt : ∀ ab : Bool × Bool, ComputableInPolyTime
        (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) =>
          cntOf z.1.2 ab) encIn encUnary := by
      intro ab
      have hzs := (computableInPolyTime_extractABQueries ab).comp hplans
      have hlen := (ComputableInPolyTime.length_list encBits).comp hzs
      exact hlen.of_enc_eq fun z => by simp [cntOf, List.length_map]
    have hc00 := hcnt (false, false)
    have hc01 := hcnt (false, true)
    have hc10 := hcnt (true, false)
    have hc11 := hcnt (true, true)
    have h00_min := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc00 hc01)
      (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc00 hc10)
        (ComputableInPolyTime.unary_le' hc00 hc11) (ComputableInPolyTime.const false))
      (ComputableInPolyTime.const false)
    have h01_min := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc01 hc10)
      (ComputableInPolyTime.unary_le' hc01 hc11) (ComputableInPolyTime.const false)
    have h10_min := ComputableInPolyTime.unary_le' hc10 hc11
    have hres : ComputableInPolyTime
        (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) =>
          selectP3Ordered q (cntOf z.1.2 (false, false)) (cntOf z.1.2 (false, true))
            (cntOf z.1.2 (true, false)) (cntOf z.1.2 (true, true)))
        encIn (encPair (encList (encPair encBool encBool)) encBool) := by
      have hcomp : ComputableInPolyTime _ encIn
          (encPair (encList (encPair encBool encBool)) encBool) :=
        ComputableInPolyTime.ite' h00_min
          (ComputableInPolyTime.const (if q == 1 then
              ([(false, true), (true, false), (true, true)], false)
            else ([(true, false), (true, true), (false, true)], true)))
          (ComputableInPolyTime.ite' h01_min
            (ComputableInPolyTime.const (if q == 1 then
                ([(false, false), (true, false), (true, true)], false)
              else ([(true, false), (true, true), (false, false)], true)))
            (ComputableInPolyTime.ite' h10_min
              (ComputableInPolyTime.const (if q == 1 then
                  ([(false, false), (false, true), (true, true)], true)
                else ([(true, true), (false, false), (false, true)], false)))
              (ComputableInPolyTime.const (if q == 1 then
                  ([(false, false), (false, true), (true, false)], true)
                else ([(true, false), (false, false), (false, true)], false)))))
      refine hcomp.of_enc_eq fun z => congrArg _ ?_
      dsimp only [selectP3Ordered]
      cases decide (cntOf z.1.2 (false, false) ≤ cntOf z.1.2 (false, true)) <;>
        cases decide (cntOf z.1.2 (false, false) ≤ cntOf z.1.2 (true, false)) <;>
        cases decide (cntOf z.1.2 (false, false) ≤ cntOf z.1.2 (true, true)) <;>
        cases decide (cntOf z.1.2 (false, true) ≤ cntOf z.1.2 (true, false)) <;>
        cases decide (cntOf z.1.2 (false, true) ≤ cntOf z.1.2 (true, true)) <;> rfl
    have hP := (ComputableInPolyTime.fst _ _).comp hres
    have huseOdd := (ComputableInPolyTime.snd _ _).comp hres
    have hjSel := ComputableInPolyTime.ite' huseOdd hjOdd hjEven
    have hQi : ∀ i : Fin q, ComputableInPolyTime
        (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) =>
          let res := selectP3Ordered q (cntOf z.1.2 (false, false)) (cntOf z.1.2 (false, true))
            (cntOf z.1.2 (true, false)) (cntOf z.1.2 (true, true))
          pickQ3 q res.1 (if res.2 then z.2.1 else z.2.2) i)
        encIn (encPair encBool encBool) := by
      intro i
      have hidx : ComputableInPolyTime
          (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) =>
            let res := selectP3Ordered q (cntOf z.1.2 (false, false)) (cntOf z.1.2 (false, true))
              (cntOf z.1.2 (true, false)) (cntOf z.1.2 (true, true))
            let j := if res.2 then z.2.1 else z.2.2
            if q == 1 then j.val else (j.val + i.val + 1) % 3)
          encIn encUnary :=
        (ComputableInPolyTime.of_finite (encIn := encFinite (Fin 3)) (encOut := encUnary)
          fun j : Fin 3 => if q == 1 then j.val else (j.val + i.val + 1) % 3).comp hjSel
      refine (ComputableInPolyTime.listGetDWithInput hP hidx (false, false)).of_enc_eq
        fun z => congrArg _ ?_
      dsimp only [pickQ3]; split_ifs <;> rfl
    have hQfun := ComputableInPolyTime.pi hQi
    have hbrNonFull : ComputableInPolyTime
        (fun z : (Option Bool × List (QueryPlan 1 (Option Bool))) × (Fin 3 × Fin 3) =>
          let res := selectP3Ordered q (cntOf z.1.2 (false, false)) (cntOf z.1.2 (false, true))
            (cntOf z.1.2 (true, false)) (cntOf z.1.2 (true, true))
          let Q : Fin q → Bool × Bool :=
            fun i => pickQ3 q res.1 (if res.2 then z.2.1 else z.2.2) i
          ((fun i : Fin q => queryForAB z.1.2 (Q i)),
            fun ans : Fin q → Bool =>
              match (List.finRange q).find? (fun i => ans i == (Q i).1) with
              | some i => some (Q i).2
              | none => none))
        encIn (encQueryPlan q (encOption encBool)) := by
      refine (ComputableInPolyTime.pi fun i => ?_).prod (ComputableInPolyTime.pi fun ans => ?_)
      · have hq00 := hqAB (false, false)
        have hq01 := hqAB (false, true)
        have hq10 := hqAB (true, false)
        have hq11 := hqAB (true, true)
        have ha := (ComputableInPolyTime.fst encBool encBool).comp (hQi i)
        have hb := (ComputableInPolyTime.snd encBool encBool).comp (hQi i)
        have hite := ComputableInPolyTime.ite' ha
          (ComputableInPolyTime.ite' hb hq11 hq10)
          (ComputableInPolyTime.ite' hb hq01 hq00)
        refine hite.of_enc_eq fun z => congrArg _ ?_
        dsimp only [Function.comp_apply]
        have h4 : ∀ ab : Bool × Bool, queryForAB z.1.2 ab =
            if ab.1 = true then
              (if ab.2 = true then queryForAB z.1.2 (true, true)
               else queryForAB z.1.2 (true, false))
            else
              (if ab.2 = true then queryForAB z.1.2 (false, true)
               else queryForAB z.1.2 (false, false)) :=
          fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
        exact h4 _
      · exact (ComputableInPolyTime.of_finite (encIn := encPi (encPair encBool encBool))
          (encOut := encOption encBool) fun Q : Fin q → Bool × Bool =>
            match (List.finRange q).find? (fun i => ans i == (Q i).1) with
            | some i => some (Q i).2
            | none => none).comp hQfun
    have hite := ComputableInPolyTime.ite' hhasHit hbrHit
      (ComputableInPolyTime.ite' hhasFull hbrFull hbrNonFull)
    refine hite.of_enc_eq fun ⟨⟨hOpt, plans⟩, ⟨jOdd, jEven⟩⟩ => congrArg _ ?_
    dsimp only [postPlan]
    cases hOpt with
    | some b => rfl
    | none =>
      cases h : plans.find? (fun pl => isFullPlanOpt pl) <;> simp
  have hMNew : ComputableInPolyTimeWithOracle A MNew (encPair encBits encBits)
      (encQueryPlan q (encOption encBool)) := by
    have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hc : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hn := ComputableInPolyTime.length_bits.comp hx
    have hE := (ComputableInPolyTime.unary_eval EPoly).comp hn
    have hm' := (ComputableInPolyTime.unary_eval mPoly).comp hn
    have hr' := (ComputableInPolyTime.unary_eval r).comp hn
    have hs' := (ComputableInPolyTime.unary_eval sPoly).comp hn
    have ht' := (ComputableInPolyTime.unary_eval tPoly).comp hn
    have hhit_run : ComputableInPolyTimeWithOracle A
        (fun p : List Bool × List Bool => hitOpt (p.1, p.2.take (EPoly.eval p.1.length)))
        (encPair encBits encBits) (encOption encBool) :=
      hhitOpt.preprocess (hx.prod (ComputableInPolyTime.bitsTakeWithInput hc hE))
    have hmap : ComputableInPolyTimeWithOracle A (fun p => (mkPairs p).map M₁)
        (encPair encBits encBits) (encList (encQueryPlan 1 (encOption encBool))) :=
      ComputableInPolyTimeWithOracle.mapListWithInput ([], [])
        (fun _ => [], fun _ => none) hmkPairs (hM₁.preprocess (ComputableInPolyTime.snd _ _))
    have hEmr := ComputableInPolyTime.unary_add' hE (ComputableInPolyTime.unary_mul' hm' hr')
    have hu := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hc hEmr) ht'
    have hjOdd := (computableInPolyTime_sampleMod 3 (by decide)).comp hu
    have h2s := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hs'
    have hjEven := (computableInPolyTime_sampleMod 3 (by decide)).comp
      (ComputableInPolyTime.bitsTakeWithInput hu h2s)
    have hjPair : ComputableInPolyTime jPair (encPair encBits encBits)
        (encPair (encFinite (Fin 3)) (encFinite (Fin 3))) :=
      (hjOdd.prod hjEven).of_enc_eq fun _ => rfl
    have hpostPair : ComputableInPolyTime
        (fun pair : (List Bool × List Bool) × (Option Bool × List (QueryPlan 1 (Option Bool))) =>
          postPlan (pair.2, jPair pair.1))
        (encPair (encPair encBits encBits)
          (encPair (encOption encBool) (encList (encQueryPlan 1 (encOption encBool)))))
        (encQueryPlan q (encOption encBool)) :=
      (hpostPlan.comp ((ComputableInPolyTime.snd _ _).prod
        (hjPair.comp (ComputableInPolyTime.fst _ _)))).of_enc_eq fun _ => rfl
    exact (hhit_run.prod hmap).map_with (g := fun p res => postPlan (res, jPair p)) hpostPair
  refine ⟨rNew, MNew, L_ora, hMNew, hL_ora, fun x hxlen => ?_⟩
  let n := x.length
  let E := EPoly.eval n
  let sn := sPoly.eval n
  let tn := tPoly.eval n
  let m := mPoly.eval n
  let rn := r.eval n
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hxlen
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hxlen
  have hsn_eq : sn = E + 4 := by simp [sn, sPoly, E]
  have htn_eq : tn = 2 * sn + 1 := by simp [tn, tPoly, sn]
  have hm_eq : m = 64 * n ^ (2 * c) * (2 * E + 15) := by simp [m, mPoly, E]
  have hrNew_eq : rNew.eval n = (E + m * rn) + tn := by simp [rNew, E, m, rn, tn]
  have hm_pos : 0 < m := by
    have h1 : 1 ≤ n ^ (2 * c) := Nat.one_le_pow _ _ hn1
    rw [hm_eq]; nlinarith
  have hMNew_split : ∀ (ew : BitString E) (samp : BitString (m * rn)) (u : BitString (2 * sn + 1)),
      let coins := Fin.append (Fin.append ew samp) u
      let g : Fin m → QueryPlan 1 (Option Bool) := fun i =>
        M₁ (x, List.ofFn (BitString.block samp i))
      MNew (x, List.ofFn coins) =
        postPlan ((hitOpt (x, List.ofFn ew), List.ofFn g),
          (sampleMod 3 (by decide) (List.ofFn u),
           sampleMod 3 (by decide) ((List.ofFn u).take (2 * sn)))) := by
    intro ew samp u
    have htakeE : (List.ofFn (Fin.append (Fin.append ew samp) u)).take E = List.ofFn ew := by
      rw [List.ofFn_fin_append, List.ofFn_fin_append, List.append_assoc,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hslice : ((List.ofFn (Fin.append (Fin.append ew samp) u)).drop E).take (m * rn) =
        List.ofFn samp := by
      rw [List.ofFn_fin_append, List.ofFn_fin_append, List.append_assoc,
        List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdropU : ((List.ofFn (Fin.append (Fin.append ew samp) u)).drop (E + m * rn)).take tn =
        List.ofFn u := by
      rw [htn_eq, drop_ofFn_fin_append, List.take_of_length_le (by simp)]
    have hplans : (mkPairs (x, List.ofFn (Fin.append (Fin.append ew samp) u))).map M₁ =
        List.ofFn (fun i : Fin m => M₁ (x, List.ofFn (BitString.block samp i))) := by
      simp only [mkPairs, n, E, m, rn, hslice, BitString.listRows_ofFn, List.map_ofFn,
        Function.comp_def]
    simp only [MNew, jPair, n, E, sn, tn, m, rn, htakeE, hdropU, hplans]
  have hqueryAB_iff : ∀ (samp : BitString (m * rn)) (ab : Bool × Bool),
      let g : Fin m → QueryPlan 1 (Option Bool) := fun i =>
        M₁ (x, List.ofFn (BitString.block samp i))
      (decide (queryForAB (List.ofFn g) ab ∈ L_ora) = ab.1) ↔
        ∃ i : Fin m, isFullPlanOpt (g i) = false ∧ typeOfPlanOpt (g i) = ab ∧
          evalQueryPlan L' (M (x, List.ofFn (BitString.block samp i))) = some ab.2 := by
    intro samp ab
    let g : Fin m → QueryPlan 1 (Option Bool) := fun i =>
      M₁ (x, List.ofFn (BitString.block samp i))
    let zs := ((List.ofFn g).filter fun pl => !isFullPlanOpt pl && (typeOfPlanOpt pl == ab)).map
      fun pl => pl.1 0
    cases ha : ab.1
    · simp only [queryForAB, ha, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, L_ora,
        mem_taggedUnionNP_true, encThresholdQuery_mem_thresholdNPBits]
      constructor
      · intro hnot
        have hex : ∃ z ∈ zs, z ∉ L'' := by
          by_contra hall; push Not at hall
          apply hnot
          rw [Finset.filter_true_of_mem fun idx _ => hall _ (List.getElem_mem idx.isLt),
            Finset.card_univ, Fintype.card_fin]
        obtain ⟨z, hz, hzL⟩ := hex
        simp only [zs, List.mem_map, List.mem_filter, List.mem_ofFn, Bool.and_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hz
        obtain ⟨pl, ⟨⟨i, rfl⟩, hnf, hty⟩, rfl⟩ := hz
        refine ⟨i, hnf, hty, ?_⟩
        rw [← evalQueryPlan_elimConstPlanOpt L', evalQueryPlan_nonFull_eq_some_iff L'' (g i)
          (elimConstPlanOpt_nonconst _) hnf]
        exact ⟨by rw [hty], by rw [hty, ha, decide_eq_false_iff_not]; exact hzL⟩
      · rintro ⟨i, hnf, hty, heval⟩ hle
        rw [← evalQueryPlan_elimConstPlanOpt L', evalQueryPlan_nonFull_eq_some_iff L'' (g i)
          (elimConstPlanOpt_nonconst _) hnf] at heval
        have hzL : (g i).1 0 ∉ L'' := by
          have := heval.2; rw [hty, ha, decide_eq_false_iff_not] at this; exact this
        have hzmem : (g i).1 0 ∈ zs := by
          simp only [zs, List.mem_map, List.mem_filter, List.mem_ofFn, Bool.and_eq_true,
            Bool.not_eq_true', beq_iff_eq]
          exact ⟨g i, ⟨⟨i, rfl⟩, hnf, hty⟩, rfl⟩
        obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hzmem
        have hsub : (Finset.univ.filter fun j : Fin zs.length => zs[j] ∈ L'') ⊆
            Finset.univ.erase ⟨idx, hidx⟩ := by
          intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro heq
          have hmem := (Finset.mem_filter.mp hj).2
          rw [heq] at hmem
          exact hzL (hidx_eq ▸ hmem)
        have hlt := (Finset.card_le_card hsub).trans_eq (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
        change zs.length ≤ (Finset.univ.filter fun j : Fin zs.length => zs[j] ∈ L'').card at hle
        omega
    · simp only [queryForAB, ha, ↓reduceIte, decide_eq_true_eq, L_ora, mem_taggedUnionNP_true,
        encThresholdQuery_one_mem_iff]
      constructor
      · rintro ⟨z, hz, hzL⟩
        simp only [List.mem_map, List.mem_filter, List.mem_ofFn, Bool.and_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hz
        obtain ⟨pl, ⟨⟨i, rfl⟩, hnf, hty⟩, rfl⟩ := hz
        refine ⟨i, hnf, hty, ?_⟩
        rw [← evalQueryPlan_elimConstPlanOpt L', evalQueryPlan_nonFull_eq_some_iff L'' (g i)
          (elimConstPlanOpt_nonconst _) hnf]
        exact ⟨by rw [hty], by rw [hty, ha, decide_eq_true_eq]; exact hzL⟩
      · rintro ⟨i, hnf, hty, heval⟩
        rw [← evalQueryPlan_elimConstPlanOpt L', evalQueryPlan_nonFull_eq_some_iff L'' (g i)
          (elimConstPlanOpt_nonconst _) hnf] at heval
        have hzL : (g i).1 0 ∈ L'' := by
          have := heval.2; rw [hty, ha, decide_eq_true_eq] at this; exact this
        refine ⟨(g i).1 0, ?_, hzL⟩
        simp only [List.mem_map, List.mem_filter, List.mem_ofFn, Bool.and_eq_true,
          Bool.not_eq_true', beq_iff_eq]
        exact ⟨g i, ⟨⟨i, rfl⟩, hnf, hty⟩, rfl⟩
  -- Part 1: Zero-sided error on ALL coin strings
  refine ⟨fun s b hb => ?_, ?_⟩
  · have hr_eq : rNew.eval n = (E + m * rn) + (2 * sn + 1) := by rw [hrNew_eq, htn_eq]
    let s' : BitString ((E + m * rn) + (2 * sn + 1)) := fun i => s (Fin.cast hr_eq.symm i)
    let ew : BitString E := fun i => s' (Fin.castAdd (2 * sn + 1) (Fin.castAdd (m * rn) i))
    let samp : BitString (m * rn) := fun j => s' (Fin.castAdd (2 * sn + 1) (Fin.natAdd E j))
    let u : BitString (2 * sn + 1) := fun k => s' (Fin.natAdd (E + m * rn) k)
    have hsapp : Fin.append (Fin.append ew samp) u = s' := funext fun i =>
      Fin.addCases (fun a => Fin.addCases
        (fun _ => by simp [Fin.append_left, ew])
        (fun _ => by simp [Fin.append_left, Fin.append_right, samp]) a)
        (fun _ => by simp [Fin.append_right, u]) i
    have hs_eq : List.ofFn s = List.ofFn (Fin.append (Fin.append ew samp) u) := by
      rw [hsapp]; exact List.ext_getElem (by simp only [List.length_ofFn]; exact hr_eq)
        fun _ _ _ => by simp only [List.getElem_ofFn, s', Fin.cast_mk]
    rw [hs_eq, hMNew_split ew samp u] at hb
    dsimp only [postPlan] at hb
    cases hht : hitOpt (x, List.ofFn ew) with
    | some b' =>
      rw [hht, evalQueryPlan_const, Option.some.injEq] at hb
      subst hb
      exact hhitOpt_sound x (List.ofFn ew) b' (by simp only [List.length_ofFn]; rfl) hht
    | none =>
      rw [hht] at hb
      let g : Fin m → QueryPlan 1 (Option Bool) := fun i =>
        M₁ (x, List.ofFn (BitString.block samp i))
      cases hfind : (List.ofFn g).find? (fun pl => isFullPlanOpt pl) with
      | some pl =>
        rw [hfind] at hb
        have hmem : pl ∈ List.ofFn g := List.mem_of_find?_eq_some hfind
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
        rw [evalQueryPlan_eq L_ora] at hb
        change (g i).2 (fun _ => decide ((false :: (g i).1 0) ∈ L_ora)) = some b at hb
        simp only [L_ora, mem_taggedUnionNP_false] at hb
        have heval : evalQueryPlan L' (M (x, List.ofFn (BitString.block samp i))) = some b := by
          rw [← evalQueryPlan_elimConstPlanOpt L', evalQueryPlan_eq L'']
          have hfn : (fun j : Fin 1 => decide ((g i).1 j ∈ L'')) =
              fun _ => decide ((g i).1 0 ∈ L'') :=
            funext fun j => congrArg (fun l => decide ((g i).1 l ∈ L'')) (Subsingleton.elim j 0)
          rw [hfn]; exact hb
        exact (hdec x).1 (BitString.block samp i) b heval
      | none =>
        rw [hfind, evalQueryPlan_eq L_ora] at hb
        let res := selectP3Ordered q (cntOf (List.ofFn g) (false, false))
          (cntOf (List.ofFn g) (false, true)) (cntOf (List.ofFn g) (true, false))
          (cntOf (List.ofFn g) (true, true))
        let j := if res.2 then sampleMod 3 (by decide) (List.ofFn u)
          else sampleMod 3 (by decide) ((List.ofFn u).take (2 * sn))
        let Q : Fin q → Bool × Bool := fun i => pickQ3 q res.1 j i
        change (match (List.finRange q).find?
            (fun i => decide (queryForAB (List.ofFn g) (Q i) ∈ L_ora) == (Q i).1) with
          | some i => some (Q i).2
          | none => none) = some b at hb
        cases hf : (List.finRange q).find?
            (fun i => decide (queryForAB (List.ofFn g) (Q i) ∈ L_ora) == (Q i).1) with
        | none => simp [hf] at hb
        | some idx =>
          rw [hf, Option.some.injEq] at hb
          have hpred := List.find?_some hf
          simp only [beq_iff_eq] at hpred
          obtain ⟨i, _, _, heval⟩ := (hqueryAB_iff samp (Q idx)).mp hpred
          rw [hb] at heval
          exact (hdec x).1 (BitString.block samp i) b heval
  -- Part 2: Exact completeness (`isSome` rate `≥ q / 3`)
  · let score : BitString rn → ℝ := fun s =>
      if (evalQueryPlan L' (M (x, List.ofFn s))).isSome then 1 else 0
    have hscore_range : ∀ s₁ s₂ : BitString rn, |score s₁ - score s₂| ≤ 1 := by
      intro s₁ s₂; dsimp only [score]; split_ifs <;> norm_num
    have hscore_sum : (∑ s : BitString rn, score s) =
        (acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x rn : ℝ) := by
      simp only [score, Finset.sum_boole, acceptCount]
    let δ : ℝ := (1 / 2) * ((n : ℝ) ^ c)⁻¹
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have htrue_ge : 1 / 4 + 2 * δ ≤ (∑ s : BitString rn, score s) / (2 : ℝ) ^ rn := by
      rw [hscore_sum]
      have hd := (hdec x).2
      have hnotlt : ¬ n < N₀ := by omega
      simp only [n, hnotlt, ↓reduceIte] at hd
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ rn)]
      have hlhs : 1 / 4 + 2 * δ = 1 / 4 + ((n : ℝ) ^ c)⁻¹ := by dsimp only [δ]; ring
      rw [hlhs]; exact hd
    let badSample : BitString (m * rn) → Prop := fun samp =>
      δ ≤ |(∑ i : Fin m, score (BitString.block samp i)) / (m : ℝ) -
        (∑ s : BitString rn, score s) / (2 : ℝ) ^ rn|
    have hbad_le : ((Finset.univ.filter badSample).card : ℝ) ≤
        (2 : ℝ) ^ (m * rn) * ((2 : ℝ) ^ (2 * E + 14))⁻¹ := by
      have hhoeff := card_filter_block_abs_sub_ge m rn hm_pos score (C := 1) (δ := δ)
        zero_lt_one hδ_pos.le hscore_range
      have hexp_arg : -((2 * E + 15 : ℕ) : ℝ) ≥ -2 * (m : ℝ) * δ ^ 2 / 1 ^ 2 := by
        have hmR : (m : ℝ) = 64 * ((n : ℝ) ^ c) ^ 2 * (2 * (E : ℝ) + 15) := by
          have : (m : ℝ) = ((64 * n ^ (2 * c) * (2 * E + 15) : ℕ) : ℝ) := by exact_mod_cast hm_eq
          push_cast at this
          rwa [show (n : ℝ) ^ (2 * c) = ((n : ℝ) ^ c) ^ 2 by rw [mul_comm, pow_mul]] at this
        have hnc_ne : ((n : ℝ) ^ c) ^ 2 ≠ 0 := by positivity
        have hcalc : -2 * (m : ℝ) * δ ^ 2 / 1 ^ 2 = -(32 * (2 * (E : ℝ) + 15)) := by
          rw [hmR]; dsimp only [δ]; field_simp; ring
        rw [hcalc, ge_iff_le, neg_le_neg_iff]
        push_cast
        have : (0 : ℝ) ≤ (E : ℝ) := by positivity
        linarith
      have h1 := Real.exp_le_exp.mpr hexp_arg
      have h2 := exp_neg_le_two_pow_inv (2 * E + 15)
      have h2e : 2 * Real.exp (-2 * (m : ℝ) * δ ^ 2 / 1 ^ 2) ≤ ((2 : ℝ) ^ (2 * E + 14))⁻¹ := by
        have hpow : ((2 : ℝ) ^ (2 * E + 15))⁻¹ = (1 / 2) * ((2 : ℝ) ^ (2 * E + 14))⁻¹ := by
          rw [show 2 * E + 15 = (2 * E + 14) + 1 by omega, pow_succ']; ring
        linarith
      exact hhoeff.trans (mul_le_mul_of_nonneg_left h2e (by positivity))
    let Sgood := Finset.univ.filter fun samp : BitString (m * rn) => ¬ badSample samp
    have hSgood_ge : (2 : ℝ) ^ (m * rn) * (1 - ((2 : ℝ) ^ (2 * E + 14))⁻¹) ≤ (Sgood.card : ℝ) := by
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BitString (m * rn)))) badSample
      have hcomplR : ((Finset.univ.filter badSample).card : ℝ) + (Sgood.card : ℝ) =
          (2 : ℝ) ^ (m * rn) := by
        have htot : (Finset.univ : Finset (BitString (m * rn))).card = 2 ^ (m * rn) := by
          simp [Fintype.card_bool, Fintype.card_fin]
        rw [htot] at hcompl; exact_mod_cast hcompl
      linarith
    -- Inner bound for any `ew` with `hitOpt = none` and any good `samp`
    have hgood_inner : ∀ (ew : BitString E) (samp : BitString (m * rn)),
        hitOpt (x, List.ofFn ew) = none → ¬ badSample samp →
        let uCnt := (Finset.univ.filter fun u : BitString (2 * sn + 1) =>
          (evalQueryPlan L_ora
            (MNew (x, List.ofFn (Fin.append (Fin.append ew samp) u)))).isSome = true).card
        (q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 4 ≤ 3 * (uCnt : ℝ) ∧
        ((∀ ew' : BitString E, hitOpt (x, List.ofFn ew') = none) →
          (q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) + 1 ≤ 3 * (uCnt : ℝ)) := by
      intro ew samp hhtN hy_good uCnt
      have hy_lt : |(∑ i : Fin m, score (BitString.block samp i)) / (m : ℝ) -
          (∑ s : BitString rn, score s) / (2 : ℝ) ^ rn| < δ := not_le.mp hy_good
      have hemp_gt : 1 / 4 < (∑ i : Fin m, score (BitString.block samp i)) / (m : ℝ) := by
        linarith [(abs_lt.mp hy_lt).1]
      have hsum_eq : (∑ i : Fin m, score (BitString.block samp i)) =
          ((Finset.univ.filter fun i : Fin m =>
            (evalQueryPlan L' (M (x, List.ofFn (BitString.block samp i)))).isSome = true).card :
              ℝ) := by
        simp only [score, Finset.sum_boole]
      have hH_gt : m < 4 * (Finset.univ.filter fun i : Fin m =>
          (evalQueryPlan L' (M (x, List.ofFn (BitString.block samp i)))).isSome = true).card := by
        rw [hsum_eq, lt_div_iff₀ (Nat.cast_pos.mpr hm_pos)] at hemp_gt
        have : (m : ℝ) < ((4 * (Finset.univ.filter fun i : Fin m =>
            (evalQueryPlan L' (M (x, List.ofFn (BitString.block samp i)))).isSome = true).card :
              ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      let g : Fin m → QueryPlan 1 (Option Bool) := fun i =>
        M₁ (x, List.ofFn (BitString.block samp i))
      cases hfind : (List.ofFn g).find? (fun pl => isFullPlanOpt pl) with
      | some pl =>
        have hfull := List.find?_some hfind
        have hall_some : ∀ u : BitString (2 * sn + 1),
            (evalQueryPlan L_ora
              (MNew (x, List.ofFn (Fin.append (Fin.append ew samp) u)))).isSome = true := by
          intro u
          rw [hMNew_split ew samp u]
          dsimp only [postPlan]
          rw [hhtN, hfind, evalQueryPlan_eq L_ora]
          change (pl.2 (fun _ => decide ((false :: pl.1 0) ∈ L_ora))).isSome = true
          rw [isFullPlanOpt_eq_true_iff] at hfull
          cases decide ((false :: pl.1 0) ∈ L_ora)
          · exact hfull.1
          · exact hfull.2
        have hcard : uCnt = 2 ^ (2 * sn + 1) := by
          dsimp only [uCnt]
          rw [Finset.filter_true_of_mem fun u _ => hall_some u, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
        rw [hcard]; push_cast
        have hqR : (q : ℝ) ≤ 2 := Nat.cast_le.mpr hq2
        have h2pos : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * sn + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        exact ⟨by nlinarith, fun _ => by nlinarith⟩
      | none =>
        have hnone_full : ∀ i : Fin m, isFullPlanOpt (g i) = false := by
          intro i
          exact Bool.eq_false_iff.mpr
            (List.find?_eq_none.mp hfind (g i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
        let nAB (ab : Bool × Bool) : ℕ := cntOf (List.ofFn g) ab
        have hnAB_eq : ∀ ab : Bool × Bool, nAB ab =
            (Finset.univ.filter fun i : Fin m => typeOfPlanOpt (g i) = ab).card := by
          intro ab
          simp only [nAB, cntOf, ← List.countP_eq_length_filter, List.countP_ofFn]
          congr 1; ext i; simp [hnone_full i]
        have hsum_n : nAB (false, false) + nAB (false, true) +
            nAB (true, false) + nAB (true, true) = m := by
          rw [hnAB_eq, hnAB_eq, hnAB_eq, hnAB_eq]
          have h1 := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin m))) (fun i => (typeOfPlanOpt (g i)).1 = false)
          have hL := Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter fun i : Fin m => (typeOfPlanOpt (g i)).1 = false)
            (fun i => (typeOfPlanOpt (g i)).2 = false)
          have hR := Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter fun i : Fin m => ¬ (typeOfPlanOpt (g i)).1 = false)
            (fun i => (typeOfPlanOpt (g i)).2 = false)
          simp only [Finset.filter_filter, Finset.card_univ, Fintype.card_fin] at h1 hL hR
          have heq00 : (Finset.univ.filter fun i : Fin m => typeOfPlanOpt (g i) = (false, false)) =
              Finset.univ.filter fun i : Fin m =>
                (typeOfPlanOpt (g i)).1 = false ∧ (typeOfPlanOpt (g i)).2 = false := by
            ext i; simp [Prod.ext_iff]
          have heq01 : (Finset.univ.filter fun i : Fin m => typeOfPlanOpt (g i) = (false, true)) =
              Finset.univ.filter fun i : Fin m =>
                (typeOfPlanOpt (g i)).1 = false ∧ ¬ (typeOfPlanOpt (g i)).2 = false := by
            ext i; simp [Prod.ext_iff]
          have heq10 : (Finset.univ.filter fun i : Fin m => typeOfPlanOpt (g i) = (true, false)) =
              Finset.univ.filter fun i : Fin m =>
                ¬ (typeOfPlanOpt (g i)).1 = false ∧ (typeOfPlanOpt (g i)).2 = false := by
            ext i; simp [Prod.ext_iff]
          have heq11 : (Finset.univ.filter fun i : Fin m => typeOfPlanOpt (g i) = (true, true)) =
              Finset.univ.filter fun i : Fin m =>
                ¬ (typeOfPlanOpt (g i)).1 = false ∧ ¬ (typeOfPlanOpt (g i)).2 = false := by
            ext i; simp [Prod.ext_iff]
          rw [heq00, heq01, heq10, heq11]; omega
        let b : Bool := decide (x ∈ L)
        let H0 := (Finset.univ.filter fun i : Fin m =>
          typeOfPlanOpt (g i) = (false, b) ∧
          evalQueryPlan L' (M (x, List.ofFn (BitString.block samp i))) = some b).card
        let H1 := (Finset.univ.filter fun i : Fin m =>
          typeOfPlanOpt (g i) = (true, b) ∧
          evalQueryPlan L' (M (x, List.ofFn (BitString.block samp i))) = some b).card
        have hH0_le : H0 ≤ if b then nAB (false, true) else nAB (false, false) := by
          cases hb : b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, hnAB_eq, H0] <;>
            exact Finset.card_le_card fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
        have hH1_le : H1 ≤ if b then nAB (true, true) else nAB (true, false) := by
          cases hb : b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, hnAB_eq, H1] <;>
            exact Finset.card_le_card fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
        have hH_eq : (Finset.univ.filter fun i : Fin m =>
            (evalQueryPlan L' (M (x, List.ofFn (BitString.block samp i)))).isSome = true).card =
            H0 + H1 := by
          have hsub : (Finset.univ.filter fun i : Fin m =>
              (evalQueryPlan L' (M (x, List.ofFn (BitString.block samp i)))).isSome = true) =
              (Finset.univ.filter fun i : Fin m =>
                typeOfPlanOpt (g i) = (false, b) ∧
                evalQueryPlan L' (M (x, List.ofFn (BitString.block samp i))) = some b) ∪
              (Finset.univ.filter fun i : Fin m =>
                typeOfPlanOpt (g i) = (true, b) ∧
                evalQueryPlan L' (M (x, List.ofFn (BitString.block samp i))) = some b) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Option.isSome_iff_exists]
            constructor
            · rintro ⟨b', hb'⟩
              have hb'_eq : b' = b :=
                Bool.eq_iff_iff.mpr (((hdec x).1 (BitString.block samp i) b' hb').trans
                  decide_eq_true_iff.symm)
              subst hb'_eq
              have hty2 : (typeOfPlanOpt (g i)).2 = b := by
                have := hb'
                rw [← evalQueryPlan_elimConstPlanOpt L',
                  evalQueryPlan_nonFull_eq_some_iff L'' (g i) (elimConstPlanOpt_nonconst _)
                    (hnone_full i)] at this
                exact this.1
              cases hty1 : (typeOfPlanOpt (g i)).1
              · left; exact ⟨Prod.ext hty1 hty2, hb'⟩
              · right; exact ⟨Prod.ext hty1 hty2, hb'⟩
            · rintro (⟨_, hb'⟩ | ⟨_, hb'⟩) <;> exact ⟨b, hb'⟩
          rw [hsub, Finset.card_union_of_disjoint]
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have := hi₁.1.symm.trans hi₂.1
          simp at this
        have hgt' : nAB (false, false) + nAB (false, true) + nAB (true, false) + nAB (true, true) <
            (3 + 1) * (H0 + H1) := by rw [hsum_n, ← hH_eq]; exact hH_gt
        obtain ⟨abStar, habStar_mem3, habStar_pos⟩ :=
          selectP_hit (by decide : 1 ≤ 3) (by decide : 3 ≤ 3) _ _ _ _ H0 H1 b hH0_le hH1_le hgt'
        let res := selectP3Ordered q (nAB (false, false)) (nAB (false, true))
          (nAB (true, false)) (nAB (true, true))
        have habStar_mem : abStar ∈ res.1 :=
          (mem_selectP3Ordered_iff hq _ _ _ _ abStar).mpr habStar_mem3
        have hPlen : res.1.length = 3 := selectP3Ordered_length hq _ _ _ _
        obtain ⟨idxNat, hidxLt, hidx_eq⟩ := List.mem_iff_getElem.mp habStar_mem
        let idx : Fin 3 := ⟨idxNat, hPlen ▸ hidxLt⟩
        have habStar_yes : decide (queryForAB (List.ofFn g) abStar ∈ L_ora) = abStar.1 := by
          refine (hqueryAB_iff samp abStar).mpr ?_
          rcases habStar_pos with ⟨rfl, hpos⟩ | ⟨rfl, hpos⟩
          · obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨i, hnone_full i, hi.1, hi.2⟩
          · obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨i, hnone_full i, hi.1, hi.2⟩
        have hhit_card := three_mul_card_pickQ3_hit hq sn (nAB (false, false)) (nAB (false, true))
          (nAB (true, false)) (nAB (true, true)) idx
        let jOf (u : BitString (2 * sn + 1)) : Fin 3 :=
          if res.2 then sampleMod 3 (by decide) (List.ofFn u)
          else sampleMod 3 (by decide) ((List.ofFn u).take (2 * sn))
        have hsub_u : (Finset.univ.filter fun u : BitString (2 * sn + 1) =>
            ∃ i : Fin q,
              (if q == 1 then (jOf u).val else ((jOf u).val + i.val + 1) % 3) = idx.val).card ≤
            uCnt := by
          refine Finset.card_le_card fun u hu => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          obtain ⟨i₀, hi₀⟩ := hu
          rw [hMNew_split ew samp u]
          dsimp only [postPlan]
          rw [hhtN, hfind, evalQueryPlan_eq L_ora]
          let Q : Fin q → Bool × Bool := fun i => pickQ3 q res.1 (jOf u) i
          have hQi₀ : Q i₀ = abStar := by
            dsimp only [Q, pickQ3]
            have hidx_get : res.1.getD idx.val (false, false) = abStar := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt, Option.getD_some,
                hidx_eq]
            split_ifs at hi₀ ⊢
            · rwa [hi₀]
            · rwa [hi₀]
          change (match (List.finRange q).find?
              (fun i => decide (queryForAB (List.ofFn g) (Q i) ∈ L_ora) == (Q i).1) with
            | some i => some (Q i).2
            | none => none).isSome = true
          cases hqf : (List.finRange q).find?
              (fun i => decide (queryForAB (List.ofFn g) (Q i) ∈ L_ora) == (Q i).1) with
          | some i => rfl
          | none =>
            have hno := List.find?_eq_none.mp hqf i₀ (List.mem_finRange i₀)
            simp only [hQi₀, habStar_yes, beq_self_eq_true, not_true_eq_false] at hno
        have hsub_uR : ((Finset.univ.filter fun u : BitString (2 * sn + 1) =>
            ∃ i : Fin q,
              (if q == 1 then (jOf u).val else ((jOf u).val + i.val + 1) % 3) = idx.val).card :
              ℝ) ≤ (uCnt : ℝ) := Nat.cast_le.mpr hsub_u
        refine ⟨by linarith [hhit_card.1], fun hall_none => ?_⟩
        -- When `∀ ew', hitOpt (x, ew') = none`, `H1 = 0`, so `abStar.1 = false`!
        have hH1_zero : H1 = 0 := by
          by_contra hne
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have heval := hi.2
          rw [← evalQueryPlan_elimConstPlanOpt L',
            evalQueryPlan_nonFull_eq_some_iff L'' (g i) (elimConstPlanOpt_nonconst _)
              (hnone_full i)] at heval
          have hzL : (g i).1 0 ∈ L'' := by
            have := heval.2; rw [hi.1] at this; exact of_decide_eq_true this
          have hpl1 : (g i).2 (fun _ => true) = some b := by
            have hchar := (isFullPlanOpt_eq_false_iff (g i) (elimConstPlanOpt_nonconst _)
              (hnone_full i)).1
            simpa [hi.1] using hchar
          obtain ⟨ew', hew'⟩ := hexistsHit_of_true_seed x (BitString.block samp i) b hpl1 hzL
          have := hall_none ew'
          simp [this] at hew'
        have hab_false : (res.1.getD idx.val (false, false)).1 = false := by
          have hget : res.1.getD idx.val (false, false) = abStar := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt, Option.getD_some,
              hidx_eq]
          rw [hget]
          rcases habStar_pos with ⟨rfl, _⟩ | ⟨_, hpos⟩
          · rfl
          · omega
        linarith [hhit_card.2 hab_false]
    -- Aggregate total `acceptCount` over `(ew, samp, u)`
    let uGood (ew : BitString E) (samp : BitString (m * rn)) : ℕ :=
      (Finset.univ.filter fun u : BitString (2 * sn + 1) =>
        (evalQueryPlan L_ora
          (MNew (x, List.ofFn (Fin.append (Fin.append ew samp) u)))).isSome = true).card
    have hacc_sum : acceptCount (fun p => (evalQueryPlan L_ora (MNew p)).isSome) x (rNew.eval n) =
        ∑ ew : BitString E, ∑ samp : BitString (m * rn), uGood ew samp := by
      have hr_eq : rNew.eval n = (E + m * rn) + (2 * sn + 1) := by rw [hrNew_eq, htn_eq]
      rw [acceptCount, card_filter_bitString_cast hr_eq
        (fun bs => (evalQueryPlan L_ora (MNew (x, bs))).isSome = true)]
      have h1 := card_filter_bitString_add (E + m * rn) (2 * sn + 1)
        (fun a u => (evalQueryPlan L_ora (MNew (x, List.ofFn (Fin.append a u)))).isSome = true)
      have h1_eq : (Finset.univ.filter fun s : BitString ((E + m * rn) + (2 * sn + 1)) =>
          (evalQueryPlan L_ora (MNew (x, List.ofFn s))).isSome = true).card =
          ∑ a : BitString (E + m * rn), (Finset.univ.filter fun u : BitString (2 * sn + 1) =>
            (evalQueryPlan L_ora (MNew (x, List.ofFn (Fin.append a u)))).isSome = true).card := by
        refine Eq.trans ?_ h1
        congr 1; ext s
        have hsf : Fin.append (fun i => s (Fin.castAdd (2 * sn + 1) i))
            (fun j => s (Fin.natAdd (E + m * rn) j)) = s := funext fun i =>
          Fin.addCases (fun _ => by simp [Fin.append_left])
            (fun _ => by simp [Fin.append_right]) i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsf]
      rw [h1_eq]
      let eSplit : BitString (E + m * rn) ≃ BitString E × BitString (m * rn) :=
        { toFun := fun a => (fun i => a (Fin.castAdd (m * rn) i), fun j => a (Fin.natAdd E j))
          invFun := fun p => Fin.append p.1 p.2
          left_inv := fun a => funext fun i => Fin.addCases
            (fun _ => by simp [Fin.append_left]) (fun _ => by simp [Fin.append_right]) i
          right_inv := fun ⟨ew, samp⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right] }
      rw [Fintype.sum_equiv eSplit _ (fun p => uGood p.1 p.2)
        (fun a => by
          have : Fin.append (eSplit a).1 (eSplit a).2 = a := eSplit.left_inv a
          simp only [uGood, this]), Fintype.sum_prod_type]
    change ((q : ℝ) / 3) * (2 : ℝ) ^ (rNew.eval n) ≤
      (acceptCount (fun p => (evalQueryPlan L_ora (MNew p)).isSome) x (rNew.eval n) : ℝ)
    rw [hacc_sum, hrNew_eq, htn_eq]
    have hpow_tot : (2 : ℝ) ^ (E + m * rn + (2 * sn + 1)) =
        (2 : ℝ) ^ E * (2 : ℝ) ^ (m * rn) * (2 : ℝ) ^ (2 * sn + 1) := by rw [pow_add, pow_add]
    rw [hpow_tot]
    -- Multiply by 3 and split on whether `∃ ew, (hitOpt (x, ew)).isSome`
    suffices h3goal : (q : ℝ) * ((2 : ℝ) ^ E * (2 : ℝ) ^ (m * rn) * (2 : ℝ) ^ (2 * sn + 1)) ≤
        3 * ((∑ ew : BitString E, ∑ samp : BitString (m * rn), uGood ew samp : ℕ) : ℝ) by
      linarith
    have h2sn_eq : (2 : ℝ) ^ (2 * sn + 1) = 512 * (2 : ℝ) ^ (2 * E) := by
      have : 2 * sn + 1 = 2 * E + 9 := by omega
      rw [this, pow_add]; norm_num; ring
    have h2E14 : (2 : ℝ) ^ (2 * E + 14) = 16384 * (2 : ℝ) ^ (2 * E) := by
      rw [pow_add]; norm_num; ring
    have h2E_pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
    have h22E_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * E) := by positivity
    have h1le2E : (1 : ℝ) ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have h2E_le_22E : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (2 * E) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : E ≤ 2 * E)
    have hqR_le : (q : ℝ) ≤ 2 := Nat.cast_le.mpr hq2
    have hqR_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    by_cases hex : ∃ ew : BitString E, (hitOpt (x, List.ofFn ew)).isSome = true
    · -- Subcase A: witness-guessing succeeds on `Hset` (`1 ≤ |Hset| ≤ 2^E`)
      let Hset := Finset.univ.filter fun ew : BitString E =>
        (hitOpt (x, List.ofFn ew)).isSome = true
      obtain ⟨ew0, hew0⟩ := hex
      have hH_pos : 1 ≤ Hset.card := Finset.card_pos.mpr ⟨ew0, by simp [Hset, hew0]⟩
      have hH_le : Hset.card ≤ 2 ^ E := by
        simpa [Fintype.card_bool, Fintype.card_fin] using Finset.card_filter_le
          (Finset.univ : Finset (BitString E)) (fun ew => (hitOpt (x, List.ofFn ew)).isSome = true)
      have hterm_hit : ∀ ew ∈ Hset,
          3 * ((∑ samp : BitString (m * rn), uGood ew samp : ℕ) : ℝ) =
            3 * ((2 : ℝ) ^ (m * rn) * (2 : ℝ) ^ (2 * sn + 1)) := by
        intro ew hew
        obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hew).2
        have hall : ∀ samp : BitString (m * rn), uGood ew samp = 2 ^ (2 * sn + 1) := by
          intro samp
          dsimp only [uGood]
          have : (Finset.univ.filter fun u : BitString (2 * sn + 1) =>
              (evalQueryPlan L_ora
                (MNew (x, List.ofFn (Fin.append (Fin.append ew samp) u)))).isSome = true) =
              Finset.univ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rw [hMNew_split ew samp u]; simp [postPlan, hb', evalQueryPlan_const]
          rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        simp [hall, Fintype.card_bool, Fintype.card_fin]
      have hterm_miss : ∀ ew : BitString E, ew ∉ Hset →
          (Sgood.card : ℝ) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 4) ≤
            3 * ((∑ samp : BitString (m * rn), uGood ew samp : ℕ) : ℝ) := by
        intro ew hew
        have hhtN : hitOpt (x, List.ofFn ew) = none := by
          have : ¬ (hitOpt (x, List.ofFn ew)).isSome = true := by simpa [Hset] using hew
          cases h : hitOpt (x, List.ofFn ew)
          · rfl
          · simp [h] at this
        rw [Nat.cast_sum, Finset.mul_sum]
        calc (Sgood.card : ℝ) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 4)
            = ∑ _ ∈ Sgood, ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ samp ∈ Sgood, (3 * (uGood ew samp : ℝ)) :=
              Finset.sum_le_sum fun samp hsamp =>
                (hgood_inner ew samp hhtN (Finset.mem_filter.mp hsamp).2).1
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ =>
              mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      have hsplit_sum : 3 * ((∑ ew : BitString E, ∑ samp : BitString (m * rn),
            uGood ew samp : ℕ) : ℝ) =
          (∑ ew ∈ Hset, 3 * ((∑ samp : BitString (m * rn), uGood ew samp : ℕ) : ℝ)) +
          (∑ ew ∈ Finset.univ.filter (fun ew : BitString E => ew ∉ Hset),
            3 * ((∑ samp : BitString (m * rn), uGood ew samp : ℕ) : ℝ)) := by
        rw [Nat.cast_sum, Finset.mul_sum,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ew => ew ∈ Hset)]
        congr 1; congr 1; ext ew; simp
      rw [hsplit_sum]
      have hpart1 : ∑ ew ∈ Hset, 3 * ((∑ samp : BitString (m * rn), uGood ew samp : ℕ) : ℝ) =
          (Hset.card : ℝ) * (3 * ((2 : ℝ) ^ (m * rn) * (2 : ℝ) ^ (2 * sn + 1))) := by
        rw [Finset.sum_congr rfl fun ew hew => hterm_hit ew hew, Finset.sum_const, nsmul_eq_mul]
      have hcard_c : ((Finset.univ.filter fun ew : BitString E => ew ∉ Hset).card : ℝ) =
          (2 : ℝ) ^ E - (Hset.card : ℝ) := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (BitString E))) (fun ew => ew ∈ Hset)
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at h
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
        have hR : (Hset.card : ℝ) +
            ((Finset.univ.filter fun ew : BitString E => ew ∉ Hset).card : ℝ) =
            (2 : ℝ) ^ E := by exact_mod_cast h
        linarith
      have hpart2 : ((2 : ℝ) ^ E - (Hset.card : ℝ)) *
            ((Sgood.card : ℝ) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 4)) ≤
          ∑ ew ∈ Finset.univ.filter (fun ew : BitString E => ew ∉ Hset),
            3 * ((∑ samp : BitString (m * rn), uGood ew samp : ℕ) : ℝ) := by
        calc ((2 : ℝ) ^ E - (Hset.card : ℝ)) *
              ((Sgood.card : ℝ) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 4))
            = ∑ _ ∈ Finset.univ.filter (fun ew : BitString E => ew ∉ Hset),
                ((Sgood.card : ℝ) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_c]
          _ ≤ _ := Finset.sum_le_sum fun ew hew => hterm_miss ew (Finset.mem_filter.mp hew).2
      rw [hpart1]
      have hfac_nn : (0 : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 4 := by
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * E) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        rw [h2sn_eq]; nlinarith
      have hdiff_nn : (0 : ℝ) ≤ (2 : ℝ) ^ E - (Hset.card : ℝ) := by
        have : (Hset.card : ℝ) ≤ (2 : ℝ) ^ E := by exact_mod_cast hH_le
        linarith
      have hstepS : (2 : ℝ) ^ (m * rn) * (1 - ((2 : ℝ) ^ (2 * E + 14))⁻¹) *
            ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 4) ≤
          (Sgood.card : ℝ) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 4) :=
        mul_le_mul_of_nonneg_right hSgood_ge hfac_nn
      have hcomb := add_le_add
        (le_refl ((Hset.card : ℝ) * (3 * ((2 : ℝ) ^ (m * rn) * (2 : ℝ) ^ (2 * sn + 1)))))
        ((mul_le_mul_of_nonneg_left hstepS hdiff_nn).trans hpart2)
      refine le_trans ?_ hcomb
      have hcore : (q : ℝ) * ((2 : ℝ) ^ E * (2 : ℝ) ^ (2 * sn + 1)) ≤
          (Hset.card : ℝ) * (3 * (2 : ℝ) ^ (2 * sn + 1)) +
          ((2 : ℝ) ^ E - (Hset.card : ℝ)) *
            ((1 - ((2 : ℝ) ^ (2 * E + 14))⁻¹) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 4)) := by
        have hH1 : (1 : ℝ) ≤ (Hset.card : ℝ) := by exact_mod_cast hH_pos
        have hdrop_bound : (q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 5 ≤
            (1 - ((2 : ℝ) ^ (2 * E + 14))⁻¹) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) - 4) := by
          rw [h2sn_eq, h2E14]
          have hinv : (16384 * (2 : ℝ) ^ (2 * E))⁻¹ * (512 * (2 : ℝ) ^ (2 * E)) = 1 / 32 := by
            field_simp; norm_num
          have hnn : (0 : ℝ) ≤ (16384 * (2 : ℝ) ^ (2 * E))⁻¹ := by positivity
          nlinarith only [hinv, hqR_le, hqR_nn, hnn]
        have h1 := mul_le_mul_of_nonneg_left hdrop_bound hdiff_nn
        have h3q : (1 : ℝ) ≤ 3 - (q : ℝ) := by linarith
        have hH_mul : (2 : ℝ) ^ (2 * sn + 1) ≤
            (3 - (q : ℝ)) * (Hset.card : ℝ) * (2 : ℝ) ^ (2 * sn + 1) := by
          have h13 : (1 : ℝ) ≤ (3 - (q : ℝ)) * (Hset.card : ℝ) := by nlinarith only [h3q, hH1]
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * sn + 1) := by positivity
          nlinarith only [h13, hpos]
        have h5le : 5 * ((2 : ℝ) ^ E - (Hset.card : ℝ)) ≤ (2 : ℝ) ^ (2 * sn + 1) := by
          rw [h2sn_eq]; nlinarith only [h2E_le_22E, hH1, h2E_pos]
        nlinarith only [h1, hH_mul, h5le]
      have hmul := mul_le_mul_of_nonneg_left hcore (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m * rn))
      linarith only [hmul]
    · -- Subcase B: `∀ ew, hitOpt (x, ew) = none` ⇒ winning slot has `a = false` ⇒ `+1` surplus!
      have hall_none : ∀ ew : BitString E, hitOpt (x, List.ofFn ew) = none := by
        intro ew
        have hnot : ¬ (hitOpt (x, List.ofFn ew)).isSome = true := fun h => hex ⟨ew, h⟩
        cases h : hitOpt (x, List.ofFn ew)
        · rfl
        · simp [h] at hnot
      have hsum_ge : (2 : ℝ) ^ E * ((Sgood.card : ℝ) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) + 1)) ≤
          3 * ((∑ ew : BitString E, ∑ samp : BitString (m * rn), uGood ew samp : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        calc (2 : ℝ) ^ E * ((Sgood.card : ℝ) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) + 1))
            = ∑ _ : BitString E, ((Sgood.card : ℝ) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) + 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
          _ ≤ ∑ ew : BitString E,
                3 * ((∑ samp : BitString (m * rn), uGood ew samp : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun ew _ => ?_
              rw [Nat.cast_sum, Finset.mul_sum]
              calc (Sgood.card : ℝ) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) + 1)
                  = ∑ _ ∈ Sgood, ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) + 1) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ samp ∈ Sgood, (3 * (uGood ew samp : ℝ)) :=
                    Finset.sum_le_sum fun samp hsamp =>
                      (hgood_inner ew samp (hall_none ew) (Finset.mem_filter.mp hsamp).2).2
                        hall_none
                _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ =>
                    mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      have hstepS : (2 : ℝ) ^ E * ((2 : ℝ) ^ (m * rn) * (1 - ((2 : ℝ) ^ (2 * E + 14))⁻¹) *
            ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) + 1)) ≤
          (2 : ℝ) ^ E * ((Sgood.card : ℝ) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hSgood_ge (by positivity)) (by positivity)
      refine le_trans ?_ (hstepS.trans hsum_ge)
      have hcore : (q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) ≤
          (1 - ((2 : ℝ) ^ (2 * E + 14))⁻¹) * ((q : ℝ) * (2 : ℝ) ^ (2 * sn + 1) + 1) := by
        rw [h2sn_eq, h2E14]
        have hinv1 : (16384 * (2 : ℝ) ^ (2 * E))⁻¹ * (512 * (2 : ℝ) ^ (2 * E)) = 1 / 32 := by
          field_simp; norm_num
        have hinv2 : (16384 * (2 : ℝ) ^ (2 * E))⁻¹ ≤ 1 / 16384 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * E) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          rw [inv_le_comm₀ (by positivity) (by positivity)]
          linarith only [this]
        nlinarith only [hinv1, hinv2, hqR_le, hqR_nn]
      have hmul := mul_le_mul_of_nonneg_left hcore
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ E * (2 : ℝ) ^ (m * rn))
      linarith only [hmul]

/-- **Theorem 2(ii) "moreover" (unrelativized)**: For `q ∈ {1, 2}`,
`ZPP_{>1/4}^{NP[1]} ⊆ ZPP_{q/3}^{NP||[q]}`. -/
theorem theorem2_ii_moreover {q : ℕ} (hq : q = 1 ∨ q = 2) :
    ZPPNPAbove 1 (1 / 4) ⊆ ZPPNP q (fun _ => (q : ℝ) / 3) :=
  theorem2_ii_moreover_relativized ∅ hq

end

end Papers.lipics_icalp_2019_96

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
import Mathlib.Data.Nat.Totient
import Papers.lipics_icalp_2019_96.OracleLifting
import Papers.lipics_icalp_2019_96.PrefixWeightOracle
import Papers.lipics_icalp_2019_96.SeparationTools
import Papers.lipics_icalp_2019_96.TwoSidedSepOddHelpers

/-!
# Relativized Two-Sided Error Separation for Odd `q` (Theorem 1(iv))

This module lifts the two-ladder decision-tree lower bound (`TwoSidedSepOddDT`) via `OracleLifting`
and an exact-binary-coin `BPP_{1/k}^{NP[1], A}` algorithm to prove **Theorem 1(iv)** of Watson
(ICALP 2019):

* `Papers.«lipics-icalp-2019-96».theorem1_iv_relativized`:
  for all integers `1 ≤ q ≤ k` (including all odd `q`),
  `∃ A, BPP_{1/k}^{NP[1], A} ⊈ BPP_{>q/k}^{NP||[q], A}`.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped BigOperators

public section

/-- For `k ≥ 3`, if every oracle slice lies in `(twoLadderFn k (2 ^ ℓ)).dom`, then
`unarySliceLang A (twoLadderFn k) ∈ BPP_{1/k}^{NP[1], A}`. -/
private theorem unarySliceLang_twoLadder_mem_BPPNP {k : ℕ} (hk3 : 3 ≤ k)
    (A : Set (List Bool)) (hA : ∀ ℓ, sliceOfOracle A ℓ ∈ (twoLadderFn k (2 ^ ℓ)).dom) :
    unarySliceLang A (twoLadderFn k) ∈ BPPNPWithOracle A 1 (fun _ => 1 / (k : ℝ)) := by
  classical
  have hk2 : 2 ≤ k := by omega
  obtain ⟨aMain, dMain, hdMain_odd, hfacMain⟩ := exists_pow2_mul_odd (2 * k) (by omega)
  obtain ⟨aSub, dSub, hdSub_odd, hfacSub⟩ := exists_pow2_mul_odd (2 * (k - 1)) (by omega)
  have hdMain_pos : 0 < dMain := by
    by_contra h0; have : dMain = 0 := by omega
    rw [this, mul_zero] at hfacMain; omega
  have hdSub_pos : 0 < dSub := by
    by_contra h0; have : dSub = 0 := by omega
    rw [this, mul_zero] at hfacSub; omega
  let ϕ : ℕ := Nat.totient dMain * Nat.totient dSub
  have hϕ_pos : 1 ≤ ϕ :=
    Nat.mul_pos (Nat.totient_pos.mpr hdMain_pos) (Nat.totient_pos.mpr hdSub_pos)
  let tLen (ℓ : ℕ) : ℕ := ϕ * (4 * ℓ + 4 * k + 4)
  let r : Polynomial ℕ :=
    Polynomial.C (1 + 4 * ϕ) * Polynomial.X + Polynomial.C (aMain + aSub + ϕ * (4 * k + 4))
  let B := (k + 1) / 2 + 1
  let L' : Set (List Bool) := prefixWeightNP A B
  have hL' : L' ∈ NPWithOracle A encBits := prefixWeightNP_mem_NPWithOracle A B
  let mkPlan (x : List Bool) (c₁ c₂ : PrefixClause) (negOut : Bool) : QueryPlan 1 Bool :=
    (fun _ => encPrefixWeightQuery (x, c₁, c₂), fun a => if negOut then !a 0 else a 0)
  let cLen1 : PrefixClause := (([true], 1), ([], 0))
  let cV1 : PrefixClause := (([false, true], 1), ([], 0))
  let aBits (p : List Bool × List Bool) : List Bool := p.2.take (p.1.length - 2)
  let bMainBits (p : List Bool × List Bool) : List Bool :=
    (p.2.drop (p.1.length - 2)).take aMain
  let bSubBits (p : List Bool × List Bool) : List Bool :=
    (p.2.drop ((p.1.length - 2) + aMain)).take aSub
  let uBits (p : List Bool × List Bool) : List Bool :=
    (p.2.drop ((p.1.length - 2) + aMain + aSub)).take (tLen p.1.length)
  let planMain (x : List Bool) (idx : Fin (2 * k)) : QueryPlan 1 Bool :=
    if idx.val < k then
      mkPlan x (tlClauseP k (idx.val + 1)) (tlClauseM k idx.val) (decide (idx.val % 2 = 1))
    else
      mkPlan x (tlClauseP k (idx.val - k)) (tlClauseM k (idx.val - k + 1))
        (decide ((idx.val - k) % 2 = 0))
  let planSub (x : List Bool) (idx : Fin (2 * (k - 1))) : QueryPlan 1 Bool :=
    if idx.val < k - 1 then
      mkPlan x (tlClauseP k (idx.val + 2)) (tlClauseM k (idx.val + 1)) (decide (idx.val % 2 = 0))
    else
      mkPlan x (tlClauseP k (idx.val - (k - 1) + 1)) (tlClauseM k (idx.val - (k - 1) + 2))
        (decide ((idx.val - (k - 1)) % 2 = 1))
  let combineMain (v : Fin (2 ^ aMain)) (w : Fin dMain) : Fin (2 * k) :=
    ⟨v.val * dMain + w.val, by
      have hv := v.isLt; have hw := w.isLt
      have h1 : (v.val + 1) * dMain ≤ 2 ^ aMain * dMain := Nat.mul_le_mul_right dMain hv
      rw [hfacMain] at h1; nlinarith⟩
  let combineSub (v : Fin (2 ^ aSub)) (w : Fin dSub) : Fin (2 * (k - 1)) :=
    ⟨v.val * dSub + w.val, by
      have hv := v.isLt; have hw := w.isLt
      have h1 : (v.val + 1) * dSub ≤ 2 ^ aSub * dSub := Nat.mul_le_mul_right dSub hv
      rw [hfacSub] at h1; nlinarith⟩
  let post (inp : (List Bool × List Bool) × Bool) : QueryPlan 1 Bool :=
    let x := inp.1.1
    let u := uBits inp.1
    if x != List.replicate x.length true then (fun _ => [], fun _ => false)
    else if x.length == 0 then (fun _ => [], fun _ => false)
    else if x.length == 1 then mkPlan x cLen1 cLen1 false
    else if inp.2 then
      if !(u.any id) then mkPlan x cV1 cV1 false
      else planSub x (combineSub (lsbFin aSub (bSubBits inp.1)) (sampleMod dSub hdSub_pos u))
    else
      if !(u.any id) then mkPlan x cV1 cV1 false
      else planMain x (combineMain (lsbFin aMain (bMainBits inp.1)) (sampleMod dMain hdMain_pos u))
  let M : List Bool × List Bool → QueryPlan 1 Bool := fun p =>
    post (p, decide ((true :: false :: aBits p) ∈ A))
  have hM : ComputableInPolyTimeWithOracle A M
      (encPair encBits encBits) (encQueryPlan 1 encBool) := by
    have hp1 : ComputableInPolyTime Prod.fst (encPair encBits encBits) encBits :=
      ComputableInPolyTime.fst _ _
    have hp2 : ComputableInPolyTime Prod.snd (encPair encBits encBits) encBits :=
      ComputableInPolyTime.snd _ _
    have hxlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary := ComputableInPolyTime.length_bits.comp hp1
    have hxm2 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length - 2)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_sub' hxlen (ComputableInPolyTime.const 2)
    have haB : ComputableInPolyTime aBits (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hp2 hxm2
    have hbMain : ComputableInPolyTime bMainBits (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hp2 hxm2) (ComputableInPolyTime.const aMain)
    have hbSub : ComputableInPolyTime bSubBits (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hp2
          (ComputableInPolyTime.unary_add' hxm2 (ComputableInPolyTime.const aMain)))
        (ComputableInPolyTime.const aSub)
    have htLen : ComputableInPolyTime (fun p : List Bool × List Bool => tLen p.1.length)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const ϕ)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hxlen)
            (ComputableInPolyTime.const (4 * k)))
          (ComputableInPolyTime.const 4))
    have huB : ComputableInPolyTime uBits (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hp2
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hxm2 (ComputableInPolyTime.const aMain))
            (ComputableInPolyTime.const aSub)))
        htLen
    have hwX : ComputableInPolyTime (fun p : List Bool × List Bool => true :: false :: aBits p)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true, false]) haB
    have hbit : ComputableInPolyTimeWithOracle A
        (fun p : List Bool × List Bool => decide ((true :: false :: aBits p) ∈ A))
        (encPair encBits encBits) encBool :=
      (computableInPolyTimeWithOracle_mem A).preprocess hwX
    let encIn := encPair (encPair encBits encBits) encBool
    have hpost : ComputableInPolyTime post encIn (encQueryPlan 1 encBool) := by
      have hfst : ComputableInPolyTime (fun i : (List Bool × List Bool) × Bool => i.1)
          encIn (encPair encBits encBits) := ComputableInPolyTime.fst _ _
      have hsnd : ComputableInPolyTime (fun i : (List Bool × List Bool) × Bool => i.2)
          encIn encBool := ComputableInPolyTime.snd _ _
      have hx : ComputableInPolyTime (fun i : (List Bool × List Bool) × Bool => i.1.1)
          encIn encBits := hp1.comp hfst
      have hxl : ComputableInPolyTime (fun i : (List Bool × List Bool) × Bool => i.1.1.length)
          encIn encUnary := hxlen.comp hfst
      have hu : ComputableInPolyTime (fun i : (List Bool × List Bool) × Bool => uBits i.1)
          encIn encBits := huB.comp hfst
      have hmk : ∀ (d₁ d₂ : PrefixClause) (negOut : Bool),
          ComputableInPolyTime (fun i : (List Bool × List Bool) × Bool =>
            mkPlan i.1.1 d₁ d₂ negOut) encIn (encQueryPlan 1 encBool) := by
        intro d₁ d₂ negOut
        have hq : ComputableInPolyTime (fun i : (List Bool × List Bool) × Bool =>
            encPrefixWeightQuery (i.1.1, d₁, d₂)) encIn encBits :=
          ComputableInPolyTime.encoding_comp (hx.prod (ComputableInPolyTime.const (d₁, d₂)))
        exact (ComputableInPolyTime.pi fun _ => hq).prod (ComputableInPolyTime.const _)
      have hne_rep : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × Bool => i.1.1 != List.replicate i.1.1.length true)
          encIn encBool :=
        ComputableInPolyTime.bne hx ((ComputableInPolyTime.bitsReplicate true).comp hxl)
      have hlen0 : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × Bool => i.1.1.length == 0) encIn encBool :=
        ComputableInPolyTime.unary_beq hxl (ComputableInPolyTime.const 0)
      have hlen1 : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × Bool => i.1.1.length == 1) encIn encBool :=
        ComputableInPolyTime.unary_beq hxl (ComputableInPolyTime.const 1)
      have hany_u : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × Bool => !(uBits i.1).any id) encIn encBool := by
        have hz : ComputableInPolyTime
            (fun i : (List Bool × List Bool) × Bool =>
              !((uBits i.1) != List.replicate (uBits i.1).length false)) encIn encBool :=
          (ComputableInPolyTime.of_finite Bool.not).comp
            (ComputableInPolyTime.bne hu
              ((ComputableInPolyTime.bitsReplicate false).comp
                (ComputableInPolyTime.length_bits.comp hu)))
        convert hz using 1
        funext i
        rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.not_eq_true', bne_eq_false_iff_eq]
        constructor
        · intro h
          refine List.ext_getElem (by simp) fun j hj _ => ?_
          simp only [List.getElem_replicate]
          by_contra hne
          have ht : (uBits i.1)[j] = true := Bool.eq_true_of_not_eq_false hne
          have hany : (uBits i.1).any id = true :=
            List.any_eq_true.mpr ⟨true, ht ▸ List.getElem_mem hj, rfl⟩
          rw [h] at hany; cases hany
        · intro heq; rw [heq, Bool.eq_false_iff]; intro hany
          obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp hany
          rw [List.eq_of_mem_replicate hb] at hbt; cases hbt
      have hidxSub : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × Bool =>
            combineSub (lsbFin aSub (bSubBits i.1)) (sampleMod dSub hdSub_pos (uBits i.1)))
          encIn (encFinite (Fin (2 * (k - 1)))) :=
        (ComputableInPolyTime.of_finite fun p : Fin (2 ^ aSub) × Fin dSub =>
          combineSub p.1 p.2).comp
          (((computableInPolyTime_lsbFin aSub).comp (hbSub.comp hfst)).prod
            ((computableInPolyTime_sampleMod dSub hdSub_pos).comp hu))
      have hidxMain : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × Bool =>
            combineMain (lsbFin aMain (bMainBits i.1)) (sampleMod dMain hdMain_pos (uBits i.1)))
          encIn (encFinite (Fin (2 * k))) :=
        (ComputableInPolyTime.of_finite fun p : Fin (2 ^ aMain) × Fin dMain =>
          combineMain p.1 p.2).comp
          (((computableInPolyTime_lsbFin aMain).comp (hbMain.comp hfst)).prod
            ((computableInPolyTime_sampleMod dMain hdMain_pos).comp hu))
      have hsub : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × Bool =>
            planSub i.1.1 (combineSub (lsbFin aSub (bSubBits i.1))
              (sampleMod dSub hdSub_pos (uBits i.1)))) encIn (encQueryPlan 1 encBool) :=
        computableInPolyTime_finBranch (by omega) _ hidxSub (fun idx i => planSub i.1.1 idx)
          (fun idx => by dsimp only [planSub]; split_ifs <;> exact hmk _ _ _)
      have hmain : ComputableInPolyTime
          (fun i : (List Bool × List Bool) × Bool =>
            planMain i.1.1 (combineMain (lsbFin aMain (bMainBits i.1))
              (sampleMod dMain hdMain_pos (uBits i.1)))) encIn (encQueryPlan 1 encBool) :=
        computableInPolyTime_finBranch (by omega) _ hidxMain (fun idx i => planMain i.1.1 idx)
          (fun idx => by dsimp only [planMain]; split_ifs <;> exact hmk _ _ _)
      exact ComputableInPolyTime.ite' hne_rep
        (ComputableInPolyTime.const (fun _ => [], fun _ => false))
        (ComputableInPolyTime.ite' hlen0
          (ComputableInPolyTime.const (fun _ => [], fun _ => false))
          (ComputableInPolyTime.ite' hlen1 (hmk cLen1 cLen1 false)
            (ComputableInPolyTime.ite' hsnd
              (ComputableInPolyTime.ite' hany_u (hmk cV1 cV1 false) hsub)
              (ComputableInPolyTime.ite' hany_u (hmk cV1 cV1 false) hmain))))
    exact (((hp1.prod hp2).computableInPolyTimeWithOracle A).prod hbit).map hpost
  rw [mem_BPPNPWithOracle_iff]
  refine ⟨r, M, L', hM, hL', fun x => ?_⟩
  have h1le : (1 : ℝ) / 2 + 1 / 2 * (1 / (k : ℝ)) ≤ 1 := by
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  by_cases hrep : x ≠ List.replicate x.length true
  · have hne : (x != List.replicate x.length true) = true := bne_iff_ne.mpr hrep
    have hnotmem : x ∉ unarySliceLang A (twoLadderFn k) := fun hm =>
      hrep ((mem_unarySliceLang_iff A (twoLadderFn k) x).mp hm).1
    have hall : acceptCount (bppCorrect M L' (unarySliceLang A (twoLadderFn k))) x
        (r.eval x.length) = 2 ^ (r.eval x.length) := by
      rw [acceptCount]
      have hfilt : (Finset.univ.filter fun s : BitString (r.eval x.length) =>
          bppCorrect M L' (unarySliceLang A (twoLadderFn k)) (x, List.ofFn s) = true) =
          Finset.univ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [bppCorrect_eq_true_iff]
        simp only [M, post, hne, ↓reduceIte, evalQueryPlan_eq L', decide_eq_false hnotmem]
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hall, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval x.length) by positivity]
  · push Not at hrep
    by_cases h0 : x.length = 0
    · have hnil : x = [] := List.length_eq_zero_iff.mp h0
      subst hnil
      have hall : acceptCount (bppCorrect M L' (unarySliceLang A (twoLadderFn k))) [] (r.eval 0) =
          2 ^ (r.eval 0) := by
        rw [acceptCount]
        have hfilt : (Finset.univ.filter fun s : BitString (r.eval 0) =>
            bppCorrect M L' (unarySliceLang A (twoLadderFn k)) ([], List.ofFn s) = true) =
            Finset.univ := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [bppCorrect_eq_true_iff]
          simp only [M, post, List.length_nil, List.replicate_zero, bne_self_eq_false,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, evalQueryPlan_eq L',
            decide_eq_false (twoLadder_nil_not_mem k A)]
        rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [List.length_nil, hall, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval 0) by positivity]
    · by_cases h1 : x.length = 1
      · have hx1 : x = [true] := by have := hrep; rw [h1] at this; exact this
        subst hx1
        have hmem_iff := twoLadder_len1_iff (k := k) (B := B) (by omega) A (hA 1)
        have hall : acceptCount (bppCorrect M L' (unarySliceLang A (twoLadderFn k))) [true]
            (r.eval 1) = 2 ^ (r.eval 1) := by
          rw [acceptCount]
          have hfilt : (Finset.univ.filter fun s : BitString (r.eval 1) =>
              bppCorrect M L' (unarySliceLang A (twoLadderFn k)) ([true], List.ofFn s) = true) =
              Finset.univ := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rw [bppCorrect_eq_true_iff]
            simp only [M, post, mkPlan, List.length_singleton, List.replicate_one,
              bne_self_eq_false, beq_self_eq_true, show ((1 : ℕ) == 0) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, evalQueryPlan_eq L']
            rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
            exact hmem_iff.symm
          rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [List.length_singleton, hall, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval 1) by positivity]
      · -- General case `ℓ ≥ 2`!
        let ℓ := x.length
        have hℓ2 : 2 ≤ ℓ := by omega
        have hx_eq : x = List.replicate ℓ true := hrep
        let m := 2 ^ (ℓ - 2)
        let t := tLen ℓ
        have hr_eq : r.eval ℓ = (ℓ - 2) + aMain + aSub + t + 2 := by
          simp only [r, t, tLen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          calc (1 + 4 * ϕ) * ℓ + (aMain + aSub + ϕ * (4 * k + 4))
              = ℓ + aMain + aSub + ϕ * (4 * ℓ + 4 * k + 4) := by ring
            _ = (ℓ - 2) + aMain + aSub + ϕ * (4 * ℓ + 4 * k + 4) + 2 := by omega
        let α := sliceOfOracle A ℓ
        have hdom : α ∈ (twoLadderFn k (2 ^ ℓ)).dom := hA ℓ
        rw [mem_twoLadderFn_dom_iff] at hdom
        obtain ⟨r₀, hr₀, hUV, hX, hY⟩ := hdom
        have hU01 : twoLadderWtU α = 1 ∨ twoLadderWtU α = 0 := by
          rcases hUV with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
        have hV01 : twoLadderWtV α = 1 ∨ twoLadderWtV α = 0 := by
          rcases hUV with ⟨_, h1⟩ | ⟨_, h1⟩ <;> [exact Or.inr h1; exact Or.inl h1]
        let isPlus : Bool := decide (twoLadderWtU α = 1)
        have hval_eq : (twoLadderFn k (2 ^ ℓ)).val α =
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
        have hmemL : x ∈ unarySliceLang A (twoLadderFn k) ↔
            (twoLadderFn k (2 ^ ℓ)).val α = true := by
          conv_lhs => rw [hx_eq]
          exact replicate_mem_unarySliceLang_iff A (twoLadderFn k) ℓ
        have hne_rep : (x != List.replicate x.length true) = false := bne_eq_false_iff_eq.mpr hx_eq
        have hlen0 : (x.length == 0) = false := beq_false_of_ne (by omega)
        have hlen1 : (x.length == 1) = false := beq_false_of_ne (by omega)
        have hq_iff : ∀ r₁ r₂ : ℕ,
            encPrefixWeightQuery (x, tlClauseP k r₁, tlClauseM k r₂) ∈ L' ↔
              (if isPlus then r₁ ≤ r₀ else r₂ ≤ r₀) := by
          intro r₁ r₂
          rw [encPrefixWeightQuery_mem_prefixWeightNP_iff, prefixWeightHolds_iff]
          change prefixClauseHolds A ((k + 1) / 2 + 1) ℓ (tlClauseP k r₁) ∨
            prefixClauseHolds A ((k + 1) / 2 + 1) ℓ (tlClauseM k r₂) ↔ _
          have hP := tlClauseP_holds_iff hk2 hℓ2 hr₀ A hX hY hU01 r₁
          have hM' := tlClauseM_holds_iff hk2 hℓ2 hr₀ A hX hY hV01 r₂
          change prefixClauseHolds A ((k + 1) / 2 + 1) ℓ (tlClauseP k r₁) ↔
            (twoLadderWtU α = 1 ∧ r₁ ≤ r₀) at hP
          change prefixClauseHolds A ((k + 1) / 2 + 1) ℓ (tlClauseM k r₂) ↔
            (twoLadderWtV α = 1 ∧ r₂ ≤ r₀) at hM'
          rw [hP, hM']
          rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩
          · simp [isPlus, hU, hV]
          · simp [isPlus, hU, hV]
        have hqV1_iff : encPrefixWeightQuery (x, cV1, cV1) ∈ L' ↔ twoLadderWtV α = 1 := by
          rw [encPrefixWeightQuery_mem_prefixWeightNP_iff, prefixWeightHolds_iff, or_self,
            prefixClauseHolds_iff]
          dsimp only [cV1]
          change (1 ≤ B ∧ 0 ≤ B ∧ prefixCountGe A ℓ [false, true] 1 ∧ prefixCountGe A ℓ [] 0) ↔ _
          rw [(twoLadder_prefixCount_iff A hℓ2 1).2.2.1]
          have h0p := prefixCountGe_zero A ℓ []
          change (1 ≤ B ∧ 0 ≤ B ∧ 1 ≤ twoLadderWtV α ∧ prefixCountGe A ℓ [] 0) ↔ _
          constructor
          · rintro ⟨_, _, h1v, _⟩; rcases hV01 with hV | hV <;> omega
          · intro hv; exact ⟨by omega, Nat.zero_le B, by omega, h0p⟩
        -- Split `BitString (r.eval ℓ)` into `(sa, sM, sS, su, sp)` of lengths `ℓ-2,aMain,aSub,t,2`.
        let split : BitString (r.eval ℓ) ≃
            BitString (ℓ - 2) × BitString aMain × BitString aSub × BitString t × BitString 2 :=
          { toFun := fun s =>
              (fun i => s ⟨i.val, by omega⟩,
               fun i => s ⟨(ℓ - 2) + i.val, by omega⟩,
               fun i => s ⟨(ℓ - 2) + aMain + i.val, by omega⟩,
               fun i => s ⟨(ℓ - 2) + aMain + aSub + i.val, by omega⟩,
               fun i => s ⟨(ℓ - 2) + aMain + aSub + t + i.val, by omega⟩)
            invFun := fun ⟨sa, sM, sS, su, sp⟩ i =>
              if h1 : i.val < ℓ - 2 then sa ⟨i.val, h1⟩
              else if h2 : i.val < (ℓ - 2) + aMain then sM ⟨i.val - (ℓ - 2), by omega⟩
              else if h3 : i.val < (ℓ - 2) + aMain + aSub then
                sS ⟨i.val - ((ℓ - 2) + aMain), by omega⟩
              else if h4 : i.val < (ℓ - 2) + aMain + aSub + t then
                su ⟨i.val - ((ℓ - 2) + aMain + aSub), by omega⟩
              else sp ⟨i.val - ((ℓ - 2) + aMain + aSub + t), by omega⟩
            left_inv := fun s => by
              funext i; dsimp only; split_ifs with h1 h2 h3 h4
              · rfl
              · congr 1; apply Fin.ext; dsimp only; omega
              · congr 1; apply Fin.ext; dsimp only; omega
              · congr 1; apply Fin.ext; dsimp only; omega
              · congr 1; apply Fin.ext; dsimp only; omega
            right_inv := fun ⟨sa, sM, sS, su, sp⟩ => by
              refine Prod.ext (by funext i; simp [i.isLt])
                (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
              · funext i
                have h1 : ¬ ((ℓ - 2) + i.val < ℓ - 2) := by omega
                have h2 : (ℓ - 2) + i.val < (ℓ - 2) + aMain := by omega
                simp [h1, h2]
              · funext i
                have h1 : ¬ ((ℓ - 2) + aMain + i.val < ℓ - 2) := by omega
                have h2 : ¬ ((ℓ - 2) + aMain + i.val < (ℓ - 2) + aMain) := by omega
                have h3 : (ℓ - 2) + aMain + i.val < (ℓ - 2) + aMain + aSub := by omega
                simp [h1, h2, h3]
              · funext i
                have h1 : ¬ ((ℓ - 2) + aMain + aSub + i.val < ℓ - 2) := by omega
                have h2 : ¬ ((ℓ - 2) + aMain + aSub + i.val < (ℓ - 2) + aMain) := by omega
                have h3 : ¬ ((ℓ - 2) + aMain + aSub + i.val < (ℓ - 2) + aMain + aSub) := by omega
                have h4 : (ℓ - 2) + aMain + aSub + i.val < (ℓ - 2) + aMain + aSub + t := by omega
                simp [h1, h2, h3, h4]
              · funext i
                have h1 : ¬ ((ℓ - 2) + aMain + aSub + t + i.val < ℓ - 2) := by omega
                have h2 : ¬ ((ℓ - 2) + aMain + aSub + t + i.val < (ℓ - 2) + aMain) := by omega
                have h3 : ¬ ((ℓ - 2) + aMain + aSub + t + i.val <
                    (ℓ - 2) + aMain + aSub) := by omega
                have h4 : ¬ ((ℓ - 2) + aMain + aSub + t + i.val <
                    (ℓ - 2) + aMain + aSub + t) := by omega
                simp [h1, h2, h3, h4] }
        have hslice_eq : ∀ s : BitString (r.eval ℓ),
            aBits (x, List.ofFn s) = List.ofFn (split s).1 ∧
            bMainBits (x, List.ofFn s) = List.ofFn (split s).2.1 ∧
            bSubBits (x, List.ofFn s) = List.ofFn (split s).2.2.1 ∧
            uBits (x, List.ofFn s) = List.ofFn (split s).2.2.2.1 := by
          intro s
          refine ⟨?_, ?_, ?_, ?_⟩
          · refine List.ext_getElem ?_ fun i hi _ => by simp [aBits, split, ℓ]
            simp only [aBits, List.length_take, List.length_ofFn, ℓ, hr_eq]; omega
          · refine List.ext_getElem ?_ fun i hi _ => by simp [bMainBits, split, ℓ]
            simp only [bMainBits, List.length_take, List.length_drop, List.length_ofFn, ℓ, hr_eq]
            omega
          · refine List.ext_getElem ?_ fun i hi _ => by simp [bSubBits, split, ℓ]
            simp only [bSubBits, List.length_take, List.length_drop, List.length_ofFn, ℓ, hr_eq]
            omega
          · refine List.ext_getElem ?_ fun i hi _ => by simp [uBits, split, ℓ, t]
            simp only [uBits, List.length_take, List.length_drop, List.length_ofFn, ℓ, t, hr_eq]
            omega
        let okTuple (sa : BitString (ℓ - 2)) (sM : BitString aMain) (sS : BitString aSub)
            (su : BitString t) : Prop :=
          evalQueryPlan L' (post ((x, List.ofFn (split.symm (sa, sM, sS, su, fun _ => false))),
            decide ((true :: false :: List.ofFn sa) ∈ A))) = (twoLadderFn k (2 ^ ℓ)).val α
        have hacc_split : acceptCount (bppCorrect M L' (unarySliceLang A (twoLadderFn k))) x
            (r.eval ℓ) =
            4 * ∑ sa : BitString (ℓ - 2),
              (Finset.univ.filter fun p : BitString aMain × BitString aSub × BitString t =>
                okTuple sa p.1 p.2.1 p.2.2).card := by
          have hpred : ∀ s : BitString (r.eval ℓ),
              bppCorrect M L' (unarySliceLang A (twoLadderFn k)) (x, List.ofFn s) = true ↔
                okTuple (split s).1 (split s).2.1 (split s).2.2.1 (split s).2.2.2.1 := by
            intro s
            rw [bppCorrect_eq_true_iff]
            have hdecL : decide (x ∈ unarySliceLang A (twoLadderFn k)) =
                (twoLadderFn k (2 ^ ℓ)).val α := by
              rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hmemL
            rw [hdecL]
            have ⟨ha, hbM, hbS, hu⟩ := hslice_eq s
            have hsym := hslice_eq (split.symm ((split s).1, (split s).2.1, (split s).2.2.1,
              (split s).2.2.2.1, fun _ => false))
            have hpost_eq : M (x, List.ofFn s) =
                post ((x, List.ofFn (split.symm ((split s).1, (split s).2.1, (split s).2.2.1,
                  (split s).2.2.2.1, fun _ => false))),
                  decide ((true :: false :: List.ofFn (split s).1) ∈ A)) := by
              have h1 : bMainBits (x, List.ofFn (split.symm ((split s).1, (split s).2.1,
                  (split s).2.2.1, (split s).2.2.2.1, fun _ => false))) =
                  List.ofFn (split s).2.1 := by simpa using hsym.2.1
              have h2 : bSubBits (x, List.ofFn (split.symm ((split s).1, (split s).2.1,
                  (split s).2.2.1, (split s).2.2.2.1, fun _ => false))) =
                  List.ofFn (split s).2.2.1 := by simpa using hsym.2.2.1
              have h3 : uBits (x, List.ofFn (split.symm ((split s).1, (split s).2.1,
                  (split s).2.2.1, (split s).2.2.2.1, fun _ => false))) =
                  List.ofFn (split s).2.2.2.1 := by simpa using hsym.2.2.2
              simp only [M, post, ha, hbM, hbS, hu, h1, h2, h3]
            rw [hpost_eq]
          rw [acceptCount]
          have h1 : (Finset.univ.filter fun s : BitString (r.eval ℓ) =>
              bppCorrect M L' (unarySliceLang A (twoLadderFn k)) (x, List.ofFn s) = true).card =
              (Finset.univ.filter fun p : BitString (ℓ - 2) ×
                (BitString aMain × BitString aSub × BitString t) × BitString 2 =>
                okTuple p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2).card := by
            rw [← Fintype.card_subtype, ← Fintype.card_subtype]
            exact Fintype.card_congr
              { toFun := fun ⟨s, hs⟩ =>
                  ⟨((split s).1, ((split s).2.1, (split s).2.2.1, (split s).2.2.2.1),
                    (split s).2.2.2.2), (hpred s).mp hs⟩
                invFun := fun ⟨⟨sa, ⟨sM, sS, su⟩, sp⟩, hp⟩ =>
                  ⟨split.symm (sa, sM, sS, su, sp), (hpred _).mpr (by simpa using hp)⟩
                left_inv := fun ⟨s, _⟩ => by
                  apply Subtype.ext; exact split.left_inv s
                right_inv := fun ⟨⟨sa, ⟨sM, sS, su⟩, sp⟩, _⟩ => by
                  apply Subtype.ext; simp }
          rw [h1, Finset.card_filter]
          simp only [Fintype.sum_prod_type]
          have h4 : (Finset.univ : Finset (BitString 2)).card = 4 := by
            simp [Fintype.card_bool, Fintype.card_fin]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun sa _ => ?_
          rw [Finset.card_filter, Finset.mul_sum]
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun sM _ => Finset.sum_congr rfl fun sS _ =>
            Finset.sum_congr rfl fun su _ => ?_
          split_ifs <;> simp [Finset.sum_const, smul_eq_mul, h4]
        -- Divisibility for exact nonzero `sampleMod` counts.
        have hdivMain : dMain ∣ 2 ^ t - 1 := by
          have h1 := odd_dvd_two_pow_totient_mul_sub_one hdMain_odd
            (Nat.totient dSub * (4 * ℓ + 4 * k + 4))
          have h2 : t = Nat.totient dMain * (Nat.totient dSub * (4 * ℓ + 4 * k + 4)) := by
            dsimp [t, tLen, ϕ]; ring
          rwa [h2]
        have hdivSub : dSub ∣ 2 ^ t - 1 := by
          have h1 := odd_dvd_two_pow_totient_mul_sub_one hdSub_odd
            (Nat.totient dMain * (4 * ℓ + 4 * k + 4))
          have h2 : t = Nat.totient dSub * (Nat.totient dMain * (4 * ℓ + 4 * k + 4)) := by
            dsimp [t, tLen, ϕ]; ring
          rwa [h2]
        let qMain := (2 ^ t - 1) / dMain
        let qSub := (2 ^ t - 1) / dSub
        have h2t_main : 2 ^ t = qMain * dMain + 1 := by
          obtain ⟨q', hq'⟩ := hdivMain
          have h1 : qMain = q' := by dsimp [qMain]; rw [hq', Nat.mul_div_cancel_left _ hdMain_pos]
          rw [h1, Nat.mul_comm, ← hq', Nat.sub_add_cancel Nat.one_le_two_pow]
        have h2t_sub : 2 ^ t = qSub * dSub + 1 := by
          obtain ⟨q', hq'⟩ := hdivSub
          have h1 : qSub = q' := by dsimp [qSub]; rw [hq', Nat.mul_div_cancel_left _ hdSub_pos]
          rw [h1, Nat.mul_comm, ← hq', Nat.sub_add_cancel Nat.one_le_two_pow]
        -- Branch 2 (`wX ∉ A`) lower bound.
        have hcnt_br2 : ∀ sa : BitString (ℓ - 2), (true :: false :: List.ofFn sa) ∉ A →
            2 ^ aSub * qMain * (k + 1) + (if r₀ = 0 then 2 ^ aMain * 2 ^ aSub else 0) ≤
              (Finset.univ.filter fun p : BitString aMain × BitString aSub × BitString t =>
                okTuple sa p.1 p.2.1 p.2.2).card := by
          intro sa hnotA
          have hdecF : decide ((true :: false :: List.ofFn sa) ∈ A) = false :=
            decide_eq_false hnotA
          let goodIdx : Finset (Fin (2 * k)) := Finset.univ.filter fun idx : Fin (2 * k) =>
            evalQueryPlan L' (planMain x idx) = (twoLadderFn k (2 ^ ℓ)).val α
          have hgood_card : goodIdx.card = k + 1 := by
            have heq : goodIdx = Finset.univ.filter fun idx : Fin (2 * k) =>
                (if idx.val < k then
                  let s := idx.val
                  let qv := if isPlus then decide (s + 1 ≤ r₀) else decide (s ≤ r₀)
                  (if decide (s % 2 = 1) then !qv else qv) =
                    (if isPlus then decide (r₀ % 2 = 1) else decide (r₀ % 2 = 0))
                else
                  let s := idx.val - k
                  let qv := if isPlus then decide (s ≤ r₀) else decide (s + 1 ≤ r₀)
                  (if decide (s % 2 = 0) then !qv else qv) =
                    (if isPlus then decide (r₀ % 2 = 1) else decide (r₀ % 2 = 0))) := by
              ext idx
              simp only [goodIdx, Finset.mem_filter, Finset.mem_univ, true_and, hval_eq, planMain]
              by_cases hlt : idx.val < k
              · simp only [hlt, ↓reduceIte, mkPlan, evalQueryPlan_eq L']
                have hq : decide (encPrefixWeightQuery (x, tlClauseP k (idx.val + 1),
                    tlClauseM k idx.val) ∈ L') =
                    if isPlus then decide (idx.val + 1 ≤ r₀) else decide (idx.val ≤ r₀) := by
                  rw [Bool.eq_iff_iff, decide_eq_true_eq, hq_iff]; cases isPlus <;> simp
                rw [hq]
              · simp only [hlt, ↓reduceIte, mkPlan, evalQueryPlan_eq L']
                have hq : decide (encPrefixWeightQuery (x, tlClauseP k (idx.val - k),
                    tlClauseM k (idx.val - k + 1)) ∈ L') =
                    if isPlus then decide (idx.val - k ≤ r₀)
                    else decide (idx.val - k + 1 ≤ r₀) := by
                  rw [Bool.eq_iff_iff, decide_eq_true_eq, hq_iff]; cases isPlus <;> simp
                rw [hq]
            rw [heq]
            simpa only [Bool.false_eq_true, ↓reduceIte] using tlPair_card_eq hr₀ isPlus false
          let NZ : Finset (BitString aMain × BitString aSub × BitString t) :=
            goodIdx.biUnion fun idx => Finset.univ.filter fun p =>
              (List.ofFn p.2.2).any id = true ∧
              combineMain (lsbFin aMain (List.ofFn p.1))
                (sampleMod dMain hdMain_pos (List.ofFn p.2.2)) = idx
          have hNZ_sub : NZ ⊆ Finset.univ.filter fun p => okTuple sa p.1 p.2.1 p.2.2 := by
            intro ⟨sM, sS, su⟩ hp
            obtain ⟨idx, hidx, hpidx⟩ := Finset.mem_biUnion.mp hp
            simp only [goodIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hidx hpidx ⊢
            dsimp only [okTuple]
            have hsym := hslice_eq (split.symm (sa, sM, sS, su, fun _ => false))
            have hM_eq : bMainBits (x, List.ofFn (split.symm (sa, sM, sS, su, fun _ => false))) =
                List.ofFn sM := by simpa using hsym.2.1
            have hu_eq : uBits (x, List.ofFn (split.symm (sa, sM, sS, su, fun _ => false))) =
                List.ofFn su := by simpa using hsym.2.2.2
            simp only [post, hne_rep, hlen0, hlen1, hdecF, hM_eq, hu_eq, hpidx.1, hpidx.2,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact hidx
          have hNZ_card : NZ.card = 2 ^ aSub * qMain * (k + 1) := by
            rw [Finset.card_biUnion]
            · have hper : ∀ idx : Fin (2 * k),
                  (Finset.univ.filter fun p : BitString aMain × BitString aSub × BitString t =>
                    (List.ofFn p.2.2).any id = true ∧
                    combineMain (lsbFin aMain (List.ofFn p.1))
                      (sampleMod dMain hdMain_pos (List.ofFn p.2.2)) = idx).card =
                  2 ^ aSub * qMain := by
                intro idx
                let v₀ : Fin (2 ^ aMain) := ⟨idx.val / dMain, by
                  have hlt : idx.val < 2 ^ aMain * dMain := hfacMain.symm ▸ idx.isLt
                  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm _ _))⟩
                let w₀ : Fin dMain := ⟨idx.val % dMain, Nat.mod_lt _ hdMain_pos⟩
                have hiff_vw : ∀ (v : Fin (2 ^ aMain)) (w : Fin dMain),
                    combineMain v w = idx ↔ v = v₀ ∧ w = w₀ := by
                  intro v w; constructor
                  · intro h
                    have hv := congrArg Fin.val h; dsimp only [combineMain] at hv
                    have hwlt := w.isLt
                    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
                    · dsimp only [v₀]; rw [← hv, mul_comm v.val dMain, Nat.mul_add_div hdMain_pos,
                        Nat.div_eq_of_lt hwlt, add_zero]
                    · dsimp only [w₀]; rw [← hv, mul_comm v.val dMain, Nat.mul_add_mod,
                        Nat.mod_eq_of_lt hwlt]
                  · rintro ⟨rfl, rfl⟩
                    apply Fin.ext; dsimp only [combineMain, v₀, w₀]
                    rw [mul_comm, Nat.div_add_mod]
                have hprod_eq : (Finset.univ.filter fun
                    p : BitString aMain × BitString aSub × BitString t =>
                    (List.ofFn p.2.2).any id = true ∧
                    combineMain (lsbFin aMain (List.ofFn p.1))
                      (sampleMod dMain hdMain_pos (List.ofFn p.2.2)) = idx) =
                    (Finset.univ.filter fun sM : BitString aMain =>
                        lsbFin aMain (List.ofFn sM) = v₀)
                      ×ˢ ((Finset.univ : Finset (BitString aSub)) ×ˢ
                        (Finset.univ.filter fun su : BitString t =>
                          (List.ofFn su).any id = true ∧
                          sampleMod dMain hdMain_pos (List.ofFn su) = w₀)) := by
                  ext ⟨sM, sS, su⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
                    hiff_vw]
                  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
                rw [hprod_eq, Finset.card_product, Finset.card_product,
                  card_filter_lsbFin_eq aMain v₀, Finset.card_univ, Fintype.card_fun,
                  Fintype.card_bool, Fintype.card_fin,
                  card_filter_sampleMod_nonzero_eq hdMain_pos hdivMain w₀, one_mul]
              calc ∑ idx ∈ goodIdx, _ = ∑ _ ∈ goodIdx, (2 ^ aSub * qMain) :=
                    Finset.sum_congr rfl fun idx _ => hper idx
                _ = 2 ^ aSub * qMain * (k + 1) := by
                    rw [Finset.sum_const, smul_eq_mul, hgood_card, mul_comm]
            · intro j₁ _ j₂ _ hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          split_ifs with hr0
          · subst hr0
            let Z : Finset (BitString aMain × BitString aSub × BitString t) :=
              (Finset.univ : Finset (BitString aMain)) ×ˢ
              ((Finset.univ : Finset (BitString aSub)) ×ˢ {fun _ => false})
            have hZ_sub : Z ⊆ Finset.univ.filter fun p => okTuple sa p.1 p.2.1 p.2.2 := by
              intro ⟨sM, sS, su⟩ hp
              simp only [Z, Finset.mem_product, Finset.mem_univ, Finset.mem_singleton,
                true_and] at hp
              subst hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, okTuple]
              have hsym := hslice_eq (split.symm (sa, sM, sS, fun _ => false, fun _ => false))
              have hu_eq : uBits (x, List.ofFn (split.symm (sa, sM, sS, fun _ => false,
                  fun _ => false))) = List.ofFn (fun _ : Fin t => false) := by
                simpa using hsym.2.2.2
              have hanyF : (List.ofFn (fun _ : Fin t => false)).any id = false := by
                rw [Bool.eq_false_iff]; intro ha
                obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp ha
                rw [List.mem_ofFn] at hb; obtain ⟨_, rfl⟩ := hb; cases hbt
              simp only [post, hne_rep, hlen0, hlen1, hdecF, hu_eq, hanyF, Bool.not_false,
                Bool.false_eq_true, ↓reduceIte, mkPlan, evalQueryPlan_eq L']
              rw [hval_eq, Bool.eq_iff_iff, decide_eq_true_eq, hqV1_iff]
              rcases hUV with ⟨hU, hV⟩ | ⟨hU, hV⟩
              · simp [isPlus, hU, hV]
              · simp [isPlus, hU, hV]
            have hdisj : Disjoint NZ Z := by
              rw [Finset.disjoint_left]; intro ⟨sM, sS, su⟩ h1 h2
              obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
              have ha := (Finset.mem_filter.mp h1').2.1
              simp only [Z, Finset.mem_product, Finset.mem_univ, Finset.mem_singleton,
                true_and] at h2
              subst h2
              obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp ha
              rw [List.mem_ofFn] at hb; obtain ⟨_, rfl⟩ := hb; cases hbt
            have hZ_card : Z.card = 2 ^ aMain * 2 ^ aSub := by
              simp [Z, Fintype.card_bool, Fintype.card_fin]
            have hle := Finset.card_le_card (Finset.union_subset hNZ_sub hZ_sub)
            rw [Finset.card_union_of_disjoint hdisj, hNZ_card, hZ_card] at hle
            exact hle
          · rw [add_zero, ← hNZ_card]; exact Finset.card_le_card hNZ_sub
        -- Branch 1 (`wX ∈ A`, so `r₀ ≥ 1`) lower bound.
        have hcnt_br1 : ∀ sa : BitString (ℓ - 2), (true :: false :: List.ofFn sa) ∈ A →
            2 ^ aMain * qSub * k ≤
              (Finset.univ.filter fun p : BitString aMain × BitString aSub × BitString t =>
                okTuple sa p.1 p.2.1 p.2.2).card := by
          intro sa hA_sa
          have hwtX_ge1 : 1 ≤ twoLadderWtX α := twoLadderWtX_pos_of_mem A hℓ2 sa hA_sa
          have hr₀_ge1 : 1 ≤ r₀ := by omega
          have hdecT : decide ((true :: false :: List.ofFn sa) ∈ A) = true := decide_eq_true hA_sa
          let goodIdx : Finset (Fin (2 * (k - 1))) :=
            Finset.univ.filter fun idx : Fin (2 * (k - 1)) =>
              evalQueryPlan L' (planSub x idx) = (twoLadderFn k (2 ^ ℓ)).val α
          have hgood_card : goodIdx.card = k := by
            have hr' : r₀ - 1 < k - 1 := by omega
            have heq : goodIdx = Finset.univ.filter fun idx : Fin (2 * (k - 1)) =>
                (if idx.val < k - 1 then
                  let s := idx.val
                  let qv := if isPlus then decide (s + 1 ≤ r₀ - 1) else decide (s ≤ r₀ - 1)
                  (if decide (s % 2 = 0) then !qv else qv) =
                    (if isPlus then decide ((r₀ - 1) % 2 = 0) else decide ((r₀ - 1) % 2 = 1))
                else
                  let s := idx.val - (k - 1)
                  let qv := if isPlus then decide (s ≤ r₀ - 1) else decide (s + 1 ≤ r₀ - 1)
                  (if decide (s % 2 = 1) then !qv else qv) =
                    (if isPlus then decide ((r₀ - 1) % 2 = 0) else decide ((r₀ - 1) % 2 = 1))) := by
              ext idx
              have hpar1 : decide (r₀ % 2 = 1) = decide ((r₀ - 1) % 2 = 0) := by
                rw [decide_eq_decide]; omega
              have hpar0 : decide (r₀ % 2 = 0) = decide ((r₀ - 1) % 2 = 1) := by
                rw [decide_eq_decide]; omega
              simp only [goodIdx, Finset.mem_filter, Finset.mem_univ, true_and, hval_eq,
                hpar1, hpar0, planSub]
              by_cases hlt : idx.val < k - 1
              · simp only [hlt, ↓reduceIte, mkPlan, evalQueryPlan_eq L']
                have hq : decide (encPrefixWeightQuery (x, tlClauseP k (idx.val + 2),
                    tlClauseM k (idx.val + 1)) ∈ L') =
                    if isPlus then decide (idx.val + 1 ≤ r₀ - 1)
                    else decide (idx.val ≤ r₀ - 1) := by
                  rw [Bool.eq_iff_iff, decide_eq_true_eq, hq_iff]
                  cases isPlus <;> simp <;> omega
                rw [hq]
              · simp only [hlt, ↓reduceIte, mkPlan, evalQueryPlan_eq L']
                have hq : decide (encPrefixWeightQuery (x, tlClauseP k (idx.val - (k - 1) + 1),
                    tlClauseM k (idx.val - (k - 1) + 2)) ∈ L') =
                    if isPlus then decide (idx.val - (k - 1) ≤ r₀ - 1)
                    else decide (idx.val - (k - 1) + 1 ≤ r₀ - 1) := by
                  rw [Bool.eq_iff_iff, decide_eq_true_eq, hq_iff]
                  cases isPlus <;> simp <;> omega
                rw [hq]
            rw [heq]
            have hcard := tlPair_card_eq hr' isPlus true
            simp only [↓reduceIte] at hcard
            have hkk : (k - 1) + 1 = k := by omega
            rwa [hkk] at hcard
          let NZ : Finset (BitString aMain × BitString aSub × BitString t) :=
            goodIdx.biUnion fun idx => Finset.univ.filter fun p =>
              (List.ofFn p.2.2).any id = true ∧
              combineSub (lsbFin aSub (List.ofFn p.2.1))
                (sampleMod dSub hdSub_pos (List.ofFn p.2.2)) = idx
          have hNZ_sub : NZ ⊆ Finset.univ.filter fun p => okTuple sa p.1 p.2.1 p.2.2 := by
            intro ⟨sM, sS, su⟩ hp
            obtain ⟨idx, hidx, hpidx⟩ := Finset.mem_biUnion.mp hp
            simp only [goodIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hidx hpidx ⊢
            dsimp only [okTuple]
            have hsym := hslice_eq (split.symm (sa, sM, sS, su, fun _ => false))
            have hS_eq : bSubBits (x, List.ofFn (split.symm (sa, sM, sS, su, fun _ => false))) =
                List.ofFn sS := by simpa using hsym.2.2.1
            have hu_eq : uBits (x, List.ofFn (split.symm (sa, sM, sS, su, fun _ => false))) =
                List.ofFn su := by simpa using hsym.2.2.2
            simp only [post, hne_rep, hlen0, hlen1, hdecT, hS_eq, hu_eq, hpidx.1, hpidx.2,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact hidx
          have hNZ_card : NZ.card = 2 ^ aMain * qSub * k := by
            rw [Finset.card_biUnion]
            · have hper : ∀ idx : Fin (2 * (k - 1)),
                  (Finset.univ.filter fun p : BitString aMain × BitString aSub × BitString t =>
                    (List.ofFn p.2.2).any id = true ∧
                    combineSub (lsbFin aSub (List.ofFn p.2.1))
                      (sampleMod dSub hdSub_pos (List.ofFn p.2.2)) = idx).card =
                  2 ^ aMain * qSub := by
                intro idx
                let v₀ : Fin (2 ^ aSub) := ⟨idx.val / dSub, by
                  have hlt : idx.val < 2 ^ aSub * dSub := hfacSub.symm ▸ idx.isLt
                  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm _ _))⟩
                let w₀ : Fin dSub := ⟨idx.val % dSub, Nat.mod_lt _ hdSub_pos⟩
                have hiff_vw : ∀ (v : Fin (2 ^ aSub)) (w : Fin dSub),
                    combineSub v w = idx ↔ v = v₀ ∧ w = w₀ := by
                  intro v w; constructor
                  · intro h
                    have hv := congrArg Fin.val h; dsimp only [combineSub] at hv
                    have hwlt := w.isLt
                    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
                    · dsimp only [v₀]; rw [← hv, mul_comm v.val dSub, Nat.mul_add_div hdSub_pos,
                        Nat.div_eq_of_lt hwlt, add_zero]
                    · dsimp only [w₀]; rw [← hv, mul_comm v.val dSub, Nat.mul_add_mod,
                        Nat.mod_eq_of_lt hwlt]
                  · rintro ⟨rfl, rfl⟩
                    apply Fin.ext; dsimp only [combineSub, v₀, w₀]
                    rw [mul_comm, Nat.div_add_mod]
                have hprod_eq : (Finset.univ.filter fun
                    p : BitString aMain × BitString aSub × BitString t =>
                    (List.ofFn p.2.2).any id = true ∧
                    combineSub (lsbFin aSub (List.ofFn p.2.1))
                      (sampleMod dSub hdSub_pos (List.ofFn p.2.2)) = idx) =
                    (Finset.univ : Finset (BitString aMain)) ×ˢ
                      ((Finset.univ.filter fun sS : BitString aSub =>
                        lsbFin aSub (List.ofFn sS) = v₀) ×ˢ
                        (Finset.univ.filter fun su : BitString t =>
                          (List.ofFn su).any id = true ∧
                          sampleMod dSub hdSub_pos (List.ofFn su) = w₀)) := by
                  ext ⟨sM, sS, su⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
                    hiff_vw]
                  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
                rw [hprod_eq, Finset.card_product, Finset.card_product, Finset.card_univ,
                  Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                  card_filter_lsbFin_eq aSub v₀,
                  card_filter_sampleMod_nonzero_eq hdSub_pos hdivSub w₀, one_mul]
              calc ∑ idx ∈ goodIdx, _ = ∑ _ ∈ goodIdx, (2 ^ aMain * qSub) :=
                    Finset.sum_congr rfl fun idx _ => hper idx
                _ = 2 ^ aMain * qSub * k := by
                    rw [Finset.sum_const, smul_eq_mul, hgood_card, mul_comm]
            · intro j₁ _ j₂ _ hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          rw [← hNZ_card]; exact Finset.card_le_card hNZ_sub
        -- Key pure-ℕ inequality: `(k + 1) * (m * 2^aMain * 2^aSub * 2^t) ≤ (2 * k) * Sum`.
        let Pow := 2 ^ aMain * 2 ^ aSub
        have hbr2_id : 2 * k * (2 ^ aSub * qMain * (k + 1)) = (k + 1) * Pow * (2 ^ t - 1) := by
          have hqm : qMain * dMain = 2 ^ t - 1 := by omega
          calc 2 * k * (2 ^ aSub * qMain * (k + 1))
              = (2 ^ aMain * dMain) * (2 ^ aSub * qMain * (k + 1)) := by rw [hfacMain]
            _ = (k + 1) * (2 ^ aMain * 2 ^ aSub) * (qMain * dMain) := by ring
            _ = (k + 1) * Pow * (2 ^ t - 1) := by rw [hqm]
        have hbr1_id : 2 * k * (2 ^ aMain * qSub * k) =
            (k + 1) * Pow * (2 ^ t - 1) + 2 * 2 ^ aMain * qSub := by
          have hqs : qSub * dSub = 2 ^ t - 1 := by omega
          have hrel : 2 * k * k = (k + 1) * (2 * (k - 1)) + 2 := by
            zify [show 1 ≤ k by omega]; ring
          calc 2 * k * (2 ^ aMain * qSub * k)
              = 2 ^ aMain * qSub * (2 * k * k) := by ring
            _ = 2 ^ aMain * qSub * ((k + 1) * (2 * (k - 1)) + 2) := by rw [hrel]
            _ = 2 ^ aMain * qSub * ((k + 1) * (2 ^ aSub * dSub) + 2) := by rw [hfacSub]
            _ = (k + 1) * (2 ^ aMain * 2 ^ aSub) * (qSub * dSub) + 2 * 2 ^ aMain * qSub := by ring
            _ = (k + 1) * Pow * (2 ^ t - 1) + 2 * 2 ^ aMain * qSub := by rw [hqs]
        have hnat_main : (k + 1) * (m * Pow * 2 ^ t) ≤ 2 * k *
            (∑ sa : BitString (ℓ - 2),
              (Finset.univ.filter fun p : BitString aMain × BitString aSub × BitString t =>
                okTuple sa p.1 p.2.1 p.2.2).card) := by
          by_cases hr0 : r₀ = 0
          · have hper : ∀ sa : BitString (ℓ - 2),
                (k + 1) * (Pow * 2 ^ t) ≤ 2 * k *
                  (Finset.univ.filter fun p : BitString aMain × BitString aSub × BitString t =>
                    okTuple sa p.1 p.2.1 p.2.2).card := by
              intro sa
              have hnotA : (true :: false :: List.ofFn sa) ∉ A := fun hmem => by
                have hXge : 1 ≤ twoLadderWtX α := twoLadderWtX_pos_of_mem A hℓ2 sa hmem
                omega
              have h1 := hcnt_br2 sa hnotA
              rw [ite_eq_left_iff.mpr fun h => absurd hr0 h] at h1
              have h2 : (k + 1) * (Pow * 2 ^ t) ≤
                  2 * k * (2 ^ aSub * qMain * (k + 1) + Pow) := by
                have hsub1 : (k + 1) * Pow * (2 ^ t - 1) + (k + 1) * Pow =
                    (k + 1) * (Pow * 2 ^ t) := by
                  have hpow1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
                  calc (k + 1) * Pow * (2 ^ t - 1) + (k + 1) * Pow
                      = (k + 1) * Pow * ((2 ^ t - 1) + 1) := by ring
                    _ = (k + 1) * Pow * 2 ^ t := by rw [Nat.sub_add_cancel hpow1]
                    _ = (k + 1) * (Pow * 2 ^ t) := by ring
                rw [Nat.mul_add, hbr2_id, ← hsub1]
                exact Nat.add_le_add_left (Nat.mul_le_mul_right Pow (by omega)) _
              exact h2.trans (Nat.mul_le_mul_left (2 * k) h1)
            rw [Finset.mul_sum]
            calc (k + 1) * (m * Pow * 2 ^ t)
                = ∑ _ : BitString (ℓ - 2), (k + 1) * (Pow * 2 ^ t) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                    Fintype.card_bool, Fintype.card_fin, smul_eq_mul, m]; ring
              _ ≤ ∑ sa : BitString (ℓ - 2), 2 * k * _ := Finset.sum_le_sum fun sa _ => hper sa
          · -- `r₀ ≥ 1`: so `wtX ≥ 1`, hence some `sa₀` enters Branch 1!
            have hwtX1 : 1 ≤ twoLadderWtX α := by omega
            rw [twoLadderWtX_eq] at hwtX1
            obtain ⟨jX, hjX⟩ := Finset.card_pos.mp hwtX1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, α,
              sliceOfOracle_eq_true_iff] at hjX
            let sa₀ : BitString (ℓ - 2) := fun i =>
              ((natToBits ℓ jX.val).drop 2)[i.val]'(by
                rw [List.length_drop, length_natToBits]; omega)
            have hsa₀ : true :: false :: List.ofFn sa₀ = natToBits ℓ jX.val := by
              rw [natToBits_eq_cons₂ hℓ2]
              have h1 : (jX.val % 2 == 1) = true := by
                have : jX.val % 2 = 1 := by omega
                simp [this]
              have h2 : ((jX.val / 2) % 2 == 1) = false := by
                have : (jX.val / 2) % 2 = 0 := by omega
                simp [this]
              rw [h1, h2]; congr 2
              refine List.ext_getElem (by rw [List.length_ofFn, length_natToBits]) fun i hi _ => ?_
              rw [List.length_ofFn] at hi
              simp only [sa₀, List.getElem_ofFn, List.getElem_drop]
              have hcons := natToBits_eq_cons₂ (n := jX.val) hℓ2
              have : (natToBits ℓ jX.val)[2 + i]'(by rw [length_natToBits]; omega) =
                  ((jX.val % 2 == 1) :: ((jX.val / 2) % 2 == 1) ::
                    natToBits (ℓ - 2) (jX.val / 2 / 2))[2 + i]'(by
                    rw [List.length_cons, List.length_cons, length_natToBits]; omega) := by
                congr 1
              rw [this]; simp [Nat.add_comm]
            have hA_sa₀ : (true :: false :: List.ofFn sa₀) ∈ A := hsa₀.symm ▸ hjX.2
            have hbase : ∀ sa : BitString (ℓ - 2),
                (k + 1) * Pow * (2 ^ t - 1) + (if sa = sa₀ then 2 * 2 ^ aMain * qSub else 0) ≤
                  2 * k * (Finset.univ.filter fun
                    p : BitString aMain × BitString aSub × BitString t =>
                    okTuple sa p.1 p.2.1 p.2.2).card := by
              intro sa
              by_cases hsa : sa = sa₀
              · subst hsa; simp only [↓reduceIte, ← hbr1_id]
                exact Nat.mul_le_mul_left (2 * k) (hcnt_br1 sa₀ hA_sa₀)
              · simp only [hsa, ↓reduceIte, add_zero]
                by_cases hmem : (true :: false :: List.ofFn sa) ∈ A
                · calc (k + 1) * Pow * (2 ^ t - 1)
                      ≤ (k + 1) * Pow * (2 ^ t - 1) + 2 * 2 ^ aMain * qSub := Nat.le_add_right _ _
                    _ = 2 * k * (2 ^ aMain * qSub * k) := hbr1_id.symm
                    _ ≤ 2 * k * _ := Nat.mul_le_mul_left (2 * k) (hcnt_br1 sa hmem)
                · calc (k + 1) * Pow * (2 ^ t - 1)
                      = 2 * k * (2 ^ aSub * qMain * (k + 1)) := hbr2_id.symm
                    _ ≤ 2 * k * (2 ^ aSub * qMain * (k + 1) +
                        if r₀ = 0 then 2 ^ aMain * 2 ^ aSub else 0) :=
                      Nat.mul_le_mul_left (2 * k) (Nat.le_add_right _ _)
                    _ ≤ 2 * k * _ := Nat.mul_le_mul_left (2 * k) (hcnt_br2 sa hmem)
            have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (BitString (ℓ - 2))))
              fun sa _ => hbase sa
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
              ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ _) h,
              Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum] at hsum_all
            have hqSub_dom : m * ((k + 1) * Pow) ≤ 2 * 2 ^ aMain * qSub := by
              have h1 := two_pow_ge_mul_odd hk3 hℓ2 hϕ_pos
              have h2ts : 2 ^ t - 1 = dSub * qSub := by rw [Nat.mul_comm]; omega
              have h1' : (k - 1) * (k + 1) * m ≤ dSub * qSub := by
                simpa only [m, t, tLen, h2ts] using h1
              have h2 : dSub * (m * ((k + 1) * 2 ^ aSub)) ≤ dSub * (2 * qSub) := by
                calc dSub * (m * ((k + 1) * 2 ^ aSub))
                    = (2 ^ aSub * dSub) * (k + 1) * m := by ring
                  _ = (2 * (k - 1)) * (k + 1) * m := by rw [hfacSub]
                  _ = 2 * ((k - 1) * (k + 1) * m) := by ring
                  _ ≤ 2 * (dSub * qSub) := Nat.mul_le_mul_left 2 h1'
                  _ = dSub * (2 * qSub) := by ring
              have h3 : m * ((k + 1) * 2 ^ aSub) ≤ 2 * qSub :=
                Nat.le_of_mul_le_mul_left h2 hdSub_pos
              calc m * ((k + 1) * Pow) = 2 ^ aMain * (m * ((k + 1) * 2 ^ aSub)) := by
                    dsimp only [Pow]; ring
                _ ≤ 2 ^ aMain * (2 * qSub) := Nat.mul_le_mul_left _ h3
                _ = 2 * 2 ^ aMain * qSub := by ring
            have hgoal_le : (k + 1) * (m * Pow * 2 ^ t) ≤
                m * ((k + 1) * Pow * (2 ^ t - 1)) + 2 * 2 ^ aMain * qSub := by
              have hsub1 : (k + 1) * Pow * (2 ^ t - 1) + (k + 1) * Pow =
                  (k + 1) * Pow * 2 ^ t := by
                calc (k + 1) * Pow * (2 ^ t - 1) + (k + 1) * Pow
                    = (k + 1) * Pow * ((2 ^ t - 1) + 1) := by ring
                  _ = (k + 1) * Pow * 2 ^ t := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
              calc (k + 1) * (m * Pow * 2 ^ t) = m * ((k + 1) * Pow * 2 ^ t) := by ring
                _ = m * ((k + 1) * Pow * (2 ^ t - 1) + (k + 1) * Pow) := by rw [hsub1]
                _ = m * ((k + 1) * Pow * (2 ^ t - 1)) + m * ((k + 1) * Pow) := by ring
                _ ≤ m * ((k + 1) * Pow * (2 ^ t - 1)) + 2 * 2 ^ aMain * qSub :=
                    Nat.add_le_add_left hqSub_dom _
            exact hgoal_le.trans (by simpa only [m] using hsum_all)
        -- Convert pure-ℕ inequality to real `DecidesBPPNP`.
        rw [hacc_split]
        generalize hS_eq : (∑ sa : BitString (ℓ - 2),
            (Finset.univ.filter fun p : BitString aMain × BitString aSub × BitString t =>
              okTuple sa p.1 p.2.1 p.2.2).card) = S at hnat_main ⊢
        have h2r : (2 : ℝ) ^ (r.eval ℓ) = 4 * (m : ℝ) * (Pow : ℝ) * (2 : ℝ) ^ t := by
          rw [hr_eq]; dsimp only [m, Pow]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
            Nat.cast_pow, Nat.cast_ofNat]
          simp only [pow_add]; ring
        have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcoef : ((1 : ℝ) / 2 + 1 / 2 * (1 / (k : ℝ))) = ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
          field_simp [ne_of_gt hk_posR]
        have hnatR : ((k : ℝ) + 1) * ((m : ℝ) * (Pow : ℝ) * (2 : ℝ) ^ t) ≤
            (2 * (k : ℝ)) * (S : ℝ) := by exact_mod_cast hnat_main
        change ((1 : ℝ) / 2 + 1 / 2 * (1 / (k : ℝ))) * (2 : ℝ) ^ (r.eval ℓ) ≤ ((4 * S : ℕ) : ℝ)
        rw [hcoef, h2r, show ((4 * S : ℕ) : ℝ) = 4 * (S : ℝ) by push_cast; ring,
          div_mul_eq_mul_div, div_le_iff₀ (show (0 : ℝ) < 2 * (k : ℝ) by linarith)]
        linarith

/-! ### Theorem 1(iv): Relativized Oracle Separation -/

/-- **Theorem 1(iv) (Relativized Oracle Separation)** (Watson, ICALP 2019):
for all integers `1 ≤ q ≤ k` (in particular, all odd `q`), there exists an oracle `A` such that
`BPP_{1/k}^{NP[1], A} ⊈ BPP_{>q/k}^{NP||[q], A}`. -/
theorem theorem1_iv_relativized {q k : ℕ} (hq1 : 1 ≤ q) (hqk : q ≤ k) :
    ∃ A : Set (List Bool),
      ¬ (BPPNPWithOracle A 1 (fun _ => 1 / (k : ℝ)) ⊆
        BPPNPAboveWithOracle A q ((q : ℝ) / (k : ℝ))) := by
  by_cases hqeq : q = k
  · subst hqeq
    refine ⟨∅, fun hsub => ?_⟩
    have hmem : (∅ : Set (List Bool)) ∈ BPPNPWithOracle ∅ 1 (fun _ => 1 / (q : ℝ)) := by
      refine BPPNPWithOracle_mono (fun _ => ?_) (empty_mem_BPPNPWithOracle ∅ 1)
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      rw [div_le_one (by linarith)]; linarith
    have habove := hsub hmem
    have hdiv1 : (q : ℝ) / (q : ℝ) = 1 := div_self (by positivity)
    rw [hdiv1, BPPNPAboveWithOracle_one_eq_empty] at habove
    exact habove
  · have hqlt : q < k := lt_of_le_of_ne hqk hqeq
    have hk2 : 2 ≤ k := by omega
    obtain ⟨A, hAdom, hnotAbove⟩ := exists_oracle_not_mem_BPPNPAbove (q := q)
      (ε := (q : ℝ) / (k : ℝ)) (twoLadderFn k) (fun ℓ => twoLadderDefault (2 ^ ℓ))
      (fun ℓ => twoLadderDefault_mem_dom (by omega) Nat.one_le_two_pow)
      fun P cAdv N₀ => by
        obtain ⟨ℓ, hℓge, hℓgt⟩ := exists_large_two_pow_gt_poly P
          (40 * (k + 1) * (q + 2)) cAdv (max (max N₀ 2) (16 * (k + 1) ^ 2))
        have h2ge : ℓ ≤ 2 ^ ℓ := le_of_lt Nat.lt_two_pow_self
        have hn0 : N₀ ≤ ℓ := (le_max_left _ _).trans ((le_max_left _ _).trans hℓge)
        have hℓ2 : 2 ≤ ℓ := (le_max_right _ _).trans ((le_max_left _ _).trans hℓge)
        have hN16 : 16 * (k + 1) ^ 2 ≤ 2 ^ ℓ := ((le_max_right _ _).trans hℓge).trans h2ge
        refine ⟨ℓ, hn0, fun T hTcost hTcomp => ?_⟩
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hδpos : (0 : ℝ) < ((ℓ : ℝ) ^ cAdv)⁻¹ := by positivity
        have hlb := twoLadder_lb hq1 hqlt hδpos hN16 T hTcomp
        have hpos : (0 : ℝ) < (ℓ : ℝ) ^ cAdv := by positivity
        have hmul := mul_le_mul_of_nonneg_right hlb (le_of_lt hpos)
        rw [mul_comm (((ℓ : ℝ) ^ cAdv)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos),
          mul_one] at hmul
        have hle_nat : 2 ^ ℓ ≤ 40 * (k + 1) * (q + 2) * T.cost * ℓ ^ cAdv := by exact_mod_cast hmul
        have hle_big : 40 * (k + 1) * (q + 2) * T.cost * ℓ ^ cAdv ≤
            40 * (k + 1) * (q + 2) * (P.eval ℓ + 1) * (ℓ ^ cAdv + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (hTcost.trans (Nat.le_succ _))) (Nat.le_succ _)
        omega
    by_cases hk2eq : k = 2
    · subst hk2eq
      have hhalf : (fun _ : ℕ => (1 : ℝ) / ((2 : ℕ) : ℝ)) = fun _ => 1 / 2 := by
        funext _; norm_num
      refine ⟨A, fun hsub => ?_⟩
      rw [hhalf] at hsub
      exact hnotAbove (hsub (unarySliceLang_twoLadder2_mem_BPPNP A hAdom))
    · have hk3 : 3 ≤ k := by omega
      exact ⟨A, fun hsub =>
        hnotAbove (hsub (unarySliceLang_twoLadder_mem_BPPNP hk3 A hAdom))⟩

end

end Papers.lipics_icalp_2019_96

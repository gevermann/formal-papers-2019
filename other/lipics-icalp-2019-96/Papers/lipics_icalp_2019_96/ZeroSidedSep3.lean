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

public import Papers.lipics_icalp_2019_96.ZeroSidedSep3LB
public import Papers.lipics_icalp_2019_96.ZeroSidedSep2
public import Papers.lipics_icalp_2019_96.OneAndZeroSep4
public import Papers.lipics_icalp_2019_96.PrefixWeightOracle
public import Papers.lipics_icalp_2019_96.OracleLifting

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Zero-Sided Separation for `k = 1, 3` and Unified Theorem 2(iii)

Relativized `ZPP_{1/3}^{NP[1], A}` upper bound and oracle separation for `k = 3`, together with
the `k = 1` separation and the unified **Theorem 2(iii)** covering all `k ∈ {1, 2, 3, 4}` in
Watson (ICALP 2019): `ZPP_{1/k}^{NP[1]} ⊈ ZPP_{>1/k}^{NP[1]}`.

## Main results

* `Papers.«lipics-icalp-2019-96».unarySliceLang_zpp3_mem_ZPPNP`: relativized
  `ZPP_{1/3}^{NP[1], A}` upper bound for `unarySliceLang A zpp3Fn`.
* `Papers.«lipics-icalp-2019-96».theorem2_iii_k3_relativized`: oracle separation for `k = 3`.
* `Papers.«lipics-icalp-2019-96».theorem2_iii_k1_relativized`: oracle separation for `k = 1`.
* `Papers.«lipics-icalp-2019-96».theorem2_iii_relativized`: unified relativized separation
  for all `1 ≤ k ≤ 4`.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped BigOperators

public section

/-! ### Bit-Encoding Bridge Lemmas for `zpp3Fn` -/

private theorem lsbToNat_append (u v : List Bool) :
    lsbToNat (u ++ v) = lsbToNat u + 2 ^ u.length * lsbToNat v := by
  induction u with
  | nil => simp [lsbToNat_nil]
  | cons b u ih => simp [lsbToNat_cons, ih, pow_succ]; ring

private theorem lsbToNat_replicate_false (n : ℕ) : lsbToNat (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, lsbToNat_cons, ih]

private theorem z3_tag0_word_eq {ℓ : ℕ} (hℓ : 12 ≤ ℓ) (s : BitString (z3B ℓ)) :
    natToBits ℓ (z3Tag0Idx (2 ^ ℓ) (by rw [Nat.log_pow (by decide)]; exact hℓ)
      ⟨lsbToNat (List.ofFn s), by
        have := lsbToNat_lt (List.ofFn s)
        rw [List.length_ofFn] at this
        simpa [Nat.log_pow (by decide : 1 < 2) ℓ, z3M_eq_pow] using this⟩).val =
      false :: false :: List.ofFn s ++ List.replicate (z3A ℓ) false := by
  have ⟨hsum, _, _, _, _, _, _, _⟩ := z3_param_facts hℓ
  have hlog : Nat.log 2 (2 ^ ℓ) = ℓ := Nat.log_pow (by decide) ℓ
  have hval : (z3Tag0Idx (2 ^ ℓ) (by rw [hlog]; exact hℓ)
      ⟨lsbToNat (List.ofFn s), by
        have := lsbToNat_lt (List.ofFn s)
        rw [List.length_ofFn] at this
        simpa [hlog, z3M_eq_pow] using this⟩).val = 4 * lsbToNat (List.ofFn s) := by
    simp [z3Tag0Idx_val]
  rw [hval]
  have hlen : (false :: false :: List.ofFn s ++ List.replicate (z3A ℓ) false).length = ℓ := by
    simp only [List.length_cons, List.length_append, List.length_ofFn, List.length_replicate]
    omega
  have hlsb : lsbToNat (false :: false :: List.ofFn s ++ List.replicate (z3A ℓ) false) =
      4 * lsbToNat (List.ofFn s) := by
    change lsbToNat (false :: false :: (List.ofFn s ++ List.replicate (z3A ℓ) false)) = _
    rw [lsbToNat_cons, lsbToNat_cons, lsbToNat_append, lsbToNat_replicate_false]
    simp; ring
  have hnb := natToBits_lsbToNat (false :: false :: List.ofFn s ++ List.replicate (z3A ℓ) false)
  rw [hlen, hlsb] at hnb; exact hnb

private theorem z3_tag1_word_eq {ℓ : ℕ} (hℓ : 12 ≤ ℓ) (s : BitString (z3B ℓ)) :
    natToBits ℓ (z3Tag1Idx (2 ^ ℓ) (by rw [Nat.log_pow (by decide)]; exact hℓ)
      ⟨lsbToNat (List.ofFn s), by
        have := lsbToNat_lt (List.ofFn s)
        rw [List.length_ofFn] at this
        simpa [Nat.log_pow (by decide : 1 < 2) ℓ, z3M_eq_pow] using this⟩).val =
      true :: false :: List.ofFn s ++ List.replicate (z3A ℓ) false := by
  have ⟨hsum, _, _, _, _, _, _, _⟩ := z3_param_facts hℓ
  have hlog : Nat.log 2 (2 ^ ℓ) = ℓ := Nat.log_pow (by decide) ℓ
  have hval : (z3Tag1Idx (2 ^ ℓ) (by rw [hlog]; exact hℓ)
      ⟨lsbToNat (List.ofFn s), by
        have := lsbToNat_lt (List.ofFn s)
        rw [List.length_ofFn] at this
        simpa [hlog, z3M_eq_pow] using this⟩).val = 1 + 4 * lsbToNat (List.ofFn s) := by
    simp [z3Tag1Idx_val]
  rw [hval]
  have hlen : (true :: false :: List.ofFn s ++ List.replicate (z3A ℓ) false).length = ℓ := by
    simp only [List.length_cons, List.length_append, List.length_ofFn, List.length_replicate]
    omega
  have hlsb : lsbToNat (true :: false :: List.ofFn s ++ List.replicate (z3A ℓ) false) =
      1 + 4 * lsbToNat (List.ofFn s) := by
    change lsbToNat (true :: false :: (List.ofFn s ++ List.replicate (z3A ℓ) false)) = _
    rw [lsbToNat_cons, lsbToNat_cons, lsbToNat_append, lsbToNat_replicate_false]
    simp; ring
  have hnb := natToBits_lsbToNat (true :: false :: List.ofFn s ++ List.replicate (z3A ℓ) false)
  rw [hlen, hlsb] at hnb; exact hnb

private theorem z3_prefixCountGe_iff (A : Set (List Bool)) {ℓ : ℕ} (hℓ : 12 ≤ ℓ)
    (s : BitString (z3B ℓ)) :
    prefixCountGe A ℓ (false :: true :: List.ofFn s) 1 ↔
      1 ≤ z3PayWt (2 ^ ℓ) (by rw [Nat.log_pow (by decide)]; exact hℓ) (sliceOfOracle A ℓ)
        ⟨lsbToNat (List.ofFn s), by
          have := lsbToNat_lt (List.ofFn s)
          rw [List.length_ofFn] at this
          simpa [Nat.log_pow (by decide : 1 < 2) ℓ, z3M_eq_pow] using this⟩ := by
  classical
  have hlog : Nat.log 2 (2 ^ ℓ) = ℓ := Nat.log_pow (by decide) ℓ
  have hℓ' : 12 ≤ Nat.log 2 (2 ^ ℓ) := by rw [hlog]; exact hℓ
  have ⟨hsum, hprod, _, _, _, _, _, _⟩ := z3_param_facts hℓ
  let i : Fin (z3M (Nat.log 2 (2 ^ ℓ))) := ⟨lsbToNat (List.ofFn s), by
    have := lsbToNat_lt (List.ofFn s)
    rw [List.length_ofFn] at this
    simpa [hlog, z3M_eq_pow] using this⟩
  rw [prefixCountGe_iff, z3PayWt_eq_card]
  suffices hcard :
      (Finset.univ.filter fun j : Fin (2 ^ ℓ) =>
        (false :: true :: List.ofFn s) <+: natToBits ℓ j.val ∧ natToBits ℓ j.val ∈ A).card =
      (Finset.univ.filter fun k : Fin (z3S (Nat.log 2 (2 ^ ℓ))) =>
        sliceOfOracle A ℓ (z3PayIdx (2 ^ ℓ) hℓ' i k) = true).card by
    rw [hcard]
  have hm_eq : z3M (Nat.log 2 (2 ^ ℓ)) = z3M ℓ := by rw [hlog]
  have hs_eq : z3S (Nat.log 2 (2 ^ ℓ)) = z3S ℓ := by rw [hlog]
  have h4ms : 4 * (z3M ℓ * z3S ℓ) = 2 ^ ℓ := by rw [← mul_assoc]; exact hprod
  have hnat_pay : ∀ k : Fin (z3S (Nat.log 2 (2 ^ ℓ))),
      natToBits ℓ (z3PayIdx (2 ^ ℓ) hℓ' i k).val =
        false :: true :: List.ofFn s ++ natToBits (z3A ℓ) k.val := by
    intro k
    have hklt : k.val < 2 ^ z3A ℓ := lt_of_lt_of_eq k.isLt hs_eq
    have hlen : (false :: true :: List.ofFn s ++ natToBits (z3A ℓ) k.val).length = ℓ := by
      simp only [List.length_cons, List.length_append, List.length_ofFn, length_natToBits]
      omega
    have hlsb : lsbToNat (false :: true :: List.ofFn s ++ natToBits (z3A ℓ) k.val) =
        (z3PayIdx (2 ^ ℓ) hℓ' i k).val := by
      change lsbToNat (false :: true :: (List.ofFn s ++ natToBits (z3A ℓ) k.val)) = _
      rw [z3PayIdx_val]
      simp only [lsbToNat_cons, Bool.false_eq_true, ↓reduceIte, lsbToNat_append, List.length_ofFn,
        lsbToNat_natToBits hklt, i, hlog, z3M_eq_pow]
      ring
    have hnb := natToBits_lsbToNat (false :: true :: List.ofFn s ++ natToBits (z3A ℓ) k.val)
    rw [hlen, hlsb] at hnb; exact hnb
  refine Finset.card_bij
    (fun j _ => ⟨(j.val / 4) / z3M (Nat.log 2 (2 ^ ℓ)), by
      rw [hm_eq, hs_eq]
      have hlt : j.val / 4 < z3M ℓ * z3S ℓ := by have := j.isLt; omega
      exact Nat.div_lt_of_lt_mul hlt⟩)
    (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ h => ?_) (fun k hk => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨hpref, hA⟩ := hj
    have hnat_j : natToBits ℓ j.val =
        (false :: true :: List.ofFn s) ++ (natToBits ℓ j.val).drop (2 + z3B ℓ) := by
      obtain ⟨rest, hrest⟩ := hpref
      have hlen_p : (false :: true :: List.ofFn s).length = 2 + z3B ℓ := by simp; omega
      rw [← hrest, List.drop_left' hlen_p]
    have hj_val : j.val =
        2 + 4 * (lsbToNat (List.ofFn s) +
          z3M ℓ * lsbToNat ((natToBits ℓ j.val).drop (2 + z3B ℓ))) := by
      have h1 := lsbToNat_natToBits j.isLt
      rw [hnat_j] at h1
      change lsbToNat (false :: true :: (List.ofFn s ++ (natToBits ℓ j.val).drop (2 + z3B ℓ))) =
        j.val at h1
      simp only [lsbToNat_cons, Bool.false_eq_true, ↓reduceIte, lsbToNat_append,
        List.length_ofFn] at h1
      rw [z3M_eq_pow]; omega
    have hdiv_eq : (j.val / 4) / z3M (Nat.log 2 (2 ^ ℓ)) =
        lsbToNat ((natToBits ℓ j.val).drop (2 + z3B ℓ)) := by
      rw [hm_eq]; conv_lhs => rw [hj_val]
      have h4 : (2 + 4 * (lsbToNat (List.ofFn s) +
          z3M ℓ * lsbToNat ((natToBits ℓ j.val).drop (2 + z3B ℓ)))) / 4 =
          lsbToNat (List.ofFn s) + z3M ℓ * lsbToNat ((natToBits ℓ j.val).drop (2 + z3B ℓ)) := by
        omega
      rw [h4, Nat.add_mul_div_left _ _ (show 0 < z3M ℓ from Nat.two_pow_pos _),
        Nat.div_eq_of_lt (by
          rw [z3M_eq_pow]; have := lsbToNat_lt (List.ofFn s); rwa [List.length_ofFn] at this),
        zero_add]
    have hidx_eq : z3PayIdx (2 ^ ℓ) hℓ' i
        ⟨(j.val / 4) / z3M (Nat.log 2 (2 ^ ℓ)), by
          rw [hm_eq, hs_eq]
          have hlt : j.val / 4 < z3M ℓ * z3S ℓ := by have := j.isLt; omega
          exact Nat.div_lt_of_lt_mul hlt⟩ = j := by
      apply Fin.ext; rw [z3PayIdx_val]; dsimp only [i]
      rw [hdiv_eq, hm_eq, ← hj_val]
    rw [hidx_eq, sliceOfOracle_eq_true_iff]; exact hA
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have hj_mod : ∀ j : Fin (2 ^ ℓ), (false :: true :: List.ofFn s) <+: natToBits ℓ j.val →
        j.val % 4 = 2 ∧ (j.val / 4) % z3M (Nat.log 2 (2 ^ ℓ)) = lsbToNat (List.ofFn s) := by
      intro j hpref
      obtain ⟨rest, hrest⟩ := hpref
      have h1 := lsbToNat_natToBits j.isLt
      rw [← hrest] at h1
      change lsbToNat (false :: true :: (List.ofFn s ++ rest)) = j.val at h1
      simp only [lsbToNat_cons, Bool.false_eq_true, ↓reduceIte, lsbToNat_append,
        List.length_ofFn] at h1
      refine ⟨by omega, ?_⟩
      rw [hm_eq]
      have h4 : j.val / 4 = lsbToNat (List.ofFn s) + z3M ℓ * lsbToNat rest := by
        rw [z3M_eq_pow]; omega
      rw [h4, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by have := lsbToNat_lt (List.ofFn s); rwa [List.length_ofFn] at this)]
    have ⟨hm1, hr1⟩ := hj_mod j₁ hj₁.1
    have ⟨hm2, hr2⟩ := hj_mod j₂ hj₂.1
    have hq := congrArg Fin.val h; dsimp only at hq
    have hdm1 := Nat.mod_add_div (j₁.val / 4) (z3M (Nat.log 2 (2 ^ ℓ)))
    have hdm2 := Nat.mod_add_div (j₂.val / 4) (z3M (Nat.log 2 (2 ^ ℓ)))
    rw [hq, hr1] at hdm1; rw [hr2] at hdm2
    exact Fin.ext (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceOfOracle_eq_true_iff] at hk
    refine ⟨z3PayIdx (2 ^ ℓ) hℓ' i k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hk⟩
      rw [hnat_pay k]
      exact ⟨natToBits (z3A ℓ) k.val, by simp⟩
    · apply Fin.ext; dsimp only; rw [z3PayIdx_val]; dsimp only [i]
      have hdiv4 : (2 + 4 * (lsbToNat (List.ofFn s) + z3M (Nat.log 2 (2 ^ ℓ)) * k.val)) / 4 =
          lsbToNat (List.ofFn s) + z3M (Nat.log 2 (2 ^ ℓ)) * k.val := by omega
      rw [hdiv4, Nat.add_mul_div_left _ _ (by rw [hm_eq]; exact Nat.two_pow_pos _),
        Nat.div_eq_of_lt i.isLt, zero_add]

/-! ### Relativized `ZPP_{1/3}^{NP[1], A}` Upper Bound (`k = 3`) -/

/-- Relativized `ZPP_{1/3}^{NP[1], A}` upper bound for `unarySliceLang A zpp3Fn`. -/
theorem unarySliceLang_zpp3_mem_ZPPNP (A : Set (List Bool))
    (hA : ∀ ℓ : ℕ, sliceOfOracle A ℓ ∈ (zpp3Fn (2 ^ ℓ)).dom) :
    unarySliceLang A zpp3Fn ∈ ZPPNPWithOracle A 1 (fun _ => 1 / 3) := by
  classical
  rw [mem_ZPPNPWithOracle_iff]
  let r : Polynomial ℕ := Polynomial.X
  let L' : Set (List Bool) := prefixWeightNP A 1
  have hL' : L' ∈ NPWithOracle A encBits := prefixWeightNP_mem_NPWithOracle A 1
  let iBits (p : List Bool × List Bool) : List Bool := List.take (p.1.length / 2) p.2
  let tail0 (p : List Bool × List Bool) : List Bool :=
    iBits p ++ List.replicate (p.1.length - 2 - p.1.length / 2) false
  let wTag0 (p : List Bool × List Bool) : List Bool := false :: false :: tail0 p
  let wTag1 (p : List Bool × List Bool) : List Bool := true :: false :: tail0 p
  let post (inp : (List Bool × List Bool) × (Bool × Bool)) : QueryPlan 1 (Option Bool) :=
    let x := inp.1.1
    let t0 := inp.2.1
    let t1 := inp.2.2
    if x != List.replicate x.length true then (fun _ => [], fun _ => some false)
    else if x.length - 11 == 0 then (fun _ => [], fun _ => some false)
    else
      let c : PrefixClause := ((false :: true :: iBits inp.1, 1), ([], 0))
      (fun _ => encPrefixWeightQuery (x, c, c),
       fun ans =>
         if t1 then (if ans 0 then some false else none)
         else if t0 then (if ans 0 then none else some true)
         else (if ans 0 then none else some false))
  let M : List Bool × List Bool → QueryPlan 1 (Option Bool) := fun p =>
    post (p, (decide (wTag0 p ∈ A), decide (wTag1 p ∈ A)))
  have hM : ComputableInPolyTimeWithOracle A M
      (encPair encBits encBits) (encQueryPlan 1 (encOption encBool)) := by
    have hp1 : ComputableInPolyTime Prod.fst (encPair encBits encBits) encBits :=
      ComputableInPolyTime.fst _ _
    have hp2 : ComputableInPolyTime Prod.snd (encPair encBits encBits) encBits :=
      ComputableInPolyTime.snd _ _
    have hxlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary := ComputableInPolyTime.length_bits.comp hp1
    have hb : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length / 2)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.unary_div_const 2).comp hxlen
    have ha : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.1.length - 2 - p.1.length / 2)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_sub' hxlen (ComputableInPolyTime.const 2)) hb
    have hiB : ComputableInPolyTime iBits (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hp2 hb
    have htail : ComputableInPolyTime tail0 (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend hiB ((ComputableInPolyTime.bitsReplicate false).comp ha)
    have hwTag0 : ComputableInPolyTime wTag0 (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false, false]) htail
    have hwTag1 : ComputableInPolyTime wTag1 (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true, false]) htail
    have hbit0 : ComputableInPolyTimeWithOracle A
        (fun p : List Bool × List Bool => decide (wTag0 p ∈ A))
        (encPair encBits encBits) encBool :=
      (computableInPolyTimeWithOracle_mem A).preprocess hwTag0
    have hbit1 : ComputableInPolyTimeWithOracle A
        (fun p : List Bool × List Bool => decide (wTag1 p ∈ A))
        (encPair encBits encBits) encBool :=
      (computableInPolyTimeWithOracle_mem A).preprocess hwTag1
    let encIn := encPair (encPair encBits encBits) (encPair encBool encBool)
    have hpost : ComputableInPolyTime post encIn (encQueryPlan 1 (encOption encBool)) := by
      have hfst : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × (Bool × Bool) => inp.1)
          encIn (encPair encBits encBits) := ComputableInPolyTime.fst _ _
      have hsnd : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × (Bool × Bool) => inp.2)
          encIn (encPair encBool encBool) := ComputableInPolyTime.snd _ _
      have ht0 : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × (Bool × Bool) => inp.2.1)
          encIn encBool := (ComputableInPolyTime.fst _ _).comp hsnd
      have ht1 : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × (Bool × Bool) => inp.2.2)
          encIn encBool := (ComputableInPolyTime.snd _ _).comp hsnd
      have hx : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × (Bool × Bool) => inp.1.1)
          encIn encBits := hp1.comp hfst
      have hxl : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × (Bool × Bool) => inp.1.1.length)
          encIn encUnary := hxlen.comp hfst
      have hiBin : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × (Bool × Bool) => iBits inp.1)
          encIn encBits := hiB.comp hfst
      have hne_rep : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × (Bool × Bool) =>
            inp.1.1 != List.replicate inp.1.1.length true) encIn encBool :=
        ComputableInPolyTime.bne hx ((ComputableInPolyTime.bitsReplicate true).comp hxl)
      have hlt12 : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × (Bool × Bool) => inp.1.1.length - 11 == 0)
          encIn encBool :=
        ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.unary_sub' hxl (ComputableInPolyTime.const 11))
          (ComputableInPolyTime.const 0)
      have hclause : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × (Bool × Bool) =>
            (((false :: true :: iBits inp.1, (1 : ℕ)),
              (([] : List Bool), (0 : ℕ))) : PrefixClause))
          encIn encPrefixClause :=
        ((ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false, true]) hiBin).prod
          (ComputableInPolyTime.const 1)).prod
          ((ComputableInPolyTime.const ([] : List Bool)).prod (ComputableInPolyTime.const 0))
      have hq : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × (Bool × Bool) =>
            let c : PrefixClause := ((false :: true :: iBits inp.1, 1), ([], 0))
            encPrefixWeightQuery (inp.1.1, c, c)) encIn encBits :=
        ComputableInPolyTime.encoding_comp (hx.prod (hclause.prod hclause))
      have hmain : ComputableInPolyTime
          (fun inp : (List Bool × List Bool) × (Bool × Bool) =>
            let c : PrefixClause := ((false :: true :: iBits inp.1, 1), ([], 0))
            ((fun _ : Fin 1 => encPrefixWeightQuery (inp.1.1, c, c),
              fun ans : Fin 1 → Bool =>
                if inp.2.2 then (if ans 0 then some false else none)
                else if inp.2.1 then (if ans 0 then none else some true)
                else (if ans 0 then none else some false)) :
              QueryPlan 1 (Option Bool))) encIn (encQueryPlan 1 (encOption encBool)) := by
        refine (ComputableInPolyTime.pi fun _ => hq).prod ?_
        have heq :
            (fun inp : (List Bool × List Bool) × (Bool × Bool) =>
              if inp.2.2 then (fun ans : Fin 1 → Bool => if ans 0 then some false else none)
              else if inp.2.1 then (fun ans : Fin 1 → Bool => if ans 0 then none else some true)
              else (fun ans : Fin 1 → Bool => if ans 0 then none else some false)) =
            (fun inp : (List Bool × List Bool) × (Bool × Bool) =>
              fun ans : Fin 1 → Bool =>
                if inp.2.2 then (if ans 0 then some false else none)
                else if inp.2.1 then (if ans 0 then none else some true)
                else (if ans 0 then none else some false)) := by
          funext inp ans; cases inp.2.2 <;> cases inp.2.1 <;> rfl
        exact heq ▸ ComputableInPolyTime.ite' ht1
          (ComputableInPolyTime.const (fun ans : Fin 1 → Bool =>
            if ans 0 then some false else none))
          (ComputableInPolyTime.ite' ht0
            (ComputableInPolyTime.const (fun ans : Fin 1 → Bool =>
              if ans 0 then none else some true))
            (ComputableInPolyTime.const (fun ans : Fin 1 → Bool =>
              if ans 0 then none else some false)))
      exact ComputableInPolyTime.ite' hne_rep
        (ComputableInPolyTime.const (fun _ => [], fun _ => some false))
        (ComputableInPolyTime.ite' hlt12
          (ComputableInPolyTime.const (fun _ => [], fun _ => some false)) hmain)
    exact (hpost.computableInPolyTimeWithOracle A).comp_with (hbit0.prod hbit1)
  refine ⟨r, M, L', hM, hL', fun x => ?_⟩
  by_cases hrep : x = List.replicate x.length true
  · by_cases h12 : 12 ≤ x.length
    · let ℓ := x.length
      have hx_eq : x = List.replicate ℓ true := hrep
      have hlog : Nat.log 2 (2 ^ ℓ) = ℓ := Nat.log_pow (by decide) ℓ
      have hℓ' : 12 ≤ Nat.log 2 (2 ^ ℓ) := by rw [hlog]; exact h12
      let α := sliceOfOracle A ℓ
      have hdom : α ∈ (zpp3Fn (2 ^ ℓ)).dom := hA ℓ
      rw [mem_zpp3Fn_dom_iff hℓ'] at hdom
      have hmemL : x ∈ unarySliceLang A zpp3Fn ↔ (zpp3Fn (2 ^ ℓ)).val α = true := by
        conv_lhs => rw [hx_eq]
        exact replicate_mem_unarySliceLang_iff A zpp3Fn ℓ
      have hne_rep : (x != List.replicate x.length true) = false := bne_eq_false_iff_eq.mpr hx_eq
      have hlt12 : (x.length - 11 == 0) = false := beq_false_of_ne (by omega)
      have hr_eq : r.eval ℓ = ℓ := by simp [r]
      have hsplit_le : z3B ℓ ≤ ℓ := by rw [z3B_eq]; omega
      let split : BitString (r.eval ℓ) ≃ BitString (z3B ℓ) × BitString (ℓ - z3B ℓ) :=
        { toFun := fun s =>
            (fun j => s ⟨j.val, by rw [hr_eq]; have := j.isLt; omega⟩,
             fun j => s ⟨z3B ℓ + j.val, by rw [hr_eq]; have := j.isLt; omega⟩)
          invFun := fun ⟨s₁, s₂⟩ j =>
            if hj : j.val < z3B ℓ then s₁ ⟨j.val, hj⟩
            else s₂ ⟨j.val - z3B ℓ, by
              have hlt := lt_of_lt_of_eq j.isLt hr_eq; omega⟩
          left_inv := fun s => by
            funext j; dsimp only; split_ifs with hj
            · rfl
            · congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun ⟨s₁, s₂⟩ => by
            refine Prod.ext (by funext j; simp [j.isLt]) (by
              funext j; dsimp only
              have hnot : ¬ (z3B ℓ + j.val < z3B ℓ) := by omega
              simp [hnot]) }
      have hiBits_eq : ∀ s : BitString (r.eval ℓ),
          iBits (x, List.ofFn s) = List.ofFn (split s).1 := by
        intro s
        refine List.ext_getElem ?_ fun k hk _ => by dsimp only [iBits, split]; simp
        simp only [iBits, List.length_take, List.length_ofFn, ℓ, hr_eq, z3B_eq]; omega
      let idxOf (s₁ : BitString (z3B ℓ)) : Fin (z3M (Nat.log 2 (2 ^ ℓ))) :=
        ⟨lsbToNat (List.ofFn s₁), by
          have := lsbToNat_lt (List.ofFn s₁)
          rw [List.length_ofFn] at this
          simpa [hlog, z3M_eq_pow] using this⟩
      have hev_s : ∀ s : BitString (r.eval ℓ),
          evalQueryPlan L' (M (x, List.ofFn s)) =
            let tg := z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1)
            let pw := decide (1 ≤ z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1))
            if tg = 0 then (if pw then none else some false)
            else if tg = 1 then (if pw then none else some true)
            else (if pw then some false else none) := by
        intro s
        have ht0_iff : wTag0 (x, List.ofFn s) ∈ A ↔
            α (z3Tag0Idx (2 ^ ℓ) hℓ' (idxOf (split s).1)) = true := by
          have hw : wTag0 (x, List.ofFn s) =
              natToBits ℓ (z3Tag0Idx (2 ^ ℓ) hℓ' (idxOf (split s).1)).val := by
            dsimp only [wTag0, tail0]; rw [hiBits_eq s]
            exact (z3_tag0_word_eq h12 (split s).1).symm
          rw [hw, ← sliceOfOracle_eq_true_iff A ℓ]
        have ht1_iff : wTag1 (x, List.ofFn s) ∈ A ↔
            α (z3Tag1Idx (2 ^ ℓ) hℓ' (idxOf (split s).1)) = true := by
          have hw : wTag1 (x, List.ofFn s) =
              natToBits ℓ (z3Tag1Idx (2 ^ ℓ) hℓ' (idxOf (split s).1)).val := by
            dsimp only [wTag1, tail0]; rw [hiBits_eq s]
            exact (z3_tag1_word_eq h12 (split s).1).symm
          rw [hw, ← sliceOfOracle_eq_true_iff A ℓ]
        have hq_iff :
            encPrefixWeightQuery (x, ((false :: true :: List.ofFn (split s).1, 1), ([], 0)),
              ((false :: true :: List.ofFn (split s).1, 1), ([], 0))) ∈ L' ↔
              1 ≤ z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1) := by
          rw [encPrefixWeightQuery_mem_prefixWeightNP_iff, prefixWeightHolds_iff, or_self,
            prefixClauseHolds_iff]
          change (1 ≤ 1 ∧ 0 ≤ 1 ∧ prefixCountGe A ℓ (false :: true :: List.ofFn (split s).1) 1 ∧
            prefixCountGe A ℓ [] 0) ↔ _
          rw [z3_prefixCountGe_iff A h12 (split s).1]
          exact ⟨fun h => h.2.2.1, fun h => ⟨le_rfl, Nat.zero_le 1, h, prefixCountGe_zero A ℓ []⟩⟩
        simp only [M, post, hne_rep, hlt12, Bool.false_eq_true, ↓reduceIte, hiBits_eq s,
          evalQueryPlan_eq L']
        have hdec_q : decide (encPrefixWeightQuery (x,
            ((false :: true :: List.ofFn (split s).1, 1), ([], 0)),
            ((false :: true :: List.ofFn (split s).1, 1), ([], 0))) ∈ L') =
            decide (1 ≤ z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1)) :=
          Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, decide_eq_true_eq, hq_iff])
        have hdec_t0 : decide (wTag0 (x, List.ofFn s) ∈ A) =
            α (z3Tag0Idx (2 ^ ℓ) hℓ' (idxOf (split s).1)) :=
          Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, ht0_iff])
        have hdec_t1 : decide (wTag1 (x, List.ofFn s) ∈ A) =
            α (z3Tag1Idx (2 ^ ℓ) hℓ' (idxOf (split s).1)) :=
          Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, ht1_iff])
        simp only [hdec_q, hdec_t0, hdec_t1, z3Tag_eq]
        by_cases h1 : α (z3Tag1Idx (2 ^ ℓ) hℓ' (idxOf (split s).1)) = true
        · simp [h1]
        · by_cases h0 : α (z3Tag0Idx (2 ^ ℓ) hℓ' (idxOf (split s).1)) = true <;> simp [h1, h0]
      have hcard_of_good : ∀ (G : Finset (Fin (z3M (Nat.log 2 (2 ^ ℓ))))),
          (∀ i ∈ G, ∀ s₁ : BitString (z3B ℓ), idxOf s₁ = i →
            ∀ s₂ : BitString (ℓ - z3B ℓ),
              (evalQueryPlan L' (M (x, List.ofFn (split.symm (s₁, s₂))))).isSome = true) →
          2 ^ (ℓ - z3B ℓ) * G.card ≤
            acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval ℓ) := by
        intro G hG
        rw [acceptCount]
        have hbij_le :
            (G ×ˢ (Finset.univ : Finset (BitString (ℓ - z3B ℓ)))).card ≤
            (Finset.univ.filter fun s : BitString (r.eval ℓ) =>
              (evalQueryPlan L' (M (x, List.ofFn s))).isSome = true).card := by
          let enc : Fin (z3M (Nat.log 2 (2 ^ ℓ))) × BitString (ℓ - z3B ℓ) →
              BitString (r.eval ℓ) := fun ⟨i, s₂⟩ =>
            split.symm (fun k => (natToBits (z3B ℓ) i.val).getD k.val false, s₂)
          have hof : ∀ i : Fin (z3M (Nat.log 2 (2 ^ ℓ))),
              List.ofFn (fun k : Fin (z3B ℓ) => (natToBits (z3B ℓ) i.val).getD k.val false) =
                natToBits (z3B ℓ) i.val := by
            intro i; refine List.ext_getElem (by simp) fun k hk _ => ?_
            have hlt : k < (natToBits (z3B ℓ) i.val).length := by simpa using hk
            simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hlt, Option.getD_some]
          have hidx_enc : ∀ i : Fin (z3M (Nat.log 2 (2 ^ ℓ))),
              idxOf (fun k : Fin (z3B ℓ) => (natToBits (z3B ℓ) i.val).getD k.val false) = i := by
            intro i; apply Fin.ext; dsimp only [idxOf]
            rw [hof i, lsbToNat_natToBits (by simpa [hlog, z3M_eq_pow] using i.isLt)]
          have hinj : Function.Injective enc := by
            intro ⟨i₁, s₂₁⟩ ⟨i₂, s₂₂⟩ h
            have hsp := split.symm.injective h
            simp only [Prod.mk.injEq] at hsp
            have hi : i₁ = i₂ := by
              rw [← hidx_enc i₁, ← hidx_enc i₂, hsp.1]
            exact Prod.ext hi hsp.2
          have hsub : (G ×ˢ (Finset.univ : Finset (BitString (ℓ - z3B ℓ)))).image enc ⊆
              Finset.univ.filter fun s : BitString (r.eval ℓ) =>
                (evalQueryPlan L' (M (x, List.ofFn s))).isSome = true := by
            intro s hs
            obtain ⟨⟨i, s₂⟩, hi, rfl⟩ := Finset.mem_image.mp hs
            have hiG : i ∈ G := (Finset.mem_product.mp hi).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG i hiG _ (hidx_enc i) s₂⟩
          rw [← Finset.card_image_of_injective _ hinj]
          exact Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, mul_comm] at hbij_le
        exact hbij_le
      have ⟨_, _, _, _, _, h3c_ge, _, _⟩ := z3_param_facts h12
      have hpow_le : 2 ^ ℓ ≤ 3 * (2 ^ (ℓ - z3B ℓ) * z3C ℓ) := by
        have h1 : 2 ^ ℓ = 2 ^ (ℓ - z3B ℓ) * z3M ℓ := by
          rw [z3M_eq_pow, ← pow_add, show ℓ - z3B ℓ + z3B ℓ = ℓ by omega]
        dsimp only [ℓ] at h1 ⊢
        calc 2 ^ x.length = 2 ^ (x.length - z3B x.length) * z3M x.length := h1
          _ ≤ 2 ^ (x.length - z3B x.length) * (3 * z3C x.length) :=
            Nat.mul_le_mul_left _ h3c_ge
          _ = 3 * (2 ^ (x.length - z3B x.length) * z3C x.length) := by ring
      rcases hdom with h0 | h1 | h2
      · have hval : (zpp3Fn (2 ^ ℓ)).val α = false := zpp3Fn_val_of_type0 hℓ' h0
        constructor
        · intro s out hout
          rw [hev_s s] at hout; rw [hmemL, hval]
          have htgi : z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 0 ∨
              z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 1 ∨
              z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 2 := by
            generalize z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = tg; fin_cases tg <;> simp
          rcases htgi with htg | htg | htg <;>
            simp only [htg, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
              show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hout
          · by_cases hw : 1 ≤ z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1)
            · simp [hw] at hout
            · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hout
              subst hout; simp
          · have hw1 : 1 ≤ z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1) := by
              have := h0.2.2.2.2.1 _ htg; omega
            simp [hw1] at hout
          · have hw0 : z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 0 := h0.2.2.2.2.2 _ htg
            have hnot1 : ¬ (1 ≤ z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1)) := by omega
            simp [hnot1] at hout
        · let G := Finset.univ.filter fun i : Fin (z3M (Nat.log 2 (2 ^ ℓ))) =>
            z3Tag (2 ^ ℓ) hℓ' α i = 0 ∧ z3PayWt (2 ^ ℓ) hℓ' α i = 0
          have hG_ge := hcard_of_good G fun i hi s₁ hs₁ s₂ => by
            simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [hev_s, Equiv.apply_symm_apply, hs₁, hi.1, hi.2]; simp
          rw [h0.2.2.1, hlog] at hG_ge
          have hpowR : (2 : ℝ) ^ ℓ ≤ 3 * ((2 ^ (ℓ - z3B ℓ) * z3C ℓ : ℕ) : ℝ) := by
            exact_mod_cast hpow_le
          have hGR : ((2 ^ (ℓ - z3B ℓ) * z3C ℓ : ℕ) : ℝ) ≤
              (acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval ℓ) : ℝ) := by
            exact_mod_cast hG_ge
          change (1 / 3 : ℝ) * (2 : ℝ) ^ (r.eval ℓ) ≤ _; rw [hr_eq] at hGR ⊢; linarith
      · have hval : (zpp3Fn (2 ^ ℓ)).val α = true := zpp3Fn_val_of_type1 hℓ' h1
        constructor
        · intro s out hout
          rw [hev_s s] at hout; rw [hmemL, hval]
          have htgi : z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 0 ∨
              z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 1 ∨
              z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 2 := by
            generalize z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = tg; fin_cases tg <;> simp
          rcases htgi with htg | htg | htg <;>
            simp only [htg, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
              show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hout
          · have hw1 : 1 ≤ z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1) := by
              have := h1.2.2.2.2.1 _ htg; omega
            simp [hw1] at hout
          · by_cases hw : 1 ≤ z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1)
            · simp [hw] at hout
            · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hout
              subst hout; simp
          · have hw0 : z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 0 := h1.2.2.2.2.2 _ htg
            have hnot1 : ¬ (1 ≤ z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1)) := by omega
            simp [hnot1] at hout
        · let G := Finset.univ.filter fun i : Fin (z3M (Nat.log 2 (2 ^ ℓ))) =>
            z3Tag (2 ^ ℓ) hℓ' α i = 1 ∧ z3PayWt (2 ^ ℓ) hℓ' α i = 0
          have hG_ge := hcard_of_good G fun i hi s₁ hs₁ s₂ => by
            simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [hev_s, Equiv.apply_symm_apply, hs₁, hi.1, hi.2]; simp
          rw [h1.2.2.2.1, hlog] at hG_ge
          have hpowR : (2 : ℝ) ^ ℓ ≤ 3 * ((2 ^ (ℓ - z3B ℓ) * z3C ℓ : ℕ) : ℝ) := by
            exact_mod_cast hpow_le
          have hGR : ((2 ^ (ℓ - z3B ℓ) * z3C ℓ : ℕ) : ℝ) ≤
              (acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval ℓ) : ℝ) := by
            exact_mod_cast hG_ge
          change (1 / 3 : ℝ) * (2 : ℝ) ^ (r.eval ℓ) ≤ _; rw [hr_eq] at hGR ⊢; linarith
      · have hval : (zpp3Fn (2 ^ ℓ)).val α = false := zpp3Fn_val_of_type2 hℓ' h2
        constructor
        · intro s out hout
          rw [hev_s s] at hout; rw [hmemL, hval]
          have htgi : z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 0 ∨
              z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 1 ∨
              z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = 2 := by
            generalize z3Tag (2 ^ ℓ) hℓ' α (idxOf (split s).1) = tg; fin_cases tg <;> simp
          rcases htgi with htg | htg | htg <;>
            simp only [htg, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
              show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hout
          · have hw1 : 1 ≤ z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1) := by
              have := h2.2.2.2.2.1 _ htg; omega
            simp [hw1] at hout
          · have hw1 : 1 ≤ z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1) := by
              have := h2.2.2.2.2.2 _ htg; omega
            simp [hw1] at hout
          · by_cases hw : 1 ≤ z3PayWt (2 ^ ℓ) hℓ' α (idxOf (split s).1)
            · simp only [hw, decide_true, ↓reduceIte, Option.some.injEq] at hout
              subst hout; simp
            · simp [hw] at hout
        · let G := Finset.univ.filter fun i : Fin (z3M (Nat.log 2 (2 ^ ℓ))) =>
            z3Tag (2 ^ ℓ) hℓ' α i = 2 ∧ z3PayWt (2 ^ ℓ) hℓ' α i = 1
          have hG_ge := hcard_of_good G fun i hi s₁ hs₁ s₂ => by
            simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [hev_s, Equiv.apply_symm_apply, hs₁, hi.1, hi.2]; simp
          rw [h2.2.2.2.1, hlog] at hG_ge
          have hpowR : (2 : ℝ) ^ ℓ ≤ 3 * ((2 ^ (ℓ - z3B ℓ) * z3C ℓ : ℕ) : ℝ) := by
            exact_mod_cast hpow_le
          have hGR : ((2 ^ (ℓ - z3B ℓ) * z3C ℓ : ℕ) : ℝ) ≤
              (acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval ℓ) : ℝ) := by
            exact_mod_cast hG_ge
          change (1 / 3 : ℝ) * (2 : ℝ) ^ (r.eval ℓ) ≤ _; rw [hr_eq] at hGR ⊢; linarith
    · have hne_rep : (x != List.replicate x.length true) = false := bne_eq_false_iff_eq.mpr hrep
      have hlt12 : (x.length - 11 == 0) = true := beq_iff_eq.mpr (by omega)
      have hnotmem : x ∉ unarySliceLang A zpp3Fn := by
        rw [hrep, replicate_mem_unarySliceLang_iff]
        have hlog : ¬ (12 ≤ Nat.log 2 (2 ^ x.length)) := by
          rw [Nat.log_pow (by decide)]; exact h12
        rw [zpp3Fn_val_eq_false_of_lt hlog]; simp
      constructor
      · intro s b hb
        simp only [M, post, hne_rep, hlt12, Bool.false_eq_true, ↓reduceIte, evalQueryPlan_const,
          Option.some.injEq] at hb
        subst hb; simp [hnotmem]
      · have hall : acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval x.length) =
            2 ^ (r.eval x.length) := by
          rw [acceptCount]
          have hfilt : (Finset.univ.filter fun s : BitString (r.eval x.length) =>
              (evalQueryPlan L' (M (x, List.ofFn s))).isSome = true) = Finset.univ := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, post, hne_rep,
              hlt12, Bool.false_eq_true, ↓reduceIte, evalQueryPlan_const, Option.isSome_some]
          rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        change (1 / 3 : ℝ) * (2 : ℝ) ^ (r.eval x.length) ≤ _
        rw [hall, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval x.length) by positivity]
  · have hne_rep : (x != List.replicate x.length true) = true := bne_iff_ne.mpr hrep
    have hnotmem : x ∉ unarySliceLang A zpp3Fn := by
      intro hm; exact hrep ((mem_unarySliceLang_iff A zpp3Fn x).mp hm).1
    constructor
    · intro s b hb
      simp only [M, post, hne_rep, ↓reduceIte, evalQueryPlan_const, Option.some.injEq] at hb
      subst hb; simp [hnotmem]
    · have hall : acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval x.length) =
          2 ^ (r.eval x.length) := by
        rw [acceptCount]
        have hfilt : (Finset.univ.filter fun s : BitString (r.eval x.length) =>
            (evalQueryPlan L' (M (x, List.ofFn s))).isSome = true) = Finset.univ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, post, hne_rep,
            ↓reduceIte, evalQueryPlan_const, Option.isSome_some]
        rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      change (1 / 3 : ℝ) * (2 : ℝ) ^ (r.eval x.length) ≤ _
      rw [hall, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (r.eval x.length) by positivity]

/-! ### Theorem 2(iii): `k = 3`, `k = 1`, and Unified Relativized Separation -/

/-- **Theorem 2(iii) (`k = 3`, Relativized Oracle Separation)** (Watson, ICALP 2019):
there exists an oracle `A` such that `ZPP_{1/3}^{NP[1], A} ⊈ ZPP_{>1/3}^{NP[1], A}`. -/
theorem theorem2_iii_k3_relativized :
    ∃ A : Set (List Bool),
      ¬ (ZPPNPWithOracle A 1 (fun _ => 1 / 3) ⊆ ZPPNPAboveWithOracle A 1 (1 / 3)) := by
  obtain ⟨A, hAdom, hnotAbove⟩ := exists_oracle_not_mem_ZPPNPAbove (q := 1) (ε := 1 / 3)
    zpp3Fn (fun ℓ => z3Default (2 ^ ℓ)) (fun ℓ => z3Default_mem_dom (2 ^ ℓ))
    fun P cAdv N₀ => by
      let P4 : Polynomial ℕ := P.comp (Polynomial.C 4 * Polynomial.X + Polynomial.C 8)
      obtain ⟨k, hk_ge, hk_gt⟩ := exists_large_two_pow_gt_poly P4 (2 * 12 ^ cAdv) cAdv (max N₀ 2)
      let ℓ : ℕ := 4 * (k + 2)
      have hk2 : 2 ≤ k := le_trans (le_max_right N₀ 2) hk_ge
      have hℓ12 : 12 ≤ ℓ := by omega
      have hℓN₀ : N₀ ≤ ℓ := by have := le_trans (le_max_left N₀ 2) hk_ge; omega
      have hlog : Nat.log 2 (2 ^ ℓ) = ℓ := Nat.log_pow (by decide) ℓ
      refine ⟨ℓ, hℓN₀, fun T hTcost hTcomp => ?_⟩
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hδpos : (0 : ℝ) < ((ℓ : ℝ) ^ cAdv)⁻¹ := by positivity
      have hlb := zpp3_lb (N := 2 ^ ℓ) (by rw [hlog]; exact hℓ12) hδpos T hTcomp
      rw [hlog, show ℓ / 4 - 2 = k by omega] at hlb
      have hpos : (0 : ℝ) < (ℓ : ℝ) ^ cAdv := by positivity
      have hmul := mul_le_mul_of_nonneg_right hlb (le_of_lt hpos)
      rw [mul_comm (((ℓ : ℝ) ^ cAdv)⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos),
        mul_one] at hmul
      have hle_nat : 2 ^ k ≤ 2 * T.cost * ℓ ^ cAdv := by exact_mod_cast hmul
      have hP4_eq : P4.eval k = P.eval ℓ := by
        simp only [P4, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, ℓ]; ring_nf
      have hℓc : ℓ ^ cAdv ≤ 12 ^ cAdv * (k ^ cAdv + 1) := by
        have h1 : ℓ ≤ 12 * k := by omega
        calc ℓ ^ cAdv ≤ (12 * k) ^ cAdv := Nat.pow_le_pow_left h1 cAdv
          _ = 12 ^ cAdv * k ^ cAdv := Nat.mul_pow 12 k cAdv
          _ ≤ 12 ^ cAdv * (k ^ cAdv + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hle_big : 2 * T.cost * ℓ ^ cAdv ≤
          (2 * 12 ^ cAdv) * (P4.eval k + 1) * (k ^ cAdv + 1) := by
        calc 2 * T.cost * ℓ ^ cAdv
            ≤ 2 * (P.eval ℓ + 1) * (12 ^ cAdv * (k ^ cAdv + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hTcost.trans (Nat.le_succ _))) hℓc
          _ = (2 * 12 ^ cAdv) * (P4.eval k + 1) * (k ^ cAdv + 1) := by rw [hP4_eq]; ring
      omega
  exact ⟨A, fun hsub => hnotAbove (hsub (unarySliceLang_zpp3_mem_ZPPNP A hAdom))⟩

/-- **Theorem 2(iii) (`k = 1`, Relativized Separation)**:
`ZPP_1^{NP[1], A} ⊈ ZPP_{>1}^{NP[1], A}` (for every oracle `A`, witnessed by `∅`). -/
theorem theorem2_iii_k1_relativized :
    ∃ A : Set (List Bool),
      ¬ (ZPPNPWithOracle A 1 (fun _ => 1) ⊆ ZPPNPAboveWithOracle A 1 1) := by
  refine ⟨∅, fun hsub => ?_⟩
  have hmem : (∅ : Set (List Bool)) ∈ ZPPNPAboveWithOracle ∅ 1 1 :=
    hsub (empty_mem_ZPPNPWithOracle ∅ 1)
  rw [mem_ZPPNPAboveWithOracle_iff] at hmem
  obtain ⟨c, N, hmem⟩ := hmem
  rw [mem_ZPPNPWithOracle_iff] at hmem
  obtain ⟨r, M, L', _, _, hdec⟩ := hmem
  let n := max N 1
  have hcomp := (hdec (List.replicate n true)).2
  have hnotlt : ¬ n < N := by omega
  simp only [List.length_replicate, hnotlt, ↓reduceIte] at hcomp
  have hle : (acceptCount (fun p => (evalQueryPlan L' (M p)).isSome)
      (List.replicate n true) (r.eval n) : ℝ) ≤ (2 : ℝ) ^ (r.eval n) := by
    have hcard : acceptCount (fun p => (evalQueryPlan L' (M p)).isSome)
        (List.replicate n true) (r.eval n) ≤ 2 ^ (r.eval n) := by
      rw [acceptCount]
      exact (Finset.card_filter_le _ _).trans (by simp [Fintype.card_fin])
    exact_mod_cast hcard
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (r.eval n) := by positivity
  have hinv_pos : (0 : ℝ) < ((n : ℝ) ^ c)⁻¹ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  nlinarith

/-- **Theorem 2(iii) (Unified Relativized Oracle Separation)** (Watson, ICALP 2019):
for every `k ∈ {1, 2, 3, 4}`, there exists an oracle `A` such that
`ZPP_{1/k}^{NP[1], A} ⊈ ZPP_{>1/k}^{NP[1], A}`. -/
theorem theorem2_iii_relativized {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ∃ A : Set (List Bool),
      ¬ (ZPPNPWithOracle A 1 (fun _ => 1 / (k : ℝ)) ⊆
        ZPPNPAboveWithOracle A 1 (1 / (k : ℝ))) := by
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simpa using theorem2_iii_k1_relativized
  · simpa using theorem2_iii_k2_relativized
  · simpa using theorem2_iii_k3_relativized
  · simpa using theorem2_iii_k4_relativized

end

end Papers.lipics_icalp_2019_96

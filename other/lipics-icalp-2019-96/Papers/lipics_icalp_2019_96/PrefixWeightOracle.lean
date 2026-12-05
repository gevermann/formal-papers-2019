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
public import Papers.lipics_icalp_2019_96.Sampling
public import Papers.lipics_icalp_2019_96.OracleLifting

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic

/-!
# Universal Prefix-Weight `NP^A` Oracle and Nonzero Modulo Sampling

Shared `NP^A` oracle language and exact nonzero modulo-sampling infrastructure used to witness the
upper bounds of all relativized separations (Theorems 1(iii), 1(iv), 2(iii), and 3 of Watson,
ICALP 2019).

## Main definitions

* `Papers.«lipics-icalp-2019-96».PrefixClause`, `PrefixWeightQuery`, `encPrefixWeightQuery`,
  `decoderPrefixWeightQuery`, `prefixWeightNP`: universal `NP^A` language testing disjunctions of
  pairs of prefix-restricted Hamming weight thresholds on slice `ℓ` of oracle `A`.

## Main results

* `Papers.«lipics-icalp-2019-96».card_filter_sampleMod_nonzero_eq`: exact uniformity of `sampleMod`
  on nonzero `BitString t` strings when `d ∣ 2 ^ t - 1`.
* `Papers.«lipics-icalp-2019-96».odd_dvd_two_pow_totient_mul_sub_one`: for odd `d`,
  `d ∣ 2 ^ (Nat.totient d * m) - 1`.
* `Papers.«lipics-icalp-2019-96».prefixWeightNP_mem_NPWithOracle`: `prefixWeightNP A B ∈ NP^A`.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

public section

/-! ### Exact Nonzero Modulo Sampling -/

/-- Exact uniformity of `sampleMod d` on nonzero `BitString t` strings whenever `d ∣ 2 ^ t - 1`. -/
theorem card_filter_sampleMod_nonzero_eq {d t : ℕ} (hd : 0 < d) (hdiv : d ∣ 2 ^ t - 1) (j : Fin d) :
    (Finset.univ.filter fun u : BitString t =>
      (List.ofFn u).any id = true ∧ sampleMod d hd (List.ofFn u) = j).card =
      (2 ^ t - 1) / d := by
  have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  obtain ⟨q, hq⟩ := hdiv
  have hdiv_eq : (2 ^ t - 1) / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd]
  rw [hdiv_eq]
  have h2t : 2 ^ t = q * d + 1 := by rw [Nat.mul_comm] at hq; omega
  have hcard_all := card_filter_sampleMod_eq d hd t j
  have hzero_unique : ∀ u : BitString t,
      (List.ofFn u).any id = false ↔ u = fun _ => false := by
    intro u
    constructor
    · intro h
      funext i
      by_contra htrue
      have ht : u i = true := Bool.eq_true_of_not_eq_false htrue
      have hmem : true ∈ List.ofFn u := by rw [List.mem_ofFn]; exact ⟨i, ht⟩
      have hany : (List.ofFn u).any id = true := List.any_eq_true.mpr ⟨true, hmem, rfl⟩
      rw [h] at hany; cases hany
    · rintro rfl
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨b, hb, hbtrue⟩ := List.any_eq_true.mp hany
      rw [List.mem_ofFn] at hb
      obtain ⟨_, rfl⟩ := hb
      cases hbtrue
  have hzero_mod : sampleMod d hd (List.ofFn (fun _ : Fin t => false)) = ⟨0, hd⟩ := by
    apply Fin.ext
    rw [sampleMod_val]
    have hbv : BitString.binaryValue (List.ofFn (fun _ : Fin t => false)) = 0 := by
      have haux : ∀ n : ℕ, BitString.binaryValue (List.replicate n false) = 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          simpa [BitString.binaryValue, List.replicate_succ] using ih
      have hrep : List.ofFn (fun _ : Fin t => false) = List.replicate t false :=
        List.ext_getElem (by simp) fun _ _ _ => by simp
      rw [hrep, haux]
    rw [hbv]; simp
  have hfin_cnt : ∀ r : Fin d,
      (Finset.univ.filter fun m : Fin (2 ^ t) => m.val % d = r.val).card =
        if r.val = 0 then q + 1 else q := by
    intro r
    split_ifs with hr0
    · have hbij : (Finset.univ.filter fun m : Fin (2 ^ t) => m.val % d = r.val).card =
          (Finset.univ : Finset (Fin (q + 1))).card := by
        refine Finset.card_bij (fun m _ => ⟨m.val / d, ?_⟩) (fun _ _ => Finset.mem_univ _)
          (fun m₁ hm₁ m₂ hm₂ h => ?_) (fun k _ => ⟨⟨k.val * d, by nlinarith [k.isLt]⟩, ?_, ?_⟩)
        · have hm := m.isLt
          have : m.val < (q + 1) * d := by nlinarith
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
          have hv : m₁.val / d = m₂.val / d := congrArg Fin.val h
          have h1 := Nat.div_add_mod m₁.val d
          have h2 := Nat.div_add_mod m₂.val d
          exact Fin.ext (by nlinarith)
        · simp [hr0]
        · apply Fin.ext; exact Nat.mul_div_cancel _ hd
      simpa using hbij
    · have hbij : (Finset.univ.filter fun m : Fin (2 ^ t) => m.val % d = r.val).card =
          (Finset.univ : Finset (Fin q)).card := by
        refine Finset.card_bij (fun m _ => ⟨m.val / d, ?_⟩) (fun _ _ => Finset.mem_univ _)
          (fun m₁ hm₁ m₂ hm₂ h => ?_) (fun k _ => ⟨⟨k.val * d + r.val, ?_⟩, ?_, ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
          have hm := m.isLt
          by_contra hge
          push Not at hge
          have h1 : m.val = d * (m.val / d) + m.val % d := (Nat.div_add_mod m.val d).symm
          have h2 : d * q ≤ d * (m.val / d) := Nat.mul_le_mul_left d hge
          have h3 : 1 ≤ r.val := Nat.pos_of_ne_zero hr0
          nlinarith
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
          have hv : m₁.val / d = m₂.val / d := congrArg Fin.val h
          have h1 := Nat.div_add_mod m₁.val d
          have h2 := Nat.div_add_mod m₂.val d
          exact Fin.ext (by nlinarith)
        · have hk := k.isLt; have hr := r.isLt
          have h1 : (k.val + 1) * d ≤ q * d := Nat.mul_le_mul_right d hk
          nlinarith
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.mul_add_mod_of_lt r.isLt]
        · apply Fin.ext; dsimp only
          rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
      simpa using hbij
  rw [hfin_cnt j] at hcard_all
  let u0 : BitString t := fun _ => false
  by_cases hj0 : j.val = 0
  · have hj_eq : j = ⟨0, hd⟩ := Fin.ext hj0
    have hsplit : (Finset.univ.filter fun u : BitString t => sampleMod d hd (List.ofFn u) = j) =
        insert u0 (Finset.univ.filter fun u : BitString t =>
          (List.ofFn u).any id = true ∧ sampleMod d hd (List.ofFn u) = j) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        cases hany : (List.ofFn u).any id
        · exact Or.inl ((hzero_unique u).mp hany)
        · exact Or.inr ⟨rfl, h⟩
      · rintro (rfl | ⟨_, h⟩)
        · rw [hj_eq]; exact hzero_mod
        · exact h
    have hnotmem : u0 ∉ (Finset.univ.filter fun u : BitString t =>
        (List.ofFn u).any id = true ∧ sampleMod d hd (List.ofFn u) = j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro h; have h0 := (hzero_unique u0).mpr rfl; rw [h0] at h; cases h
    rw [hsplit, Finset.card_insert_of_notMem hnotmem,
      ite_eq_left_iff.mpr (fun h => absurd hj0 h)] at hcard_all
    omega
  · have heq : (Finset.univ.filter fun u : BitString t =>
        (List.ofFn u).any id = true ∧ sampleMod d hd (List.ofFn u) = j) =
        (Finset.univ.filter fun u : BitString t => sampleMod d hd (List.ofFn u) = j) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h
      cases hany : (List.ofFn u).any id
      · exfalso
        have hu0 := (hzero_unique u).mp hany
        rw [hu0, hzero_mod] at h
        exact hj0 (congrArg Fin.val h).symm
      · rfl
    rw [heq, hcard_all, ite_eq_right_iff.mpr (fun h => absurd h hj0)]

/-- For odd `d ≥ 1` and any `m`, `d ∣ 2 ^ (Nat.totient d * m) - 1`. -/
theorem odd_dvd_two_pow_totient_mul_sub_one {d : ℕ} (hd : Odd d) (m : ℕ) :
    d ∣ 2 ^ (Nat.totient d * m) - 1 := by
  have hcop : Nat.Coprime 2 d := Nat.Coprime.symm (Odd.coprime_two_right hd)
  have heuler : 2 ^ Nat.totient d ≡ 1 [MOD d] := Nat.ModEq.pow_totient hcop
  have hpow : (2 ^ Nat.totient d) ^ m ≡ 1 ^ m [MOD d] := heuler.pow m
  rw [← pow_mul, one_pow] at hpow
  exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hpow.symm

/-! ### Universal Prefix-Weight `NP^A` Language -/

/-- A conjunction of two prefix-restricted Hamming-weight threshold checks `(p₁, t₁, p₂, t₂)`. -/
abbrev PrefixClause : Type := (List Bool × ℕ) × (List Bool × ℕ)

/-- A query `(u, c₁, c₂)` where `u.length` specifies the oracle slice length `ℓ` in unary and
`c₁, c₂` are two `PrefixClause`s checked disjunctively. -/
abbrev PrefixWeightQuery : Type := List Bool × (PrefixClause × PrefixClause)

/-- Canonical encoding of `PrefixClause` using unary thresholds. -/
noncomputable abbrev encPrefixClause : PrefixClause ↪ List Bool :=
  encPair (encPair encBits encUnary) (encPair encBits encUnary)

/-- Canonical encoding of `PrefixWeightQuery`. -/
noncomputable abbrev encPrefixWeightQuery : PrefixWeightQuery ↪ List Bool :=
  encPair encBits (encPair encPrefixClause encPrefixClause)

/-- Polynomial-time total decoder for `encPrefixWeightQuery`. -/
noncomputable def decoderPrefixWeightQuery : Decoder encPrefixWeightQuery :=
  Decoder.pair Decoder.bits
    (Decoder.pair
      (Decoder.pair (Decoder.pair Decoder.bits Decoder.unary)
        (Decoder.pair Decoder.bits Decoder.unary))
      (Decoder.pair (Decoder.pair Decoder.bits Decoder.unary)
        (Decoder.pair Decoder.bits Decoder.unary)))

/-- Predicate that slice `ℓ` of oracle `A` has at least `t` strings in `A` with prefix `p`. -/
noncomputable def prefixCountGe (A : Set (List Bool)) (ℓ : ℕ) (p : List Bool) (t : ℕ) : Prop :=
  t ≤ (@Finset.filter (Fin (2 ^ ℓ))
    (fun j => p <+: natToBits ℓ j.val ∧ natToBits ℓ j.val ∈ A)
    (fun _ => Classical.propDecidable _) Finset.univ).card

/-- Unfolding characterization of `prefixCountGe` using any decidable membership predicate. -/
theorem prefixCountGe_iff (A : Set (List Bool)) (ℓ : ℕ) (p : List Bool) (t : ℕ)
    [DecidablePred (· ∈ A)] :
    prefixCountGe A ℓ p t ↔
      t ≤ (Finset.univ.filter fun j : Fin (2 ^ ℓ) =>
        p <+: natToBits ℓ j.val ∧ natToBits ℓ j.val ∈ A).card := by
  classical
  simp only [prefixCountGe]
  exact Iff.of_eq (congrArg (t ≤ ·) (congrArg Finset.card (by ext j; simp)))

/-- Zero threshold always holds for `prefixCountGe`. -/
theorem prefixCountGe_zero (A : Set (List Bool)) (ℓ : ℕ) (p : List Bool) :
    prefixCountGe A ℓ p 0 := Nat.zero_le _

/-- Predicate that a `PrefixClause` holds on slice `ℓ` of oracle `A`, bounded by `B`. -/
def prefixClauseHolds (A : Set (List Bool)) (B ℓ : ℕ) (c : PrefixClause) : Prop :=
  c.1.2 ≤ B ∧ c.2.2 ≤ B ∧
    prefixCountGe A ℓ c.1.1 c.1.2 ∧ prefixCountGe A ℓ c.2.1 c.2.2

/-- Characterization of `prefixClauseHolds`. -/
theorem prefixClauseHolds_iff (A : Set (List Bool)) (B ℓ : ℕ) (c : PrefixClause) :
    prefixClauseHolds A B ℓ c ↔
      c.1.2 ≤ B ∧ c.2.2 ≤ B ∧
        prefixCountGe A ℓ c.1.1 c.1.2 ∧ prefixCountGe A ℓ c.2.1 c.2.2 := Iff.rfl

/-- Predicate that a `PrefixWeightQuery` holds on oracle `A`, bounded by `B`. -/
def prefixWeightHolds (A : Set (List Bool)) (B : ℕ) (q : PrefixWeightQuery) : Prop :=
  prefixClauseHolds A B q.1.length q.2.1 ∨ prefixClauseHolds A B q.1.length q.2.2

/-- Characterization of `prefixWeightHolds`. -/
theorem prefixWeightHolds_iff (A : Set (List Bool)) (B : ℕ) (q : PrefixWeightQuery) :
    prefixWeightHolds A B q ↔
      prefixClauseHolds A B q.1.length q.2.1 ∨ prefixClauseHolds A B q.1.length q.2.2 := Iff.rfl

/-- The raw bit-string `NP^A` language of `PrefixWeightQuery`s bounded by constant `B`. -/
noncomputable def prefixWeightNP (A : Set (List Bool)) (B : ℕ) : Set (List Bool) :=
  {w : List Bool | prefixWeightHolds A B (decoderPrefixWeightQuery.decode w)}

/-- Membership characterization for `prefixWeightNP` on encoded queries. -/
theorem encPrefixWeightQuery_mem_prefixWeightNP_iff (A : Set (List Bool)) (B : ℕ)
    (q : PrefixWeightQuery) :
    encPrefixWeightQuery q ∈ prefixWeightNP A B ↔ prefixWeightHolds A B q := by
  rw [prefixWeightNP, Set.mem_ofPred_eq, decoderPrefixWeightQuery.decode_enc]

private theorem computableInPolyTimeWithOracle_and {α : Type} {A : Set (List Bool)}
    {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTimeWithOracle A f encIn encBool)
    (hg : ComputableInPolyTimeWithOracle A g encIn encBool) :
    ComputableInPolyTimeWithOracle A (fun a => f a && g a) encIn encBool :=
  (hf.prod hg).map (ComputableInPolyTime.of_finite fun p : Bool × Bool => p.1 && p.2)

private theorem computableInPolyTimeWithOracle_allFin {α : Type} {A : Set (List Bool)}
    {encIn : α ↪ List Bool} (B : ℕ) {f : Fin B → α → Bool}
    (hf : ∀ i : Fin B, ComputableInPolyTimeWithOracle A (f i) encIn encBool) :
    ComputableInPolyTimeWithOracle A (fun a => (List.finRange B).all fun i => f i a)
      encIn encBool := by
  have haux : ∀ (l : List (Fin B)),
      ComputableInPolyTimeWithOracle A (fun a => l.all fun i => f i a) encIn encBool := by
    intro l
    induction l with
    | nil =>
      exact (ComputableInPolyTime.const (encIn := encIn) (encOut := encBool) true)
        |>.computableInPolyTimeWithOracle A
    | cons i tl ih =>
      simpa only [List.all_cons] using computableInPolyTimeWithOracle_and (hf i) ih
  exact haux (List.finRange B)

private theorem computableInPolyTime_isPrefix_bits {α : Type} {encIn : α ↪ List Bool}
    {p s : α → List Bool}
    (hp : ComputableInPolyTime p encIn encBits)
    (hs : ComputableInPolyTime s encIn encBits) :
    ComputableInPolyTime (fun a => decide (p a <+: s a)) encIn encBool := by
  have hlenp : ComputableInPolyTime (fun a => (p a).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hp
  have hlens : ComputableInPolyTime (fun a => (s a).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hs
  have hle : ComputableInPolyTime (fun a => decide ((p a).length ≤ (s a).length)) encIn encBool :=
    ComputableInPolyTime.unary_le.comp (hlenp.prod hlens)
  have htake : ComputableInPolyTime (fun a => (s a).take (p a).length) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hs hlenp
  have heq : ComputableInPolyTime (fun a => !((s a).take (p a).length != p a)) encIn encBool :=
    (ComputableInPolyTime.of_finite Bool.not).comp (ComputableInPolyTime.bne htake hp)
  have hcomb : ComputableInPolyTime
      (fun a => decide ((p a).length ≤ (s a).length) && !((s a).take (p a).length != p a))
      encIn encBool :=
    (ComputableInPolyTime.of_finite fun x : Bool × Bool => x.1 && x.2).comp (hle.prod heq)
  convert hcomb using 1
  funext a
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    bne_eq_false_iff_eq]
  constructor
  · rintro ⟨t, hst⟩
    rw [← hst]
    exact ⟨by simp, by simp⟩
  · rintro ⟨_, htk⟩
    refine ⟨(s a).drop (p a).length, ?_⟩
    calc p a ++ (s a).drop (p a).length
        = (s a).take (p a).length ++ (s a).drop (p a).length := by rw [htk]
      _ = s a := List.take_append_drop (p a).length (s a)

/-- `prefixWeightNP A B ∈ NPWithOracle A encBits` for every constant threshold bound `B : ℕ`. -/
theorem prefixWeightNP_mem_NPWithOracle (A : Set (List Bool)) (B : ℕ) :
    prefixWeightNP A B ∈ NPWithOracle A encBits := by
  classical
  change {w : List Bool | decoderPrefixWeightQuery.decode w ∈ {q | prefixWeightHolds A B q}} ∈
    NPWithOracle A encBits
  refine mem_NPWithOracle_of_decoder decoderPrefixWeightQuery ?_
  rw [mem_NPWithOracle]
  let pV : Polynomial ℕ := Polynomial.C 1 + Polynomial.C (2 * B) * Polynomial.X
  let slice1 (i : Fin B) (qw : PrefixWeightQuery × List Bool) : List Bool :=
    (qw.2.drop (1 + i.val * qw.1.1.length)).take qw.1.1.length
  let slice2 (i : Fin B) (qw : PrefixWeightQuery × List Bool) : List Bool :=
    (qw.2.drop (1 + B * qw.1.1.length + i.val * qw.1.1.length)).take qw.1.1.length
  let clauseSel (qw : PrefixWeightQuery × List Bool) : PrefixClause :=
    if qw.2.getD 0 false then qw.1.2.2 else qw.1.2.1
  let checkPart (sl : Fin B → PrefixWeightQuery × List Bool → List Bool)
      (pt : List Bool × ℕ) (qw : PrefixWeightQuery × List Bool) : Bool :=
    decide (pt.2 ≤ B) &&
    (List.finRange B).all fun i =>
      !(decide (i.val < pt.2)) ||
        (decide (sl i qw ∈ A) && decide (pt.1 <+: sl i qw) &&
          (List.finRange B).all fun j =>
            !(decide (j.val < i.val)) || (sl j qw != sl i qw))
  let V (qw : PrefixWeightQuery × List Bool) : Bool :=
    checkPart slice1 (clauseSel qw).1 qw &&
    checkPart slice2 (clauseSel qw).2 qw
  have hlen : ComputableInPolyTime (fun qw : PrefixWeightQuery × List Bool => qw.1.1.length)
      (encPair encPrefixWeightQuery encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hw : ComputableInPolyTime (fun qw : PrefixWeightQuery × List Bool => qw.2)
      (encPair encPrefixWeightQuery encBits) encBits :=
    ComputableInPolyTime.snd _ _
  have hsl1 : ∀ i : Fin B, ComputableInPolyTime (slice1 i)
      (encPair encPrefixWeightQuery encBits) encBits := fun i =>
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const i.val) hlen)))
      hlen
  have hsl2 : ∀ i : Fin B, ComputableInPolyTime (slice2 i)
      (encPair encPrefixWeightQuery encBits) encBits := fun i =>
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const B) hlen))
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const i.val) hlen)))
      hlen
  have hcl : ComputableInPolyTime clauseSel
      (encPair encPrefixWeightQuery encBits) encPrefixClause := by
    have hbr : ComputableInPolyTime (fun qw : PrefixWeightQuery × List Bool => qw.2.getD 0 false)
        (encPair encPrefixWeightQuery encBits) encBool :=
      ComputableInPolyTime.bitsGetDWithInput hw (ComputableInPolyTime.const 0) false
    have hc1 : ComputableInPolyTime (fun qw : PrefixWeightQuery × List Bool => qw.1.2.1)
        (encPair encPrefixWeightQuery encBits) encPrefixClause :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hc2 : ComputableInPolyTime (fun qw : PrefixWeightQuery × List Bool => qw.1.2.2)
        (encPair encPrefixWeightQuery encBits) encPrefixClause :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.ite' hbr hc2 hc1
  have hcheck : ∀ (sl : Fin B → PrefixWeightQuery × List Bool → List Bool)
      (_ : ∀ i, ComputableInPolyTime (sl i) (encPair encPrefixWeightQuery encBits) encBits)
      (pt : PrefixWeightQuery × List Bool → List Bool × ℕ)
      (_ : ComputableInPolyTime pt (encPair encPrefixWeightQuery encBits)
        (encPair encBits encUnary)),
      ComputableInPolyTimeWithOracle A (fun qw => checkPart sl (pt qw) qw)
        (encPair encPrefixWeightQuery encBits) encBool := by
    intro sl hsl pt hpt
    have hp : ComputableInPolyTime (fun qw => (pt qw).1)
        (encPair encPrefixWeightQuery encBits) encBits :=
      (ComputableInPolyTime.fst _ _).comp hpt
    have ht : ComputableInPolyTime (fun qw => (pt qw).2)
        (encPair encPrefixWeightQuery encBits) encUnary :=
      (ComputableInPolyTime.snd _ _).comp hpt
    have hleB : ComputableInPolyTimeWithOracle A (fun qw => decide ((pt qw).2 ≤ B))
        (encPair encPrefixWeightQuery encBits) encBool :=
      (ComputableInPolyTime.unary_le.comp (ht.prod (ComputableInPolyTime.const B)))
        |>.computableInPolyTimeWithOracle A
    refine computableInPolyTimeWithOracle_and hleB
      (computableInPolyTimeWithOracle_allFin B fun i => ?_)
    have hlt : ComputableInPolyTime (fun qw => !(decide (i.val < (pt qw).2)))
        (encPair encPrefixWeightQuery encBits) encBool := by
      have : ComputableInPolyTime (fun qw => decide (i.val + 1 ≤ (pt qw).2))
          (encPair encPrefixWeightQuery encBits) encBool :=
        ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const (i.val + 1)).prod ht)
      exact (ComputableInPolyTime.of_finite Bool.not).comp this
    have hmemA : ComputableInPolyTimeWithOracle A (fun qw => decide (sl i qw ∈ A))
        (encPair encPrefixWeightQuery encBits) encBool :=
      (computableInPolyTimeWithOracle_mem A).preprocess (hsl i)
    have hpref : ComputableInPolyTimeWithOracle A (fun qw => decide ((pt qw).1 <+: sl i qw))
        (encPair encPrefixWeightQuery encBits) encBool :=
      (computableInPolyTime_isPrefix_bits hp (hsl i)).computableInPolyTimeWithOracle A
    have hnodup : ComputableInPolyTimeWithOracle A
        (fun qw => (List.finRange B).all fun j => !(decide (j.val < i.val)) || (sl j qw != sl i qw))
        (encPair encPrefixWeightQuery encBits) encBool :=
      computableInPolyTimeWithOracle_allFin B fun j => by
        by_cases hji : j.val < i.val
        · have : (fun qw => !(decide (j.val < i.val)) || (sl j qw != sl i qw)) =
              (fun qw => sl j qw != sl i qw) := by funext qw; simp [hji]
          rw [this]
          exact (ComputableInPolyTime.bne (hsl j) (hsl i)).computableInPolyTimeWithOracle A
        · have : (fun qw => !(decide (j.val < i.val)) || (sl j qw != sl i qw)) =
              (fun _ => true) := by funext qw; simp [hji]
          rw [this]
          exact (ComputableInPolyTime.const true).computableInPolyTimeWithOracle A
    have hbody := computableInPolyTimeWithOracle_and
      (computableInPolyTimeWithOracle_and hmemA hpref) hnodup
    exact ((hlt.computableInPolyTimeWithOracle A).prod hbody).map
      (ComputableInPolyTime.of_finite fun x : Bool × Bool => x.1 || x.2)
  have hV : ComputableInPolyTimeWithOracle A V (encPair encPrefixWeightQuery encBits) encBool :=
    computableInPolyTimeWithOracle_and
      (hcheck slice1 hsl1 (fun x => (clauseSel x).1) ((ComputableInPolyTime.fst _ _).comp hcl))
      (hcheck slice2 hsl2 (fun x => (clauseSel x).2) ((ComputableInPolyTime.snd _ _).comp hcl))
  refine ⟨pV, V, hV, fun q => ?_⟩
  have hqlen_le : q.1.length ≤ (encPrefixWeightQuery q).length := by
    rw [encPrefixWeightQuery, length_encPair]; simp [encBits]; omega
  have hpV_eq : pV.eval (encPrefixWeightQuery q).length =
      1 + 2 * B * (encPrefixWeightQuery q).length := by
    simp [pV]
  constructor
  · intro hholds
    have hdrop_ge : ∀ {l₁ l₂ : List Bool} {n : ℕ}, l₁.length ≤ n →
        (l₁ ++ l₂).drop n = l₂.drop (n - l₁.length) := by
      intro l₁ l₂ n h
      rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]
    have hbuild : ∀ (c : PrefixClause) (br : Bool), prefixClauseHolds A B q.1.length c →
        ∃ w : List Bool, w.length = pV.eval (encPrefixWeightQuery q).length ∧
          w.getD 0 false = br ∧
          checkPart slice1 c.1 (q, w) = true ∧
          checkPart slice2 c.2 (q, w) = true := by
      intro c br ⟨ht1B, ht2B, hc1, hc2⟩
      rw [prefixCountGe_iff] at hc1 hc2
      obtain ⟨S₁, hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq hc1
      obtain ⟨S₂, hS₂sub, hS₂card⟩ := Finset.exists_subset_card_eq hc2
      let L₁ : List (List Bool) := S₁.toList.map (fun j => natToBits q.1.length j.val) ++
        List.replicate (B - c.1.2) (List.replicate q.1.length false)
      let L₂ : List (List Bool) := S₂.toList.map (fun j => natToBits q.1.length j.val) ++
        List.replicate (B - c.2.2) (List.replicate q.1.length false)
      have hL₁_len : L₁.length = B := by
        simp only [L₁, List.length_append, List.length_map, Finset.length_toList,
          List.length_replicate, hS₁card]
        omega
      have hL₂_len : L₂.length = B := by
        simp only [L₂, List.length_append, List.length_map, Finset.length_toList,
          List.length_replicate, hS₂card]
        omega
      have hL₁_el : ∀ s ∈ L₁, s.length = q.1.length := by
        intro s hs
        rcases List.mem_append.mp hs with h1 | h2
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1; exact length_natToBits _ _
        · rw [List.eq_of_mem_replicate h2]; exact List.length_replicate
      have hL₂_el : ∀ s ∈ L₂, s.length = q.1.length := by
        intro s hs
        rcases List.mem_append.mp hs with h1 | h2
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1; exact length_natToBits _ _
        · rw [List.eq_of_mem_replicate h2]; exact List.length_replicate
      have hflat_len : ∀ (L : List (List Bool)) (m : ℕ), (∀ s ∈ L, s.length = m) →
          L.flatten.length = L.length * m := by
        intro L m hL
        induction L with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.flatten_cons, List.length_append, List.length_cons,
            hL hd List.mem_cons_self, ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))]
          ring
      have hflat_slice : ∀ (L : List (List Bool)) (m : ℕ), (∀ s ∈ L, s.length = m) →
          ∀ (i : ℕ) (hi : i < L.length) (rest : List Bool),
            ((L.flatten ++ rest).drop (i * m)).take m = L[i] := by
        intro L m hL
        induction L with
        | nil => intro i hi; cases hi
        | cons hd tl ih =>
          intro i hi rest
          have hhd : hd.length = m := hL hd List.mem_cons_self
          rcases i with _ | i
          · simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.append_assoc,
              List.getElem_cons_zero]
            rw [List.take_left' hhd]
          · simp only [Nat.succ_mul, List.flatten_cons, List.append_assoc, List.getElem_cons_succ]
            rw [Nat.add_comm (i * m) m, hdrop_ge (by omega), hhd, Nat.add_sub_cancel_left]
            exact ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)) i (by simpa using hi) rest
      have hfl1 : L₁.flatten.length = B * q.1.length := by
        rw [hflat_len L₁ q.1.length hL₁_el, hL₁_len]
      have hfl2 : L₂.flatten.length = B * q.1.length := by
        rw [hflat_len L₂ q.1.length hL₂_el, hL₂_len]
      let pad := 2 * B * (encPrefixWeightQuery q).length - 2 * B * q.1.length
      let w : List Bool := br :: (L₁.flatten ++ L₂.flatten ++ List.replicate pad false)
      have hwlen : w.length = pV.eval (encPrefixWeightQuery q).length := by
        rw [hpV_eq]
        simp only [w, List.length_cons, List.length_append, hfl1, hfl2, List.length_replicate, pad]
        have h2B : B * q.1.length + B * q.1.length = 2 * B * q.1.length := by ring
        have hle : 2 * B * q.1.length ≤ 2 * B * (encPrefixWeightQuery q).length :=
          Nat.mul_le_mul_left _ hqlen_le
        omega
      have hsl1_eq : ∀ i : Fin B, slice1 i (q, w) = L₁[i.val]'(by omega) := by
        intro i
        dsimp only [slice1, w]
        rw [Nat.add_comm 1 (i.val * q.1.length), List.drop_succ_cons, List.append_assoc]
        exact hflat_slice L₁ q.1.length hL₁_el i.val (by omega) _
      have hsl2_eq : ∀ i : Fin B, slice2 i (q, w) = L₂[i.val]'(by omega) := by
        intro i
        dsimp only [slice2, w]
        have hdrop : (br :: (L₁.flatten ++ L₂.flatten ++ List.replicate pad false)).drop
            (1 + B * q.1.length + i.val * q.1.length) =
            (L₂.flatten ++ List.replicate pad false).drop (i.val * q.1.length) := by
          have : 1 + B * q.1.length + i.val * q.1.length =
              (B * q.1.length + i.val * q.1.length) + 1 := by omega
          rw [this, List.drop_succ_cons, List.append_assoc,
            hdrop_ge (by omega), hfl1, Nat.add_sub_cancel_left]
        rw [hdrop]
        exact hflat_slice L₂ q.1.length hL₂_el i.val (by omega) _
      have hpart_ok : ∀ (S : Finset (Fin (2 ^ q.1.length))) (p : List Bool) (t : ℕ)
          (htB : t ≤ B) (hSsub : S ⊆ Finset.univ.filter fun j : Fin (2 ^ q.1.length) =>
            p <+: natToBits q.1.length j.val ∧ natToBits q.1.length j.val ∈ A)
          (hScard : S.card = t) (sl : Fin B → PrefixWeightQuery × List Bool → List Bool)
          (hsl_eq : ∀ i : Fin B, sl i (q, w) =
            (S.toList.map (fun j => natToBits q.1.length j.val) ++
              List.replicate (B - t) (List.replicate q.1.length false))[i.val]'(by
                simp [hScard]; omega)),
          checkPart sl (p, t) (q, w) = true := by
        intro S p t htB hSsub hScard sl hsl_eq
        simp only [checkPart, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_finRange, forall_const, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, bne_iff_ne]
        refine ⟨htB, fun i => ?_⟩
        by_cases hi : i.val < t
        · right
          have hi_len : i.val < S.toList.length := by simp [hScard, hi]
          have hsi : sl i (q, w) = natToBits q.1.length (S.toList[i.val]'hi_len).val := by
            rw [hsl_eq i, List.getElem_append_left (by simp [hScard, hi]), List.getElem_map]
          have hmem := hSsub (Finset.mem_toList.mp (List.getElem_mem hi_len))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          refine ⟨⟨by rw [hsi]; exact hmem.2, by rw [hsi]; exact hmem.1⟩, fun j => ?_⟩
          by_cases hji : j.val < i.val
          · right
            have hj_len : j.val < S.toList.length := by omega
            have hsj : sl j (q, w) = natToBits q.1.length (S.toList[j.val]'hj_len).val := by
              rw [hsl_eq j, List.getElem_append_left (by simp [hScard]; omega), List.getElem_map]
            rw [hsj, hsi]
            intro heq
            have hval : (S.toList[j.val]'hj_len).val = (S.toList[i.val]'hi_len).val := by
              have h1 := congrArg lsbToNat heq
              rw [lsbToNat_natToBits (S.toList[j.val]'hj_len).isLt,
                lsbToNat_natToBits (S.toList[i.val]'hi_len).isLt] at h1
              exact h1
            have hfin : S.toList[j.val]'hj_len = S.toList[i.val]'hi_len := Fin.ext hval
            have hnodup := S.nodup_toList
            have := (List.nodup_iff_injective_getElem.mp hnodup)
              (a₁ := ⟨j.val, hj_len⟩) (a₂ := ⟨i.val, hi_len⟩) hfin
            have hidx := congrArg Fin.val this
            dsimp at hidx; omega
          · exact Or.inl hji
        · exact Or.inl hi
      refine ⟨w, hwlen, rfl,
        hpart_ok S₁ c.1.1 c.1.2 ht1B hS₁sub hS₁card slice1 hsl1_eq,
        hpart_ok S₂ c.2.1 c.2.2 ht2B hS₂sub hS₂card slice2 hsl2_eq⟩
    rcases hholds with hc1 | hc2
    · obtain ⟨w, hwlen, hbr, h1, h2⟩ := hbuild q.2.1 false hc1
      refine ⟨w, hwlen, ?_⟩
      simp only [V, clauseSel, hbr, Bool.false_eq_true, ↓reduceIte, h1, h2]; rfl
    · obtain ⟨w, hwlen, hbr, h1, h2⟩ := hbuild q.2.2 true hc2
      refine ⟨w, hwlen, ?_⟩
      simp only [V, clauseSel, hbr, ↓reduceIte, h1, h2]; rfl
  · rintro ⟨w, hwlen, hVw⟩
    have hparts : ∀ (sl : Fin B → PrefixWeightQuery × List Bool → List Bool)
        (hsl_len : ∀ i : Fin B, (sl i (q, w)).length = q.1.length)
        (pt : List Bool × ℕ),
        checkPart sl pt (q, w) = true →
        pt.2 ≤ B ∧ prefixCountGe A q.1.length pt.1 pt.2 := by
      intro sl hsl_len ⟨p, t⟩ hck
      simp only [checkPart, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_finRange, forall_const, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, bne_iff_ne] at hck
      refine ⟨hck.1, (prefixCountGe_iff A q.1.length p t).mpr ?_⟩
      let f : Fin t → Fin (2 ^ q.1.length) := fun i =>
        let j : Fin B := ⟨i.val, lt_of_lt_of_le i.isLt hck.1⟩
        ⟨lsbToNat (sl j (q, w)), by rw [← hsl_len j]; exact lsbToNat_lt _⟩
      have hf_mem : ∀ i : Fin t, f i ∈ Finset.univ.filter fun u : Fin (2 ^ q.1.length) =>
          p <+: natToBits q.1.length u.val ∧ natToBits q.1.length u.val ∈ A := by
        intro i
        let j : Fin B := ⟨i.val, lt_of_lt_of_le i.isLt hck.1⟩
        have hj := (hck.2 j).resolve_left (not_not.mpr i.isLt)
        have hnat : natToBits q.1.length (f i).val = sl j (q, w) := by
          dsimp only [f]; conv_lhs => rw [← hsl_len j]
          exact natToBits_lsbToNat _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnat]
        exact ⟨hj.1.2, hj.1.1⟩
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ heq
        by_contra hne
        have hval : lsbToNat (sl ⟨i₁.val, lt_of_lt_of_le i₁.isLt hck.1⟩ (q, w)) =
            lsbToNat (sl ⟨i₂.val, lt_of_lt_of_le i₂.isLt hck.1⟩ (q, w)) := congrArg Fin.val heq
        have hsl_eq : sl ⟨i₁.val, lt_of_lt_of_le i₁.isLt hck.1⟩ (q, w) =
            sl ⟨i₂.val, lt_of_lt_of_le i₂.isLt hck.1⟩ (q, w) := by
          have h1 := hsl_len ⟨i₁.val, lt_of_lt_of_le i₁.isLt hck.1⟩
          have h2 := hsl_len ⟨i₂.val, lt_of_lt_of_le i₂.isLt hck.1⟩
          calc sl ⟨i₁.val, _⟩ (q, w) =
                natToBits q.1.length
                  (lsbToNat (sl ⟨i₁.val, lt_of_lt_of_le i₁.isLt hck.1⟩ (q, w))) := by
                  conv_rhs => rw [← h1]
                  exact (natToBits_lsbToNat _).symm
            _ = natToBits q.1.length
                (lsbToNat (sl ⟨i₂.val, lt_of_lt_of_le i₂.isLt hck.1⟩ (q, w))) := by rw [hval]
            _ = sl ⟨i₂.val, _⟩ (q, w) := by
                  conv_lhs => rw [← h2]
                  exact natToBits_lsbToNat _
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hj := (hck.2 ⟨i₂.val, lt_of_lt_of_le i₂.isLt hck.1⟩).resolve_left
            (not_not.mpr i₂.isLt)
          have hdiff := (hj.2 ⟨i₁.val, lt_of_lt_of_le i₁.isLt hck.1⟩).resolve_left
            (not_not.mpr hlt)
          exact hdiff hsl_eq
        · have hj := (hck.2 ⟨i₁.val, lt_of_lt_of_le i₁.isLt hck.1⟩).resolve_left
            (not_not.mpr i₁.isLt)
          have hdiff := (hj.2 ⟨i₂.val, lt_of_lt_of_le i₂.isLt hck.1⟩).resolve_left
            (not_not.mpr hgt)
          exact hdiff hsl_eq.symm
      calc t = (Finset.univ : Finset (Fin t)).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ _ := Finset.card_le_card fun u hu => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hf_mem i
    have hsl1_len : ∀ i : Fin B, (slice1 i (q, w)).length = q.1.length := fun i => by
      dsimp only [slice1]
      rw [List.length_take, List.length_drop, hwlen, hpV_eq]
      have h1 : (i.val + 1) * q.1.length ≤ B * q.1.length := Nat.mul_le_mul_right _ i.isLt
      have h2 : B * q.1.length ≤ 2 * B * (encPrefixWeightQuery q).length := by
        have := Nat.mul_le_mul_left B hqlen_le
        have h2B : 2 * B * (encPrefixWeightQuery q).length =
            B * (encPrefixWeightQuery q).length + B * (encPrefixWeightQuery q).length := by ring
        omega
      have h3 : i.val * q.1.length + q.1.length = (i.val + 1) * q.1.length := by ring
      omega
    have hsl2_len : ∀ i : Fin B, (slice2 i (q, w)).length = q.1.length := fun i => by
      dsimp only [slice2]
      rw [List.length_take, List.length_drop, hwlen, hpV_eq]
      have h1 : (i.val + 1) * q.1.length ≤ B * q.1.length := Nat.mul_le_mul_right _ i.isLt
      have h2 : 2 * B * q.1.length ≤ 2 * B * (encPrefixWeightQuery q).length :=
        Nat.mul_le_mul_left _ hqlen_le
      have h2B : 2 * B * q.1.length = B * q.1.length + B * q.1.length := by ring
      have h3 : i.val * q.1.length + q.1.length = (i.val + 1) * q.1.length := by ring
      omega
    simp only [V, Bool.and_eq_true] at hVw
    cases hbr : w.getD 0 false
    · left
      simp only [clauseSel, hbr, Bool.false_eq_true, ↓reduceIte] at hVw
      have h1 := hparts slice1 hsl1_len q.2.1.1 hVw.1
      have h2 := hparts slice2 hsl2_len q.2.1.2 hVw.2
      exact ⟨h1.1, h2.1, h1.2, h2.2⟩
    · right
      simp only [clauseSel, hbr, ↓reduceIte] at hVw
      have h1 := hparts slice1 hsl1_len q.2.2.1 hVw.1
      have h2 := hparts slice2 hsl2_len q.2.2.2 hVw.2
      exact ⟨h1.1, h2.1, h1.2, h2.2⟩

end

end Papers.lipics_icalp_2019_96

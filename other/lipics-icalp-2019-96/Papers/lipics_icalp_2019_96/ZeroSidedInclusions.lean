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
import Papers.lipics_icalp_2019_96.OneSidedInclusions
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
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
# Zero-Sided Error Amplification Inclusions (Theorem 2(i) and Shared Plan Helpers)

This module formalizes Theorem 2(i) (Section 4.1.1 of Watson, ICALP 2019) and provides shared
1-query `Option Bool` plan classification and subset-selection helpers used by Theorem 2(ii)
(`ZeroSidedPart2.lean` and `ZeroSidedBoost.lean`):

- **Theorem 2(i)** (`1 ≤ q ≤ 4`):
  `ZPP_{>0}^{NP[1], A} ⊆ ZPP_{q/4>}^{NP||[q], A}`, and for `1 ≤ q < 4` the exact inclusion
  `ZPP_{>0}^{NP[1], A} ⊆ ZPP_{q/4}^{NP||[q], A}` (including `q = 3` via the strengthened
  `RP_{1/2 + 2^{-(n^e + 1)}}^{NP[1], A}` boost from `OneSidedInclusions.lean`).
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Turing.MultiTapeTM

section Helpers

private theorem card_filter_bitString_cast {a b : ℕ} (h : a = b) (P : List Bool → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun s : BitString a => P (List.ofFn s)).card =
      (Finset.univ.filter fun y : BitString b => P (List.ofFn y)).card := by
  subst h; rfl

/-! ### Generic Combinators for Zero-Sided Parallel & Coin-Flip Composition -/

/-- Run an `RP` algorithm for `L` (`q₁` queries) and an `RP` algorithm for `Lᶜ` (`q₂` queries) in
parallel to obtain a zero-sided (`q₁ + q₂`)-query algorithm for `L`. -/
private theorem zpp_parallel_of_rp_pair {A L : Set (List Bool)} {q₁ q₂ : ℕ}
    {r₁ r₂ : Polynomial ℕ}
    {M₁ : List Bool × List Bool → QueryPlan q₁ Bool}
    {M₂ : List Bool × List Bool → QueryPlan q₂ Bool}
    {L₁ L₂ : Set (List Bool)}
    (hM₁ : ComputableInPolyTimeWithOracle A M₁ (encPair encBits encBits) (encQueryPlan q₁ encBool))
    (hM₂ : ComputableInPolyTimeWithOracle A M₂ (encPair encBits encBits) (encQueryPlan q₂ encBool))
    (hL₁ : L₁ ∈ NPWithOracle A encBits)
    (hL₂ : L₂ ∈ NPWithOracle A encBits)
    (hzero₁ : ∀ x ∉ L, ∀ s : BitString (r₁.eval x.length),
      evalQueryPlan L₁ (M₁ (x, List.ofFn s)) = false)
    (hzero₂ : ∀ x ∈ L, ∀ s : BitString (r₂.eval x.length),
      evalQueryPlan L₂ (M₂ (x, List.ofFn s)) = false) :
    ∃ (M : List Bool × List Bool → QueryPlan (q₁ + q₂) (Option Bool)) (L_ora : Set (List Bool)),
      ComputableInPolyTimeWithOracle A M (encPair encBits encBits)
        (encQueryPlan (q₁ + q₂) (encOption encBool)) ∧
      L_ora ∈ NPWithOracle A encBits ∧
      (∀ x (s : BitString ((r₁ + r₂).eval x.length)) (b : Bool),
        evalQueryPlan L_ora (M (x, List.ofFn s)) = some b → (b = true ↔ x ∈ L)) ∧
      (∀ x ∈ L,
        acceptCount (fun p => evalQueryPlan L₁ (M₁ p)) x (r₁.eval x.length) *
          2 ^ (r₂.eval x.length) ≤
        acceptCount (fun p => (evalQueryPlan L_ora (M p)).isSome) x ((r₁ + r₂).eval x.length)) ∧
      (∀ x ∉ L,
        2 ^ (r₁.eval x.length) *
          acceptCount (fun p => evalQueryPlan L₂ (M₂ p)) x (r₂.eval x.length) ≤
        acceptCount (fun p => (evalQueryPlan L_ora (M p)).isSome) x ((r₁ + r₂).eval x.length)) := by
  classical
  let L_ora : Set (List Bool) := taggedUnionNP L₁ L₂
  have hL_ora : L_ora ∈ NPWithOracle A encBits := taggedUnionNP_mem_NPWithOracle hL₁ hL₂
  let combine : QueryPlan q₁ Bool × QueryPlan q₂ Bool → QueryPlan (q₁ + q₂) (Option Bool) :=
    fun ⟨p₁, p₂⟩ =>
      (Fin.addCases (fun i => false :: p₁.1 i) (fun j => true :: p₂.1 j),
        fun ans =>
          if p₁.2 (fun i => ans (Fin.castAdd q₂ i)) then some true
          else if p₂.2 (fun j => ans (Fin.natAdd q₁ j)) then some false
          else none)
  let M : List Bool × List Bool → QueryPlan (q₁ + q₂) (Option Bool) := fun p =>
    let r1n := r₁.eval p.1.length
    combine (M₁ (p.1, p.2.take r1n), M₂ (p.1, p.2.drop r1n))
  have hcomb : ComputableInPolyTime combine
      (encPair (encQueryPlan q₁ encBool) (encQueryPlan q₂ encBool))
      (encQueryPlan (q₁ + q₂) (encOption encBool)) := by
    let encIn := encPair (encQueryPlan q₁ encBool) (encQueryPlan q₂ encBool)
    refine (ComputableInPolyTime.pi fun idx => ?_).prod (ComputableInPolyTime.pi fun ans => ?_)
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · have hq : ComputableInPolyTime
            (fun pair : QueryPlan q₁ Bool × QueryPlan q₂ Bool => pair.1.1 i) encIn encBits :=
          ((ComputableInPolyTime.pi_apply encBits i).comp (ComputableInPolyTime.fst _ _)).comp
            (ComputableInPolyTime.fst _ _)
        simpa [combine, Fin.addCases_left] using
          ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false]) hq
      · have hq : ComputableInPolyTime
            (fun pair : QueryPlan q₁ Bool × QueryPlan q₂ Bool => pair.2.1 j) encIn encBits :=
          ((ComputableInPolyTime.pi_apply encBits j).comp (ComputableInPolyTime.fst _ _)).comp
            (ComputableInPolyTime.snd _ _)
        simpa [combine, Fin.addCases_right] using
          ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hq
    · have hb₁ : ComputableInPolyTime
          (fun pair : QueryPlan q₁ Bool × QueryPlan q₂ Bool =>
            pair.1.2 (fun i => ans (Fin.castAdd q₂ i))) encIn encBool :=
        ((ComputableInPolyTime.pi_apply encBool (fun i => ans (Fin.castAdd q₂ i))).comp
          (ComputableInPolyTime.snd _ _)).comp (ComputableInPolyTime.fst _ _)
      have hb₂ : ComputableInPolyTime
          (fun pair : QueryPlan q₁ Bool × QueryPlan q₂ Bool =>
            pair.2.2 (fun j => ans (Fin.natAdd q₁ j))) encIn encBool :=
        ((ComputableInPolyTime.pi_apply encBool (fun j => ans (Fin.natAdd q₁ j))).comp
          (ComputableInPolyTime.snd _ _)).comp (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.ite' hb₁ (ComputableInPolyTime.const (some true))
        (ComputableInPolyTime.ite' hb₂ (ComputableInPolyTime.const (some false))
          (ComputableInPolyTime.const none))
  have hM : ComputableInPolyTimeWithOracle A M (encPair encBits encBits)
      (encQueryPlan (q₁ + q₂) (encOption encBool)) := by
    have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hc : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hr1 := (ComputableInPolyTime.unary_eval r₁).comp (ComputableInPolyTime.length_bits.comp hx)
    have hrun₁ := hM₁.preprocess (hx.prod (ComputableInPolyTime.bitsTakeWithInput hc hr1))
    have hrun₂ := hM₂.preprocess (hx.prod (ComputableInPolyTime.bitsDropWithInput hc hr1))
    exact (hrun₁.prod hrun₂).map hcomb
  have heval_app : ∀ (x : List Bool) (s₁ : BitString (r₁.eval x.length))
      (s₂ : BitString (r₂.eval x.length)),
      evalQueryPlan L_ora (M (x, List.ofFn (Fin.append s₁ s₂))) =
        if evalQueryPlan L₁ (M₁ (x, List.ofFn s₁)) then some true
        else if evalQueryPlan L₂ (M₂ (x, List.ofFn s₂)) then some false
        else none := by
    intro x s₁ s₂
    have htake : (List.ofFn (Fin.append s₁ s₂)).take (r₁.eval x.length) = List.ofFn s₁ :=
      take_ofFn_fin_append s₁ s₂
    have hdrop : (List.ofFn (Fin.append s₁ s₂)).drop (r₁.eval x.length) = List.ofFn s₂ :=
      drop_ofFn_fin_append s₁ s₂
    simp only [M, htake, hdrop]
    rw [evalQueryPlan_eq L_ora, evalQueryPlan_eq L₁, evalQueryPlan_eq L₂]
    simp only [combine, Fin.addCases_left, Fin.addCases_right, L_ora, mem_taggedUnionNP_false,
      mem_taggedUnionNP_true]
  refine ⟨M, L_ora, hM, hL_ora, ?_, ?_, ?_⟩
  · intro x s b hb
    have hlen : (r₁ + r₂).eval x.length = r₁.eval x.length + r₂.eval x.length := by simp
    let s' : BitString (r₁.eval x.length + r₂.eval x.length) := fun i => s (Fin.cast hlen.symm i)
    let s₁ : BitString (r₁.eval x.length) := fun i => s' (Fin.castAdd _ i)
    let s₂ : BitString (r₂.eval x.length) := fun j => s' (Fin.natAdd _ j)
    have hsapp : Fin.append s₁ s₂ = s' := funext fun i =>
      Fin.addCases (fun _ => by simp [Fin.append_left, s₁])
        (fun _ => by simp [Fin.append_right, s₂]) i
    have hs_eq : List.ofFn s = List.ofFn (Fin.append s₁ s₂) := by
      rw [hsapp]; exact List.ext_getElem (by simp only [List.length_ofFn]; exact hlen)
        fun _ _ _ => by simp [s']
    rw [hs_eq, heval_app x s₁ s₂] at hb
    by_cases hx : x ∈ L
    · have h2 := hzero₂ x hx s₂
      rw [h2] at hb
      cases h1 : evalQueryPlan L₁ (M₁ (x, List.ofFn s₁))
      · simp [h1] at hb
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hb
        subst hb; simp [hx]
    · have h1 := hzero₁ x hx s₁
      rw [h1] at hb
      cases h2 : evalQueryPlan L₂ (M₂ (x, List.ofFn s₂))
      · simp [h2] at hb
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
        subst hb; simp [hx]
  · intro x hx
    have hlen : (r₁ + r₂).eval x.length = r₁.eval x.length + r₂.eval x.length := by simp
    conv_rhs => rw [acceptCount]
    rw [card_filter_bitString_cast hlen
      (fun bs => (evalQueryPlan L_ora (M (x, bs))).isSome = true)]
    have hsplit := card_filter_bitString_add (r₁.eval x.length) (r₂.eval x.length)
      (fun s₁ s₂ => (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append s₁ s₂)))).isSome = true)
    have hceq : (Finset.univ.filter fun s : BitString (r₁.eval x.length + r₂.eval x.length) =>
        (evalQueryPlan L_ora (M (x, List.ofFn s))).isSome = true).card =
        ∑ s₁ : BitString (r₁.eval x.length),
          (Finset.univ.filter fun s₂ : BitString (r₂.eval x.length) =>
            (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append s₁ s₂)))).isSome = true).card := by
      refine Eq.trans ?_ hsplit
      congr 1; ext s
      have hsf : Fin.append (fun i => s (Fin.castAdd (r₂.eval x.length) i))
          (fun j => s (Fin.natAdd (r₁.eval x.length) j)) = s := funext fun i =>
        Fin.addCases (fun _ => by simp [Fin.append_left]) (fun _ => by simp [Fin.append_right]) i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsf]
    rw [hceq]
    calc acceptCount (fun p => evalQueryPlan L₁ (M₁ p)) x (r₁.eval x.length) *
          2 ^ (r₂.eval x.length)
        = ∑ _ ∈ Finset.univ.filter (fun s₁ : BitString (r₁.eval x.length) =>
            evalQueryPlan L₁ (M₁ (x, List.ofFn s₁)) = true), 2 ^ (r₂.eval x.length) := by
          rw [acceptCount, Finset.sum_const, smul_eq_mul]
      _ = ∑ s₁ ∈ Finset.univ.filter (fun s₁ : BitString (r₁.eval x.length) =>
            evalQueryPlan L₁ (M₁ (x, List.ofFn s₁)) = true),
            (Finset.univ.filter fun s₂ : BitString (r₂.eval x.length) =>
              (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append s₁ s₂)))).isSome = true).card := by
          refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
          have h1 := (Finset.mem_filter.mp hs₁).2
          have hall : (Finset.univ.filter fun s₂ : BitString (r₂.eval x.length) =>
              (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append s₁ s₂)))).isSome = true) =
              Finset.univ := by
            ext s₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rw [heval_app x s₁ s₂, h1]; simp
          rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · intro x hx
    have hlen : (r₁ + r₂).eval x.length = r₁.eval x.length + r₂.eval x.length := by simp
    conv_rhs => rw [acceptCount]
    rw [card_filter_bitString_cast hlen
      (fun bs => (evalQueryPlan L_ora (M (x, bs))).isSome = true)]
    have hsplit := card_filter_bitString_add (r₁.eval x.length) (r₂.eval x.length)
      (fun s₁ s₂ => (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append s₁ s₂)))).isSome = true)
    have hceq : (Finset.univ.filter fun s : BitString (r₁.eval x.length + r₂.eval x.length) =>
        (evalQueryPlan L_ora (M (x, List.ofFn s))).isSome = true).card =
        ∑ s₁ : BitString (r₁.eval x.length),
          (Finset.univ.filter fun s₂ : BitString (r₂.eval x.length) =>
            (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append s₁ s₂)))).isSome = true).card := by
      refine Eq.trans ?_ hsplit
      congr 1; ext s
      have hsf : Fin.append (fun i => s (Fin.castAdd (r₂.eval x.length) i))
          (fun j => s (Fin.natAdd (r₁.eval x.length) j)) = s := funext fun i =>
        Fin.addCases (fun _ => by simp [Fin.append_left]) (fun _ => by simp [Fin.append_right]) i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsf]
    rw [hceq]
    calc 2 ^ (r₁.eval x.length) *
          acceptCount (fun p => evalQueryPlan L₂ (M₂ p)) x (r₂.eval x.length)
        = ∑ _ : BitString (r₁.eval x.length),
            acceptCount (fun p => evalQueryPlan L₂ (M₂ p)) x (r₂.eval x.length) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, smul_eq_mul]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun s₁ _ => Finset.card_le_card fun s₂ hs₂ => ?_
          have h2 := (Finset.mem_filter.mp hs₂).2
          have h1 := hzero₁ x hx s₁
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [heval_app x s₁ s₂, h1]
          simpa using h2

/-- Mix two zero-sided `q`-query algorithms for `L` with a single fair coin flip. -/
private theorem zpp_coin_flip_mix {A L : Set (List Bool)} {q : ℕ}
    {r₁ r₂ : Polynomial ℕ}
    {M₁ M₂ : List Bool × List Bool → QueryPlan q (Option Bool)}
    {L₁ L₂ : Set (List Bool)}
    (hM₁ : ComputableInPolyTimeWithOracle A M₁ (encPair encBits encBits)
      (encQueryPlan q (encOption encBool)))
    (hM₂ : ComputableInPolyTimeWithOracle A M₂ (encPair encBits encBits)
      (encQueryPlan q (encOption encBool)))
    (hL₁ : L₁ ∈ NPWithOracle A encBits)
    (hL₂ : L₂ ∈ NPWithOracle A encBits)
    (hzero₁ : ∀ x (s : BitString (r₁.eval x.length)) (b : Bool),
      evalQueryPlan L₁ (M₁ (x, List.ofFn s)) = some b → (b = true ↔ x ∈ L))
    (hzero₂ : ∀ x (s : BitString (r₂.eval x.length)) (b : Bool),
      evalQueryPlan L₂ (M₂ (x, List.ofFn s)) = some b → (b = true ↔ x ∈ L)) :
    ∃ (M : List Bool × List Bool → QueryPlan q (Option Bool)) (L_ora : Set (List Bool)),
      ComputableInPolyTimeWithOracle A M (encPair encBits encBits)
        (encQueryPlan q (encOption encBool)) ∧
      L_ora ∈ NPWithOracle A encBits ∧
      (∀ x (s : BitString ((Polynomial.C 1 + (r₁ + r₂)).eval x.length)) (b : Bool),
        evalQueryPlan L_ora (M (x, List.ofFn s)) = some b → (b = true ↔ x ∈ L)) ∧
      (∀ x : List Bool,
        acceptCount (fun p => (evalQueryPlan L_ora (M p)).isSome) x
          ((Polynomial.C 1 + (r₁ + r₂)).eval x.length) =
        acceptCount (fun p => (evalQueryPlan L₁ (M₁ p)).isSome) x (r₁.eval x.length) *
          2 ^ (r₂.eval x.length) +
        2 ^ (r₁.eval x.length) *
          acceptCount (fun p => (evalQueryPlan L₂ (M₂ p)).isSome) x (r₂.eval x.length)) := by
  classical
  let L_ora : Set (List Bool) := taggedUnionNP L₁ L₂
  have hL_ora : L_ora ∈ NPWithOracle A encBits := taggedUnionNP_mem_NPWithOracle hL₁ hL₂
  let tagPlan (tag : Bool) : QueryPlan q (Option Bool) → QueryPlan q (Option Bool) :=
    fun pl => (fun i => tag :: pl.1 i, pl.2)
  let M : List Bool × List Bool → QueryPlan q (Option Bool) := fun p =>
    let r1n := r₁.eval p.1.length
    if p.2.headD false then
      tagPlan true (M₂ (p.1, p.2.tail.drop r1n))
    else
      tagPlan false (M₁ (p.1, p.2.tail.take r1n))
  have htag : ∀ tag : Bool, ComputableInPolyTime (tagPlan tag)
      (encQueryPlan q (encOption encBool)) (encQueryPlan q (encOption encBool)) := by
    intro tag
    refine (ComputableInPolyTime.pi fun i => ?_).prod (ComputableInPolyTime.snd _ _)
    have hqi : ComputableInPolyTime (fun pl : QueryPlan q (Option Bool) => pl.1 i)
        (encQueryPlan q (encOption encBool)) encBits :=
      (ComputableInPolyTime.pi_apply encBits i).comp (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [tag]) hqi
  have hM : ComputableInPolyTimeWithOracle A M (encPair encBits encBits)
      (encQueryPlan q (encOption encBool)) := by
    have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hc : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hhead : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.headD false)
        (encPair encBits encBits) encBool :=
      (by fun_prop : ComputableInPolyTime (fun u : List Bool => u.headD false) encBits encBool).comp
        hc
    have htail : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.tail)
        (encPair encBits encBits) encBits :=
      (by fun_prop : ComputableInPolyTime (fun u : List Bool => u.tail) encBits encBits).comp hc
    have hr1 := (ComputableInPolyTime.unary_eval r₁).comp (ComputableInPolyTime.length_bits.comp hx)
    have hrun₁ := (hM₁.preprocess (hx.prod (ComputableInPolyTime.bitsTakeWithInput htail hr1))).map
      (htag false)
    have hrun₂ := (hM₂.preprocess (hx.prod (ComputableInPolyTime.bitsDropWithInput htail hr1))).map
      (htag true)
    exact (hrun₁.prod hrun₂).map_with
      (g := fun p res => if p.2.headD false then res.2 else res.1)
      (ComputableInPolyTime.ite' (hhead.comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  have heval_split : ∀ (x : List Bool) (c : BitString 1)
      (s₁ : BitString (r₁.eval x.length)) (s₂ : BitString (r₂.eval x.length)),
      evalQueryPlan L_ora (M (x, List.ofFn (Fin.append c (Fin.append s₁ s₂)))) =
        if c 0 then evalQueryPlan L₂ (M₂ (x, List.ofFn s₂))
        else evalQueryPlan L₁ (M₁ (x, List.ofFn s₁)) := by
    intro x c s₁ s₂
    have hof : List.ofFn (Fin.append c (Fin.append s₁ s₂)) =
        c 0 :: List.ofFn (Fin.append s₁ s₂) := by
      rw [List.ofFn_fin_append, List.ofFn_succ, List.ofFn_zero]; rfl
    have htake : (List.ofFn (Fin.append s₁ s₂)).take (r₁.eval x.length) = List.ofFn s₁ :=
      take_ofFn_fin_append s₁ s₂
    have hdrop : (List.ofFn (Fin.append s₁ s₂)).drop (r₁.eval x.length) = List.ofFn s₂ :=
      drop_ofFn_fin_append s₁ s₂
    simp only [M, hof, List.headD_cons, List.tail_cons, htake, hdrop]
    cases c 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalQueryPlan_eq L_ora, evalQueryPlan_eq L₁]
      simp only [tagPlan, L_ora, mem_taggedUnionNP_false]
    · simp only [↓reduceIte]
      rw [evalQueryPlan_eq L_ora, evalQueryPlan_eq L₂]
      simp only [tagPlan, L_ora, mem_taggedUnionNP_true]
  refine ⟨M, L_ora, hM, hL_ora, ?_, ?_⟩
  · intro x s b hb
    have hlen : (Polynomial.C 1 + (r₁ + r₂)).eval x.length =
        1 + (r₁.eval x.length + r₂.eval x.length) := by simp
    let s' : BitString (1 + (r₁.eval x.length + r₂.eval x.length)) :=
      fun i => s (Fin.cast hlen.symm i)
    let c : BitString 1 := fun i => s' (Fin.castAdd _ i)
    let s₁ : BitString (r₁.eval x.length) := fun i => s' (Fin.natAdd 1 (Fin.castAdd _ i))
    let s₂ : BitString (r₂.eval x.length) := fun j => s' (Fin.natAdd 1 (Fin.natAdd _ j))
    have hsapp : Fin.append c (Fin.append s₁ s₂) = s' := funext fun i =>
      Fin.addCases (fun _ => by simp [Fin.append_left, c])
        (fun a => Fin.addCases (fun _ => by simp [Fin.append_right, Fin.append_left, s₁])
          (fun _ => by simp [Fin.append_right, s₂]) a) i
    have hs_eq : List.ofFn s = List.ofFn (Fin.append c (Fin.append s₁ s₂)) := by
      rw [hsapp]; exact List.ext_getElem (by simp only [List.length_ofFn]; exact hlen)
        fun _ _ _ => by simp [s']
    rw [hs_eq, heval_split x c s₁ s₂] at hb
    cases hc0 : c 0
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hb
      exact hzero₁ x s₁ b hb
    · simp only [hc0, ↓reduceIte] at hb
      exact hzero₂ x s₂ b hb
  · intro x
    have hlen : (Polynomial.C 1 + (r₁ + r₂)).eval x.length =
        1 + (r₁.eval x.length + r₂.eval x.length) := by simp
    rw [acceptCount, card_filter_bitString_cast hlen
      (fun bs => (evalQueryPlan L_ora (M (x, bs))).isSome = true)]
    have hsplit1 := card_filter_bitString_add 1 (r₁.eval x.length + r₂.eval x.length)
      (fun c rest => (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append c rest)))).isSome = true)
    have hceq1 : (Finset.univ.filter fun s :
          BitString (1 + (r₁.eval x.length + r₂.eval x.length)) =>
        (evalQueryPlan L_ora (M (x, List.ofFn s))).isSome = true).card =
        ∑ c : BitString 1,
          (Finset.univ.filter fun rest : BitString (r₁.eval x.length + r₂.eval x.length) =>
            (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append c rest)))).isSome = true).card := by
      refine Eq.trans ?_ hsplit1
      congr 1; ext s
      have hsf : Fin.append (fun i => s (Fin.castAdd _ i)) (fun j => s (Fin.natAdd 1 j)) = s :=
        funext fun i => Fin.addCases (fun _ => by simp [Fin.append_left])
          (fun _ => by simp [Fin.append_right]) i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsf]
    rw [hceq1]
    let eBool : BitString 1 ≃ Bool :=
      { toFun := fun c => c 0
        invFun := fun b _ => b
        left_inv := fun c => funext fun i => congrArg c (Subsingleton.elim 0 i)
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv eBool _
      (fun b => (Finset.univ.filter fun rest : BitString (r₁.eval x.length + r₂.eval x.length) =>
        (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append (fun _ : Fin 1 => b) rest)))).isSome =
          true).card)
      (fun c => by
        have hc : (fun _ : Fin 1 => eBool c) = c := eBool.left_inv c
        rw [hc]),
      Fintype.sum_bool, add_comm]
    congr 1
    · -- `b = false` branch: `M₁`
      have hsplit2 := card_filter_bitString_add (r₁.eval x.length) (r₂.eval x.length)
        (fun s₁ s₂ =>
          (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append (fun _ : Fin 1 => false)
            (Fin.append s₁ s₂))))).isSome = true)
      have hceq2 : (Finset.univ.filter fun rest : BitString (r₁.eval x.length + r₂.eval x.length) =>
          (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append (fun _ : Fin 1 => false) rest)))).isSome
            = true).card =
          ∑ s₁ : BitString (r₁.eval x.length),
            (Finset.univ.filter fun s₂ : BitString (r₂.eval x.length) =>
              (evalQueryPlan L₁ (M₁ (x, List.ofFn s₁))).isSome = true).card := by
        refine Eq.trans ?_ (hsplit2.trans ?_)
        · congr 1; ext rest
          have hsf : Fin.append (fun i => rest (Fin.castAdd _ i))
              (fun j => rest (Fin.natAdd _ j)) = rest := funext fun i =>
            Fin.addCases (fun _ => by simp [Fin.append_left])
              (fun _ => by simp [Fin.append_right]) i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsf]
        · refine Finset.sum_congr rfl fun s₁ _ => ?_
          congr 1; ext s₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            heval_split x (fun _ => false) s₁ s₂, Bool.false_eq_true, ↓reduceIte]
      rw [hceq2]
      calc ∑ s₁ : BitString (r₁.eval x.length),
              (Finset.univ.filter fun _ : BitString (r₂.eval x.length) =>
                (evalQueryPlan L₁ (M₁ (x, List.ofFn s₁))).isSome = true).card
          = ∑ s₁ : BitString (r₁.eval x.length),
              if (evalQueryPlan L₁ (M₁ (x, List.ofFn s₁))).isSome = true then
                2 ^ (r₂.eval x.length) else 0 := by
            refine Finset.sum_congr rfl fun s₁ _ => ?_
            split_ifs with h
            · simp [h, Fintype.card_bool, Fintype.card_fin]
            · simp [h]
        _ = acceptCount (fun p => (evalQueryPlan L₁ (M₁ p)).isSome) x (r₁.eval x.length) *
              2 ^ (r₂.eval x.length) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, acceptCount]
    · -- `b = true` branch: `M₂`
      have hsplit2 := card_filter_bitString_add (r₁.eval x.length) (r₂.eval x.length)
        (fun s₁ s₂ =>
          (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append (fun _ : Fin 1 => true)
            (Fin.append s₁ s₂))))).isSome = true)
      have hceq2 : (Finset.univ.filter fun rest : BitString (r₁.eval x.length + r₂.eval x.length) =>
          (evalQueryPlan L_ora (M (x, List.ofFn (Fin.append (fun _ : Fin 1 => true) rest)))).isSome
            = true).card =
          ∑ _ : BitString (r₁.eval x.length),
            (Finset.univ.filter fun s₂ : BitString (r₂.eval x.length) =>
              (evalQueryPlan L₂ (M₂ (x, List.ofFn s₂))).isSome = true).card := by
        refine Eq.trans ?_ (hsplit2.trans ?_)
        · congr 1; ext rest
          have hsf : Fin.append (fun i => rest (Fin.castAdd _ i))
              (fun j => rest (Fin.natAdd _ j)) = rest := funext fun i =>
            Fin.addCases (fun _ => by simp [Fin.append_left])
              (fun _ => by simp [Fin.append_right]) i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsf]
        · refine Finset.sum_congr rfl fun s₁ _ => ?_
          congr 1; ext s₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            heval_split x (fun _ => true) s₁ s₂, ↓reduceIte]
      rw [hceq2, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, smul_eq_mul, acceptCount]

end Helpers

public section

/-! ### Helpers for Theorem 2(ii) Plan Classification and Subset Selection -/

/-- Whether a 1-query zero-sided plan outputs a non-`⊥` value on both oracle answers
(`id`/`neg`). -/
@[expose]
def isFullPlanOpt (pl : QueryPlan 1 (Option Bool)) : Bool :=
  (pl.2 (fun _ => false)).isSome && (pl.2 (fun _ => true)).isSome

/-- Characterization of `isFullPlanOpt pl = true`. -/
theorem isFullPlanOpt_eq_true_iff (pl : QueryPlan 1 (Option Bool)) :
    isFullPlanOpt pl = true ↔
      (pl.2 (fun _ => false)).isSome = true ∧ (pl.2 (fun _ => true)).isSome = true := by
  simp only [isFullPlanOpt, Bool.and_eq_true]

/-- Classify a non-constant, non-full 1-query `Option Bool` plan by the unique `(a, b)` such that
`pl.2 (fun _ => a) = some b`. -/
@[expose]
def typeOfPlanOpt (pl : QueryPlan 1 (Option Bool)) : Bool × Bool :=
  match pl.2 (fun _ => false) with
  | some b => (false, b)
  | none => (true, (pl.2 (fun _ => true)).getD false)

/-- Characterization of non-constant, non-full 1-query `Option Bool` plans via `typeOfPlanOpt`. -/
theorem isFullPlanOpt_eq_false_iff (pl : QueryPlan 1 (Option Bool))
    (hnc : pl.2 (fun _ => false) ≠ pl.2 (fun _ => true)) :
    isFullPlanOpt pl = false →
      pl.2 (fun _ => (typeOfPlanOpt pl).1) = some (typeOfPlanOpt pl).2 ∧
      pl.2 (fun _ => !((typeOfPlanOpt pl).1)) = none := by
  intro hnf
  unfold isFullPlanOpt at hnf
  unfold typeOfPlanOpt
  cases h0 : pl.2 (fun _ => false) with
  | none =>
    cases h1 : pl.2 (fun _ => true) with
    | none => exact absurd (h0.trans h1.symm) hnc
    | some b => simp [h0]
  | some b =>
    cases h1 : pl.2 (fun _ => true) with
    | none => simp [h0, h1]
    | some b' => simp [h0, h1] at hnf

/-- Evaluation characterization for non-constant, non-full 1-query `Option Bool` plans. -/
theorem evalQueryPlan_nonFull_eq_some_iff (L' : Set (List Bool)) [DecidablePred (· ∈ L')]
    (pl : QueryPlan 1 (Option Bool))
    (hnc : pl.2 (fun _ => false) ≠ pl.2 (fun _ => true))
    (hnf : isFullPlanOpt pl = false) (b : Bool) :
    evalQueryPlan L' pl = some b ↔
      (typeOfPlanOpt pl).2 = b ∧ decide (pl.1 0 ∈ L') = (typeOfPlanOpt pl).1 := by
  obtain ⟨hsome, hnone⟩ := isFullPlanOpt_eq_false_iff pl hnc hnf
  rw [evalQueryPlan_eq L']
  have hfn : (fun i : Fin 1 => decide (pl.1 i ∈ L')) = fun _ => decide (pl.1 0 ∈ L') :=
    funext fun i => congrArg (fun j => decide (pl.1 j ∈ L')) (Subsingleton.elim i 0)
  rw [hfn]
  cases ha : (typeOfPlanOpt pl).1 <;> rw [ha] at hsome hnone <;>
    simp only [Bool.not_false, Bool.not_true] at hnone <;> cases hd : decide (pl.1 0 ∈ L')
  · simp [hsome]
  · simp [hnone]
  · simp [hnone]
  · simp [hsome]

/-- `isFullPlanOpt` is computable in polynomial time. -/
theorem computableInPolyTime_isFullPlanOpt :
    ComputableInPolyTime isFullPlanOpt (encQueryPlan 1 (encOption encBool)) encBool :=
  (ComputableInPolyTime.of_finite fun f : (Fin 1 → Bool) → Option Bool =>
    (f (fun _ => false)).isSome && (f (fun _ => true)).isSome).comp
    (ComputableInPolyTime.snd _ _)

/-- Extracting query strings of a given plan type `ab` is computable in polynomial time. -/
theorem computableInPolyTime_extractABQueries (ab : Bool × Bool) :
    ComputableInPolyTime
      (fun plans : List (QueryPlan 1 (Option Bool)) =>
        (plans.filter fun pl => !isFullPlanOpt pl && (typeOfPlanOpt pl == ab)).map fun pl =>
          pl.1 0)
      (encList (encQueryPlan 1 (encOption encBool))) (encList encBits) := by
  have hpred : ComputableInPolyTime
      (fun pl : QueryPlan 1 (Option Bool) => !isFullPlanOpt pl && (typeOfPlanOpt pl == ab))
      (encQueryPlan 1 (encOption encBool)) encBool :=
    (ComputableInPolyTime.of_finite fun f : (Fin 1 → Bool) → Option Bool =>
      let full := (f (fun _ => false)).isSome && (f (fun _ => true)).isSome
      let ty : Bool × Bool := match f (fun _ => false) with
        | some b => (false, b)
        | none => (true, (f (fun _ => true)).getD false)
      !full && (ty == ab)).comp (ComputableInPolyTime.snd _ _)
  have hq0 : ComputableInPolyTime (fun pl : QueryPlan 1 (Option Bool) => pl.1 0)
      (encQueryPlan 1 (encOption encBool)) encBits :=
    (ComputableInPolyTime.pi_apply encBits 0).comp (ComputableInPolyTime.fst _ _)
  exact ComputableInPolyTime.mapWith (encP := encBool)
    (hq0.comp (ComputableInPolyTime.snd encBool (encQueryPlan 1 (encOption encBool))))
    (ComputableInPolyTime.const (encOut := encBool) true)
    (ComputableInPolyTime.filter hpred)

/-- Select a `k`-element subset `P ⊆ Bool × Bool` (`k ∈ {1, 2, 3}`) from the four type counts
`(n00, n01, n10, n11)` as in Section 4.1.2 of Watson (ICALP 2019). -/
@[expose]
def selectP : ℕ → ℕ → ℕ → ℕ → ℕ → List (Bool × Bool)
  | 1, n00, n01, n10, n11 =>
    if decide (n00 + n10 ≤ n01 + n11) then
      [if decide (n01 ≤ n11) then (true, true) else (false, true)]
    else
      [if decide (n00 ≤ n10) then (true, false) else (false, false)]
  | 2, n00, n01, n10, n11 =>
    let tot := n00 + n01 + n10 + n11
    if decide (3 * (n00 + n10) ≤ tot) then
      [(false, true), (true, true)]
    else if decide (3 * (n01 + n11) ≤ tot) then
      [(false, false), (true, false)]
    else
      [if decide (n00 ≤ n10) then (true, false) else (false, false),
       if decide (n01 ≤ n11) then (true, true) else (false, true)]
  | _, n00, n01, n10, n11 =>
    if decide (n00 ≤ n01) && decide (n00 ≤ n10) && decide (n00 ≤ n11) then
      [(false, true), (true, false), (true, true)]
    else if decide (n01 ≤ n10) && decide (n01 ≤ n11) then
      [(false, false), (true, false), (true, true)]
    else if decide (n10 ≤ n11) then
      [(false, false), (false, true), (true, true)]
    else
      [(false, false), (false, true), (true, false)]

/-- Explicit branch equation for `selectP 1`. -/
theorem selectP_one (n00 n01 n10 n11 : ℕ) :
    selectP 1 n00 n01 n10 n11 =
      if decide (n00 + n10 ≤ n01 + n11) then
        [if decide (n01 ≤ n11) then (true, true) else (false, true)]
      else
        [if decide (n00 ≤ n10) then (true, false) else (false, false)] := rfl

/-- Explicit branch equation for `selectP 2`. -/
theorem selectP_two (n00 n01 n10 n11 : ℕ) :
    selectP 2 n00 n01 n10 n11 =
      let tot := n00 + n01 + n10 + n11
      if decide (3 * (n00 + n10) ≤ tot) then
        [(false, true), (true, true)]
      else if decide (3 * (n01 + n11) ≤ tot) then
        [(false, false), (true, false)]
      else
        [if decide (n00 ≤ n10) then (true, false) else (false, false),
         if decide (n01 ≤ n11) then (true, true) else (false, true)] := rfl

/-- Explicit branch equation for `selectP 3`. -/
theorem selectP_three (n00 n01 n10 n11 : ℕ) :
    selectP 3 n00 n01 n10 n11 =
      if decide (n00 ≤ n01) && decide (n00 ≤ n10) && decide (n00 ≤ n11) then
        [(false, true), (true, false), (true, true)]
      else if decide (n01 ≤ n10) && decide (n01 ≤ n11) then
        [(false, false), (true, false), (true, true)]
      else if decide (n10 ≤ n11) then
        [(false, false), (false, true), (true, true)]
      else
        [(false, false), (false, true), (true, false)] := rfl

/-- `selectP k ...` has length `k` for `1 ≤ k ≤ 3`. -/
theorem selectP_length {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (n00 n01 n10 n11 : ℕ) :
    (selectP k n00 n01 n10 n11).length = k := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl <;> (simp only [selectP]; split_ifs <;> rfl)

/-- Key pigeonhole property of `selectP` (Section 4.1.2): whenever the total hits `H0 + H1` for the
true output bit `b` exceed `(n00 + n01 + n10 + n11) / (k + 1)`, at least one of `(false, b)` or
`(true, b)` with positive hit count belongs to `selectP k n00 n01 n10 n11`. -/
theorem selectP_hit {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (n00 n01 n10 n11 H0 H1 : ℕ) (b : Bool)
    (hH0 : H0 ≤ if b then n01 else n00)
    (hH1 : H1 ≤ if b then n11 else n10)
    (hgt : n00 + n01 + n10 + n11 < (k + 1) * (H0 + H1)) :
    ∃ ab ∈ selectP k n00 n01 n10 n11,
      (ab = (false, b) ∧ 0 < H0) ∨ (ab = (true, b) ∧ 0 < H1) := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hH0 hH1 <;> simp only [selectP]
    · have h1 : ¬ (n00 + n10 ≤ n01 + n11) := by omega
      simp only [decide_eq_true_eq, h1, ↓reduceIte]
      split_ifs with h2
      · exact ⟨(true, false), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · exact ⟨(false, false), by simp, Or.inl ⟨rfl, by omega⟩⟩
    · have h1 : n00 + n10 ≤ n01 + n11 := by omega
      simp only [decide_eq_true_eq, h1, ↓reduceIte]
      split_ifs with h2
      · exact ⟨(true, true), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · exact ⟨(false, true), by simp, Or.inl ⟨rfl, by omega⟩⟩
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hH0 hH1 <;> simp only [selectP]
    · have h1 : ¬ (3 * (n00 + n10) ≤ n00 + n01 + n10 + n11) := by omega
      simp only [decide_eq_true_eq, h1, ↓reduceIte]
      split_ifs with h2 h3 h4
      · by_cases h0pos : 0 < H0
        · exact ⟨(false, false), by simp, Or.inl ⟨rfl, h0pos⟩⟩
        · exact ⟨(true, false), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · exact ⟨(true, false), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · exact ⟨(true, false), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · exact ⟨(false, false), by simp, Or.inl ⟨rfl, by omega⟩⟩
      · exact ⟨(false, false), by simp, Or.inl ⟨rfl, by omega⟩⟩
    · have h2 : ¬ (3 * (n01 + n11) ≤ n00 + n01 + n10 + n11) := by omega
      simp only [decide_eq_true_eq, h2, ↓reduceIte]
      split_ifs with h1 h3 h4
      · by_cases h0pos : 0 < H0
        · exact ⟨(false, true), by simp, Or.inl ⟨rfl, h0pos⟩⟩
        · exact ⟨(true, true), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · exact ⟨(true, true), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · exact ⟨(false, true), by simp, Or.inl ⟨rfl, by omega⟩⟩
      · exact ⟨(true, true), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · exact ⟨(false, true), by simp, Or.inl ⟨rfl, by omega⟩⟩
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hH0 hH1 <;> simp only [selectP]
    · split_ifs with h1 h2 h3
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact ⟨(true, false), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · by_cases h0pos : 0 < H0
        · exact ⟨(false, false), by simp, Or.inl ⟨rfl, h0pos⟩⟩
        · exact ⟨(true, false), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3
        exact ⟨(false, false), by simp, Or.inl ⟨rfl, by omega⟩⟩
      · by_cases h0pos : 0 < H0
        · exact ⟨(false, false), by simp, Or.inl ⟨rfl, h0pos⟩⟩
        · exact ⟨(true, false), by simp, Or.inr ⟨rfl, by omega⟩⟩
    · split_ifs with h1 h2 h3
      · by_cases h0pos : 0 < H0
        · exact ⟨(false, true), by simp, Or.inl ⟨rfl, h0pos⟩⟩
        · exact ⟨(true, true), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
        exact ⟨(true, true), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · by_cases h0pos : 0 < H0
        · exact ⟨(false, true), by simp, Or.inl ⟨rfl, h0pos⟩⟩
        · exact ⟨(true, true), by simp, Or.inr ⟨rfl, by omega⟩⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3
        exact ⟨(false, true), by simp, Or.inl ⟨rfl, by omega⟩⟩

/-- Every element of `Fin k` is hit by exactly `q` cyclic shifts of a window of length `q ≤ k`. -/
theorem card_cyclic_window_hit {k q : ℕ} (hqk : q ≤ k) (idx : Fin k) :
    (Finset.univ.filter fun j : Fin k => ∃ i : Fin q, (j.val + i.val) % k = idx.val).card = q := by
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) idx.isLt
  let f : Fin q → Fin k := fun i => ⟨(idx.val + k - i.val) % k, Nat.mod_lt _ hkpos⟩
  suffices h : (Finset.univ : Finset (Fin q)).card =
      (Finset.univ.filter fun j : Fin k => ∃ i : Fin q, (j.val + i.val) % k = idx.val).card by
    simpa [Fintype.card_fin] using h.symm
  refine Finset.card_bij (fun i _ => f i) (fun i _ => ?_) (fun i₁ _ i₂ _ heq => ?_)
    (fun j hj => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨i, ?_⟩
    simp only [f]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : idx.val + k - i.val + i.val = idx.val + k := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
  · have hval : (idx.val + k - i₁.val) % k = (idx.val + k - i₂.val) % k := congrArg Fin.val heq
    by_cases hlt1 : idx.val + k - i₁.val < k <;> by_cases hlt2 : idx.val + k - i₂.val < k
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval; exact Fin.ext (by omega)
    · have hm2 : (idx.val + k - i₂.val) % k = idx.val - i₂.val := by
        rw [show idx.val + k - i₂.val = (idx.val - i₂.val) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt hlt1, hm2] at hval; omega
    · have hm1 : (idx.val + k - i₁.val) % k = idx.val - i₁.val := by
        rw [show idx.val + k - i₁.val = (idx.val - i₁.val) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hm1, Nat.mod_eq_of_lt hlt2] at hval; omega
    · have hm1 : (idx.val + k - i₁.val) % k = idx.val - i₁.val := by
        rw [show idx.val + k - i₁.val = (idx.val - i₁.val) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hm2 : (idx.val + k - i₂.val) % k = idx.val - i₂.val := by
        rw [show idx.val + k - i₂.val = (idx.val - i₂.val) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2] at hval; exact Fin.ext (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨i, hi⟩ := hj
    refine ⟨i, Finset.mem_univ _, Fin.ext ?_⟩
    simp only [f]
    have hmod_cases : j.val + i.val = idx.val ∨ j.val + i.val = idx.val + k := by
      have hlt : j.val + i.val < 2 * k := by omega
      by_cases hlt1 : j.val + i.val < k
      · left; rwa [Nat.mod_eq_of_lt hlt1] at hi
      · right
        have hsub : (j.val + i.val) % k = j.val + i.val - k := by
          conv_lhs => rw [show j.val + i.val = (j.val + i.val - k) + k by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    rcases hmod_cases with heq | heq
    · rw [show idx.val + k - i.val = j.val + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.isLt]
    · rw [show idx.val + k - i.val = j.val by omega, Nat.mod_eq_of_lt j.isLt]

/-! ### Theorem 2(i): `k = 4` (`ZPP_{>0}^{NP[1]} ⊆ ZPP_{q/4>}^{NP||[q]}` and Exact `q/4`) -/

/-- **Theorem 2(i) exact (`q = 1`, relativized)**:
`ZPP_{>0}^{NP[1], A} ⊆ ZPP_{1/4}^{NP[1], A}`. -/
theorem theorem2_i_q1_relativized (A : Set (List Bool)) :
    ZPPNPAboveWithOracle A 1 0 ⊆ ZPPNPWithOracle A 1 (fun _ => 1 / 4) := by
  intro L hL
  have hL_rp : L ∈ RPNPWithOracle A 1 (fun _ => 1 / 2) :=
    theorem3_rp_gt_zero_half_relativized A (ZPPNPAboveWithOracle_subset_RPNPAboveWithOracle hL)
  have hLc_rp : Lᶜ ∈ RPNPWithOracle A 1 (fun _ => 1 / 2) :=
    theorem3_rp_gt_zero_half_relativized A
      (ZPPNPAboveWithOracle_subset_RPNPAboveWithOracle (compl_mem_ZPPNPAboveWithOracle hL))
  rw [mem_RPNPWithOracle_iff] at hL_rp hLc_rp
  obtain ⟨r₁, M₁, L₁, hM₁, hL₁, hdec₁⟩ := hL_rp
  obtain ⟨r₂, M₂, L₂, hM₂, hL₂, hdec₂⟩ := hLc_rp
  let liftT : QueryPlan 1 Bool → QueryPlan 1 (Option Bool) :=
    fun pl => (pl.1, fun ans => if pl.2 ans then some true else none)
  let liftF : QueryPlan 1 Bool → QueryPlan 1 (Option Bool) :=
    fun pl => (pl.1, fun ans => if pl.2 ans then some false else none)
  have hliftT : ComputableInPolyTime liftT (encQueryPlan 1 encBool)
      (encQueryPlan 1 (encOption encBool)) :=
    (ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.pi fun ans =>
      ComputableInPolyTime.ite'
        ((ComputableInPolyTime.pi_apply encBool ans).comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const (some true)) (ComputableInPolyTime.const none))
  have hliftF : ComputableInPolyTime liftF (encQueryPlan 1 encBool)
      (encQueryPlan 1 (encOption encBool)) :=
    (ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.pi fun ans =>
      ComputableInPolyTime.ite'
        ((ComputableInPolyTime.pi_apply encBool ans).comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const (some false)) (ComputableInPolyTime.const none))
  obtain ⟨M, L_ora, hM, hL_ora, hzero, hacc⟩ := zpp_coin_flip_mix (L := L)
    (hM₁.map hliftT) (hM₂.map hliftF) hL₁ hL₂
    (fun x s b hb => by
      classical
      have hval : evalQueryPlan L₁ (liftT (M₁ (x, List.ofFn s))) =
          if evalQueryPlan L₁ (M₁ (x, List.ofFn s)) then some true else none := by
        rw [evalQueryPlan_eq L₁, evalQueryPlan_eq L₁]
      rw [hval] at hb
      cases hv : evalQueryPlan L₁ (M₁ (x, List.ofFn s))
      · simp [hv] at hb
      · simp only [hv, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        have hxMem : x ∈ L := by
          by_contra hnot; have := (hdec₁ x).1 hnot s; simp [hv] at this
        simp [hxMem])
    (fun x s b hb => by
      classical
      have hval : evalQueryPlan L₂ (liftF (M₂ (x, List.ofFn s))) =
          if evalQueryPlan L₂ (M₂ (x, List.ofFn s)) then some false else none := by
        rw [evalQueryPlan_eq L₂, evalQueryPlan_eq L₂]
      rw [hval] at hb
      cases hv : evalQueryPlan L₂ (M₂ (x, List.ofFn s))
      · simp [hv] at hb
      · simp only [hv, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        have hxNot : x ∉ L := by
          intro hx; have := (hdec₂ x).1 (by simpa using hx) s; simp [hv] at this
        simp [hxNot])
  rw [mem_ZPPNPWithOracle_iff]
  refine ⟨Polynomial.C 1 + (r₁ + r₂), M, L_ora, hM, hL_ora, fun x => ⟨hzero x, ?_⟩⟩
  rw [hacc x]
  have hpow : (2 : ℝ) ^ ((Polynomial.C 1 + (r₁ + r₂)).eval x.length) =
      2 * ((2 : ℝ) ^ (r₁.eval x.length) * (2 : ℝ) ^ (r₂.eval x.length)) := by
    simp [pow_add]
  rw [hpow]
  have heq₁ : acceptCount (fun p => (evalQueryPlan L₁ (liftT (M₁ p))).isSome) x (r₁.eval x.length) =
      acceptCount (fun p => evalQueryPlan L₁ (M₁ p)) x (r₁.eval x.length) := by
    classical
    simp only [acceptCount]
    congr 1; ext s
    have hval : evalQueryPlan L₁ (liftT (M₁ (x, List.ofFn s))) =
        if evalQueryPlan L₁ (M₁ (x, List.ofFn s)) then some true else none := by
      rw [evalQueryPlan_eq L₁, evalQueryPlan_eq L₁]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval]
    cases evalQueryPlan L₁ (M₁ (x, List.ofFn s)) <;> simp
  have heq₂ : acceptCount (fun p => (evalQueryPlan L₂ (liftF (M₂ p))).isSome) x (r₂.eval x.length) =
      acceptCount (fun p => evalQueryPlan L₂ (M₂ p)) x (r₂.eval x.length) := by
    classical
    simp only [acceptCount]
    congr 1; ext s
    have hval : evalQueryPlan L₂ (liftF (M₂ (x, List.ofFn s))) =
        if evalQueryPlan L₂ (M₂ (x, List.ofFn s)) then some false else none := by
      rw [evalQueryPlan_eq L₂, evalQueryPlan_eq L₂]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval]
    cases evalQueryPlan L₂ (M₂ (x, List.ofFn s)) <;> simp
  rw [heq₁, heq₂]
  push_cast
  by_cases hx : x ∈ L
  · have h1 := (hdec₁ x).2 hx
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (r₁.eval x.length) *
        (acceptCount (fun p => evalQueryPlan L₂ (M₂ p)) x (r₂.eval x.length) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r₂.eval x.length))
    linarith
  · have h2 := (hdec₂ x).2 hx
    have h1 : (0 : ℝ) ≤ (acceptCount (fun p => evalQueryPlan L₁ (M₁ p)) x (r₁.eval x.length) : ℝ) *
        (2 : ℝ) ^ (r₂.eval x.length) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r₁.eval x.length))
    linarith

/-- **Theorem 2(i) exact (`q = 2`, relativized)**:
`ZPP_{>0}^{NP[1], A} ⊆ ZPP_{1/2}^{NP||[2], A}`. -/
theorem theorem2_i_q2_relativized (A : Set (List Bool)) :
    ZPPNPAboveWithOracle A 1 0 ⊆ ZPPNPWithOracle A 2 (fun _ => 1 / 2) := by
  intro L hL
  have hL_rp : L ∈ RPNPWithOracle A 1 (fun _ => 1 / 2) :=
    theorem3_rp_gt_zero_half_relativized A (ZPPNPAboveWithOracle_subset_RPNPAboveWithOracle hL)
  have hLc_rp : Lᶜ ∈ RPNPWithOracle A 1 (fun _ => 1 / 2) :=
    theorem3_rp_gt_zero_half_relativized A
      (ZPPNPAboveWithOracle_subset_RPNPAboveWithOracle (compl_mem_ZPPNPAboveWithOracle hL))
  rw [mem_RPNPWithOracle_iff] at hL_rp hLc_rp
  obtain ⟨r₁, M₁, L₁, hM₁, hL₁, hdec₁⟩ := hL_rp
  obtain ⟨r₂, M₂, L₂, hM₂, hL₂, hdec₂⟩ := hLc_rp
  obtain ⟨M, L_ora, hM, hL_ora, hzero, hpos, hneg⟩ := zpp_parallel_of_rp_pair hM₁ hM₂ hL₁ hL₂
    (fun x hx => (hdec₁ x).1 hx) (fun x hx => (hdec₂ x).1 (by simpa using hx))
  rw [mem_ZPPNPWithOracle_iff]
  refine ⟨r₁ + r₂, M, L_ora, hM, hL_ora, fun x => ⟨hzero x, ?_⟩⟩
  have hpow : (2 : ℝ) ^ ((r₁ + r₂).eval x.length) =
      (2 : ℝ) ^ (r₁.eval x.length) * (2 : ℝ) ^ (r₂.eval x.length) := by simp [pow_add]
  rw [hpow]
  by_cases hx : x ∈ L
  · have h1 := (hdec₁ x).2 hx
    have hc : ((acceptCount (fun p => evalQueryPlan L₁ (M₁ p)) x (r₁.eval x.length) *
        2 ^ (r₂.eval x.length) : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr (hpos x hx)
    push_cast at hc
    have hmul := mul_le_mul_of_nonneg_right h1
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r₂.eval x.length))
    linarith
  · have h2 := (hdec₂ x).2 hx
    have hc : ((2 ^ (r₁.eval x.length) *
        acceptCount (fun p => evalQueryPlan L₂ (M₂ p)) x (r₂.eval x.length) : ℕ) : ℝ) ≤ _ :=
      Nat.cast_le.mpr (hneg x hx)
    push_cast at hc
    have hmul := mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r₁.eval x.length))
    linarith

/-- **Theorem 2(i) exact (`q = 3`, relativized)**:
`ZPP_{>0}^{NP[1], A} ⊆ ZPP_{3/4}^{NP||[3], A}`. -/
theorem theorem2_i_q3_relativized (A : Set (List Bool)) :
    ZPPNPAboveWithOracle A 1 0 ⊆ ZPPNPWithOracle A 3 (fun _ => 3 / 4) := by
  intro L hL
  obtain ⟨e₁, hL1⟩ := theorem3_rp_gt_zero_half_boost_relativized A
    (ZPPNPAboveWithOracle_subset_RPNPAboveWithOracle hL)
  obtain ⟨e₂, hLc1⟩ := theorem3_rp_gt_zero_half_boost_relativized A
    (ZPPNPAboveWithOracle_subset_RPNPAboveWithOracle (compl_mem_ZPPNPAboveWithOracle hL))
  let d : ℕ := max e₁ e₂ + 1
  have hL2 : L ∈ RPNPWithOracle A 2 (fun n => 1 - ((2 : ℝ) ^ (n ^ d))⁻¹) :=
    (mem_RPNPBelowWithOracle_iff.mp (theorem3_rp_gt_zero_two_queries_relativized A
      (ZPPNPAboveWithOracle_subset_RPNPAboveWithOracle hL))) d
  have hLc2 : Lᶜ ∈ RPNPWithOracle A 2 (fun n => 1 - ((2 : ℝ) ^ (n ^ d))⁻¹) :=
    (mem_RPNPBelowWithOracle_iff.mp (theorem3_rp_gt_zero_two_queries_relativized A
      (ZPPNPAboveWithOracle_subset_RPNPAboveWithOracle (compl_mem_ZPPNPAboveWithOracle hL)))) d
  rw [mem_RPNPWithOracle_iff] at hL1 hLc1 hL2 hLc2
  obtain ⟨r₁, M₁, L₁, hM₁, hL₁, hdec₁⟩ := hL1
  obtain ⟨r₁c, M₁c, L₁c, hM₁c, hL₁c, hdec₁c⟩ := hLc1
  obtain ⟨r₂, M₂, L₂, hM₂, hL₂, hdec₂⟩ := hL2
  obtain ⟨r₂c, M₂c, L₂c, hM₂c, hL₂c, hdec₂c⟩ := hLc2
  -- Branch A: `(M₁, M₂c)` (`1 + 2 = 3` queries); Branch B: `(M₂, M₁c)` (`2 + 1 = 3` queries)
  obtain ⟨MA, LA, hMA, hLA, hzeroA, hposA, hnegA⟩ := zpp_parallel_of_rp_pair hM₁ hM₂c hL₁ hL₂c
    (fun x hx => (hdec₁ x).1 hx) (fun x hx => (hdec₂c x).1 (by simpa using hx))
  obtain ⟨MB, LB, hMB, hLB, hzeroB, hposB, hnegB⟩ := zpp_parallel_of_rp_pair hM₂ hM₁c hL₂ hL₁c
    (fun x hx => (hdec₂ x).1 hx) (fun x hx => (hdec₁c x).1 (by simpa using hx))
  obtain ⟨M, L_ora, hM, hL_ora, hzero, hacc⟩ :=
    zpp_coin_flip_mix hMA hMB hLA hLB hzeroA hzeroB
  refine mem_ZPPNPWithOracle_of_ge 2 (fun _ _ => by norm_num)
    ⟨Polynomial.C 1 + ((r₁ + r₂c) + (r₂ + r₁c)), M, L_ora, hM, hL_ora, fun x hxlen =>
      ⟨hzero x, ?_⟩⟩
  let n := x.length
  have hn2 : 2 ≤ n := hxlen
  have hd_ge₁ : n ^ e₁ + 1 ≤ n ^ d := by
    have hpow : n ^ e₁ ≤ n ^ max e₁ e₂ := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hpos : 1 ≤ n ^ max e₁ e₂ := Nat.one_le_pow _ _ (by omega)
    have hstep : 2 * n ^ max e₁ e₂ ≤ n ^ d := by
      dsimp only [d]; rw [pow_succ']; exact Nat.mul_le_mul_right _ hn2
    omega
  have hd_ge₂ : n ^ e₂ + 1 ≤ n ^ d := by
    have hpow : n ^ e₂ ≤ n ^ max e₁ e₂ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hpos : 1 ≤ n ^ max e₁ e₂ := Nat.one_le_pow _ _ (by omega)
    have hstep : 2 * n ^ max e₁ e₂ ≤ n ^ d := by
      dsimp only [d]; rw [pow_succ']; exact Nat.mul_le_mul_right _ hn2
    omega
  have hinv₁ : ((2 : ℝ) ^ (n ^ d))⁻¹ ≤ ((2 : ℝ) ^ (n ^ e₁ + 1))⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by decide) hd_ge₁)
  have hinv₂ : ((2 : ℝ) ^ (n ^ d))⁻¹ ≤ ((2 : ℝ) ^ (n ^ e₂ + 1))⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by decide) hd_ge₂)
  rw [hacc x]
  let rA := (r₁ + r₂c).eval n
  let rB := (r₂ + r₁c).eval n
  have hpow_tot : (2 : ℝ) ^ ((Polynomial.C 1 + ((r₁ + r₂c) + (r₂ + r₁c))).eval n) =
      2 * ((2 : ℝ) ^ rA * (2 : ℝ) ^ rB) := by
    simp [rA, rB, pow_add]
  have hpowA : (2 : ℝ) ^ rA = (2 : ℝ) ^ (r₁.eval n) * (2 : ℝ) ^ (r₂c.eval n) := by
    simp [rA, pow_add]
  have hpowB : (2 : ℝ) ^ rB = (2 : ℝ) ^ (r₂.eval n) * (2 : ℝ) ^ (r₁c.eval n) := by
    simp [rB, pow_add]
  change (3 / 4 : ℝ) * (2 : ℝ) ^ ((Polynomial.C 1 + ((r₁ + r₂c) + (r₂ + r₁c))).eval n) ≤ _
  rw [hpow_tot]
  push_cast
  by_cases hx : x ∈ L
  · have hA1 : (1 / 2 + ((2 : ℝ) ^ (n ^ e₁ + 1))⁻¹) * (2 : ℝ) ^ rA ≤
        (acceptCount (fun p => (evalQueryPlan LA (MA p)).isSome) x rA : ℝ) := by
      have hc : ((acceptCount (fun p => evalQueryPlan L₁ (M₁ p)) x (r₁.eval n) *
          2 ^ (r₂c.eval n) : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr (hposA x hx)
      push_cast at hc
      have h1 := mul_le_mul_of_nonneg_right ((hdec₁ x).2 hx)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r₂c.eval n))
      rw [hpowA]; linarith
    have hB1 : (1 - ((2 : ℝ) ^ (n ^ d))⁻¹) * (2 : ℝ) ^ rB ≤
        (acceptCount (fun p => (evalQueryPlan LB (MB p)).isSome) x rB : ℝ) := by
      have hc : ((acceptCount (fun p => evalQueryPlan L₂ (M₂ p)) x (r₂.eval n) *
          2 ^ (r₁c.eval n) : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr (hposB x hx)
      push_cast at hc
      have h2 := mul_le_mul_of_nonneg_right ((hdec₂ x).2 hx)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r₁c.eval n))
      rw [hpowB]; linarith
    have hmulA := mul_le_mul_of_nonneg_right hA1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ rB)
    have hmulB := mul_le_mul_of_nonneg_left hB1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ rA)
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ rA * (2 : ℝ) ^ rB := by positivity
    nlinarith only [hmulA, hmulB, hinv₁, h2pos]
  · have hA1 : (1 - ((2 : ℝ) ^ (n ^ d))⁻¹) * (2 : ℝ) ^ rA ≤
        (acceptCount (fun p => (evalQueryPlan LA (MA p)).isSome) x rA : ℝ) := by
      have hc : ((2 ^ (r₁.eval n) *
          acceptCount (fun p => evalQueryPlan L₂c (M₂c p)) x (r₂c.eval n) : ℕ) : ℝ) ≤ _ :=
        Nat.cast_le.mpr (hnegA x hx)
      push_cast at hc
      have h1 := mul_le_mul_of_nonneg_left ((hdec₂c x).2 hx)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r₁.eval n))
      rw [hpowA]; linarith
    have hB1 : (1 / 2 + ((2 : ℝ) ^ (n ^ e₂ + 1))⁻¹) * (2 : ℝ) ^ rB ≤
        (acceptCount (fun p => (evalQueryPlan LB (MB p)).isSome) x rB : ℝ) := by
      have hc : ((2 ^ (r₂.eval n) *
          acceptCount (fun p => evalQueryPlan L₁c (M₁c p)) x (r₁c.eval n) : ℕ) : ℝ) ≤ _ :=
        Nat.cast_le.mpr (hnegB x hx)
      push_cast at hc
      have h2 := mul_le_mul_of_nonneg_left ((hdec₁c x).2 hx)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r₂.eval n))
      rw [hpowB]; linarith
    have hmulA := mul_le_mul_of_nonneg_right hA1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ rB)
    have hmulB := mul_le_mul_of_nonneg_left hB1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ rA)
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ rA * (2 : ℝ) ^ rB := by positivity
    nlinarith only [hmulA, hmulB, hinv₂, h2pos]

/-- **Theorem 2(i) (`q = 4`, relativized)**:
`ZPP_{>0}^{NP[1], A} ⊆ ZPP_{1>}^{NP||[4], A}`. -/
theorem theorem2_i_q4_relativized (A : Set (List Bool)) :
    ZPPNPAboveWithOracle A 1 0 ⊆ ZPPNPBelowWithOracle A 4 1 := by
  intro L hL
  rw [mem_ZPPNPBelowWithOracle_iff]
  intro d
  have hL2 : L ∈ RPNPWithOracle A 2 (fun n => 1 - ((2 : ℝ) ^ (n ^ d))⁻¹) :=
    (mem_RPNPBelowWithOracle_iff.mp (theorem3_rp_gt_zero_two_queries_relativized A
      (ZPPNPAboveWithOracle_subset_RPNPAboveWithOracle hL))) d
  have hLc2 : Lᶜ ∈ RPNPWithOracle A 2 (fun n => 1 - ((2 : ℝ) ^ (n ^ d))⁻¹) :=
    (mem_RPNPBelowWithOracle_iff.mp (theorem3_rp_gt_zero_two_queries_relativized A
      (ZPPNPAboveWithOracle_subset_RPNPAboveWithOracle (compl_mem_ZPPNPAboveWithOracle hL)))) d
  rw [mem_RPNPWithOracle_iff] at hL2 hLc2
  obtain ⟨r₁, M₁, L₁, hM₁, hL₁, hdec₁⟩ := hL2
  obtain ⟨r₂, M₂, L₂, hM₂, hL₂, hdec₂⟩ := hLc2
  obtain ⟨M, L_ora, hM, hL_ora, hzero, hpos, hneg⟩ := zpp_parallel_of_rp_pair hM₁ hM₂ hL₁ hL₂
    (fun x hx => (hdec₁ x).1 hx) (fun x hx => (hdec₂ x).1 (by simpa using hx))
  rw [mem_ZPPNPWithOracle_iff]
  refine ⟨r₁ + r₂, M, L_ora, hM, hL_ora, fun x => ⟨hzero x, ?_⟩⟩
  have hpow : (2 : ℝ) ^ ((r₁ + r₂).eval x.length) =
      (2 : ℝ) ^ (r₁.eval x.length) * (2 : ℝ) ^ (r₂.eval x.length) := by simp [pow_add]
  rw [hpow]
  by_cases hx : x ∈ L
  · have hc : ((acceptCount (fun p => evalQueryPlan L₁ (M₁ p)) x (r₁.eval x.length) *
        2 ^ (r₂.eval x.length) : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr (hpos x hx)
    push_cast at hc
    have hmul := mul_le_mul_of_nonneg_right ((hdec₁ x).2 hx)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r₂.eval x.length))
    linarith
  · have hc : ((2 ^ (r₁.eval x.length) *
        acceptCount (fun p => evalQueryPlan L₂ (M₂ p)) x (r₂.eval x.length) : ℕ) : ℝ) ≤ _ :=
      Nat.cast_le.mpr (hneg x hx)
    push_cast at hc
    have hmul := mul_le_mul_of_nonneg_left ((hdec₂ x).2 hx)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r₁.eval x.length))
    linarith

/-- **Theorem 2(i) exact (`1 ≤ q < 4`, relativized)**:
`ZPP_{>0}^{NP[1], A} ⊆ ZPP_{q/4}^{NP||[q], A}`. -/
theorem theorem2_i_exact_relativized (A : Set (List Bool)) {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q < 4) :
    ZPPNPAboveWithOracle A 1 0 ⊆ ZPPNPWithOracle A q (fun _ => (q : ℝ) / 4) := by
  have hq_cases : q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hq_cases with rfl | rfl | rfl
  · simpa using theorem2_i_q1_relativized A
  · intro L hL
    have := theorem2_i_q2_relativized A hL
    exact ZPPNPWithOracle_mono (fun _ => by norm_num) this
  · simpa using theorem2_i_q3_relativized A

/-- **Theorem 2(i) (relativized, `1 ≤ q ≤ 4`)**:
`ZPP_{>0}^{NP[1], A} ⊆ ZPP_{q/4>}^{NP||[q], A}`. -/
theorem theorem2_i_relativized (A : Set (List Bool)) {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    ZPPNPAboveWithOracle A 1 0 ⊆ ZPPNPBelowWithOracle A q ((q : ℝ) / 4) := by
  rcases Nat.lt_or_eq_of_le hq4 with hlt | rfl
  · intro L hL
    rw [mem_ZPPNPBelowWithOracle_iff]
    intro d
    exact ZPPNPWithOracle_mono (fun n => by
      have : (0 : ℝ) ≤ ((2 : ℝ) ^ (n ^ d))⁻¹ := by positivity
      linarith) (theorem2_i_exact_relativized A hq1 hlt hL)
  · intro L hL
    simpa [show ((4 : ℕ) : ℝ) / 4 = 1 by norm_num] using theorem2_i_q4_relativized A hL

/-- **Theorem 2(i) (unrelativized, `1 ≤ q ≤ 4`)**: `ZPP_{>0}^{NP[1]} ⊆ ZPP_{q/4>}^{NP||[q]}`. -/
theorem theorem2_i {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    ZPPNPAbove 1 0 ⊆ ZPPNPBelow q ((q : ℝ) / 4) :=
  theorem2_i_relativized ∅ hq1 hq4

/-- **Theorem 2(i) exact (unrelativized, `1 ≤ q < 4`)**:
`ZPP_{>0}^{NP[1]} ⊆ ZPP_{q/4}^{NP||[q]}`. -/
theorem theorem2_i_exact {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q < 4) :
    ZPPNPAbove 1 0 ⊆ ZPPNP q (fun _ => (q : ℝ) / 4) :=
  theorem2_i_exact_relativized ∅ hq1 hq4


end

end Papers.lipics_icalp_2019_96

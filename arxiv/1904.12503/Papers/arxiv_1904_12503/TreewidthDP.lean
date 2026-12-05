module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_12503.IterateOption

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Multi-Tape Turing-Machine Treewidth Dynamic Program for Vertex Cover

This module implements the mask-by-mask polynomial-time transition `dpStep` simulating
`Cslib.Algorithms.Lean.TreeDecomposition.{childPass, parentPass, rootPass, tablesFPT, mwisFPT}`
from `CslibFrontier` on a deterministic multi-tape Turing machine, and combines it with
`exists_tm_approxTD` to prove `exists_tm_vertexCoverNum_treewidth`.
-/

public section

namespace Papers.arxiv_1904_12503

open SimpleGraph Cslib.Complexity Cslib.Algorithms.Lean.TreeDecomposition
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 3: Mask-by-Mask Dynamic-Program Transition `dpStep` -/

/-- State `(((G, d), tables), (((t, phase), c), ((best, acc), ans)))` of the treewidth DP:
`t, phase` in unary; `c, ans` and all table entries in binary `encNat`. -/
abbrev DPState : Type :=
  (((Graph × RawRTD) × List (List ℕ)) × (((ℕ × ℕ) × ℕ) × ((List ℕ × List ℕ) × ℕ)))

private def encGd : Graph × RawRTD ↪ List Bool :=
  encPair encGraph encRawRTD

private def encDPL : (Graph × RawRTD) × List (List ℕ) ↪ List Bool :=
  encPair encGd (encList (encList encNat))

private def encDPR : ((ℕ × ℕ) × ℕ) × ((List ℕ × List ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) encNat)
    (encPair (encPair (encList encNat) (encList encNat)) encNat)

/-- Binary/unary encoding of `DPState`. -/
def encDPState : DPState ↪ List Bool :=
  encPair encDPL encDPR

/-- Initial DP state for `(G, d)`. -/
@[expose] def initDP (x : Graph × RawRTD) : DPState :=
  ((x, List.replicate x.2.2.length []), (((0, 0), 0), (([], []), 0)))

/-- Maximum of two binary naturals. -/
@[expose] def maxNat (a b : ℕ) : ℕ := if decide (a ≤ b) then b else a

private lemma maxNat_eq_max (a b : ℕ) : maxNat a b = max a b := by
  unfold maxNat
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, Nat.max_eq_left (Nat.le_of_not_ge h)]

/-- One polynomial-time mask step simulating `tablesFPT` and `rootPass` on `(G, d)`. -/
@[expose] def dpStep (st : DPState) : Option DPState :=
  let G := st.1.1.1
  let d := st.1.1.2
  let tables := st.1.2
  let t := st.2.1.1.1
  let phase := st.2.1.1.2
  let c := st.2.1.2
  let best := st.2.2.1.1
  let acc := st.2.2.1.2
  let ans := st.2.2.2
  let n := d.2.length - 1
  if decide (t < n) then
    let j := n - t
    let p := d.1.getD j 0
    let LB := d.2.getD j []
    let LP := d.2.getD p []
    let capB := 2 ^ LB.length
    let capP := 2 ^ LP.length
    if decide (phase = 0) then
      if decide (c < capP) then
        some (((G, d), tables), (((t, 0), c + 1), ((best ++ [0], []), 0)))
      else
        some (((G, d), tables), (((t, 1), 0), ((best, []), 0)))
    else if decide (phase = 1) then
      if decide (c < capB) then
        let best' :=
          if indepMaskNat G LB c then
            let key := keyMaskNat LB LP c
            let val := maxNat (best.getD key 0)
              (forgetWeightNat LP LB c + (tables.getD j []).getD c 0)
            listUpdate best key val
          else best
        some (((G, d), tables), (((t, 1), c + 1), ((best', []), 0)))
      else
        some (((G, d), tables), (((t, 2), 0), ((best, []), 0)))
    else
      if decide (c < capP) then
        let entry := (tables.getD p []).getD c 0 + best.getD (restrictMaskNat LB LP c) 0
        some (((G, d), tables), (((t, 2), c + 1), ((best, acc ++ [entry]), 0)))
      else
        let tables' := listUpdate tables p acc
        some (((G, d), tables'), (((t + 1, 0), 0), (([], []), 0)))
  else
    let L0 := d.2.getD 0 []
    if decide (c < 2 ^ L0.length) then
      let ans' :=
        if indepMaskNat G L0 c then
          maxNat ans (forgetWeightNat [] L0 c + (tables.getD 0 []).getD c 0)
        else ans
      some (((G, d), tables), (((t, 0), c + 1), (([], []), ans')))
    else none

@[fun_prop]
private lemma computableInPolyTime_initDP :
    ComputableInPolyTime initDP (encPair encGraph encRawRTD) encDPState := by
  change ComputableInPolyTime initDP encGd encDPState
  unfold initDP
  have hx : ComputableInPolyTime id encGd (encPair encGraph encRawRTD) := id' (encIn := encGd)
  have hlen := (length_list (encList encNat)).comp hx.snd'.snd'
  have htbl := ComputableInPolyTime.replicate (encA := encList encNat) hlen
    (const (encOut := encList encNat) [])
  have hl : ComputableInPolyTime _ encGd encDPL := (id' (encIn := encGd)).prod htbl
  exact hl.prod (const (encOut := encDPR) (((0, 0), 0), (([], []), 0)))

@[fun_prop]
private lemma computableInPolyTime_dpStep :
    ComputableInPolyTime dpStep encDPState (encOption encDPState) := by
  unfold dpStep maxNat
  have hs := id' (encIn := encDPState)
  have hsl : ComputableInPolyTime Prod.fst encDPState
      (encPair encGd (encList (encList encNat))) := hs.fst'
  have hsr : ComputableInPolyTime Prod.snd encDPState
      (encPair (encPair (encPair encUnary encUnary) encNat)
        (encPair (encPair (encList encNat) (encList encNat)) encNat)) := hs.snd'
  have hGd0 : ComputableInPolyTime (fun s : DPState => s.1.1) encDPState encGd := hsl.fst'
  have hGd : ComputableInPolyTime (fun s : DPState => s.1.1) encDPState
      (encPair encGraph encRawRTD) := hGd0
  have hG := hGd.fst'
  have hd := hGd.snd'
  have htbls := hsl.snd'
  have ht := hsr.fst'.fst'.fst'
  have hph := hsr.fst'.fst'.snd'
  have hc := hsr.fst'.snd'
  have hbest := hsr.snd'.fst'.fst'
  have hacc := hsr.snd'.fst'.snd'
  have hans := hsr.snd'.snd'
  have hn := unary_sub' ((length_list (encList encNat)).comp hd.snd') (const (encOut := encUnary) 1)
  have hj := unary_sub' hn ht
  have hp := listGetDWithInput (encA := encUnary) hd.fst' hj 0
  have hLB := listGetDWithInput (encA := encList encNat) hd.snd' hj []
  have hLP := listGetDWithInput (encA := encList encNat) hd.snd' hp []
  have hL0 := listGetDWithInput (encA := encList encNat) hd.snd' (const (encOut := encUnary) 0) []
  have hcapB := binary_two_pow.comp ((length_list encNat).comp hLB)
  have hcapP := binary_two_pow.comp ((length_list encNat).comp hLP)
  have hcap0 := binary_two_pow.comp ((length_list encNat).comp hL0)
  have hc1 := binary_add' hc (const (encOut := encNat) 1)
  have ht1 := unary_add.comp (ht.prod (const (encOut := encUnary) 1))
  have cu0 := const (encIn := encDPState) (encOut := encUnary) 0
  have cu1 := const (encIn := encDPState) (encOut := encUnary) 1
  have cu2 := const (encIn := encDPState) (encOut := encUnary) 2
  have cn0 := const (encIn := encDPState) (encOut := encNat) 0
  have cnil := const (encIn := encDPState) (encOut := encList encNat) []
  let mk (tbl : DPState → List (List ℕ)) (tv pv cv : DPState → ℕ)
      (bv av : DPState → List ℕ) (an : DPState → ℕ)
      (h1 : ComputableInPolyTime tbl encDPState (encList (encList encNat)))
      (h2 : ComputableInPolyTime tv encDPState encUnary)
      (h3 : ComputableInPolyTime pv encDPState encUnary)
      (h4 : ComputableInPolyTime cv encDPState encNat)
      (h5 : ComputableInPolyTime bv encDPState (encList encNat))
      (h6 : ComputableInPolyTime av encDPState (encList encNat))
      (h7 : ComputableInPolyTime an encDPState encNat) :
      ComputableInPolyTime
        (fun s => some ((s.1.1, tbl s), (((tv s, pv s), cv s), ((bv s, av s), an s))))
        encDPState (encOption encDPState) := by
    have hl : ComputableInPolyTime _ encDPState encDPL := hGd0.prod h1
    have hr : ComputableInPolyTime _ encDPState encDPR :=
      ((h2.prod h3).prod h4).prod ((h5.prod h6).prod h7)
    have hst : ComputableInPolyTime _ encDPState encDPState := hl.prod hr
    exact (optionSome encDPState).comp hst
  have hp0 := (binary_lt.comp (hc.prod hcapP)).ite
    (mk _ _ _ _ _ _ _ htbls ht cu0 hc1
      (hbest.listAppend' (const (encOut := encList encNat) [0])) cnil cn0)
    (mk _ _ _ _ _ _ _ htbls ht cu1 cn0 hbest cnil cn0)
  have hkey := computableInPolyTime_keyMaskNat.comp ((hLB.prod hLP).prod hc)
  have holdB := listGetD_binary (encA := encNat) 0 hbest hkey
  have hcandB := binary_add'
    (computableInPolyTime_forgetWeightNat.comp ((hLP.prod hLB).prod hc))
    (listGetD_binary (encA := encNat) 0 (listGetDWithInput (encA := encList encNat) htbls hj []) hc)
  have hvalB := (binary_le.comp (holdB.prod hcandB)).ite hcandB holdB
  have hbest' := (computableInPolyTime_indepMaskNat.comp ((hG.prod hLB).prod hc)).ite
    (computableInPolyTime_listUpdate_binary.comp ((hbest.prod hkey).prod hvalB)) hbest
  have hp1 := (binary_lt.comp (hc.prod hcapB)).ite
    (mk _ _ _ _ _ _ _ htbls ht cu1 hc1 hbest' cnil cn0)
    (mk _ _ _ _ _ _ _ htbls ht cu2 cn0 hbest cnil cn0)
  have hrk := computableInPolyTime_restrictMaskNat.comp ((hLB.prod hLP).prod hc)
  have hentry := binary_add'
    (listGetD_binary (encA := encNat) 0 (listGetDWithInput (encA := encList encNat) htbls hp []) hc)
    (listGetD_binary (encA := encNat) 0 hbest hrk)
  have hacc' := hacc.listAppend' (hentry.cons' cnil)
  have htbls' := (computableInPolyTime_listUpdate_unary (encList encNat)).comp
    ((htbls.prod hp).prod hacc)
  have hp2 := (binary_lt.comp (hc.prod hcapP)).ite
    (mk _ _ _ _ _ _ _ htbls ht cu2 hc1 hbest hacc' cn0)
    (mk _ _ _ _ _ _ _ htbls' ht1 cu0 cn0 cnil cnil cn0)
  have hcand0 := binary_add'
    (computableInPolyTime_forgetWeightNat.comp ((cnil.prod hL0).prod hc))
    (listGetD_binary (encA := encNat) 0
      (listGetDWithInput (encA := encList encNat) htbls cu0 []) hc)
  have hans' := (computableInPolyTime_indepMaskNat.comp ((hG.prod hL0).prod hc)).ite
    ((binary_le.comp (hans.prod hcand0)).ite hcand0 hans) hans
  have hroot := (binary_lt.comp (hc.prod hcap0)).ite
    (mk _ _ _ _ _ _ _ htbls ht cu0 hc1 cnil cnil hans')
    (const (encOut := encOption encDPState) none)
  exact (unary_lt' ht hn).ite
    ((hph.decide_eq' cu0).ite hp0 ((hph.decide_eq' cu1).ite hp1 hp2))
    hroot

/-- Option-lifted DP step. -/
@[expose] def dpStepOpt (o : Option DPState) : Option DPState := o.bind dpStep

private lemma list_getD_toList (a : Array ℕ) (i d : ℕ) : a.toList.getD i d = a.getD i d := by
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

private lemma dp_state_size_le {G : Graph} {d : RawRTD} {tables : List (List ℕ)}
    {t ph c : ℕ} {best acc : List ℕ} {ans w : ℕ}
    (htbls_len : tables.length = d.2.length)
    (htbls_bd : ∀ tbl ∈ tables, tbl.length ≤ 2 ^ (w + 1) ∧ ∀ v ∈ tbl, v ≤ (t + 1) * (w + 1))
    (ht : t ≤ d.2.length) (hph : ph ≤ 2) (hc : c ≤ 2 ^ (w + 1))
    (hbest : best.length ≤ 2 ^ (w + 1) ∧ ∀ v ∈ best, v ≤ (t + 1) * (w + 1))
    (hacc : acc.length ≤ 2 ^ (w + 1) ∧ ∀ v ∈ acc, v ≤ (t + 1) * (w + 1))
    (hans : ans ≤ (t + 1) * (w + 1)) :
    (encOption encDPState (some (((G, d), tables), (((t, ph), c), ((best, acc), ans))))).length ≤
      64 * 2 ^ (w + 1) * ((encPair encGraph encRawRTD (G, d)).length + w + 2) ^ 2 := by
  let L := (encPair encGraph encRawRTD (G, d)).length
  have hGd_len : (encGd (G, d)).length = L := rfl
  let K := L + w + 2
  have hd_L : d.2.length ≤ L := by
    have := length_le_length_encList (encList encNat) d.2
    dsimp only [L]; simp only [length_encPair]; omega
  have hval_sz : ∀ v ≤ (t + 1) * (w + 1), (encNat v).length ≤ 2 * K := by
    intro v hv
    rw [encNat_apply, Nat.size_eq_bits_len]
    refine Nat.size_le.mpr ?_
    have hvK : v < K * K := by
      have htK : t + 1 ≤ K := by dsimp [K]; omega
      have hwK : w + 1 < K := by dsimp [K]; omega
      nlinarith
    have hK2 : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
    exact hvK.trans_le ((Nat.mul_le_mul hK2 hK2).trans_eq (by rw [← pow_add, ← two_mul]))
  have hlist_sz : ∀ l : List ℕ, l.length ≤ 2 ^ (w + 1) →
      (∀ v ∈ l, v ≤ (t + 1) * (w + 1)) →
      (encList encNat l).length ≤ 2 ^ (w + 1) * (4 * K + 1) := fun l hl hv =>
    (length_encList_le (b := 2 * K) encNat l fun v h => hval_sz v (hv v h)).trans
      (by have := Nat.mul_le_mul_right (2 * (2 * K) + 1) hl; linarith)
  have htbls_sz : (encList (encList encNat) tables).length ≤
      L * (2 * (2 ^ (w + 1) * (4 * K + 1)) + 1) :=
    (length_encList_le (b := 2 ^ (w + 1) * (4 * K + 1)) (encList encNat) tables fun tbl h =>
      hlist_sz tbl (htbls_bd tbl h).1 (htbls_bd tbl h).2).trans
      (Nat.mul_le_mul_right _ (htbls_len ▸ hd_L))
  have hc_sz : (encNat c).length ≤ w + 2 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (hc.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have hbest_sz := hlist_sz best hbest.1 hbest.2
  have hacc_sz := hlist_sz acc hacc.1 hacc.2
  have hans_sz := hval_sz ans hans
  have hP1 : 1 ≤ 2 ^ (w + 1) := Nat.one_le_two_pow
  have hLK : L + 2 ≤ K := by dsimp [K]; omega
  have hwK : w + 2 ≤ K := by dsimp [K]; omega
  have htK : t ≤ K := by dsimp [K]; omega
  change (encOption encDPState (some (((G, d), tables), (((t, ph), c), ((best, acc), ans))))).length
    ≤ 64 * 2 ^ (w + 1) * K ^ 2
  simp only [encOption_some, List.length_cons, encDPState, encDPL, encDPR, length_encPair,
    encUnary_apply, List.length_replicate, hGd_len]
  set P := 2 ^ (w + 1)
  have htbls_sz' : (encList (encList encNat) tables).length ≤
      8 * (P * K ^ 2) + 2 * (P * K) + K := by
    have h1 : L * (2 * (P * (4 * K + 1)) + 1) ≤ K * (2 * (P * (4 * K + 1)) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact htbls_sz.trans (h1.trans_eq (by ring))
  have hbest_sz' : (encList encNat best).length ≤ 4 * (P * K) + P := hbest_sz.trans_eq (by ring)
  have hacc_sz' : (encList encNat acc).length ≤ 4 * (P * K) + P := hacc_sz.trans_eq (by ring)
  have hPK : 2 * (P * K) ≤ P * K ^ 2 := by
    have : 2 * K ≤ K ^ 2 := by nlinarith
    exact (by ring : 2 * (P * K) = P * (2 * K)).trans_le (Nat.mul_le_mul_left P this)
  have hP4 : 4 * P ≤ P * K ^ 2 := by
    have : 4 ≤ K ^ 2 := by nlinarith
    exact (by ring : 4 * P = P * 4).trans_le (Nat.mul_le_mul_left P this)
  have hKP : K ≤ P * K := by simpa using Nat.mul_le_mul_right K hP1
  set tb := (encList (encList encNat) tables).length
  set be := (encList encNat best).length
  set ac := (encList encNat acc).length
  set cl := (encNat c).length
  set al := (encNat ans).length
  rw [mul_assoc 64 P (K ^ 2)]
  set PK2 := P * K ^ 2
  set PK := P * K
  omega

/-- Every entry of `(tablesFPT R (fun _ => 1) L s)[i]` on a decomposition of width `≤ w` is
bounded by `s * (w + 1)`. -/
private lemma tablesFPT_entry_le {G : Graph} {w : ℕ} {d : RawRTD} (hd : RawRTD.ValidFor G w d)
    {s : ℕ} (hs : s ≤ d.2.length - 1) (i : Fin (d.2.length - 1 + 1))
    {v : ℕ} (hv : v ∈ (tablesFPT (RawRTD.toRootedTreeDecomposition hd) (fun _ => 1)
      (RawRTD.bagList hd) s)[i].toList) :
    v ≤ s * (w + 1) := by
  classical
  let n := d.2.length - 1
  let R := RawRTD.toRootedTreeDecomposition hd
  let L := RawRTD.bagList hd
  let active (r₀ : ℕ) (x : Fin (n + 1)) : Finset ℕ :=
    (Finset.range r₀).filter fun q =>
      ∃ (r b : ℕ), r < r₀ ∧ R.parent (Fin.ofNat (n + 1) (n - r)) = x ∧
        R.parent^[b] (Fin.ofNat (n + 1) (n - q)) = Fin.ofNat (n + 1) (n - r)
  have hchild_unique : ∀ {y c₁ c₂ z : Fin (n + 1)} {a₁ a₂ : ℕ},
      c₁ ≠ 0 → c₂ ≠ 0 → R.parent c₁ = z → R.parent c₂ = z →
      R.parent^[a₁] y = c₁ → R.parent^[a₂] y = c₂ → c₁ = c₂ := by
    intro y c₁ c₂ z a₁ a₂ hc₁ hc₂ hp₁ hp₂ he₁ he₂
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · obtain ⟨k, rfl⟩ : ∃ k, a₂ = (k + 1) + a₁ := ⟨a₂ - a₁ - 1, by omega⟩
      rw [Function.iterate_add_apply, he₁, Function.iterate_succ_apply, hp₁] at he₂
      exact absurd (R.parent_lt c₂ hc₂)
        (by rw [hp₂]; exact not_lt_of_ge (he₂ ▸ R.parent_iterate_le k z))
    · exact he₁.symm.trans he₂
    · obtain ⟨k, rfl⟩ : ∃ k, a₁ = (k + 1) + a₂ := ⟨a₁ - a₂ - 1, by omega⟩
      rw [Function.iterate_add_apply, he₂, Function.iterate_succ_apply, hp₂] at he₁
      exact absurd (R.parent_lt c₁ hc₁)
        (by rw [hp₁]; exact not_lt_of_ge (he₁ ▸ R.parent_iterate_le k z))
  have hact : ∀ r₀ ≤ n, ∀ x : Fin (n + 1), ∀ z ∈ (tablesFPT R (fun _ => 1) L r₀)[x].toList,
      z ≤ (active r₀ x).card * (w + 1) := by
    intro r₀; induction r₀ with
    | zero => intro _ x z hz; simp [tablesFPT] at hz
    | succ r₀ ih =>
      intro hr₀ x z hz
      let u : Fin (n + 1) := Fin.ofNat (n + 1) (n - r₀)
      have hu_val : u.1 = n - r₀ := Nat.mod_eq_of_lt (by omega)
      have hu0 : u ≠ 0 := fun h => by
        have := congrArg Fin.val h; rw [hu_val, Fin.val_zero] at this; omega
      let pu := R.parent u
      have hact_mono : ∀ y, active r₀ y ⊆ active (r₀ + 1) y := fun y q hq => by
        obtain ⟨hqr, r, b, hrs, hpr, hbr⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hqr; omega),
            r, b, by omega, hpr, hbr⟩
      have hsum_act : (active r₀ pu).card + ((active r₀ u).card + 1) ≤
          (active (r₀ + 1) pu).card := by
        have hsub_u : insert r₀ (active r₀ u) ⊆ active (r₀ + 1) pu := fun q hq => by
          rcases Finset.mem_insert.mp hq with hqr0 | hqu
          · rw [hqr0]
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_self r₀), r₀, 0, Nat.lt_succ_self r₀, rfl, rfl⟩
          · obtain ⟨hqr, r, b, _, hpr, hbr⟩ := Finset.mem_filter.mp hqu
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hqr; omega),
                r₀, b + 1, Nat.lt_succ_self r₀, rfl,
                by rw [Function.iterate_succ_apply', hbr, hpr]⟩
        have hs_not : r₀ ∉ active r₀ u := fun h =>
          (Nat.lt_irrefl r₀) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
        have hdisj : Disjoint (active r₀ pu) (insert r₀ (active r₀ u)) := by
          refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
          obtain ⟨hqr1, r, b₁, hrs, hpr, hb₁⟩ := Finset.mem_filter.mp hq1
          have hqs : q < r₀ := Finset.mem_range.mp hqr1
          obtain ⟨_, r', b₂, _, hpr', hb₂⟩ :=
            Finset.mem_filter.mp ((Finset.mem_insert.mp hq2).resolve_left hqs.ne)
          let cr : Fin (n + 1) := Fin.ofNat (n + 1) (n - r)
          have hcr_val : cr.1 = n - r := Nat.mod_eq_of_lt (by omega)
          have hcr0 : cr ≠ 0 := fun h => by
            have := congrArg Fin.val h; rw [hcr_val, Fin.val_zero] at this; omega
          have hbu : R.parent^[b₂ + 1] (Fin.ofNat (n + 1) (n - q)) = u := by
            rw [Function.iterate_succ_apply', hb₂, hpr']
          have := congrArg Fin.val (hchild_unique hcr0 hu0 hpr rfl hb₁ hbu)
          rw [hcr_val, hu_val] at this; omega
        have hc := (Finset.card_union_of_disjoint hdisj).symm.trans_le
          (Finset.card_le_card (Finset.union_subset (hact_mono pu) hsub_u))
        rwa [Finset.card_insert_of_notMem hs_not] at hc
      dsimp only [tablesFPT, processNode] at hz
      by_cases hxp : x = pu
      · subst hxp
        rw [Fin.getElem_fin, Vector.getElem_set_self] at hz
        have hcp_le : ∀ k, ∀ y ∈ (childPass G.induced (fun _ => 1) (L u) (L pu)
            (tablesFPT R (fun _ => 1) L r₀)[u]
            (Array.replicate (2 ^ (L pu).length) 0) k).toList,
            y ≤ ((active r₀ u).card + 1) * (w + 1) := by
          intro k; induction k with
          | zero => simp [childPass]
          | succ k ihk =>
            intro y hy; dsimp only [childPass] at hy
            split_ifs at hy
            · rw [Array.toList_setIfInBounds] at hy
              rcases List.mem_or_eq_of_mem_set hy with hold | rfl
              · exact ihk y hold
              · refine max_le ?_ ?_
                · rw [Array.getD_eq_getD_getElem?]
                  cases hg : (childPass G.induced (fun _ => 1) (L u) (L pu)
                      (tablesFPT R (fun _ => 1) L r₀)[u]
                      (Array.replicate (2 ^ (L pu).length) 0) k)[keyMask (L u) (L pu) k]? with
                  | none => simp
                  | some a => exact ihk a (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
                · have hfw : forgetWeight (fun _ => 1) (L pu) (L u) k ≤ w + 1 := by
                    rw [forgetWeight_eq_sum _ _ (RawRTD.isBagOrder_bagList hd u).1,
                      Finset.sum_const, smul_eq_mul, mul_one]
                    exact (Finset.card_le_card (Finset.sdiff_subset.trans
                      (ofMask_subset _ _))).trans
                      ((List.toFinset_card_le _).trans (RawRTD.length_bagList_le hd u))
                  have hfu : (tablesFPT R (fun _ => 1) L r₀)[u].getD k 0 ≤
                      (active r₀ u).card * (w + 1) := by
                    rw [Array.getD_eq_getD_getElem?]
                    cases hg : (tablesFPT R (fun _ => 1) L r₀)[u][k]? with
                    | none => simp
                    | some a =>
                      exact ih (by omega) u a (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
                  rw [Nat.succ_mul]; omega
            · exact ihk y hy
        set bestU := childPass G.induced (fun _ => 1) (L u) (L pu)
          (tablesFPT R (fun _ => 1) L r₀)[u]
          (Array.replicate (2 ^ (L pu).length) 0) (2 ^ (L u).length)
        have hpp_le : ∀ k, ∀ y ∈ (parentPass (L u) (L pu)
            (tablesFPT R (fun _ => 1) L r₀)[pu] bestU k).toList,
            y ≤ (active (r₀ + 1) pu).card * (w + 1) := by
          intro k; induction k with
          | zero => simp [parentPass]
          | succ k ihk =>
            intro y hy
            simp only [parentPass, Array.toList_push, List.mem_append, List.mem_singleton] at hy
            rcases hy with hold | rfl
            · exact ihk y hold
            · have h1 : (tablesFPT R (fun _ => 1) L r₀)[pu].getD k 0 ≤
                  (active r₀ pu).card * (w + 1) := by
                rw [Array.getD_eq_getD_getElem?]
                cases hg : (tablesFPT R (fun _ => 1) L r₀)[pu][k]? with
                | none => simp
                | some a =>
                  exact ih (by omega) pu a (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
              have h2 : bestU.getD (restrictMask (L u) (L pu) k) 0 ≤
                  ((active r₀ u).card + 1) * (w + 1) := by
                rw [Array.getD_eq_getD_getElem?]
                cases hg : bestU[restrictMask (L u) (L pu) k]? with
                | none => simp
                | some a =>
                  exact hcp_le _ a (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
              calc _ ≤ ((active r₀ pu).card + ((active r₀ u).card + 1)) * (w + 1) := by
                    rw [Nat.add_mul]; omega
                _ ≤ (active (r₀ + 1) pu).card * (w + 1) := Nat.mul_le_mul_right _ hsum_act
        exact hpp_le _ z hz
      · have hne : pu.1 ≠ x.1 := fun h => hxp (Fin.ext h.symm)
        rw [Fin.getElem_fin, Vector.getElem_set_ne _ _ hne, ← Fin.getElem_fin] at hz
        exact (ih (by omega) x z hz).trans
          (Nat.mul_le_mul_right _ (Finset.card_le_card (hact_mono x)))
  exact (hact s hs i v hv).trans
    (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_range s)))

/-- Full simulation of `mwisFPT` by `dpStepOpt` on any valid `(G, d)` of width at most `w`:
terminates in at most `6 * d.2.length * 2 ^ (w + 1)` steps with final `ans = G.indepNum` and all
intermediate states bounded in size by `64 * 2 ^ (w + 1) * (|enc (G, d)| + w + 2) ^ 2`. -/
theorem dp_terminates {G : Graph} {w : ℕ} {d : RawRTD} (hd : RawRTD.ValidFor G w d) :
    ∃ (r : ℕ) (fin : DPState),
      r ≤ 6 * d.2.length * 2 ^ (w + 1) ∧
      IsLeast {i : ℕ | encOption encDPState (dpStepOpt^[i + 1] (some (initDP (G, d)))) = []} r ∧
      dpStepOpt^[r] (some (initDP (G, d))) = some fin ∧
      fin.1.1 = (G, d) ∧
      fin.2.2.2 = G.indepNum ∧
      ∀ i ≤ r, (encOption encDPState (dpStepOpt^[i] (some (initDP (G, d))))).length ≤
        64 * 2 ^ (w + 1) * ((encPair encGraph encRawRTD (G, d)).length + w + 2) ^ 2 := by
  let n := d.2.length - 1
  let R := RawRTD.toRootedTreeDecomposition hd
  let L := RawRTD.bagList hd
  have hn1 : n + 1 = d.2.length := Nat.sub_add_cancel hd.1
  let B := 64 * 2 ^ (w + 1) * ((encPair encGraph encRawRTD (G, d)).length + w + 2) ^ 2
  have hL_len : ∀ i : Fin (n + 1), (L i).length = (d.2.getD i.1 []).length := fun i => by
    change (liftVertList G (d.2.getD i.1 []) _).length = _
    rw [← List.length_map (f := Subtype.val), map_val_liftVertList]
  have hbag_2pow : ∀ i < d.2.length, 2 ^ (d.2.getD i []).length ≤ 2 ^ (w + 1) := fun i hi =>
    Nat.pow_le_pow_right (by decide) (getD_bag_spec hd hi).2.1
  have hfw_le : ∀ LP LB : List ℕ, LB.length ≤ w + 1 → ∀ c, forgetWeightNat LP LB c ≤ w + 1 := by
    intro LP LB hlen c
    exact (forgetWeightNat_le_length _ _ _).trans hlen
  -- Helper composing two bounded traces of `dpStepOpt`.
  have hchain : ∀ {s₀ s₁ s₂ : DPState} {r₁ r₂ : ℕ},
      dpStepOpt^[r₁] (some s₀) = some s₁ →
      (∀ i ≤ r₁, (encOption encDPState (dpStepOpt^[i] (some s₀))).length ≤ B ∧
        (dpStepOpt^[i] (some s₀)).isSome = true) →
      dpStepOpt^[r₂] (some s₁) = some s₂ →
      (∀ i ≤ r₂, (encOption encDPState (dpStepOpt^[i] (some s₁))).length ≤ B ∧
        (dpStepOpt^[i] (some s₁)).isSome = true) →
      dpStepOpt^[r₁ + r₂] (some s₀) = some s₂ ∧
        ∀ i ≤ r₁ + r₂, (encOption encDPState (dpStepOpt^[i] (some s₀))).length ≤ B ∧
          (dpStepOpt^[i] (some s₀)).isSome = true := by
    intro s₀ s₁ s₂ r₁ r₂ h1 hb1 h2 hb2
    have hsh : ∀ j, dpStepOpt^[r₁ + j] (some s₀) = dpStepOpt^[j] (some s₁) := fun j => by
      rw [Nat.add_comm, Function.iterate_add_apply, h1]
    refine ⟨by rw [hsh, h2], fun i hi => ?_⟩
    rcases le_or_gt i r₁ with hle | hgt
    · exact hb1 i hle
    · rw [show i = r₁ + (i - r₁) by omega, hsh]; exact hb2 (i - r₁) (by omega)
  have hone : ∀ {s₀ s₁ : DPState}, dpStep s₀ = some s₁ →
      (encOption encDPState (some s₀)).length ≤ B →
      (encOption encDPState (some s₁)).length ≤ B →
      dpStepOpt^[1] (some s₀) = some s₁ ∧
        ∀ i ≤ 1, (encOption encDPState (dpStepOpt^[i] (some s₀))).length ≤ B ∧
          (dpStepOpt^[i] (some s₀)).isSome = true := by
    intro s₀ s₁ hs h0 h1
    refine ⟨by simp [dpStepOpt, hs], fun i hi => ?_⟩
    rcases i with _ | _ | i
    · exact ⟨h0, rfl⟩
    · rw [Function.iterate_one]; simp only [dpStepOpt, Option.bind_some, hs]; exact ⟨h1, rfl⟩
    · omega
  -- Invariant on `tables` after `t ≤ n` processed nodes: matches `tablesFPT R (fun _ => 1) L t`
  -- and every table has length `≤ 2 ^ (w + 1)` and entries `≤ t * (w + 1)`.
  let toLists (v : Vector (Array ℕ) (n + 1)) : List (List ℕ) := v.toList.map Array.toList
  have hnode_loop : ∀ t ≤ n,
      let tbls := toLists (tablesFPT R (fun _ => 1) L t)
      (tbls.length = d.2.length ∧
        ∀ tbl ∈ tbls, tbl.length ≤ 2 ^ (w + 1) ∧ ∀ v ∈ tbl, v ≤ t * (w + 1)) ∧
      ∃ r ≤ t * (6 * 2 ^ (w + 1)),
        dpStepOpt^[r] (some (initDP (G, d))) =
          some (((G, d), tbls), (((t, 0), 0), (([], []), 0))) ∧
        ∀ i ≤ r, (encOption encDPState (dpStepOpt^[i] (some (initDP (G, d))))).length ≤ B ∧
          (dpStepOpt^[i] (some (initDP (G, d)))).isSome = true := by
    intro t; induction t with
    | zero =>
      intro _
      have htbl0 : toLists (tablesFPT R (fun _ => 1) L 0) = List.replicate d.2.length [] := by
        simp [toLists, tablesFPT, hn1]
      have hbd0 : (List.replicate d.2.length ([] : List ℕ)).length = d.2.length ∧
          ∀ tbl ∈ List.replicate d.2.length ([] : List ℕ),
            tbl.length ≤ 2 ^ (w + 1) ∧ ∀ v ∈ tbl, v ≤ 0 * (w + 1) :=
        ⟨List.length_replicate, fun tbl h => by rw [List.eq_of_mem_replicate h]; simp⟩
      rw [htbl0]
      refine ⟨hbd0, 0, Nat.zero_le _, rfl, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      exact ⟨dp_state_size_le hbd0.1
        (fun tbl h => ⟨(hbd0.2 tbl h).1, fun v hv => (hbd0.2 tbl h).2 v hv |>.trans (by omega)⟩)
        (Nat.zero_le _) (by omega) (Nat.zero_le _) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ (by omega),
        rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨⟨htl, htbd⟩, r₀, hr₀, hrun₀, hbd₀⟩ := ih (by omega)
      set vec := tablesFPT R (fun _ => 1) L t
      set tbls := toLists vec
      have htl_w : ∀ tbl ∈ tbls, tbl.length ≤ 2 ^ (w + 1) ∧ ∀ v ∈ tbl, v ≤ (t + 1) * (w + 1) :=
        fun tbl h => ⟨(htbd tbl h).1, fun v hv => (htbd tbl h).2 v hv |>.trans (by nlinarith)⟩
      have hlt_tn : t < n := by omega
      set j : ℕ := n - t
      have hj_lt : j < d.2.length := by omega
      have hj_pos : 0 < j := by omega
      let jF : Fin (n + 1) := Fin.ofNat (n + 1) (n - t)
      have hjF_val : jF.1 = j := Nat.mod_eq_of_lt (by omega)
      let pF : Fin (n + 1) := R.parent jF
      set p := d.1.getD j 0
      have hpF_val : pF.1 = p := by change d.1.getD jF.1 0 = p; rw [hjF_val]
      have hp_lt : p < d.2.length := (hd.2.2.2.1 j hj_pos hj_lt).trans hj_lt
      set LB := d.2.getD j []
      set LP := d.2.getD p []
      obtain ⟨hLB_nd, hLB_len, hLB_V⟩ := getD_bag_spec hd hj_lt
      obtain ⟨hLP_nd, hLP_len, hLP_V⟩ := getD_bag_spec hd hp_lt
      have hcapB_le : 2 ^ LB.length ≤ 2 ^ (w + 1) := hbag_2pow j hj_lt
      have hcapP_le : 2 ^ LP.length ≤ 2 ^ (w + 1) := hbag_2pow p hp_lt
      have hlift_congr : ∀ {B₁ B₂ : List ℕ} (_ : B₁ = B₂) (h₁ : ∀ v ∈ B₁, v ∈ G.vertices)
          (h₂ : ∀ v ∈ B₂, v ∈ G.vertices), liftVertList G B₁ h₁ = liftVertList G B₂ h₂ := by
        rintro _ _ rfl _ _; rfl
      have hLj : L jF = liftVertList G LB hLB_V :=
        hlift_congr (congrArg (fun k => d.2.getD k []) hjF_val) _ _
      have hLp : L pF = liftVertList G LP hLP_V :=
        hlift_congr (congrArg (fun k => d.2.getD k []) hpF_val) _ _
      have hLj_len : (L jF).length = LB.length := by rw [hL_len, hjF_val]
      have hLp_len : (L pF).length = LP.length := by rw [hL_len, hpF_val]
      have hget_tbl : ∀ idx (hidx : idx < n + 1),
          tbls.getD idx [] = (vec[idx]).toList := by
        intro idx hidx
        dsimp [tbls, toLists]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp [hidx]), Option.map_some, Option.getD_some,
          Vector.getElem_toList]
      have htbl_j : tbls.getD j [] = (vec[jF]).toList := by
        rw [hget_tbl j (by omega), Fin.getElem_fin]; congr 2; exact hjF_val.symm
      have htbl_p : tbls.getD p [] = (vec[pF]).toList := by
        rw [hget_tbl p (by omega), Fin.getElem_fin]; congr 2; exact hpF_val.symm
      have htbl_entry_le : ∀ idx < d.2.length, ∀ c, (tbls.getD idx []).getD c 0 ≤ t * (w + 1) := by
        intro idx hidx c
        have hm : tbls.getD idx [] ∈ tbls := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _
        rw [List.getD_eq_getElem?_getD]
        cases hg : (tbls.getD idx [])[c]? with
        | none => simp
        | some v => exact (htbd _ hm).2 v (List.mem_of_getElem? hg)
      have hsz : ∀ (t' ph c : ℕ) (bv av : List ℕ), t ≤ t' → t' ≤ t + 1 → ph ≤ 2 → c ≤ 2 ^ (w + 1) →
          (bv.length ≤ 2 ^ (w + 1) ∧ ∀ v ∈ bv, v ≤ (t + 1) * (w + 1)) →
          (av.length ≤ 2 ^ (w + 1) ∧ ∀ v ∈ av, v ≤ (t + 1) * (w + 1)) →
          (∀ tbl ∈ tbls, tbl.length ≤ 2 ^ (w + 1) ∧ ∀ v ∈ tbl, v ≤ (t' + 1) * (w + 1)) →
          (encOption encDPState (some (((G, d), tbls), (((t', ph), c), ((bv, av), 0))))).length ≤
            B := fun t' ph c bv av hlo ht' hph hc hb ha htb =>
        dp_state_size_le htl htb (by omega) hph hc
          ⟨hb.1, fun v hv => (hb.2 v hv).trans (Nat.mul_le_mul_right _ (by omega))⟩
          ⟨ha.1, fun v hv => (ha.2 v hv).trans (Nat.mul_le_mul_right _ (by omega))⟩
          (Nat.zero_le _)
      -- Phase 0: `2 ^ LP.length + 1` steps build `init = List.replicate (2 ^ LP.length) 0`.
      have hph0 : ∀ c ≤ 2 ^ LP.length,
          let s_c : DPState := (((G, d), tbls), (((t, 0), c), ((List.replicate c 0, []), 0)))
          dpStepOpt^[c] (some (((G, d), tbls), (((t, 0), 0), (([], []), 0)))) = some s_c ∧
            ∀ i ≤ c, (encOption encDPState
              (dpStepOpt^[i] (some (((G, d), tbls), (((t, 0), 0), (([], []), 0)))))).length ≤ B ∧
              (dpStepOpt^[i] (some (((G, d), tbls), (((t, 0), 0), (([], []), 0))))).isSome =
                true := by
        intro c; induction c with
        | zero =>
          intro _; refine ⟨rfl, fun i hi => ?_⟩; obtain rfl : i = 0 := by omega
          exact ⟨hsz t 0 0 [] [] le_rfl (by omega) (by omega) (by omega) ⟨by simp, by simp⟩
            ⟨by simp, by simp⟩ htl_w, rfl⟩
        | succ c ihc =>
          intro hc
          obtain ⟨hr1, hb1⟩ := ihc (by omega)
          have hst : dpStep (((G, d), tbls), (((t, 0), c), ((List.replicate c 0, []), 0))) =
              some (((G, d), tbls), (((t, 0), c + 1), ((List.replicate (c + 1) 0, []), 0))) := by
            have hlt : c < 2 ^ LP.length := by omega
            unfold dpStep; dsimp only
            simp only [show d.2.length - 1 = n from rfl, decide_eq_true hlt_tn, decide_true,
              ↓reduceIte, show n - t = j from rfl, show d.1.getD j 0 = p from rfl,
              show d.2.getD p [] = LP from rfl, decide_eq_true hlt, List.replicate_succ']
          have hrep : ∀ k ≤ 2 ^ LP.length, (List.replicate k 0).length ≤ 2 ^ (w + 1) ∧
              ∀ v ∈ List.replicate k 0, v ≤ (t + 1) * (w + 1) := fun k hk =>
            ⟨by simp; omega, fun v hv => by rw [List.eq_of_mem_replicate hv]; omega⟩
          obtain ⟨hr2, hb2⟩ := hone hst
            (hsz t 0 c _ [] le_rfl (by omega) (by omega) (by omega) (hrep c (by omega))
              ⟨by simp, by simp⟩ htl_w)
            (hsz t 0 (c + 1) _ [] le_rfl (by omega) (by omega) (by omega) (hrep (c + 1) hc)
              ⟨by simp, by simp⟩ htl_w)
          exact hchain hr1 hb1 hr2 hb2
      obtain ⟨hr_p0a, hb_p0a⟩ := hph0 (2 ^ LP.length) le_rfl
      set initL := List.replicate (2 ^ LP.length) 0
      have hinit_bd : initL.length ≤ 2 ^ (w + 1) ∧ ∀ v ∈ initL, v ≤ (t + 1) * (w + 1) :=
        ⟨by simp [initL]; omega, fun v hv => by rw [List.eq_of_mem_replicate hv]; omega⟩
      have hst_p0end : dpStep (((G, d), tbls), (((t, 0), 2 ^ LP.length), ((initL, []), 0))) =
          some (((G, d), tbls), (((t, 1), 0), ((initL, []), 0))) := by
        unfold dpStep; dsimp only; simp [hlt_tn, n, j, p, LP]
      obtain ⟨h1_p0, h2_p0⟩ := hone hst_p0end
        (hsz t 0 _ initL [] le_rfl (by omega) (by omega) hcapP_le hinit_bd ⟨by simp, by simp⟩ htl_w)
        (hsz t 1 0 initL [] le_rfl (by omega) (by omega) (by omega) hinit_bd ⟨by simp,
          by simp⟩ htl_w)
      obtain ⟨hr_p0, hb_p0⟩ := hchain hr_p0a hb_p0a h1_p0 h2_p0
      -- Phase 1: `2 ^ LB.length + 1` steps simulate `childPass`.
      let cpArr (c : ℕ) : Array ℕ :=
        childPass G.induced (fun _ => 1) (L jF) (L pF) vec[jF]
          (Array.replicate (2 ^ (L pF).length) 0) c
      have hcp_bd : ∀ c, (cpArr c).toList.length ≤ 2 ^ (w + 1) ∧
          ∀ v ∈ (cpArr c).toList, v ≤ (t + 1) * (w + 1) := by
        intro c; induction c with
        | zero =>
          simp only [cpArr, childPass, Array.toList_replicate, List.length_replicate, hLp_len]
          exact ⟨hcapP_le, fun v hv => by rw [List.eq_of_mem_replicate hv]; omega⟩
        | succ c ihc =>
          refine ⟨by rw [Array.length_toList, size_childPass, Array.size_replicate, hLp_len]
                     exact hcapP_le, fun v hv => ?_⟩
          dsimp only [cpArr, childPass] at hv
          split_ifs at hv
          · rw [Array.toList_setIfInBounds] at hv
            rcases List.mem_or_eq_of_mem_set hv with hold | rfl
            · exact ihc.2 v hold
            · refine max_le ?_ ?_
              · rw [Array.getD_eq_getD_getElem?]
                cases hg : (cpArr c)[keyMask (L jF) (L pF) c]? with
                | none => simp
                | some u => exact ihc.2 u (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
              · rw [hLj, hLp, ← forgetWeightNat_eq hLP_V hLB_V hLB_nd c,
                  ← list_getD_toList, ← htbl_j]
                have h1 := hfw_le LP LB hLB_len c
                have h2 := htbl_entry_le j hj_lt c
                dsimp only [LP, LB] at h1
                rw [Nat.succ_mul]; omega
          · exact ihc.2 v hv
      have hph1 : ∀ c ≤ 2 ^ LB.length,
          dpStepOpt^[c] (some (((G, d), tbls), (((t, 1), 0), ((initL, []), 0)))) =
            some (((G, d), tbls), (((t, 1), c), (((cpArr c).toList, []), 0))) ∧
            ∀ i ≤ c, (encOption encDPState
              (dpStepOpt^[i] (some (((G, d), tbls), (((t, 1), 0), ((initL, []), 0)))))).length ≤
                B ∧
              (dpStepOpt^[i] (some (((G, d), tbls), (((t, 1), 0), ((initL, []), 0))))).isSome =
                true := by
        intro c; induction c with
        | zero =>
          intro _
          have h0 : initL = (cpArr 0).toList := by simp [cpArr, childPass, initL, hLp_len]
          rw [← h0]
          refine ⟨rfl, fun i hi => ?_⟩; obtain rfl : i = 0 := by omega
          exact ⟨hsz t 1 0 initL [] le_rfl (by omega) (by omega) (by omega) hinit_bd
            ⟨by simp, by simp⟩ htl_w, rfl⟩
        | succ c ihc =>
          intro hc
          obtain ⟨hr1, hb1⟩ := ihc (by omega)
          have hlt : c < 2 ^ LB.length := by omega
          have hbest_eq : (if indepMaskNat G LB c then
              listUpdate (cpArr c).toList (keyMaskNat LB LP c)
                (maxNat ((cpArr c).toList.getD (keyMaskNat LB LP c) 0)
                  (forgetWeightNat LP LB c + (tbls.getD j []).getD c 0))
              else (cpArr c).toList) = (cpArr (c + 1)).toList := by
            rw [indepMaskNat_eq hLB_V, keyMaskNat_eq hLB_V hLP_V,
              forgetWeightNat_eq hLP_V hLB_V hLB_nd, listUpdate_eq_set, maxNat_eq_max,
              ← hLj, ← hLp, htbl_j]
            dsimp only [cpArr, childPass]
            split_ifs <;> simp [Array.toList_setIfInBounds]
          have hst : dpStep (((G, d), tbls), (((t, 1), c), (((cpArr c).toList, []), 0))) =
              some (((G, d), tbls), (((t, 1), c + 1), (((cpArr (c + 1)).toList, []), 0))) := by
            unfold dpStep; dsimp only
            simp only [show d.2.length - 1 = n from rfl, decide_eq_true hlt_tn,
              show decide ((1 : ℕ) = 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
              decide_true, show n - t = j from rfl, show d.1.getD j 0 = p from rfl,
              show d.2.getD j [] = LB from rfl, show d.2.getD p [] = LP from rfl,
              decide_eq_true hlt, hbest_eq]
          obtain ⟨hr2, hb2⟩ := hone hst
            (hsz t 1 c _ [] le_rfl (by omega) (by omega) (by omega) (hcp_bd c)
              ⟨by simp, by simp⟩ htl_w)
            (hsz t 1 (c + 1) _ [] le_rfl (by omega) (by omega) (by omega) (hcp_bd (c + 1))
              ⟨by simp, by simp⟩ htl_w)
          exact hchain hr1 hb1 hr2 hb2
      obtain ⟨hr_p1a, hb_p1a⟩ := hph1 (2 ^ LB.length) le_rfl
      set bestF := cpArr (2 ^ LB.length)
      have hst_p1end :
          dpStep (((G, d), tbls), (((t, 1), 2 ^ LB.length), ((bestF.toList, []), 0))) =
          some (((G, d), tbls), (((t, 2), 0), ((bestF.toList, []), 0))) := by
        unfold dpStep; dsimp only; simp [hlt_tn, n, j, LB]
      obtain ⟨h1_p1, h2_p1⟩ := hone hst_p1end
        (hsz t 1 _ bestF.toList [] le_rfl (by omega) (by omega) hcapB_le (hcp_bd _)
          ⟨by simp, by simp⟩ htl_w)
        (hsz t 2 0 bestF.toList [] le_rfl (by omega) (by omega) (by omega) (hcp_bd _)
          ⟨by simp, by simp⟩ htl_w)
      obtain ⟨hr_p1, hb_p1⟩ := hchain hr_p1a hb_p1a h1_p1 h2_p1
      -- Phase 2: `2 ^ LP.length + 1` steps simulate `parentPass` and write back `tables[p]`.
      let ppArr (c : ℕ) : Array ℕ := parentPass (L jF) (L pF) vec[pF] bestF c
      have hpp_eq : ppArr (2 ^ LP.length) = parentPass (L jF) (L pF) vec[pF]
          (childPass G.induced (fun _ => 1) (L jF) (L pF) vec[jF]
            (Array.replicate (2 ^ (L pF).length) 0) (2 ^ (L jF).length)) (2 ^ (L pF).length) := by
        dsimp only [ppArr, bestF, cpArr]; rw [hLj_len, hLp_len]
      have hpp_bd : ∀ c ≤ 2 ^ LP.length, (ppArr c).toList.length ≤ 2 ^ (w + 1) ∧
          ∀ v ∈ (ppArr c).toList, v ≤ (t + 1) * (w + 1) := by
        intro c hc
        refine ⟨by rw [Array.length_toList, size_parentPass]; omega, fun v hv => ?_⟩
        have hsub : ∀ k ≤ 2 ^ LP.length,
            List.IsPrefix (ppArr k).toList (ppArr (2 ^ LP.length)).toList := by
          intro k hk
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
          rw [hm]; clear hm hk
          induction m with
          | zero => exact List.prefix_refl _
          | succ m ihm =>
            exact ihm.trans (by simp [← Nat.add_assoc, ppArr, parentPass])
        have hmem_full : v ∈ (tablesFPT R (fun _ => 1) L (t + 1))[pF].toList := by
          dsimp only [tablesFPT, processNode]
          rw [Fin.getElem_fin, Vector.getElem_set_self, ← hpp_eq]
          exact (hsub c hc).subset hv
        exact tablesFPT_entry_le hd ht pF (by exact hmem_full)
      have hph2 : ∀ c ≤ 2 ^ LP.length,
          dpStepOpt^[c] (some (((G, d), tbls), (((t, 2), 0), ((bestF.toList, []), 0)))) =
            some (((G, d), tbls), (((t, 2), c), ((bestF.toList, (ppArr c).toList), 0))) ∧
            ∀ i ≤ c, (encOption encDPState
              (dpStepOpt^[i] (some (((G, d), tbls), (((t, 2), 0),
                ((bestF.toList, []), 0)))))).length ≤ B ∧
              (dpStepOpt^[i]
                (some (((G, d), tbls), (((t, 2), 0), ((bestF.toList, []), 0))))).isSome =
                true := by
        intro c; induction c with
        | zero =>
          intro _; refine ⟨rfl, fun i hi => ?_⟩; obtain rfl : i = 0 := by omega
          exact ⟨hsz t 2 0 bestF.toList [] le_rfl (by omega) le_rfl (by omega) (hcp_bd _)
            ⟨by simp, by simp⟩ htl_w, rfl⟩
        | succ c ihc =>
          intro hc
          obtain ⟨hr1, hb1⟩ := ihc (by omega)
          have hlt : c < 2 ^ LP.length := by omega
          have hacc_eq : (ppArr c).toList ++
              [(tbls.getD p []).getD c 0 + bestF.toList.getD (restrictMaskNat LB LP c) 0] =
              (ppArr (c + 1)).toList := by
            rw [htbl_p, restrictMaskNat_eq hLB_V hLP_V hLP_nd, ← hLj, ← hLp]
            simp [ppArr, parentPass]
          have hst : dpStep (((G, d), tbls),
                (((t, 2), c), ((bestF.toList, (ppArr c).toList), 0))) =
              some (((G, d), tbls),
                (((t, 2), c + 1), ((bestF.toList, (ppArr (c + 1)).toList), 0))) := by
            unfold dpStep; dsimp only
            simp only [show d.2.length - 1 = n from rfl, decide_eq_true hlt_tn,
              show decide ((2 : ℕ) = 0) = false by decide,
              show decide ((2 : ℕ) = 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
              show n - t = j from rfl, show d.1.getD j 0 = p from rfl,
              show d.2.getD j [] = LB from rfl, show d.2.getD p [] = LP from rfl,
              decide_eq_true hlt, hacc_eq]
          obtain ⟨hr2, hb2⟩ := hone hst
            (hsz t 2 c bestF.toList _ le_rfl (by omega) le_rfl (by omega) (hcp_bd _)
              (hpp_bd c (by omega)) htl_w)
            (hsz t 2 (c + 1) bestF.toList _ le_rfl (by omega) le_rfl (by omega) (hcp_bd _)
              (hpp_bd (c + 1) hc) htl_w)
          exact hchain hr1 hb1 hr2 hb2
      obtain ⟨hr_p2a, hb_p2a⟩ := hph2 (2 ^ LP.length) le_rfl
      let tbls_next := toLists (tablesFPT R (fun _ => 1) L (t + 1))
      have htbls_eq : listUpdate tbls p (ppArr (2 ^ LP.length)).toList = tbls_next := by
        rw [listUpdate_eq_set]
        dsimp only [tbls_next, tbls, toLists, tablesFPT, processNode]
        rw [← hpF_val, hpp_eq, Vector.toList_set, List.map_set]
      have hnext_bd : tbls_next.length = d.2.length ∧
          ∀ tbl ∈ tbls_next, tbl.length ≤ 2 ^ (w + 1) ∧ ∀ v ∈ tbl, v ≤ (t + 1) * (w + 1) := by
        refine ⟨by simp [tbls_next, toLists, hn1], fun tbl htbl => ?_⟩
        rw [← htbls_eq, listUpdate_eq_set] at htbl
        rcases List.mem_or_eq_of_mem_set htbl with hold | rfl
        · exact htl_w tbl hold
        · exact hpp_bd _ le_rfl
      have hst_p2end : dpStep (((G, d), tbls),
            (((t, 2), 2 ^ LP.length), ((bestF.toList, (ppArr (2 ^ LP.length)).toList), 0))) =
          some (((G, d), tbls_next), (((t + 1, 0), 0), (([], []), 0))) := by
        unfold dpStep; dsimp only
        simp only [show d.2.length - 1 = n from rfl, decide_eq_true hlt_tn,
          show decide ((2 : ℕ) = 0) = false by decide,
          show decide ((2 : ℕ) = 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
          show n - t = j from rfl, show d.1.getD j 0 = p from rfl,
          show d.2.getD p [] = LP from rfl, Nat.lt_irrefl, decide_false, htbls_eq]
      have hnext_sz : (encOption encDPState
          (some (((G, d), tbls_next), (((t + 1, 0), 0), (([], []), 0))))).length ≤ B :=
        dp_state_size_le hnext_bd.1
          (fun tbl h => ⟨(hnext_bd.2 tbl h).1, fun v hv =>
            (hnext_bd.2 tbl h).2 v hv |>.trans (Nat.mul_le_mul_right _ (by omega))⟩)
          (by omega) (by omega) (by omega) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ (by omega)
      obtain ⟨h1_p2, h2_p2⟩ := hone hst_p2end
        (hsz t 2 _ bestF.toList _ le_rfl (by omega) le_rfl hcapP_le (hcp_bd _)
          (hpp_bd _ le_rfl) htl_w) hnext_sz
      obtain ⟨hr_p2, hb_p2⟩ := hchain hr_p2a hb_p2a h1_p2 h2_p2
      obtain ⟨hr01, hb01⟩ := hchain hrun₀ hbd₀ hr_p0 hb_p0
      obtain ⟨hr012, hb012⟩ := hchain hr01 hb01 hr_p1 hb_p1
      obtain ⟨hr_all, hb_all⟩ := hchain hr012 hb012 hr_p2 hb_p2
      have hP1 : 1 ≤ 2 ^ (w + 1) := Nat.one_le_two_pow
      refine ⟨hnext_bd, _, ?_, hr_all, hb_all⟩
      rw [Nat.succ_mul]; omega
  obtain ⟨⟨htlN, htbdN⟩, rN, hrN, hrunN, hbdN⟩ := hnode_loop n le_rfl
  -- Root pass: `2 ^ L0.length` steps simulate `rootPass`, then step `2 ^ L0.length + 1` gives
  -- `none`!
  set vecN := tablesFPT R (fun _ => 1) L n
  set tblsN := toLists vecN
  set L0 := d.2.getD 0 []
  obtain ⟨hL0_nd, hL0_len, hL0_V⟩ := getD_bag_spec hd hd.1
  have hL0_eq : L 0 = liftVertList G L0 hL0_V := by
    have hlc : ∀ {B₁ B₂ : List ℕ} (_ : B₁ = B₂) (h₁ : ∀ v ∈ B₁, v ∈ G.vertices)
        (h₂ : ∀ v ∈ B₂, v ∈ G.vertices), liftVertList G B₁ h₁ = liftVertList G B₂ h₂ := by
      rintro _ _ rfl _ _; rfl
    exact hlc (congrArg (fun k => d.2.getD k []) (Fin.val_zero (n + 1))) _ _
  have hL0_l : (L 0).length = L0.length := hL_len 0
  have hnil_lift : ∀ hn : ∀ v ∈ ([] : List ℕ), v ∈ G.vertices, liftVertList G [] hn = [] :=
    fun hn => List.map_eq_nil_iff.mp (map_val_liftVertList hn)
  have htbl0 : tblsN.getD 0 [] = (vecN[(0 : Fin (n + 1))]).toList := by
    dsimp [tblsN, toLists]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp), Option.map_some, Option.getD_some,
      Vector.getElem_toList]; rfl
  let rp (c : ℕ) : ℕ := rootPass G.induced (fun _ => 1) (L 0) vecN[(0 : Fin (n + 1))] c
  have hrp_le : ∀ c, rp c ≤ (n + 1) * (w + 1) := by
    intro c; induction c with
    | zero => simp [rp, rootPass]
    | succ c ihc =>
      dsimp only [rp, rootPass]
      split_ifs
      · refine max_le ihc ?_
        have hfw0 := forgetWeightNat_eq (fun _ h => False.elim (List.not_mem_nil h)) hL0_V hL0_nd c
        rw [hnil_lift] at hfw0
        rw [hL0_eq, ← hfw0, ← list_getD_toList, ← htbl0]
        have h1 := hfw_le [] L0 hL0_len c
        have h2 : (tblsN.getD 0 []).getD c 0 ≤ n * (w + 1) := by
          have hm : tblsN.getD 0 [] ∈ tblsN := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact List.getElem_mem _
          rw [List.getD_eq_getElem?_getD]
          cases hg : (tblsN.getD 0 [])[c]? with
          | none => simp
          | some y => exact (htbdN _ hm).2 y (List.mem_of_getElem? hg)
        dsimp only [L0] at h1
        rw [Nat.succ_mul]; omega
      · exact ihc
  have htblsN_w : ∀ tbl ∈ tblsN, tbl.length ≤ 2 ^ (w + 1) ∧ ∀ v ∈ tbl, v ≤ (n + 1) * (w + 1) :=
    fun tbl h => ⟨(htbdN tbl h).1, fun v hv => (htbdN tbl h).2 v hv |>.trans (by nlinarith)⟩
  have hcap0 : 2 ^ L0.length ≤ 2 ^ (w + 1) := hbag_2pow 0 hd.1
  have hrp_loop : ∀ c ≤ 2 ^ L0.length,
      dpStepOpt^[c] (some (((G, d), tblsN), (((n, 0), 0), (([], []), 0)))) =
        some (((G, d), tblsN), (((n, 0), c), (([], []), rp c))) ∧
        ∀ i ≤ c, (encOption encDPState
          (dpStepOpt^[i] (some (((G, d), tblsN), (((n, 0), 0), (([], []), 0)))))).length ≤ B ∧
          (dpStepOpt^[i] (some (((G, d), tblsN), (((n, 0), 0), (([], []), 0))))).isSome = true := by
    intro c; induction c with
    | zero =>
      intro _; refine ⟨rfl, fun i hi => ?_⟩; obtain rfl : i = 0 := by omega
      exact ⟨dp_state_size_le htlN htblsN_w (by omega) (by omega) (Nat.zero_le _)
        ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ (hrp_le 0), rfl⟩
    | succ c ihc =>
      intro hc
      obtain ⟨hr1, hb1⟩ := ihc (by omega)
      have hlt : c < 2 ^ L0.length := by omega
      have hans_eq : (if indepMaskNat G L0 c then
          maxNat (rp c) (forgetWeightNat [] L0 c + (tblsN.getD 0 []).getD c 0)
          else rp c) = rp (c + 1) := by
        have hfw0 := forgetWeightNat_eq (fun _ h => False.elim (List.not_mem_nil h)) hL0_V hL0_nd c
        rw [hnil_lift] at hfw0
        rw [indepMaskNat_eq hL0_V, hfw0, maxNat_eq_max, htbl0, list_getD_toList, ← hL0_eq]; rfl
      have hst : dpStep (((G, d), tblsN), (((n, 0), c), (([], []), rp c))) =
          some (((G, d), tblsN), (((n, 0), c + 1), (([], []), rp (c + 1)))) := by
        unfold dpStep; dsimp only
        simp only [show d.2.length - 1 = n from rfl, Nat.lt_irrefl, decide_false,
          Bool.false_eq_true, ↓reduceIte, show d.2.getD 0 [] = L0 from rfl,
          decide_eq_true hlt, hans_eq]
      obtain ⟨hr2, hb2⟩ := hone hst
        (dp_state_size_le htlN htblsN_w (by omega) (by omega) (by omega)
          ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ (hrp_le c))
        (dp_state_size_le htlN htblsN_w (by omega) (by omega) (by omega)
          ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ (hrp_le (c + 1)))
      exact hchain hr1 hb1 hr2 hb2
  obtain ⟨hr_rp, hb_rp⟩ := hrp_loop (2 ^ L0.length) le_rfl
  obtain ⟨hr_tot, hb_tot⟩ := hchain hrunN hbdN hr_rp hb_rp
  set fin : DPState := (((G, d), tblsN), (((n, 0), 2 ^ L0.length), (([], []), rp (2 ^ L0.length))))
  have hnone : dpStep fin = none := by
    simp [fin, dpStep, n, L0]
  have hleast : IsLeast {i : ℕ | encOption encDPState
      (dpStepOpt^[i + 1] (some (initDP (G, d)))) = []} (rN + 2 ^ L0.length) := by
    refine ⟨?_, fun j hj => ?_⟩
    · change encOption encDPState (dpStepOpt^[rN + 2 ^ L0.length + 1] (some (initDP (G, d)))) = []
      rw [Function.iterate_succ_apply', hr_tot]; simp [dpStepOpt, hnone]
    · by_contra hlt
      change encOption encDPState (dpStepOpt^[j + 1] (some (initDP (G, d)))) = [] at hj
      have hs := (hb_tot (j + 1) (by omega)).2
      cases ho : dpStepOpt^[j + 1] (some (initDP (G, d))) with
      | none => rw [ho] at hs; cases hs
      | some s => rw [ho, encOption_some] at hj; cases hj
  have hans_mwis : fin.2.2.2 = G.indepNum := by
    change rp (2 ^ L0.length) = G.induced.indepNum
    dsimp only [rp]
    rw [← hL0_l]
    exact mwisFPT_one_eq_indepNum R (RawRTD.isBagOrder_bagList hd)
  refine ⟨rN + 2 ^ L0.length, fin, ?_, hleast, hr_tot, rfl, hans_mwis,
    fun i hi => (hb_tot i hi).1⟩
  calc rN + 2 ^ L0.length ≤ n * (6 * 2 ^ (w + 1)) + 6 * 2 ^ (w + 1) := by omega
    _ = 6 * d.2.length * 2 ^ (w + 1) := by rw [← hn1]; ring

/-! ### Part 4: Single-Exponential FPT Turing Machine for `Graph.vertexCoverNum` -/

/-- **Fixed-Parameter Tractable Vertex Cover Optimization by Treewidth**:
there exists a single deterministic multi-tape Turing machine computing
`Cslib.Complexity.Graph.vertexCoverNum` (returning the exact minimum vertex-cover cardinality in
binary) within time and space `≤ C₁ * 2 ^ (C₂ * G.induced.treewidth) * (|encGraph G| + 1) ^ C₃`
for every graph `G`. -/
theorem exists_tm_vertexCoverNum_treewidth :
    ∃ C₁ C₂ C₃ : ℕ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ 1 ≤ C₃ ∧
      ComputableInTimeAndSpace Graph.vertexCoverNum encGraph encNat
        (fun G => C₁ * 2 ^ (C₂ * G.induced.treewidth) * ((encGraph G).length + 1) ^ C₃)
        (fun G => C₁ * 2 ^ (C₂ * G.induced.treewidth) * ((encGraph G).length + 1) ^ C₃) := by
  obtain ⟨fTD, C_td, D_td, hCtd, hDtd, hfTD_spec, htm_td⟩ := exists_tm_approxTD
  let ValPair := {x : Graph × RawRTD // RawRTD.ValidFor x.1 (4 * x.1.induced.treewidth + 4) x.2}
  let encVP : ValPair ↪ List Bool :=
    ⟨fun x => encPair encGraph encRawRTD x.1,
      fun a b h => Subtype.ext ((encPair encGraph encRawRTD).injective h)⟩
  have htm_td' : ComputableInTimeAndSpace
      (fun G : Graph => (⟨fTD G, (hfTD_spec G).1.symm ▸ (hfTD_spec G).2.1⟩ : ValPair))
      encGraph encVP
      (fun G => C_td * 2 ^ (6 * G.induced.treewidth) * ((encGraph G).length + 1) ^ D_td)
      (fun G => C_td * ((encGraph G).length + 1) ^ D_td) := htm_td
  have hinit' : ComputableInPolyTime (fun x : ValPair => initDP x.1) encVP encDPState :=
    computableInPolyTime_initDP.comp (of_eq fun _ => rfl)
  have hext' : ComputableInPolyTime
      (fun st : DPState => st.1.1.1.distinctVertices.length - st.2.2.2) encDPState encNat := by
    have hs := id' (encIn := encDPState)
    have hG : ComputableInPolyTime (fun st : DPState => st.1.1.1) encDPState encGraph :=
      (show ComputableInPolyTime (fun st : DPState => st.1.1) encDPState
        (encPair encGraph encRawRTD) from
          (show ComputableInPolyTime Prod.fst encDPState
            (encPair encGd (encList (encList encNat))) from hs.fst').fst').fst'
    have hdv := (by fun_prop : ComputableInPolyTime Graph.distinctVertices
      encGraph (encList encNat)).comp hG
    have hn := unary_to_binary.comp ((length_list encNat).comp hdv)
    have hans : ComputableInPolyTime (fun st : DPState => st.2.2.2) encDPState encNat :=
      (show ComputableInPolyTime Prod.snd encDPState
        (encPair (encPair (encPair encUnary encUnary) encNat)
          (encPair (encPair (encList encNat) (encList encNat)) encNat)) from hs.snd').snd'.snd'
    exact binary_sub.comp (hn.prod hans)
  let wOf (x : ValPair) : ℕ := 4 * x.1.1.induced.treewidth + 4
  let Rdp (x : ValPair) : ℕ := 6 * x.1.2.2.length * 2 ^ (wOf x + 1)
  let Mdp (x : ValPair) : ℕ := 64 * 2 ^ (wOf x + 1) * ((encVP x).length + wOf x + 2) ^ 2
  obtain ⟨C_dp, D_dp, hCdp, hDdp, htm_dp⟩ := computableInTimeAndSpace_iterateOption
    (init := fun x : ValPair => initDP x.1) (step := dpStep)
    (extract := fun st : DPState => st.1.1.1.distinctVertices.length - st.2.2.2)
    (res := fun x : ValPair => x.1.1.vertexCoverNum)
    (R := Rdp) (M := Mdp) hinit' computableInPolyTime_dpStep hext'
    (fun x => by
      obtain ⟨r, fin, hr, hleast, hfin, hGd, hans, hM⟩ := dp_terminates x.2
      refine ⟨r, fin, hr, hleast, hfin, ?_, hM⟩
      have hG : fin.1.1.1 = x.1.1 := congrArg Prod.fst hGd
      rw [hG, hans, Graph.vertexCoverNum_eq_card_sub_indepNum, Graph.length_distinctVertices])
  obtain ⟨C_c, hCc, htm_tot⟩ := computableInTimeAndSpace_comp htm_td' htm_dp
  have hcomp_eq : (fun G : Graph => (fTD G).1.vertexCoverNum) = Graph.vertexCoverNum := by
    funext G; rw [(hfTD_spec G).1]
  change ComputableInTimeAndSpace (fun G => (fTD G).1.vertexCoverNum) _ _ _ _ at htm_tot
  rw [hcomp_eq] at htm_tot
  -- Bound combined time and space by `C₁ * 2 ^ (C₂ * tw) * (L + 1) ^ C₃`!
  let C₂ : ℕ := 6 + 4 * (D_dp + 1)
  let C₃ : ℕ := max D_td (6 * D_dp + 1)
  let K_m : ℕ := 64 * 32 * 265 ^ 2 + 258
  let C₁ : ℕ := C_c * (2 * C_td + C_dp * 385 * K_m ^ D_dp + 2)
  obtain ⟨kt, St, hfinSt, tmt, htmt⟩ := htm_tot
  refine ⟨C₁, C₂, C₃, Nat.mul_pos hCc (by omega), by dsimp [C₂]; omega,
    (le_max_left _ _).trans' hDtd,
    ⟨kt, St, hfinSt, tmt, fun G => ⟨(htmt G).1, (htmt G).2.1.mono ?_, (htmt G).2.2.mono ?_⟩⟩⟩
  all_goals
    set L := (encGraph G).length
    set tw := G.induced.treewidth
    let x : ValPair := ⟨fTD G, (hfTD_spec G).1.symm ▸ (hfTD_spec G).2.1⟩
    have hxG : x.1.1 = G := (hfTD_spec G).1
    have hn_L : G.distinctVertices.length ≤ L := by
      have h1 : G.distinctVertices.length ≤ G.vertices.length := by
        rw [Graph.length_distinctVertices]; exact List.toFinset_card_le _
      have h2 := encGraph_vertices_length_le G
      exact h1.trans ((length_le_length_encList encNat G.vertices).trans (by omega))
    have htw_L : tw ≤ L := (treewidth_induced_le_length_distinctVertices G).trans hn_L
    have h13 : L + 1 ≤ (L + 1) ^ 3 := le_self_pow₀ (by omega) (by decide)
    have h36 : (L + 1) ^ 3 ≤ (L + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hdL : (encRawRTD (fTD G).2).length ≤ 128 * (L + 1) ^ 3 := (hfTD_spec G).2.2.2
    have hvp_L : (encVP x).length + 1 ≤ 258 * (L + 1) ^ 3 := by
      change (encPair encGraph encRawRTD (fTD G)).length + 1 ≤ _
      rw [length_encPair, (hfTD_spec G).1]
      change 2 * L + 1 + (encRawRTD (fTD G).2).length + 1 ≤ _
      omega
    have hw_eq : wOf x = 4 * tw + 4 := by dsimp [wOf]; rw [hxG]
    have hpow_w : 2 ^ (wOf x + 1) = 32 * 2 ^ (4 * tw) := by
      rw [hw_eq, show 4 * tw + 4 + 1 = 4 * tw + 5 by omega, pow_add]; ring
    have hM_bd : Mdp x + (encVP x).length + 1 ≤ K_m * 2 ^ (4 * tw) * (L + 1) ^ 6 := by
      dsimp only [Mdp]
      rw [hpow_w, hw_eq]
      have hbase : (encVP x).length + (4 * tw + 4) + 2 ≤ 265 * (L + 1) ^ 3 := by omega
      have hsq : ((encVP x).length + (4 * tw + 4) + 2) ^ 2 ≤ 265 ^ 2 * (L + 1) ^ 6 :=
        (Nat.pow_le_pow_left hbase 2).trans_eq (by rw [Nat.mul_pow, ← pow_mul])
      have hvp2 : (encVP x).length + 1 ≤ 258 * 2 ^ (4 * tw) * (L + 1) ^ 6 := by
        have hP : 1 ≤ 2 ^ (4 * tw) := Nat.one_le_two_pow
        calc (encVP x).length + 1 ≤ 258 * 1 * (L + 1) ^ 6 := by omega
          _ ≤ 258 * 2 ^ (4 * tw) * (L + 1) ^ 6 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)
      have hm1 : 64 * (32 * 2 ^ (4 * tw)) * ((encVP x).length + (4 * tw + 4) + 2) ^ 2 ≤
          64 * 32 * 265 ^ 2 * 2 ^ (4 * tw) * (L + 1) ^ 6 :=
        (Nat.mul_le_mul_left _ hsq).trans_eq (by ring)
      calc 64 * (32 * 2 ^ (4 * tw)) * ((encVP x).length + (4 * tw + 4) + 2) ^ 2 +
            (encVP x).length + 1
          ≤ 64 * 32 * 265 ^ 2 * 2 ^ (4 * tw) * (L + 1) ^ 6 +
              258 * 2 ^ (4 * tw) * (L + 1) ^ 6 := by omega
        _ = K_m * 2 ^ (4 * tw) * (L + 1) ^ 6 := by dsimp only [K_m]; ring
    have hMD : (Mdp x + (encVP x).length + 1) ^ D_dp ≤
        K_m ^ D_dp * 2 ^ (4 * D_dp * tw) * (L + 1) ^ (6 * D_dp) :=
      (Nat.pow_le_pow_left hM_bd D_dp).trans_eq (by
        simp only [Nat.mul_pow, ← pow_mul]; ring_nf)
    have hR_bd : Rdp x + 1 ≤ 385 * 2 ^ (4 * tw) * (L + 1) := by
      dsimp only [Rdp]; rw [hpow_w]
      have hdl : x.1.2.2.length ≤ L + 1 := ((hfTD_spec G).2.2.1).trans (by omega)
      have hP : 1 ≤ 2 ^ (4 * tw) := Nat.one_le_two_pow
      have h1 : 6 * x.1.2.2.length * (32 * 2 ^ (4 * tw)) ≤ 192 * (L + 1) * 2 ^ (4 * tw) :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdl)).trans_eq (by ring)
      have h2 : 1 ≤ 2 ^ (4 * tw) * (L + 1) := Nat.mul_pos hP (by omega)
      nlinarith
    have hpow6 : 2 ^ (6 * tw) ≤ 2 ^ (C₂ * tw) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp [C₂]; omega))
    have hpowD : 2 ^ (4 * (D_dp + 1) * tw) ≤ 2 ^ (C₂ * tw) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp [C₂]; omega))
    have hpowD0 : 2 ^ (4 * D_dp * tw) ≤ 2 ^ (C₂ * tw) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp [C₂]; omega))
    have hL_td : (L + 1) ^ D_td ≤ (L + 1) ^ C₃ :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hL_dp : (L + 1) ^ (6 * D_dp + 1) ≤ (L + 1) ^ C₃ :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hL_dp0 : (L + 1) ^ (6 * D_dp) ≤ (L + 1) ^ C₃ :=
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans hL_dp
    have htd_le : C_td * 2 ^ (6 * tw) * (L + 1) ^ D_td ≤
        C_td * 2 ^ (C₂ * tw) * (L + 1) ^ C₃ :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow6) hL_td
    have htds_le : C_td * (L + 1) ^ D_td ≤ C_td * 2 ^ (C₂ * tw) * (L + 1) ^ C₃ :=
      Nat.mul_le_mul (by
        calc C_td = C_td * 1 := (mul_one _).symm
          _ ≤ C_td * 2 ^ (C₂ * tw) := Nat.mul_le_mul_left _ Nat.one_le_two_pow) hL_td
    set Z := 2 ^ (C₂ * tw) * (L + 1) ^ C₃
    have h1_le : 1 ≤ Z := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ (by omega))
    have htdZ : C_td * 2 ^ (6 * tw) * (L + 1) ^ D_td ≤ C_td * Z :=
      htd_le.trans_eq (by dsimp only [Z]; ring)
    have htdsZ : C_td * (L + 1) ^ D_td ≤ C_td * Z :=
      htds_le.trans_eq (by dsimp only [Z]; ring)
  · have hdp_le : C_dp * (Rdp x + 1) * (Mdp x + (encVP x).length + 1) ^ D_dp ≤
        (C_dp * 385 * K_m ^ D_dp) * Z := by
      calc C_dp * (Rdp x + 1) * (Mdp x + (encVP x).length + 1) ^ D_dp
          ≤ C_dp * (385 * 2 ^ (4 * tw) * (L + 1)) *
              (K_m ^ D_dp * 2 ^ (4 * D_dp * tw) * (L + 1) ^ (6 * D_dp)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hR_bd) hMD
        _ = C_dp * 385 * K_m ^ D_dp * (2 ^ (4 * tw) * 2 ^ (4 * D_dp * tw)) *
              (L + 1) ^ (6 * D_dp + 1) := by rw [pow_succ]; ring
        _ = C_dp * 385 * K_m ^ D_dp * 2 ^ (4 * (D_dp + 1) * tw) *
              (L + 1) ^ (6 * D_dp + 1) := by
            rw [← pow_add, show 4 * tw + 4 * D_dp * tw = 4 * (D_dp + 1) * tw by ring]
        _ ≤ C_dp * 385 * K_m ^ D_dp * 2 ^ (C₂ * tw) * (L + 1) ^ C₃ :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hpowD) hL_dp
        _ = (C_dp * 385 * K_m ^ D_dp) * Z := by dsimp only [Z]; ring
    calc C_c * (C_td * 2 ^ (6 * tw) * (L + 1) ^ D_td +
            C_dp * (Rdp x + 1) * (Mdp x + (encVP x).length + 1) ^ D_dp + 1)
        ≤ C_c * (2 * (C_td * Z) + (C_dp * 385 * K_m ^ D_dp) * Z + 2 * Z) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = C₁ * 2 ^ (C₂ * tw) * (L + 1) ^ C₃ := by dsimp only [C₁, Z]; ring
  · have hdps_le : C_dp * (Mdp x + (encVP x).length + 1) ^ D_dp ≤
        (C_dp * 385 * K_m ^ D_dp) * Z := by
      calc C_dp * (Mdp x + (encVP x).length + 1) ^ D_dp
          ≤ C_dp * (K_m ^ D_dp * 2 ^ (4 * D_dp * tw) * (L + 1) ^ (6 * D_dp)) :=
            Nat.mul_le_mul_left _ hMD
        _ = (C_dp * 1 * K_m ^ D_dp) * 2 ^ (4 * D_dp * tw) * (L + 1) ^ (6 * D_dp) := by ring
        _ ≤ (C_dp * 385 * K_m ^ D_dp) * 2 ^ (C₂ * tw) * (L + 1) ^ C₃ :=
            Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))) hpowD0) hL_dp0
        _ = (C_dp * 385 * K_m ^ D_dp) * Z := by dsimp only [Z]; ring
    calc C_c * (C_td * 2 ^ (6 * tw) * (L + 1) ^ D_td + C_td * (L + 1) ^ D_td +
            C_dp * (Mdp x + (encVP x).length + 1) ^ D_dp + 1)
        ≤ C_c * (2 * (C_td * Z) + (C_dp * 385 * K_m ^ D_dp) * Z + 2 * Z) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = C₁ * 2 ^ (C₂ * tw) * (L + 1) ^ C₃ := by dsimp only [C₁, Z]; ring

end Papers.arxiv_1904_12503

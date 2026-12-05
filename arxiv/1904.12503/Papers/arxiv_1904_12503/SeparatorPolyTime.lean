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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_1904_12503.BalancedSeparator

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Computability of Small Vertex-Separator Search

This module certifies that the executable unit-capacity augmenting-path vertex-separator routine
`findSmallSeparator` from `BalancedSeparator` is computable in polynomial time on a deterministic
multi-tape Turing machine (`computableInPolyTime_findSmallSeparator`), along with reusable
polynomial-time list helpers (`length_encList_le_of_nodup_subset`,
`computableInPolyTime_memListBool`, `computableInPolyTime_insertNodupNat`).
-/

public section

namespace Papers.arxiv_1904_12503

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Binary encoding of a split vertex `(v, b) : ℕ × Bool`. -/
abbrev encSplitV : SplitV ↪ List Bool := encPair encNat encBool

/-- Binary encoding of a directed split-network arc. -/
abbrev encSplitArc : SplitArc ↪ List Bool := encPair encSplitV encSplitV

/-- Input encoding for `findSmallSeparator`: `(((G, U), (X₁, X₂)), b)` with `b` in unary. -/
abbrev encSepIn : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) ↪ List Bool :=
  encPair (encPair (encPair encGraph (encList encNat))
    (encPair (encList encNat) (encList encNat))) encUnary

private abbrev encTree : List (SplitV × SplitV) ↪ List Bool :=
  encList (encPair encSplitV encSplitV)

/-- Size bound for a duplicate-free encoded list whose elements come from `pool`. -/
lemma length_encList_le_of_nodup_subset {α : Type} (enc : α ↪ List Bool)
    {l pool : List α} (hnd : l.Nodup) (hsub : ∀ a ∈ l, a ∈ pool) :
    (encList enc l).length ≤ pool.length * (2 * (encList enc pool).length + 2) := by
  have hlen : l.length ≤ pool.length := by
    classical
    calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ pool.toFinset.card := Finset.card_le_card fun a ha =>
          List.mem_toFinset.mpr (hsub a (List.mem_toFinset.mp ha))
      _ ≤ pool.length := List.toFinset_card_le pool
  have helem : ∀ a ∈ l, (enc a).length ≤ (encList enc pool).length :=
    fun a ha => length_le_encList_of_mem enc (hsub a ha)
  exact (length_encList_le enc l helem).trans
    (Nat.mul_le_mul hlen (by omega))

private lemma length_encList_pair_le_of_fst_nodup {α : Type} (enc : α ↪ List Bool)
    {l : List (α × α)} {pool : List α} (hnd : (l.map Prod.fst).Nodup)
    (hsub : ∀ p ∈ l, p.1 ∈ pool ∧ p.2 ∈ pool) :
    (encList (encPair enc enc) l).length ≤
      pool.length * (8 * (encList enc pool).length + 6) := by
  have hlen : l.length ≤ pool.length := by
    classical
    calc l.length = (l.map Prod.fst).length := (List.length_map _).symm
      _ = (l.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ pool.toFinset.card := Finset.card_le_card fun a ha => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
          exact List.mem_toFinset.mpr (hsub p hp).1
      _ ≤ pool.length := List.toFinset_card_le pool
  have helem : ∀ p ∈ l, (encPair enc enc p).length ≤ 3 * (encList enc pool).length + 1 := by
    intro p hp
    have h1 := length_le_encList_of_mem enc (hsub p hp).1
    have h2 := length_le_encList_of_mem enc (hsub p hp).2
    simp only [length_encPair]; omega
  exact (length_encList_le (encPair enc enc) l helem).trans
    (Nat.mul_le_mul hlen (by omega))

/-- Polynomial-time membership test `memListBool` from a polynomial-time equality test. -/
lemma computableInPolyTime_memListBool {α : Type} [DecidableEq α]
    (enc : α ↪ List Bool) (heq : ComputableInPolyTime (fun p : α × α => decide (p.1 = p.2))
      (encPair enc enc) encBool) :
    ComputableInPolyTime (fun p : List α × α => memListBool p.1 p.2)
      (encPair (encList enc) enc) encBool := by
  have hp0 := id' (encIn := encPair (encList enc) enc)
  apply anyWithInput hp0.fst'
  have hq := id' (encIn := encPair (encPair (encList enc) enc) enc)
  exact heq.comp (hq.snd'.prod hq.fst'.snd')

/-- Duplicate-free insertion `insertNodupNat` is computable in polynomial time. -/
@[fun_prop]
lemma computableInPolyTime_insertNodupNat :
    ComputableInPolyTime (fun p : List ℕ × ℕ => insertNodupNat p.1 p.2)
      (encPair (encList encNat) encNat) (encList encNat) := by
  simp_rw [insertNodupNat_eq_ite]
  have hm := computableInPolyTime_memListBool encNat (by fun_prop)
  have hp := id' (encIn := encPair (encList encNat) encNat)
  exact (hm.comp (hp.fst'.prod hp.snd')).ite hp.fst'
    ((listAppend encNat).comp (hp.fst'.prod ((cons encNat).comp (hp.snd'.prod (const [])))))

private lemma computableInPolyTime_eqSplitV :
    ComputableInPolyTime (fun p : SplitV × SplitV => decide (p.1 = p.2))
      (encPair encSplitV encSplitV) encBool := by
  have heq : (fun p : SplitV × SplitV => decide (p.1 = p.2)) =
      fun p => decide (p.1.1 = p.2.1) && decide (p.1.2 = p.2.2) := by
    funext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩; simp [Prod.mk.injEq]
  rw [heq]; fun_prop

private lemma computableInPolyTime_eqSplitArc :
    ComputableInPolyTime (fun p : SplitArc × SplitArc => decide (p.1 = p.2))
      (encPair encSplitArc encSplitArc) encBool := by
  have heq : (fun p : SplitArc × SplitArc => decide (p.1 = p.2)) =
      fun p => decide (p.1.1 = p.2.1) && decide (p.1.2 = p.2.2) := by
    funext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩; simp [Prod.mk.injEq]
  rw [heq]
  have hp := id' (encIn := encPair encSplitArc encSplitArc)
  exact bool_and'
    (computableInPolyTime_eqSplitV.comp (hp.fst'.fst'.prod hp.snd'.fst'))
    (computableInPolyTime_eqSplitV.comp (hp.fst'.snd'.prod hp.snd'.snd'))

private lemma computableInPolyTime_isResArc :
    ComputableInPolyTime
      (fun p : ((List SplitArc × List SplitArc) × SplitV) × SplitV =>
        isResArc p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encSplitArc) (encList encSplitArc)) encSplitV)
        encSplitV) encBool := by
  have hm := computableInPolyTime_memListBool encSplitArc computableInPolyTime_eqSplitArc
  have hp := id' (encIn := encPair
    (encPair (encPair (encList encSplitArc) (encList encSplitArc)) encSplitV) encSplitV)
  have harcs := hp.fst'.fst'.fst'
  have hF := hp.fst'.fst'.snd'
  have hxy := hp.fst'.snd'.prod hp.snd'
  have hyx := hp.snd'.prod hp.fst'.snd'
  exact bool_or'
    (bool_and' (hm.comp (harcs.prod hxy)) (bool_not.comp (hm.comp (hF.prod hxy))))
    (hm.comp (hF.prod hyx))

private lemma computableInPolyTime_bfsInsert :
    ComputableInPolyTime (fun p : List (SplitV × SplitV) × (SplitV × SplitV) =>
        bfsInsert p.1 p.2)
      (encPair encTree (encPair encSplitV encSplitV)) encTree := by
  have hp := id' (encIn := encPair encTree (encPair encSplitV encSplitV))
  have hcond : ComputableInPolyTime (fun p : List (SplitV × SplitV) × (SplitV × SplitV) =>
      p.1.any fun q => decide (q.1 = p.2.1))
      (encPair encTree (encPair encSplitV encSplitV)) encBool := by
    apply anyWithInput hp.fst'
    have hr := id' (encIn := encPair (encPair encTree (encPair encSplitV encSplitV))
      (encPair encSplitV encSplitV))
    exact computableInPolyTime_eqSplitV.comp (hr.snd'.fst'.prod hr.fst'.snd'.fst')
  have happ := (listAppend (encPair encSplitV encSplitV)).comp
    (hp.fst'.prod ((cons (encPair encSplitV encSplitV)).comp (hp.snd'.prod (const []))))
  exact hcond.ite hp.fst' happ

private def encBfsX :
    (((List SplitV × List SplitArc) × List SplitArc) × List (SplitV × SplitV)) ↪ List Bool :=
  encPair (encPair (encPair (encList encSplitV) (encList encSplitArc))
    (encList encSplitArc)) encTree

private lemma computableInPolyTime_bfsStep :
    ComputableInPolyTime
      (fun x : ((List SplitV × List SplitArc) × List SplitArc) × List (SplitV × SplitV) =>
        bfsStep x.1.1.1 x.1.1.2 x.1.2 x.2)
      encBfsX encTree := by
  let encQ := encPair (encPair encBfsX encTree) (encPair encSplitV encSplitV)
  let encP := encPair (encPair (encList encSplitArc) (encList encSplitArc)) encSplitV
  have hinner : ComputableInPolyTime
      (fun q : ((((List SplitV × List SplitArc) × List SplitArc) × List (SplitV × SplitV)) ×
          List (SplitV × SplitV)) × (SplitV × SplitV) =>
        q.1.1.1.1.1.foldl (fun a y =>
          if isResArc q.1.1.1.1.2 q.1.1.1.2 q.2.1 y then bfsInsert a (y, q.2.1) else a) q.1.2)
      encQ encTree := by
    have h1 := fst (encPair encBfsX encTree) (encPair encSplitV encSplitV)
    have h2 := snd (encPair encBfsX encTree) (encPair encSplitV encSplitV)
    have h11 : ComputableInPolyTime (fun q : _ => q.1.1) encQ
        (encPair (encPair (encPair (encList encSplitV) (encList encSplitArc))
          (encList encSplitArc)) encTree) := h1.fst'
    have h111 := h11.fst'; have h1111 := h111.fst'
    have hpar_q : ComputableInPolyTime _ encQ encP :=
      (h1111.snd'.prod h111.snd').prod h2.fst'
    have hlist_q : ComputableInPolyTime _ encQ (encList encSplitV) := h1111.fst'
    have hinit_q : ComputableInPolyTime _ encQ encTree := h1.snd'
    have hstep_q : ComputableInPolyTime
        (fun s : ((((List SplitArc × List SplitArc) × SplitV) × List (SplitV × SplitV)) × SplitV) =>
          if isResArc s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.2 then
            bfsInsert s.1.2 (s.2, s.1.1.2) else s.1.2)
        (encPair (encPair encP encTree) encSplitV) encTree := by
      have hs1 := fst (encPair encP encTree) encSplitV
      have hs2 := snd (encPair encP encTree) encSplitV
      have hs11 := hs1.fst'; have hs12 := hs1.snd'
      have hcond : ComputableInPolyTime
          (fun s : (((List SplitArc × List SplitArc) × SplitV) × List (SplitV × SplitV)) × SplitV =>
            isResArc s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.2)
          (encPair (encPair encP encTree) encSplitV) encBool :=
        (computableInPolyTime_isResArc.comp (hs11.prod hs2)).of_enc_eq fun _ => rfl
      have hins : ComputableInPolyTime
          (fun s : (((List SplitArc × List SplitArc) × SplitV) × List (SplitV × SplitV)) × SplitV =>
            bfsInsert s.1.2 (s.2, s.1.1.2))
          (encPair (encPair encP encTree) encSplitV) encTree :=
        (computableInPolyTime_bfsInsert.comp (hs12.prod (hs2.prod hs11.snd'))).of_enc_eq
          fun _ => rfl
      exact hcond.ite hins hs12
    refine foldlWith_of_bounded_growth (encIn := encQ) (encA := encSplitV) (encB := encTree)
      (encL := encList encSplitV) (encP := encP)
      (par := fun q => ((q.1.1.1.1.2, q.1.1.1.2), q.2.1))
      (list := fun q => q.1.1.1.1.1)
      (init := fun q => q.1.2)
      (step := fun par a y =>
        if isResArc par.1.1 par.1.2 par.2 y then bfsInsert a (y, par.2) else a)
      hpar_q hlist_q hinit_q hstep_q
      (growth := fun q => 8 * (encQ q).length + 8)
      (PolyBounded.of_forall_le 8 1 fun q => by rw [pow_one]; omega) ?_
    intro q a y hy
    by_cases hr : isResArc q.1.1.1.1.2 q.1.1.1.2 q.2.1 y = true
    · rw [ite_eq_left hr]
      change (encTree (if a.any (fun p => decide (p.1 =
        y)) then a else a ++ [(y, q.2.1)])).length ≤ _
      split_ifs
      · omega
      · have hy_len : (encSplitV y).length ≤ (encQ q).length := by
          have h1 := length_le_encList_of_mem encSplitV hy
          have h2 : (encList encSplitV q.1.1.1.1.1).length ≤ (encQ q).length := by
            dsimp only [encQ, encBfsX]; simp only [length_encPair]; omega
          exact h1.trans h2
        have hp_len : (encSplitV q.2.1).length ≤ (encQ q).length := by
          have h1 : (encPair encSplitV encSplitV q.2).length ≤ (encQ q).length :=
            (Nat.le_add_left _ _).trans_eq (length_encPair q).symm
          rw [length_encPair] at h1; omega
        dsimp only [encTree]
        rw [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
          length_frame, length_encPair]
        dsimp only; omega
    · rw [ite_eq_right hr]; omega
  have hx := id' (encIn := encBfsX)
  have hx2 : ComputableInPolyTime (fun x : _ => x.2) encBfsX encTree :=
    snd (encPair (encPair (encList encSplitV) (encList encSplitArc)) (encList encSplitArc)) encTree
  refine foldlWith_of_bounded_growth (encIn := encBfsX)
    (encA := encPair encSplitV encSplitV) (encB := encTree)
    (encL := encTree) (encP := encBfsX)
    (par := fun x => x)
    (list := fun x => x.2)
    (init := fun x => x.2)
    (step := fun x acc p =>
      x.1.1.1.foldl (fun a y =>
        if isResArc x.1.1.2 x.1.2 p.1 y then bfsInsert a (y, p.1) else a) acc)
    hx hx2 hx2 hinner
    (growth := fun x => 8 * ((encBfsX x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 8 2 fun _ => le_rfl) ?_
  intro x acc p hp
  set L := (encBfsX x).length
  have hx2_L : (encTree x.2).length ≤ L := by
    dsimp only [L, encBfsX]; rw [length_encPair]; omega
  have hp_len : (encSplitV p.1).length ≤ L := by
    have h1 := length_le_encList_of_mem (encPair encSplitV encSplitV) hp
    rw [length_encPair] at h1
    change _ ≤ (encTree x.2).length at h1
    omega
  have hnodes_L : (encList encSplitV x.1.1.1).length ≤ L := by
    dsimp only [L, encBfsX]; simp only [length_encPair]; omega
  have hfold : ∀ ns : List SplitV, (∀ y ∈ ns, y ∈ x.1.1.1) → ∀ a : List (SplitV × SplitV),
      (encTree (ns.foldl (fun b y =>
        if isResArc x.1.1.2 x.1.2 p.1 y then bfsInsert b (y, p.1) else b) a)).length ≤
        (encTree a).length + ns.length * (8 * L + 8) := by
    intro ns
    induction ns with
    | nil => intro _ a; simp
    | cons y ns ih =>
      intro hns a
      dsimp only [List.foldl_cons]
      have h1 : (encTree (if isResArc x.1.1.2 x.1.2 p.1 y then bfsInsert a (y, p.1)
          else a)).length ≤ (encTree a).length + (8 * L + 8) := by
        split_ifs
        · change (encTree (if a.any (fun q => decide (q.1 =
          y)) then a else a ++ [(y, p.1)])).length ≤ _
          split_ifs
          · omega
          · have hy_len := length_le_encList_of_mem encSplitV (hns y List.mem_cons_self)
            dsimp only [encTree]
            rw [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
              length_frame, length_encPair]
            dsimp only; omega
        · omega
      have h2 := ih (fun z hz => hns z (List.mem_cons_of_mem _ hz))
        (if isResArc x.1.1.2 x.1.2 p.1 y then bfsInsert a (y, p.1) else a)
      rw [List.length_cons, Nat.add_one_mul]
      omega
  have hnl : x.1.1.1.length ≤ L := (length_le_length_encList encSplitV x.1.1.1).trans hnodes_L
  have hmul : x.1.1.1.length * (8 * L + 8) ≤ 8 * (L + 1) ^ 2 := by
    calc x.1.1.1.length * (8 * L + 8) ≤ L * (8 * L + 8) := Nat.mul_le_mul_right _ hnl
      _ ≤ 8 * (L + 1) ^ 2 := by nlinarith
  exact (hfold x.1.1.1 (fun _ h => h) acc).trans (Nat.add_le_add_left hmul _)

private def encBfsIn :
    (((List SplitV × List SplitV) × List SplitArc) × List SplitArc) ↪ List Bool :=
  encPair (encPair (encPair (encList encSplitV) (encList encSplitV))
    (encList encSplitArc)) (encList encSplitArc)

private lemma bfsTree_enc_le
    (x : ((List SplitV × List SplitV) × List SplitArc) × List SplitArc) (i : ℕ) :
    (encTree ((bfsStep x.1.1.1 x.1.2 x.2)^[i] (bfsInit x.1.1.2))).length ≤
      16 * ((encBfsIn x).length + 1) ^ 2 := by
  set pool := x.1.1.2 ++ x.1.1.1
  have hinv : ∀ k, ∃ extra : List (SplitV × SplitV),
      (bfsStep x.1.1.1 x.1.2 x.2)^[k] (bfsInit x.1.1.2) = bfsInit x.1.1.2 ++ extra ∧
        (extra.map Prod.fst).Nodup ∧
        (∀ p ∈ extra, p.1 ∈ x.1.1.1 ∧ p.2 ∈ pool) := by
    intro k
    induction k with
    | zero => exact ⟨[], by simp, List.nodup_nil, fun _ h => nomatch h⟩
    | succ k ih =>
      obtain ⟨ex, hex, hnd, hsub⟩ := ih
      rw [Function.iterate_succ_apply', hex]
      have hall_pool : ∀ p ∈ bfsInit x.1.1.2 ++ ex, p.1 ∈ pool := by
        intro p hp
        rcases List.mem_append.mp hp with h0 | h1
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h0
          exact List.mem_append_left _ hs
        · exact List.mem_append_right _ (hsub p h1).1
      have hins : ∀ (e : List (SplitV × SplitV)) (y z : SplitV),
          (e.map Prod.fst).Nodup → (∀ p ∈ e, p.1 ∈ x.1.1.1 ∧ p.2 ∈ pool) →
          y ∈ x.1.1.1 → z ∈ pool →
          ∃ e', bfsInsert (bfsInit x.1.1.2 ++ e) (y, z) = bfsInit x.1.1.2 ++ e' ∧
            (e'.map Prod.fst).Nodup ∧ (∀ p ∈ e', p.1 ∈ x.1.1.1 ∧ p.2 ∈ pool) := by
        intro e y z hnde hsube hy hz
        change ∃ e', (if (bfsInit x.1.1.2 ++ e).any (fun q => decide (q.1 =
          y)) then bfsInit x.1.1.2 ++ e else (bfsInit x.1.1.2 ++ e) ++ [(y, z)]) = _ ∧ _
        by_cases hc : ((bfsInit x.1.1.2 ++ e).any fun q => decide (q.1 = y)) = true
        · rw [ite_eq_left hc]; exact ⟨e, rfl, hnde, hsube⟩
        · rw [ite_eq_right hc]
          have hnot : y ∉ e.map Prod.fst := by
            intro hm; obtain ⟨q, hq, hqy⟩ := List.mem_map.mp hm
            exact hc (List.any_eq_true.mpr ⟨q, List.mem_append_right _ hq, decide_eq_true hqy⟩)
          refine ⟨e ++ [(y, z)], by simp [List.append_assoc], ?_,
            fun p hp => (List.mem_append.mp hp).elim (hsube p)
              fun hs => by rw [List.mem_singleton.mp hs]; exact ⟨hy, hz⟩⟩
          rw [List.map_append, List.nodup_append]
          exact ⟨hnde, List.nodup_singleton _, fun a ha b hb heq => by
            have hay : a = y := by simpa [List.mem_singleton.mp hb] using heq
            exact hnot (hay ▸ ha)⟩
      have hfold_n : ∀ (z : SplitV), z ∈ pool → ∀ (ns : List SplitV), (∀ y ∈ ns, y ∈ x.1.1.1) →
          ∀ e, (e.map Prod.fst).Nodup → (∀ p ∈ e, p.1 ∈ x.1.1.1 ∧ p.2 ∈ pool) →
          ∃ e', ns.foldl (fun a y =>
            if isResArc x.1.2 x.2 z y then bfsInsert a (y, z) else a)
            (bfsInit x.1.1.2 ++ e) = bfsInit x.1.1.2 ++ e' ∧
            (e'.map Prod.fst).Nodup ∧ (∀ p ∈ e', p.1 ∈ x.1.1.1 ∧ p.2 ∈ pool) := by
        intro z hz ns
        induction ns with
        | nil => intro _ e h1 h2; exact ⟨e, rfl, h1, h2⟩
        | cons y ns ihn =>
          intro hns e h1 h2
          dsimp only [List.foldl_cons]
          by_cases hr : isResArc x.1.2 x.2 z y = true
          · rw [ite_eq_left hr]
            obtain ⟨e1, he1, hnd1, hs1⟩ := hins e y z h1 h2 (hns y List.mem_cons_self) hz
            rw [he1]
            exact ihn (fun w hw => hns w (List.mem_cons_of_mem _ hw)) e1 hnd1 hs1
          · rw [ite_eq_right hr]
            exact ihn (fun w hw => hns w (List.mem_cons_of_mem _ hw)) e h1 h2
      have hfold_t : ∀ ts : List (SplitV × SplitV), (∀ p ∈ ts, p.1 ∈ pool) →
          ∀ e, (e.map Prod.fst).Nodup → (∀ p ∈ e, p.1 ∈ x.1.1.1 ∧ p.2 ∈ pool) →
          ∃ e', ts.foldl (fun acc p => x.1.1.1.foldl (fun a y =>
            if isResArc x.1.2 x.2 p.1 y then bfsInsert a (y, p.1) else a) acc)
            (bfsInit x.1.1.2 ++ e) = bfsInit x.1.1.2 ++ e' ∧
            (e'.map Prod.fst).Nodup ∧ (∀ p ∈ e', p.1 ∈ x.1.1.1 ∧ p.2 ∈ pool) := by
        intro ts
        induction ts with
        | nil => intro _ e h1 h2; exact ⟨e, rfl, h1, h2⟩
        | cons p ts iht =>
          intro hts e h1 h2
          dsimp only [List.foldl_cons]
          obtain ⟨e1, he1, hnd1, hs1⟩ :=
            hfold_n p.1 (hts p List.mem_cons_self) x.1.1.1 (fun _ h => h) e h1 h2
          rw [he1]
          exact iht (fun q hq => hts q (List.mem_cons_of_mem _ hq)) e1 hnd1 hs1
      exact hfold_t (bfsInit x.1.1.2 ++ ex) hall_pool ex hnd hsub
  obtain ⟨ex, hex, hnd_ex, hsub_ex⟩ := hinv i
  rw [hex, encList_append, List.length_append]
  set L := (encBfsIn x).length
  have hpool_enc : (encList encSplitV pool).length ≤ L := by
    dsimp only [pool, L, encBfsIn]; rw [encList_append, List.length_append]
    simp only [length_encPair]; omega
  have hpool_len : pool.length ≤ L :=
    (length_le_length_encList encSplitV pool).trans hpool_enc
  have hex_le : (encTree ex).length ≤ pool.length * (8 * (encList encSplitV pool).length + 6) :=
    length_encList_pair_le_of_fst_nodup encSplitV hnd_ex fun p hp =>
      ⟨List.mem_append_right _ (hsub_ex p hp).1, (hsub_ex p hp).2⟩
  have hinit_le : (encTree (bfsInit x.1.1.2)).length ≤ 6 * L + 8 := by
    have hsrc_L : (encList encSplitV x.1.1.2).length ≤ L := by
      dsimp only [L, encBfsIn]; simp only [length_encPair]; omega
    have hrec : ∀ ss : List SplitV,
        (encTree (bfsInit ss)).length ≤ 6 * (encList encSplitV ss).length := by
      intro ss; induction ss with
      | nil => simp [bfsInit_nil]
      | cons s ss ih =>
        rw [bfsInit_cons]
        dsimp only [encTree] at ih ⊢
        rw [ encList_cons, List.length_append, length_frame,
          length_encPair (s, s), encList_cons, List.length_append, length_frame]
        dsimp only; omega
    exact (hrec x.1.1.2).trans (by omega)
  have hmul : pool.length * (8 * (encList encSplitV pool).length + 6) ≤ L * (8 * L + 6) :=
    Nat.mul_le_mul hpool_len (by omega)
  nlinarith

private lemma computableInPolyTime_bfsTree :
    ComputableInPolyTime
      (fun x : ((List SplitV × List SplitV) × List SplitArc) × List SplitArc =>
        bfsTree x.1.1.1 x.1.1.2 x.1.2 x.2)
      encBfsIn encTree := by
  let encBfsP := encPair (encPair (encList encSplitV) (encList encSplitArc)) (encList encSplitArc)
  have hx1 : ComputableInPolyTime (fun x : _ => x.1) encBfsIn
      (encPair (encPair (encList encSplitV) (encList encSplitV)) (encList encSplitArc)) :=
    fst _ _
  have hx2 : ComputableInPolyTime (fun x : _ => x.2) encBfsIn (encList encSplitArc) := snd _ _
  have hx11 := hx1.fst'
  have hpar := (hx11.fst'.prod hx1.snd').prod hx2
  have hcnt := ((length_list encSplitV).comp hx11.fst').of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime (fun x : _ => bfsInit x.1.1.2) encBfsIn encTree := by
    apply mapWithInput hx11.snd'
    have hs := snd encBfsIn encSplitV
    exact hs.prod hs
  exact iterateWith (encIn := encBfsIn) (encPar := encBfsP) (encState := encTree)
    (par := fun x => ((x.1.1.1, x.1.2), x.2))
    (count := fun x => x.1.1.1.length)
    (init := fun x => bfsInit x.1.1.2)
    (step := fun par tree => bfsStep par.1.1 par.1.2 par.2 tree)
    hpar hcnt hinit computableInPolyTime_bfsStep
    (bound := fun x => 16 * ((encBfsIn x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 16 2 fun _ => le_rfl)
    (fun x i _ => bfsTree_enc_le x i)

private def encTraceIn :
    ((List SplitV × List (SplitV × SplitV)) × SplitV) ↪ List Bool :=
  encPair (encPair (encList encSplitV) encTree) encSplitV

private def encTraceSt : (SplitV × List SplitArc) ↪ List Bool :=
  encPair encSplitV (encList encSplitArc)

private lemma traceStep_enc_le
    (x : (List SplitV × List (SplitV × SplitV)) × SplitV) (i : ℕ) (hi : i ≤ x.1.2.length) :
    (encTraceSt ((traceStep x.1.1 x.1.2)^[i] (x.2, []))).length ≤
      8 * ((encTraceIn x).length + 1) ^ 2 := by
  set L := (encTraceIn x).length
  have ht_L : (encTree x.1.2).length ≤ L := by
    dsimp only [L, encTraceIn]; rw [length_encPair, length_encPair]; omega
  have hcur_bd : ∀ k,
      let st := (traceStep x.1.1 x.1.2)^[k] (x.2, [])
      (encSplitV st.1).length ≤ L ∧
        (encList encSplitArc st.2).length ≤ k * (8 * L + 6) := by
    intro k
    induction k with
    | zero =>
      exact ⟨(Nat.le_add_left _ _).trans_eq (length_encPair x).symm, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (traceStep x.1.1 x.1.2)^[k] (x.2, [])
      by_cases hmem_s : memListBool x.1.1 st.1 = true
      · have hts : traceStep x.1.1 x.1.2 st = st := ite_eq_left hmem_s
        rw [hts]
        exact ⟨ih.1, ih.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ k))⟩
      · set pv : SplitV := match x.1.2.find? fun p => decide (p.1 = st.1) with
          | some p => p.2 | none => st.1
        have hts : traceStep x.1.1 x.1.2 st = (pv, (pv, st.1) :: st.2) := ite_eq_right hmem_s
        rw [hts]
        have hpar_L : (encSplitV pv).length ≤ L := by
          dsimp only [pv]
          cases hf : x.1.2.find? fun p => decide (p.1 = st.1) with
          | none => exact ih.1
          | some p =>
            dsimp only
            have hpm := length_le_encList_of_mem (encPair encSplitV encSplitV)
              (List.mem_of_find?_eq_some hf)
            rw [length_encPair] at hpm
            change _ ≤ (encTree x.1.2).length at hpm
            omega
        refine ⟨hpar_L, ?_⟩
        change (encList encSplitArc ((pv, st.1) :: st.2)).length ≤ _
        rw [encList_cons, List.length_append, length_frame, length_encPair (pv, st.1)]
        dsimp only
        have h1 := ih.1; have h2 := ih.2
        have hkm : (k + 1) * (8 * L + 6) = k * (8 * L + 6) + (8 * L + 6) := Nat.add_one_mul _ _
        omega
  obtain ⟨h1, h2⟩ := hcur_bd i
  have hiL : i ≤ L :=
    hi.trans ((length_le_length_encList (encPair encSplitV encSplitV) x.1.2).trans ht_L)
  have hm : i * (8 * L + 6) ≤ L * (8 * L + 6) := Nat.mul_le_mul_right _ hiL
  dsimp only [encTraceSt]; rw [length_encPair]
  nlinarith

private lemma computableInPolyTime_tracePath :
    ComputableInPolyTime
      (fun x : (List SplitV × List (SplitV × SplitV)) × SplitV =>
        tracePath x.1.1 x.1.2 x.2)
      encTraceIn (encList encSplitArc) := by
  let encQ := encPair (encPair (encList encSplitV) encTree) encTraceSt
  have hstep : ComputableInPolyTime
      (fun q : (List SplitV × List (SplitV × SplitV)) × (SplitV × List SplitArc) =>
        traceStep q.1.1 q.1.2 q.2) encQ encTraceSt := by
    have hm := computableInPolyTime_memListBool encSplitV computableInPolyTime_eqSplitV
    have hq1 := fst (encPair (encList encSplitV) encTree) encTraceSt
    have hq2 : ComputableInPolyTime (fun q : _ => q.2) encQ
        (encPair encSplitV (encList encSplitArc)) := snd _ _
    have hcond := hm.comp (hq1.fst'.prod hq2.fst')
    have hfind : ComputableInPolyTime
        (fun q : (List SplitV × List (SplitV × SplitV)) × (SplitV × List SplitArc) =>
          q.1.2.find? fun p => decide (p.1 = q.2.1))
        encQ (encOption (encPair encSplitV encSplitV)) := by
      apply findWithInput hq1.snd'
      have hr1 := fst encQ (encPair encSplitV encSplitV)
      have hr2 := snd encQ (encPair encSplitV encSplitV)
      exact computableInPolyTime_eqSplitV.comp (hr2.fst'.prod (hq2.fst'.comp hr1))
    have hpar : ComputableInPolyTime
        (fun q : (List SplitV × List (SplitV × SplitV)) × (SplitV × List SplitArc) =>
          match q.1.2.find? fun p => decide (p.1 = q.2.1) with
          | some p => p.2
          | none => q.2.1) encQ encSplitV := by
      have heq : (fun q : (List SplitV × List (SplitV × SplitV)) × (SplitV × List SplitArc) =>
          match q.1.2.find? fun p => decide (p.1 = q.2.1) with
          | some p => p.2
          | none => q.2.1) =
          fun q => (q.1.2.find? fun p => decide (p.1 = q.2.1)).elim q.2.1 Prod.snd := by
        funext q; cases q.1.2.find? _ <;> rfl
      rw [heq]
      have hr2 := snd encQ (encPair encSplitV encSplitV)
      exact optionElimWithInput hfind hq2.fst' hr2.snd'
    have helse : ComputableInPolyTime _ encQ encTraceSt :=
      hpar.prod ((hpar.prod hq2.fst').cons' hq2.snd')
    exact (hcond.of_enc_eq fun _ => rfl).ite hq2 helse
  have hx1 := fst (encPair (encList encSplitV) encTree) encSplitV
  have hx2 := snd (encPair (encList encSplitV) encTree) encSplitV
  have hinit : ComputableInPolyTime _ encTraceIn encTraceSt :=
    hx2.prod (const (encOut := encList encSplitArc) [])
  have hit := iterateWith (encIn := encTraceIn)
    (encPar := encPair (encList encSplitV) encTree) (encState := encTraceSt)
    (par := fun x => x.1)
    (count := fun x => x.1.2.length)
    (init := fun x => (x.2, ([] : List SplitArc)))
    (step := fun par st => traceStep par.1 par.2 st)
    hx1
    (((length_list (encPair encSplitV encSplitV)).comp hx1.snd').of_enc_eq fun _ => rfl)
    hinit hstep
    (bound := fun x => 8 * ((encTraceIn x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 8 2 fun _ => le_rfl)
    traceStep_enc_le
  exact ((snd encSplitV (encList encSplitArc)).comp hit).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_augmentFlow :
    ComputableInPolyTime
      (fun p : (List SplitArc × List SplitArc) × List SplitArc =>
        augmentFlow p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encSplitArc) (encList encSplitArc)) (encList encSplitArc))
      (encList encSplitArc) := by
  let encF := encPair (encPair (encList encSplitArc) (encList encSplitArc)) encSplitArc
  have hflip : ComputableInPolyTime
      (fun p : (List SplitArc × List SplitArc) × SplitArc =>
        flipFlowArc p.1.1 p.1.2 p.2) encF (encList encSplitArc) := by
    have hm := computableInPolyTime_memListBool encSplitArc computableInPolyTime_eqSplitArc
    have hp := id' (encIn := encF)
    have harcs := hp.fst'.fst'
    have hF := hp.fst'.snd'
    have he := hp.snd'
    have hrev := he.snd'.prod he.fst'
    have hcond1 := hm.comp (hF.prod hrev)
    have hcond2 := bool_and' (hm.comp (harcs.prod he)) (bool_not.comp (hm.comp (hF.prod he)))
    have hfilt : ComputableInPolyTime
        (fun p : (List SplitArc × List SplitArc) × SplitArc =>
          p.1.2.filter fun a => decide (a ≠ (p.2.2, p.2.1)))
        encF (encList encSplitArc) := by
      apply filterWithInput hF
      have hr := id' (encIn := encPair encF encSplitArc)
      have heq : (fun q : ((List SplitArc × List SplitArc) × SplitArc) × SplitArc =>
          decide (q.2 ≠ (q.1.2.2, q.1.2.1))) =
          fun q => !decide (q.2 = (q.1.2.2, q.1.2.1)) := by funext q; simp
      rw [heq]
      exact bool_not.comp
        (computableInPolyTime_eqSplitArc.comp (hr.snd'.prod (hrev.comp hr.fst')))
    exact (hcond1.of_enc_eq fun _ => rfl).ite hfilt
      ((hcond2.of_enc_eq fun _ => rfl).ite (he.cons' hF) hF)
  let encIn := encPair (encPair (encList encSplitArc) (encList encSplitArc)) (encList encSplitArc)
  have hx := id' (encIn := encIn)
  refine foldlWith_of_bounded_growth
    (par := fun p => p.1.1) (list := fun p => p.2) (init := fun p => p.1.2)
    (step := fun arcs F e => flipFlowArc arcs F e)
    hx.fst'.fst' hx.snd' hx.fst'.snd' hflip
    (growth := fun p => 2 * (encIn p).length + 2)
    (PolyBounded.of_forall_le 2 1 fun p => by rw [pow_one]; omega) ?_
  intro p F e he
  change (encList encSplitArc (if memListBool F (e.2, e.1) then F.filter (fun a => decide (a ≠
    (e.2, e.1))) else if memListBool p.1.1 e && !memListBool F e then e :: F else F)).length ≤ _
  split_ifs
  · exact (length_encList_sublist encSplitArc List.filter_sublist).trans (Nat.le_add_right _ _)
  · have hel := length_le_encList_of_mem encSplitArc he
    have hp2 : (encList encSplitArc p.2).length ≤ (encIn p).length := by
      dsimp only [encIn]; simp only [length_encPair]; omega
    simp only [encList_cons, List.length_append, length_frame]; omega
  · omega

private lemma computableInPolyTime_extractCut :
    ComputableInPolyTime
      (fun x : (List ℕ × List (SplitV × SplitV)) × List SplitArc =>
        extractCut x.1.1 x.1.2 x.2)
      (encPair (encPair (encList encNat) encTree) (encList encSplitArc)) (encList encNat) := by
  let encIn := encPair (encPair (encList encNat) encTree) (encList encSplitArc)
  have hx := id' (encIn := encIn)
  have hfilt : ComputableInPolyTime
      (fun x : (List ℕ × List (SplitV × SplitV)) × List SplitArc =>
        x.2.filter fun e =>
          (x.1.2.any fun p => decide (p.1 = e.1)) && !(x.1.2.any fun p => decide (p.1 = e.2)))
      encIn (encList encSplitArc) := by
    apply filterWithInput hx.snd'
    have hq := id' (encIn := encPair encIn encSplitArc)
    have ha1 : ComputableInPolyTime
        (fun q : ((List ℕ × List (SplitV × SplitV)) × List SplitArc) × SplitArc =>
          q.1.1.2.any fun p => decide (p.1 = q.2.1))
        (encPair encIn encSplitArc) encBool := by
      apply anyWithInput hq.fst'.fst'.snd'
      have hr := id' (encIn := encPair (encPair encIn encSplitArc) (encPair encSplitV encSplitV))
      exact computableInPolyTime_eqSplitV.comp (hr.snd'.fst'.prod hr.fst'.snd'.fst')
    have ha2 : ComputableInPolyTime
        (fun q : ((List ℕ × List (SplitV × SplitV)) × List SplitArc) × SplitArc =>
          q.1.1.2.any fun p => decide (p.1 = q.2.2))
        (encPair encIn encSplitArc) encBool := by
      apply anyWithInput hq.fst'.fst'.snd'
      have hr := id' (encIn := encPair (encPair encIn encSplitArc) (encPair encSplitV encSplitV))
      exact computableInPolyTime_eqSplitV.comp (hr.snd'.fst'.prod hr.fst'.snd'.snd')
    exact bool_and' ha1 (bool_not.comp ha2)
  have hmapped : ComputableInPolyTime
      (fun x : (List ℕ × List (SplitV × SplitV)) × List SplitArc =>
        (x.2.filter fun e =>
          (x.1.2.any fun p => decide (p.1 = e.1)) &&
            !(x.1.2.any fun p => decide (p.1 = e.2))).map (cutVertex x.1.1))
      encIn (encList encNat) := by
    apply mapWithInput hfilt
    have hm := computableInPolyTime_memListBool encNat (by fun_prop)
    have hq := id' (encIn := encPair encIn encSplitArc)
    have hI := hq.fst'.fst'.fst'
    have he21 := hq.snd'.snd'.fst'
    have he11 := hq.snd'.fst'.fst'
    exact (hm.comp (hI.prod he21)).ite he21 he11
  have hs := id' (encIn := encPair (encPair encBool (encList encNat)) encNat)
  refine foldlWith_of_bounded_growth
    (par := fun _ => false)
    (list := fun x => (x.2.filter fun e =>
      (x.1.2.any fun p => decide (p.1 = e.1)) &&
        !(x.1.2.any fun p => decide (p.1 = e.2))).map (cutVertex x.1.1))
    (init := fun _ => ([] : List ℕ))
    (step := fun _ acc v => insertNodupNat acc v)
    (const false) hmapped (const [])
    (computableInPolyTime_insertNodupNat.comp (hs.fst'.snd'.prod hs.snd'))
    (growth := fun x => 2 * (encIn x).length + 2)
    (PolyBounded.of_forall_le 2 1 fun x => by rw [pow_one]; omega) ?_
  intro x acc v hv
  rw [insertNodupNat_eq_ite]
  split_ifs
  · omega
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have hel := length_le_encList_of_mem encSplitArc (List.mem_filter.mp he).1
    have hx2 : (encList encSplitArc x.2).length ≤ (encIn x).length := by
      dsimp only [encIn]; simp only [length_encPair]; omega
    have hv_le : (encNat (cutVertex x.1.1 e)).length ≤ (encSplitArc e).length := by
      change (encNat (if memListBool x.1.1 e.2.1 then e.2.1 else e.1.1)).length ≤ _
      split_ifs <;> simp only [length_encPair] <;> omega
    simp only [encList_append, List.length_append, encList_cons, encList_nil, length_frame,
      List.length_nil]
    omega

private def encSepPar :
    ((((List SplitV × List SplitV) × List SplitV) × List SplitArc) × List ℕ) ↪ List Bool :=
  encPair (encPair (encPair (encPair (encList encSplitV) (encList encSplitV))
    (encList encSplitV)) (encList encSplitArc)) (encList encNat)

private def encSepSt : (List SplitArc × Option (List ℕ)) ↪ List Bool :=
  encPair (encList encSplitArc) (encOption (encList encNat))

private lemma computableInPolyTime_sepRound :
    ComputableInPolyTime
      (fun x : ((((List SplitV × List SplitV) × List SplitV) × List SplitArc) × List ℕ) ×
          (List SplitArc × Option (List ℕ)) =>
        sepRound x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      (encPair encSepPar encSepSt) encSepSt := by
  let encIn := encPair encSepPar encSepSt
  have hx1 : ComputableInPolyTime (fun x : _ => x.1) encIn
      (encPair (encPair (encPair (encPair (encList encSplitV) (encList encSplitV))
        (encList encSplitV)) (encList encSplitArc)) (encList encNat)) := fst encSepPar encSepSt
  have hx2 : ComputableInPolyTime (fun x : _ => x.2) encIn
      (encPair (encList encSplitArc) (encOption (encList encNat))) := snd encSepPar encSepSt
  have htree := computableInPolyTime_bfsTree.comp
    ((hx1.fst'.fst'.fst'.prod hx1.fst'.snd').prod hx2.fst')
  have hfind : ComputableInPolyTime
      (fun x : ((((List SplitV × List SplitV) × List SplitV) × List SplitArc) × List ℕ) ×
          (List SplitArc × Option (List ℕ)) =>
        (bfsTree x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.2 x.2.1).find?
          fun p => memListBool x.1.1.1.2 p.1)
      encIn (encOption (encPair encSplitV encSplitV)) := by
    apply findWithInput htree
    have hm := computableInPolyTime_memListBool encSplitV computableInPolyTime_eqSplitV
    have hr1 := fst encIn (encPair encSplitV encSplitV)
    have hr2 := snd encIn (encPair encSplitV encSplitV)
    exact hm.comp ((hx1.fst'.fst'.snd'.comp hr1).prod hr2.fst')
  have hnone_branch : ComputableInPolyTime
      (fun x : ((((List SplitV × List SplitV) × List SplitV) × List SplitArc) × List ℕ) ×
          (List SplitArc × Option (List ℕ)) =>
        let tree := bfsTree x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.2 x.2.1
        (tree.find? fun p => memListBool x.1.1.1.2 p.1).elim
          (x.2.1, some (extractCut x.1.2 tree x.2.1))
          (fun p => (augmentFlow x.1.1.2 x.2.1 (tracePath x.1.1.1.1.2 tree p.1), none)))
      encIn encSepSt := by
    have hcut : ComputableInPolyTime _ encIn encSepSt := hx2.fst'.prod
      ((optionSome _).comp (computableInPolyTime_extractCut.comp
        ((hx1.snd'.prod htree).prod hx2.fst')))
    have hr1 := fst encIn (encPair encSplitV encSplitV)
    have hr2 := snd encIn (encPair encSplitV encSplitV)
    have hpath := computableInPolyTime_tracePath.comp
      (((hx1.fst'.fst'.fst'.snd'.comp hr1).prod (htree.comp hr1)).prod hr2.fst')
    have haug : ComputableInPolyTime _ (encPair encIn (encPair encSplitV encSplitV)) encSepSt :=
      ((computableInPolyTime_augmentFlow.comp
        (((hx1.fst'.snd'.comp hr1).prod (hx2.fst'.comp hr1)).prod hpath)).of_enc_eq
        fun _ => rfl).prod (const (encOut := encOption (encList encNat)) none)
    exact optionElimWithInput hfind hcut haug
  have heq : (fun x : ((((List SplitV × List SplitV) × List SplitV) × List SplitArc) × List ℕ) ×
        (List SplitArc × Option (List ℕ)) =>
      sepRound x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2) =
      fun x => x.2.2.elim
        (let tree := bfsTree x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.2 x.2.1;
          (tree.find? fun p => memListBool x.1.1.1.2 p.1).elim
            (x.2.1, some (extractCut x.1.2 tree x.2.1))
            (fun p => (augmentFlow x.1.1.2 x.2.1 (tracePath x.1.1.1.1.2 tree p.1), none)))
        (fun S => (x.2.1, some S)) := by
    funext ⟨x1, F, opt⟩
    cases opt with
    | none => rw [sepRound_none]; dsimp only; cases (bfsTree _ _ _ _).find? _ <;> rfl
    | some S => rfl
  rw [heq]
  have hs1 := fst encIn (encList encNat)
  have hs2 := snd encIn (encList encNat)
  have hsome_br : ComputableInPolyTime _ (encPair encIn (encList encNat)) encSepSt :=
    (hx2.fst'.comp hs1).prod ((optionSome _).comp hs2)
  exact optionElimWithInput hx2.snd' hnone_branch hsome_br

private lemma sepRound_enc_le (x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ)) (i : ℕ) :
    let arcs := splitArcs x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2
    let A := (encList encSplitArc arcs).length
    let L := (encSepIn x).length
    (encSepSt ((sepRound (splitNodes x.1.1.2 x.1.2.1 x.1.2.2) (splitSrcs x.1.2.1)
      (splitSnks x.1.2.2) arcs (internalVerts x.1.1.2 x.1.2.1 x.1.2.2))^[i] ([], none))).length ≤
      2 * (A * (2 * A + 2)) + 2 + (L * (2 * L + 2) + 1) := by
  set arcs := splitArcs x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2
  set nodes := splitNodes x.1.1.2 x.1.2.1 x.1.2.2
  set srcs := splitSrcs x.1.2.1
  set snks := splitSnks x.1.2.2
  set I := internalVerts x.1.1.2 x.1.2.1 x.1.2.2
  have hst_inv : ∀ k,
      let st := (sepRound nodes srcs snks arcs I)^[k] ([], none)
      (st.1.Nodup ∧ ∀ e ∈ st.1, e ∈ arcs) ∧
        (∀ S, st.2 = some S → S.Nodup ∧ ∀ v ∈ S, v ∈ x.1.1.2) := by
    intro k
    induction k with
    | zero => exact ⟨⟨List.nodup_nil, fun _ h => nomatch h⟩, fun _ h => by cases h⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (sepRound nodes srcs snks arcs I)^[k] ([], none)
      have hst_eta : st = (st.1, st.2) := Prod.mk.eta.symm
      cases h2 : st.2 with
      | some S =>
        rw [hst_eta, h2, sepRound_some]
        exact ⟨ih.1, fun S' h => by injection h with h'; subst h'; exact ih.2 S h2⟩
      | none =>
        rw [hst_eta, h2, sepRound_none]
        set tree := bfsTree nodes srcs arcs st.1
        cases hf : tree.find? (fun p => memListBool snks p.1) with
        | some p =>
          dsimp only
          refine ⟨?_, fun _ h => by cases h⟩
          have haug_inv : ∀ (P F' : List SplitArc), F'.Nodup → (∀ e ∈ F', e ∈ arcs) →
              (P.foldl (flipFlowArc arcs) F').Nodup ∧
                ∀ e ∈ P.foldl (flipFlowArc arcs) F', e ∈ arcs := by
            intro P; induction P with
            | nil => intro F' h1 h2; exact ⟨h1, h2⟩
            | cons e P ihP =>
              intro F' h1 h2
              obtain ⟨h1', h2'⟩ := flipFlowArc_nodup_subset arcs F' e h1 h2
              exact ihP _ h1' h2'
          exact haug_inv (tracePath srcs tree p.1) st.1 ih.1.1 ih.1.2
        | none =>
          dsimp only
          refine ⟨ih.1, fun S' hs => ?_⟩
          injection hs with hs'; subst hs'
          obtain ⟨hndS, hmemS, _⟩ := insertNodupNat_foldl_spec
            ((st.1.filter fun e => (tree.any fun p => decide (p.1 = e.1)) &&
              !(tree.any fun p => decide (p.1 = e.2))).map (cutVertex I)) [] List.nodup_nil
          refine ⟨hndS, fun v hv => ?_⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((hmemS v).mp hv |>.resolve_left (nomatch ·))
          exact (mem_internalVerts.mp
            (cutVertex_mem_internalVerts (ih.1.2 e (List.mem_filter.mp he).1))).1
  obtain ⟨⟨hF_nd, hF_sub⟩, hS_ok⟩ := hst_inv i
  set st := (sepRound nodes srcs snks arcs I)^[i] ([], none)
  set A := (encList encSplitArc arcs).length
  set L := (encSepIn x).length
  have harcs_len : arcs.length ≤ A := length_le_length_encList encSplitArc arcs
  have hF_bd : (encList encSplitArc st.1).length ≤ A * (2 * A + 2) :=
    (length_encList_le_of_nodup_subset encSplitArc hF_nd hF_sub).trans
      (Nat.mul_le_mul_right _ harcs_len)
  have hU_L : (encList encNat x.1.1.2).length ≤ L := by
    dsimp only [L, encSepIn]; simp only [length_encPair]; omega
  have hU_len : x.1.1.2.length ≤ L :=
    (length_le_length_encList encNat x.1.1.2).trans hU_L
  have hS_bd : (encOption (encList encNat) st.2).length ≤ L * (2 * L + 2) + 1 := by
    cases h2 : st.2 with
    | none => simp
    | some S =>
      obtain ⟨hSnd, hSsub⟩ := hS_ok S h2
      have h1 := (length_encList_le_of_nodup_subset encNat hSnd hSsub).trans
        (Nat.mul_le_mul hU_len (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hU_L) 2))
      simp only [encOption_some, List.length_cons]
      omega
  change (encPair (encList encSplitArc) (encOption (encList encNat)) st).length ≤
    2 * (A * (2 * A + 2)) + 2 + (L * (2 * L + 2) + 1)
  rw [length_encPair]
  omega

/-- **`findSmallSeparator` is computable in polynomial time** on a deterministic multi-tape
Turing machine (taking `((G, U), (X₁, X₂))` in binary and the size budget `b` in unary). -/
@[fun_prop]
theorem computableInPolyTime_findSmallSeparator :
    ComputableInPolyTime
      (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
        findSmallSeparator x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2)
      encSepIn (encOption (encList encNat)) := by
  have hx := id' (encIn := encSepIn)
  have hI : ComputableInPolyTime
      (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
        internalVerts x.1.1.2 x.1.2.1 x.1.2.2) encSepIn (encList encNat) := by
    change ComputableInPolyTime (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
      x.1.1.2.filter fun v => !(x.1.2.1.any fun y => decide (y = v)) &&
        !(x.1.2.2.any fun y => decide (y = v))) encSepIn (encList encNat)
    fun_prop
  have hsrcs : ComputableInPolyTime
      (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) => splitSrcs x.1.2.1)
      encSepIn (encList encSplitV) := by
    change ComputableInPolyTime (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
      x.1.2.1.map fun u => (u, true)) encSepIn (encList encSplitV)
    fun_prop
  have hsnks : ComputableInPolyTime
      (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) => splitSnks x.1.2.2)
      encSepIn (encList encSplitV) := by
    change ComputableInPolyTime (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
      x.1.2.2.map fun v => (v, false)) encSepIn (encList encSplitV)
    fun_prop
  have hnodes : ComputableInPolyTime
      (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
        splitNodes x.1.1.2 x.1.2.1 x.1.2.2) encSepIn (encList encSplitV) := by
    refine hsrcs.listAppend' (hsnks.listAppend' ?_)
    have htwo : ComputableInPolyTime (fun v : ℕ => ([(v, false), (v, true)] : List SplitV))
        encNat (encList encSplitV) := by
      have hv := id' (encIn := encNat)
      have h0 : ComputableInPolyTime (fun v : ℕ => ((v, false) : SplitV)) encNat encSplitV :=
        hv.prod (const (encOut := encBool) false)
      have h1 : ComputableInPolyTime (fun v : ℕ => ((v, true) : SplitV)) encNat encSplitV :=
        hv.prod (const (encOut := encBool) true)
      exact h0.cons' (h1.cons' (const []))
    apply flatMapWithInput hI
    exact (htwo.comp (snd encSepIn encNat)).of_enc_eq fun _ => rfl
  have harcs : ComputableInPolyTime
      (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
        splitArcs x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2) encSepIn (encList encSplitArc) := by
    have hint : ComputableInPolyTime
        (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
          (internalVerts x.1.1.2 x.1.2.1 x.1.2.2).map fun v => ((v, false), (v, true)))
        encSepIn (encList encSplitArc) := by
      apply mapWithInput hI; fun_prop
    have hsrcA : ComputableInPolyTime
        (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
          x.1.2.1.flatMap fun u =>
            ((internalVerts x.1.1.2 x.1.2.1 x.1.2.2).filter fun v =>
              x.1.1.1.adjBool u v).map fun v => ((u, true), (v, false)))
        encSepIn (encList encSplitArc) := by
      apply flatMapWithInput hx.fst'.snd'.fst'
      have hr := id' (encIn := encPair encSepIn encNat)
      apply mapWithInput
      · apply filterWithInput (hI.comp hr.fst'); fun_prop
      · fun_prop
    have hintO : ComputableInPolyTime
        (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
          (internalVerts x.1.1.2 x.1.2.1 x.1.2.2).flatMap fun u =>
            (((internalVerts x.1.1.2 x.1.2.1 x.1.2.2 ++ x.1.2.2).filter fun v =>
              x.1.1.1.adjBool u v)).map fun v => ((u, true), (v, false)))
        encSepIn (encList encSplitArc) := by
      apply flatMapWithInput hI
      have hr := id' (encIn := encPair encSepIn encNat)
      apply mapWithInput
      · apply filterWithInput
          ((listAppend encNat).comp ((hI.comp hr.fst').prod hr.fst'.fst'.snd'.snd'))
        fun_prop
      · fun_prop
    exact hint.listAppend' (hsrcA.listAppend' hintO)
  have hdir : ComputableInPolyTime
      (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
        x.1.2.1.any fun u => x.1.2.2.any fun v => x.1.1.1.adjBool u v)
      encSepIn encBool := by fun_prop
  have hAb : PolyBounded (fun x => (encSepIn x).length)
      (fun x => (encList encSplitArc (splitArcs x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2)).length) :=
    harcs.polyBounded_length
  have hbound_poly : PolyBounded (fun x => (encSepIn x).length) (fun x =>
      let A := (encList encSplitArc (splitArcs x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2)).length
      let L := (encSepIn x).length
      2 * (A * (2 * A + 2)) + 2 + (L * (2 * L + 2) + 1)) := by
    dsimp only
    exact (((PolyBounded.const 2).mul
      (hAb.mul (((PolyBounded.const 2).mul hAb).add (.const 2)))).add (.const 2)).add
      ((PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 2))).add (.const 1))
  have hloop : ComputableInPolyTime
      (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
        ((sepRound (splitNodes x.1.1.2 x.1.2.1 x.1.2.2) (splitSrcs x.1.2.1)
          (splitSnks x.1.2.2) (splitArcs x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2)
          (internalVerts x.1.1.2 x.1.2.1 x.1.2.2))^[x.2 + 1] ([], none)).2)
      encSepIn (encOption (encList encNat)) := by
    have hpar5 : ComputableInPolyTime
        (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
          ((((splitNodes x.1.1.2 x.1.2.1 x.1.2.2, splitSrcs x.1.2.1), splitSnks x.1.2.2),
            splitArcs x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2),
            internalVerts x.1.1.2 x.1.2.1 x.1.2.2)) encSepIn encSepPar :=
      ((((hnodes.prod hsrcs).prod hsnks).prod harcs).prod hI)
    have hcnt5 : ComputableInPolyTime
        (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) => x.2 + 1)
        encSepIn encUnary := by fun_prop
    have hinit5 : ComputableInPolyTime
        (fun _ : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
          (([], none) : List SplitArc × Option (List ℕ))) encSepIn encSepSt :=
      const (encOut := encSepSt) ([], none)
    have hit5 : ComputableInPolyTime
        (fun x : (((Graph × List ℕ) × (List ℕ × List ℕ)) × ℕ) =>
          (sepRound (splitNodes x.1.1.2 x.1.2.1 x.1.2.2) (splitSrcs x.1.2.1)
            (splitSnks x.1.2.2) (splitArcs x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2)
            (internalVerts x.1.1.2 x.1.2.1 x.1.2.2))^[x.2 + 1] ([], none))
        encSepIn encSepSt := by
      refine iterateWith (encIn := encSepIn) (encPar := encSepPar) (encState := encSepSt)
        (par := fun x =>
          ((((splitNodes x.1.1.2 x.1.2.1 x.1.2.2, splitSrcs x.1.2.1), splitSnks x.1.2.2),
            splitArcs x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2),
            internalVerts x.1.1.2 x.1.2.1 x.1.2.2))
        (count := fun x => x.2 + 1)
        (init := fun _ => (([], none) : List SplitArc × Option (List ℕ)))
        (step := fun par st => sepRound par.1.1.1.1 par.1.1.1.2 par.1.1.2 par.1.2 par.2 st)
        hpar5 hcnt5 hinit5 computableInPolyTime_sepRound
        hbound_poly (fun x i _ => sepRound_enc_le x i)
    exact ((snd (encList encSplitArc) (encOption (encList encNat))).comp hit5).of_enc_eq
      fun _ => rfl
  exact hdir.ite (const none) hloop

end Papers.arxiv_1904_12503

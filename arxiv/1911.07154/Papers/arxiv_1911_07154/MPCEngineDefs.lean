module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_07154.MPCTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Phase Equations for the `MPC` `B`-ary Segmented-Tree Engine

This module defines the message alphabet, machine state, initial input encoding, and
`B`-ary segmented-tree protocol `mpcTreeRelaxProto`, together with its phase-specialized
send/receive equation lemmas and boundary-summary helpers used by `MPCEngine.lean`.

## Main definitions

* `MPCTreeWord`, `MPCTreeState`: `O(1)`-word message alphabet and local machine state.
* `mpcTreeInitInput`: initial leaf-partitioned machine input table.
* `mpcTreeRelaxProto`: the `B`-ary segmented-tree `MPCProtocol`.
* `leafSummaryOf`, `parentSummaryOf`, `resolveChildKey`, `subSummOpt`, `subFullOpt`: boundary
  aggregation helpers.

## Main results

* `mpcTreeRelaxProto_send_phase0`, `mpcTreeRelaxProto_send_up`, `mpcTreeRelaxProto_send_down`:
  phase-specialized send equations.
* `mpcTreeRelaxProto_recv_phase0`, `mpcTreeRelaxProto_recv_up`, `mpcTreeRelaxProto_recv_down`:
  phase-specialized receive equations.
* `mem_inboxOf_iff`, `inboxOf_eq_nil_of_no_sender`, `inboxOf_length_le_of_unique_sender`:
  general `MPCProtocol` inbox characterization helpers.
-/

public section

namespace Papers.arxiv_1911_07154

universe u v

/-! ### Key-Grouped Subtree and Global Aggregation Helpers -/

/-- Fold all `(k, v)` pairs in a list matching key `u` using `A.op`. -/
@[expose]
def foldKeyList {V : Type u} {α : Type v} [DecidableEq V] (A : MPCRelaxSpec V α)
    (L : List (V × α)) (u : V) : α :=
  A.fold ((L.filter fun p ↦ decide (p.1 = u)).map Prod.snd)

/-- Key-grouped aggregate of `cand : Fin N → α` within subtree `(ℓ, i)`. -/
@[expose]
def subtreeAgg {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    (B ℓ i : ℕ) (cand : Fin (mpcSortedItems G).length → α) (v : V) : α :=
  A.fold (((subtreePositions B (mpcSortedItems G).length ℓ i).filter
    fun p ↦ decide (((mpcSortedItems G).get p).1 = v)).map cand)

/-- Global key-grouped aggregate of `cand : Fin N → α` over all positions in `Fin N`. -/
@[expose]
def globalAgg {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    (cand : Fin (mpcSortedItems G).length → α) (v : V) : α :=
  A.fold (((List.finRange (mpcSortedItems G).length).filter
    fun p ↦ decide (((mpcSortedItems G).get p).1 = v)).map cand)

/-- `subtreeAgg` as `foldKeyList` over the subtree's `(key, cand)` pairs. -/
theorem subtreeAgg_eq_foldKeyList {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B ℓ i : ℕ)
    (cand : Fin (mpcSortedItems G).length → α) (v : V) :
    subtreeAgg G A B ℓ i cand v = foldKeyList A
      ((subtreePositions B (mpcSortedItems G).length ℓ i).map
        fun p ↦ (((mpcSortedItems G).get p).1, cand p)) v := by
  unfold subtreeAgg foldKeyList; rw [List.filter_map, List.map_map]; rfl

/-- `globalAgg` as `foldKeyList` over all `(key, cand)` pairs. -/
theorem globalAgg_eq_foldKeyList {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    (cand : Fin (mpcSortedItems G).length → α) (v : V) :
    globalAgg G A cand v = foldKeyList A
      ((List.finRange (mpcSortedItems G).length).map
        fun p ↦ (((mpcSortedItems G).get p).1, cand p)) v := by
  unfold globalAgg foldKeyList; rw [List.filter_map, List.map_map]; rfl

/-- Global key-grouped relaxation aggregation equals `A.step G val`. -/
theorem globalAgg_relax_eq_step {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (val : V → α) (u : V) :
    globalAgg G A (fun p ↦ let item := (mpcSortedItems G).get p
      if item.1 = item.2 then val item.1 else A.relax item.1 item.2 (val item.2)) u =
    A.step G val u :=
  (A.step_eq_fold_items G val u).symm

/-- Monotonicity containment lemma: if `v` is strictly between the leftmost and rightmost keys of
subtree `(ℓ, i)`, then `subtreeAgg` equals `globalAgg`. -/
theorem subtreeAgg_eq_globalAgg_of_strict {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    {B ℓ i : ℕ} (cand : Fin (mpcSortedItems G).length → α)
    {a b : Fin (mpcSortedItems G).length}
    (ha : (subtreePositions B (mpcSortedItems G).length ℓ i).head? = some a)
    (hb : (subtreePositions B (mpcSortedItems G).length ℓ i).getLast? = some b)
    {v : V} (hv_lo : ((mpcSortedItems G).get a).1 ≠ v)
    (hv_hi : ((mpcSortedItems G).get b).1 ≠ v)
    (hex : ∃ p ∈ subtreePositions B (mpcSortedItems G).length ℓ i,
      ((mpcSortedItems G).get p).1 = v) :
    subtreeAgg G A B ℓ i cand v = globalAgg G A cand v := by
  rcases hex with ⟨p₀, hp₀, hp₀v⟩
  have ha_le_p₀ := subtreePositions_head_le ha hp₀
  have hp₀_le_b := subtreePositions_le_last hb hp₀
  have hla : ((mpcSortedItems G).get a).1 < v :=
    lt_of_le_of_ne (hp₀v ▸ mpcSortedItems_fst_mono G ha_le_p₀) hv_lo
  have hrb : v < ((mpcSortedItems G).get b).1 :=
    lt_of_le_of_ne (hp₀v ▸ mpcSortedItems_fst_mono G hp₀_le_b) hv_hi.symm
  unfold subtreeAgg globalAgg
  refine A.fold_eq_of_mem_iff fun y ↦ ?_
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨_, hpv⟩, rfl⟩; exact ⟨p, hpv, rfl⟩
  · rintro ⟨p, hpv, rfl⟩
    have hap : a ≤ p := by
      by_contra hlt
      have hpa : p ≤ a := (lt_of_not_ge hlt).le
      have hmono := mpcSortedItems_fst_mono G hpa
      rw [hpv] at hmono
      exact absurd hmono (not_le.mpr hla)
    have hpb : p ≤ b := by
      by_contra hlt
      have hbp : b ≤ p := (lt_of_not_ge hlt).le
      have hmono := mpcSortedItems_fst_mono G hbp
      rw [hpv] at hmono
      exact absurd hmono (not_le.mpr hrb)
    exact ⟨p, ⟨(subtreePositions_mem_iff_bounds ha hb p).mpr ⟨hap, hpb⟩, hpv⟩, rfl⟩

/-- Parent-vs-children aggregation lemma: for any key `v` occurring as a boundary key of any child
of `(ℓ + 1, i)`, folding matching child boundary aggregates gives `subtreeAgg (ℓ + 1) i v`. -/
theorem foldKeyList_childBounds_eq_subtreeAgg {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    {B L ℓ i : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ (mpcSortedItems G).length)
    (hL : L = ((mpcSortedItems G).length + B - 1) / B)
    (cand : Fin (mpcSortedItems G).length → α)
    (bounds : List (ℕ × Bool × V × α))
    (hbounds_mem : ∀ (c : ℕ) (isL : Bool) (k : V) (a : α),
      (c, isL, k, a) ∈ bounds ↔
        ∃ (hc : c < mpcLevelSize B L ℓ), c / B = i ∧
          let pos := subtreePositions B (mpcSortedItems G).length ℓ c
          let hne : pos ≠ [] := subtreePositions_nonempty hB hN hL hc
          (isL = true ∧ k = ((mpcSortedItems G).get (pos.head hne)).1 ∧
            a = subtreeAgg G A B ℓ c cand k) ∨
          (isL = false ∧ k = ((mpcSortedItems G).get (pos.getLast hne)).1 ∧
            a = subtreeAgg G A B ℓ c cand k))
    {v : V} (hv_bd : ∃ (c : ℕ) (isL : Bool) (a : α), (c, isL, v, a) ∈ bounds) :
    foldKeyList A (bounds.map fun b ↦ (b.2.2.1, b.2.2.2)) v =
      subtreeAgg G A B (ℓ + 1) i cand v := by
  classical
  rcases hv_bd with ⟨c₀, isL₀, a₀, hc₀_mem⟩
  rcases (hbounds_mem c₀ isL₀ v a₀).mp hc₀_mem with ⟨hc₀, hc₀_div, hcase₀⟩
  let pos₀ := subtreePositions B (mpcSortedItems G).length ℓ c₀
  have hne₀ : pos₀ ≠ [] := subtreePositions_nonempty hB hN hL hc₀
  have hv_between_c₀ : ((mpcSortedItems G).get (pos₀.head hne₀)).1 ≤ v ∧
      v ≤ ((mpcSortedItems G).get (pos₀.getLast hne₀)).1 := by
    have hhl : pos₀.head hne₀ ≤ pos₀.getLast hne₀ :=
      subtreePositions_le_last (List.getLast?_eq_some_getLast hne₀) (List.head_mem hne₀)
    have hmono := mpcSortedItems_fst_mono G hhl
    rcases hcase₀ with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact ⟨le_rfl, hmono⟩
    · exact ⟨hmono, le_rfl⟩
  have hchild_bd : ∀ (c : ℕ) (hc : c < mpcLevelSize B L ℓ), c / B = i →
      ∀ p ∈ subtreePositions B (mpcSortedItems G).length ℓ c,
        ((mpcSortedItems G).get p).1 = v →
        let pos := subtreePositions B (mpcSortedItems G).length ℓ c
        let hne : pos ≠ [] := subtreePositions_nonempty hB hN hL hc
        ((mpcSortedItems G).get (pos.head hne)).1 = v ∨
          ((mpcSortedItems G).get (pos.getLast hne)).1 = v := by
    intro c hc hc_div p hp hpv
    let pos := subtreePositions B (mpcSortedItems G).length ℓ c
    have hne : pos ≠ [] := subtreePositions_nonempty hB hN hL hc
    rcases lt_trichotomy c c₀ with hlt | rfl | hgt
    · right
      have hlast_le : pos.getLast hne ≤ pos₀.head hne₀ := by
        have h1 : (pos.getLast hne).val / B ^ (ℓ + 1) = c :=
          (mem_subtreePositions_iff _ _ _ _ _).mp (List.getLast_mem hne)
        have h2 : (pos₀.head hne₀).val / B ^ (ℓ + 1) = c₀ :=
          (mem_subtreePositions_iff _ _ _ _ _).mp (List.head_mem hne₀)
        by_contra hnot
        have hgt' : pos₀.head hne₀ ≤ pos.getLast hne := (lt_of_not_ge hnot).le
        have := Nat.div_le_div_right (c := B ^ (ℓ + 1)) hgt'
        rw [h1, h2] at this
        omega
      have hle1 : v ≤ ((mpcSortedItems G).get (pos.getLast hne)).1 :=
        hpv ▸ mpcSortedItems_fst_mono G (subtreePositions_le_last
          (List.getLast?_eq_some_getLast hne) hp)
      have hle2 : ((mpcSortedItems G).get (pos.getLast hne)).1 ≤ v :=
        (mpcSortedItems_fst_mono G hlast_le).trans hv_between_c₀.1
      exact le_antisymm hle2 hle1
    · rcases hcase₀ with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · left
      have hle_head : pos₀.getLast hne₀ ≤ pos.head hne := by
        have h1 : (pos₀.getLast hne₀).val / B ^ (ℓ + 1) = c₀ :=
          (mem_subtreePositions_iff _ _ _ _ _).mp (List.getLast_mem hne₀)
        have h2 : (pos.head hne).val / B ^ (ℓ + 1) = c :=
          (mem_subtreePositions_iff _ _ _ _ _).mp (List.head_mem hne)
        by_contra hnot
        have hgt' : pos.head hne ≤ pos₀.getLast hne₀ := (lt_of_not_ge hnot).le
        have := Nat.div_le_div_right (c := B ^ (ℓ + 1)) hgt'
        rw [h1, h2] at this
        omega
      have hle1 : ((mpcSortedItems G).get (pos.head hne)).1 ≤ v :=
        hpv ▸ mpcSortedItems_fst_mono G (subtreePositions_head_le
          (List.head?_eq_some_head hne) hp)
      have hle2 : v ≤ ((mpcSortedItems G).get (pos.head hne)).1 :=
        hv_between_c₀.2.trans (mpcSortedItems_fst_mono G hle_head)
      exact le_antisymm hle1 hle2
  let childList : List ℕ :=
    (List.range (mpcLevelSize B L ℓ)).filter fun c ↦
      decide (c / B = i) &&
      decide (∃ (isL : Bool) (a : α), (c, isL, v, a) ∈ bounds)
  have hLhs_eq : foldKeyList A (bounds.map fun b ↦ (b.2.2.1, b.2.2.2)) v =
      A.fold (childList.map fun c ↦ subtreeAgg G A B ℓ c cand v) := by
    unfold foldKeyList
    refine A.fold_eq_of_mem_iff fun y ↦ ?_
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists]
    constructor
    · rintro ⟨k, a, ⟨⟨c, isL, k', a', hmem, hEq⟩, hkv⟩, rfl⟩
      have hk : k' = v := (congrArg Prod.fst hEq).trans hkv
      have ha : a' = a := congrArg Prod.snd hEq
      rcases hk.symm with rfl
      rcases ha.symm with rfl
      rcases (hbounds_mem c isL v a).mp hmem with ⟨hc, hc_div, hcas⟩
      refine ⟨c, ?_, ?_⟩
      · simp only [childList, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hc, hc_div, isL, a, hmem⟩
      · rcases hcas with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    · rintro ⟨c, hc_mem, rfl⟩
      simp only [childList, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hc_mem
      rcases hc_mem with ⟨_, _, isL, a, hmem⟩
      rcases (hbounds_mem c isL v a).mp hmem with ⟨_, _, hcas⟩
      have ha_eq : a = subtreeAgg G A B ℓ c cand v := by
        rcases hcas with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
      exact ⟨v, a, ⟨⟨c, isL, v, a, hmem, rfl⟩, rfl⟩, ha_eq⟩
  have hfold_flat : ∀ (L : List ℕ),
      A.fold (L.map fun c ↦ subtreeAgg G A B ℓ c cand v) =
      A.fold (L.flatMap fun c ↦
        ((subtreePositions B (mpcSortedItems G).length ℓ c).filter
          fun p ↦ decide (((mpcSortedItems G).get p).1 = v)).map cand) := by
    intro L
    induction L with
    | nil => simp
    | cons c cs ih =>
      rw [List.map_cons, List.flatMap_cons, A.fold_cons, A.fold_append, ih]
      rfl
  rw [hLhs_eq, hfold_flat]
  unfold subtreeAgg
  refine A.fold_eq_of_mem_iff fun y ↦ ?_
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc_mem, p, ⟨hp_sub, hpv⟩, rfl⟩
    simp only [childList, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hc_mem
    have hp_div : p.val / B ^ (ℓ + 1) = c := (mem_subtreePositions_iff _ _ _ _ _).mp hp_sub
    refine ⟨p, ⟨?_, hpv⟩, rfl⟩
    rw [mem_subtreePositions_iff, pow_succ, ← Nat.div_div_eq_div_mul, hp_div, hc_mem.2.1]
  · rintro ⟨p, ⟨hp_sub, hpv⟩, rfl⟩
    have hp_div : p.val / B ^ (ℓ + 2) = i := (mem_subtreePositions_iff _ _ _ _ _).mp hp_sub
    let c := p.val / B ^ (ℓ + 1)
    have hc_div : c / B = i := by
      dsimp only [c]; rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hp_div
    have hL1 : 1 ≤ L := by subst hL; exact Nat.div_pos (by omega) (by omega)
    have hc_lt : c < mpcLevelSize B L ℓ := by
      rw [lt_mpcLevelSize_iff (by omega) hL1]
      have hq : p.val / B < L := by
        have := div_lt_leafCount hB p
        rw [mpcLevelSize_zero] at this
        exact hL.symm ▸ this
      have hsplit : c = (p.val / B) / B ^ ℓ := by
        dsimp only [c]; rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hsplit]
      exact (Nat.div_mul_le_self (p.val / B) (B ^ ℓ)).trans_lt hq
    have hp_c : p ∈ subtreePositions B (mpcSortedItems G).length ℓ c :=
      (mem_subtreePositions_iff _ _ _ _ _).mpr rfl
    have hbd := hchild_bd c hc_lt hc_div p hp_c hpv
    have hex_b : ∃ (isL : Bool) (a : α), (c, isL, v, a) ∈ bounds := by
      rcases hbd with hL_eq | hR_eq
      · refine ⟨true, subtreeAgg G A B ℓ c cand v, (hbounds_mem c true v _).mpr
          ⟨hc_lt, hc_div, Or.inl ⟨rfl, hL_eq.symm, rfl⟩⟩⟩
      · refine ⟨false, subtreeAgg G A B ℓ c cand v, (hbounds_mem c false v _).mpr
          ⟨hc_lt, hc_div, Or.inr ⟨rfl, hR_eq.symm, rfl⟩⟩⟩
    refine ⟨c, ?_, p, ⟨hp_c, hpv⟩, rfl⟩
    simp only [childList, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc_lt, hc_div, hex_b⟩

/-! ### Protocol Word Alphabet, Local State, and Helper Operations -/

/-- Communication word alphabet of `mpcTreeRelaxProto` (`O(1)` words = `O(log n)` bits each). -/
inductive MPCTreeWord (V : Type u) (α : Type v) (N : ℕ) where
  /-- Initial leaf item `(position, initial value)`. -/
  | initItem (pos : Fin N) (val : α)
  /-- Round-0 edge exchange message `(target partner position, sender vertex value)`. -/
  | edgeVal (pos : Fin N) (val : α)
  /-- Bottom-up left-boundary summary `(child idx, left key, left aggregate)`. -/
  | upLeft (childIdx : ℕ) (key : V) (agg : α)
  /-- Bottom-up right-boundary summary `(child idx, right key, right aggregate)`. -/
  | upRight (childIdx : ℕ) (key : V) (agg : α)
  /-- Top-down global value for child's left boundary key. -/
  | downLeft (val : α)
  /-- Top-down global value for child's right boundary key. -/
  | downRight (val : α)

/-- Local state of a machine in `mpcTreeRelaxProto`. -/
structure MPCTreeState (V : Type u) (α : Type v) (N : ℕ) where
  /-- Leaf-only: list of `(pos, current vertex val, current relaxed candidate)`. -/
  items : List (Fin N × α × α)
  /-- Internal-only: cached `(childIdx, isLeft, key, agg)` summaries from bottom-up pass. -/
  childBounds : List (ℕ × Bool × V × α)
  /-- Current boundary summary `(leftKey, leftAgg, rightKey, rightAgg)` (when non-empty). -/
  ownBounds : Option (V × α × V × α)
  /-- Completed global boundary values `(leftFull, rightFull)` from top-down pass. -/
  fullBounds : Option (α × α)

/-- Local boundary summary computed by a leaf machine from its relaxed items. -/
def leafSummaryOf {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    (items : List (Fin (mpcSortedItems G).length × α × α)) : Option (V × α × V × α) :=
  match items.head?, items.getLast? with
  | some first, some last =>
    let lk := ((mpcSortedItems G).get first.1).1
    let rk := ((mpcSortedItems G).get last.1).1
    let kvs := items.map fun e ↦ (((mpcSortedItems G).get e.1).1, e.2.2)
    some (lk, foldKeyList A kvs lk, rk, foldKeyList A kvs rk)
  | _, _ => none

/-- Boundary summary computed by an internal tree machine from its cached child summaries. -/
def parentSummaryOf {V : Type u} {α : Type v} [DecidableEq V] (A : MPCRelaxSpec V α)
    (cMin cMax : ℕ) (bounds : List (ℕ × Bool × V × α)) : Option (V × α × V × α) :=
  match bounds.find? (fun b ↦ decide (b.1 = cMin) && b.2.1),
        bounds.find? (fun b ↦ decide (b.1 = cMax) && !b.2.1) with
  | some lmin, some rmax =>
    let lk := lmin.2.2.1
    let rk := rmax.2.2.1
    let kvs := bounds.map fun b ↦ (b.2.2.1, b.2.2.2)
    some (lk, foldKeyList A kvs lk, rk, foldKeyList A kvs rk)
  | _, _ => none

/-- Top-down global-value resolution for a child boundary key at an internal tree machine. -/
def resolveChildKey {V : Type u} {α : Type v} [DecidableEq V] (A : MPCRelaxSpec V α)
    (lk rk : V) (lFull rFull : α) (bounds : List (ℕ × Bool × V × α)) (v : V) : α :=
  if v = lk then lFull
  else if v = rk then rFull
  else foldKeyList A (bounds.map fun b ↦ (b.2.2.1, b.2.2.2)) v

/-- Extract the partner vertex value for position `pos` from a round-0 inbox (falling back to
`defaultVal`). -/
def recvEdgeVal {V : Type u} {α : Type v} {M N : ℕ}
    (inbox : List (Fin M × MPCTreeWord V α N)) (pos : Fin N) (defaultVal : α) : α :=
  match inbox.find? fun msg ↦ match msg.2 with
    | MPCTreeWord.edgeVal q _ => decide (q = pos)
    | _ => false with
  | some (_, MPCTreeWord.edgeVal _ v) => v
  | _ => defaultVal

/-- Extract the `downLeft` global boundary value from a top-down inbox (falling back to `bot`). -/
def findDownLeft {V : Type u} {α : Type v} {M N : ℕ}
    (inbox : List (Fin M × MPCTreeWord V α N)) (bot : α) : α :=
  match inbox.find? fun msg ↦ match msg.2 with
    | MPCTreeWord.downLeft _ => true
    | _ => false with
  | some (_, MPCTreeWord.downLeft v) => v
  | _ => bot

/-- Extract the `downRight` global boundary value from a top-down inbox (falling back to `bot`). -/
def findDownRight {V : Type u} {α : Type v} {M N : ℕ}
    (inbox : List (Fin M × MPCTreeWord V α N)) (bot : α) : α :=
  match inbox.find? fun msg ↦ match msg.2 with
    | MPCTreeWord.downRight _ => true
    | _ => false with
  | some (_, MPCTreeWord.downRight v) => v
  | _ => bot

/-- Uniqueness evaluation lemma for `recvEdgeVal`. -/
theorem recvEdgeVal_eq_of_unique {V : Type u} {α : Type v} {M N : ℕ}
    (inbox : List (Fin M × MPCTreeWord V α N)) (pos : Fin N) (defaultVal target : α)
    (hex : ∃ src, (src, MPCTreeWord.edgeVal pos target) ∈ inbox)
    (huniq : ∀ src v, (src, MPCTreeWord.edgeVal pos v) ∈ inbox → v = target) :
    recvEdgeVal inbox pos defaultVal = target := by
  unfold recvEdgeVal
  rcases hex with ⟨s0, hs0⟩
  have hfind := find?_unique_val inbox
    (fun msg ↦ match msg.2 with | MPCTreeWord.edgeVal q _ => decide (q = pos) | _ => false)
    (fun msg ↦ match msg.2 with | MPCTreeWord.edgeVal _ v => v | _ => defaultVal)
    target ⟨(s0, MPCTreeWord.edgeVal pos target), hs0, by simp⟩
    (fun msg hmem hp ↦ by
      cases hw : msg.2 with
      | edgeVal q v =>
        rw [hw] at hp; have hqp : q = pos := decide_eq_true_eq.mp hp
        subst hqp; exact huniq msg.1 v (hw ▸ hmem)
      | initItem _ _ => rw [hw] at hp; cases hp
      | upLeft _ _ _ => rw [hw] at hp; cases hp
      | upRight _ _ _ => rw [hw] at hp; cases hp
      | downLeft _ => rw [hw] at hp; cases hp
      | downRight _ => rw [hw] at hp; cases hp)
  rcases hfind with ⟨⟨src, w⟩, hfind_eq, hval_eq⟩
  rw [hfind_eq]
  cases hw : w with
  | edgeVal q v => simpa [hw] using hval_eq
  | initItem _ _ => have := List.find?_some hfind_eq; simp [hw] at this
  | upLeft _ _ _ => have := List.find?_some hfind_eq; simp [hw] at this
  | upRight _ _ _ => have := List.find?_some hfind_eq; simp [hw] at this
  | downLeft _ => have := List.find?_some hfind_eq; simp [hw] at this
  | downRight _ => have := List.find?_some hfind_eq; simp [hw] at this

/-- Uniqueness evaluation lemma for `findDownLeft`. -/
theorem findDownLeft_eq_of_unique {V : Type u} {α : Type v} {M N : ℕ}
    (inbox : List (Fin M × MPCTreeWord V α N)) (bot target : α)
    (hex : ∃ src, (src, MPCTreeWord.downLeft target) ∈ inbox)
    (huniq : ∀ src v, (src, MPCTreeWord.downLeft v) ∈ inbox → v = target) :
    findDownLeft inbox bot = target := by
  unfold findDownLeft
  rcases hex with ⟨s0, hs0⟩
  have hfind := find?_unique_val inbox
    (fun msg ↦ match msg.2 with | MPCTreeWord.downLeft _ => true | _ => false)
    (fun msg ↦ match msg.2 with | MPCTreeWord.downLeft v => v | _ => bot)
    target ⟨(s0, MPCTreeWord.downLeft target), hs0, rfl⟩
    (fun msg hmem hp ↦ by
      cases hw : msg.2 with
      | downLeft v => exact huniq msg.1 v (hw ▸ hmem)
      | initItem _ _ => rw [hw] at hp; cases hp
      | edgeVal _ _ => rw [hw] at hp; cases hp
      | upLeft _ _ _ => rw [hw] at hp; cases hp
      | upRight _ _ _ => rw [hw] at hp; cases hp
      | downRight _ => rw [hw] at hp; cases hp)
  rcases hfind with ⟨⟨src, w⟩, hfind_eq, hval_eq⟩
  rw [hfind_eq]
  cases hw : w with
  | downLeft v => simpa [hw] using hval_eq
  | initItem _ _ => have := List.find?_some hfind_eq; simp [hw] at this
  | edgeVal _ _ => have := List.find?_some hfind_eq; simp [hw] at this
  | upLeft _ _ _ => have := List.find?_some hfind_eq; simp [hw] at this
  | upRight _ _ _ => have := List.find?_some hfind_eq; simp [hw] at this
  | downRight _ => have := List.find?_some hfind_eq; simp [hw] at this

/-- Uniqueness evaluation lemma for `findDownRight`. -/
theorem findDownRight_eq_of_unique {V : Type u} {α : Type v} {M N : ℕ}
    (inbox : List (Fin M × MPCTreeWord V α N)) (bot target : α)
    (hex : ∃ src, (src, MPCTreeWord.downRight target) ∈ inbox)
    (huniq : ∀ src v, (src, MPCTreeWord.downRight v) ∈ inbox → v = target) :
    findDownRight inbox bot = target := by
  unfold findDownRight
  rcases hex with ⟨s0, hs0⟩
  have hfind := find?_unique_val inbox
    (fun msg ↦ match msg.2 with | MPCTreeWord.downRight _ => true | _ => false)
    (fun msg ↦ match msg.2 with | MPCTreeWord.downRight v => v | _ => bot)
    target ⟨(s0, MPCTreeWord.downRight target), hs0, rfl⟩
    (fun msg hmem hp ↦ by
      cases hw : msg.2 with
      | downRight v => exact huniq msg.1 v (hw ▸ hmem)
      | initItem _ _ => rw [hw] at hp; cases hp
      | edgeVal _ _ => rw [hw] at hp; cases hp
      | upLeft _ _ _ => rw [hw] at hp; cases hp
      | upRight _ _ _ => rw [hw] at hp; cases hp
      | downLeft _ => rw [hw] at hp; cases hp)
  rcases hfind with ⟨⟨src, w⟩, hfind_eq, hval_eq⟩
  rw [hfind_eq]
  cases hw : w with
  | downRight v => simpa [hw] using hval_eq
  | initItem _ _ => have := List.find?_some hfind_eq; simp [hw] at this
  | edgeVal _ _ => have := List.find?_some hfind_eq; simp [hw] at this
  | upLeft _ _ _ => have := List.find?_some hfind_eq; simp [hw] at this
  | upRight _ _ _ => have := List.find?_some hfind_eq; simp [hw] at this
  | downLeft _ => have := List.find?_some hfind_eq; simp [hw] at this

/-- Initial word list fed to machine `m` of `mpcTreeRelaxProto` for initial vertex values
`initVal : V → α`. Leaf `(0, j)` receives its `≤ B` items; internal nodes receive `[]`. -/
noncomputable def mpcTreeInitInput {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) (initVal : V → α) :
    let N := (mpcSortedItems G).length
    let L := (N + B - 1) / B
    Fin (mpcTreeMachines B L) → List (MPCTreeWord V α N) := fun m ↦
  let N := (mpcSortedItems G).length
  let L := (N + B - 1) / B
  let dec := mpcDecodeNode B L m
  if dec.1.val = 0 then
    (mpcLeafPositions B N dec.2.val).map fun p ↦
      MPCTreeWord.initItem p (initVal ((mpcSortedItems G).get p).1)
  else []

/-- Equation lemma for `mpcTreeInitInput`. -/
theorem mpcTreeInitInput_eq {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) (initVal : V → α)
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B))) :
    let N := (mpcSortedItems G).length
    let L := (N + B - 1) / B
    mpcTreeInitInput G B initVal m =
      if (mpcDecodeNode B L m).1.val = 0 then
        (mpcLeafPositions B N (mpcDecodeNode B L m).2.val).map fun p ↦
          MPCTreeWord.initItem p (initVal ((mpcSortedItems G).get p).1)
      else [] := by rfl

private def mpcTreeStateSize {V : Type u} {α : Type v} {N : ℕ} (st : MPCTreeState V α N) : ℕ :=
  st.items.length + st.childBounds.length + 4

private noncomputable def mpcTreeInit {V : Type u} {α : Type v} {N M : ℕ}
    (_ : Fin M) (inp : List (MPCTreeWord V α N)) : MPCTreeState V α N :=
  let items := inp.filterMap fun w ↦ match w with
    | MPCTreeWord.initItem p v => some (p, v, v)
    | _ => none
  { items := items, childBounds := [], ownBounds := none, fullBounds := none }

private noncomputable def mpcTreeSendUp {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) (hB : 2 ≤ B)
    (hn : 1 ≤ Fintype.card V)
    (k : ℕ) (hk : k + 1 ≤ mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B))
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length) :
    List (Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)) ×
      MPCTreeWord V α (mpcSortedItems G).length) :=
  let N := (mpcSortedItems G).length
  let L := (N + B - 1) / B
  have hL : 1 ≤ L := Nat.div_pos (by have := length_mpcSortedItems G; omega) (by omega)
  let dec := mpcDecodeNode B L m
  if hdec : dec.1.val = k then
    match st.ownBounds with
    | some (lk, la, rk, ra) =>
      let parId := mpcNodeId B L ⟨k + 1, by dsimp only [L, N]; omega⟩
        ⟨dec.2.val / B, div_lt_mpcLevelSize_succ hB hL (hdec ▸ dec.2.isLt)⟩
      [(parId, MPCTreeWord.upLeft dec.2.val lk la),
       (parId, MPCTreeWord.upRight dec.2.val rk ra)]
    | none => []
  else []

private lemma mpcTreeSendUp_congr {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) (hB : 2 ≤ B) (hn : 1 ≤ Fintype.card V)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (h₁ : k₁ + 1 ≤ mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B))
    (h₂ : k₂ + 1 ≤ mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B))
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length) :
    mpcTreeSendUp G B hB hn k₁ h₁ m st = mpcTreeSendUp G B hB hn k₂ h₂ m st := by
  subst hk; rfl

private noncomputable def mpcTreeSendDown {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ)
    (ℓ : ℕ) (hℓd : ℓ < mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1)
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length) :
    List (Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)) ×
      MPCTreeWord V α (mpcSortedItems G).length) :=
  let L := ((mpcSortedItems G).length + B - 1) / B
  let dec := mpcDecodeNode B L m
  if _ : dec.1.val = ℓ + 1 then
    match st.ownBounds, st.fullBounds with
    | some (lk, _, rk, _), some (lFull, rFull) =>
      let leftMsgs := (st.childBounds.filter fun b ↦ b.2.1).filterMap fun b ↦
        if hc : b.1 < mpcLevelSize B L ℓ then
          some (mpcNodeId B L ⟨ℓ, hℓd⟩ ⟨b.1, hc⟩,
            MPCTreeWord.downLeft (resolveChildKey A lk rk lFull rFull st.childBounds b.2.2.1))
        else none
      let rightMsgs := (st.childBounds.filter fun b ↦ !b.2.1).filterMap fun b ↦
        if hc : b.1 < mpcLevelSize B L ℓ then
          some (mpcNodeId B L ⟨ℓ, hℓd⟩ ⟨b.1, hc⟩,
            MPCTreeWord.downRight (resolveChildKey A lk rk lFull rFull st.childBounds b.2.2.1))
        else none
      leftMsgs ++ rightMsgs
    | _, _ => []
  else []

private lemma mpcTreeSendDown_congr {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ)
    {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ = ℓ₂)
    (h₁ : ℓ₁ < mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1)
    (h₂ : ℓ₂ < mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1)
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length) :
    mpcTreeSendDown G A B ℓ₁ h₁ m st = mpcTreeSendDown G A B ℓ₂ h₂ m st := by
  subst hℓ; rfl

private noncomputable def mpcTreeSend {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ) (hB : 2 ≤ B)
    (hn : 1 ≤ Fintype.card V) (r : ℕ)
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length) :
    List (Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)) ×
      MPCTreeWord V α (mpcSortedItems G).length) :=
  let L := ((mpcSortedItems G).length + B - 1) / B
  let d := mpcTreeHeight B L
  let phase := r % (2 * d + 1)
  if h0 : phase = 0 then
    if (mpcDecodeNode B L m).1.val = 0 then
      st.items.map fun e ↦
        let q := mpcPartner G e.1
        (mpcNodeId B L ⟨0, Nat.zero_lt_succ d⟩ ⟨q.val / B, div_lt_leafCount hB q⟩,
          MPCTreeWord.edgeVal q e.2.1)
    else []
  else if hup : phase ≤ d then
    mpcTreeSendUp G B hB hn (phase - 1) (by dsimp only [d, L] at hup ⊢; omega) m st
  else
    mpcTreeSendDown G A B (2 * d - phase) (by dsimp only [d, L] at hup ⊢; omega) m st

private noncomputable def mpcTreeRecvUp {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B k : ℕ)
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length)
    (inbox : List (Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)) ×
      MPCTreeWord V α (mpcSortedItems G).length)) :
    MPCTreeState V α (mpcSortedItems G).length :=
  let L := ((mpcSortedItems G).length + B - 1) / B
  let d := mpcTreeHeight B L
  let dec := mpcDecodeNode B L m
  if dec.1.val = k + 1 then
    let bounds := inbox.filterMap fun msg ↦ match msg.2 with
      | MPCTreeWord.upLeft cIdx kv a => some (cIdx, true, kv, a)
      | MPCTreeWord.upRight cIdx kv a => some (cIdx, false, kv, a)
      | _ => none
    let cMin := dec.2.val * B
    let cMax := min (mpcLevelSize B L k - 1) (dec.2.val * B + B - 1)
    let summ := parentSummaryOf A cMin cMax bounds
    let full := if k + 1 = d then
        match summ with
        | some (_, la, _, ra) => some (la, ra)
        | none => none
      else none
    { st with childBounds := bounds, ownBounds := summ, fullBounds := full }
  else st

private noncomputable def mpcTreeRecvDown {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B ℓ : ℕ)
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length)
    (inbox : List (Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)) ×
      MPCTreeWord V α (mpcSortedItems G).length)) :
    MPCTreeState V α (mpcSortedItems G).length :=
  let L := ((mpcSortedItems G).length + B - 1) / B
  let dec := mpcDecodeNode B L m
  if dec.1.val = ℓ then
    let lFull := findDownLeft inbox A.bot
    let rFull := findDownRight inbox A.bot
    if ℓ = 0 then
      match st.ownBounds with
      | some (lk, _, rk, _) =>
        let kvs := st.items.map fun e ↦ (((mpcSortedItems G).get e.1).1, e.2.2)
        let itemsFinal := st.items.map fun e ↦
          let v := ((mpcSortedItems G).get e.1).1
          let nv := if v = lk then lFull else if v = rk then rFull else foldKeyList A kvs v
          (e.1, nv, nv)
        { st with items := itemsFinal, fullBounds := some (lFull, rFull) }
      | none => st
    else
      { st with fullBounds := some (lFull, rFull) }
  else st

private noncomputable def mpcTreeRecv {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B r : ℕ)
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length)
    (inbox : List (Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)) ×
      MPCTreeWord V α (mpcSortedItems G).length)) :
    MPCTreeState V α (mpcSortedItems G).length :=
  let L := ((mpcSortedItems G).length + B - 1) / B
  let d := mpcTreeHeight B L
  let phase := r % (2 * d + 1)
  if _ : phase = 0 then
    if (mpcDecodeNode B L m).1.val = 0 then
      let items' := st.items.map fun e ↦
        let item := (mpcSortedItems G).get e.1
        let recvVal := recvEdgeVal inbox e.1 e.2.1
        let cand := if item.1 = item.2 then e.2.1 else A.relax item.1 item.2 recvVal
        (e.1, e.2.1, cand)
      let summ := leafSummaryOf G A items'
      if d = 0 then
        let kvs := items'.map fun e ↦ (((mpcSortedItems G).get e.1).1, e.2.2)
        let itemsFinal := items'.map fun e ↦
          let v := ((mpcSortedItems G).get e.1).1
          let nv := foldKeyList A kvs v
          (e.1, nv, nv)
        { items := itemsFinal, childBounds := [], ownBounds := summ, fullBounds := none }
      else
        { items := items', childBounds := [], ownBounds := summ, fullBounds := none }
    else
      { st with childBounds := [], ownBounds := none, fullBounds := none }
  else if _ : phase ≤ d then
    mpcTreeRecvUp G A B (phase - 1) m st inbox
  else
    mpcTreeRecvDown G A B (2 * d - phase) m st inbox

private noncomputable def mpcTreeOutput {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ) (hB : 2 ≤ B)
    (st : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)) →
      MPCTreeState V α (mpcSortedItems G).length) (u : V) : α :=
  let L := ((mpcSortedItems G).length + B - 1) / B
  let d := mpcTreeHeight B L
  let p := mpcSelfPos G u
  let leafId := mpcNodeId B L ⟨0, Nat.zero_lt_succ d⟩ ⟨p.val / B, div_lt_leafCount hB p⟩
  match (st leafId).items.find? fun e ↦ decide (e.1 = p) with
  | some e => e.2.1
  | none => A.bot

/-- **Genuine `ValidMPC` `B`-ary Segmented-Tree Relaxation Protocol**:
Simulates synchronous iterations of `A.step G` on `mpcTreeMachines B L` machines with per-machine
memory `S = 4 * B` (`B ≥ 2`), where each iteration takes `2 * mpcTreeHeight B L + 1` MPC rounds. -/
noncomputable def mpcTreeRelaxProto {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ) (hB : 2 ≤ B)
    (hn : 1 ≤ Fintype.card V) :
    let N := (mpcSortedItems G).length
    let L := (N + B - 1) / B
    MPCProtocol (mpcTreeMachines B L) (MPCTreeWord V α N) (MPCTreeState V α N) (V → α) :=
  { init := mpcTreeInit
    stateSize := mpcTreeStateSize
    send := mpcTreeSend G A B hB hn
    recv := mpcTreeRecv G A B
    output := mpcTreeOutput G A B hB }

/-! ### General `MPCProtocol` Inbox Helpers & Tree Decoding Projections -/

/-- Exact membership characterization for `MPCProtocol.inboxOf`. -/
theorem mem_inboxOf_iff {M : ℕ} {W S O : Type*} (P : MPCProtocol M W S O)
    (r : ℕ) (st : Fin M → S) (j src : Fin M) (w : W) :
    (src, w) ∈ P.inboxOf r st j ↔ (j, w) ∈ P.send r src (st src) := by
  rw [MPCProtocol.inboxOf_eq, List.mem_flatMap]
  constructor
  · rintro ⟨s, _, hmem⟩
    rcases List.mem_map.mp hmem with ⟨msg, hmsg, hEq⟩
    rcases List.mem_filter.mp hmsg with ⟨hsend, hdest⟩
    cases congrArg Prod.fst hEq; cases congrArg Prod.snd hEq
    cases decide_eq_true_eq.mp hdest; exact hsend
  · intro hsend
    exact ⟨src, List.mem_finRange _, List.mem_map.mpr
      ⟨(j, w), List.mem_filter.mpr ⟨hsend, by simp⟩, rfl⟩⟩

/-- If no machine sends to `j`, then `P.inboxOf r st j = []`. -/
theorem inboxOf_eq_nil_of_no_sender {M : ℕ} {W S O : Type*} (P : MPCProtocol M W S O)
    (r : ℕ) (st : Fin M → S) (j : Fin M)
    (h : ∀ s w, (s, w) ∉ P.inboxOf r st j) : P.inboxOf r st j = [] := by
  cases hL : P.inboxOf r st j with
  | nil => rfl
  | cons x _ => exact (h x.1 x.2 (hL ▸ List.mem_cons_self)).elim

/-- If only a single machine `par` can deliver messages to `j`, then `j`'s inbox length is bounded
by `par`'s send length. -/
theorem inboxOf_length_le_of_unique_sender {M : ℕ} {W S O : Type*} (P : MPCProtocol M W S O)
    (r : ℕ) (st : Fin M → S) (j par : Fin M)
    (h : ∀ s w, (s, w) ∈ P.inboxOf r st j → s = par) :
    (P.inboxOf r st j).length ≤ (P.send r par (st par)).length := by
  rw [MPCProtocol.inboxOf_eq]
  have hsingle : ∀ (L_s : List (Fin M)) (f : Fin M → List (Fin M × W)),
      L_s.Nodup → par ∈ L_s → (∀ s ∈ L_s, s ≠ par → f s = []) → L_s.flatMap f = f par := by
    intro L_s f hnd hmem h0
    induction L_s with
    | nil => cases hmem
    | cons a as iha =>
      rw [List.nodup_cons] at hnd; rw [List.flatMap_cons]
      rcases List.mem_cons.mp hmem with rfl | has
      · rw [List.flatMap_eq_nil_iff.mpr fun s hs ↦
          h0 s (List.mem_cons_of_mem _ hs) (fun he ↦ hnd.1 (he ▸ hs)), List.append_nil]
      · rw [h0 a List.mem_cons_self (fun he ↦ hnd.1 (he.symm ▸ has)), List.nil_append]
        exact iha hnd.2 has fun s hs ↦ h0 s (List.mem_cons_of_mem a hs)
  rw [hsingle _ _ (List.nodup_finRange _) (List.mem_finRange par) (fun s _ hne ↦ by
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro msg hsend hdec
    exact hne (h s msg.2 ((mem_inboxOf_iff P r st j s msg.2).mpr
      ((decide_eq_true_eq.mp hdec) ▸ hsend)))), List.length_map]
  exact List.length_filter_le _ _

/-- Non-dependent level projection of `mpcDecodeNode_id`. -/
theorem mpcDecodeNode_id_fst {B L : ℕ} (ℓ : Fin (mpcTreeHeight B L + 1))
    (i : Fin (mpcLevelSize B L ℓ.val)) :
    (mpcDecodeNode B L (mpcNodeId B L ℓ i)).1.val = ℓ.val := by
  rw [mpcDecodeNode_id]

/-- Non-dependent index projection of `mpcDecodeNode_id`. -/
theorem mpcDecodeNode_id_snd {B L : ℕ} (ℓ : Fin (mpcTreeHeight B L + 1))
    (i : Fin (mpcLevelSize B L ℓ.val)) :
    (mpcDecodeNode B L (mpcNodeId B L ℓ i)).2.val = i.val :=
  congrArg (fun x : (a : Fin (mpcTreeHeight B L + 1)) × Fin (mpcLevelSize B L a.val) ↦ x.2.val)
    (mpcDecodeNode_id B L ℓ i)

/-- Non-dependent level-size bound extracted from `(mpcDecodeNode B L m).1.val = ℓ`. -/
theorem mpcDecodeNode_snd_lt {B L ℓ : ℕ} {m : Fin (mpcTreeMachines B L)}
    (h : (mpcDecodeNode B L m).1.val = ℓ) :
    (mpcDecodeNode B L m).2.val < mpcLevelSize B L ℓ := by
  rw [← h]; exact (mpcDecodeNode B L m).2.isLt

/-! ### Phase-Specialized Equations for `mpcTreeRelaxProto` -/

/-- State size formula for `mpcTreeRelaxProto`. -/
theorem mpcTreeRelaxProto_stateSize {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ) (hB : 2 ≤ B)
    (hn : 1 ≤ Fintype.card V) (st : MPCTreeState V α (mpcSortedItems G).length) :
    (mpcTreeRelaxProto G A B hB hn).stateSize st = st.items.length + st.childBounds.length + 4 := by
  rfl

/-- Initial-state formula for `mpcTreeRelaxProto`. -/
theorem mpcTreeRelaxProto_init {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ) (hB : 2 ≤ B)
    (hn : 1 ≤ Fintype.card V)
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (inp : List (MPCTreeWord V α (mpcSortedItems G).length)) :
    (mpcTreeRelaxProto G A B hB hn).init m inp =
      { items := inp.filterMap fun w ↦ match w with
          | MPCTreeWord.initItem p v => some (p, v, v)
          | _ => none
        childBounds := [], ownBounds := none, fullBounds := none } := by
  change mpcTreeInit m inp = _; unfold mpcTreeInit; dsimp only
  congr 1; refine List.filterMap_congr fun w _ ↦ by cases w <;> rfl

/-- Output extraction formula for `mpcTreeRelaxProto`. -/
theorem mpcTreeRelaxProto_output {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ) (hB : 2 ≤ B)
    (hn : 1 ≤ Fintype.card V)
    (st : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)) →
      MPCTreeState V α (mpcSortedItems G).length) (u : V) :
    let L := ((mpcSortedItems G).length + B - 1) / B
    let d := mpcTreeHeight B L
    let p := mpcSelfPos G u
    let leafId := mpcNodeId B L ⟨0, Nat.zero_lt_succ d⟩ ⟨p.val / B, div_lt_leafCount hB p⟩
    (mpcTreeRelaxProto G A B hB hn).output st u =
      match (st leafId).items.find? fun e ↦ decide (e.1 = p) with
      | some e => e.2.1
      | none => A.bot := by rfl

/-- Send formula for `mpcTreeRelaxProto` during phase 0 (edge exchange). -/
theorem mpcTreeRelaxProto_send_phase0 {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ) (hB : 2 ≤ B)
    (hn : 1 ≤ Fintype.card V) {r : ℕ}
    (hphase : r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) = 0)
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length) :
    let L := ((mpcSortedItems G).length + B - 1) / B
    let d := mpcTreeHeight B L
    (mpcTreeRelaxProto G A B hB hn).send r m st =
      if (mpcDecodeNode B L m).1.val = 0 then
        st.items.map fun e ↦
          let q := mpcPartner G e.1
          (mpcNodeId B L ⟨0, Nat.zero_lt_succ d⟩ ⟨q.val / B, div_lt_leafCount hB q⟩,
            MPCTreeWord.edgeVal q e.2.1)
      else [] := by
  change mpcTreeSend G A B hB hn r m st = _
  unfold mpcTreeSend; dsimp only; simp only [hphase, ↓reduceDIte]

/-- Send formula for `mpcTreeRelaxProto` during bottom-up aggregation round `k + 1`. -/
theorem mpcTreeRelaxProto_send_up {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ) (hB : 2 ≤ B)
    (hn : 1 ≤ Fintype.card V) {r k : ℕ}
    (hphase : r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) = k + 1)
    (hk : k + 1 ≤ mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B))
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length) :
    let L := ((mpcSortedItems G).length + B - 1) / B
    let d := mpcTreeHeight B L
    have hL : 1 ≤ L := Nat.div_pos (by have := length_mpcSortedItems G; omega) (by omega)
    (mpcTreeRelaxProto G A B hB hn).send r m st =
      if hdec : (mpcDecodeNode B L m).1.val = k then
        match st.ownBounds with
        | some (lk, la, rk, ra) =>
          let parId := mpcNodeId B L ⟨k + 1, by dsimp only [d, L]; omega⟩
            ⟨(mpcDecodeNode B L m).2.val / B,
              div_lt_mpcLevelSize_succ hB hL (hdec ▸ (mpcDecodeNode B L m).2.isLt)⟩
          [(parId, MPCTreeWord.upLeft (mpcDecodeNode B L m).2.val lk la),
           (parId, MPCTreeWord.upRight (mpcDecodeNode B L m).2.val rk ra)]
        | none => []
      else [] := by
  change mpcTreeSend G A B hB hn r m st = _
  unfold mpcTreeSend; dsimp only
  have h1 : r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) ≠ 0 := by omega
  have h2 : r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) ≤
      mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) := by omega
  simp only [h1, h2, ↓reduceDIte]
  exact mpcTreeSendUp_congr G B hB hn (by omega) (by omega) hk m st

/-- Send formula for `mpcTreeRelaxProto` during top-down broadcast round `d + 1 + t`. -/
theorem mpcTreeRelaxProto_send_down {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ) (hB : 2 ≤ B)
    (hn : 1 ≤ Fintype.card V) {r t : ℕ}
    (ht : t < mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B))
    (hphase : r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) =
      mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1 + t)
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length) :
    let L := ((mpcSortedItems G).length + B - 1) / B
    let d := mpcTreeHeight B L
    let ℓ := d - 1 - t
    (mpcTreeRelaxProto G A B hB hn).send r m st =
      if _ : (mpcDecodeNode B L m).1.val = ℓ + 1 then
        match st.ownBounds, st.fullBounds with
        | some (lk, _, rk, _), some (lFull, rFull) =>
          let leftMsgs := (st.childBounds.filter fun b ↦ b.2.1).filterMap fun b ↦
            if hc : b.1 < mpcLevelSize B L ℓ then
              some (mpcNodeId B L ⟨ℓ, by dsimp only [ℓ, d, L]; omega⟩ ⟨b.1, hc⟩,
                MPCTreeWord.downLeft (resolveChildKey A lk rk lFull rFull st.childBounds b.2.2.1))
            else none
          let rightMsgs := (st.childBounds.filter fun b ↦ !b.2.1).filterMap fun b ↦
            if hc : b.1 < mpcLevelSize B L ℓ then
              some (mpcNodeId B L ⟨ℓ, by dsimp only [ℓ, d, L]; omega⟩ ⟨b.1, hc⟩,
                MPCTreeWord.downRight
                  (resolveChildKey A lk rk lFull rFull st.childBounds b.2.2.1))
            else none
          leftMsgs ++ rightMsgs
        | _, _ => []
      else [] := by
  change mpcTreeSend G A B hB hn r m st = _
  unfold mpcTreeSend; dsimp only
  have h1 : r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) ≠ 0 := by omega
  have h2 : ¬ (r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) ≤
      mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B)) := by omega
  simp only [h1, h2, ↓reduceDIte]
  exact mpcTreeSendDown_congr G A B (by omega) (by omega) (by omega) m st

/-- Receive formula for `mpcTreeRelaxProto` during phase 0 (edge exchange). -/
theorem mpcTreeRelaxProto_recv_phase0 {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ) (hB : 2 ≤ B)
    (hn : 1 ≤ Fintype.card V) {r : ℕ}
    (hphase : r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) = 0)
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length)
    (inbox : List (Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)) ×
      MPCTreeWord V α (mpcSortedItems G).length)) :
    let L := ((mpcSortedItems G).length + B - 1) / B
    let d := mpcTreeHeight B L
    (mpcTreeRelaxProto G A B hB hn).recv r m st inbox =
      if (mpcDecodeNode B L m).1.val = 0 then
        let items' := st.items.map fun e ↦
          let item := (mpcSortedItems G).get e.1
          let recvVal := recvEdgeVal inbox e.1 e.2.1
          let cand := if item.1 = item.2 then e.2.1 else A.relax item.1 item.2 recvVal
          (e.1, e.2.1, cand)
        let summ := leafSummaryOf G A items'
        if d = 0 then
          let kvs := items'.map fun e ↦ (((mpcSortedItems G).get e.1).1, e.2.2)
          let itemsFinal := items'.map fun e ↦
            let v := ((mpcSortedItems G).get e.1).1
            let nv := foldKeyList A kvs v
            (e.1, nv, nv)
          { items := itemsFinal, childBounds := [], ownBounds := summ, fullBounds := none }
        else
          { items := items', childBounds := [], ownBounds := summ, fullBounds := none }
      else
        { st with childBounds := [], ownBounds := none, fullBounds := none } := by
  change mpcTreeRecv G A B r m st inbox = _
  unfold mpcTreeRecv; dsimp only; simp only [hphase, ↓reduceDIte]

/-- Receive formula for `mpcTreeRelaxProto` during bottom-up aggregation round `k + 1`. -/
theorem mpcTreeRelaxProto_recv_up {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ) (hB : 2 ≤ B)
    (hn : 1 ≤ Fintype.card V) {r k : ℕ}
    (hphase : r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) = k + 1)
    (hk : k + 1 ≤ mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B))
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length)
    (inbox : List (Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)) ×
      MPCTreeWord V α (mpcSortedItems G).length)) :
    let L := ((mpcSortedItems G).length + B - 1) / B
    let d := mpcTreeHeight B L
    let dec := mpcDecodeNode B L m
    (mpcTreeRelaxProto G A B hB hn).recv r m st inbox =
      if dec.1.val = k + 1 then
        let bounds := inbox.filterMap fun msg ↦ match msg.2 with
          | MPCTreeWord.upLeft cIdx kv a => some (cIdx, true, kv, a)
          | MPCTreeWord.upRight cIdx kv a => some (cIdx, false, kv, a)
          | _ => none
        let cMin := dec.2.val * B
        let cMax := min (mpcLevelSize B L k - 1) (dec.2.val * B + B - 1)
        let summ := parentSummaryOf A cMin cMax bounds
        let full := if k + 1 = d then
            match summ with
            | some (_, la, _, ra) => some (la, ra)
            | none => none
          else none
        { st with childBounds := bounds, ownBounds := summ, fullBounds := full }
      else st := by
  change mpcTreeRecv G A B r m st inbox = _
  unfold mpcTreeRecv; dsimp only
  have h1 : r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) ≠ 0 := by omega
  have h2 : r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) ≤
      mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) := by omega
  simp only [h1, h2, ↓reduceDIte]
  exact congrArg (fun x ↦ mpcTreeRecvUp G A B x m st inbox) (by omega)

/-- Receive formula for `mpcTreeRelaxProto` during top-down broadcast round `d + 1 + t`. -/
theorem mpcTreeRelaxProto_recv_down {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α) (B : ℕ) (hB : 2 ≤ B)
    (hn : 1 ≤ Fintype.card V) {r t : ℕ}
    (ht : t < mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B))
    (hphase : r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) =
      mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1 + t)
    (m : Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)))
    (st : MPCTreeState V α (mpcSortedItems G).length)
    (inbox : List (Fin (mpcTreeMachines B (((mpcSortedItems G).length + B - 1) / B)) ×
      MPCTreeWord V α (mpcSortedItems G).length)) :
    let L := ((mpcSortedItems G).length + B - 1) / B
    let d := mpcTreeHeight B L
    let ℓ := d - 1 - t
    (mpcTreeRelaxProto G A B hB hn).recv r m st inbox =
      if (mpcDecodeNode B L m).1.val = ℓ then
        let lFull := findDownLeft inbox A.bot
        let rFull := findDownRight inbox A.bot
        if ℓ = 0 then
          match st.ownBounds with
          | some (lk, _, rk, _) =>
            let kvs := st.items.map fun e ↦ (((mpcSortedItems G).get e.1).1, e.2.2)
            let itemsFinal := st.items.map fun e ↦
              let v := ((mpcSortedItems G).get e.1).1
              let nv := if v = lk then lFull else if v = rk then rFull else foldKeyList A kvs v
              (e.1, nv, nv)
            { st with items := itemsFinal, fullBounds := some (lFull, rFull) }
          | none => st
        else
          { st with fullBounds := some (lFull, rFull) }
      else st := by
  change mpcTreeRecv G A B r m st inbox = _
  unfold mpcTreeRecv; dsimp only
  have h1 : r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) ≠ 0 := by omega
  have h2 : ¬ (r % (2 * mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B) + 1) ≤
      mpcTreeHeight B (((mpcSortedItems G).length + B - 1) / B)) := by omega
  simp only [h1, h2, ↓reduceDIte]
  exact congrArg (fun x ↦ mpcTreeRecvDown G A B x m st inbox) (by omega)

/-! ### Non-Dependent Boundary Summary Specifications -/

/-- Non-dependent subtree boundary summary `(leftKey, leftAgg, rightKey, rightAgg)`. -/
def subSummOpt {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    (B : ℕ) (cand : Fin (mpcSortedItems G).length → α) (ℓ i : ℕ) : Option (V × α × V × α) :=
  match (subtreePositions B (mpcSortedItems G).length ℓ i).head?,
        (subtreePositions B (mpcSortedItems G).length ℓ i).getLast? with
  | some a, some b =>
    let lk := ((mpcSortedItems G).get a).1
    let rk := ((mpcSortedItems G).get b).1
    some (lk, subtreeAgg G A B ℓ i cand lk, rk, subtreeAgg G A B ℓ i cand rk)
  | _, _ => none

/-- Non-dependent subtree global boundary pair `(globalAgg leftKey, globalAgg rightKey)`. -/
def subFullOpt {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    (B : ℕ) (cand : Fin (mpcSortedItems G).length → α) (ℓ i : ℕ) : Option (α × α) :=
  match (subtreePositions B (mpcSortedItems G).length ℓ i).head?,
        (subtreePositions B (mpcSortedItems G).length ℓ i).getLast? with
  | some a, some b =>
    some (globalAgg G A cand ((mpcSortedItems G).get a).1,
      globalAgg G A cand ((mpcSortedItems G).get b).1)
  | _, _ => none

/-- Congruence in the level argument for `subSummOpt`. -/
theorem subSummOpt_congr_fst {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    (B : ℕ) (cand : Fin (mpcSortedItems G).length → α) {ℓ₁ ℓ₂ i : ℕ} (h : ℓ₁ = ℓ₂) :
    subSummOpt G A B cand ℓ₁ i = subSummOpt G A B cand ℓ₂ i :=
  h ▸ rfl

/-- Congruence in the level argument for `subFullOpt`. -/
theorem subFullOpt_congr_fst {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    (B : ℕ) (cand : Fin (mpcSortedItems G).length → α) {ℓ₁ ℓ₂ i : ℕ} (h : ℓ₁ = ℓ₂) :
    subFullOpt G A B cand ℓ₁ i = subFullOpt G A B cand ℓ₂ i :=
  h ▸ rfl

/-- Unfolding `subSummOpt` on any valid tree node `(ℓ, i)`. -/
theorem subSummOpt_eq_some {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    {B L ℓ i : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ (mpcSortedItems G).length)
    (hL : L = ((mpcSortedItems G).length + B - 1) / B) (hi : i < mpcLevelSize B L ℓ)
    (cand : Fin (mpcSortedItems G).length → α) :
    let pos := subtreePositions B (mpcSortedItems G).length ℓ i
    let hne : pos ≠ [] := subtreePositions_nonempty hB hN hL hi
    let lk := ((mpcSortedItems G).get (pos.head hne)).1
    let rk := ((mpcSortedItems G).get (pos.getLast hne)).1
    subSummOpt G A B cand ℓ i =
      some (lk, subtreeAgg G A B ℓ i cand lk, rk, subtreeAgg G A B ℓ i cand rk) := by
  intro pos hne lk rk
  unfold subSummOpt
  rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne]

/-- Unfolding `subFullOpt` on any valid tree node `(ℓ, i)`. -/
theorem subFullOpt_eq_some {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    {B L ℓ i : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ (mpcSortedItems G).length)
    (hL : L = ((mpcSortedItems G).length + B - 1) / B) (hi : i < mpcLevelSize B L ℓ)
    (cand : Fin (mpcSortedItems G).length → α) :
    let pos := subtreePositions B (mpcSortedItems G).length ℓ i
    let hne : pos ≠ [] := subtreePositions_nonempty hB hN hL hi
    let lk := ((mpcSortedItems G).get (pos.head hne)).1
    let rk := ((mpcSortedItems G).get (pos.getLast hne)).1
    subFullOpt G A B cand ℓ i = some (globalAgg G A cand lk, globalAgg G A cand rk) := by
  intro pos hne lk rk
  unfold subFullOpt
  rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne]

/-- Agreement of `leafSummaryOf` on relaxed leaf items with `subSummOpt` at level 0. -/
theorem leafSummaryOf_eq_subSummOpt {V : Type u} {α : Type v} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : MPCRelaxSpec V α)
    {B L j : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ (mpcSortedItems G).length)
    (hL : L = ((mpcSortedItems G).length + B - 1) / B) (hj : j < mpcLevelSize B L 0)
    (val : V → α) (cand : Fin (mpcSortedItems G).length → α) :
    leafSummaryOf G A ((mpcLeafPositions B (mpcSortedItems G).length j).map fun p ↦
        (p, val ((mpcSortedItems G).get p).1, cand p)) =
      subSummOpt G A B cand 0 j := by
  unfold leafSummaryOf subSummOpt
  have hpos_eq : mpcLeafPositions B (mpcSortedItems G).length j =
      subtreePositions B (mpcSortedItems G).length 0 j :=
    (subtreePositions_zero B (mpcSortedItems G).length j).symm
  have hne := subtreePositions_nonempty hB hN hL hj
  rw [hpos_eq, List.head?_map, List.getLast?_map,
    List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne]
  dsimp only [Option.map_some]
  refine congrArg some (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))) <;>
  · dsimp only; rw [List.map_map, subtreeAgg_eq_foldKeyList]; rfl

/-- Equation lemma for `parentSummaryOf`. -/
theorem parentSummaryOf_eq {V : Type u} {α : Type v} [DecidableEq V] (A : MPCRelaxSpec V α)
    (cMin cMax : ℕ) (bounds : List (ℕ × Bool × V × α)) :
    parentSummaryOf A cMin cMax bounds =
      match bounds.find? (fun b ↦ decide (b.1 = cMin) && b.2.1),
            bounds.find? (fun b ↦ decide (b.1 = cMax) && !b.2.1) with
      | some lmin, some rmax =>
        let lk := lmin.2.2.1
        let rk := rmax.2.2.1
        let kvs := bounds.map fun b ↦ (b.2.2.1, b.2.2.2)
        some (lk, foldKeyList A kvs lk, rk, foldKeyList A kvs rk)
      | _, _ => none := by rfl

/-- Equation lemma for `resolveChildKey`. -/
theorem resolveChildKey_eq {V : Type u} {α : Type v} [DecidableEq V] (A : MPCRelaxSpec V α)
    (lk rk : V) (lFull rFull : α) (bounds : List (ℕ × Bool × V × α)) (v : V) :
    resolveChildKey A lk rk lFull rFull bounds v =
      if v = lk then lFull
      else if v = rk then rFull
      else foldKeyList A (bounds.map fun b ↦ (b.2.2.1, b.2.2.2)) v := by rfl

end Papers.arxiv_1911_07154

end

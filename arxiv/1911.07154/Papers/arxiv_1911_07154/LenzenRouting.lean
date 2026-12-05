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

public import Papers.arxiv_1911_07154.RowRouting

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Congested Clique Routing (Lenzen 2013)

This module formalizes Lenzen's deterministic `O(1)`-round Congested Clique routing algorithm
(`main.tex:175-176`) in Yasamin Nazari, *Sparse Hopsets in Congested Clique* (`arXiv:1911.07154`),
both on an `m × m` grid (`13 + 9 * K` rounds; `22` rounds for `K = 1`) and on any finite nonempty
vertex set `V` (`13 + 180 * K` rounds), with exact multiset delivery and polynomial message-alphabet
size (`O(log n)`-bit words whenever `Payload` is polynomial in `n`).

## Main definitions

* `lenzenRouteGrid`: deterministic `(13 + 9 * K)`-round Congested Clique routing protocol on
  `Fin m × Fin m`.
* `lenzenRoute`: deterministic `(13 + 180 * K)`-round Congested Clique routing protocol on any
  finite nonempty vertex set `V`.

## Main results

* `lenzenRouteGrid_correct`: exact multiset delivery of `lenzenRouteGrid` in `13 + 9 * K` rounds
  (`22` rounds when `K = 1`).
* `lenzen_routing`: general deterministic `O(K)`-round routing theorem on any finite nonempty
  vertex set `V` (`main.tex:175-176`), with `O(log n)`-bit message alphabet when `Payload` is
  polynomial in `|V|`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1911_07154

universe u

private theorem multiset_filter_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

private theorem multiset_map_finset_sum {ι α β : Type*} (s : Finset ι) (f : ι → Multiset α)
    (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

/-! ### Full Grid Routing (`13 + 9 * K` Rounds on `Fin m × Fin m`, `22` Rounds for `K = 1`) -/

/-- State type of `routeWithinCols`. -/
abbrev RouteWithinColsState (m C : ℕ) (Payload : Type u) :=
  List ((Fin m × Fin m) × Payload) × RouteWithinRowsState m C Payload

/-- Message alphabet of `routeWithinCols`. -/
abbrev RouteWithinColsMsg (m C : ℕ) (Payload : Type u) :=
  Unit ⊕ RouteWithinRowsMsg m C Payload

/-- Within-column routing on `Fin m × Fin m` obtained by conjugating `routeWithinRows` with
`Equiv.prodComm`. -/
private noncomputable def routeWithinCols (m C : ℕ) (hm : 0 < m) (Payload : Type u) :
    CongestedCliqueProtocol (Fin m × Fin m)
      (List ((Fin m × Fin m) × Payload))
      (RouteWithinColsState m C Payload)
      (RouteWithinColsMsg m C Payload)
      (List Payload) :=
  let swapIn := localClique (V := Fin m × Fin m)
    (fun _ (L : List ((Fin m × Fin m) × Payload)) ↦ L.map fun p ↦ ((p.1.2, p.1.1), p.2))
  seqClique swapIn 0 (conjClique (Equiv.prodComm (Fin m) (Fin m)) (routeWithinRows m C hm Payload))

/-- State type of `gridScatterStage`. -/
abbrev GridScatterState (m : ℕ) (Payload : Type u) :=
  (List ((Fin m × Fin m) × Payload) ×
    Option (List ((Fin m × Fin m) × Payload) × List ((Fin m × Fin m) × Payload))) ×
  ((List ((Fin m × Fin m) × Payload) × List ((Fin m × Fin m) × Payload)) ×
    List ((Fin m × Fin m) × Payload))

/-- Message alphabet of `gridScatterStage`. -/
abbrev GridScatterMsg (m : ℕ) (Payload : Type u) :=
  Option ((Fin m × Fin m) × Payload) ⊕ Option ((Fin m × Fin m) × Payload)

/-- Stage 1 of `lenzenRouteGrid` (`1 + K` rounds): scatters remainders directly to `(x, k)` and
`≤ K * m` quotient bundles to `(j, k)` so every quotient message only needs column routing. -/
private noncomputable def gridScatterStage (m : ℕ) (Payload : Type u) :
    CongestedCliqueProtocol (Fin m × Fin m)
      (List ((Fin m × Fin m) × Payload))
      (GridScatterState m Payload)
      (GridScatterMsg m Payload)
      (List ((Fin m × Fin m) × Payload) × List ((Fin m × Fin m) × Payload)) :=
  let remScatter := oneRoundClique (V := Fin m × Fin m)
    (fun _ (msgs : List ((Fin m × Fin m) × Payload)) dst ↦
      let rowMsgs := msgs.filter fun p ↦ decide (p.1.1 = dst.1)
      (rowMsgs.take (rowMsgs.length % m))[dst.2.val]?)
    (fun _ msgs inbox ↦
      (msgs, (List.finRange m).flatMap fun a ↦
        (List.finRange m).filterMap fun b ↦ inbox (a, b)))
  let quotScatter := wrapIterClique (V := Fin m × Fin m)
    (fun _ (p : List ((Fin m × Fin m) × Payload) × List ((Fin m × Fin m) × Payload)) ↦ (p, []))
    (fun r _ st dst ↦
      let allQuots := (List.finRange m).flatMap fun x ↦
        let rowMsgs := st.1.1.filter fun p ↦ decide (p.1.1 = x)
        rowMsgs.drop (rowMsgs.length % m)
      allQuots[(r * m + dst.1.val) * m + dst.2.val]?)
    (fun _ _ st inbox ↦
      let batch := (List.finRange m).flatMap fun a ↦
        (List.finRange m).filterMap fun b ↦ inbox (a, b)
      (st.1, st.2 ++ batch))
    (fun _ st ↦ (st.1.2, st.2))
  seqClique remScatter 1 quotScatter

/-- State type of `lenzenRouteGrid`. -/
abbrev LenzenGridState (m K : ℕ) (Payload : Type u) :=
  GridScatterState m Payload ×
    (((List ((Fin m × Fin m) × Payload) × List ((Fin m × Fin m) × Payload)) ×
        RouteWithinColsState m K ((Fin m × Fin m) × Payload)) ×
      RouteWithinRowsState m (K + 1) Payload)

/-- Message alphabet of `lenzenRouteGrid`: `O(1)` words of `Fin ((K+1)*m + 1)`, `Fin m × Fin m`,
and `Payload`. -/
abbrev LenzenGridMsg (m K : ℕ) (Payload : Type u) :=
  GridScatterMsg m Payload ⊕
    (RouteWithinColsMsg m K ((Fin m × Fin m) × Payload) ⊕
      RouteWithinRowsMsg m (K + 1) Payload)

/-- Complete deterministic Lenzen routing protocol on `Fin m × Fin m` (`13 + 9 * K` rounds;
exactly `22` rounds when `K = 1`, `main.tex:175-176`). -/
noncomputable def lenzenRouteGrid (m K : ℕ) (hm : 0 < m) (Payload : Type u) :
    CongestedCliqueProtocol (Fin m × Fin m)
      (List ((Fin m × Fin m) × Payload))
      (LenzenGridState m K Payload)
      (LenzenGridMsg m K Payload)
      (List Payload) :=
  let stage2 := carryClique
    (fun u (p : List ((Fin m × Fin m) × Payload) × List ((Fin m × Fin m) × Payload)) ↦
      p.2.map fun q ↦ ((q.1.1, u.2), q))
    (routeWithinCols m K hm ((Fin m × Fin m) × Payload))
    (fun _ p out ↦ p.1 ++ out)
  seqClique (gridScatterStage m Payload) (1 + K) <|
    seqClique stage2 (4 + 4 * K) <|
      routeWithinRows m (K + 1) hm Payload

/-- **Lenzen's Grid Routing Theorem (`main.tex:175-176`)**:
On `Fin m × Fin m` (`m ≥ 1`), for any load factor `K ≥ 1`, `lenzenRouteGrid m K hm Payload`
routes any message assignment where every node sends and receives at most `K * m²` messages in
`13 + 9 * K` deterministic Congested Clique rounds (`22` rounds when `K = 1`), delivering the
exact multiset `routedMultiset msgs v` at every node `v`. -/
theorem lenzenRouteGrid_correct {m K : ℕ} (hm : 0 < m) (_hK : 1 ≤ K) {Payload : Type u}
    (msgs : (Fin m × Fin m) → List ((Fin m × Fin m) × Payload))
    (hsend : ∀ u, (msgs u).length ≤ K * m * m)
    (hrecv : ∀ v, (routedMultiset msgs v).card ≤ K * m * m) (v : Fin m × Fin m) :
    Multiset.ofList ((lenzenRouteGrid m K hm Payload).runClique msgs (13 + 9 * K) v) =
      routedMultiset msgs v := by
  have hrow_part : ∀ u : Fin m × Fin m,
      Multiset.ofList (msgs u) =
        ∑ x : Fin m, Multiset.ofList ((msgs u).filter fun p ↦ decide (p.1.1 = x)) := by
    intro u
    have haux : ∀ L : List ((Fin m × Fin m) × Payload),
        Multiset.ofList L = ∑ x : Fin m, Multiset.ofList (L.filter fun p ↦ decide (p.1.1 = x)) := by
      intro L
      induction L with
      | nil => simp
      | cons p rest ih =>
        have hcons : Multiset.ofList (p :: rest) = {p} + Multiset.ofList rest := by
          change p ::ₘ Multiset.ofList rest = _
          exact (Multiset.singleton_add p _).symm
        rw [hcons, ih]
        have hstep : ∀ x : Fin m,
            Multiset.ofList ((p :: rest).filter fun q ↦ decide (q.1.1 = x)) =
              (if x = p.1.1 then ({p} : Multiset _) else 0) +
                Multiset.ofList (rest.filter fun q ↦ decide (q.1.1 = x)) := by
          intro x
          rw [List.filter_cons]
          by_cases hx : x = p.1.1
          · simp only [hx, decide_true, ↓reduceIte]
            rw [← Multiset.cons_coe, Multiset.singleton_add]
          · have hne : p.1.1 ≠ x := Ne.symm hx
            simp [hx, hne]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib]
        simp
    exact haux (msgs u)
  let allQuots : (Fin m × Fin m) → List ((Fin m × Fin m) × Payload) := fun u ↦
    (List.finRange m).flatMap fun x ↦
      let rowMsgs := (msgs u).filter fun p ↦ decide (p.1.1 = x)
      rowMsgs.drop (rowMsgs.length % m)
  have hallQuots_len : ∀ u, (allQuots u).length ≤ K * m * m := by
    intro u
    have hms : Multiset.ofList (allQuots u) ≤ Multiset.ofList (msgs u) := by
      rw [hrow_part u]
      dsimp only [allQuots]
      rw [multiset_ofList_flatMap, sum_list_finRange_eq_finset_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      exact Multiset.coe_le.mpr (List.drop_sublist _ _).subperm
    have hcard : (allQuots u).length ≤ (msgs u).length := by
      simpa using Multiset.card_le_card hms
    exact hcard.trans (hsend u)
  have hrounds : 13 + 9 * K = (1 + K) + ((4 + 4 * K) + (4 + 4 * (K + 1))) := by omega
  rw [hrounds]
  dsimp only [lenzenRouteGrid]
  rw [seqClique_run, seqClique_run]
  let out1 := (gridScatterStage m Payload).runClique msgs (1 + K)
  have hout1 : ∀ w : Fin m × Fin m,
      (∀ p ∈ (out1 w).1, p.1.1 = w.1) ∧
      ((out1 w).1.length ≤ m * m) ∧
      ((out1 w).2.length ≤ K * m * m) ∧
      (Multiset.ofList (out1 w).1 =
        ∑ u : Fin m × Fin m,
          match (((msgs u).filter fun p ↦ decide (p.1.1 = w.1)).take
            (((msgs u).filter fun p ↦ decide (p.1.1 = w.1)).length % m))[w.2.val]? with
          | none => 0 | some p => {p}) ∧
      (Multiset.ofList (out1 w).2 =
        ∑ c : Fin K, ∑ u : Fin m × Fin m,
          match (allQuots u)[(c.val * m + w.1.val) * m + w.2.val]? with
          | none => 0 | some p => {p}) := by
    intro w
    dsimp only [out1, gridScatterStage]
    rw [seqClique_run]
    let stRem := (oneRoundClique (V := Fin m × Fin m)
      (fun _ (msgs : List ((Fin m × Fin m) × Payload)) dst ↦
        let rowMsgs := msgs.filter fun p ↦ decide (p.1.1 = dst.1)
        (rowMsgs.take (rowMsgs.length % m))[dst.2.val]?)
      (fun _ msgs inbox ↦
        (msgs, (List.finRange m).flatMap fun a ↦
          (List.finRange m).filterMap fun b ↦ inbox (a, b)))).runClique msgs 1
    have hstRem : ∀ u, stRem u = (msgs u, (List.finRange m).flatMap fun a ↦
        (List.finRange m).filterMap fun b ↦
          (((msgs (a, b)).filter fun p ↦ decide (p.1.1 = u.1)).take
            (((msgs (a, b)).filter fun p ↦ decide (p.1.1 = u.1)).length % m))[u.2.val]?) := by
      intro u; simp only [stRem, oneRoundClique_run]
    let qProt := wrapIterClique (V := Fin m × Fin m)
      (fun _ (p : List ((Fin m × Fin m) × Payload) × List ((Fin m × Fin m) × Payload)) ↦ (p, []))
      (fun r _ st dst ↦
        let aq := (List.finRange m).flatMap fun x ↦
          let rowMsgs := st.1.1.filter fun p ↦ decide (p.1.1 = x)
          rowMsgs.drop (rowMsgs.length % m)
        aq[(r * m + dst.1.val) * m + dst.2.val]?)
      (fun _ _ st inbox ↦
        let batch := (List.finRange m).flatMap fun a ↦
          (List.finRange m).filterMap fun b ↦ inbox (a, b)
        (st.1, st.2 ++ batch))
      (fun _ st ↦ (st.1.2, st.2))
    let stQ : ℕ → (Fin m × Fin m) →
        (List ((Fin m × Fin m) × Payload) × List ((Fin m × Fin m) × Payload)) ×
          List ((Fin m × Fin m) × Payload) := qProt.state ⊤ stRem
    have hq_inv : ∀ r, ∀ u : Fin m × Fin m,
        (stQ r u).1 = stRem u ∧
        (stQ r u).2.length ≤ r * m * m ∧
        Multiset.ofList (stQ r u).2 =
          ∑ c ∈ Finset.range r, ∑ v : Fin m × Fin m,
            match (allQuots v)[(c * m + u.1.val) * m + u.2.val]? with
            | none => 0 | some p => {p} := by
      intro r
      induction r with
      | zero =>
        intro u
        have h0 : stQ 0 u = (stRem u, []) := wrapIterClique_state_zero _ _ _ _ stRem u
        rw [h0]; simp
      | succ r ih =>
        intro u
        have hs : stQ (r + 1) u =
            ((stQ r u).1,
              (stQ r u).2 ++ (List.finRange m).flatMap fun a ↦
                (List.finRange m).filterMap fun b ↦
                  let aq := (List.finRange m).flatMap fun x ↦
                    ((stQ r (a, b)).1.1.filter fun p ↦ decide (p.1.1 = x)).drop
                      (((stQ r (a, b)).1.1.filter fun p ↦ decide (p.1.1 = x)).length % m)
                  aq[(r * m + u.1.val) * m + u.2.val]?) :=
          wrapIterClique_state_succ _ _ _ _ stRem r u
        rw [hs]
        have hprev := ih u
        refine ⟨hprev.1, ?_, ?_⟩
        · simp only [List.length_append]
          have hbatch_le : ∀ (f : Fin m → Fin m → Option ((Fin m × Fin m) × Payload)),
              ((List.finRange m).flatMap fun a ↦ (List.finRange m).filterMap fun b ↦ f a b).length
                ≤ m * m := by
            intro f
            rw [List.length_flatMap]
            calc ((List.finRange m).map fun a ↦ ((List.finRange m).filterMap (f a)).length).sum
                ≤ ((List.finRange m).map fun _ ↦ m).sum := by
                  refine List.sum_le_sum fun a _ ↦ ?_
                  exact (List.length_filterMap_le _ _).trans (by simp)
              _ = m * m := by simp
          have := hprev.2.1
          calc _ + _ ≤ r * m * m + m * m := Nat.add_le_add this (hbatch_le _)
            _ = (r + 1) * m * m := by ring
        · rw [← Multiset.coe_add, hprev.2.2, Finset.sum_range_succ]
          congr 1
          rw [multiset_ofList_flatMap, sum_list_finRange_eq_finset_sum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [multiset_ofList_filterMap_finRange]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [(ih (a, b)).1, hstRem (a, b)]
          dsimp only [allQuots]
          cases (allQuots (a, b))[(r * m + u.1.val) * m + u.2.val]? <;> rfl
    change let r := qProt.runClique stRem K w; _
    dsimp only
    have hrun_eq : qProt.runClique stRem K w = ((stRem w).2, (stQ K w).2) := by
      have hr : qProt.runClique stRem K w = ((stQ K w).1.2, (stQ K w).2) :=
        wrapIterClique_run _ _ _ _ stRem K w
      rw [hr, (hq_inv K w).1]
    rw [hrun_eq]
    refine ⟨?_, ?_, (hq_inv K w).2.1, ?_, ?_⟩
    · intro p hp
      rw [hstRem w] at hp
      rcases List.mem_flatMap.mp hp with ⟨a, _, hp2⟩
      rcases List.mem_filterMap.mp hp2 with ⟨b, _, hp3⟩
      have hmem_take : p ∈ ((msgs (a, b)).filter fun q ↦ decide (q.1.1 = w.1)).take
          (((msgs (a, b)).filter fun q ↦ decide (q.1.1 = w.1)).length % m) :=
        List.mem_of_getElem? hp3
      have hmem_filt := List.mem_of_mem_take hmem_take
      exact decide_eq_true_eq.mp (List.mem_filter.mp hmem_filt).2
    · rw [hstRem w, List.length_flatMap]
      calc ((List.finRange m).map fun a ↦ ((List.finRange m).filterMap _).length).sum
          ≤ ((List.finRange m).map fun _ ↦ m).sum := by
            refine List.sum_le_sum fun a _ ↦ (List.length_filterMap_le _ _).trans (by simp)
        _ = m * m := by simp
    · rw [hstRem w, multiset_ofList_flatMap, sum_list_finRange_eq_finset_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [multiset_ofList_filterMap_finRange]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      cases (((msgs (a, b)).filter fun p ↦ decide (p.1.1 = w.1)).take
        (((msgs (a, b)).filter fun p ↦ decide (p.1.1 = w.1)).length % m))[w.2.val]? <;> rfl
    · rw [(hq_inv K w).2.2, ← Fin.sum_univ_eq_sum_range]
  let quotMsgs : (Fin m × Fin m) → List ((Fin m × Fin m) × ((Fin m × Fin m) × Payload)) :=
    fun u ↦ (out1 u).2.map fun q ↦ ((q.1.1, u.2), q)
  have hcol_same : ∀ y' t' p, p ∈ (quotMsgs (t', y')).map (fun q ↦ ((q.1.2, q.1.1), q.2)) →
      p.1.1 = y' := by
    intro y' t' p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rcases List.mem_map.mp hq with ⟨q0, _, rfl⟩
    rfl
  have hcol_send : ∀ y' t',
      ((quotMsgs (t', y')).map (fun q ↦ ((q.1.2, q.1.1), q.2))).length ≤ K * m * m := by
    intro y' t'
    simp only [quotMsgs, List.length_map]
    exact (hout1 (t', y')).2.2.1
  have hquot_col_sum : ∀ x k : Fin m,
      ∑ j : Fin m, Multiset.ofList (((out1 (j, k)).2).filter fun p ↦ decide (p.1.1 = x)) =
        ∑ u : Fin m × Fin m,
          ∑ r : Fin (((msgs u).filter fun p ↦ decide (p.1.1 = x)).length / m),
            match (((msgs u).filter fun p ↦ decide (p.1.1 = x)).drop
              (((msgs u).filter fun p ↦ decide (p.1.1 = x)).length % m))[r.val * m + k.val]? with
            | none => 0 | some p => {p} := by
    intro x k
    have hfilt_ms : ∀ j : Fin m,
        Multiset.ofList (((out1 (j, k)).2).filter fun p ↦ decide (p.1.1 = x)) =
          (Multiset.ofList (out1 (j, k)).2).filter (fun p ↦ p.1.1 = x) := by
      intro j; simp [Multiset.filter_coe]
    simp_rw [hfilt_ms]
    rw [← multiset_filter_finset_sum]
    have hsum_j : ∑ j : Fin m, Multiset.ofList (out1 (j, k)).2 =
        ∑ u : Fin m × Fin m, ∑ b : Fin (K * m),
          match (allQuots u)[b.val * m + k.val]? with | none => 0 | some p => {p} := by
      simp_rw [(hout1 (_, k)).2.2.2.2]
      trans (∑ u : Fin m × Fin m, ∑ c : Fin K, ∑ j : Fin m,
        match (allQuots u)[(c.val * m + j.val) * m + k.val]? with | none => 0 | some p => {p})
      · rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        trans (∑ p : Fin K × Fin m,
          match (allQuots u)[(p.1.val * m + p.2.val) * m + k.val]? with
          | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p})
        · exact (Fintype.sum_prod_type fun p : Fin K × Fin m ↦
            match (allQuots u)[(p.1.val * m + p.2.val) * m + k.val]? with
            | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}).symm
        · refine Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨c, j⟩ ↦ ?_
          simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
          rw [show (c.val * m + j.val) * m + k.val = (j.val + m * c.val) * m + k.val by ring]
    rw [hsum_j, multiset_filter_finset_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hblock_sum : ∀ (L : List (Fin m)) (f : Fin m → List ((Fin m × Fin m) × Payload))
        (hdiv : ∀ x' ∈ L, m ∣ (f x').length) (hrow_tag : ∀ x' ∈ L, ∀ p ∈ f x', p.1.1 = x')
        (hnd : L.Nodup) (hxL : x ∈ L) (N : ℕ) (hN : (L.flatMap f).length ≤ N * m),
        (∑ b : Fin N, match (L.flatMap f)[b.val * m + k.val]? with
          | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}).filter
            (fun p ↦ p.1.1 = x) =
          ∑ r : Fin ((f x).length / m),
            match (f x)[r.val * m + k.val]? with
            | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p} := by
      intro L
      induction L with
      | nil => intro _ _ _ _ hxL; simp at hxL
      | cons a rest ih =>
        intro f hdiv hrow_tag hnd hxL N hN
        rw [List.nodup_cons] at hnd
        obtain ⟨qa, hqa⟩ := hdiv a (by simp)
        have hlen_a : (f a).length = qa * m := by linarith
        have hqa_le : qa ≤ N := by
          rw [List.flatMap_cons, List.length_append, hlen_a] at hN
          have : qa * m ≤ N * m := by omega
          exact Nat.le_of_mul_le_mul_right this hm
        have hsplit_N : ∑ b : Fin N,
            (match ((f a) ++ rest.flatMap f)[b.val * m + k.val]? with
              | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}) =
            (∑ r : Fin qa, match (f a)[r.val * m + k.val]? with
              | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}) +
            (∑ b : Fin (N - qa), match (rest.flatMap f)[b.val * m + k.val]? with
              | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}) := by
          trans (∑ j ∈ Finset.range N, match ((f a) ++ rest.flatMap f)[j * m + k.val]? with
            | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p})
          · rw [← Fin.sum_univ_eq_sum_range]
          have hN_eq : N = qa + (N - qa) := by omega
          conv_lhs => rw [hN_eq, Finset.sum_range_add]
          congr 1
          · refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans
              (Fin.sum_univ_eq_sum_range
                (fun r ↦ match (f a)[r * m + k.val]? with
                  | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}) qa).symm
            have hr_lt : r < qa := Finset.mem_range.mp hr
            have hlt_a : r * m + k.val < (f a).length := by
              rw [hlen_a]
              calc r * m + k.val < r * m + m := Nat.add_lt_add_left k.isLt _
                _ = (r + 1) * m := by ring
                _ ≤ qa * m := Nat.mul_le_mul_right m hr_lt
            rw [List.getElem?_append_left hlt_a]
          · refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans
              (Fin.sum_univ_eq_sum_range
                (fun b ↦ match (rest.flatMap f)[b * m + k.val]? with
                  | none => (0 : Multiset ((Fin m × Fin m) × Payload))
                  | some p => {p}) (N - qa)).symm
            have hge_a : (f a).length ≤ (qa + b) * m + k.val := by
              rw [hlen_a, Nat.add_mul]; omega
            rw [List.getElem?_append_right hge_a]
            have hsub : (qa + b) * m + k.val - (f a).length = b * m + k.val := by
              rw [hlen_a, Nat.add_mul]; omega
            rw [hsub]
        rw [List.flatMap_cons, hsplit_N, Multiset.filter_add]
        have hrest_le : (rest.flatMap f).length ≤ (N - qa) * m := by
          rw [List.flatMap_cons, List.length_append, hlen_a] at hN
          rw [Nat.sub_mul]; omega
        by_cases hxa : x = a
        · subst hxa
          have hfa_keep : (∑ r : Fin qa, match (f x)[r.val * m + k.val]? with
              | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}).filter
                (fun (p : (Fin m × Fin m) × Payload) ↦ p.1.1 = x) =
              ∑ r : Fin qa, match (f x)[r.val * m + k.val]? with
                | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p} := by
            rw [multiset_filter_finset_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            cases hg : (f x)[r.val * m + k.val]? with
            | none => simp
            | some p =>
              have hp : p.1.1 = x := hrow_tag x (by simp) p (List.mem_of_getElem? hg)
              simp [hp]
          have hrest_zero : (∑ b : Fin (N - qa), match (rest.flatMap f)[b.val * m + k.val]? with
              | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}).filter
                (fun (p : (Fin m × Fin m) × Payload) ↦ p.1.1 = x) = 0 := by
            rw [multiset_filter_finset_sum]
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            cases hg : (rest.flatMap f)[b.val * m + k.val]? with
            | none => simp
            | some p =>
              rcases List.mem_flatMap.mp (List.mem_of_getElem? hg) with ⟨x', hx', hp⟩
              have hne : x' ≠ x := fun h ↦ hnd.1 (h ▸ hx')
              have hp1 : p.1.1 = x' := hrow_tag x' (by simp [hx']) p hp
              simp [hp1, hne]
          rw [hfa_keep, hrest_zero, add_zero]
          have hdiv_eq : (f x).length / m = qa := by rw [hlen_a, Nat.mul_div_cancel _ hm]
          rw [hdiv_eq]
        · have hfa_zero : (∑ r : Fin qa, match (f a)[r.val * m + k.val]? with
              | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}).filter
                (fun (p : (Fin m × Fin m) × Payload) ↦ p.1.1 = x) = 0 := by
            rw [multiset_filter_finset_sum]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            cases hg : (f a)[r.val * m + k.val]? with
            | none => simp
            | some p =>
              have hp1 : p.1.1 = a := hrow_tag a (by simp) p (List.mem_of_getElem? hg)
              simp [hp1, Ne.symm hxa]
          rw [hfa_zero, zero_add]
          have hxrest : x ∈ rest := (List.mem_cons.mp hxL).resolve_left hxa
          exact ih f (fun x' hx' ↦ hdiv x' (by simp [hx']))
            (fun x' hx' ↦ hrow_tag x' (by simp [hx'])) hnd.2 hxrest (N - qa) hrest_le
    have hblk := hblock_sum (List.finRange m)
      (fun x' ↦ ((msgs u).filter fun p ↦ decide (p.1.1 = x')).drop
        (((msgs u).filter fun p ↦ decide (p.1.1 = x')).length % m))
      (fun x' _ ↦ by
        rw [List.length_drop]
        refine ⟨((msgs u).filter fun p ↦ decide (p.1.1 = x')).length / m, ?_⟩
        have := Nat.div_add_mod ((msgs u).filter fun p ↦ decide (p.1.1 = x')).length m
        omega)
      (fun x' _ p hp ↦ decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_of_mem_drop hp)).2)
      (List.nodup_finRange m) (List.mem_finRange x) (K * m)
      (by simpa only [mul_assoc] using hallQuots_len u)
    have hdrop_len : (((msgs u).filter fun p ↦ decide (p.1.1 = x)).drop
        (((msgs u).filter fun p ↦ decide (p.1.1 = x)).length % m)).length / m =
        ((msgs u).filter fun p ↦ decide (p.1.1 = x)).length / m := by
      rw [List.length_drop]
      have hdm := Nat.div_add_mod ((msgs u).filter fun p ↦ decide (p.1.1 = x)).length m
      have hsub : ((msgs u).filter fun p ↦ decide (p.1.1 = x)).length -
          ((msgs u).filter fun p ↦ decide (p.1.1 = x)).length % m =
          (((msgs u).filter fun p ↦ decide (p.1.1 = x)).length / m) * m := by
        rw [mul_comm]; omega
      rw [hsub, Nat.mul_div_cancel _ hm]
    rw [hdrop_len] at hblk
    refine Eq.trans (congrArg (Multiset.filter fun (p : (Fin m × Fin m) × Payload) ↦ p.1.1 = x)
      (Finset.sum_congr rfl fun b _ ↦ ?_)) (hblk.trans (Finset.sum_congr rfl fun r _ ↦ ?_))
    · cases (allQuots u)[b.val * m + k.val]? <;> rfl
    · cases (((msgs u).filter fun p ↦ decide (p.1.1 = x)).drop
        (((msgs u).filter fun p ↦ decide (p.1.1 = x)).length % m))[r.val * m + k.val]? <;> rfl
  have hcol_ms_eq : ∀ y' x', routedMultiset
      (fun u ↦ (quotMsgs (u.2, u.1)).map fun q ↦ ((q.1.2, q.1.1), q.2)) (y', x') =
      ∑ j : Fin m, Multiset.ofList (((out1 (j, y')).2).filter fun p ↦ decide (p.1.1 = x')) := by
    intro y' x'
    simp_rw [routedMultiset_eq_sum]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y']
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [quotMsgs]
      rw [List.map_map]
      have hcomp : ((fun (q : (Fin m × Fin m) × ((Fin m × Fin m) × Payload)) ↦
          ((q.1.2, q.1.1), q.2)) ∘ fun q : (Fin m × Fin m) × Payload ↦ ((q.1.1, y'), q)) =
          fun q : (Fin m × Fin m) × Payload ↦ ((y', q.1.1), q) := rfl
      rw [hcomp, List.filter_map, List.map_map]
      simp only [Function.comp_def, Prod.mk.injEq, true_and]
      simp
    · intro k' _ hne
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnil : (((quotMsgs (j, k')).map fun q ↦ ((q.1.2, q.1.1), q.2)).filter
          fun p ↦ decide (p.1 = (y', x'))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        rcases List.mem_map.mp hq with ⟨q0, _, rfl⟩
        simp [hne]
      simp [hnil]
    · intro h; exact absurd (Finset.mem_univ y') h
  have hcol_recv : ∀ y' x',
      (routedMultiset (fun u ↦ (quotMsgs (u.2, u.1)).map fun q ↦ ((q.1.2, q.1.1), q.2))
        (y', x')).card ≤ K * m * m := by
    intro y' x'
    rw [hcol_ms_eq y' x', hquot_col_sum x' y']
    have hcard_le : (∑ u : Fin m × Fin m,
        ∑ r : Fin (((msgs u).filter fun (p : (Fin m × Fin m) × Payload) ↦
          decide (p.1.1 = x')).length / m),
          match (((msgs u).filter fun (p : (Fin m × Fin m) × Payload) ↦
            decide (p.1.1 = x')).drop
            (((msgs u).filter fun (p : (Fin m × Fin m) × Payload) ↦
              decide (p.1.1 = x')).length % m))[r.val * m + y'.val]? with
          | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}).card ≤
        ∑ u : Fin m × Fin m, ((msgs u).filter fun p ↦ decide (p.1.1 = x')).length / m := by
      rw [multiset_card_finset_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [multiset_card_finset_sum]
      let dropL := ((msgs u).filter fun p ↦ decide (p.1.1 = x')).drop
        (((msgs u).filter fun p ↦ decide (p.1.1 = x')).length % m)
      calc (∑ r : Fin (((msgs u).filter fun p ↦ decide (p.1.1 = x')).length / m),
            (match dropL[r.val * m + y'.val]? with
              | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}).card)
          ≤ ∑ _r : Fin (((msgs u).filter fun p ↦ decide (p.1.1 = x')).length / m), 1 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            cases dropL[r.val * m + y'.val]? <;> simp
        _ = ((msgs u).filter fun p ↦ decide (p.1.1 = x')).length / m := by simp
    have hrow_tot : ∑ u : Fin m × Fin m, ((msgs u).filter fun p ↦ decide (p.1.1 = x')).length ≤
        K * m * m * m := by
      have hsum_y : ∑ u : Fin m × Fin m, ((msgs u).filter fun p ↦ decide (p.1.1 = x')).length =
          ∑ y'' : Fin m, (routedMultiset msgs (x', y'')).card := by
        simp_rw [routedMultiset_eq_sum]
        simp_rw [multiset_card_finset_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have haux : ∀ L : List ((Fin m × Fin m) × Payload),
            (L.filter fun p ↦ decide (p.1.1 = x')).length =
              ∑ y'' : Fin m, (Multiset.ofList ((L.filter fun p ↦ decide (p.1 = (x', y''))).map
                Prod.snd)).card := by
          intro L
          induction L with
          | nil => simp
          | cons p rest ih =>
            rw [List.filter_cons]
            have hstep : ∀ y'' : Fin m,
                (Multiset.ofList (((p :: rest).filter fun q ↦ decide (q.1 = (x', y''))).map
                  Prod.snd)).card =
                  (if p.1 = (x', y'') then 1 else 0) +
                  (Multiset.ofList ((rest.filter fun q ↦ decide (q.1 = (x', y''))).map
                    Prod.snd)).card := by
              intro y''
              rw [List.filter_cons]
              by_cases hpy : p.1 = (x', y'') <;> simp [hpy]
              omega
            simp_rw [hstep]
            rw [Finset.sum_add_distrib, ← ih]
            by_cases hp1 : p.1.1 = x'
            · simp only [hp1, decide_true, ↓reduceIte, List.length_cons]
              have hsum1 : (∑ y'' : Fin m, if p.1 = (x', y'') then 1 else 0) = 1 := by
                rw [Finset.sum_eq_single p.1.2]
                · simp [Prod.ext_iff, hp1]
                · intro y'' _ hne; simp [Prod.ext_iff, Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ p.1.2) h
              omega
            · simp only [hp1, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hsum0 : (∑ y'' : Fin m, if p.1 = (x', y'') then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun y'' _ ↦ by simp [Prod.ext_iff, hp1]
              omega
        exact haux (msgs u)
      rw [hsum_y]
      calc ∑ y'' : Fin m, (routedMultiset msgs (x', y'')).card
          ≤ ∑ _y'' : Fin m, (K * m * m) := Finset.sum_le_sum fun y'' _ ↦ hrecv (x', y'')
        _ = K * m * m * m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hmul : m * (∑ u : Fin m × Fin m,
          ((msgs u).filter fun p ↦ decide (p.1.1 = x')).length / m) ≤
        m * (K * m * m) := by
      calc m * (∑ u : Fin m × Fin m, ((msgs u).filter fun p ↦ decide (p.1.1 = x')).length / m)
          = ∑ u : Fin m × Fin m, m * (((msgs u).filter fun p ↦ decide (p.1.1 = x')).length / m) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ u : Fin m × Fin m, ((msgs u).filter fun p ↦ decide (p.1.1 = x')).length :=
            Finset.sum_le_sum fun u _ ↦ Nat.mul_div_le _ _
        _ ≤ K * m * m * m := hrow_tot
        _ = m * (K * m * m) := by ring
    exact hcard_le.trans (Nat.le_of_mul_le_mul_left hmul hm)
  let stage2 := carryClique
    (fun u (p : List ((Fin m × Fin m) × Payload) × List ((Fin m × Fin m) × Payload)) ↦
      p.2.map fun q ↦ ((q.1.1, u.2), q))
    (routeWithinCols m K hm ((Fin m × Fin m) × Payload))
    (fun _ p out ↦ p.1 ++ out)
  let out2 := stage2.runClique out1 (4 + 4 * K)
  have hout2_ms : ∀ x' k' : Fin m,
      Multiset.ofList (out2 (x', k')) =
        Multiset.ofList (out1 (x', k')).1 +
          ∑ j : Fin m, Multiset.ofList (((out1 (j, k')).2).filter fun p ↦ decide (p.1.1 = x')) := by
    intro x' k'
    have h1 : out2 (x', k') =
        (out1 (x', k')).1 ++
          (routeWithinCols m K hm ((Fin m × Fin m) × Payload)).runClique quotMsgs (4 + 4 * K)
            (x', k') :=
      carryClique_run _ _ _ out1 (4 + 4 * K) (x', k')
    rw [h1, ← Multiset.coe_add]
    congr 1
    dsimp only [routeWithinCols]
    rw [show 4 + 4 * K = 0 + (4 + 4 * K) by omega, seqClique_run, conjClique_run]
    have hswap_in : (localClique (V := Fin m × Fin m)
        (fun _ (L : List ((Fin m × Fin m) × ((Fin m × Fin m) × Payload))) ↦
          L.map fun p ↦ ((p.1.2, p.1.1), p.2))).runClique quotMsgs 0 =
        fun u ↦ (quotMsgs u).map fun p ↦ ((p.1.2, p.1.1), p.2) := by
      funext u; exact localClique_run _ quotMsgs u
    rw [hswap_in]
    simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
    have hfun : (fun u : Fin m × Fin m ↦ (quotMsgs u.swap).map fun p ↦ ((p.1.2, p.1.1), p.2)) =
        fun u : Fin m × Fin m ↦ (quotMsgs (u.2, u.1)).map fun p ↦ ((p.1.2, p.1.1), p.2) := rfl
    rw [hfun, routeWithinRows_correct hm _ hcol_same hcol_send hcol_recv k' x', hcol_ms_eq k' x']
  have hout2_same : ∀ x' k' p, p ∈ out2 (x', k') → p.1.1 = x' := by
    intro x' k' p hp
    have hmem : p ∈ Multiset.ofList (out2 (x', k')) := Multiset.mem_coe.mpr hp
    rw [hout2_ms x' k'] at hmem
    rcases Multiset.mem_add.mp hmem with h1 | h2
    · exact (hout1 (x', k')).1 p (Multiset.mem_coe.mp h1)
    · rw [Multiset.mem_sum] at h2
      rcases h2 with ⟨j, _, hj⟩
      exact decide_eq_true_eq.mp (List.mem_filter.mp (Multiset.mem_coe.mp hj)).2
  have hout2_send : ∀ x' k', (out2 (x', k')).length ≤ (K + 1) * m * m := by
    intro x' k'
    have hcard : (out2 (x', k')).length = (Multiset.ofList (out2 (x', k'))).card := by simp
    rw [hcard, hout2_ms x' k', Multiset.card_add]
    have h1 : (Multiset.ofList (out1 (x', k')).1).card ≤ m * m := by
      simpa using (hout1 (x', k')).2.1
    have h2 : (∑ j : Fin m, Multiset.ofList (((out1 (j, k')).2).filter fun p ↦
        decide (p.1.1 = x'))).card ≤ K * m * m := by
      rw [← hcol_ms_eq k' x']; exact hcol_recv k' x'
    calc _ ≤ m * m + K * m * m := Nat.add_le_add h1 h2
      _ = (K + 1) * m * m := by ring
  have hout2_routed : ∀ x' y', routedMultiset out2 (x', y') = routedMultiset msgs (x', y') := by
    intro x' y'
    have hrow_ms : ∑ k' : Fin m, Multiset.ofList (out2 (x', k')) =
        ∑ u : Fin m × Fin m, Multiset.ofList ((msgs u).filter fun p ↦ decide (p.1.1 = x')) := by
      have hout1_k : ∀ k' : Fin m, Multiset.ofList (out1 (x', k')).1 =
          ∑ u : Fin m × Fin m,
            match (((msgs u).filter fun p ↦ decide (p.1.1 = x')).take
              (((msgs u).filter fun p ↦ decide (p.1.1 = x')).length % m))[k'.val]? with
            | none => 0 | some p => {p} := fun k' ↦ (hout1 (x', k')).2.2.2.1
      simp_rw [hout2_ms x', Finset.sum_add_distrib, hout1_k, hquot_col_sum x']
      trans (∑ u : Fin m × Fin m,
        ((∑ k' : Fin m, match (((msgs u).filter fun p ↦ decide (p.1.1 = x')).take
            (((msgs u).filter fun p ↦ decide (p.1.1 = x')).length % m))[k'.val]? with
          | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}) +
        (∑ k' : Fin m, ∑ r : Fin (((msgs u).filter fun p ↦ decide (p.1.1 = x')).length / m),
          match (((msgs u).filter fun p ↦ decide (p.1.1 = x')).drop
            (((msgs u).filter fun p ↦ decide (p.1.1 = x')).length % m))[r.val * m + k'.val]? with
          | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p})))
      · rw [Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        let rowL := (msgs u).filter fun p ↦ decide (p.1.1 = x')
        have hrem_eq : (∑ k' : Fin m, match (rowL.take (rowL.length % m))[k'.val]? with
            | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}) =
            Multiset.ofList (rowL.take (rowL.length % m)) := by
          have hlen : (rowL.take (rowL.length % m)).length ≤ m := by
            rw [List.length_take]; exact (min_le_left _ _).trans (Nat.mod_lt _ hm).le
          refine (Finset.sum_congr rfl fun k' _ ↦ ?_).trans
            (multiset_ofList_eq_sum_getElem? _ hlen).symm
          cases (rowL.take (rowL.length % m))[k'.val]? <;> rfl
        have hquot_eq : (∑ k' : Fin m, ∑ r : Fin (rowL.length / m),
            match (rowL.drop (rowL.length % m))[r.val * m + k'.val]? with
            | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some p => {p}) =
            Multiset.ofList (rowL.drop (rowL.length % m)) := by
          rw [Finset.sum_comm]
          have hprod : (∑ r : Fin (rowL.length / m), ∑ k' : Fin m,
              match (rowL.drop (rowL.length % m))[r.val * m + k'.val]? with
              | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some a => {a}) =
              ∑ idx : Fin ((rowL.length / m) * m),
                match (rowL.drop (rowL.length % m))[idx.val]? with
                | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some a => {a} := by
            trans (∑ p : Fin (rowL.length / m) × Fin m,
              match (rowL.drop (rowL.length % m))[p.1.val * m + p.2.val]? with
              | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some a => {a})
            · exact (Fintype.sum_prod_type fun p : Fin (rowL.length / m) × Fin m ↦
                match (rowL.drop (rowL.length % m))[p.1.val * m + p.2.val]? with
                | none => (0 : Multiset ((Fin m × Fin m) × Payload)) | some a => {a}).symm
            · exact Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨r, k'⟩ ↦ by
                simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
                rw [add_comm, mul_comm r.val m]
          rw [hprod]
          have hlen : (rowL.drop (rowL.length % m)).length ≤ (rowL.length / m) * m := by
            rw [List.length_drop]
            have hdm := Nat.div_add_mod rowL.length m
            rw [mul_comm] at hdm
            omega
          refine (Finset.sum_congr rfl fun idx _ ↦ ?_).trans
            (multiset_ofList_eq_sum_getElem? _ hlen).symm
          cases (rowL.drop (rowL.length % m))[idx.val]? <;> rfl
        rw [hrem_eq, hquot_eq, Multiset.coe_add, List.take_append_drop]
    have happly := congrArg (fun M : Multiset ((Fin m × Fin m) × Payload) ↦
      (M.filter fun p ↦ p.1 = (x', y')).map Prod.snd) hrow_ms
    simp only [multiset_filter_finset_sum, multiset_map_finset_sum, Multiset.filter_coe,
      Multiset.map_coe] at happly
    simp_rw [routedMultiset_eq_sum]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x']
    · refine happly.trans ?_
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 2
      rw [List.filter_filter]
      congr 1
      funext p
      by_cases h : p.1 = (x', y')
      · simp [h]
      · simp [h]
    · intro x'' _ hne
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      have hnil : ((out2 (x'', k')).filter fun p ↦ decide (p.1 = (x', y'))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp only [decide_eq_true_eq]
        intro heq
        exact hne ((hout2_same x'' k' p hp).symm.trans (congrArg Prod.fst heq))
      simp [hnil]
    · intro h; exact absurd (Finset.mem_univ x') h
  have hout2_recv : ∀ x' y', (routedMultiset out2 (x', y')).card ≤ (K + 1) * m * m := by
    intro x' y'
    rw [hout2_routed x' y']
    exact (hrecv (x', y')).trans (by nlinarith)
  rcases v with ⟨x, y⟩
  rw [routeWithinRows_correct hm out2 hout2_same hout2_send hout2_recv x y, hout2_routed x y]

/-! ### General `Fintype V` Lenzen Routing (`13 + 180 * K` Rounds, `main.tex:175-176`) -/

private theorem lt_four_mul_sqrt_sq {n : ℕ} (hn : 1 ≤ n) :
    n < 4 * (Nat.sqrt n * Nat.sqrt n) := by
  have hm : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  nlinarith

/-- State type of `lenzenRoute`. -/
abbrev LenzenRouteState (V : Type u) [Fintype V] (K : ℕ) (Payload : Type u) :=
  (List (V × Payload) × List ((Fin (Nat.sqrt (Fintype.card V)) ×
      Fin (Nat.sqrt (Fintype.card V))) × (V × Payload))) ×
    (Option (LenzenGridState (Nat.sqrt (Fintype.card V)) (16 * K) (V × Payload)) ×
      ((List (V × Payload) × List (V × Payload)) ×
        (List (V × Payload) × List Payload)))

/-- Message alphabet of `lenzenRoute`: polynomial in `|V|`, `K`, and `|Payload|`. -/
abbrev LenzenRouteMsg (V : Type u) [Fintype V] (K : ℕ) (Payload : Type u) :=
  Option (V × Payload) ⊕
    (Option (LenzenGridMsg (Nat.sqrt (Fintype.card V)) (16 * K) (V × Payload)) ⊕
      (Option (V × Payload) ⊕ Option Payload))

/-- Complete deterministic Lenzen routing protocol on any finite nonempty vertex set `V`
(`13 + 180 * K` rounds, `main.tex:175-176`). Embeds an `m × m` leader sub-clique (`m = ⌊√n⌋`,
`m² ≤ n < 4 m²`), scatters inputs to leaders in `4 * K` rounds, runs `lenzenRouteGrid m (16 * K)`
on the leaders (`13 + 144 * K` rounds), and delivers to final destinations in `32 * K` rounds. -/
noncomputable def lenzenRoute (V : Type u) [Fintype V] [DecidableEq V]
    (K : ℕ) (hn : 1 ≤ Fintype.card V) (Payload : Type u) :
    CongestedCliqueProtocol V (List (V × Payload))
      (LenzenRouteState V K Payload)
      (LenzenRouteMsg V K Payload)
      (List Payload) :=
  let n := Fintype.card V
  let m := Nat.sqrt n
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  have hm2_le : m * m ≤ n := Nat.sqrt_le n
  let eV : V ≃ Fin n := Fintype.equivFin V
  let leaderOf : Fin m × Fin m → V := fun p ↦
    eV.symm ⟨p.1.val * m + p.2.val, by
      have h1 := p.1.isLt; have h2 := p.2.isLt
      have hlt : p.1.val * m + p.2.val < m * m := by
        calc p.1.val * m + p.2.val < p.1.val * m + m := Nat.add_lt_add_left h2 _
          _ = (p.1.val + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m h1
      exact lt_of_lt_of_le hlt hm2_le⟩
  let leaderInv : V → Option (Fin m × Fin m) := fun v ↦
    if h : (eV v).val < m * m then
      some (⟨(eV v).val / m, Nat.div_lt_of_lt_mul h⟩, ⟨(eV v).val % m, Nat.mod_lt _ hm⟩)
    else none
  let cellOf : V → Fin m × Fin m := fun v ↦
    let rem := (eV v).val % (m * m)
    (⟨rem / m, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hm hm))⟩,
     ⟨rem % m, Nat.mod_lt _ hm⟩)
  -- Stage 1 (`4 * K` rounds): scatter `msgs u` across the `m²` leaders.
  let preScatter := wrapIterClique (V := V)
    (fun _ (msgs : List (V × Payload)) ↦
      (msgs, ([] : List ((Fin m × Fin m) × (V × Payload)))))
    (fun r _ st dst ↦
      match leaderInv dst with
      | none => none
      | some q => st.1[r * (m * m) + (q.1.val * m + q.2.val)]?)
    (fun _ u st inbox ↦
      match leaderInv u with
      | none => st
      | some _ =>
        let batch := (List.finRange n).filterMap fun i ↦
          match inbox (eV.symm i) with
          | none => none
          | some p => some (cellOf p.1, p)
        (st.1, st.2 ++ batch))
    (fun _ st ↦ st.2)
  -- Stage 2 (`13 + 144 * K` rounds): run `lenzenRouteGrid m (16 * K)` on the `m²` leaders.
  let runGrid := embedClique leaderOf leaderInv ([] : List (V × Payload))
    (lenzenRouteGrid m (16 * K) hm (V × Payload))
  -- Stage 3 (`16 * K` rounds): each leader scatters its `≤ 16 * K * m²` received pairs across
  -- all `m²` leaders so every leader holds `≤ 16 * K` messages per target vertex `v`.
  let postScatter1 := wrapIterClique (V := V)
    (fun _ (L : List (V × Payload)) ↦ (L, ([] : List (V × Payload))))
    (fun r u st dst ↦
      match leaderInv u, leaderInv dst with
      | some _, some q => st.1[r * (m * m) + (q.1.val * m + q.2.val)]?
      | _, _ => none)
    (fun _ u st inbox ↦
      match leaderInv u with
      | none => st
      | some _ =>
        let batch := (List.finRange m).flatMap fun a ↦
          (List.finRange m).filterMap fun b ↦ inbox (leaderOf (a, b))
        (st.1, st.2 ++ batch))
    (fun _ st ↦ st.2)
  -- Stage 4 (`16 * K` rounds): each leader delivers its `≤ 16 * K` messages directly to `dst`.
  let postScatter2 := wrapIterClique (V := V)
    (fun _ (L : List (V × Payload)) ↦ (L, ([] : List Payload)))
    (fun r u st dst ↦
      match leaderInv u with
      | none => none
      | some _ => ((st.1.filter fun p ↦ decide (p.1 = dst)).map Prod.snd)[r]?)
    (fun _ _ st inbox ↦
      let batch := (List.finRange m).flatMap fun a ↦
        (List.finRange m).filterMap fun b ↦ inbox (leaderOf (a, b))
      (st.1, st.2 ++ batch))
    (fun _ st ↦ st.2)
  seqClique preScatter (4 * K) <|
    seqClique runGrid (13 + 144 * K) <|
      seqClique postScatter1 (16 * K) <|
        postScatter2

/-- **Lenzen's Deterministic Routing Theorem (`main.tex:175-176`, Lenzen 2013)**:
On any finite nonempty vertex set `V` (`n = |V| ≥ 1`), for any load factor `K ≥ 1` and payload
type `Payload`, `lenzenRoute V K hn Payload` routes any message assignment where every node sends
and receives at most `K * n` messages in `13 + 180 * K` deterministic Congested Clique rounds,
delivering the exact multiset `routedMultiset msgs v` at every vertex `v`. -/
theorem lenzen_routing {V : Type u} [Fintype V] [DecidableEq V]
    {K : ℕ} (hn : 1 ≤ Fintype.card V) (hK : 1 ≤ K) {Payload : Type u}
    (msgs : V → List (V × Payload))
    (hsend : ∀ u, (msgs u).length ≤ K * Fintype.card V)
    (hrecv : ∀ v, (routedMultiset msgs v).card ≤ K * Fintype.card V) (v : V) :
    Multiset.ofList ((lenzenRoute V K hn Payload).runClique msgs (13 + 180 * K) v) =
      routedMultiset msgs v := by
  let n := Fintype.card V
  let m := Nat.sqrt n
  have hm : 0 < m := Nat.sqrt_pos.mpr hn
  have hm2_le : m * m ≤ n := Nat.sqrt_le n
  have hn_lt4 : n < 4 * (m * m) := lt_four_mul_sqrt_sq hn
  have hn_le4 : n ≤ 4 * (m * m) := hn_lt4.le
  let eV : V ≃ Fin n := Fintype.equivFin V
  let leaderOf : Fin m × Fin m → V := fun p ↦
    eV.symm ⟨p.1.val * m + p.2.val, by
      have h1 := p.1.isLt; have h2 := p.2.isLt
      have hlt : p.1.val * m + p.2.val < m * m := by
        calc p.1.val * m + p.2.val < p.1.val * m + m := Nat.add_lt_add_left h2 _
          _ = (p.1.val + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m h1
      exact lt_of_lt_of_le hlt hm2_le⟩
  let leaderInv : V → Option (Fin m × Fin m) := fun u ↦
    if h : (eV u).val < m * m then
      some (⟨(eV u).val / m, Nat.div_lt_of_lt_mul h⟩, ⟨(eV u).val % m, Nat.mod_lt _ hm⟩)
    else none
  let cellOf : V → Fin m × Fin m := fun u ↦
    let rem := (eV u).val % (m * m)
    (⟨rem / m, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hm hm))⟩,
     ⟨rem % m, Nat.mod_lt _ hm⟩)
  let slotOf : V → Fin 4 := fun u ↦
    ⟨(eV u).val / (m * m), Nat.div_lt_of_lt_mul (lt_trans (eV u).isLt (by linarith))⟩
  have hleader_inv : ∀ p : Fin m × Fin m, leaderInv (leaderOf p) = some p := by
    intro ⟨a, b⟩
    have hlt : a.val * m + b.val < m * m := by
      calc a.val * m + b.val < a.val * m + m := Nat.add_lt_add_left b.isLt _
        _ = (a.val + 1) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right m a.isLt
    simp only [leaderInv, leaderOf, Equiv.apply_symm_apply, hlt, ↓reduceDIte]
    congr 1
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only
      rw [mul_comm a.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt b.isLt]; omega
    · dsimp only
      rw [mul_comm a.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have hleader_inj : Function.Injective leaderOf := by
    intro p₁ p₂ h
    have := congrArg leaderInv h
    rw [hleader_inv, hleader_inv] at this
    exact Option.some.inj this
  have hslot_cell_inj : Function.Injective (fun u : V ↦ (slotOf u, cellOf u)) := by
    intro u₁ u₂ h
    have hs := congrArg (fun x ↦ (x.1 : Fin 4).val) h
    have hc1 := congrArg (fun x ↦ (x.2.1 : Fin m).val) h
    have hc2 := congrArg (fun x ↦ (x.2.2 : Fin m).val) h
    simp only [slotOf, cellOf] at hs hc1 hc2
    have hrem : (eV u₁).val % (m * m) = (eV u₂).val % (m * m) := by
      have h1 := Nat.div_add_mod ((eV u₁).val % (m * m)) m
      have h2 := Nat.div_add_mod ((eV u₂).val % (m * m)) m
      nlinarith
    have hval : (eV u₁).val = (eV u₂).val := by
      have h1 := Nat.div_add_mod (eV u₁).val (m * m)
      have h2 := Nat.div_add_mod (eV u₂).val (m * m)
      nlinarith
    exact eV.injective (Fin.ext hval)
  have hcell_card_le : ∀ p : Fin m × Fin m,
      (Finset.univ.filter fun u : V ↦ cellOf u = p).card ≤ 4 := by
    intro p
    have hinj : Set.InjOn slotOf (Finset.univ.filter fun u : V ↦ cellOf u = p : Set V) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      have hc1 : cellOf u₁ = p := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2
      have hc2 : cellOf u₂ = p := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2
      exact hslot_cell_inj (Prod.ext hEq (hc1.trans hc2.symm))
    calc (Finset.univ.filter fun u : V ↦ cellOf u = p).card
        = ((Finset.univ.filter fun u : V ↦ cellOf u = p).image slotOf).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 4 := by simp
  -- Unroll the 4 sequential stages: `13 + 180 * K = 4K + ((13 + 144K) + (16K + 16K))`.
  have hrounds : 13 + 180 * K = 4 * K + ((13 + 144 * K) + (16 * K + 16 * K)) := by omega
  rw [hrounds]
  dsimp only [lenzenRoute]
  rw [seqClique_run, seqClique_run, seqClique_run]
  -- Stage 1 (`preScatter`, `4 * K` rounds):
  let preScatter := wrapIterClique (V := V)
    (fun _ (msgs : List (V × Payload)) ↦
      (msgs, ([] : List ((Fin m × Fin m) × (V × Payload)))))
    (fun r _ st dst ↦
      match leaderInv dst with
      | none => none
      | some q => st.1[r * (m * m) + (q.1.val * m + q.2.val)]?)
    (fun _ u st inbox ↦
      match leaderInv u with
      | none => st
      | some _ =>
        let batch := (List.finRange n).filterMap fun i ↦
          match inbox (eV.symm i) with
          | none => none
          | some p => some (cellOf p.1, p)
        (st.1, st.2 ++ batch))
    (fun _ st ↦ st.2)
  let stPre : ℕ → V → List (V × Payload) × List ((Fin m × Fin m) × (V × Payload)) :=
    preScatter.state ⊤ msgs
  have hpre_inv : ∀ r, ∀ u : V,
      (stPre r u).1 = msgs u ∧
      (∀ q : Fin m × Fin m, leaderInv u = some q →
        (stPre r u).2.length ≤ r * n ∧
        Multiset.ofList (stPre r u).2 =
          ∑ c ∈ Finset.range r, ∑ src : V,
            match (msgs src)[c * (m * m) + (q.1.val * m + q.2.val)]? with
            | none => 0 | some p => {(cellOf p.1, p)}) := by
    intro r
    induction r with
    | zero =>
      intro u
      have h0 : stPre 0 u = (msgs u, []) := wrapIterClique_state_zero _ _ _ _ msgs u
      rw [h0]
      exact ⟨rfl, fun _ _ ↦ ⟨by simp, by simp⟩⟩
    | succ r ih =>
      intro u
      have hs : stPre (r + 1) u =
          match leaderInv u with
          | none => stPre r u
          | some _ =>
            ((stPre r u).1,
              (stPre r u).2 ++ (List.finRange n).filterMap fun i ↦
                match (match leaderInv u with
                  | none => none
                  | some q => (stPre r (eV.symm i)).1[r * (m * m) + (q.1.val * m + q.2.val)]?) with
                | none => none
                | some p => some (cellOf p.1, p)) :=
        wrapIterClique_state_succ _ _ _ _ msgs r u
      rw [hs]
      cases hlu : leaderInv u with
      | none => exact ⟨(ih u).1, fun q hq ↦ by simp at hq⟩
      | some q =>
        have hprev := (ih u).2 q hlu
        refine ⟨(ih u).1, fun q' hq' ↦ ?_⟩
        have hqq : q' = q := Option.some.inj hq'.symm
        subst hqq
        refine ⟨?_, ?_⟩
        · rw [List.length_append]
          calc _ + _ ≤ r * n + n :=
                Nat.add_le_add hprev.1 ((List.length_filterMap_le _ _).trans (by simp))
            _ = (r + 1) * n := by ring
        · rw [← Multiset.coe_add, hprev.2, Finset.sum_range_succ]
          congr 1
          rw [multiset_ofList_filterMap_finRange]
          refine Fintype.sum_equiv eV.symm _ _ fun i ↦ ?_
          simp only [(ih (eV.symm i)).1]
          cases (msgs (eV.symm i))[r * (m * m) + (q'.1.val * m + q'.2.val)]? <;> rfl
  let out1 := preScatter.runClique msgs (4 * K)
  have hout1_send : ∀ q : Fin m × Fin m, (out1 (leaderOf q)).length ≤ (16 * K) * m * m := by
    intro q
    have h1 : (out1 (leaderOf q)).length ≤ (4 * K) * n := by
      have hr : out1 (leaderOf q) = (stPre (4 * K) (leaderOf q)).2 :=
        wrapIterClique_run _ _ _ _ msgs (4 * K) (leaderOf q)
      rw [hr]
      exact ((hpre_inv (4 * K) (leaderOf q)).2 q (hleader_inv q)).1
    calc (out1 (leaderOf q)).length ≤ 4 * K * n := h1
      _ ≤ 4 * K * (4 * (m * m)) := Nat.mul_le_mul_left _ hn_le4
      _ = 16 * K * m * m := by ring
  have hout1_sum : ∑ q : Fin m × Fin m, Multiset.ofList (out1 (leaderOf q)) =
      ∑ src : V, (Multiset.ofList (msgs src)).map fun p ↦ (cellOf p.1, p) := by
    have hq_ms : ∀ q : Fin m × Fin m,
        Multiset.ofList (out1 (leaderOf q)) =
          ∑ c : Fin (4 * K), ∑ src : V,
            match (msgs src)[c.val * (m * m) + (q.1.val * m + q.2.val)]? with
            | none => 0 | some p => {(cellOf p.1, p)} := by
      intro q
      have hr : out1 (leaderOf q) = (stPre (4 * K) (leaderOf q)).2 :=
        wrapIterClique_run _ _ _ _ msgs (4 * K) (leaderOf q)
      rw [hr, ((hpre_inv (4 * K) (leaderOf q)).2 q (hleader_inv q)).2,
        ← Fin.sum_univ_eq_sum_range]
    simp_rw [hq_ms]
    trans (∑ src : V, ∑ c : Fin (4 * K), ∑ q : Fin m × Fin m,
      match (msgs src)[c.val * (m * m) + (q.1.val * m + q.2.val)]? with
      | none => (0 : Multiset _) | some p => {(cellOf p.1, p)})
    · rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm).trans Finset.sum_comm
    · refine Finset.sum_congr rfl fun src _ ↦ ?_
      have hlen : (msgs src).length ≤ 4 * K * (m * m) := by
        calc (msgs src).length ≤ K * n := hsend src
          _ ≤ K * (4 * (m * m)) := Nat.mul_le_mul_left _ hn_le4
          _ = 4 * K * (m * m) := by ring
      have hflat : (∑ c : Fin (4 * K), ∑ q : Fin m × Fin m,
          match (msgs src)[c.val * (m * m) + (q.1.val * m + q.2.val)]? with
          | none => (0 : Multiset _) | some p => {(cellOf p.1, p)}) =
          ∑ idx : Fin (4 * K * (m * m)),
            match (msgs src)[idx.val]? with
            | none => (0 : Multiset _) | some p => {(cellOf p.1, p)} := by
        have hstep1 : ∀ c : Fin (4 * K),
            (∑ q : Fin m × Fin m,
              match (msgs src)[c.val * (m * m) + (q.1.val * m + q.2.val)]? with
              | none => (0 : Multiset _) | some p => {(cellOf p.1, p)}) =
            ∑ j : Fin (m * m),
              match (msgs src)[c.val * (m * m) + j.val]? with
              | none => (0 : Multiset _) | some p => {(cellOf p.1, p)} := fun c ↦
          Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨a, b⟩ ↦ by
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
            rw [add_comm b.val, mul_comm a.val m]
        simp_rw [hstep1]
        trans (∑ p : Fin (4 * K) × Fin (m * m),
          match (msgs src)[p.1.val * (m * m) + p.2.val]? with
          | none => (0 : Multiset _) | some p => {(cellOf p.1, p)})
        · exact (Fintype.sum_prod_type fun p : Fin (4 * K) × Fin (m * m) ↦
            match (msgs src)[p.1.val * (m * m) + p.2.val]? with
            | none => (0 : Multiset _) | some p => {(cellOf p.1, p)}).symm
        · exact Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨c, j⟩ ↦ by
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
            rw [add_comm j.val, mul_comm c.val (m * m)]
      rw [hflat]
      have hms := congrArg (Multiset.map fun p : V × Payload ↦ (cellOf p.1, p))
        (multiset_ofList_eq_sum_getElem? (msgs src) hlen)
      rw [multiset_map_finset_sum] at hms
      rw [hms]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      cases (msgs src)[idx.val]? <;> simp
  have hout1_routed : ∀ p : Fin m × Fin m,
      routedMultiset (fun q ↦ out1 (leaderOf q)) p =
        ∑ src : V, Multiset.ofList ((msgs src).filter fun pair ↦ decide (cellOf pair.1 = p)) := by
    intro p
    have happly := congrArg (fun M : Multiset ((Fin m × Fin m) × (V × Payload)) ↦
      (M.filter fun x ↦ x.1 = p).map Prod.snd) hout1_sum
    simp only [multiset_filter_finset_sum, multiset_map_finset_sum, Multiset.filter_coe,
      Multiset.map_coe] at happly
    simp_rw [routedMultiset_eq_sum]
    refine happly.trans ?_
    refine Finset.sum_congr rfl fun src _ ↦ ?_
    congr 1
    rw [List.filter_map, List.map_map]
    simp [Function.comp_def]
  have hout1_recv : ∀ p : Fin m × Fin m,
      (routedMultiset (fun q ↦ out1 (leaderOf q)) p).card ≤ (16 * K) * m * m := by
    intro p
    rw [hout1_routed p]
    have hdecomp : (∑ src : V, Multiset.ofList ((msgs src).filter fun pair ↦
        decide (cellOf pair.1 = p))).card =
        ∑ u ∈ Finset.univ.filter (fun u : V ↦ cellOf u = p), (routedMultiset msgs u).card := by
      simp_rw [routedMultiset_eq_sum]
      simp_rw [multiset_card_finset_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun src _ ↦ ?_
      have haux : ∀ L : List (V × Payload),
          (Multiset.ofList (L.filter fun pair ↦ decide (cellOf pair.1 = p))).card =
            ∑ u ∈ Finset.univ.filter (fun u : V ↦ cellOf u = p),
              (Multiset.ofList ((L.filter fun pair ↦ decide (pair.1 = u)).map Prod.snd)).card := by
        intro L
        induction L with
        | nil => simp
        | cons pair rest ih =>
          rw [List.filter_cons]
          have hstep : ∀ u : V,
              (Multiset.ofList (((pair :: rest).filter fun q ↦ decide (q.1 = u)).map
                Prod.snd)).card =
                (if pair.1 = u then 1 else 0) +
                (Multiset.ofList ((rest.filter fun q ↦ decide (q.1 = u)).map Prod.snd)).card := by
            intro u
            rw [List.filter_cons]
            by_cases hpu : pair.1 = u
            · simp [hpu]; omega
            · simp [hpu]
          simp_rw [hstep]
          rw [Finset.sum_add_distrib, ← ih]
          by_cases hcp : cellOf pair.1 = p
          · simp only [hcp, decide_true, ↓reduceIte, Multiset.coe_card, List.length_cons]
            have h1 : (∑ u ∈ Finset.univ.filter (fun u : V ↦ cellOf u = p),
                if pair.1 = u then 1 else 0) = 1 := by
              rw [Finset.sum_eq_single pair.1]
              · simp
              · intro u _ hne; simp [Ne.symm hne]
              · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ pair.1, hcp⟩) hnot
            omega
          · simp only [hcp, decide_false, Bool.false_eq_true, ↓reduceIte, Multiset.coe_card]
            have h0 : (∑ u ∈ Finset.univ.filter (fun u : V ↦ cellOf u = p),
                if pair.1 = u then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun u hu ↦ by
                have hne : pair.1 ≠ u := fun h ↦ hcp (h ▸ (Finset.mem_filter.mp hu).2)
                simp [hne]
            omega
      exact haux (msgs src)
    rw [hdecomp]
    calc ∑ u ∈ Finset.univ.filter (fun u : V ↦ cellOf u = p), (routedMultiset msgs u).card
        ≤ ∑ _u ∈ Finset.univ.filter (fun u : V ↦ cellOf u = p), (K * n) :=
          Finset.sum_le_sum fun u _ ↦ hrecv u
      _ = (Finset.univ.filter fun u : V ↦ cellOf u = p).card * (K * n) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * (K * (4 * (m * m))) :=
          Nat.mul_le_mul (hcell_card_le p) (Nat.mul_le_mul_left K hn_le4)
      _ = 16 * K * m * m := by ring
  -- Stage 2 (`runGrid`, `13 + 144 * K = 13 + 9 * (16 * K)` rounds):
  let runGrid := embedClique leaderOf leaderInv ([] : List (V × Payload))
    (lenzenRouteGrid m (16 * K) hm (V × Payload))
  let out2 := runGrid.runClique out1 (13 + 144 * K)
  have hout2_ms : ∀ p : Fin m × Fin m,
      Multiset.ofList (out2 (leaderOf p)) =
        ∑ src : V, Multiset.ofList ((msgs src).filter fun pair ↦ decide (cellOf pair.1 = p)) := by
    intro p
    have hrun := (embedClique_run leaderOf leaderInv ([] : List (V × Payload))
      hleader_inv hleader_inj (lenzenRouteGrid m (16 * K) hm (V × Payload)) out1 (13 + 144 * K)).1 p
    change Multiset.ofList (runGrid.runClique out1 (13 + 144 * K) (leaderOf p)) = _
    rw [hrun, show 13 + 144 * K = 13 + 9 * (16 * K) by omega]
    rw [lenzenRouteGrid_correct hm (by omega) (fun q ↦ out1 (leaderOf q))
      hout1_send hout1_recv p, hout1_routed p]
  have hout2_len : ∀ p : Fin m × Fin m, (out2 (leaderOf p)).length ≤ 16 * K * (m * m) := by
    intro p
    have h1 : (out2 (leaderOf p)).length = (Multiset.ofList (out2 (leaderOf p))).card := by simp
    rw [h1, hout2_ms p, ← hout1_routed p]
    simpa only [mul_assoc] using hout1_recv p
  have hout2_tag : ∀ p : Fin m × Fin m, ∀ pair ∈ out2 (leaderOf p), cellOf pair.1 = p := by
    intro p pair hpair
    have hmem : pair ∈ Multiset.ofList (out2 (leaderOf p)) := Multiset.mem_coe.mpr hpair
    rw [hout2_ms p, Multiset.mem_sum] at hmem
    rcases hmem with ⟨src, _, hsrc⟩
    exact decide_eq_true_eq.mp (List.mem_filter.mp (Multiset.mem_coe.mp hsrc)).2
  -- Stage 3 (`postScatter1`, `16 * K` rounds):
  let postScatter1 := wrapIterClique (V := V)
    (fun _ (L : List (V × Payload)) ↦ (L, ([] : List (V × Payload))))
    (fun r u st dst ↦
      match leaderInv u, leaderInv dst with
      | some _, some q => st.1[r * (m * m) + (q.1.val * m + q.2.val)]?
      | _, _ => none)
    (fun _ u st inbox ↦
      match leaderInv u with
      | none => st
      | some _ =>
        let batch := (List.finRange m).flatMap fun a ↦
          (List.finRange m).filterMap fun b ↦ inbox (leaderOf (a, b))
        (st.1, st.2 ++ batch))
    (fun _ st ↦ st.2)
  let stPs1 : ℕ → V → List (V × Payload) × List (V × Payload) := postScatter1.state ⊤ out2
  have hps1_inv : ∀ r, ∀ u : V,
      (stPs1 r u).1 = out2 u ∧
      ∀ q : Fin m × Fin m, leaderInv u = some q →
        Multiset.ofList (stPs1 r u).2 =
          ∑ c ∈ Finset.range r, ∑ p : Fin m × Fin m,
            match (out2 (leaderOf p))[c * (m * m) + (q.1.val * m + q.2.val)]? with
            | none => 0 | some pair => {pair} := by
    intro r
    induction r with
    | zero =>
      intro u
      have h0 : stPs1 0 u = (out2 u, []) := wrapIterClique_state_zero _ _ _ _ out2 u
      rw [h0]
      exact ⟨rfl, fun _ _ ↦ by simp⟩
    | succ r ih =>
      intro u
      have hs : stPs1 (r + 1) u =
          match leaderInv u with
          | none => stPs1 r u
          | some _ =>
            ((stPs1 r u).1,
              (stPs1 r u).2 ++ (List.finRange m).flatMap fun a ↦
                (List.finRange m).filterMap fun b ↦
                  match leaderInv (leaderOf (a, b)), leaderInv u with
                  | some _, some q =>
                    (stPs1 r (leaderOf (a, b))).1[r * (m * m) + (q.1.val * m + q.2.val)]?
                  | _, _ => none) :=
        wrapIterClique_state_succ _ _ _ _ out2 r u
      rw [hs]
      cases hlu : leaderInv u with
      | none => exact ⟨(ih u).1, fun q hq ↦ by simp at hq⟩
      | some q =>
        have hprev := (ih u).2 q hlu
        refine ⟨(ih u).1, fun q' hq' ↦ ?_⟩
        have hqq : q' = q := Option.some.inj hq'.symm
        subst hqq
        rw [← Multiset.coe_add, hprev, Finset.sum_range_succ]
        congr 1
        rw [multiset_ofList_flatMap, sum_list_finRange_eq_finset_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [multiset_ofList_filterMap_finRange]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [(ih (leaderOf (a, b))).1, hleader_inv (a, b)]
        cases (out2 (leaderOf (a, b)))[r * (m * m) + (q'.1.val * m + q'.2.val)]? <;> rfl
  let out3 := postScatter1.runClique out2 (16 * K)
  have hout3_ms : ∀ q : Fin m × Fin m,
      Multiset.ofList (out3 (leaderOf q)) =
        ∑ c : Fin (16 * K), ∑ p : Fin m × Fin m,
          match (out2 (leaderOf p))[c.val * (m * m) + (q.1.val * m + q.2.val)]? with
          | none => 0 | some pair => {pair} := by
    intro q
    have hr : out3 (leaderOf q) = (stPs1 (16 * K) (leaderOf q)).2 :=
      wrapIterClique_run _ _ _ _ out2 (16 * K) (leaderOf q)
    rw [hr, (hps1_inv (16 * K) (leaderOf q)).2 q (hleader_inv q), ← Fin.sum_univ_eq_sum_range]
  -- Every leader `q` receives `≤ 16 * K` messages targeting our fixed receiver `v`!
  have hout3_filt_len : ∀ q : Fin m × Fin m,
      (((out3 (leaderOf q)).filter fun pair ↦ decide (pair.1 = v)).map Prod.snd).length ≤
        16 * K := by
    intro q
    have hcard : (((out3 (leaderOf q)).filter fun pair ↦ decide (pair.1 = v)).map Prod.snd).length =
        ((Multiset.ofList (out3 (leaderOf q))).filter fun pair ↦ pair.1 = v).card := by
      simp [Multiset.filter_coe]
    rw [hcard, hout3_ms q, multiset_filter_finset_sum, multiset_card_finset_sum]
    calc ∑ c : Fin (16 * K),
          ((∑ p : Fin m × Fin m,
            match (out2 (leaderOf p))[c.val * (m * m) + (q.1.val * m + q.2.val)]? with
            | none => (0 : Multiset (V × Payload)) | some pair => {pair}).filter
              fun (pair : V × Payload) ↦ pair.1 = v).card
        ≤ ∑ _c : Fin (16 * K), 1 := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [multiset_filter_finset_sum, Finset.sum_eq_single (cellOf v)]
          · cases hg : (out2 (leaderOf (cellOf v)))[c.val * (m * m) + (q.1.val * m + q.2.val)]? with
            | none => simp
            | some pair => rw [Multiset.filter_singleton]; split_ifs <;> simp
          · intro p _ hne
            cases hg : (out2 (leaderOf p))[c.val * (m * m) + (q.1.val * m + q.2.val)]? with
            | none => simp
            | some pair =>
              have htag : cellOf pair.1 = p := hout2_tag p pair (List.mem_of_getElem? hg)
              have hneq : pair.1 ≠ v := fun h ↦ hne (htag.symm.trans (congrArg cellOf h))
              rw [Multiset.filter_singleton]
              simp [hneq]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = 16 * K := by simp
  -- Stage 4 (`postScatter2`, `16 * K` rounds):
  let postScatter2 := wrapIterClique (V := V)
    (fun _ (L : List (V × Payload)) ↦ (L, ([] : List Payload)))
    (fun r u st dst ↦
      match leaderInv u with
      | none => none
      | some _ => ((st.1.filter fun p ↦ decide (p.1 = dst)).map Prod.snd)[r]?)
    (fun _ _ st inbox ↦
      let batch := (List.finRange m).flatMap fun a ↦
        (List.finRange m).filterMap fun b ↦ inbox (leaderOf (a, b))
      (st.1, st.2 ++ batch))
    (fun _ st ↦ st.2)
  let stPs2 : ℕ → V → List (V × Payload) × List Payload := postScatter2.state ⊤ out3
  have hps2_inv : ∀ r, ∀ u : V,
      (stPs2 r u).1 = out3 u ∧
      Multiset.ofList (stPs2 r u).2 =
        ∑ c ∈ Finset.range r, ∑ q : Fin m × Fin m,
          match (((out3 (leaderOf q)).filter fun pair ↦ decide (pair.1 = u)).map Prod.snd)[c]? with
          | none => 0 | some val => {val} := by
    intro r
    induction r with
    | zero =>
      intro u
      have h0 : stPs2 0 u = (out3 u, []) := wrapIterClique_state_zero _ _ _ _ out3 u
      rw [h0]
      exact ⟨rfl, by simp⟩
    | succ r ih =>
      intro u
      have hs : stPs2 (r + 1) u =
          ((stPs2 r u).1,
            (stPs2 r u).2 ++ (List.finRange m).flatMap fun a ↦
              (List.finRange m).filterMap fun b ↦
                match leaderInv (leaderOf (a, b)) with
                | none => none
                | some _ => (((stPs2 r (leaderOf (a, b))).1.filter
                    fun p ↦ decide (p.1 = u)).map Prod.snd)[r]?) :=
        wrapIterClique_state_succ _ _ _ _ out3 r u
      rw [hs]
      refine ⟨(ih u).1, ?_⟩
      rw [← Multiset.coe_add, (ih u).2, Finset.sum_range_succ]
      congr 1
      rw [multiset_ofList_flatMap, sum_list_finRange_eq_finset_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [multiset_ofList_filterMap_finRange]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [(ih (leaderOf (a, b))).1, hleader_inv (a, b)]
      rfl
  change Multiset.ofList (postScatter2.runClique out3 (16 * K) v) = _
  have hr2 : postScatter2.runClique out3 (16 * K) v = (stPs2 (16 * K) v).2 :=
    wrapIterClique_run _ _ _ _ out3 (16 * K) v
  rw [hr2, (hps2_inv (16 * K) v).2, ← Fin.sum_univ_eq_sum_range, Finset.sum_comm]
  have hsum_q : ∀ q : Fin m × Fin m,
      (∑ c : Fin (16 * K),
        match (((out3 (leaderOf q)).filter fun pair ↦
            decide (pair.1 = v)).map Prod.snd)[c.val]? with
        | none => (0 : Multiset Payload) | some val => {val}) =
      ((Multiset.ofList (out3 (leaderOf q))).filter fun pair ↦ pair.1 = v).map Prod.snd := by
    intro q
    exact (multiset_ofList_eq_sum_getElem? _ (hout3_filt_len q)).symm.trans
      (by simp [Multiset.filter_coe, Multiset.map_coe])
  simp_rw [hsum_q, ← multiset_map_finset_sum, ← multiset_filter_finset_sum]
  have htot_out3 : ∑ q : Fin m × Fin m, Multiset.ofList (out3 (leaderOf q)) =
      ∑ p : Fin m × Fin m, Multiset.ofList (out2 (leaderOf p)) := by
    simp_rw [hout3_ms]
    trans (∑ p : Fin m × Fin m, ∑ c : Fin (16 * K), ∑ q : Fin m × Fin m,
      match (out2 (leaderOf p))[c.val * (m * m) + (q.1.val * m + q.2.val)]? with
      | none => (0 : Multiset (V × Payload)) | some pair => {pair})
    · rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm).trans Finset.sum_comm
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hflat : (∑ c : Fin (16 * K), ∑ q : Fin m × Fin m,
          match (out2 (leaderOf p))[c.val * (m * m) + (q.1.val * m + q.2.val)]? with
          | none => (0 : Multiset (V × Payload)) | some pair => {pair}) =
          ∑ idx : Fin (16 * K * (m * m)),
            match (out2 (leaderOf p))[idx.val]? with
            | none => (0 : Multiset (V × Payload)) | some pair => {pair} := by
        have hstep1 : ∀ c : Fin (16 * K),
            (∑ q : Fin m × Fin m,
              match (out2 (leaderOf p))[c.val * (m * m) + (q.1.val * m + q.2.val)]? with
              | none => (0 : Multiset (V × Payload)) | some pair => {pair}) =
            ∑ j : Fin (m * m),
              match (out2 (leaderOf p))[c.val * (m * m) + j.val]? with
              | none => (0 : Multiset (V × Payload)) | some pair => {pair} := fun c ↦
          Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨a, b⟩ ↦ by
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
            rw [add_comm b.val, mul_comm a.val m]
        simp_rw [hstep1]
        trans (∑ x : Fin (16 * K) × Fin (m * m),
          match (out2 (leaderOf p))[x.1.val * (m * m) + x.2.val]? with
          | none => (0 : Multiset (V × Payload)) | some pair => {pair})
        · exact (Fintype.sum_prod_type fun x : Fin (16 * K) × Fin (m * m) ↦
            match (out2 (leaderOf p))[x.1.val * (m * m) + x.2.val]? with
            | none => (0 : Multiset (V × Payload)) | some pair => {pair}).symm
        · exact Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨c, j⟩ ↦ by
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
            rw [add_comm j.val, mul_comm c.val (m * m)]
      rw [hflat]
      refine (Finset.sum_congr rfl fun idx _ ↦ ?_).trans
        (multiset_ofList_eq_sum_getElem? (out2 (leaderOf p)) (hout2_len p)).symm
      cases (out2 (leaderOf p))[idx.val]? <;> rfl
  rw [htot_out3]
  simp_rw [hout2_ms]
  rw [Finset.sum_comm, multiset_filter_finset_sum, multiset_map_finset_sum]
  rw [routedMultiset_eq_sum]
  refine Finset.sum_congr rfl fun src _ ↦ ?_
  rw [multiset_filter_finset_sum, Finset.sum_eq_single (cellOf v)]
  · rw [Multiset.filter_coe, Multiset.map_coe, List.filter_filter]
    congr 3
    funext pair
    by_cases hpv : pair.1 = v
    · simp [hpv]
    · simp [hpv]
  · intro p _ hne
    rw [Multiset.filter_coe]
    have hnil : ((msgs src).filter fun pair ↦ decide (cellOf pair.1 = p)).filter
        (fun pair ↦ decide (pair.1 = v)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro pair hpair
      have hcp : cellOf pair.1 = p := decide_eq_true_eq.mp (List.mem_filter.mp hpair).2
      simp only [decide_eq_true_eq]
      intro hpv
      exact hne (hcp.symm.trans (congrArg cellOf hpv))
    simp [hnil]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact polynomial message-alphabet cardinality for `lenzenRoute`, confirming `O(log n)`-bit
messages whenever `K` and `|Payload|` are polynomial in `n = |V|`. -/
theorem lenzenRouteMsg_card {V : Type u} [Fintype V] (K : ℕ) {Payload : Type u}
    [Fintype Payload] :
    let n := Fintype.card V
    let m := Nat.sqrt n
    Fintype.card (LenzenRouteMsg V K Payload) =
      21 + 4 * m + 64 * K * m + (4 + m + 4 * m * m + m * m * m) * n * Fintype.card Payload +
        Fintype.card Payload := by
  intro n m
  simp only [LenzenRouteMsg, LenzenGridMsg, GridScatterMsg, RouteWithinColsMsg,
    Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  dsimp only [m, n]
  ring

end Papers.arxiv_1911_07154

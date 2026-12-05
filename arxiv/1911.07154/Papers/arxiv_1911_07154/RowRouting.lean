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

public import Papers.arxiv_1911_07154.CliqueCombinators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Within-Row Congested Clique Routing

This module formalizes deterministic `4 + 4 * C`-round within-row routing on `Fin m × Fin m`
(`routeWithinRows`, `routeWithinRows_correct`) via modular remainder relays and Kőnig edge-colored
`m`-message bundles, as the core subroutine of Lenzen's routing algorithm (`main.tex:175-176`) in
Yasamin Nazari, *Sparse Hopsets in Congested Clique* (`arXiv:1911.07154`).

## Main definitions

* `routeWithinRows`: deterministic `(4 + 4 * C)`-round Congested Clique protocol routing any
  within-row message assignment with load `≤ C * m²` per sender and receiver.

## Main results

* `routeWithinRows_correct`: exact multiset delivery of `routeWithinRows` in `4 + 4 * C` rounds.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1911_07154

universe u

/-! ### Within-Row Deterministic Routing (`4 + 4 * C` Rounds on `Fin m × Fin m`) -/

/-- State type of `rowRemStage`. -/
abbrev RowRemState (m : ℕ) (Payload : Type u) :=
  ((Fin m → List Payload) × Option ((Fin m → List Payload) × (Fin m × Fin m → Option Payload))) ×
  (((Fin m → List Payload) × (Fin m × Fin m → Option Payload)) ×
    Option ((Fin m → List Payload) × List Payload))

/-- Stage 1 of `routeWithinRows` (2 rounds): delivers all `< m` remainders per `(x, t) → (x, y)`
pair via relay `(z, k)` with `z = (t + y) mod m`. -/
private noncomputable def rowRemStage (m : ℕ) (hm : 0 < m) (Payload : Type u) :
    CongestedCliqueProtocol (Fin m × Fin m)
      (Fin m → List Payload) (RowRemState m Payload) (Option Payload ⊕ Option Payload)
      ((Fin m → List Payload) × List Payload) :=
  let step1 := oneRoundClique (V := Fin m × Fin m)
    (fun u (byDst : Fin m → List Payload) v ↦
      let y := finSub m hm v.1 u.2
      ((byDst y).take ((byDst y).length % m))[v.2.val]?)
    (fun _ byDst inbox ↦ (byDst, inbox))
  let step2 := oneRoundClique (V := Fin m × Fin m)
    (fun v (st : (Fin m → List Payload) × (Fin m × Fin m → Option Payload)) dst ↦
      st.2 (dst.1, finSub m hm v.1 dst.2))
    (fun _ st inbox ↦
      (st.1, (List.finRange m).flatMap fun z ↦
        (List.finRange m).filterMap fun k ↦ inbox (z, k)))
  seqClique step1 1 step2

private theorem rowRemStage_correct {m : ℕ} (hm : 0 < m) {Payload : Type u}
    (byDst : (Fin m × Fin m) → Fin m → List Payload) (x y : Fin m) :
    let out := (rowRemStage m hm Payload).runClique byDst 2 (x, y)
    out.1 = byDst (x, y) ∧
    Multiset.ofList out.2 =
      ∑ t : Fin m, Multiset.ofList ((byDst (x, t) y).take ((byDst (x, t) y).length % m)) := by
  dsimp only [rowRemStage]
  rw [show (2 : ℕ) = 1 + 1 from rfl, seqClique_run]
  simp only [oneRoundClique_run]
  refine ⟨trivial, ?_⟩
  rw [multiset_ofList_flatMap, sum_list_finRange_eq_finset_sum]
  have hinner : ∀ z : Fin m,
      Multiset.ofList ((List.finRange m).filterMap fun k ↦
        ((byDst (x, finSub m hm z y) (finSub m hm z (finSub m hm z y))).take
          ((byDst (x, finSub m hm z y) (finSub m hm z (finSub m hm z y))).length % m))[k.val]?) =
      Multiset.ofList ((byDst (x, finSub m hm z y) y).take
        ((byDst (x, finSub m hm z y) y).length % m)) := by
    intro z
    rw [finSub_invol hm z y, multiset_ofList_filterMap_finRange]
    have hlen : ((byDst (x, finSub m hm z y) y).take
        ((byDst (x, finSub m hm z y) y).length % m)).length ≤ m := by
      rw [List.length_take]
      exact (min_le_left _ _).trans (Nat.mod_lt _ hm).le
    exact (multiset_ofList_eq_sum_getElem? _ hlen).symm
  simp_rw [hinner]
  exact Fintype.sum_bijective (fun z : Fin m ↦ finSub m hm z y) (finSub_bijective hm y) _ _
    fun _ ↦ rfl

/-- State type of `rowCountStage`. -/
abbrev RowCountState (m C : ℕ) (Payload : Type u) :=
  (((Fin m → List Payload) × List Payload) ×
    Option (((Fin m → List Payload) × List Payload) × (Fin m → Fin (C * m + 1)))) ×
  ((((Fin m → List Payload) × List Payload) × (Fin m → Fin (C * m + 1))) ×
    Option (((Fin m → List Payload) × List Payload) × (Fin m → Fin m → ℕ)))

/-- Stage 2 of `routeWithinRows` (2 rounds): gathers each row's quotient matrix `q^{(x)}_{t, y}`
at coordinator `(x, 0)`. -/
private noncomputable def rowCountStage (m C : ℕ) (Payload : Type u) :
    CongestedCliqueProtocol (Fin m × Fin m)
      ((Fin m → List Payload) × List Payload) (RowCountState m C Payload)
      (Fin (C * m + 1) ⊕ Fin (C * m + 1))
      (((Fin m → List Payload) × List Payload) × (Fin m → Fin m → ℕ)) :=
  let step1 := oneRoundClique (V := Fin m × Fin m)
    (fun _ (st : (Fin m → List Payload) × List Payload) v ↦
      let q := (st.1 v.1).length / m
      if h : q < C * m + 1 then ⟨q, h⟩ else ⟨0, Nat.zero_lt_succ _⟩)
    (fun u st inbox ↦ (st, fun x ↦ inbox (x, u.2)))
  let step2 := oneRoundClique (V := Fin m × Fin m)
    (fun _ (st : ((Fin m → List Payload) × List Payload) × (Fin m → Fin (C * m + 1))) dst ↦
      st.2 dst.1)
    (fun _ st inbox ↦ (st.1, fun t y ↦ (inbox (y, t)).val))
  seqClique step1 1 step2

private theorem rowCountStage_correct {m C : ℕ} {Payload : Type u}
    (st0 : (Fin m × Fin m) → (Fin m → List Payload) × List Payload)
    (hq : ∀ x t y : Fin m, ((st0 (x, t)).1 y).length / m ≤ C * m) (x t : Fin m) :
    let out := (rowCountStage m C Payload).runClique st0 2 (x, t)
    out.1 = st0 (x, t) ∧
    (∀ t' y : Fin m, out.2 t' y = ((st0 (x, t')).1 y).length / m) := by
  dsimp only [rowCountStage]
  rw [show (2 : ℕ) = 1 + 1 from rfl, seqClique_run]
  simp only [oneRoundClique_run]
  refine ⟨trivial, fun t' y ↦ ?_⟩
  have hlt : ((st0 (x, t')).1 y).length / m < C * m + 1 := Nat.lt_succ_of_le (hq x t' y)
  simp [hlt]

/-- State type of `rowSchedStage`. -/
abbrev RowSchedState (m C : ℕ) (Payload : Type u) :=
  (((Fin m → List Payload) × List Payload) × (Fin m → Fin m → ℕ)) ×
    (Fin m → Option (Fin m)) × (Fin C → Fin m → Option (Fin m))

/-- Stage 3 of `routeWithinRows` (`2 * C` rounds): coordinator `(x, 0)` computes `konigDecomp` on
`q^{(x)}` locally and distributes `sched : Fin C → Fin m → Option (Fin m)` to every `(x, t)`. -/
private noncomputable def rowSchedStage (m C : ℕ) (hm : 0 < m) (Payload : Type u) :
    CongestedCliqueProtocol (Fin m × Fin m)
      (((Fin m → List Payload) × List Payload) × (Fin m → Fin m → ℕ))
      (RowSchedState m C Payload) (Option (Fin m))
      (((Fin m → List Payload) × List Payload) × (Fin C → Fin m → Option (Fin m))) :=
  wrapIterClique
    (fun _ st0 ↦ (st0, fun _ ↦ none, fun _ _ ↦ none))
    (fun r _ st dst ↦
      if r % 2 = 0 then
        let c := r / 2
        if hc : c < C then
          konigDecomp m (C * m) st.1.2 ⟨c * m + dst.2.val, by
            have hd := dst.2.isLt
            calc c * m + dst.2.val < c * m + m := Nat.add_lt_add_left hd _
              _ = (c + 1) * m := by ring
              _ ≤ C * m := Nat.mul_le_mul_right m hc⟩ dst.1
        else none
      else st.2.1 dst.1)
    (fun r u st inbox ↦
      if r % 2 = 0 then
        (st.1, fun x ↦ inbox (x, ⟨0, hm⟩), st.2.2)
      else
        let c := r / 2
        if hc : c < C then
          (st.1, st.2.1, Function.update st.2.2 ⟨c, hc⟩ (fun a ↦ inbox (u.2, a)))
        else st)
    (fun _ st ↦ (st.1.1, st.2.2))

private theorem rowSchedStage_correct {m C : ℕ} (hm : 0 < m) {Payload : Type u}
    (st0 : (Fin m × Fin m) → ((Fin m → List Payload) × List Payload) × (Fin m → Fin m → ℕ))
    (x t : Fin m) :
    let out := (rowSchedStage m C hm Payload).runClique st0 (2 * C) (x, t)
    out.1 = (st0 (x, t)).1 ∧
    ∀ (c : Fin C) (a : Fin m),
      out.2 c a = konigDecomp m (C * m) (st0 (x, ⟨0, hm⟩)).2
        ⟨c.val * m + a.val, by
          have ha := a.isLt
          have hc := c.isLt
          calc c.val * m + a.val < c.val * m + m := Nat.add_lt_add_left ha _
            _ = (c.val + 1) * m := by ring
            _ ≤ C * m := Nat.mul_le_mul_right m hc⟩ t := by
  let stAt : ℕ → (Fin m × Fin m) → RowSchedState m C Payload :=
    (rowSchedStage m C hm Payload).state ⊤ st0
  have hzero : ∀ u, stAt 0 u = (st0 u, fun _ ↦ none, fun _ _ ↦ none) := fun u ↦
    wrapIterClique_state_zero _ _ _ _ st0 u
  have hsucc : ∀ r u, stAt (r + 1) u =
      if r % 2 = 0 then
        ((stAt r u).1,
          fun x' ↦
            if r % 2 = 0 then
              if hc : r / 2 < C then
                konigDecomp m (C * m) (stAt r (x', ⟨0, hm⟩)).1.2
                  ⟨r / 2 * m + u.2.val, by
                    have hd := u.2.isLt
                    calc r / 2 * m + u.2.val < r / 2 * m + m := Nat.add_lt_add_left hd _
                      _ = (r / 2 + 1) * m := by ring
                      _ ≤ C * m := Nat.mul_le_mul_right m hc⟩ u.1
              else none
            else (stAt r (x', ⟨0, hm⟩)).2.1 u.1,
          (stAt r u).2.2)
      else
        if hc : r / 2 < C then
          ((stAt r u).1, (stAt r u).2.1,
            Function.update (stAt r u).2.2 ⟨r / 2, hc⟩ fun a ↦
              if r % 2 = 0 then
                if hc' : r / 2 < C then
                  konigDecomp m (C * m) (stAt r (u.2, a)).1.2
                    ⟨r / 2 * m + u.2.val, by
                      have hd := u.2.isLt
                      calc r / 2 * m + u.2.val < r / 2 * m + m := Nat.add_lt_add_left hd _
                        _ = (r / 2 + 1) * m := by ring
                        _ ≤ C * m := Nat.mul_le_mul_right m hc'⟩ u.1
                else none
              else (stAt r (u.2, a)).2.1 u.1)
        else stAt r u := fun r u ↦ wrapIterClique_state_succ _ _ _ _ st0 r u
  have hinv : ∀ k ≤ C, ∀ u : Fin m × Fin m,
      (stAt (2 * k) u).1 = st0 u ∧
      ∀ (c : Fin C), c.val < k → ∀ a : Fin m,
        (stAt (2 * k) u).2.2 c a =
          konigDecomp m (C * m) (st0 (u.1, ⟨0, hm⟩)).2
            ⟨c.val * m + a.val, by
              have ha := a.isLt; have hc := c.isLt
              calc c.val * m + a.val < c.val * m + m := Nat.add_lt_add_left ha _
                _ = (c.val + 1) * m := by ring
                _ ≤ C * m := Nat.mul_le_mul_right m hc⟩ u.2 := by
    intro k
    induction k with
    | zero =>
      intro _ u
      rw [Nat.mul_zero, hzero u]
      exact ⟨rfl, fun c hc ↦ (Nat.not_lt_zero _ hc).elim⟩
    | succ k ih =>
      intro hkC u
      have hk_lt : k < C := by omega
      have hprev := ih (by omega)
      have h2k_eq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hdiv_odd : (2 * k + 1) / 2 = k := by omega
      have heven : (2 * k) % 2 = 0 := by omega
      have hdiv_even : (2 * k) / 2 = k := by omega
      have hstep1 : ∀ v : Fin m × Fin m,
          (stAt (2 * k + 1) v).1 = st0 v ∧
          (stAt (2 * k + 1) v).2.1 = (fun x' ↦
            konigDecomp m (C * m) (st0 (x', ⟨0, hm⟩)).2
              ⟨k * m + v.2.val, by
                have hv := v.2.isLt
                calc k * m + v.2.val < k * m + m := Nat.add_lt_add_left hv _
                  _ = (k + 1) * m := by ring
                  _ ≤ C * m := Nat.mul_le_mul_right m hk_lt⟩ v.1) ∧
          (stAt (2 * k + 1) v).2.2 = (stAt (2 * k) v).2.2 := by
        intro v
        rw [hsucc (2 * k) v]
        simp only [heven, ↓reduceIte, hdiv_even, hk_lt, ↓reduceDIte]
        refine ⟨(hprev v).1, ?_, trivial⟩
        funext x'
        rw [(hprev (x', ⟨0, hm⟩)).1]
      rw [h2k_eq, hsucc (2 * k + 1) u]
      simp only [show ¬ ((2 * k + 1) % 2 = 0) by omega, ↓reduceIte, hdiv_odd, hk_lt, ↓reduceDIte]
      refine ⟨(hstep1 u).1, fun c hc a ↦ ?_⟩
      by_cases hck : c = ⟨k, hk_lt⟩
      · subst hck
        simp only [Function.update_self]
        rw [(hstep1 (u.2, a)).2.1]
      · simp only [Function.update_of_ne hck]
        rw [(hstep1 u).2.2]
        have hlt : c.val < k := by
          have hne : c.val ≠ k := fun h ↦ hck (Fin.ext h)
          omega
        exact (hprev u).2 c hlt a
  have hrun : (rowSchedStage m C hm Payload).runClique st0 (2 * C) (x, t) =
      ((stAt (2 * C) (x, t)).1.1, (stAt (2 * C) (x, t)).2.2) :=
    wrapIterClique_run _ _ _ _ st0 (2 * C) (x, t)
  rw [hrun]
  obtain ⟨h1, h2⟩ := hinv C le_rfl (x, t)
  exact ⟨by rw [h1], fun c a ↦ h2 c c.isLt a⟩

/-- State type of `rowBundleStage`. -/
abbrev RowBundleState (m C : ℕ) (Payload : Type u) :=
  (((Fin m → List Payload) × List Payload) × (Fin C → Fin m → Option (Fin m))) ×
    (Fin m → Fin m → Option (Fin m × Payload)) × List Payload

/-- Stage 4 of `routeWithinRows` (`2 * C` rounds): routes all `q^{(x)}_{t, y}` full `m`-message
bundles using the matching schedule `sched : Fin C → Fin m → Option (Fin m)`. -/
private noncomputable def rowBundleStage (m C : ℕ) (Payload : Type u) :
    CongestedCliqueProtocol (Fin m × Fin m)
      (((Fin m → List Payload) × List Payload) × (Fin C → Fin m → Option (Fin m)))
      (RowBundleState m C Payload) (Option (Fin m × Payload)) (List Payload) :=
  wrapIterClique
    (fun _ st0 ↦ (st0, fun _ _ ↦ none, st0.1.2))
    (fun r _ st dst ↦
      if r % 2 = 0 then
        let c := r / 2
        if hc : c < C then
          match st.1.2 ⟨c, hc⟩ dst.1 with
          | none => none
          | some y =>
            let idx := (Finset.univ.filter fun p : Fin C × Fin m ↦
              (p.1.val * m + p.2.val < c * m + dst.1.val) ∧ st.1.2 p.1 p.2 = some y).card
            let qL := (st.1.1.1 y).drop ((st.1.1.1 y).length % m)
            match qL[idx * m + dst.2.val]? with
            | none => none
            | some val => some (y, val)
        else none
      else
        match (List.finRange m).find? (fun t ↦
            match st.2.1 dst.1 t with
            | some (y', _) => decide (y' = dst.2)
            | none => false) with
        | none => none
        | some t => st.2.1 dst.1 t)
    (fun r _ st inbox ↦
      if r % 2 = 0 then
        (st.1, fun x t ↦ inbox (x, t), st.2.2)
      else
        let batch := (List.finRange m).flatMap fun a ↦
          (List.finRange m).filterMap fun k ↦
            match inbox (a, k) with
            | none => none
            | some (_, val) => some val
        (st.1, st.2.1, st.2.2 ++ batch))
    (fun _ st ↦ st.2.2)

private theorem rowBundleStage_correct {m C : ℕ} (hm : 0 < m) {Payload : Type u}
    (byDst : (Fin m × Fin m) → Fin m → List Payload)
    (remDeliv : (Fin m × Fin m) → List Payload)
    (qMat : Fin m → Fin m → Fin m → ℕ)
    (hq_eq : ∀ x t y, qMat x t y = (byDst (x, t) y).length / m)
    (hrow : ∀ x t, ∑ y : Fin m, qMat x t y ≤ C * m)
    (hcol : ∀ x y, ∑ t : Fin m, qMat x t y ≤ C * m)
    (x y : Fin m) :
    let sched : (Fin m × Fin m) → Fin C → Fin m → Option (Fin m) := fun u c a ↦
      konigDecomp m (C * m) (qMat u.1)
        ⟨c.val * m + a.val, by
          have ha := a.isLt; have hc := c.isLt
          calc c.val * m + a.val < c.val * m + m := Nat.add_lt_add_left ha _
            _ = (c.val + 1) * m := by ring
            _ ≤ C * m := Nat.mul_le_mul_right m hc⟩ u.2
    let st0 : (Fin m × Fin m) →
        ((Fin m → List Payload) × List Payload) × (Fin C → Fin m → Option (Fin m)) :=
      fun u ↦ ((byDst u, remDeliv u), sched u)
    Multiset.ofList ((rowBundleStage m C Payload).runClique st0 (2 * C) (x, y)) =
      Multiset.ofList (remDeliv (x, y)) +
        ∑ t : Fin m, Multiset.ofList ((byDst (x, t) y).drop ((byDst (x, t) y).length % m)) := by
  intro sched st0
  let stAt : ℕ → (Fin m × Fin m) → RowBundleState m C Payload :=
    (rowBundleStage m C Payload).state ⊤ st0
  have hzero : ∀ u, stAt 0 u = (st0 u, fun _ _ ↦ none, (st0 u).1.2) := fun u ↦
    wrapIterClique_state_zero _ _ _ _ st0 u
  have hsucc_even : ∀ k (hk : k < C) (v : Fin m × Fin m),
      stAt (2 * k + 1) v =
        ((stAt (2 * k) v).1,
          fun x' t' ↦
            match (stAt (2 * k) (x', t')).1.2 ⟨k, hk⟩ v.1 with
            | none => none
            | some y' =>
              let idx := (Finset.univ.filter fun p : Fin C × Fin m ↦
                (p.1.val * m + p.2.val < k * m + v.1.val) ∧
                  (stAt (2 * k) (x', t')).1.2 p.1 p.2 = some y').card
              let qL := ((stAt (2 * k) (x', t')).1.1.1 y').drop
                (((stAt (2 * k) (x', t')).1.1.1 y').length % m)
              match qL[idx * m + v.2.val]? with
              | none => none
              | some val => some (y', val),
          (stAt (2 * k) v).2.2) := by
    intro k hk v
    have hs := wrapIterClique_state_succ
      (fun _ (s : ((Fin m → List Payload) × List Payload) × (Fin C → Fin m → Option (Fin m))) ↦
        (s, fun _ _ ↦ none, s.1.2))
      (rowBundleStage m C Payload).send
      (fun r _ (st : RowBundleState m C Payload) inbox ↦
        if r % 2 = 0 then
          (st.1, fun x t ↦ inbox (x, t), st.2.2)
        else
          let batch := (List.finRange m).flatMap fun a ↦
            (List.finRange m).filterMap fun k ↦
              match inbox (a, k) with
              | none => none
              | some (_, val) => some val
          (st.1, st.2.1, st.2.2 ++ batch))
      (fun _ st ↦ st.2.2) st0 (2 * k) v
    have heven : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    change stAt (2 * k + 1) v = _
    rw [show stAt (2 * k + 1) v = _ from hs]
    simp only [rowBundleStage, wrapIterClique_send, heven, ↓reduceIte, hdiv, hk, ↓reduceDIte]
    rfl
  have hsucc_odd : ∀ k (u : Fin m × Fin m),
      stAt (2 * k + 2) u =
        ((stAt (2 * k + 1) u).1, (stAt (2 * k + 1) u).2.1,
          (stAt (2 * k + 1) u).2.2 ++
            (List.finRange m).flatMap fun a ↦
              (List.finRange m).filterMap fun j ↦
                match (match (List.finRange m).find? (fun t ↦
                    match (stAt (2 * k + 1) (a, j)).2.1 u.1 t with
                    | some (y', _) => decide (y' = u.2)
                    | none => false) with
                  | none => none
                  | some t => (stAt (2 * k + 1) (a, j)).2.1 u.1 t) with
                | none => none
                | some (_, val) => some val) := by
    intro k u
    have hs := wrapIterClique_state_succ
      (fun _ (s : ((Fin m → List Payload) × List Payload) × (Fin C → Fin m → Option (Fin m))) ↦
        (s, fun _ _ ↦ none, s.1.2))
      (rowBundleStage m C Payload).send
      (fun r _ (st : RowBundleState m C Payload) inbox ↦
        if r % 2 = 0 then
          (st.1, fun x t ↦ inbox (x, t), st.2.2)
        else
          let batch := (List.finRange m).flatMap fun a ↦
            (List.finRange m).filterMap fun k ↦
              match inbox (a, k) with
              | none => none
              | some (_, val) => some val
          (st.1, st.2.1, st.2.2 ++ batch))
      (fun _ st ↦ st.2.2) st0 (2 * k + 1) u
    have hodd : ¬ ((2 * k + 1) % 2 = 0) := by omega
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, show stAt ((2 * k + 1) + 1) u = _ from hs]
    simp only [rowBundleStage, wrapIterClique_send, hodd, ↓reduceIte]
    rfl
  let slotVal : Fin m → Fin m → Fin C → Fin m → Fin m → Option Payload := fun x' t c a k ↦
    match sched (x', t) c a with
    | none => none
    | some y' =>
      let idx := (Finset.univ.filter fun p : Fin C × Fin m ↦
        (p.1.val * m + p.2.val < c.val * m + a.val) ∧ sched (x', t) p.1 p.2 = some y').card
      ((byDst (x', t) y').drop ((byDst (x', t) y').length % m))[idx * m + k.val]?
  have hinv : ∀ k ≤ C, ∀ u : Fin m × Fin m,
      (stAt (2 * k) u).1 = st0 u ∧
      Multiset.ofList (stAt (2 * k) u).2.2 =
        Multiset.ofList (remDeliv u) +
          ∑ c ∈ Finset.univ.filter (fun c : Fin C ↦ c.val < k),
            ∑ a : Fin m, ∑ t : Fin m,
              if sched (u.1, t) c a = some u.2 then
                ∑ j : Fin m, match slotVal u.1 t c a j with | none => 0 | some val => {val}
              else (0 : Multiset Payload) := by
    intro k
    induction k with
    | zero =>
      intro _ u
      rw [Nat.mul_zero, hzero u]
      simp [st0]
    | succ k ih =>
      intro hkC u
      have hk_lt : k < C := by omega
      have hprev := ih (by omega)
      have hstep1 : ∀ v : Fin m × Fin m,
          (stAt (2 * k + 1) v).1 = st0 v ∧
          (stAt (2 * k + 1) v).2.2 = (stAt (2 * k) v).2.2 ∧
          ∀ x' t : Fin m, (stAt (2 * k + 1) v).2.1 x' t =
            match sched (x', t) ⟨k, hk_lt⟩ v.1 with
            | none => none
            | some y' =>
              match slotVal x' t ⟨k, hk_lt⟩ v.1 v.2 with
              | none => none
              | some val => some (y', val) := by
        intro v
        rw [hsucc_even k hk_lt v]
        refine ⟨(hprev v).1, rfl, fun x' t ↦ ?_⟩
        dsimp only
        rw [(hprev (x', t)).1]
        dsimp only [st0, slotVal]
        cases sched (x', t) ⟨k, hk_lt⟩ v.1 <;> rfl
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, hsucc_odd k u]
      refine ⟨(hstep1 u).1, ?_⟩
      rw [(hstep1 u).2.1, ← Multiset.coe_add, (hprev u).2, add_assoc]
      congr 1
      have hfilt_succ : (Finset.univ.filter fun c : Fin C ↦ c.val < k + 1) =
          insert ⟨k, hk_lt⟩ (Finset.univ.filter fun c : Fin C ↦ c.val < k) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt_succ, Finset.sum_insert (by simp), add_comm]
      congr 1
      rw [multiset_ofList_flatMap, sum_list_finRange_eq_finset_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [multiset_ofList_filterMap_finRange]
      have hswap : (∑ t : Fin m, if sched (u.1, t) ⟨k, hk_lt⟩ a = some u.2 then
            ∑ j : Fin m, match slotVal u.1 t ⟨k, hk_lt⟩ a j with | none => 0 | some val => {val}
          else (0 : Multiset Payload)) =
          ∑ j : Fin m, ∑ t : Fin m, if sched (u.1, t) ⟨k, hk_lt⟩ a = some u.2 then
            (match slotVal u.1 t ⟨k, hk_lt⟩ a j with | none => 0 | some val => {val}) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> simp
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have huniq : ∀ t₁ t₂ : Fin m,
          sched (u.1, t₁) ⟨k, hk_lt⟩ a = some u.2 →
          sched (u.1, t₂) ⟨k, hk_lt⟩ a = some u.2 → t₁ = t₂ := fun t₁ t₂ h1 h2 ↦
        konigDecomp_inj _ h1 h2
      have hbuf : ∀ t : Fin m,
          (stAt (2 * k + 1) (a, j)).2.1 u.1 t =
            match sched (u.1, t) ⟨k, hk_lt⟩ a with
            | none => none
            | some y' =>
              match slotVal u.1 t ⟨k, hk_lt⟩ a j with
              | none => none
              | some val => some (y', val) := fun t ↦ (hstep1 (a, j)).2.2 u.1 t
      by_cases hex : ∃ t : Fin m, sched (u.1, t) ⟨k, hk_lt⟩ a = some u.2
      · obtain ⟨t₀, ht₀⟩ := hex
        have hrhs : (∑ t : Fin m, if sched (u.1, t) ⟨k, hk_lt⟩ a = some u.2 then
            (match slotVal u.1 t ⟨k, hk_lt⟩ a j with
              | none => (0 : Multiset Payload) | some val => {val})
            else (0 : Multiset Payload)) =
            match slotVal u.1 t₀ ⟨k, hk_lt⟩ a j with
              | none => (0 : Multiset Payload) | some val => {val} := by
          rw [Finset.sum_eq_single t₀]
          · simp [ht₀]
          · intro t _ hne
            have hnot : sched (u.1, t) ⟨k, hk_lt⟩ a ≠ some u.2 := fun h ↦ hne (huniq t t₀ h ht₀)
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ t₀) h
        rw [hrhs]
        cases hval : slotVal u.1 t₀ ⟨k, hk_lt⟩ a j with
        | none =>
          have hfind_none : (List.finRange m).find? (fun t ↦
              match (stAt (2 * k + 1) (a, j)).2.1 u.1 t with
              | some (y', _) => decide (y' = u.2)
              | none => false) = none := by
            rw [List.find?_eq_none]
            intro t _
            rw [hbuf t]
            by_cases htt : t = t₀
            · subst htt; simp [ht₀, hval]
            · have hne : sched (u.1, t) ⟨k, hk_lt⟩ a ≠ some u.2 := fun h ↦ htt (huniq t t₀ h ht₀)
              cases hst : sched (u.1, t) ⟨k, hk_lt⟩ a with
              | none => simp
              | some y' =>
                have hy' : y' ≠ u.2 := fun h ↦ hne (h ▸ hst)
                cases slotVal u.1 t ⟨k, hk_lt⟩ a j <;> simp [hy']
          simp [hfind_none]
        | some val =>
          have hfind_some : (List.finRange m).find? (fun t ↦
              match (stAt (2 * k + 1) (a, j)).2.1 u.1 t with
              | some (y', _) => decide (y' = u.2)
              | none => false) = some t₀ := by
            cases hfd : (List.finRange m).find? (fun t ↦
                match (stAt (2 * k + 1) (a, j)).2.1 u.1 t with
                | some (y', _) => decide (y' = u.2)
                | none => false) with
            | none =>
              have hall := List.find?_eq_none.mp hfd t₀ (List.mem_finRange t₀)
              rw [hbuf t₀, ht₀, hval] at hall
              simp at hall
            | some t₁ =>
              have ht₁ := List.find?_some hfd
              rw [hbuf t₁] at ht₁
              cases hst : sched (u.1, t₁) ⟨k, hk_lt⟩ a with
              | none => simp [hst] at ht₁
              | some y' =>
                rw [hst] at ht₁
                cases hv1 : slotVal u.1 t₁ ⟨k, hk_lt⟩ a j with
                | none => simp [hv1] at ht₁
                | some val1 =>
                  simp only [hv1, decide_eq_true_eq] at ht₁
                  have heq : t₁ = t₀ := huniq t₁ t₀ (ht₁ ▸ hst) ht₀
                  rw [heq]
          simp [hfind_some, hbuf t₀, ht₀, hval]
      · push Not at hex
        have hrhs : (∑ t : Fin m, if sched (u.1, t) ⟨k, hk_lt⟩ a = some u.2 then
            (match slotVal u.1 t ⟨k, hk_lt⟩ a j with | none => 0 | some val => {val}) else 0) =
            (0 : Multiset Payload) :=
          Finset.sum_eq_zero fun t _ ↦ by simp [hex t]
        rw [hrhs]
        have hfind_none : (List.finRange m).find? (fun t ↦
            match (stAt (2 * k + 1) (a, j)).2.1 u.1 t with
            | some (y', _) => decide (y' = u.2)
            | none => false) = none := by
          rw [List.find?_eq_none]
          intro t _
          rw [hbuf t]
          cases hst : sched (u.1, t) ⟨k, hk_lt⟩ a with
          | none => simp
          | some y' =>
            have hy' : y' ≠ u.2 := fun h ↦ hex t (h ▸ hst)
            cases slotVal u.1 t ⟨k, hk_lt⟩ a j <;> simp [hy']
        simp [hfind_none]
  have hrun : (rowBundleStage m C Payload).runClique st0 (2 * C) (x, y) =
      (stAt (2 * C) (x, y)).2.2 := wrapIterClique_run _ _ _ _ st0 (2 * C) (x, y)
  rw [hrun, (hinv C le_rfl (x, y)).2]
  congr 1
  have hfilt_all : (Finset.univ.filter fun c : Fin C ↦ c.val < C) = Finset.univ := by
    ext c; simp
  rw [hfilt_all]
  have hswap2 : (∑ c : Fin C, ∑ a : Fin m, ∑ t : Fin m,
      if sched (x, t) c a = some y then
        ∑ j : Fin m, match slotVal x t c a j with
          | none => (0 : Multiset Payload) | some val => {val}
      else (0 : Multiset Payload)) =
      ∑ t : Fin m, ∑ p : Fin C × Fin m,
        if sched (x, t) p.1 p.2 = some y then
          ∑ j : Fin m, match slotVal x t p.1 p.2 j with
            | none => (0 : Multiset Payload) | some val => {val}
        else (0 : Multiset Payload) := by
    trans (∑ t : Fin m, ∑ c : Fin C, ∑ a : Fin m,
      if sched (x, t) c a = some y then
        ∑ j : Fin m, match slotVal x t c a j with
          | none => (0 : Multiset Payload) | some val => {val}
      else (0 : Multiset Payload))
    · refine (Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm).trans Finset.sum_comm
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Fintype.sum_prod_type]
  rw [hswap2]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let q := qMat x t y
  let qL := (byDst (x, t) y).drop ((byDst (x, t) y).length % m)
  have hqL_len : qL.length = q * m := by
    dsimp only [qL, q]
    rw [List.length_drop, hq_eq x t y]
    have hdiv := Nat.div_add_mod (byDst (x, t) y).length m
    rw [mul_comm] at hdiv
    omega
  let S : Finset (Fin C × Fin m) := Finset.univ.filter fun p ↦ sched (x, t) p.1 p.2 = some y
  have hScard : S.card = q := by
    let eCm : Fin C × Fin m ≃ Fin (C * m) := finProdFinEquiv
    have h1 : S.card =
        (Finset.univ.filter fun d : Fin (C * m) ↦
          konigDecomp m (C * m) (qMat x) d t = some y).card := by
      refine Finset.card_bij (fun p _ ↦ eCm p) (fun p hp ↦ ?_) (fun a _ b _ h ↦ eCm.injective h)
        (fun d hd ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hp' := (Finset.mem_filter.mp hp).2
        dsimp only [sched] at hp'
        convert hp' using 2
        ext
        simp only [eCm, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
        ring
      · refine ⟨eCm.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eCm.apply_symm_apply d⟩
        have hd' := (Finset.mem_filter.mp hd).2
        have heq : eCm (eCm.symm d) = d := eCm.apply_symm_apply d
        have hval : (eCm.symm d).1.val * m + (eCm.symm d).2.val = d.val := by
          have h1 : (eCm (eCm.symm d)).val = d.val := congrArg Fin.val heq
          have h2 : (eCm (eCm.symm d)).val = (eCm.symm d).2.val + m * (eCm.symm d).1.val := rfl
          nlinarith
        dsimp only [sched]
        convert hd' using 2
        exact Fin.ext hval
    rw [h1, konigDecomp_card (hrow x) (hcol x) t y]
  rw [← Finset.sum_filter]
  let lin : Fin C × Fin m → ℕ := fun p ↦ p.1.val * m + p.2.val
  have hlin_inj : Function.Injective lin := by
    rintro ⟨c₁, a₁⟩ ⟨c₂, a₂⟩ h
    simp only [lin] at h
    have ha₁ := a₁.isLt; have ha₂ := a₂.isLt
    have hc : c₁.val = c₂.val := by
      have h1 := congrArg (· / m) h
      rw [mul_comm c₁.val m, mul_comm c₂.val m, Nat.mul_add_div hm, Nat.mul_add_div hm,
        Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂] at h1
      omega
    have ha : a₁.val = a₂.val := by rw [hc] at h; omega
    exact Prod.ext (Fin.ext hc) (Fin.ext ha)
  let rnk : Fin C × Fin m → ℕ := fun p ↦ (S.filter fun p' ↦ lin p' < lin p).card
  have hrnk_lt : ∀ p ∈ S, rnk p < q := by
    intro p hp
    have hsub : S.filter (fun p' ↦ lin p' < lin p) ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
      have hmem : p ∈ S.filter (fun p' ↦ lin p' < lin p) := heq.symm ▸ hp
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp hmem).2
    exact (Finset.card_lt_card hsub).trans_eq hScard
  have hrnk_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, rnk p₁ = rnk p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hne_l : lin p₁ ≠ lin p₂ := fun h ↦ hne (hlin_inj h)
    rcases lt_or_gt_of_ne hne_l with hlt | hgt
    · have hsub : S.filter (fun p' ↦ lin p' < lin p₁) ⊂ S.filter (fun p' ↦ lin p' < lin p₂) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p' hp' ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp').1,
            Nat.lt_trans (Finset.mem_filter.mp hp').2 hlt⟩, fun h ↦ ?_⟩
        have hmem : p₁ ∈ S.filter (fun p' ↦ lin p' < lin p₁) :=
          h.symm ▸ Finset.mem_filter.mpr ⟨hp₁, hlt⟩
        exact Nat.lt_irrefl _ (Finset.mem_filter.mp hmem).2
      exact (Finset.card_lt_card hsub).ne heq
    · have hsub : S.filter (fun p' ↦ lin p' < lin p₂) ⊂ S.filter (fun p' ↦ lin p' < lin p₁) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p' hp' ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp').1,
            Nat.lt_trans (Finset.mem_filter.mp hp').2 hgt⟩, fun h ↦ ?_⟩
        have hmem : p₂ ∈ S.filter (fun p' ↦ lin p' < lin p₂) :=
          h.symm ▸ Finset.mem_filter.mpr ⟨hp₂, hgt⟩
        exact Nat.lt_irrefl _ (Finset.mem_filter.mp hmem).2
      exact (Finset.card_lt_card hsub).ne heq.symm
  have hsum_q : (∑ p ∈ S, ∑ j : Fin m,
      match slotVal x t p.1 p.2 j with
        | none => (0 : Multiset Payload) | some val => {val}) =
      ∑ r : Fin q, ∑ j : Fin m,
        match qL[r.val * m + j.val]? with
          | none => (0 : Multiset Payload) | some val => {val} := by
    let f_bij : (p : Fin C × Fin m) → p ∈ S → Fin q := fun p hp ↦ ⟨rnk p, hrnk_lt p hp⟩
    have hf_inj : ∀ p₁ hp₁ p₂ hp₂, f_bij p₁ hp₁ = f_bij p₂ hp₂ → p₁ = p₂ := fun p₁ hp₁ p₂ hp₂ h ↦
      hrnk_inj p₁ hp₁ p₂ hp₂ (congrArg Fin.val h)
    have hf_surj : ∀ r : Fin q, ∃ p, ∃ hp : p ∈ S, f_bij p hp = r := by
      have hmap_card : (S.attach.image fun p ↦ f_bij p.1 p.2).card = q := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (hf_inj a.1 a.2 b.1 b.2 h)),
          Finset.card_attach, hScard]
      have hmap_eq : (S.attach.image fun p ↦ f_bij p.1 p.2) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hmap_card)
      intro r
      have hr : r ∈ S.attach.image fun p ↦ f_bij p.1 p.2 := hmap_eq.symm ▸ Finset.mem_univ r
      rcases Finset.mem_image.mp hr with ⟨⟨p, hp⟩, _, rfl⟩
      exact ⟨p, hp, rfl⟩
    refine Finset.sum_bij f_bij (fun _ _ ↦ Finset.mem_univ _) hf_inj
      (fun r _ ↦ hf_surj r) fun p hp ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsp : sched (x, t) p.1 p.2 = some y := (Finset.mem_filter.mp hp).2
    dsimp only [slotVal, f_bij, rnk, S, lin, qL]
    simp only [hsp]
    have hset : (Finset.univ.filter fun p' : Fin C × Fin m ↦
        (p'.1.val * m + p'.2.val < p.1.val * m + p.2.val) ∧ sched (x, t) p'.1 p'.2 = some y) =
        (Finset.univ.filter fun p' : Fin C × Fin m ↦ sched (x, t) p'.1 p'.2 = some y).filter
          (fun p' ↦ p'.1.val * m + p'.2.val < p.1.val * m + p.2.val) := by
      ext p'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [hset]
  rw [hsum_q]
  have hprod_sum : (∑ r : Fin q, ∑ j : Fin m,
      match qL[r.val * m + j.val]? with
        | none => (0 : Multiset Payload) | some val => {val}) =
      ∑ idx : Fin (q * m), match qL[idx.val]? with
        | none => (0 : Multiset Payload) | some val => {val} := by
    trans (∑ p : Fin q × Fin m,
      match qL[p.1.val * m + p.2.val]? with
        | none => (0 : Multiset Payload) | some val => {val})
    · exact (Fintype.sum_prod_type fun p : Fin q × Fin m ↦
        match qL[p.1.val * m + p.2.val]? with
          | none => (0 : Multiset Payload) | some val => {val}).symm
    · refine Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨r, j⟩ ↦ ?_
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      rw [add_comm, mul_comm]
  rw [hprod_sum]
  exact (multiset_ofList_eq_sum_getElem? qL hqL_len.le).symm

/-- State type of `routeWithinRows`. -/
abbrev RouteWithinRowsState (m C : ℕ) (Payload : Type u) :=
  List ((Fin m × Fin m) × Payload) ×
    (RowRemState m Payload ×
      (RowCountState m C Payload ×
        (RowSchedState m C Payload × RowBundleState m C Payload)))

/-- Message alphabet of `routeWithinRows`: `O(1)` words of `Fin (C * m + 1)`, `Fin m`, and
`Payload`. -/
abbrev RouteWithinRowsMsg (m C : ℕ) (Payload : Type u) :=
  Unit ⊕
    ((Option Payload ⊕ Option Payload) ⊕
      ((Fin (C * m + 1) ⊕ Fin (C * m + 1)) ⊕
        (Option (Fin m) ⊕ Option (Fin m × Payload))))

/-- Exact cardinality of the within-row routing message alphabet `RouteWithinRowsMsg`. -/
theorem card_routeWithinRowsMsg (m C : ℕ) {Payload : Type u} [Fintype Payload] :
    Fintype.card (RouteWithinRowsMsg m C Payload) =
      7 + 2 * (C * m) + m + (2 + m) * Fintype.card Payload := by
  simp only [RouteWithinRowsMsg, Fintype.card_sum, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_unit]
  ring

/-- Complete deterministic within-row routing protocol on `Fin m × Fin m` (`4 + 4 * C` rounds). -/
noncomputable def routeWithinRows (m C : ℕ) (hm : 0 < m) (Payload : Type u) :
    CongestedCliqueProtocol (Fin m × Fin m)
      (List ((Fin m × Fin m) × Payload))
      (RouteWithinRowsState m C Payload)
      (RouteWithinRowsMsg m C Payload)
      (List Payload) :=
  let pre := localClique (V := Fin m × Fin m)
    (fun u (msgs : List ((Fin m × Fin m) × Payload)) (y : Fin m) ↦
      (msgs.filter fun p ↦ decide (p.1 = (u.1, y))).map Prod.snd)
  seqClique pre 0 <|
    seqClique (rowRemStage m hm Payload) 2 <|
      seqClique (rowCountStage m C Payload) 2 <|
        seqClique (rowSchedStage m C hm Payload) (2 * C) <|
          rowBundleStage m C Payload

/-- **Within-row routing correctness (`4 + 4 * C` deterministic rounds)** on `Fin m × Fin m`. -/
theorem routeWithinRows_correct {m C : ℕ} (hm : 0 < m) {Payload : Type u}
    (msgs : (Fin m × Fin m) → List ((Fin m × Fin m) × Payload))
    (hsame : ∀ x t p, p ∈ msgs (x, t) → p.1.1 = x)
    (hsend : ∀ x t, (msgs (x, t)).length ≤ C * m * m)
    (hrecv : ∀ x y, (routedMultiset msgs (x, y)).card ≤ C * m * m) (x y : Fin m) :
    Multiset.ofList ((routeWithinRows m C hm Payload).runClique msgs (4 + 4 * C) (x, y)) =
      routedMultiset msgs (x, y) := by
  let byDst : (Fin m × Fin m) → Fin m → List Payload := fun u y' ↦
    ((msgs u).filter fun p ↦ decide (p.1 = (u.1, y'))).map Prod.snd
  have hbyDst_sum : ∀ x' t', ∑ y' : Fin m, (byDst (x', t') y').length = (msgs (x', t')).length := by
    intro x' t'
    have haux : ∀ L : List ((Fin m × Fin m) × Payload), (∀ p ∈ L, p.1.1 = x') →
        ∑ y' : Fin m, ((L.filter fun p ↦ decide (p.1 = (x', y'))).map Prod.snd).length =
          L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons p rest ih =>
        have hp1 : p.1.1 = x' := hL p (by simp)
        have hstep : ∀ y' : Fin m,
            (((p :: rest).filter fun q ↦ decide (q.1 = (x', y'))).map Prod.snd).length =
              (if y' = p.1.2 then 1 else 0) +
                ((rest.filter fun q ↦ decide (q.1 = (x', y'))).map Prod.snd).length := by
          intro y'
          rw [List.filter_cons]
          have hiff : p.1 = (x', y') ↔ y' = p.1.2 := by
            constructor
            · intro h; exact (congrArg Prod.snd h).symm
            · intro h; exact Prod.ext hp1 h.symm
          by_cases hy : y' = p.1.2
          · have h1 : p.1 = (x', y') := hiff.mpr hy
            rw [h1]
            simp only [hy, decide_true, ↓reduceIte, List.map_cons, List.length_cons]
            omega
          · have hne : p.1 ≠ (x', y') := fun h ↦ hy (hiff.mp h)
            simp only [hne, hy, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, ih (fun q hq ↦ hL q (by simp [hq]))]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, List.length_cons]
        omega
    exact haux (msgs (x', t')) (hsame x' t')
  have hrow : ∀ x' t', ∑ y' : Fin m, (byDst (x', t') y').length / m ≤ C * m := by
    intro x' t'
    have h1 : m * ∑ y' : Fin m, (byDst (x', t') y').length / m ≤ C * m * m := by
      calc m * ∑ y' : Fin m, (byDst (x', t') y').length / m
          = ∑ y' : Fin m, m * ((byDst (x', t') y').length / m) := Finset.mul_sum _ _ _
        _ ≤ ∑ y' : Fin m, (byDst (x', t') y').length :=
            Finset.sum_le_sum fun y' _ ↦ Nat.mul_div_le _ _
        _ = (msgs (x', t')).length := hbyDst_sum x' t'
        _ ≤ C * m * m := hsend x' t'
    have h2 : m * (∑ y' : Fin m, (byDst (x', t') y').length / m) ≤ m * (C * m) := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h1
    exact Nat.le_of_mul_le_mul_left h2 hm
  have hcol : ∀ x' y', ∑ t' : Fin m, (byDst (x', t') y').length / m ≤ C * m := by
    intro x' y'
    have hsum_card : ∑ t' : Fin m, (byDst (x', t') y').length =
        (routedMultiset msgs (x', y')).card := by
      rw [routedMultiset_eq_sum]
      rw [multiset_card_finset_sum, Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single x']
      · refine Finset.sum_congr rfl fun t' _ ↦ ?_
        simp [byDst]
      · intro x'' _ hne
        refine Finset.sum_eq_zero fun t' _ ↦ ?_
        simp only [Multiset.coe_card, List.length_map, List.length_eq_zero_iff,
          List.filter_eq_nil_iff, decide_eq_true_eq]
        intro p hp heq
        exact hne ((hsame x'' t' p hp).symm.trans (congrArg Prod.fst heq))
      · intro h; exact absurd (Finset.mem_univ x') h
    have h1 : m * ∑ t' : Fin m, (byDst (x', t') y').length / m ≤ C * m * m := by
      calc m * ∑ t' : Fin m, (byDst (x', t') y').length / m
          = ∑ t' : Fin m, m * ((byDst (x', t') y').length / m) := Finset.mul_sum _ _ _
        _ ≤ ∑ t' : Fin m, (byDst (x', t') y').length :=
            Finset.sum_le_sum fun t' _ ↦ Nat.mul_div_le _ _
        _ = (routedMultiset msgs (x', y')).card := hsum_card
        _ ≤ C * m * m := hrecv x' y'
    have h2 : m * (∑ t' : Fin m, (byDst (x', t') y').length / m) ≤ m * (C * m) := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h1
    exact Nat.le_of_mul_le_mul_left h2 hm
  have hq_le : ∀ x' t' y', (byDst (x', t') y').length / m ≤ C * m := fun x' t' y' ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y')).trans (hrow x' t')
  have hrounds : 4 + 4 * C = 0 + (2 + (2 + (2 * C + 2 * C))) := by omega
  rw [hrounds]
  dsimp only [routeWithinRows]
  rw [seqClique_run, seqClique_run, seqClique_run, seqClique_run]
  have hpre : (localClique (V := Fin m × Fin m)
      (fun u (msgs : List ((Fin m × Fin m) × Payload)) (y' : Fin m) ↦
        (msgs.filter fun p ↦ decide (p.1 = (u.1, y'))).map Prod.snd)).runClique msgs 0 = byDst := by
    funext u y'
    exact congrFun (localClique_run _ msgs u) y'
  rw [hpre]
  let out1 := (rowRemStage m hm Payload).runClique byDst 2
  have hout1 : ∀ x' y', (out1 (x', y')).1 = byDst (x', y') ∧
      Multiset.ofList (out1 (x', y')).2 =
        ∑ t : Fin m, Multiset.ofList ((byDst (x', t) y').take ((byDst (x', t) y').length % m)) :=
    fun x' y' ↦ rowRemStage_correct hm byDst x' y'
  let out2 := (rowCountStage m C Payload).runClique out1 2
  have hout2 : ∀ x' t', (out2 (x', t')).1 = out1 (x', t') ∧
      ∀ t'' y', (out2 (x', t')).2 t'' y' = (byDst (x', t'') y').length / m := by
    intro x' t'
    have hq' : ∀ x'' t'' y'', ((out1 (x'', t'')).1 y'').length / m ≤ C * m := by
      intro x'' t'' y''; rw [(hout1 x'' t'').1]; exact hq_le x'' t'' y''
    obtain ⟨h1, h2⟩ := rowCountStage_correct out1 hq' x' t'
    refine ⟨h1, fun t'' y' ↦ ?_⟩
    rw [h2 t'' y', (hout1 x' t'').1]
  let out3 := (rowSchedStage m C hm Payload).runClique out2 (2 * C)
  have hout3_eq : out3 = fun u ↦ ((byDst u, (out1 u).2), fun c a ↦
      konigDecomp m (C * m) (fun t' y' ↦ (byDst (u.1, t') y').length / m)
        ⟨c.val * m + a.val, by
          have ha := a.isLt; have hc := c.isLt
          calc c.val * m + a.val < c.val * m + m := Nat.add_lt_add_left ha _
            _ = (c.val + 1) * m := by ring
            _ ≤ C * m := Nat.mul_le_mul_right m hc⟩ u.2) := by
    funext ⟨x', t'⟩
    obtain ⟨h1, h2⟩ := rowSchedStage_correct hm out2 x' t'
    refine Prod.ext ?_ ?_
    · rw [h1, (hout2 x' t').1]
      exact Prod.ext (hout1 x' t').1 rfl
    · funext c a
      rw [h2 c a]
      have hqmat_eq : (out2 (x', ⟨0, hm⟩)).2 = fun t'' y' ↦ (byDst (x', t'') y').length / m := by
        funext t'' y'; exact (hout2 x' ⟨0, hm⟩).2 t'' y'
      rw [hqmat_eq]
  change Multiset.ofList ((rowBundleStage m C Payload).runClique out3 (2 * C) (x, y)) = _
  rw [hout3_eq]
  rw [rowBundleStage_correct hm byDst (fun u ↦ (out1 u).2)
    (fun x' t' y' ↦ (byDst (x', t') y').length / m) (fun _ _ _ ↦ rfl) hrow hcol x y]
  rw [(hout1 x y).2, ← Finset.sum_add_distrib]
  have hre : ∀ t : Fin m,
      Multiset.ofList ((byDst (x, t) y).take ((byDst (x, t) y).length % m)) +
        Multiset.ofList ((byDst (x, t) y).drop ((byDst (x, t) y).length % m)) =
      Multiset.ofList (byDst (x, t) y) := fun t ↦ by
    rw [Multiset.coe_add, List.take_append_drop]
  simp_rw [hre]
  rw [routedMultiset_eq_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single x]
  · intro x' _ hne
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hnil : ((msgs (x', t)).filter fun p ↦ decide (p.1 = (x, y))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [decide_eq_true_eq]
      intro heq
      exact hne ((hsame x' t p hp).symm.trans (congrArg Prod.fst heq))
    simp [hnil]
  · intro h; exact absurd (Finset.mem_univ x) h

end Papers.arxiv_1911_07154

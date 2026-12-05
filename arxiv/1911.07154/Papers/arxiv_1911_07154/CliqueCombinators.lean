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

public import Papers.arxiv_1911_07154.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Congested Clique Combinators, Kőnig Edge Coloring, and Multiset Helpers

This module provides composable Congested Clique protocol combinators (`localClique`,
`oneRoundClique`, `wrapIterClique`, `iterClique`, `seqClique`, `conjClique`, `carryClique`,
`embedClique`), Kőnig's edge coloring decomposition for bounded-degree integer matrices via Hall's
Marriage Theorem, and multiset/list-chunk lemmas supporting Lenzen's routing algorithm
(`main.tex:175-176`) in Yasamin Nazari, *Sparse Hopsets in Congested Clique* (`arXiv:1911.07154`).

## Main definitions

* `localClique`, `oneRoundClique`, `wrapIterClique`, `iterClique`, `seqClique`, `conjClique`,
  `carryClique`, and `embedClique`: composable `CongestedCliqueProtocol` combinators.
* `konigDecomp`: deterministic matching decomposition of an `m × m` integer matrix with row and
  column sums at most `D`.
* `routedMultiset`: exact multiset of payloads addressed to receiver `v` across all senders.

## Main results

* `konig_matrix_decomp`: every `m × m` nonnegative integer matrix with row and column sums at
  most `D` decomposes into `D` partial matchings.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1911_07154

universe u

/-! ### Composable Congested Clique Combinators -/

/-- A 0-round local computation `CongestedCliqueProtocol`. -/
@[expose, simps]
def localClique {V I O : Type*} (f : V → I → O) : CongestedCliqueProtocol V I I Unit O where
  init _ x := x
  send _ _ _ _ := ()
  recv _ _ st _ := st
  output := f

/-- Exact 0-round semantics of `localClique`. -/
theorem localClique_run {V I O : Type*} (f : V → I → O) (x : V → I) (u : V) :
    (localClique f).runClique x 0 u = f u (x u) := by
  rw [CongestedCliqueProtocol.runClique_eq, CongestProtocol.run_eq, CongestProtocol.state_zero]
  rfl

/-- A single-round `CongestedCliqueProtocol` where node `u` sends `msg u (x u) v` to every node
`v` (including its own local copy at `w = u`) and computes `upd u (x u) (fun w ↦ msg w (x w) u)`.
-/
@[expose, simps]
def oneRoundClique {V I M O : Type*} [DecidableEq V]
    (msg : V → I → V → M) (upd : V → I → (V → M) → O) :
    CongestedCliqueProtocol V I (I × Option O) M O where
  init _ x := (x, none)
  send _ u st v := msg u st.1 v
  recv _ u st inbox :=
    (st.1, some (upd u st.1 fun w ↦
      if w = u then msg u st.1 u else (inbox w).getD (msg u st.1 u)))
  output u st := st.2.getD (upd u st.1 fun _ ↦ msg u st.1 u)

/-- Exact 1-round semantics of `oneRoundClique` on the complete communication network `⊤`. -/
theorem oneRoundClique_run {V I M O : Type*} [DecidableEq V]
    (msg : V → I → V → M) (upd : V → I → (V → M) → O) (x : V → I) (u : V) :
    (oneRoundClique msg upd).runClique x 1 u = upd u (x u) (fun w ↦ msg w (x w) u) := by
  classical
  rw [CongestedCliqueProtocol.runClique_eq, CongestProtocol.run_eq, CongestProtocol.state_succ,
    CongestProtocol.state_zero]
  simp only [oneRoundClique_init, oneRoundClique_send, oneRoundClique_recv, oneRoundClique_output,
    Option.getD_some]
  congr 1
  funext w
  by_cases hwu : w = u
  · subst hwu; simp
  · have hadj : (⊤ : SimpleGraph V).Adj u w := Ne.symm hwu
    simp [hwu, hadj]

/-- A multi-round `CongestedCliqueProtocol` with custom initialization `initFn`, round-dependent
message/update functions with self-message inclusion, and output extractor `outFn`. -/
@[expose, simps]
def wrapIterClique {V I S M O : Type*} [DecidableEq V]
    (initFn : V → I → S) (msg : ℕ → V → S → V → M)
    (upd : ℕ → V → S → (V → M) → S) (outFn : V → S → O) :
    CongestedCliqueProtocol V I S M O where
  init := initFn
  send := msg
  recv r u st inbox :=
    upd r u st fun w ↦ if w = u then msg r u st u else (inbox w).getD (msg r u st u)
  output := outFn

/-- Initial state of `wrapIterClique`. -/
theorem wrapIterClique_state_zero {V I S M O : Type*} [DecidableEq V]
    (initFn : V → I → S) (msg : ℕ → V → S → V → M)
    (upd : ℕ → V → S → (V → M) → S) (outFn : V → S → O) (x : V → I) (u : V) :
    (wrapIterClique initFn msg upd outFn).state ⊤ x 0 u = initFn u (x u) := by
  rw [CongestProtocol.state_zero]; rfl

/-- One-round state transition of `wrapIterClique` with self-message inclusion. -/
theorem wrapIterClique_state_succ {V I S M O : Type*} [DecidableEq V]
    (initFn : V → I → S) (msg : ℕ → V → S → V → M)
    (upd : ℕ → V → S → (V → M) → S) (outFn : V → S → O) (x : V → I) (r : ℕ) (u : V) :
    (wrapIterClique initFn msg upd outFn).state ⊤ x (r + 1) u =
      upd r u ((wrapIterClique initFn msg upd outFn).state ⊤ x r u)
        (fun w ↦ msg r w ((wrapIterClique initFn msg upd outFn).state ⊤ x r w) u) := by
  classical
  rw [CongestProtocol.state_succ]
  simp only [wrapIterClique_recv, wrapIterClique_send]
  congr 1
  funext w
  by_cases hwu : w = u
  · subst hwu; simp
  · have hadj : (⊤ : SimpleGraph V).Adj u w := Ne.symm hwu
    simp [hwu, hadj]

/-- Output extraction for `wrapIterClique`. -/
theorem wrapIterClique_run {V I S M O : Type*} [DecidableEq V]
    (initFn : V → I → S) (msg : ℕ → V → S → V → M)
    (upd : ℕ → V → S → (V → M) → S) (outFn : V → S → O) (x : V → I) (r : ℕ) (u : V) :
    (wrapIterClique initFn msg upd outFn).runClique x r u =
      outFn u ((wrapIterClique initFn msg upd outFn).state ⊤ x r u) := by
  rw [CongestedCliqueProtocol.runClique_eq, CongestProtocol.run_eq]; rfl

/-- A homogeneous multi-round `CongestedCliqueProtocol` iterating round-dependent message and
update functions with self-message inclusion. -/
@[expose]
def iterClique {V S M : Type*} [DecidableEq V]
    (msg : ℕ → V → S → V → M) (upd : ℕ → V → S → (V → M) → S) :
    CongestedCliqueProtocol V S S M S :=
  wrapIterClique (fun _ x ↦ x) msg upd (fun _ st ↦ st)

/-- Initial state of `iterClique`. -/
theorem iterClique_state_zero {V S M : Type*} [DecidableEq V]
    (msg : ℕ → V → S → V → M) (upd : ℕ → V → S → (V → M) → S) (x : V → S) (u : V) :
    (iterClique msg upd).state ⊤ x 0 u = x u :=
  wrapIterClique_state_zero _ msg upd _ x u

/-- One-round state transition of `iterClique`. -/
theorem iterClique_state_succ {V S M : Type*} [DecidableEq V]
    (msg : ℕ → V → S → V → M) (upd : ℕ → V → S → (V → M) → S) (x : V → S) (r : ℕ) (u : V) :
    (iterClique msg upd).state ⊤ x (r + 1) u =
      upd r u ((iterClique msg upd).state ⊤ x r u)
        (fun w ↦ msg r w ((iterClique msg upd).state ⊤ x r w) u) :=
  wrapIterClique_state_succ _ msg upd _ x r u

/-- Output of `iterClique` equals its state. -/
theorem iterClique_run {V S M : Type*} [DecidableEq V]
    (msg : ℕ → V → S → V → M) (upd : ℕ → V → S → (V → M) → S) (x : V → S) (r : ℕ) (u : V) :
    (iterClique msg upd).runClique x r u = (iterClique msg upd).state ⊤ x r u :=
  wrapIterClique_run _ msg upd _ x r u

/-- Sequential composition of two `CongestedCliqueProtocol`s. -/
@[expose]
def seqClique {V I S₁ M₁ O₁ S₂ M₂ O₂ : Type*}
    (A : CongestedCliqueProtocol V I S₁ M₁ O₁) (t : ℕ)
    (B : CongestedCliqueProtocol V O₁ S₂ M₂ O₂) :
    CongestedCliqueProtocol V I (S₁ × S₂) (M₁ ⊕ M₂) O₂ :=
  A.seq t B

/-- Sequential composition semantics on the complete network `⊤`. -/
theorem seqClique_run {V I S₁ M₁ O₁ S₂ M₂ O₂ : Type*}
    (A : CongestedCliqueProtocol V I S₁ M₁ O₁) (t : ℕ)
    (B : CongestedCliqueProtocol V O₁ S₂ M₂ O₂) (x : V → I) (r : ℕ) (u : V) :
    (seqClique A t B).runClique x (t + r) u = B.runClique (A.runClique x t) r u := by
  rw [CongestedCliqueProtocol.runClique_eq, CongestedCliqueProtocol.runClique_eq]
  have h : A.runClique x t = A.run (⊤ : SimpleGraph V) x t := by
    funext w; exact CongestedCliqueProtocol.runClique_eq A x t w
  rw [h]
  exact CongestProtocol.seq_run A t B ⊤ x r u

/-- Conjugate a `CongestedCliqueProtocol` across a vertex bijection `e : V₁ ≃ V₂`, preserving the
exact round count and message alphabet `M`. -/
@[expose, simps]
def conjClique {V₁ V₂ I S M O : Type*} (e : V₁ ≃ V₂)
    (P : CongestedCliqueProtocol V₁ I S M O) : CongestedCliqueProtocol V₂ I S M O where
  init u x := P.init (e.symm u) x
  send r u st v := P.send r (e.symm u) st (e.symm v)
  recv r u st inbox := P.recv r (e.symm u) st (fun w ↦ inbox (e w))
  output u st := P.output (e.symm u) st

/-- Exact semantics of `conjClique`. -/
theorem conjClique_run {V₁ V₂ I S M O : Type*} (e : V₁ ≃ V₂)
    (P : CongestedCliqueProtocol V₁ I S M O) (x : V₂ → I) (r : ℕ) (u : V₂) :
    (conjClique e P).runClique x r u = P.runClique (fun v ↦ x (e v)) r (e.symm u) := by
  classical
  suffices h : ∀ (r : ℕ) (u : V₂),
      (conjClique e P).state ⊤ x r u = P.state ⊤ (fun v ↦ x (e v)) r (e.symm u) by
    rw [CongestedCliqueProtocol.runClique_eq, CongestedCliqueProtocol.runClique_eq,
      CongestProtocol.run_eq, CongestProtocol.run_eq, conjClique_output, h r u]
  intro r
  induction r with
  | zero =>
    intro u
    rw [CongestProtocol.state_zero, CongestProtocol.state_zero]
    simp [conjClique_init]
  | succ r ih =>
    intro u
    rw [CongestProtocol.state_succ, CongestProtocol.state_succ]
    simp only [conjClique_recv, conjClique_send, ih u]
    congr 1
    funext w
    have hiff : (⊤ : SimpleGraph V₂).Adj u (e w) ↔ (⊤ : SimpleGraph V₁).Adj (e.symm u) w := by
      simp only [SimpleGraph.top_adj]
      constructor
      · intro h h1; exact h (by rw [← h1, e.apply_symm_apply])
      · intro h h1; exact h (by rw [h1, e.symm_apply_apply])
    by_cases hadj : (⊤ : SimpleGraph V₁).Adj (e.symm u) w
    · have hadj' : (⊤ : SimpleGraph V₂).Adj u (e w) := hiff.mpr hadj
      simp [hadj, hadj', ih (e w)]
    · have hadj' : ¬ (⊤ : SimpleGraph V₂).Adj u (e w) := fun h ↦ hadj (hiff.mp h)
      simp [hadj, hadj']

/-- Run a sub-protocol `P` on a projected input `proj u a` while carrying the original local value
`a` unchanged in state, combining `a` with `P`'s output at the end. -/
@[expose, simps]
def carryClique {V A B S M O O' : Type*}
    (proj : V → A → B) (P : CongestedCliqueProtocol V B S M O) (comb : V → A → O → O') :
    CongestedCliqueProtocol V A (A × S) M O' where
  init u a := (a, P.init u (proj u a))
  send r u st v := P.send r u st.2 v
  recv r u st inbox := (st.1, P.recv r u st.2 inbox)
  output u st := comb u st.1 (P.output u st.2)

/-- Exact semantics of `carryClique`. -/
theorem carryClique_run {V A B S M O O' : Type*}
    (proj : V → A → B) (P : CongestedCliqueProtocol V B S M O) (comb : V → A → O → O')
    (x : V → A) (r : ℕ) (u : V) :
    (carryClique proj P comb).runClique x r u =
      comb u (x u) (P.runClique (fun v ↦ proj v (x v)) r u) := by
  classical
  suffices h : ∀ r u,
      (carryClique proj P comb).state ⊤ x r u = (x u, P.state ⊤ (fun v ↦ proj v (x v)) r u) by
    rw [CongestedCliqueProtocol.runClique_eq, CongestedCliqueProtocol.runClique_eq,
      CongestProtocol.run_eq, CongestProtocol.run_eq, h r u]
    rfl
  intro r
  induction r with
  | zero =>
    intro u
    rw [CongestProtocol.state_zero, CongestProtocol.state_zero]
    rfl
  | succ r ih =>
    intro u
    rw [CongestProtocol.state_succ, CongestProtocol.state_succ]
    simp only [carryClique_recv, carryClique_send, ih u]
    congr 1
    congr 1
    funext w
    split_ifs <;> simp [ih w]

/-- Simulate a `CongestedCliqueProtocol` on an embedded sub-clique `f : W → V` (with partial
inverse `inv : V → Option W`), keeping non-members idle with output `dfltOut`. -/
@[expose, simps]
def embedClique {V W I S M O : Type*}
    (f : W → V) (inv : V → Option W) (dfltOut : O)
    (P : CongestedCliqueProtocol W I S M O) :
    CongestedCliqueProtocol V I (Option S) (Option M) O where
  init u x := match inv u with | none => none | some w => some (P.init w x)
  send r u st v :=
    match inv u, st, inv v with
    | some w, some s, some w' => some (P.send r w s w')
    | _, _, _ => none
  recv r u st inbox :=
    match inv u, st with
    | some w, some s => some (P.recv r w s fun w' ↦ (inbox (f w')).join)
    | _, _ => none
  output u st :=
    match inv u, st with
    | some w, some s => P.output w s
    | _, _ => dfltOut

/-- Exact semantics of `embedClique` on both embedded members and non-members. -/
theorem embedClique_run {V W I S M O : Type*}
    (f : W → V) (inv : V → Option W) (dfltOut : O)
    (hinv_f : ∀ w, inv (f w) = some w)
    (hf_inj : Function.Injective f)
    (P : CongestedCliqueProtocol W I S M O) (x : V → I) (r : ℕ) :
    (∀ w : W, (embedClique f inv dfltOut P).runClique x r (f w) =
      P.runClique (fun w' ↦ x (f w')) r w) ∧
    (∀ u : V, inv u = none → (embedClique f inv dfltOut P).runClique x r u = dfltOut) := by
  classical
  have hst : ∀ r,
      (∀ w : W, (embedClique f inv dfltOut P).state ⊤ x r (f w) =
        some (P.state ⊤ (fun w' ↦ x (f w')) r w)) ∧
      (∀ u : V, inv u = none → (embedClique f inv dfltOut P).state ⊤ x r u = none) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun w ↦ ?_, fun u hu ↦ ?_⟩
      · rw [CongestProtocol.state_zero, CongestProtocol.state_zero]
        simp [embedClique_init, hinv_f w]
      · rw [CongestProtocol.state_zero]
        simp [embedClique_init, hu]
    | succ r ih =>
      refine ⟨fun w ↦ ?_, fun u hu ↦ ?_⟩
      · rw [CongestProtocol.state_succ, CongestProtocol.state_succ]
        simp only [embedClique_recv, embedClique_send, hinv_f w, ih.1 w]
        congr 1
        congr 1
        funext w'
        have hiff : (⊤ : SimpleGraph V).Adj (f w) (f w') ↔ (⊤ : SimpleGraph W).Adj w w' := by
          simp only [SimpleGraph.top_adj]
          exact ⟨fun h h1 ↦ h (congrArg f h1), fun h h1 ↦ h (hf_inj h1)⟩
        by_cases hadj : (⊤ : SimpleGraph W).Adj w w'
        · have hadj' : (⊤ : SimpleGraph V).Adj (f w) (f w') := hiff.mpr hadj
          simp [hadj, hadj', hinv_f w', ih.1 w']
        · have hadj' : ¬ (⊤ : SimpleGraph V).Adj (f w) (f w') := fun h ↦ hadj (hiff.mp h)
          simp [hadj, hadj']
      · rw [CongestProtocol.state_succ]
        simp [embedClique_recv, hu, ih.2 u hu]
  refine ⟨fun w ↦ ?_, fun u hu ↦ ?_⟩
  · rw [CongestedCliqueProtocol.runClique_eq, CongestedCliqueProtocol.runClique_eq,
      CongestProtocol.run_eq, CongestProtocol.run_eq, (hst r).1 w]
    simp [embedClique_output, hinv_f w]
  · rw [CongestedCliqueProtocol.runClique_eq, CongestProtocol.run_eq, (hst r).2 u hu]
    simp [embedClique_output, hu]

/-! ### Kőnig Edge Coloring for Bounded-Degree Integer Matrices -/

private theorem pad_matrix_regular {m D : ℕ} (q : Fin m → Fin m → ℕ)
    (hrow : ∀ x : Fin m, ∑ y : Fin m, q x y ≤ D)
    (hcol : ∀ y : Fin m, ∑ x : Fin m, q x y ≤ D) :
    ∃ q' : Fin m → Fin m → ℕ,
      (∀ x y, q x y ≤ q' x y) ∧
      (∀ x : Fin m, ∑ y : Fin m, q' x y = D) ∧
      (∀ y : Fin m, ∑ x : Fin m, q' x y = D) := by
  have haux : ∀ k : ℕ, ∀ q : Fin m → Fin m → ℕ,
      (∀ x : Fin m, ∑ y : Fin m, q x y ≤ D) →
      (∀ y : Fin m, ∑ x : Fin m, q x y ≤ D) →
      D * m - ∑ x : Fin m, ∑ y : Fin m, q x y = k →
      ∃ q' : Fin m → Fin m → ℕ,
        (∀ x y, q x y ≤ q' x y) ∧
        (∀ x : Fin m, ∑ y : Fin m, q' x y = D) ∧
        (∀ y : Fin m, ∑ x : Fin m, q' x y = D) := by
    intro k
    induction k with
    | zero =>
      intro q hrow hcol hzero
      have htot_le : ∑ x : Fin m, ∑ y : Fin m, q x y ≤ D * m := by
        calc ∑ x : Fin m, ∑ y : Fin m, q x y
            ≤ ∑ _x : Fin m, D := Finset.sum_le_sum fun x _ ↦ hrow x
          _ = D * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              mul_comm]
      have htot : ∑ x : Fin m, ∑ y : Fin m, q x y = D * m := by omega
      have hrow_eq : ∀ x : Fin m, ∑ y : Fin m, q x y = D := by
        intro x
        by_contra hne
        have hlt : ∑ y : Fin m, q x y < D := lt_of_le_of_ne (hrow x) hne
        have hsum_lt : ∑ x' : Fin m, ∑ y : Fin m, q x' y < ∑ _x' : Fin m, D :=
          Finset.sum_lt_sum (fun x' _ ↦ hrow x') ⟨x, Finset.mem_univ x, hlt⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum_lt
        omega
      have hcol_eq : ∀ y : Fin m, ∑ x : Fin m, q x y = D := by
        intro y
        by_contra hne
        have hlt : ∑ x : Fin m, q x y < D := lt_of_le_of_ne (hcol y) hne
        have hsum_lt : ∑ y' : Fin m, ∑ x : Fin m, q x y' < ∑ _y' : Fin m, D :=
          Finset.sum_lt_sum (fun y' _ ↦ hcol y') ⟨y, Finset.mem_univ y, hlt⟩
        rw [Finset.sum_comm] at hsum_lt
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum_lt
        omega
      exact ⟨q, fun _ _ ↦ le_rfl, hrow_eq, hcol_eq⟩
    | succ k ih =>
      intro q hrow hcol hdef
      have htot_lt : ∑ x : Fin m, ∑ y : Fin m, q x y < D * m := by omega
      have hex_row : ∃ x₀ : Fin m, ∑ y : Fin m, q x₀ y < D := by
        by_contra hall
        push Not at hall
        have hge : D * m ≤ ∑ x : Fin m, ∑ y : Fin m, q x y := by
          calc D * m = ∑ _x : Fin m, D := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
            _ ≤ ∑ x : Fin m, ∑ y : Fin m, q x y := Finset.sum_le_sum fun x _ ↦ hall x
        omega
      have hex_col : ∃ y₀ : Fin m, ∑ x : Fin m, q x y₀ < D := by
        by_contra hall
        push Not at hall
        have hge : D * m ≤ ∑ y : Fin m, ∑ x : Fin m, q x y := by
          calc D * m = ∑ _y : Fin m, D := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
            _ ≤ ∑ y : Fin m, ∑ x : Fin m, q x y := Finset.sum_le_sum fun y _ ↦ hall y
        rw [Finset.sum_comm] at hge
        omega
      obtain ⟨x₀, hx₀⟩ := hex_row
      obtain ⟨y₀, hy₀⟩ := hex_col
      let q₁ : Fin m → Fin m → ℕ := fun x y ↦ if x = x₀ ∧ y = y₀ then q x y + 1 else q x y
      have hx₀_sum : ∑ y : Fin m, q₁ x₀ y = (∑ y : Fin m, q x₀ y) + 1 := by
        have hL := (Finset.add_sum_erase Finset.univ (fun y ↦ q₁ x₀ y) (Finset.mem_univ y₀)).symm
        have hR := (Finset.add_sum_erase Finset.univ (fun y ↦ q x₀ y) (Finset.mem_univ y₀)).symm
        have hr : ∑ y ∈ Finset.univ.erase y₀, q₁ x₀ y = ∑ y ∈ Finset.univ.erase y₀, q x₀ y :=
          Finset.sum_congr rfl fun y hy ↦ by
            have hne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
            simp [q₁, hne]
        rw [hL, hR, hr]
        simp only [q₁, and_self, ↓reduceIte]
        omega
      have hrow₁ : ∀ x : Fin m, ∑ y : Fin m, q₁ x y ≤ D := by
        intro x
        by_cases hx : x = x₀
        · subst hx; omega
        · have hsum : ∑ y : Fin m, q₁ x y = ∑ y : Fin m, q x y :=
            Finset.sum_congr rfl fun y _ ↦ by simp [q₁, hx]
          rw [hsum]; exact hrow x
      have hcol₁ : ∀ y : Fin m, ∑ x : Fin m, q₁ x y ≤ D := by
        intro y
        by_cases hy : y = y₀
        · subst hy
          have hL := (Finset.add_sum_erase Finset.univ (fun x ↦ q₁ x y) (Finset.mem_univ x₀)).symm
          have hR := (Finset.add_sum_erase Finset.univ (fun x ↦ q x y) (Finset.mem_univ x₀)).symm
          have hrest : ∑ x ∈ Finset.univ.erase x₀, q₁ x y =
              ∑ x ∈ Finset.univ.erase x₀, q x y :=
            Finset.sum_congr rfl fun x hx ↦ by
              have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
              simp [q₁, hne]
          have hsum : ∑ x : Fin m, q₁ x y = (∑ x : Fin m, q x y) + 1 := by
            rw [hL, hR, hrest]; simp only [q₁, and_self, ↓reduceIte]; omega
          omega
        · have hsum : ∑ x : Fin m, q₁ x y = ∑ x : Fin m, q x y :=
            Finset.sum_congr rfl fun x _ ↦ by simp [q₁, hy]
          rw [hsum]; exact hcol y
      have htot₁ : ∑ x : Fin m, ∑ y : Fin m, q₁ x y = (∑ x : Fin m, ∑ y : Fin m, q x y) + 1 := by
        have hL := (Finset.add_sum_erase Finset.univ (fun x ↦ ∑ y : Fin m, q₁ x y)
          (Finset.mem_univ x₀)).symm
        have hR := (Finset.add_sum_erase Finset.univ (fun x ↦ ∑ y : Fin m, q x y)
          (Finset.mem_univ x₀)).symm
        have hrest : ∑ x ∈ Finset.univ.erase x₀, ∑ y : Fin m, q₁ x y =
            ∑ x ∈ Finset.univ.erase x₀, ∑ y : Fin m, q x y :=
          Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ by
            have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
            simp [q₁, hne]
        rw [hL, hR, hrest, hx₀_sum]; omega
      obtain ⟨q', hge, hr', hc'⟩ := ih q₁ hrow₁ hcol₁ (by omega)
      refine ⟨q', fun x y ↦ le_trans ?_ (hge x y), hr', hc'⟩
      dsimp only [q₁]; split_ifs <;> omega
  exact haux (D * m - ∑ x : Fin m, ∑ y : Fin m, q x y) q hrow hcol rfl

private theorem finset_filter_rank_lt_card {α : Type*} [LinearOrder α] (S : Finset α)
    {q : ℕ} (hq : q ≤ S.card) :
    (S.filter fun c ↦ (S.filter fun c' ↦ c' < c).card < q).card = q := by
  let rnk : α → ℕ := fun c ↦ (S.filter fun c' ↦ c' < c).card
  have hrnk_lt : ∀ c ∈ S, rnk c < S.card := by
    intro c hc
    have hsub : S.filter (fun c' ↦ c' < c) ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
      have hmem : c ∈ S.filter (fun c' ↦ c' < c) := heq.symm ▸ hc
      exact lt_irrefl c (Finset.mem_filter.mp hmem).2
    exact Finset.card_lt_card hsub
  have hrnk_inj : Set.InjOn rnk (S : Set α) := by
    intro a ha b hb heq
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hsub : S.filter (fun c' ↦ c' < a) ⊂ S.filter (fun c' ↦ c' < b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun c' hc' ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc').1,
            lt_trans (Finset.mem_filter.mp hc').2 hlt⟩, fun h ↦ ?_⟩
        have hmem : a ∈ S.filter (fun c' ↦ c' < a) :=
          h.symm ▸ Finset.mem_filter.mpr ⟨ha, hlt⟩
        exact lt_irrefl a (Finset.mem_filter.mp hmem).2
      exact absurd heq (Finset.card_lt_card hsub).ne
    · rfl
    · have hsub : S.filter (fun c' ↦ c' < b) ⊂ S.filter (fun c' ↦ c' < a) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun c' hc' ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc').1,
            lt_trans (Finset.mem_filter.mp hc').2 hgt⟩, fun h ↦ ?_⟩
        have hmem : b ∈ S.filter (fun c' ↦ c' < b) :=
          h.symm ▸ Finset.mem_filter.mpr ⟨hb, hgt⟩
        exact lt_irrefl b (Finset.mem_filter.mp hmem).2
      exact absurd heq.symm (Finset.card_lt_card hsub).ne
  have himg : S.image rnk = Finset.range S.card := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨c, hc, rfl⟩
      exact Finset.mem_range.mpr (hrnk_lt c hc)
    · rw [Finset.card_range, Finset.card_image_of_injOn hrnk_inj]
  have hbij : (S.filter fun c ↦ rnk c < q).card = (Finset.range q).card := by
    refine Finset.card_bij (fun c _ ↦ rnk c) (fun c hc ↦ ?_) (fun a ha b hb h ↦ ?_) (fun k hk ↦ ?_)
    · exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
    · exact hrnk_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h
    · have hklt : k < q := Finset.mem_range.mp hk
      have hkS : k ∈ S.image rnk := himg.symm ▸ Finset.mem_range.mpr (Nat.lt_of_lt_of_le hklt hq)
      rcases Finset.mem_image.mp hkS with ⟨c, hc, hrc⟩
      exact ⟨c, Finset.mem_filter.mpr ⟨hc, hrc.symm ▸ hklt⟩, hrc⟩
  simpa only [Finset.card_range] using hbij

private theorem konig_regular_decomp {m : ℕ} (D : ℕ) (q : Fin m → Fin m → ℕ)
    (hrow : ∀ x : Fin m, ∑ y : Fin m, q x y = D)
    (hcol : ∀ y : Fin m, ∑ x : Fin m, q x y = D) :
    ∃ f : Fin D → Fin m → Fin m,
      (∀ c : Fin D, Function.Injective (f c)) ∧
      (∀ x y : Fin m, (Finset.univ.filter fun c : Fin D ↦ f c x = y).card = q x y) := by
  induction D generalizing q with
  | zero =>
    refine ⟨fun c ↦ c.elim0, fun c ↦ c.elim0, fun x y ↦ ?_⟩
    have h0 : ∑ y' : Fin m, q x y' = 0 := hrow x
    have hq0 : q x y = 0 := Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)).trans_eq h0)
    simp [hq0]
  | succ D ih =>
    let t : Fin m → Finset (Fin m) := fun x ↦ Finset.univ.filter fun y ↦ 0 < q x y
    have hhall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion t).card := by
      intro s
      have h1 : (D + 1) * s.card ≤ (D + 1) * (s.biUnion t).card := by
        calc (D + 1) * s.card
            = ∑ x ∈ s, (D + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ x ∈ s, ∑ y : Fin m, q x y := Finset.sum_congr rfl fun x _ ↦ (hrow x).symm
          _ = ∑ x ∈ s, ∑ y ∈ s.biUnion t, q x y := by
              refine Finset.sum_congr rfl fun x hx ↦
                (Finset.sum_subset (Finset.subset_univ _) ?_).symm
              intro y _ hnot
              by_contra hne
              have hpos : 0 < q x y := Nat.pos_of_ne_zero hne
              exact hnot (Finset.mem_biUnion.mpr
                ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩)
          _ = ∑ y ∈ s.biUnion t, ∑ x ∈ s, q x y := Finset.sum_comm
          _ ≤ ∑ y ∈ s.biUnion t, ∑ x : Fin m, q x y :=
              Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = ∑ _y ∈ s.biUnion t, (D + 1) := Finset.sum_congr rfl fun y _ ↦ hcol y
          _ = (D + 1) * (s.biUnion t).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos D)
    obtain ⟨g, hginj, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
    have hgbij : Function.Bijective g := Finite.injective_iff_bijective.mp hginj
    let q' : Fin m → Fin m → ℕ := fun x y ↦ if y = g x then q x y - 1 else q x y
    have hgpos : ∀ x : Fin m, 1 ≤ q x (g x) := fun x ↦ (Finset.mem_filter.mp (hgt x)).2
    have hrow' : ∀ x : Fin m, ∑ y : Fin m, q' x y = D := by
      intro x
      have hL := (Finset.add_sum_erase Finset.univ (fun y ↦ q' x y) (Finset.mem_univ (g x))).symm
      have hR := (Finset.add_sum_erase Finset.univ (fun y ↦ q x y) (Finset.mem_univ (g x))).symm
      have hrest : ∑ y ∈ Finset.univ.erase (g x), q' x y =
          ∑ y ∈ Finset.univ.erase (g x), q x y :=
        Finset.sum_congr rfl fun y hy ↦ by
          have hne : y ≠ g x := (Finset.mem_erase.mp hy).1
          simp [q', hne]
      have h1 : (∑ y : Fin m, q' x y) + 1 = ∑ y : Fin m, q x y := by
        rw [hL, hR, hrest]
        have hgx := hgpos x
        simp only [q', ↓reduceIte]
        omega
      have := hrow x
      omega
    have hcol' : ∀ y : Fin m, ∑ x : Fin m, q' x y = D := by
      intro y
      obtain ⟨x₀, hx₀⟩ := hgbij.2 y
      have hL := (Finset.add_sum_erase Finset.univ (fun x ↦ q' x y) (Finset.mem_univ x₀)).symm
      have hR := (Finset.add_sum_erase Finset.univ (fun x ↦ q x y) (Finset.mem_univ x₀)).symm
      have hrest : ∑ x ∈ Finset.univ.erase x₀, q' x y =
          ∑ x ∈ Finset.univ.erase x₀, q x y :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
          have hne' : y ≠ g x := fun heq ↦ hne (hginj (heq.symm.trans hx₀.symm))
          simp [q', hne']
      have h1 : (∑ x : Fin m, q' x y) + 1 = ∑ x : Fin m, q x y := by
        rw [hL, hR, hrest]
        have hgx : 1 ≤ q x₀ y := hx₀ ▸ hgpos x₀
        simp only [q', hx₀, ↓reduceIte]
        omega
      have := hcol y
      omega
    obtain ⟨f', hf'inj, hf'card⟩ := ih q' hrow' hcol'
    let fNext : Fin (D + 1) → Fin m → Fin m := Fin.cons (α := fun _ ↦ Fin m → Fin m) g f'
    refine ⟨fNext, fun c ↦ ?_, fun x y ↦ ?_⟩
    · refine Fin.cases ?_ ?_ c
      · simpa only [fNext, Fin.cons_zero] using hginj
      · intro c'; simpa only [fNext, Fin.cons_succ] using hf'inj c'
    · have hsplit : (Finset.univ.filter fun c : Fin (D + 1) ↦ fNext c x = y).card =
          (if g x = y then 1 else 0) + (Finset.univ.filter fun c : Fin D ↦ f' c x = y).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        simp only [fNext, Fin.cons_zero, Fin.cons_succ]
      rw [hsplit, hf'card x y]
      dsimp only [q']
      by_cases hgy : g x = y
      · have hgx : 1 ≤ q x y := hgy ▸ hgpos x
        simp only [hgy, ↓reduceIte]; omega
      · have hne : y ≠ g x := Ne.symm hgy
        simp only [hgy, hne, ↓reduceIte]; omega

/-- **Kőnig's Edge Coloring for bounded-degree integer matrices**:
Every `m × m` nonnegative integer matrix `q` with all row sums `≤ D` and all column sums `≤ D`
decomposes into `D` partial matchings `f : Fin D → Fin m → Option (Fin m)`. -/
theorem konig_matrix_decomp {m D : ℕ} (q : Fin m → Fin m → ℕ)
    (hrow : ∀ x : Fin m, ∑ y : Fin m, q x y ≤ D)
    (hcol : ∀ y : Fin m, ∑ x : Fin m, q x y ≤ D) :
    ∃ f : Fin D → Fin m → Option (Fin m),
      (∀ c x₁ x₂ y, f c x₁ = some y → f c x₂ = some y → x₁ = x₂) ∧
      (∀ x y : Fin m, (Finset.univ.filter fun c : Fin D ↦ f c x = some y).card = q x y) := by
  obtain ⟨q', hle, hrow', hcol'⟩ := pad_matrix_regular q hrow hcol
  obtain ⟨g, hginj, hgcard⟩ := konig_regular_decomp D q' hrow' hcol'
  let f : Fin D → Fin m → Option (Fin m) := fun c x ↦
    let y := g c x
    let rnk := (Finset.univ.filter fun c' : Fin D ↦ c' < c ∧ g c' x = y).card
    if rnk < q x y then some y else none
  refine ⟨f, fun c x₁ x₂ y h1 h2 ↦ ?_, fun x y ↦ ?_⟩
  · dsimp only [f] at h1 h2
    split_ifs at h1 with h1'
    split_ifs at h2 with h2'
    have heq1 : g c x₁ = y := Option.some.inj h1
    have heq2 : g c x₂ = y := Option.some.inj h2
    exact hginj c (heq1.trans heq2.symm)
  · let S : Finset (Fin D) := Finset.univ.filter fun c : Fin D ↦ g c x = y
    have hScard : S.card = q' x y := hgcard x y
    have hfilt : (Finset.univ.filter fun c : Fin D ↦ f c x = some y) =
        S.filter fun c ↦ (S.filter fun c' ↦ c' < c).card < q x y := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, f]
      constructor
      · intro h
        split_ifs at h with hrnk
        have hgy : g c x = y := Option.some.inj h
        refine ⟨hgy, ?_⟩
        have heq_set : (Finset.univ.filter fun c' : Fin D ↦ c' < c ∧ g c' x = g c x) =
            (Finset.univ.filter fun c' : Fin D ↦ g c' x = y).filter fun c' ↦ c' < c := by
          ext c'; simp [hgy, and_comm]
        rw [← heq_set, ← hgy]; exact hrnk
      · rintro ⟨hgy, hrnk⟩
        have heq_set : (Finset.univ.filter fun c' : Fin D ↦ c' < c ∧ g c' x = y) =
            (Finset.univ.filter fun c' : Fin D ↦ g c' x = y).filter fun c' ↦ c' < c := by
          ext c'; simp [and_comm]
        have hrnk' : (Finset.univ.filter fun c' : Fin D ↦ c' < c ∧ g c' x = y).card < q x y := by
          rw [heq_set]; exact hrnk
        rw [hgy]
        simp only [hrnk', ↓reduceIte]
    rw [hfilt]
    exact finset_filter_rank_lt_card S (hScard ▸ hle x y)

/-- Deterministic Kőnig matching decomposition selected for an `m × m` bounded-degree matrix
(returning `none` everywhere if the row/column bound fails). -/
noncomputable def konigDecomp (m D : ℕ) (q : Fin m → Fin m → ℕ) :
    Fin D → Fin m → Option (Fin m) := by
  classical
  exact if h : (∀ x : Fin m, ∑ y : Fin m, q x y ≤ D) ∧ (∀ y : Fin m, ∑ x : Fin m, q x y ≤ D)
    then (konig_matrix_decomp q h.1 h.2).choose
    else fun _ _ ↦ none

/-- Each color class of `konigDecomp` is a partial matching. -/
theorem konigDecomp_inj {m D : ℕ} {q : Fin m → Fin m → ℕ}
    (c : Fin D) {x₁ x₂ y : Fin m}
    (h1 : konigDecomp m D q c x₁ = some y) (h2 : konigDecomp m D q c x₂ = some y) :
    x₁ = x₂ := by
  classical
  unfold konigDecomp at h1 h2
  split_ifs at h1 h2 with hc
  exact (konig_matrix_decomp q hc.1 hc.2).choose_spec.1 c x₁ x₂ y h1 h2

/-- Multiplicity of `(x, y)` in `konigDecomp` equals `q x y`. -/
theorem konigDecomp_card {m D : ℕ} {q : Fin m → Fin m → ℕ}
    (hrow : ∀ x : Fin m, ∑ y : Fin m, q x y ≤ D)
    (hcol : ∀ y : Fin m, ∑ x : Fin m, q x y ≤ D) (x y : Fin m) :
    (Finset.univ.filter fun c : Fin D ↦ konigDecomp m D q c x = some y).card = q x y := by
  classical
  unfold konigDecomp
  split_ifs with hc
  · exact (konig_matrix_decomp q hc.1 hc.2).choose_spec.2 x y
  · exact absurd ⟨hrow, hcol⟩ hc

/-! ### Exact Multiset Specification and List-Chunk Helpers -/

/-- The exact multiset of payloads addressed to receiver `v` across all senders `u : V`. -/
@[expose]
def routedMultiset {V Payload : Type*} [Fintype V] [DecidableEq V]
    (msgs : V → List (V × Payload)) (v : V) : Multiset Payload :=
  ∑ u : V, Multiset.ofList (((msgs u).filter (fun p ↦ decide (p.1 = v))).map Prod.snd)

/-- Expansion of `routedMultiset` as the finite sum over senders of filtered payload multisets. -/
theorem routedMultiset_eq_sum {V Payload : Type*} [Fintype V] [DecidableEq V]
    (msgs : V → List (V × Payload)) (v : V) :
    routedMultiset msgs v =
      ∑ u : V, Multiset.ofList (((msgs u).filter (fun p ↦ decide (p.1 = v))).map Prod.snd) :=
  rfl

/-- Membership characterization for `routedMultiset`: `x` arrives at `v` iff some sender `u`
sends `(v, x)`. -/
theorem mem_routedMultiset_iff {V Payload : Type*} [Fintype V] [DecidableEq V]
    {msgs : V → List (V × Payload)} {v : V} {x : Payload} :
    x ∈ routedMultiset msgs v ↔ ∃ u : V, (v, x) ∈ msgs u := by
  classical
  have hsum : ∀ (s : Finset V) (f : V → Multiset Payload),
      x ∈ ∑ u ∈ s, f u ↔ ∃ u ∈ s, x ∈ f u := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.mem_add, ih]
      simp [Finset.mem_insert, or_and_right, exists_or]
  rw [routedMultiset_eq_sum, hsum]
  constructor
  · rintro ⟨u, _, hu⟩
    rw [Multiset.mem_coe, List.mem_map] at hu
    rcases hu with ⟨⟨dst, pay⟩, hmem, rfl⟩
    rcases List.mem_filter.mp hmem with ⟨hlist, hdec⟩
    rw [decide_eq_true_eq] at hdec
    exact ⟨u, hdec ▸ hlist⟩
  · rintro ⟨u, hu⟩
    refine ⟨u, Finset.mem_univ u, ?_⟩
    rw [Multiset.mem_coe, List.mem_map]
    exact ⟨(v, x), List.mem_filter.mpr ⟨hu, by simp⟩, rfl⟩

/-- Modular difference `(a - b) mod m` on `Fin m` (`m > 0`). -/
def finSub (m : ℕ) (hm : 0 < m) (a b : Fin m) : Fin m :=
  ⟨(a.val + m - b.val) % m, Nat.mod_lt _ hm⟩

/-- Involution property `z - (z - t) = t (mod m)`. -/
theorem finSub_invol {m : ℕ} (hm : 0 < m) (z t : Fin m) :
    finSub m hm z (finSub m hm z t) = t := by
  ext
  simp only [finSub]
  have hz := z.isLt
  have ht := t.isLt
  by_cases h : t.val ≤ z.val
  · have h1 : (z.val + m - t.val) % m = z.val - t.val := by
      rw [show z.val + m - t.val = (z.val - t.val) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    rw [show z.val + m - (z.val - t.val) = t.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ht]
  · have h1 : (z.val + m - t.val) % m = z.val + m - t.val := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    rw [show z.val + m - (z.val + m - t.val) = t.val by omega, Nat.mod_eq_of_lt ht]

/-- `z ↦ (z - y) mod m` is bijective on `Fin m`. -/
theorem finSub_bijective {m : ℕ} (hm : 0 < m) (y : Fin m) :
    Function.Bijective (fun z : Fin m ↦ finSub m hm z y) := by
  refine Finite.injective_iff_bijective.mp fun z₁ z₂ heq ↦ ?_
  have h1 := congrArg Fin.val heq
  simp only [finSub] at h1
  have hz₁ := z₁.isLt; have hz₂ := z₂.isLt; have hy := y.isLt
  ext
  by_cases h1le : y.val ≤ z₁.val <;> by_cases h2le : y.val ≤ z₂.val
  · have ha : (z₁.val + m - y.val) % m = z₁.val - y.val := by
      rw [show z₁.val + m - y.val = (z₁.val - y.val) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hb : (z₂.val + m - y.val) % m = z₂.val - y.val := by
      rw [show z₂.val + m - y.val = (z₂.val - y.val) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    omega
  · have ha : (z₁.val + m - y.val) % m = z₁.val - y.val := by
      rw [show z₁.val + m - y.val = (z₁.val - y.val) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hb : (z₂.val + m - y.val) % m = z₂.val + m - y.val := Nat.mod_eq_of_lt (by omega)
    omega
  · have ha : (z₁.val + m - y.val) % m = z₁.val + m - y.val := Nat.mod_eq_of_lt (by omega)
    have hb : (z₂.val + m - y.val) % m = z₂.val - y.val := by
      rw [show z₂.val + m - y.val = (z₂.val - y.val) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    omega
  · have ha : (z₁.val + m - y.val) % m = z₁.val + m - y.val := Nat.mod_eq_of_lt (by omega)
    have hb : (z₂.val + m - y.val) % m = z₂.val + m - y.val := Nat.mod_eq_of_lt (by omega)
    omega

/-- Convert a list sum over `List.finRange m` into a `Finset.univ` sum on `Fin m`. -/
theorem sum_list_finRange_eq_finset_sum {M : Type*} [AddCommMonoid M] (m : ℕ) (g : Fin m → M) :
    ((List.finRange m).map g).sum = ∑ k : Fin m, g k := by
  rw [Finset.sum_eq_multiset_sum]
  have heq : (Finset.univ : Finset (Fin m)).val = Multiset.ofList (List.finRange m) := by
    have : (Finset.univ : Finset (Fin m)) = (List.finRange m).toFinset := by ext k; simp
    rw [this, List.toFinset_val, List.dedup_eq_self.mpr (List.nodup_finRange m)]
  rw [heq, Multiset.map_coe, Multiset.sum_coe]

/-- Cardinality of a finite sum of multisets equals the sum of cardinalities. -/
theorem multiset_card_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

/-- Decompose `Multiset.ofList L` as the sum of singleton multisets at indices `k : Fin N`. -/
theorem multiset_ofList_eq_sum_getElem? {α : Type*} (L : List α) {N : ℕ}
    (hN : L.length ≤ N) :
    Multiset.ofList L =
      ∑ k : Fin N, match L[k.val]? with | none => 0 | some a => {a} := by
  induction N generalizing L with
  | zero =>
    have h0 : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hN)
    subst h0; simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hlt : L.length ≤ N
    · have hlast : L[N]? = none := List.getElem?_eq_none hlt
      simp only [Fin.val_castSucc, Fin.val_last, hlast, add_zero]
      exact ih L hlt
    · have hlen : L.length = N + 1 := by omega
      have hne : L ≠ [] := fun h ↦ by simp [h] at hlen
      have hdrop : L.dropLast.length = N := by rw [List.length_dropLast, hlen]; omega
      have hsplit : L = L.dropLast ++ [L.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hlast : L[N]? = some (L.getLast hne) := by
        rw [List.getElem?_eq_getElem (by omega), List.getLast_eq_getElem]
        congr 2; omega
      have hprefix : ∀ k : Fin N, L[k.val]? = L.dropLast[k.val]? := by
        intro k
        have hkd : k.val < L.dropLast.length := hdrop ▸ k.isLt
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hkd]
        congr 1
        exact (List.getElem_dropLast hkd).symm
      simp only [Fin.val_castSucc, Fin.val_last, hlast, hprefix]
      rw [← ih L.dropLast (by omega)]
      conv_lhs => rw [hsplit]
      rw [← Multiset.coe_add]
      rfl

/-- Convert `Multiset.ofList ((List.finRange m).filterMap f)` into a `Fin m` multiset sum. -/
theorem multiset_ofList_filterMap_finRange {β : Type*} (m : ℕ) (f : Fin m → Option β) :
    Multiset.ofList ((List.finRange m).filterMap f) =
      ∑ k : Fin m, match f k with | none => 0 | some b => {b} := by
  have haux : ∀ (L : List (Fin m)),
      Multiset.ofList (L.filterMap f) =
        (L.map fun k ↦ match f k with | none => (0 : Multiset β) | some b => {b}).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a rest ih =>
      rw [List.filterMap_cons, List.map_cons, List.sum_cons]
      cases hfa : f a with
      | none => simpa using ih
      | some b =>
        rw [← ih]
        change b ::ₘ Multiset.ofList (rest.filterMap f) = {b} + Multiset.ofList (rest.filterMap f)
        exact (Multiset.singleton_add b _).symm
  rw [haux, sum_list_finRange_eq_finset_sum]

/-- Convert `Multiset.ofList (L.flatMap f)` into a list sum of multisets. -/
theorem multiset_ofList_flatMap {α β : Type*} (L : List α) (f : α → List β) :
    Multiset.ofList (L.flatMap f) = (L.map fun a ↦ Multiset.ofList (f a)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← Multiset.coe_add, ih]

end Papers.arxiv_1911_07154

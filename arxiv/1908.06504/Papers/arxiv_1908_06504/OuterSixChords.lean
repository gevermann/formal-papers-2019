module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin Aichholzer, Matias Korman, Yoshio
   Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber, "Graphs with large
   total angular resolution", arXiv:1908.06504, https://arxiv.org/abs/1908.06504. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_06504.OuterSixP3

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin

/-!
# Case 4a/4b-i (`k = 6`, Non-Injective & Chorded Outer Walks) and Exception Builders

Proves `lemma_outer_six_cases`: every connected plane straight-line drawing with `TAR > 60°` and
unbounded cell size `k = 6` satisfies `m + 6 ≤ 2n` or is isomorphic to `E1`, `E3`, `E7`, `E8a`,
`E8b`, `E9a`, or `E9b` (with `IsE9CrossingSixGon G ν` witnessed in the `E9a`/`E9b` cases for
Appendix C / Lemma 4).

## Main results

- `outer_six_not_inj_cases`: non-injective outer `6`-walk yields `E1`, `E3`, or `m + 6 ≤ 2n`.
- `outer_six_chord_case`: simple outer `6`-cycle with a chord yields `E7`.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Complexity.Graph Cslib.Polygonal
open scoped Real

section ExceptionIsomorphisms

variable {V : Type*}

/-- Isomorphism builder for Exception `E7` (`C_6` with opposite diagonal `0-3`). -/
theorem iso_exceptionE7 {G : SimpleGraph V} {d : Fin 6 → V}
    (hd_inj : Injective d) (hd_surj : Surjective d)
    (hd_adj : ∀ k : Fin 6, G.Adj (d k) (d (finRotate 6 k)))
    (hd_ch : G.Adj (d 0) (d 3))
    (hd_only : ∀ a b : Fin 6, G.Adj (d a) (d b) →
      b = finRotate 6 a ∨ b = (finRotate 6).symm a ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) :
    Nonempty (G ≃g exceptionE7Graph) := by
  let ef : Fin 6 ≃ V := Equiv.ofBijective d ⟨hd_inj, hd_surj⟩
  have h6 : ∀ a b : Fin 6,
      (b = finRotate 6 a ∨ b = (finRotate 6).symm a ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ↔
      exceptionE7Graph.Adj a b := by decide
  let iso : exceptionE7Graph ≃g G :=
    { toEquiv := ef
      map_rel_iff' := by
        intro a b; change G.Adj (d a) (d b) ↔ exceptionE7Graph.Adj a b
        rw [← h6 a b]
        constructor
        · exact hd_only a b
        · rintro (rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hd_adj a
          · have h := hd_adj ((finRotate 6).symm a)
            rw [Equiv.apply_symm_apply] at h; exact h.symm
          · exact hd_ch
          · exact hd_ch.symm }
  exact ⟨iso.symm⟩

/-- Isomorphism builder for Exception `E8a` (`C_6` + inner vertex adj to `0, 2, 4`). -/
theorem iso_exceptionE8a {G : SimpleGraph V} {d : Fin 6 → V} {u : V}
    (hd_inj : Injective d) (hu_nd : ∀ k : Fin 6, u ≠ d k)
    (hcover : ∀ x : V, (∃ k : Fin 6, d k = x) ∨ x = u)
    (hd_adj : ∀ k : Fin 6, G.Adj (d k) (d (finRotate 6 k)))
    (hd_nc : ∀ a b : Fin 6, G.Adj (d a) (d b) → b = finRotate 6 a ∨ b = (finRotate 6).symm a)
    (hdu : ∀ k : Fin 6, G.Adj (d k) u ↔ k = 0 ∨ k = 2 ∨ k = 4) :
    Nonempty (G ≃g exceptionE8aGraph) := by
  let f : Fin 7 → V := ![d 0, d 1, d 2, d 3, d 4, d 5, u]
  have hfinj : Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      simp only [f, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
      first | exact hu_nd _ hab | exact hu_nd _ hab.symm
            | exact absurd (hd_inj hab) (by decide)
  have hfsurj : Surjective f := fun x ↦ by
    rcases hcover x with ⟨k, rfl⟩ | rfl
    · fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
  have hfd : ∀ k : Fin 6, f ⟨k.1, by omega⟩ = d k := fun k ↦ by fin_cases k <;> rfl
  have hadj_6 : ∀ x : Fin 7, G.Adj (f 6) (f x) ↔ exceptionE8aGraph.Adj 6 x := fun x ↦ by
    fin_cases x
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdu 0).mpr (Or.inl rfl)).symm⟩
    · exact ⟨fun h ↦ absurd ((hdu 1).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdu 2).mpr (Or.inr (Or.inl rfl))).symm⟩
    · exact ⟨fun h ↦ absurd ((hdu 3).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdu 4).mpr (Or.inr (Or.inr rfl))).symm⟩
    · exact ⟨fun h ↦ absurd ((hdu 5).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
  have h6_iff : ∀ a b : Fin 6,
      (b = finRotate 6 a ∨ b = (finRotate 6).symm a) ↔
      exceptionE8aGraph.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by decide
  let iso : exceptionE8aGraph ≃g G :=
    { toEquiv := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
      map_rel_iff' := by
        intro a b; change G.Adj (f a) (f b) ↔ exceptionE8aGraph.Adj a b
        by_cases ha6 : a = 6
        · subst ha6; exact hadj_6 b
        · by_cases hb6 : b = 6
          · subst hb6; rw [G.adj_comm, exceptionE8aGraph.adj_comm]; exact hadj_6 a
          · have ha : a.1 < 6 := by omega
            have hb : b.1 < 6 := by omega
            rw [show f a = d ⟨a.1, ha⟩ by simpa using hfd ⟨a.1, ha⟩,
              show f b = d ⟨b.1, hb⟩ by simpa using hfd ⟨b.1, hb⟩,
              show exceptionE8aGraph.Adj a b ↔
                exceptionE8aGraph.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ from Iff.rfl,
              ← h6_iff ⟨a.1, ha⟩ ⟨b.1, hb⟩]
            exact ⟨hd_nc _ _, fun h ↦ h.elim (fun h1 ↦ h1 ▸ hd_adj _) (fun h2 ↦ by
              rw [h2]; have := hd_adj ((finRotate 6).symm ⟨a.1, ha⟩)
              rw [Equiv.apply_symm_apply] at this; exact this.symm)⟩ }
  exact ⟨iso.symm⟩

/-- Isomorphism builder for Exception `E8b` (`C_6` + inner edge `u-v`, `u-{0,2}`, `v-{3,5}`). -/
theorem iso_exceptionE8b {G : SimpleGraph V} {d : Fin 6 → V} {u v : V}
    (hd_inj : Injective d) (hu_nd : ∀ k : Fin 6, u ≠ d k) (hv_nd : ∀ k : Fin 6, v ≠ d k)
    (huv_ne : u ≠ v) (hcover : ∀ x : V, (∃ k : Fin 6, d k = x) ∨ x = u ∨ x = v)
    (hd_adj : ∀ k : Fin 6, G.Adj (d k) (d (finRotate 6 k)))
    (hd_nc : ∀ a b : Fin 6, G.Adj (d a) (d b) → b = finRotate 6 a ∨ b = (finRotate 6).symm a)
    (hdu : ∀ k : Fin 6, G.Adj (d k) u ↔ k = 0 ∨ k = 2)
    (hdv : ∀ k : Fin 6, G.Adj (d k) v ↔ k = 3 ∨ k = 5)
    (huv_e : G.Adj u v) : Nonempty (G ≃g exceptionE8bGraph) := by
  let f : Fin 8 → V := ![d 0, d 1, d 2, d 3, d 4, d 5, u, v]
  have hfinj : Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      simp only [f, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
      first | exact hu_nd _ hab | exact hu_nd _ hab.symm
            | exact hv_nd _ hab | exact hv_nd _ hab.symm
            | exact huv_ne hab | exact huv_ne hab.symm
            | exact absurd (hd_inj hab) (by decide)
  have hfsurj : Surjective f := fun x ↦ by
    rcases hcover x with ⟨k, rfl⟩ | rfl | rfl
    · fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
  have hfd : ∀ k : Fin 6, f ⟨k.1, by omega⟩ = d k := fun k ↦ by fin_cases k <;> rfl
  have hadj_6 : ∀ x : Fin 8, G.Adj (f 6) (f x) ↔ exceptionE8bGraph.Adj 6 x := fun x ↦ by
    fin_cases x
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdu 0).mpr (Or.inl rfl)).symm⟩
    · exact ⟨fun h ↦ absurd ((hdu 1).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdu 2).mpr (Or.inr rfl)).symm⟩
    · exact ⟨fun h ↦ absurd ((hdu 3).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdu 4).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdu 5).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ huv_e⟩
  have hadj_7 : ∀ x : Fin 8, G.Adj (f 7) (f x) ↔ exceptionE8bGraph.Adj 7 x := fun x ↦ by
    fin_cases x
    · exact ⟨fun h ↦ absurd ((hdv 0).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdv 1).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdv 2).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdv 3).mpr (Or.inl rfl)).symm⟩
    · exact ⟨fun h ↦ absurd ((hdv 4).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdv 5).mpr (Or.inr rfl)).symm⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ huv_e.symm⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
  have h6_iff : ∀ a b : Fin 6,
      (b = finRotate 6 a ∨ b = (finRotate 6).symm a) ↔
      exceptionE8bGraph.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by decide
  let iso : exceptionE8bGraph ≃g G :=
    { toEquiv := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
      map_rel_iff' := by
        intro a b; change G.Adj (f a) (f b) ↔ exceptionE8bGraph.Adj a b
        by_cases ha6 : a = 6
        · subst ha6; exact hadj_6 b
        · by_cases ha7 : a = 7
          · subst ha7; exact hadj_7 b
          · by_cases hb6 : b = 6
            · subst hb6; rw [G.adj_comm, exceptionE8bGraph.adj_comm]; exact hadj_6 a
            · by_cases hb7 : b = 7
              · subst hb7; rw [G.adj_comm, exceptionE8bGraph.adj_comm]; exact hadj_7 a
              · have ha : a.1 < 6 := by omega
                have hb : b.1 < 6 := by omega
                rw [show f a = d ⟨a.1, ha⟩ by simpa using hfd ⟨a.1, ha⟩,
                  show f b = d ⟨b.1, hb⟩ by simpa using hfd ⟨b.1, hb⟩,
                  show exceptionE8bGraph.Adj a b ↔
                    exceptionE8bGraph.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ from Iff.rfl,
                  ← h6_iff ⟨a.1, ha⟩ ⟨b.1, hb⟩]
                exact ⟨hd_nc _ _, fun h ↦ h.elim (fun h1 ↦ h1 ▸ hd_adj _) (fun h2 ↦ by
                  rw [h2]; have := hd_adj ((finRotate 6).symm ⟨a.1, ha⟩)
                  rw [Equiv.apply_symm_apply] at this; exact this.symm)⟩ }
  exact ⟨iso.symm⟩

/-- Isomorphism builder for Exception `E9a` (`C_6` + inner `P_3 = a-b-d`). -/
theorem iso_exceptionE9a {G : SimpleGraph V} {d : Fin 6 → V} {a b e : V}
    (hd_inj : Injective d) (ha_nd : ∀ k : Fin 6, a ≠ d k) (hb_nd : ∀ k : Fin 6, b ≠ d k)
    (he_nd : ∀ k : Fin 6, e ≠ d k) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hcover : ∀ x : V, (∃ k : Fin 6, d k = x) ∨ x = a ∨ x = b ∨ x = e)
    (hd_adj : ∀ k : Fin 6, G.Adj (d k) (d (finRotate 6 k)))
    (hd_nc : ∀ p q : Fin 6, G.Adj (d p) (d q) → q = finRotate 6 p ∨ q = (finRotate 6).symm p)
    (hda : ∀ k : Fin 6, G.Adj (d k) a ↔ k = 0 ∨ k = 2)
    (hdb : ∀ k : Fin 6, G.Adj (d k) b ↔ k = 3)
    (hde : ∀ k : Fin 6, G.Adj (d k) e ↔ k = 4 ∨ k = 0)
    (hG_ab : G.Adj a b) (hG_be : G.Adj b e) (hG_nae : ¬ G.Adj a e) :
    Nonempty (G ≃g exceptionE9aGraph) := by
  let f : Fin 9 → V := ![d 0, d 1, d 2, d 3, d 4, d 5, a, b, e]
  have hfinj : Injective f := fun p q hpq ↦ by
    fin_cases p <;> fin_cases q <;> try rfl
    all_goals
      exfalso
      simp only [f, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpq
      first | exact ha_nd _ hpq | exact ha_nd _ hpq.symm
            | exact hb_nd _ hpq | exact hb_nd _ hpq.symm
            | exact he_nd _ hpq | exact he_nd _ hpq.symm
            | exact hab hpq | exact hab hpq.symm
            | exact hae hpq | exact hae hpq.symm
            | exact hbe hpq | exact hbe hpq.symm
            | exact absurd (hd_inj hpq) (by decide)
  have hfsurj : Surjective f := fun x ↦ by
    rcases hcover x with ⟨k, rfl⟩ | rfl | rfl | rfl
    · fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
  have hfd : ∀ k : Fin 6, f ⟨k.1, by omega⟩ = d k := fun k ↦ by fin_cases k <;> rfl
  have hadj_6 : ∀ x : Fin 9, G.Adj (f 6) (f x) ↔ exceptionE9aGraph.Adj 6 x := fun x ↦ by
    fin_cases x
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hda 0).mpr (Or.inl rfl)).symm⟩
    · exact ⟨fun h ↦ absurd ((hda 1).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hda 2).mpr (Or.inr rfl)).symm⟩
    · exact ⟨fun h ↦ absurd ((hda 3).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hda 4).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hda 5).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hG_ab⟩
    · exact ⟨fun h ↦ (hG_nae h).elim, fun h ↦ absurd h (by decide)⟩
  have hadj_7 : ∀ x : Fin 9, G.Adj (f 7) (f x) ↔ exceptionE9aGraph.Adj 7 x := fun x ↦ by
    fin_cases x
    · exact ⟨fun h ↦ absurd ((hdb 0).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdb 1).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdb 2).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdb 3).mpr rfl).symm⟩
    · exact ⟨fun h ↦ absurd ((hdb 4).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdb 5).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hG_ab.symm⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hG_be⟩
  have hadj_8 : ∀ x : Fin 9, G.Adj (f 8) (f x) ↔ exceptionE9aGraph.Adj 8 x := fun x ↦ by
    fin_cases x
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hde 0).mpr (Or.inr rfl)).symm⟩
    · exact ⟨fun h ↦ absurd ((hde 1).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hde 2).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hde 3).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hde 4).mpr (Or.inl rfl)).symm⟩
    · exact ⟨fun h ↦ absurd ((hde 5).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (hG_nae h.symm).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hG_be.symm⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
  have h6_iff : ∀ p q : Fin 6,
      (q = finRotate 6 p ∨ q = (finRotate 6).symm p) ↔
      exceptionE9aGraph.Adj ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ := by decide
  let iso : exceptionE9aGraph ≃g G :=
    { toEquiv := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
      map_rel_iff' := by
        intro p q; change G.Adj (f p) (f q) ↔ exceptionE9aGraph.Adj p q
        by_cases hp6 : p = 6; · subst hp6; exact hadj_6 q
        by_cases hp7 : p = 7; · subst hp7; exact hadj_7 q
        by_cases hp8 : p = 8; · subst hp8; exact hadj_8 q
        by_cases hq6 : q = 6
        · subst hq6; rw [G.adj_comm, exceptionE9aGraph.adj_comm]; exact hadj_6 p
        by_cases hq7 : q = 7
        · subst hq7; rw [G.adj_comm, exceptionE9aGraph.adj_comm]; exact hadj_7 p
        by_cases hq8 : q = 8
        · subst hq8; rw [G.adj_comm, exceptionE9aGraph.adj_comm]; exact hadj_8 p
        have hp : p.1 < 6 := by omega
        have hq : q.1 < 6 := by omega
        rw [show f p = d ⟨p.1, hp⟩ by simpa using hfd ⟨p.1, hp⟩,
          show f q = d ⟨q.1, hq⟩ by simpa using hfd ⟨q.1, hq⟩,
          show exceptionE9aGraph.Adj p q ↔
            exceptionE9aGraph.Adj ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ from Iff.rfl,
          ← h6_iff ⟨p.1, hp⟩ ⟨q.1, hq⟩]
        exact ⟨hd_nc _ _, fun h ↦ h.elim (fun h1 ↦ h1 ▸ hd_adj _) (fun h2 ↦ by
          rw [h2]; have := hd_adj ((finRotate 6).symm ⟨p.1, hp⟩)
          rw [Equiv.apply_symm_apply] at this; exact this.symm)⟩ }
  exact ⟨iso.symm⟩

/-- Isomorphism builder for Exception `E9b` (`C_6` + inner `C_4 = u0-a-b-e-u0`). -/
theorem iso_exceptionE9b {G : SimpleGraph V} {d : Fin 6 → V} {u0 a b e : V}
    (hd_inj : Injective d) (hu0_nd : ∀ k : Fin 6, u0 ≠ d k)
    (ha_nd : ∀ k : Fin 6, a ≠ d k) (hb_nd : ∀ k : Fin 6, b ≠ d k) (he_nd : ∀ k : Fin 6, e ≠ d k)
    (hu0a : u0 ≠ a) (hu0b : u0 ≠ b) (hu0e : u0 ≠ e) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hcover : ∀ x : V, (∃ k : Fin 6, d k = x) ∨ x = u0 ∨ x = a ∨ x = b ∨ x = e)
    (hd_adj : ∀ k : Fin 6, G.Adj (d k) (d (finRotate 6 k)))
    (hd_nc : ∀ p q : Fin 6, G.Adj (d p) (d q) → q = finRotate 6 p ∨ q = (finRotate 6).symm p)
    (hdu0 : ∀ k : Fin 6, G.Adj (d k) u0 ↔ k = 0 ∨ k = 2)
    (hda : ∀ k : Fin 6, G.Adj (d k) a ↔ k = 3)
    (hdb : ∀ k : Fin 6, G.Adj (d k) b ↔ k = 4)
    (hde : ∀ k : Fin 6, G.Adj (d k) e ↔ k = 5)
    (hG_u0a : G.Adj u0 a) (hG_ab : G.Adj a b) (hG_be : G.Adj b e) (hG_eu0 : G.Adj e u0)
    (hG_nu0b : ¬ G.Adj u0 b) (hG_nae : ¬ G.Adj a e) :
    Nonempty (G ≃g exceptionE9bGraph) := by
  let f : Fin 10 → V := ![d 0, d 1, d 2, d 3, d 4, d 5, u0, a, b, e]
  have hfinj : Injective f := fun p q hpq ↦ by
    fin_cases p <;> fin_cases q <;> try rfl
    all_goals
      exfalso
      simp only [f, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpq
      first | exact hu0_nd _ hpq | exact hu0_nd _ hpq.symm
            | exact ha_nd _ hpq | exact ha_nd _ hpq.symm
            | exact hb_nd _ hpq | exact hb_nd _ hpq.symm
            | exact he_nd _ hpq | exact he_nd _ hpq.symm
            | exact hu0a hpq | exact hu0a hpq.symm
            | exact hu0b hpq | exact hu0b hpq.symm
            | exact hu0e hpq | exact hu0e hpq.symm
            | exact hab hpq | exact hab hpq.symm
            | exact hae hpq | exact hae hpq.symm
            | exact hbe hpq | exact hbe hpq.symm
            | exact absurd (hd_inj hpq) (by decide)
  have hfsurj : Surjective f := fun x ↦ by
    rcases hcover x with ⟨k, rfl⟩ | rfl | rfl | rfl | rfl
    · fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
  have hfd : ∀ k : Fin 6, f ⟨k.1, by omega⟩ = d k := fun k ↦ by fin_cases k <;> rfl
  have hadj_6 : ∀ x : Fin 10, G.Adj (f 6) (f x) ↔ exceptionE9bGraph.Adj 6 x := fun x ↦ by
    fin_cases x
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdu0 0).mpr (Or.inl rfl)).symm⟩
    · exact ⟨fun h ↦ absurd ((hdu0 1).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdu0 2).mpr (Or.inr rfl)).symm⟩
    · exact ⟨fun h ↦ absurd ((hdu0 3).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdu0 4).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdu0 5).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hG_u0a⟩
    · exact ⟨fun h ↦ (hG_nu0b h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hG_eu0.symm⟩
  have hadj_7 : ∀ x : Fin 10, G.Adj (f 7) (f x) ↔ exceptionE9bGraph.Adj 7 x := fun x ↦ by
    fin_cases x
    · exact ⟨fun h ↦ absurd ((hda 0).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hda 1).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hda 2).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hda 3).mpr rfl).symm⟩
    · exact ⟨fun h ↦ absurd ((hda 4).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hda 5).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hG_u0a.symm⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hG_ab⟩
    · exact ⟨fun h ↦ (hG_nae h).elim, fun h ↦ absurd h (by decide)⟩
  have hadj_8 : ∀ x : Fin 10, G.Adj (f 8) (f x) ↔ exceptionE9bGraph.Adj 8 x := fun x ↦ by
    fin_cases x
    · exact ⟨fun h ↦ absurd ((hdb 0).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdb 1).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdb 2).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hdb 3).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hdb 4).mpr rfl).symm⟩
    · exact ⟨fun h ↦ absurd ((hdb 5).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (hG_nu0b h.symm).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hG_ab.symm⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hG_be⟩
  have hadj_9 : ∀ x : Fin 10, G.Adj (f 9) (f x) ↔ exceptionE9bGraph.Adj 9 x := fun x ↦ by
    fin_cases x
    · exact ⟨fun h ↦ absurd ((hde 0).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hde 1).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hde 2).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hde 3).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hde 4).mp h.symm) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ((hde 5).mpr rfl).symm⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hG_eu0⟩
    · exact ⟨fun h ↦ (hG_nae h.symm).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hG_be.symm⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
  have h6_iff : ∀ p q : Fin 6,
      (q = finRotate 6 p ∨ q = (finRotate 6).symm p) ↔
      exceptionE9bGraph.Adj ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ := by decide
  let iso : exceptionE9bGraph ≃g G :=
    { toEquiv := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
      map_rel_iff' := by
        intro p q; change G.Adj (f p) (f q) ↔ exceptionE9bGraph.Adj p q
        by_cases hp6 : p = 6; · subst hp6; exact hadj_6 q
        by_cases hp7 : p = 7; · subst hp7; exact hadj_7 q
        by_cases hp8 : p = 8; · subst hp8; exact hadj_8 q
        by_cases hp9 : p = 9; · subst hp9; exact hadj_9 q
        by_cases hq6 : q = 6
        · subst hq6; rw [G.adj_comm, exceptionE9bGraph.adj_comm]; exact hadj_6 p
        by_cases hq7 : q = 7
        · subst hq7; rw [G.adj_comm, exceptionE9bGraph.adj_comm]; exact hadj_7 p
        by_cases hq8 : q = 8
        · subst hq8; rw [G.adj_comm, exceptionE9bGraph.adj_comm]; exact hadj_8 p
        by_cases hq9 : q = 9
        · subst hq9; rw [G.adj_comm, exceptionE9bGraph.adj_comm]; exact hadj_9 p
        have hp : p.1 < 6 := by omega
        have hq : q.1 < 6 := by omega
        rw [show f p = d ⟨p.1, hp⟩ by simpa using hfd ⟨p.1, hp⟩,
          show f q = d ⟨q.1, hq⟩ by simpa using hfd ⟨q.1, hq⟩,
          show exceptionE9bGraph.Adj p q ↔
            exceptionE9bGraph.Adj ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ from Iff.rfl,
          ← h6_iff ⟨p.1, hp⟩ ⟨q.1, hq⟩]
        exact ⟨hd_nc _ _, fun h ↦ h.elim (fun h1 ↦ h1 ▸ hd_adj _) (fun h2 ↦ by
          rw [h2]; have := hd_adj ((finRotate 6).symm ⟨p.1, hp⟩)
          rw [Equiv.apply_symm_apply] at this; exact this.symm)⟩ }
  exact ⟨iso.symm⟩

end ExceptionIsomorphisms

section OuterSixCase

variable {V : Type*}

/-- **Case 4a of Lemma 3 (`k = 6`, non-injective outer walk)**: if `m + 5 = 2n` and the outer
`6`-walk is not injective, then `G` has a degree-`1` leaf on the outer face; deleting it and
applying Lemma 2 yields `E1` (`n = 4, m = 3`) or `E3` (`C_4` + pendant vertex). -/
theorem outer_six_not_inj_cases [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (ht : Real.pi / 3 < totalAngularResolution G ν)
    (hk6 : planeUnboundedCellSize G ν = 6)
    (hm_eq : G.edgeSet.ncard + 5 = 2 * Nat.card V)
    (hnot : ¬ Injective (fun i : Fin (planeUnboundedCellSize G ν) ↦
      outerFaceVert hP hconn he i.1)) :
    IsExceptionE1 G ∨ Nonempty (G ≃g exceptionE3Graph) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have hcf : G.CliqueFree 3 := cliqueFree_three_of_pi_div_three_lt_tar hD ht
  have hno_tri : ∀ a b d : V, G.Adj a b → G.Adj b d → ¬ G.Adj a d := fun a b d hab hbd had ↦
    hcf {a, b, d} ⟨by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbd |
        exact hbd.symm | exact had | exact had.symm,
      by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbd.ne]
        · simp [hab.ne, had.ne]⟩
  let r := planeRotation hP
  let d : ℕ → Dart (planeListedGraph G) := outerFaceDart hP hconn he
  let v : ℕ → V := outerFaceVert hP hconn he
  have hv_adj : ∀ k : ℕ, G.Adj (v k) (v (k + 1)) := outerFaceVert_adj hP hconn he
  have hd_step : ∀ k : ℕ, d (k + 1) = r.faceNext (d k) := fun k ↦ by
    dsimp only [d]; rw [outerFaceDart_eq, outerFaceDart_eq, pow_succ', Equiv.Perm.mul_apply]
  have hv_per : ∀ k : ℕ, v (k + 6) = v k := fun k ↦ by
    dsimp only [v]; rw [outerFaceVert_eq, outerFaceVert_eq, outerFaceDart_eq, outerFaceDart_eq]
    congr 1; rw [pow_add, Equiv.Perm.mul_apply, ← hk6, ← outerFaceDart_eq, outerFaceDart_pow_period]
  -- Non-injectivity on `Fin 6` + loopless + triangle-free forces `∃ t < 6, v t = v (t + 2)`!
  have hex_rep2 : ∃ t : ℕ, v t = v (t + 2) := by
    by_contra hno; push Not at hno
    apply hnot; intro i j hij
    have hi : i.1 < 6 := hk6 ▸ i.2
    have hj : j.1 < 6 := hk6 ▸ j.2
    have hcontra : ∀ a b : ℕ, a < b → b < 6 → v a = v b → False := fun a b hab hb heq ↦ by
      have hdiff : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = 4 ∨ b - a = 5 := by omega
      rcases hdiff with h1 | h2 | h3 | h4 | h5
      · exact (hv_adj a).ne (by rwa [show a + 1 = b by omega])
      · exact hno a (by rwa [show a + 2 = b by omega])
      · have ha1 := hv_adj a; have ha2 := hv_adj (a + 1); have ha3 := hv_adj (a + 2)
        rw [show a + 2 + 1 = b by omega, ← heq] at ha3
        exact hno_tri _ _ _ ha1 ha2 ha3.symm
      · exact hno b (by rw [show b + 2 = a + 6 by omega, hv_per]; exact heq.symm)
      · exact (hv_adj b).ne (by rw [show b + 1 = a + 6 by omega, hv_per]; exact heq.symm)
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hcontra i.1 j.1 hlt hj hij
    · exact hcontra j.1 i.1 hgt hi hij.symm
  obtain ⟨t, ht_eq⟩ := hex_rep2
  -- Show `d (t + 1) = (d t).reverse`, so `v (t + 1)` has degree `1` (unique neighbor `v t`)!
  have hd_rev : d (t + 1) = (d t).reverse := by
    have h1 : dartVert (d (t + 1)) = dartVert (d t).reverse := by
      have h := (dartVert_injective_iff _ _).mpr (faceNext_vertex_eq r (d t))
      rwa [← hd_step t] at h
    have h2 : dartVert (d (t + 1)).reverse = dartVert (d t) := by
      have h := (dartVert_injective_iff _ _).mpr (faceNext_vertex_eq r (d (t + 1)))
      rw [← hd_step (t + 1)] at h
      have hv2 : dartVert (d (t + 2)) = v (t + 2) := (outerFaceVert_eq _ _ _ _).symm
      have hv0 : dartVert (d t) = v t := (outerFaceVert_eq _ _ _ _).symm
      rw [← h, hv2, hv0, ht_eq]
    exact dart_eq_of_vertices ((dartVert_injective_iff _ _).mp h1)
      ((dartVert_injective_iff _ _).mp (by rw [Dart.reverse_reverse]; exact h2))
  have hrot_fix : r.rotate (d t).reverse = (d t).reverse := by
    have h1 : r.faceNext (d t) = (d t).reverse := (hd_step t).symm.trans hd_rev
    change r.rotate.symm (d t).reverse = (d t).reverse at h1
    exact (r.rotate.symm_apply_eq.mp h1).symm
  have hpow_fix : ∀ k : ℤ, (r.rotate ^ k) (d t).reverse = (d t).reverse := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hrot_fix]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by ring, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ih]
      exact r.rotate.symm_apply_eq.mpr hrot_fix.symm
  set v0 : V := dartVert (d t)
  set v1 : V := dartVert (d t).reverse
  have hv01 : G.Adj v1 v0 := (dart_adj (d t)).symm
  have huniq_v1 : ∀ y : V, G.Adj v1 y → y = v0 := by
    intro y hy
    obtain ⟨e, ⟨he1, he2⟩, _⟩ := exists_unique_dart_of_adj hy
    obtain ⟨k, hk⟩ :=
      (r.sameCycle_iff (d t).reverse e).mpr ((dartVert_injective_iff _ _).mp he1.symm)
    have heq : (d t).reverse = e := (hpow_fix k).symm.trans hk
    rw [← he2, ← heq, Dart.reverse_reverse]
  -- Delete the leaf `v1`: `G' = G.induce {x | x ≠ v1}` is connected with `n' = n - 1, m' = m - 1`!
  let V' := {x : V // x ≠ v1}
  let G' : SimpleGraph V' := G.induce {x : V | x ≠ v1}
  let ν' : V' → ℂ := ν ∘ Subtype.val
  have hP' : IsPlaneStraightLineDrawing G' ν' := induce_isPlaneStraightLineDrawing hP _
  have ht' : Real.pi / 3 < totalAngularResolution G' ν' := lt_of_lt_of_le ht (tar_le_induce _)
  have hconn' : G'.Connected := by
    have : Nonempty V' := ⟨⟨v0, hv01.ne.symm⟩⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    obtain ⟨w⟩ := hconn x.1 y.1
    let p := w.toPath
    have hp_no_v1 : ∀ z ∈ p.1.support, z ≠ v1 := by
      intro z hz hzv1
      subst hzv1
      -- Since `x.1 ≠ v1` and `y.1 ≠ v1`, `v1` must occur strictly inside `p.1`, forcing duplicate
      -- neighbor `v0`, contradicting `p.2.support_nodup`!
      have hwalk : ∀ {a b : V} (wk : G.Walk a b), wk.IsPath → a ≠ v1 → b ≠ v1 →
          v1 ∉ wk.support := by
        intro a b wk hpath ha hb hmem
        induction wk with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem; exact ha hmem.symm
        | @cons a b c hab wk' ih =>
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
          rcases hmem with h | h
          · exact ha h.symm
          · by_cases hbv : b = v1
            · subst hbv
              cases wk' with
              | nil => exact hb rfl
              | @cons _ d _ hbd wk'' =>
                have ha0 : a = v0 := huniq_v1 a hab.symm
                have hd0 : d = v0 := huniq_v1 d hbd
                have hnodup := hpath.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
                exact hnodup.1 (Or.inr (ha0 ▸ hd0 ▸ SimpleGraph.Walk.start_mem_support wk''))
            · exact ih hpath.of_cons hbv hb h
      exact hwalk p.1 p.2 x.2 y.2 hz
    have hlift : ∀ {a b : V} (wk : G.Walk a b) (ha : a ≠ v1) (hb : b ≠ v1),
        (∀ z ∈ wk.support, z ≠ v1) → G'.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b wk
      induction wk with
      | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab wk' ih =>
        intro ha hc hall
        have hb : b ≠ v1 := hall b (by simp)
        exact (SimpleGraph.Adj.reachable (show G'.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)).trans
          (ih hb hc fun z hz ↦ hall z (by simp [hz]))
    exact hlift p.1 x.2 y.2 hp_no_v1
  have hn_split : Nat.card V' + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 : Fintype.card V' = (Finset.univ.erase v1).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v1), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v1⟩
    omega
  have hm_split : G'.edgeSet.ncard + 1 = G.edgeSet.ncard := by
    let mapI : Sym2 V' ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    let E_in : Finset (Sym2 V) := G'.edgeFinset.map mapI
    have hnot : s(v1, v0) ∉ E_in := by
      intro hm; obtain ⟨e', _, he'⟩ := Finset.mem_map.mp hm
      induction e' using Sym2.ind with | _ a b =>
      change s(a.1, b.1) = s(v1, v0) at he'
      rcases Sym2.eq_iff.mp he' with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact a.2 h1
      · exact b.2 h2
    have hpart : G.edgeFinset = insert s(v1, v0) E_in := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
        E_in, Finset.mem_map, mapI, Function.Embedding.coeFn_mk]
      constructor
      · intro hxy
        by_cases hx : x = v1
        · subst hx; left; rw [huniq_v1 y hxy]
        · by_cases hy : y = v1
          · subst hy; left; rw [huniq_v1 x hxy.symm, Sym2.eq_swap]
          · right; exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
      · rintro (h | ⟨e', he', h⟩)
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hv01
          · exact hv01.symm
        · induction e' using Sym2.ind with | _ a b =>
          change s(a.1, b.1) = s(x, y) at h
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he'
          · exact he'.symm
    have h1 : G.edgeSet.ncard = G.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
    have h2 : G'.edgeSet.ncard = G'.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
    rw [h1, h2, hpart, Finset.card_insert_of_notMem hnot, Finset.card_map]
  -- Show `4 ≤ Nat.card V`, hence `3 ≤ Nat.card V'`!
  have hn_ge4 : 4 ≤ Nat.card V := by
    by_contra hlt
    have hn_le3 : Nat.card V ≤ 3 := by omega
    have hm_le : G.edgeSet.ncard ≤ 1 := by omega
    -- Wait: `m + 5 = 2n` and `n ≤ 3` gives `n = 3, m = 1`, impossible for a connected graph!
    have hn3 : Nat.card V = 3 := by omega
    have hm1 : G.edgeSet.ncard = 1 := by omega
    have hcardE : G.edgeFinset.card = 1 := by
      have : G.edgeSet.ncard = G.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
      omega
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcardE
    induction e using Sym2.ind with | _ a b =>
    have hsub : (Finset.univ : Finset V).card = 3 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hn3]
    have hne_sdiff : ((Finset.univ : Finset V) \ {a, b}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub2 : (Finset.univ : Finset V) ⊆ {a, b} := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle2 := (Finset.card_le_card hsub2).trans (Finset.card_insert_le a {b})
      simp only [Finset.card_singleton] at hle2
      omega
    obtain ⟨z, hz⟩ := hne_sdiff
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hz
    obtain ⟨wk⟩ := hconn z a
    cases wk with
    | nil => exact hz.1 rfl
    | @cons _ w _ hzw _ =>
      have hm : s(z, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hzw
      rw [he_eq, Finset.mem_singleton] at hm
      rcases Sym2.eq_iff.mp hm with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hz.1 h1
      · exact hz.2 h1
  -- Apply Lemma 2 (`lemma_two_n_sub_five`) to `G'` (`m' + 4 = 2n'`)!
  have hnot5 : ¬ (G'.edgeSet.ncard + 5 ≤ 2 * Nat.card V') := by omega
  have hor : (Nat.card V' = 3 ∧ G'.edgeSet.ncard = 2) ∨
      (Nat.card V' = 4 ∧ G'.edgeSet.ncard = 4) := by
    by_contra hno; push Not at hno
    exact hnot5 (lemma_two_n_sub_five hP' hconn' (by omega) ht'
      (fun ⟨h1, h2⟩ ↦ hno.1 h1 h2) (fun ⟨h1, h2⟩ ↦ hno.2 h1 h2))
  rcases hor with ⟨hn3, hm2⟩ | ⟨hn4, hm4⟩
  · left; exact isExceptionE1_of_connected_edges hconn (by omega) (by omega)
  · right
    have hcf' : G'.CliqueFree 3 := cliqueFree_three_of_pi_div_three_lt_tar
      (isPlaneStraightLineDrawing_iff.mp hP').1 ht'
    obtain ⟨e⟩ := isExceptionE2_of_card_four_four hn4 hm4 hcf'
    let c : Fin 4 → V := fun i ↦ (e.symm i).1
    have hc_inj : Injective c := Subtype.val_injective.comp e.symm.injective
    have hc_adj : ∀ i : Fin 4, G.Adj (c i) (c (finRotate 4 i)) := fun i ↦ by
      have h : exceptionE2Graph.Adj i (finRotate 4 i) := by fin_cases i <;> decide
      exact (e.symm.map_rel_iff).mpr h
    refine isExceptionE3_of_cycle_pendant hcf c v1 hc_inj
      (fun i h ↦ (e.symm i).2 h.symm)
      (fun x ↦ by
        by_cases hx : x = v1
        · exact Or.inl hx
        · right; exact ⟨e ⟨x, hx⟩, by simp [c]⟩)
      hc_adj (e ⟨v0, hv01.ne.symm⟩) (by simpa [c] using hv01) (fun j hj ↦ by
        have hv : c j = v0 := huniq_v1 (c j) hj
        apply e.symm.injective
        rw [RelIso.symm_apply_apply]
        exact Subtype.ext hv)

/-- **Subcase 4b-i of Lemma 3 (`k = 6`, chorded outer `6`-cycle)**: if a simple outer `6`-cycle
`c` of a connected plane drawing with `TAR > 60°` and `m + 5 = 2n` has an opposite chord, then
`G ≃g exceptionE7Graph`. -/
theorem outer_six_chord_case [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP_rot : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    (hm_eq : G.edgeSet.ncard + 5 = 2 * Nat.card V)
    {c : Fin 6 → V} (hc_inj : Injective c)
    (hc_adj : ∀ i : Fin 6, G.Adj (c i) (c (finRotate 6 i)))
    (hc_ccw : IsCCWSimplePolygon (ν ∘ c))
    (hc_enc : ∀ v : V, v ∉ Set.range c →
      polyParity ((fun w ↦ ξ * ν w) ∘ c) (ξ * ν v) = true)
    (hc_int : ∀ (i : Fin 6) (u : V), G.Adj (c i) u →
      u ≠ c (finRotate 6 i) → u ≠ c ((finRotate 6).symm i) →
      sbtw ((ν (c (finRotate 6 i)) - ν (c i)).arg : Real.Angle)
        ((ν u - ν (c i)).arg : Real.Angle)
        ((ν (c ((finRotate 6).symm i)) - ν (c i)).arg : Real.Angle))
    (hchord_opp : ∀ i j : Fin 6, G.Adj (c i) (c j) →
      j = finRotate 6 i ∨ j = (finRotate 6).symm i ∨ j = (finRotate 6 ^ 3) i)
    (hhas_chord : ∃ i₀ : Fin 6, G.Adj (c i₀) (c ((finRotate 6 ^ 3) i₀))) :
    Nonempty (G ≃g exceptionE7Graph) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  let νr : V → ℂ := fun w ↦ ξ * ν w
  let S : Finset V := Finset.univ.image c
  have hS_card : S.card = 6 := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hmem_S : ∀ x : V, x ∈ S ↔ x ∈ Set.range c := fun x ↦ by simp [S]
  let V' := {x : V // x ∉ S}
  let G' : SimpleGraph V' := G.induce {x : V | x ∉ S}
  let ν' : V' → ℂ := ν ∘ Subtype.val
  have hP'_ind : IsPlaneStraightLineDrawing G' ν' := induce_isPlaneStraightLineDrawing hP _
  have ht'_ind : Real.pi / 3 < totalAngularResolution G' ν' := lt_of_lt_of_le ht (tar_le_induce _)
  have hn_split : Nat.card V' + 6 = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 : Fintype.card V' = (Finset.univ \ S).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS_card]
    have hle : 6 ≤ Fintype.card V := hS_card ▸ Finset.card_le_univ S
    omega
  obtain ⟨i₀, hch0⟩ := hhas_chord
  let d : Fin 6 → V := c ∘ ⇑(finRotate 6 ^ i₀.1)
  have hd_inj : Injective d := hc_inj.comp (finRotate 6 ^ i₀.1).injective
  have hd_adj : ∀ k : Fin 6, G.Adj (d k) (d (finRotate 6 k)) := fun k ↦ by
    have hcomm : (finRotate 6 ^ i₀.1) (finRotate 6 k) =
        finRotate 6 ((finRotate 6 ^ i₀.1) k) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
    simpa only [d, Function.comp_apply, hcomm] using hc_adj ((finRotate 6 ^ i₀.1) k)
  have hd_ccw : IsCCWSimplePolygon (ν ∘ d) :=
    isCCWSimplePolygon_comp_finRotate_pow (by omega) hc_ccw i₀.1
  have hd_rg : Set.range d = Set.range c := by
    ext x; simp only [Set.mem_range, d, Function.comp_apply]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, hk⟩, fun ⟨k, hk⟩ ↦ ⟨(finRotate 6 ^ i₀.1).symm k, by
      rw [Equiv.apply_symm_apply]; exact hk⟩⟩
  have hd_enc : ∀ v : V, v ∉ Set.range d → polyParity (νr ∘ d) (νr v) = true := fun v hv ↦ by
    rw [show νr ∘ d = (νr ∘ c) ∘ ⇑(finRotate 6 ^ i₀.1) from rfl, polyParity_comp_finRotate_pow]
    exact hc_enc v (hd_rg ▸ hv)
  have hd_int : ∀ (k : Fin 6) (u : V), G.Adj (d k) u →
      u ≠ d (finRotate 6 k) → u ≠ d ((finRotate 6).symm k) →
      sbtw ((ν (d (finRotate 6 k)) - ν (d k)).arg : Real.Angle)
        ((ν u - ν (d k)).arg : Real.Angle)
        ((ν (d ((finRotate 6).symm k)) - ν (d k)).arg : Real.Angle) := by
    intro k u hadj h1 h2
    have hcomm : ∀ x : Fin 6, (finRotate 6 ^ i₀.1) (finRotate 6 x) =
        finRotate 6 ((finRotate 6 ^ i₀.1) x) := fun x ↦ by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
    have hcomm_s : (finRotate 6 ^ i₀.1) ((finRotate 6).symm k) =
        (finRotate 6).symm ((finRotate 6 ^ i₀.1) k) := by
      apply (finRotate 6).injective
      rw [Equiv.apply_symm_apply, ← hcomm, Equiv.apply_symm_apply]
    simpa only [d, Function.comp_apply, hcomm k, hcomm_s] using
      hc_int ((finRotate 6 ^ i₀.1) k) u hadj
        (by simpa only [d, Function.comp_apply, hcomm k] using h1)
        (by simpa only [d, Function.comp_apply, hcomm_s] using h2)
  have hd03 : G.Adj (d 0) (d 3) := by
    have h0 : (finRotate 6 ^ i₀.1) 0 = i₀ := by fin_cases i₀ <;> decide
    have h3 : (finRotate 6 ^ i₀.1) 3 = (finRotate 6 ^ 3) i₀ := by fin_cases i₀ <;> decide
    simpa only [d, Function.comp_apply, h0, h3] using hch0
  let Q₁ : Fin 4 → V := ![d 0, d 1, d 2, d 3]
  let Q₂ : Fin 4 → V := ![d 0, d 3, d 4, d 5]
  have hQ₁_inj : Injective Q₁ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      (exfalso; simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
       exact absurd (hd_inj hab) (by decide))
  have hQ₁_adj : ∀ j : Fin 4, G.Adj (Q₁ j) (Q₁ (finRotate 4 j)) := fun j ↦ by
    fin_cases j
    · exact hd_adj 0
    · exact hd_adj 1
    · exact hd_adj 2
    · exact hd03.symm
  have hQ₂_inj : Injective Q₂ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      (exfalso; simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
       exact absurd (hd_inj hab) (by decide))
  have hQ₂_adj : ∀ j : Fin 4, G.Adj (Q₂ j) (Q₂ (finRotate 4 j)) := fun j ↦ by
    fin_cases j
    · exact hd03
    · exact hd_adj 3
    · exact hd_adj 4
    · exact hd_adj 5
  have hnot45 : ∀ k : Fin 6, (k = 4 ∨ k = 5) → d k ∉ Set.range Q₁ := by
    intro k hk ⟨j, hj⟩
    fin_cases j <;> simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj <;>
    rcases hk with rfl | rfl <;> exact absurd (hd_inj hj) (by decide)
  have hnot12 : ∀ k : Fin 6, (k = 1 ∨ k = 2) → d k ∉ Set.range Q₂ := by
    intro k hk ⟨j, hj⟩
    fin_cases j <;> simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj <;>
    rcases hk with rfl | rfl <;> exact absurd (hd_inj hj) (by decide)
  have hQ₁_info : ∀ k : Fin 6, (k = 4 ∨ k = 5) →
      IsCCWSimplePolygon (ν ∘ Q₁) ∧ polyParity (νr ∘ Q₁) (νr (d k)) = false := fun k hk ↦
    enclosing_subcycle_isCCW_and_polyParity_false hP hξ hP_rot hinj_im hmono (by omega)
      hd_adj hd_ccw hd_enc hd_int (by omega) hQ₁_inj hQ₁_adj
      (fun j i hji ↦ by
        fin_cases j <;> simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hji
        · have hi0 : i = 0 := (hd_inj hji).symm; subst hi0; left; rfl
        · have hi1 : i = 1 := (hd_inj hji).symm; subst hi1; left; rfl
        · have hi2 : i = 2 := (hd_inj hji).symm; subst hi2; left; rfl
        · have hi3 : i = 3 := (hd_inj hji).symm; subst hi3; right; rfl)
      (k₀ := k)
      (fun r hr ↦ by
        have hr45 : r = 4 ∨ r = 5 := by
          fin_cases r
          · exact (hr ⟨0, rfl⟩).elim
          · exact (hr ⟨1, rfl⟩).elim
          · exact (hr ⟨2, rfl⟩).elim
          · exact (hr ⟨3, rfl⟩).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        have h45 : G.Adj (d 4) (d 5) := hd_adj 4
        rcases hr45 with rfl | rfl <;> rcases hk with rfl | rfl
        · exact ⟨.nil, fun x hx ↦ by
            rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
            rw [hx]; exact hnot45 4 (Or.inl rfl)⟩
        · exact ⟨.cons h45 .nil, fun x hx ↦ by
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hnot45 4 (Or.inl rfl)
            · exact hnot45 5 (Or.inr rfl)⟩
        · exact ⟨.cons h45.symm .nil, fun x hx ↦ by
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hnot45 5 (Or.inr rfl)
            · exact hnot45 4 (Or.inl rfl)⟩
        · exact ⟨.nil, fun x hx ↦ by
            rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
            rw [hx]; exact hnot45 5 (Or.inr rfl)⟩)
      ⟨3, 3, rfl, hnot45 4 (Or.inl rfl), fun h ↦ absurd (hd_inj h) (by decide), rfl⟩
  have hQ₂_info : ∀ k : Fin 6, (k = 1 ∨ k = 2) →
      IsCCWSimplePolygon (ν ∘ Q₂) ∧ polyParity (νr ∘ Q₂) (νr (d k)) = false := fun k hk ↦
    enclosing_subcycle_isCCW_and_polyParity_false hP hξ hP_rot hinj_im hmono (by omega)
      hd_adj hd_ccw hd_enc hd_int (by omega) hQ₂_inj hQ₂_adj
      (fun j i hji ↦ by
        fin_cases j <;> simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hji
        · have hi0 : i = 0 := (hd_inj hji).symm; subst hi0; right; rfl
        · have hi3 : i = 3 := (hd_inj hji).symm; subst hi3; left; rfl
        · have hi4 : i = 4 := (hd_inj hji).symm; subst hi4; left; rfl
        · have hi5 : i = 5 := (hd_inj hji).symm; subst hi5; left; rfl)
      (k₀ := k)
      (fun r hr ↦ by
        have hr12 : r = 1 ∨ r = 2 := by
          fin_cases r
          · exact (hr ⟨0, rfl⟩).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hr ⟨1, rfl⟩).elim
          · exact (hr ⟨2, rfl⟩).elim
          · exact (hr ⟨3, rfl⟩).elim
        have h12 : G.Adj (d 1) (d 2) := hd_adj 1
        rcases hr12 with rfl | rfl <;> rcases hk with rfl | rfl
        · exact ⟨.nil, fun x hx ↦ by
            rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
            rw [hx]; exact hnot12 1 (Or.inl rfl)⟩
        · exact ⟨.cons h12 .nil, fun x hx ↦ by
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hnot12 1 (Or.inl rfl)
            · exact hnot12 2 (Or.inr rfl)⟩
        · exact ⟨.cons h12.symm .nil, fun x hx ↦ by
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hnot12 2 (Or.inr rfl)
            · exact hnot12 1 (Or.inl rfl)⟩
        · exact ⟨.nil, fun x hx ↦ by
            rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
            rw [hx]; exact hnot12 2 (Or.inr rfl)⟩)
      ⟨0, 0, rfl, hnot12 1 (Or.inl rfl), fun h ↦ absurd (hd_inj h) (by decide), rfl⟩
  -- No second chord `d 1 — d 4` or `d 2 — d 5` can exist!
  have hno_ch14 : ¬ G.Adj (d 1) (d 4) := fun h14 ↦ by
    have hccw1 := (hQ₁_info 4 (Or.inl rfl)).1
    have hhd1 := isHeightDistinctCCW_of_ccw_mul_left hξ hccw1 hinj_im hmono
    have hs := hd_int 1 (d 4) h14 (fun h ↦ absurd (hd_inj h) (by decide))
      (fun h ↦ absurd (hd_inj h) (by decide))
    have h14' : G.Adj (Q₁ 1) (d 4) := h14
    have hs' : sbtw ((νr (Q₁ (finRotate 4 1)) - νr (Q₁ 1)).arg : Real.Angle)
        ((νr (d 4) - νr (Q₁ 1)).arg : Real.Angle)
        ((νr (Q₁ ((finRotate 4).symm 1)) - νr (Q₁ 1)).arg : Real.Angle) := by
      simpa only [νr, Function.comp_apply, mul_sub] using (sbtw_arg_mul_left hξ
        (hccw1.1.edge_vec_ne_zero 1) (sub_ne_zero.mpr (hD.1.ne h14'.ne.symm))
        (hccw1.1.prev_vec_ne_zero 1)).mpr hs
    have htrue := (polyParity_eq_true_iff_sbtw_of_adj hP_rot hQ₁_adj hhd1
      (hnot45 4 (Or.inl rfl)) h14' (hinj_im.ne h14'.ne.symm)).mpr hs'
    exact Bool.false_ne_true ((hQ₁_info 4 (Or.inl rfl)).2.symm.trans htrue)
  have hno_ch25 : ¬ G.Adj (d 2) (d 5) := fun h25 ↦ by
    have hccw1 := (hQ₁_info 5 (Or.inr rfl)).1
    have hhd1 := isHeightDistinctCCW_of_ccw_mul_left hξ hccw1 hinj_im hmono
    have hs := hd_int 2 (d 5) h25 (fun h ↦ absurd (hd_inj h) (by decide))
      (fun h ↦ absurd (hd_inj h) (by decide))
    have h25' : G.Adj (Q₁ 2) (d 5) := h25
    have hs' : sbtw ((νr (Q₁ (finRotate 4 2)) - νr (Q₁ 2)).arg : Real.Angle)
        ((νr (d 5) - νr (Q₁ 2)).arg : Real.Angle)
        ((νr (Q₁ ((finRotate 4).symm 2)) - νr (Q₁ 2)).arg : Real.Angle) := by
      simpa only [νr, Function.comp_apply, mul_sub] using (sbtw_arg_mul_left hξ
        (hccw1.1.edge_vec_ne_zero 2) (sub_ne_zero.mpr (hD.1.ne h25'.ne.symm))
        (hccw1.1.prev_vec_ne_zero 2)).mpr hs
    have htrue := (polyParity_eq_true_iff_sbtw_of_adj hP_rot hQ₁_adj hhd1
      (hnot45 5 (Or.inr rfl)) h25' (hinj_im.ne h25'.ne.symm)).mpr hs'
    exact Bool.false_ne_true ((hQ₁_info 5 (Or.inr rfl)).2.symm.trans htrue)
  have hd_only : ∀ a b : Fin 6, G.Adj (d a) (d b) →
      b = finRotate 6 a ∨ b = (finRotate 6).symm a ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by
    intro a b hab
    have hcomm : ∀ x : Fin 6, (finRotate 6 ^ i₀.1) (finRotate 6 x) =
        finRotate 6 ((finRotate 6 ^ i₀.1) x) := fun x ↦ by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
    rcases hchord_opp _ _ hab with h | h | h
    · left; exact (finRotate 6 ^ i₀.1).injective (h.trans (hcomm a).symm)
    · right; left
      apply (finRotate 6 ^ i₀.1).injective; apply (finRotate 6).injective
      rw [h, Equiv.apply_symm_apply, ← hcomm, Equiv.apply_symm_apply]
    · have hcomm3 : (finRotate 6 ^ i₀.1) ((finRotate 6 ^ 3) a) =
          (finRotate 6 ^ 3) ((finRotate 6 ^ i₀.1) a) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add]
      have hb3 : b = (finRotate 6 ^ 3) a := (finRotate 6 ^ i₀.1).injective (h.trans hcomm3.symm)
      subst hb3
      fin_cases a
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact (hno_ch14 hab).elim
      · exact (hno_ch25 hab).elim
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact (hno_ch14 hab.symm).elim
      · exact (hno_ch25 hab.symm).elim
  -- Bound crossing edges `E_d` (`d k — u`, `u ∉ S`) by `≤ 2` (`≤ 1` in `Q₁` and `≤ 1` in `Q₂`).
  let E_d : Finset (Fin 6 × V) := Finset.univ.filter fun p : Fin 6 × V ↦
    p.2 ∉ S ∧ G.Adj (d p.1) p.2
  have hE1_le : (E_d.filter fun p ↦ polyParity (νr ∘ Q₁) (νr p.2) = true).card ≤ 1 := by
    by_contra hgt
    have hge2 : 1 < (E_d.filter fun p ↦ polyParity (νr ∘ Q₁) (νr p.2) = true).card := by omega
    obtain ⟨p₁, hp1, p₂, hp2, hne⟩ := Finset.one_lt_card.mp hge2
    have hp1' := Finset.mem_filter.mp hp1; have hp1e := (Finset.mem_filter.mp hp1'.1).2
    have hp2' := Finset.mem_filter.mp hp2; have hp2e := (Finset.mem_filter.mp hp2'.1).2
    have hnotQ1 : ∀ u : V, u ∉ S → u ∉ Set.range Q₁ := fun u hu ⟨j, hj⟩ ↦ by
      apply hu; rw [hmem_S, ← hd_rg]
      fin_cases j <;> simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj <;> exact ⟨_, hj⟩
    have hmemQ1 : ∀ p : Fin 6 × V, p.2 ∉ S → G.Adj (d p.1) p.2 →
        polyParity (νr ∘ Q₁) (νr p.2) = true → ∃ j : Fin 4, Q₁ j = d p.1 := by
      rintro ⟨k, u⟩ hu hadj hpar
      by_contra hno
      have hdk_n : d k ∉ Set.range Q₁ := fun ⟨j, hj⟩ ↦ hno ⟨j, hj⟩
      have hk45 : k = 4 ∨ k = 5 := by
        fin_cases k
        · exact (hdk_n ⟨0, rfl⟩).elim
        · exact (hdk_n ⟨1, rfl⟩).elim
        · exact (hdk_n ⟨2, rfl⟩).elim
        · exact (hdk_n ⟨3, rfl⟩).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact Bool.false_ne_true ((hQ₁_info k hk45).2.symm.trans
        ((polyParity_eq_of_adj_disjoint hP_rot hinj_im hQ₁_adj hadj hdk_n
          (hnotQ1 _ hu)).trans hpar))
    obtain ⟨j₁, hj₁⟩ := hmemQ1 p₁ hp1e.1 hp1e.2 hp1'.2
    obtain ⟨j₂, hj₂⟩ := hmemQ1 p₂ hp2e.1 hp2e.2 hp2'.2
    exact not_two_edges_into_four_cycle hP ht hξ hP_rot hinj_im hmono hQ₁_inj hQ₁_adj
      (i₁ := j₁) (i₂ := j₂) (u₁ := p₁.2) (u₂ := p₂.2)
      (fun h ↦ hne (Prod.ext (hd_inj (hj₁.symm.trans (by rw [(Prod.mk.inj h).1]; exact hj₂)))
        (Prod.mk.inj h).2))
      ⟨hnotQ1 _ hp1e.1, hp1'.2, hj₁.symm ▸ hp1e.2⟩ ⟨hnotQ1 _ hp2e.1, hp2'.2, hj₂.symm ▸ hp2e.2⟩
  have hE2_le : (E_d.filter fun p ↦ polyParity (νr ∘ Q₁) (νr p.2) = false).card ≤ 1 := by
    by_contra hgt
    have hge2 : 1 < (E_d.filter fun p ↦ polyParity (νr ∘ Q₁) (νr p.2) = false).card := by omega
    obtain ⟨p₁, hp1, p₂, hp2, hne⟩ := Finset.one_lt_card.mp hge2
    have hp1' := Finset.mem_filter.mp hp1; have hp1e := (Finset.mem_filter.mp hp1'.1).2
    have hp2' := Finset.mem_filter.mp hp2; have hp2e := (Finset.mem_filter.mp hp2'.1).2
    have hparQ2 : ∀ u : V, u ∉ S → polyParity (νr ∘ Q₁) (νr u) = false →
        polyParity (νr ∘ Q₂) (νr u) = true := by
      intro u hu hf
      have hxor := polyParity_six_chord_xor (P := νr ∘ d) (z := νr u)
      have h1e : ![(νr ∘ d) 0, (νr ∘ d) 1, (νr ∘ d) 2, (νr ∘ d) 3] = νr ∘ Q₁ := by
        ext k; fin_cases k <;> rfl
      have h2e : ![(νr ∘ d) 0, (νr ∘ d) 3, (νr ∘ d) 4, (νr ∘ d) 5] = νr ∘ Q₂ := by
        ext k; fin_cases k <;> rfl
      have hu_nd : u ∉ Set.range d := fun hm ↦ hu ((hmem_S u).mpr (hd_rg ▸ hm))
      rw [h1e, h2e, hd_enc u hu_nd, hf, Bool.false_xor] at hxor
      exact hxor.symm
    have hnotQ2 : ∀ u : V, u ∉ S → u ∉ Set.range Q₂ := fun u hu ⟨j, hj⟩ ↦ by
      apply hu; rw [hmem_S, ← hd_rg]
      fin_cases j <;> simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj <;> exact ⟨_, hj⟩
    have hmemQ2 : ∀ p : Fin 6 × V, p.2 ∉ S → G.Adj (d p.1) p.2 →
        polyParity (νr ∘ Q₂) (νr p.2) = true → ∃ j : Fin 4, Q₂ j = d p.1 := by
      rintro ⟨k, u⟩ hu hadj hpar
      by_contra hno
      have hdk_n : d k ∉ Set.range Q₂ := fun ⟨j, hj⟩ ↦ hno ⟨j, hj⟩
      have hk12 : k = 1 ∨ k = 2 := by
        fin_cases k
        · exact (hdk_n ⟨0, rfl⟩).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hdk_n ⟨1, rfl⟩).elim
        · exact (hdk_n ⟨2, rfl⟩).elim
        · exact (hdk_n ⟨3, rfl⟩).elim
      exact Bool.false_ne_true ((hQ₂_info k hk12).2.symm.trans
        ((polyParity_eq_of_adj_disjoint hP_rot hinj_im hQ₂_adj hadj hdk_n
          (hnotQ2 _ hu)).trans hpar))
    have hq2_1 := hparQ2 _ hp1e.1 hp1'.2; have hq2_2 := hparQ2 _ hp2e.1 hp2'.2
    obtain ⟨j₁, hj₁⟩ := hmemQ2 p₁ hp1e.1 hp1e.2 hq2_1
    obtain ⟨j₂, hj₂⟩ := hmemQ2 p₂ hp2e.1 hp2e.2 hq2_2
    exact not_two_edges_into_four_cycle hP ht hξ hP_rot hinj_im hmono hQ₂_inj hQ₂_adj
      (i₁ := j₁) (i₂ := j₂) (u₁ := p₁.2) (u₂ := p₂.2)
      (fun h ↦ hne (Prod.ext (hd_inj (hj₁.symm.trans (by rw [(Prod.mk.inj h).1]; exact hj₂)))
        (Prod.mk.inj h).2))
      ⟨hnotQ2 _ hp1e.1, hq2_1, hj₁.symm ▸ hp1e.2⟩ ⟨hnotQ2 _ hp2e.1, hq2_2, hj₂.symm ▸ hp2e.2⟩
  have hEd_le2 : E_d.card ≤ 2 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := E_d)
      (p := fun p ↦ polyParity (νr ∘ Q₁) (νr p.2) = true)
    have hneg : (E_d.filter fun p ↦ ¬ polyParity (νr ∘ Q₁) (νr p.2) = true) =
        (E_d.filter fun p ↦ polyParity (νr ∘ Q₁) (νr p.2) = false) := by
      ext p; simp only [Finset.mem_filter, Bool.not_eq_true]
    rw [hneg] at hsplit; omega
  -- Count total edges: `m = m' + E_d.card + 7`!
  have hm_ch_split : G'.edgeSet.ncard + E_d.card + 7 = G.edgeSet.ncard := by
    let E_cyc : Finset (Sym2 V) := Finset.univ.image fun k : Fin 6 ↦ s(d k, d (finRotate 6 k))
    have hE_cyc_card : E_cyc.card = 6 := by
      rw [Finset.card_image_of_injective _ fun a b h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hd_inj h1
        · exfalso
          have ha := hd_inj h1; have hb := hd_inj h2
          exact finRotate_ne_symm (by omega) a (hb.trans (by rw [ha, Equiv.symm_apply_apply]))]
      rw [Finset.card_univ, Fintype.card_fin]
    have hch_n : s(d 0, d 3) ∉ E_cyc := by
      intro hm; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
      rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hk0 := hd_inj h1; subst hk0; exact absurd (hd_inj h2) (by decide)
      · have hk3 := hd_inj h1; subst hk3; exact absurd (hd_inj h2) (by decide)
    let E_out : Finset (Sym2 V) := insert s(d 0, d 3) E_cyc
    have hE_out_card : E_out.card = 7 := by
      rw [Finset.card_insert_of_notMem hch_n, hE_cyc_card]
    let mapC : Fin 6 × V → Sym2 V := fun p ↦ s(d p.1, p.2)
    have hmapC_inj : Set.InjOn mapC E_d := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (hd_inj h1) h2
      · exact (hb'.1 ((hmem_S _).mpr (hd_rg ▸ ⟨a.1, h1⟩))).elim
    let E_cr : Finset (Sym2 V) := E_d.image mapC
    let mapI : Sym2 V' ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    let E_in : Finset (Sym2 V) := G'.edgeFinset.map mapI
    have hd1 : Disjoint E_out E_cr := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2
      have hp' := (Finset.mem_filter.mp hp).2
      rcases Finset.mem_insert.mp h1 with h | h
      · rcases Sym2.eq_iff.mp h with ⟨_, h2'⟩ | ⟨_, h2'⟩
        · exact hp'.1 ((hmem_S _).mpr (hd_rg ▸ ⟨3, h2'.symm⟩))
        · exact hp'.1 ((hmem_S _).mpr (hd_rg ▸ ⟨0, h2'.symm⟩))
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
        rcases Sym2.eq_iff.mp hk with ⟨_, h2'⟩ | ⟨h1', _⟩
        · exact hp'.1 ((hmem_S _).mpr (hd_rg ▸ ⟨_, h2'⟩))
        · exact hp'.1 ((hmem_S _).mpr (hd_rg ▸ ⟨_, h1'⟩))
    have hd2 : Disjoint (E_out ∪ E_cr) E_in := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp h2
      induction e' using Sym2.ind with | _ a b =>
      change s(a.1, b.1) ∈ E_out ∪ E_cr at h1
      rcases Finset.mem_union.mp h1 with ho | hcr
      · rcases Finset.mem_insert.mp ho with h | h
        · rcases Sym2.eq_iff.mp h with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact a.2 ((hmem_S _).mpr (hd_rg ▸ ⟨0, h1'.symm⟩))
          · exact b.2 ((hmem_S _).mpr (hd_rg ▸ ⟨0, h2'.symm⟩))
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
          rcases Sym2.eq_iff.mp hk with ⟨h1', _⟩ | ⟨h1', _⟩
          · exact a.2 ((hmem_S _).mpr (hd_rg ▸ ⟨k, h1'⟩))
          · exact b.2 ((hmem_S _).mpr (hd_rg ▸ ⟨k, h1'⟩))
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hcr
        rcases Sym2.eq_iff.mp hp with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact a.2 ((hmem_S _).mpr (hd_rg ▸ ⟨p.1, h1'⟩))
        · exact b.2 ((hmem_S _).mpr (hd_rg ▸ ⟨p.1, h1'⟩))
    have hpart : G.edgeFinset = (E_out ∪ E_cr) ∪ E_in := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        E_out, Finset.mem_insert, E_cyc, E_cr, E_in, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_map, E_d, Finset.mem_filter, mapC, mapI,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hxy
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · left; left
          obtain ⟨a, rfl⟩ := hd_rg ▸ (hmem_S x).mp hx
          obtain ⟨b, rfl⟩ := hd_rg ▸ (hmem_S y).mp hy
          rcases hd_only a b hxy with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨a, rfl⟩
          · exact Or.inr ⟨(finRotate 6).symm a, by rw [Equiv.apply_symm_apply, Sym2.eq_swap]⟩
          · exact Or.inl rfl
          · exact Or.inl Sym2.eq_swap
        · left; right
          obtain ⟨a, rfl⟩ := hd_rg ▸ (hmem_S x).mp hx
          exact ⟨(a, y), ⟨hy, hxy⟩, rfl⟩
        · left; right
          obtain ⟨b, rfl⟩ := hd_rg ▸ (hmem_S y).mp hy
          exact ⟨(b, x), ⟨hx, hxy.symm⟩, Sym2.eq_swap⟩
        · right; exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
      · rintro (((h | ⟨k, h⟩) | ⟨p, ⟨_, hadj⟩, h⟩) | ⟨e', he', h⟩)
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hd03
          · exact hd03.symm
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hd_adj k
          · exact (hd_adj k).symm
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj
          · exact hadj.symm
        · induction e' using Sym2.ind with | _ a b =>
          change s(a.1, b.1) = s(x, y) at h
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he'
          · exact he'.symm
    have h1 : G.edgeSet.ncard = G.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
    have h2 : G'.edgeSet.ncard = G'.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
    rw [h1, h2, hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hE_out_card, Finset.card_image_of_injOn hmapC_inj, Finset.card_map]
    omega
  -- `m' + E_d.card = 2n'` with `E_d.card ≤ 2`!
  by_cases hn'0 : Nat.card V' = 0
  · have hsurj : Surjective d := fun x ↦ by
      by_contra hnot
      have hx : x ∉ S := fun hm ↦ hnot (show x ∈ Set.range d from hd_rg ▸ (hmem_S x).mp hm)
      have hpos : 0 < Nat.card V' := Nat.card_pos_iff.mpr ⟨⟨⟨x, hx⟩⟩, inferInstance⟩
      omega
    exact iso_exceptionE7 hd_inj hsurj hd_adj hd03 hd_only
  · exfalso
    by_cases hn'1 : Nat.card V' = 1
    · obtain ⟨⟨u, hu⟩, hu_uniq⟩ := Nat.card_eq_one_iff_exists.mp hn'1
      have hm'0 : G'.edgeSet.ncard = 0 := by
        have : Subsingleton V' := ⟨fun a b ↦ (hu_uniq a).trans (hu_uniq b).symm⟩
        have hemp : G'.edgeSet = ∅ := by
          ext e; induction e using Sym2.ind with | _ a b =>
          simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
          intro hab; exact hab.ne (Subsingleton.elim a b)
        rw [hemp, Set.ncard_empty]
      have hEd_le1 : E_d.card ≤ 1 := by
        cases hp : polyParity (νr ∘ Q₁) (νr u)
        · have hsub : E_d ⊆ E_d.filter fun p ↦ polyParity (νr ∘ Q₁) (νr p.2) = false := by
            intro p hp'; refine Finset.mem_filter.mpr ⟨hp', ?_⟩
            have heq : p.2 = u :=
              congrArg Subtype.val (hu_uniq ⟨p.2, (Finset.mem_filter.mp hp').2.1⟩)
            rwa [heq]
          exact (Finset.card_le_card hsub).trans hE2_le
        · have hsub : E_d ⊆ E_d.filter fun p ↦ polyParity (νr ∘ Q₁) (νr p.2) = true := by
            intro p hp'; refine Finset.mem_filter.mpr ⟨hp', ?_⟩
            have heq : p.2 = u :=
              congrArg Subtype.val (hu_uniq ⟨p.2, (Finset.mem_filter.mp hp').2.1⟩)
            rwa [heq]
          exact (Finset.card_le_card hsub).trans hE1_le
      omega
    · by_cases hn'2 : Nat.card V' = 2
      · have hm'1 : G'.edgeSet.ncard ≤ 1 := by
          have hle := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G')
          rw [Nat.card_eq_fintype_card] at hn'2; rw [hn'2] at hle
          have h1 : G'.edgeSet.ncard = G'.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
          rw [h1]; exact hle
        omega
      · have hm'_le : G'.edgeSet.ncard + 4 ≤ 2 * Nat.card V' := by
          by_cases hconn' : G'.Connected
          · exact cor_two_n_sub_four (isPlaneStraightLineDrawing_iff.mp hP'_ind).1 hconn'
              (by omega) ht'_ind
          · rcases lemma_disconnected (isPlaneStraightLineDrawing_iff.mp hP'_ind).1 hconn'
              (by omega) ht'_ind with h | ⟨h3, h1⟩ <;> omega
        omega

end OuterSixCase

end Papers.arxiv_1908_06504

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

public import Papers.arxiv_1908_06504.OuterSixHelpers

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin

/-!
# Classification of Adjacent `(2, 2)` and Inner `P_3` Configurations in a `6`-Cycle

Proves `six_cycle_adj_two_two` (used for both `n' = 2` E8b and `P_3` `d_b = 2` elimination) and
`inner_p3_inside_chordless_six_cycle` (used for both `E9a` and, via deleting `c 1`, `E9b`).

## Main results

- `six_cycle_adj_two_two`: adjacent interior vertices with `2` neighbors each on a chordless
  enclosing CCW `6`-cycle must attach at `{0, 2}` and `{3, 5}` up to cyclic rotation.
- `inner_p3_inside_chordless_six_cycle`: an inner `P_3` with `5` crossing edges to a chordless
  enclosing CCW `6`-cycle must attach at `{0, 2}`, `{3}`, `{4, 0}` up to rotation and leaf swap.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Polygonal
open scoped Real

section InnerP3Main

variable {V : Type*}

private theorem finRotate6_pow_add2 (i k : Fin 6) :
    (finRotate 6 ^ (finRotate 6 (finRotate 6 i)).1) k =
      (finRotate 6 ^ i.1) (finRotate 6 (finRotate 6 k)) := by
  have hval : (finRotate 6 (finRotate 6 i)).1 = (i.1 + 2) % 6 := by fin_cases i <;> decide
  rw [hval]
  fin_cases i <;> fin_cases k <;>
    simp only [Nat.reduceAdd, Nat.reduceMod, pow_succ, pow_zero,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply] <;> decide

/-- Helper: given adjacent interior vertices `u, v` (`G.Adj u v`) inside a chordless enclosing CCW
`6`-cycle `Q`, if `|N_Q(u)| = 2` and `|N_Q(v)| = 2`, then up to cyclic rotation `i₀`,
`N_Q'(u) = {0, 2}` and `N_Q'(v) = {3, 5}`! -/
theorem six_cycle_adj_two_two [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj] {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {Q : Fin 6 → V} (hQ_inj : Injective Q)
    (hQ_adj : ∀ i : Fin 6, G.Adj (Q i) (Q (finRotate 6 i)))
    (hQ_ccw : IsCCWSimplePolygon (ν ∘ Q))
    (hQ_enc : ∀ v : V, v ∉ Set.range Q →
      polyParity ((fun w ↦ ξ * ν w) ∘ Q) (ξ * ν v) = true)
    (hQ_nc : ∀ i j : Fin 6, G.Adj (Q i) (Q j) →
      j = finRotate 6 i ∨ j = (finRotate 6).symm i)
    {u v : V} (hu_not : u ∉ Set.range Q) (hv_not : v ∉ Set.range Q)
    (huv : G.Adj u v)
    (hNu2 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) u).card = 2)
    (hNv2 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) v).card = 2) :
    ∃ i₀ : Fin 6,
      (∀ k : Fin 6, G.Adj (Q ((finRotate 6 ^ i₀.1) k)) u ↔ k = 0 ∨ k = 2) ∧
      (∀ k : Fin 6, G.Adj (Q ((finRotate 6 ^ i₀.1) k)) v ↔ k = 3 ∨ k = 5) := by
  classical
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
  obtain ⟨i₀, hshape⟩ := six_cycle_two_neighbors_shape hQ_adj hcf hNu2
  let Q' : Fin 6 → V := Q ∘ ⇑(finRotate 6 ^ i₀.1)
  have hQ'_inj : Injective Q' := hQ_inj.comp (finRotate 6 ^ i₀.1).injective
  have hQ'_adj : ∀ i : Fin 6, G.Adj (Q' i) (Q' (finRotate 6 i)) := fun i ↦ by
    have hcomm : (finRotate 6 ^ i₀.1) (finRotate 6 i) = finRotate 6 ((finRotate 6 ^ i₀.1) i) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
    simpa only [Q', Function.comp_apply, hcomm] using hQ_adj ((finRotate 6 ^ i₀.1) i)
  have hQ'_ccw : IsCCWSimplePolygon (ν ∘ Q') :=
    isCCWSimplePolygon_comp_finRotate_pow (by omega) hQ_ccw i₀.1
  have hQ'_range : Set.range Q' = Set.range Q := by
    ext x; simp only [Set.mem_range, Q', Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨i, hi⟩ ↦ ⟨(finRotate 6 ^ i₀.1).symm i, by
      rw [Equiv.apply_symm_apply]; exact hi⟩⟩
  have hQ'_enc : ∀ w : V, w ∉ Set.range Q' →
      polyParity ((fun z ↦ ξ * ν z) ∘ Q') (ξ * ν w) = true := fun w hw ↦ by
    rw [show (fun z ↦ ξ * ν z) ∘ Q' = ((fun z ↦ ξ * ν z) ∘ Q) ∘ ⇑(finRotate 6 ^ i₀.1) from rfl,
      polyParity_comp_finRotate_pow]
    exact hQ_enc w (hQ'_range ▸ hw)
  have hQ'_nc : ∀ i j : Fin 6, G.Adj (Q' i) (Q' j) →
      j = finRotate 6 i ∨ j = (finRotate 6).symm i := fun i j hij ↦ by
    have hcomm : ∀ x : Fin 6, (finRotate 6 ^ i₀.1) (finRotate 6 x) =
        finRotate 6 ((finRotate 6 ^ i₀.1) x) := fun x ↦ by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
    rcases hQ_nc _ _ hij with h | h
    · left; exact (finRotate 6 ^ i₀.1).injective (h.trans (hcomm i).symm)
    · right
      apply (finRotate 6 ^ i₀.1).injective; apply (finRotate 6).injective
      rw [h, Equiv.apply_symm_apply, ← hcomm, Equiv.apply_symm_apply]
  have hu'_not : u ∉ Set.range Q' := hQ'_range.symm ▸ hu_not
  have hv'_not : v ∉ Set.range Q' := hQ'_range.symm ▸ hv_not
  have hNv2' : (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (Q' k) v).card = 2 := by
    rw [← hNv2]
    refine Finset.card_bij (fun k _ ↦ (finRotate 6 ^ i₀.1) k) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · intro a _ b _ h; exact (finRotate 6 ^ i₀.1).injective h
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨(finRotate 6 ^ i₀.1).symm k, ?_, Equiv.apply_symm_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q', Function.comp_apply,
        Equiv.apply_symm_apply]; exact hk
  obtain ⟨j₁, j₂, hj_ne, hj_set⟩ := Finset.card_eq_two.mp hNv2'
  have hjv : ∀ k : Fin 6, G.Adj (Q' k) v ↔ k = j₁ ∨ k = j₂ := fun k ↦ by
    have hm : k ∈ ({j₁, j₂} : Finset (Fin 6)) ↔ k = j₁ ∨ k = j₂ := by simp
    rw [← hm, ← hj_set]; simp
  have hj_na : ¬ G.Adj (Q' j₁) (Q' j₂) := fun h ↦
    hno_tri _ _ _ h ((hjv j₂).mpr (Or.inr rfl)) ((hjv j₁).mpr (Or.inl rfl))
  let ν' : V → ℂ := fun w ↦ ξ * ν w
  rcases hshape with hu02 | hu03
  · -- Distance 2: `N_Q'(u) = {0, 2}`. Kill `G.Adj (Q' 1) v` via `Q₁ = ![Q' 0, Q' 1, Q' 2, u]`!
    have hdisj0 : j₁ ≠ 0 ∧ j₂ ≠ 0 :=
      ⟨fun h ↦ hno_tri _ _ _ ((hu02 0).mpr (Or.inl rfl)) huv ((hjv 0).mpr (Or.inl h.symm)),
       fun h ↦ hno_tri _ _ _ ((hu02 0).mpr (Or.inl rfl)) huv ((hjv 0).mpr (Or.inr h.symm))⟩
    have hdisj2 : j₁ ≠ 2 ∧ j₂ ≠ 2 :=
      ⟨fun h ↦ hno_tri _ _ _ ((hu02 2).mpr (Or.inr rfl)) huv ((hjv 2).mpr (Or.inl h.symm)),
       fun h ↦ hno_tri _ _ _ ((hu02 2).mpr (Or.inr rfl)) huv ((hjv 2).mpr (Or.inr h.symm))⟩
    have hv_not1 : ¬ G.Adj (Q' 1) v := by
      intro hv1
      obtain ⟨_, _, _, hfalse_Q₂⟩ := six_ear_subcycles hP hξ hP' hinj_im hmono hQ'_inj hQ'_adj
        hQ'_ccw hQ'_enc hQ'_nc hu'_not ((hu02 0).mpr (Or.inl rfl)) ((hu02 2).mpr (Or.inr rfl))
      let Q₁ : Fin 4 → V := ![Q' 0, Q' 1, Q' 2, u]
      let Q₂ : Fin 6 → V := ![Q' 0, u, Q' 2, Q' 3, Q' 4, Q' 5]
      have hQ₁_inj : Injective Q₁ := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> try rfl
        all_goals
          exfalso
          simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
          first | exact hu'_not ⟨_, hab.symm⟩ | exact hu'_not ⟨_, hab⟩
                | exact absurd (hQ'_inj hab) (by decide)
      have hQ₁_adj : ∀ j : Fin 4, G.Adj (Q₁ j) (Q₁ (finRotate 4 j)) := fun j ↦ by
        fin_cases j
        · exact hQ'_adj 0
        · exact hQ'_adj 1
        · exact (hu02 2).mpr (Or.inr rfl)
        · exact ((hu02 0).mpr (Or.inl rfl)).symm
      have hQ₂_adj : ∀ j : Fin 6, G.Adj (Q₂ j) (Q₂ (finRotate 6 j)) := fun j ↦ by
        fin_cases j
        · exact (hu02 0).mpr (Or.inl rfl)
        · exact ((hu02 2).mpr (Or.inr rfl)).symm
        · exact hQ'_adj 2
        · exact hQ'_adj 3
        · exact hQ'_adj 4
        · exact hQ'_adj 5
      have h1_not_Q₂ : Q' 1 ∉ Set.range Q₂ := by
        rintro ⟨j, hj⟩
        fin_cases j <;> simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact absurd (hQ'_inj hj) (by decide)
        · exact hu'_not ⟨1, hj.symm⟩
        · exact absurd (hQ'_inj hj) (by decide)
        · exact absurd (hQ'_inj hj) (by decide)
        · exact absurd (hQ'_inj hj) (by decide)
        · exact absurd (hQ'_inj hj) (by decide)
      have hv_not_Q₂ : v ∉ Set.range Q₂ := by
        rintro ⟨j, hj⟩
        fin_cases j <;> simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact hv'_not ⟨0, hj⟩
        · exact huv.ne hj
        · exact hv'_not ⟨2, hj⟩
        · exact hv'_not ⟨3, hj⟩
        · exact hv'_not ⟨4, hj⟩
        · exact hv'_not ⟨5, hj⟩
      have hv_not_Q₁ : v ∉ Set.range Q₁ := by
        rintro ⟨j, hj⟩
        fin_cases j <;> simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact hv'_not ⟨0, hj⟩
        · exact hv'_not ⟨1, hj⟩
        · exact hv'_not ⟨2, hj⟩
        · exact huv.ne hj
      have hfalse_v : polyParity (ν' ∘ Q₂) (ν' v) = false :=
        (polyParity_eq_of_adj_disjoint hP' hinj_im hQ₂_adj hv1 h1_not_Q₂ hv_not_Q₂).symm.trans
          hfalse_Q₂
      have htrue_Q₁ : polyParity (ν' ∘ Q₁) (ν' v) = true := by
        have hxor := polyParity_six_ear_xor (P := ν' ∘ Q') (w := ν' u) (z := ν' v)
        have h1e : ![(ν' ∘ Q') 0, (ν' ∘ Q') 1, (ν' ∘ Q') 2, ν' u] = ν' ∘ Q₁ := by
          ext k; fin_cases k <;> rfl
        have h2e : ![(ν' ∘ Q') 0, ν' u, (ν' ∘ Q') 2, (ν' ∘ Q') 3, (ν' ∘ Q') 4, (ν' ∘ Q') 5] =
            ν' ∘ Q₂ := by ext k; fin_cases k <;> rfl
        rw [h1e, h2e, hQ'_enc v hv'_not, hfalse_v, Bool.xor_false] at hxor
        exact hxor.symm
      exact not_two_edges_into_four_cycle hP ht hξ hP' hinj_im hmono hQ₁_inj hQ₁_adj
        (i₁ := (1 : Fin 4)) (i₂ := (3 : Fin 4)) (u₁ := v) (u₂ := v)
        (fun h ↦ absurd (Prod.mk.inj h).1 (by decide))
        ⟨hv_not_Q₁, htrue_Q₁, hv1⟩ ⟨hv_not_Q₁, htrue_Q₁, huv⟩
    have hj35 : (j₁ = 3 ∧ j₂ = 5) ∨ (j₁ = 5 ∧ j₂ = 3) := by
      fin_cases j₁ <;> fin_cases j₂
      all_goals first
        | exact (hj_ne rfl).elim
        | exact (hdisj0.1 rfl).elim | exact (hdisj0.2 rfl).elim
        | exact (hdisj2.1 rfl).elim | exact (hdisj2.2 rfl).elim
        | exact (hv_not1 ((hjv 1).mpr (Or.inl rfl))).elim
        | exact (hv_not1 ((hjv 1).mpr (Or.inr rfl))).elim
        | exact (hj_na (hQ'_adj 3)).elim | exact (hj_na (hQ'_adj 3).symm).elim
        | exact (hj_na (hQ'_adj 4)).elim | exact (hj_na (hQ'_adj 4).symm).elim
        | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
    refine ⟨i₀, hu02, fun k ↦ ?_⟩
    change G.Adj (Q' k) v ↔ _
    rw [hjv]
    rcases hj35 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact or_comm
  · -- Opposite: `N_Q'(u) = {0, 3}`. Impossible! `v` must hit both `{1, 2}` and `{4, 5}`!
    exfalso
    have hdisj0 : j₁ ≠ 0 ∧ j₂ ≠ 0 :=
      ⟨fun h ↦ hno_tri _ _ _ ((hu03 0).mpr (Or.inl rfl)) huv ((hjv 0).mpr (Or.inl h.symm)),
       fun h ↦ hno_tri _ _ _ ((hu03 0).mpr (Or.inl rfl)) huv ((hjv 0).mpr (Or.inr h.symm))⟩
    have hdisj3 : j₁ ≠ 3 ∧ j₂ ≠ 3 :=
      ⟨fun h ↦ hno_tri _ _ _ ((hu03 3).mpr (Or.inr rfl)) huv ((hjv 3).mpr (Or.inl h.symm)),
       fun h ↦ hno_tri _ _ _ ((hu03 3).mpr (Or.inr rfl)) huv ((hjv 3).mpr (Or.inr h.symm))⟩
    have hboth : (∃ k₁ : Fin 6, (k₁ = 1 ∨ k₁ = 2) ∧ G.Adj (Q' k₁) v) ∧
        (∃ k₂ : Fin 6, (k₂ = 4 ∨ k₂ = 5) ∧ G.Adj (Q' k₂) v) := by
      have hj_cases : ((j₁ = 1 ∨ j₁ = 2) ∧ (j₂ = 4 ∨ j₂ = 5)) ∨
          ((j₂ = 1 ∨ j₂ = 2) ∧ (j₁ = 4 ∨ j₁ = 5)) := by
        fin_cases j₁ <;> fin_cases j₂
        all_goals first
          | exact (hj_ne rfl).elim
          | exact (hdisj0.1 rfl).elim | exact (hdisj0.2 rfl).elim
          | exact (hdisj3.1 rfl).elim | exact (hdisj3.2 rfl).elim
          | exact (hj_na (hQ'_adj 1)).elim | exact (hj_na (hQ'_adj 1).symm).elim
          | exact (hj_na (hQ'_adj 4)).elim | exact (hj_na (hQ'_adj 4).symm).elim
          | exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩ | exact Or.inl ⟨Or.inl rfl, Or.inr rfl⟩
          | exact Or.inl ⟨Or.inr rfl, Or.inl rfl⟩ | exact Or.inl ⟨Or.inr rfl, Or.inr rfl⟩
          | exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩ | exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
          | exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩ | exact Or.inr ⟨Or.inr rfl, Or.inr rfl⟩
      rcases hj_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨j₁, h1, (hjv j₁).mpr (Or.inl rfl)⟩, ⟨j₂, h2, (hjv j₂).mpr (Or.inr rfl)⟩⟩
      · exact ⟨⟨j₂, h1, (hjv j₂).mpr (Or.inr rfl)⟩, ⟨j₁, h2, (hjv j₁).mpr (Or.inl rfl)⟩⟩
    obtain ⟨⟨k₁, hk₁, hv1⟩, ⟨k₂, hk₂, hv2⟩⟩ := hboth
    obtain ⟨hex1, hex2⟩ := six_split_five_subcycles hP hξ hP' hinj_im hmono hQ'_inj hQ'_adj
      hQ'_ccw hQ'_enc hQ'_nc hu'_not ((hu03 0).mpr (Or.inl rfl)) ((hu03 3).mpr (Or.inr rfl))
    let P₁ : Fin 5 → V := ![Q' 0, Q' 1, Q' 2, Q' 3, u]
    let P₂ : Fin 5 → V := ![Q' 0, u, Q' 3, Q' 4, Q' 5]
    have hP₁_adj : ∀ j : Fin 5, G.Adj (P₁ j) (P₁ (finRotate 5 j)) := fun j ↦ by
      fin_cases j
      · exact hQ'_adj 0
      · exact hQ'_adj 1
      · exact hQ'_adj 2
      · exact (hu03 3).mpr (Or.inr rfl)
      · exact ((hu03 0).mpr (Or.inl rfl)).symm
    have hP₂_adj : ∀ j : Fin 5, G.Adj (P₂ j) (P₂ (finRotate 5 j)) := fun j ↦ by
      fin_cases j
      · exact (hu03 0).mpr (Or.inl rfl)
      · exact ((hu03 3).mpr (Or.inr rfl)).symm
      · exact hQ'_adj 3
      · exact hQ'_adj 4
      · exact hQ'_adj 5
    have hv_not_P₁ : v ∉ Set.range P₁ := by
      rintro ⟨j, hj⟩
      fin_cases j <;> simp only [P₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
      · exact hv'_not ⟨0, hj⟩
      · exact hv'_not ⟨1, hj⟩
      · exact hv'_not ⟨2, hj⟩
      · exact hv'_not ⟨3, hj⟩
      · exact huv.ne hj
    have hv_not_P₂ : v ∉ Set.range P₂ := by
      rintro ⟨j, hj⟩
      fin_cases j <;> simp only [P₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
      · exact hv'_not ⟨0, hj⟩
      · exact huv.ne hj
      · exact hv'_not ⟨3, hj⟩
      · exact hv'_not ⟨4, hj⟩
      · exact hv'_not ⟨5, hj⟩
    have hk2_not_P₁ : Q' k₂ ∉ Set.range P₁ := by
      rintro ⟨j, hj⟩
      fin_cases j <;> simp only [P₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
      · rcases hk₂ with rfl | rfl <;> exact absurd (hQ'_inj hj) (by decide)
      · rcases hk₂ with rfl | rfl <;> exact absurd (hQ'_inj hj) (by decide)
      · rcases hk₂ with rfl | rfl <;> exact absurd (hQ'_inj hj) (by decide)
      · rcases hk₂ with rfl | rfl <;> exact absurd (hQ'_inj hj) (by decide)
      · exact hu'_not ⟨k₂, hj.symm⟩
    have hk1_not_P₂ : Q' k₁ ∉ Set.range P₂ := by
      rintro ⟨j, hj⟩
      fin_cases j <;> simp only [P₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
      · rcases hk₁ with rfl | rfl <;> exact absurd (hQ'_inj hj) (by decide)
      · exact hu'_not ⟨k₁, hj.symm⟩
      · rcases hk₁ with rfl | rfl <;> exact absurd (hQ'_inj hj) (by decide)
      · rcases hk₁ with rfl | rfl <;> exact absurd (hQ'_inj hj) (by decide)
      · rcases hk₁ with rfl | rfl <;> exact absurd (hQ'_inj hj) (by decide)
    have hf1 : polyParity (ν' ∘ P₁) (ν' v) = false :=
      (polyParity_eq_of_adj_disjoint hP' hinj_im hP₁_adj hv2 hk2_not_P₁ hv_not_P₁).symm.trans
        (hex1 k₂ hk₂)
    have hf2 : polyParity (ν' ∘ P₂) (ν' v) = false :=
      (polyParity_eq_of_adj_disjoint hP' hinj_im hP₂_adj hv1 hk1_not_P₂ hv_not_P₂).symm.trans
        (hex2 k₁ hk₁)
    have hxor := polyParity_six_split_five_xor (P := ν' ∘ Q') (w := ν' u) (z := ν' v)
    have h1e : ![(ν' ∘ Q') 0, (ν' ∘ Q') 1, (ν' ∘ Q') 2, (ν' ∘ Q') 3, ν' u] = ν' ∘ P₁ := by
      ext k; fin_cases k <;> rfl
    have h2e : ![(ν' ∘ Q') 0, ν' u, (ν' ∘ Q') 3, (ν' ∘ Q') 4, (ν' ∘ Q') 5] = ν' ∘ P₂ := by
      ext k; fin_cases k <;> rfl
    rw [h1e, h2e, hQ'_enc v hv'_not, hf1, hf2] at hxor
    exact absurd hxor (by decide)

/-- Helper: kills the `db = 2` branch of `inner_p3_inside_chordless_six_cycle` via the 4-quad
partition (`polyParity_six_four_quads_xor`). -/
private theorem inner_p3_kill_db2 [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {Q : Fin 6 → V} (hQ_inj : Injective Q)
    (hQ_adj : ∀ i : Fin 6, G.Adj (Q i) (Q (finRotate 6 i)))
    (hQ_ccw : IsCCWSimplePolygon (ν ∘ Q))
    (hQ_enc : ∀ v : V, v ∉ Set.range Q →
      polyParity ((fun w ↦ ξ * ν w) ∘ Q) (ξ * ν v) = true)
    (hQ_nc : ∀ i j : Fin 6, G.Adj (Q i) (Q j) →
      j = finRotate 6 i ∨ j = (finRotate 6).symm i)
    {b x y : V} (hxb : x ≠ b) (hyb : y ≠ b) (hxy : x ≠ y)
    (hb_not : b ∉ Set.range Q) (hx_not : x ∉ Set.range Q) (hy_not : y ∉ Set.range Q)
    (hbx : G.Adj b x) (hby : G.Adj b y)
    (hdb2_eq : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) b).card = 2)
    (hNx2 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) x).card = 2)
    (hNy1 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) y).card = 1) : False := by
  classical
  let ν' : V → ℂ := fun w ↦ ξ * ν w
  have hrot_props : ∀ rot : ℕ,
      let Qr : Fin 6 → V := Q ∘ ⇑(finRotate 6 ^ rot)
      Injective Qr ∧ (∀ i : Fin 6, G.Adj (Qr i) (Qr (finRotate 6 i))) ∧
      IsCCWSimplePolygon (ν ∘ Qr) ∧
      (∀ v : V, v ∉ Set.range Qr → polyParity (ν' ∘ Qr) (ν' v) = true) ∧
      (∀ i j : Fin 6, G.Adj (Qr i) (Qr j) → j = finRotate 6 i ∨ j = (finRotate 6).symm i) ∧
      Set.range Qr = Set.range Q := by
    intro rot Qr
    have hrange : Set.range Qr = Set.range Q := by
      ext z; simp only [Set.mem_range, Qr, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨i, hi⟩ ↦ ⟨(finRotate 6 ^ rot).symm i, by
        rw [Equiv.apply_symm_apply]; exact hi⟩⟩
    have hcomm : ∀ z : Fin 6, (finRotate 6 ^ rot) (finRotate 6 z) =
        finRotate 6 ((finRotate 6 ^ rot) z) := fun z ↦ by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
    refine ⟨hQ_inj.comp (finRotate 6 ^ rot).injective,
      fun i ↦ by simpa only [Qr, Function.comp_apply, hcomm i] using hQ_adj ((finRotate 6 ^ rot) i),
      isCCWSimplePolygon_comp_finRotate_pow (by omega) hQ_ccw rot,
      fun v hv ↦ by
        rw [show ν' ∘ Qr = (ν' ∘ Q) ∘ ⇑(finRotate 6 ^ rot) from rfl, polyParity_comp_finRotate_pow]
        exact hQ_enc v (hrange ▸ hv),
      fun i j hij ↦ by
        rcases hQ_nc _ _ hij with h | h
        · left; exact (finRotate 6 ^ rot).injective (h.trans (hcomm i).symm)
        · right
          apply (finRotate 6 ^ rot).injective; apply (finRotate 6).injective
          rw [h, Equiv.apply_symm_apply, ← hcomm, Equiv.apply_symm_apply],
      hrange⟩
  obtain ⟨i₀, hb02, hx35⟩ := six_cycle_adj_two_two hP ht hξ hP' hinj_im hmono
    hQ_inj hQ_adj hQ_ccw hQ_enc hQ_nc hb_not hx_not hbx hdb2_eq hNx2
  obtain ⟨hQr_inj, hQr_adj, hQr_ccw, hQr_enc, hQr_nc, hQr_rg⟩ := hrot_props i₀.1
  let Qr : Fin 6 → V := Q ∘ ⇑(finRotate 6 ^ i₀.1)
  have hb_not' : b ∉ Set.range Qr := hQr_rg.symm ▸ hb_not
  have hx_not' : x ∉ Set.range Qr := hQr_rg.symm ▸ hx_not
  have hy_not' : y ∉ Set.range Qr := hQr_rg.symm ▸ hy_not
  have hNy1' : (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (Qr k) y).card = 1 := by
    rw [← hNy1]
    refine Finset.card_bij (fun k _ ↦ (finRotate 6 ^ i₀.1) k) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · intro p _ q _ h; exact (finRotate 6 ^ i₀.1).injective h
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨(finRotate 6 ^ i₀.1).symm k, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Qr, Function.comp_apply,
          Equiv.apply_symm_apply]; exact hk, Equiv.apply_symm_apply _ _⟩
  obtain ⟨ry, hry_set⟩ := Finset.card_eq_one.mp hNy1'
  have hry_mem : ry ∈ Finset.univ.filter (fun k : Fin 6 ↦ G.Adj (Qr k) y) := by
    rw [hry_set]; exact Finset.mem_singleton_self ry
  have hry_adj : G.Adj (Qr ry) y := (Finset.mem_filter.mp hry_mem).2
  let F₁ : Fin 4 → V := ![Qr 0, Qr 1, Qr 2, b]
  let F₂ : Fin 4 → V := ![Qr 3, Qr 4, Qr 5, x]
  let F₃ : Fin 4 → V := ![b, Qr 2, Qr 3, x]
  let F₄ : Fin 4 → V := ![b, x, Qr 5, Qr 0]
  have hQr_int := enclosing_chordless_int hP hξ hP' hinj_im hmono (by omega) hQr_inj hQr_adj
    hQr_ccw hQr_enc hQr_nc
  have hF₁_excl : ∀ k : Fin 6, Qr k ∉ Set.range F₁ →
      polyParity (ν' ∘ F₁) (ν' (Qr k)) = false := by
    have ⟨_, hex1, _, _⟩ := six_ear_subcycles hP hξ hP' hinj_im hmono hQr_inj hQr_adj hQr_ccw
      hQr_enc hQr_nc hb_not' ((hb02 0).mpr (Or.inl rfl)) ((hb02 2).mpr (Or.inr rfl))
    intro k hk; refine hex1 k ?_
    fin_cases k
    · exact (hk ⟨0, rfl⟩).elim
    · exact (hk ⟨1, rfl⟩).elim
    · exact (hk ⟨2, rfl⟩).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hF₂_excl : ∀ k : Fin 6, Qr k ∉ Set.range F₂ →
      polyParity (ν' ∘ F₂) (ν' (Qr k)) = false := by
    obtain ⟨h3i, h3a, h3c, h3e, h3n, h3r⟩ := hrot_props (i₀.1 + 3)
    let Q3 : Fin 6 → V := Q ∘ ⇑(finRotate 6 ^ (i₀.1 + 3))
    have hQ3_eq : ∀ r : Fin 6, Q3 r = Qr ((finRotate 6 ^ 3) r) := fun r ↦ by
      dsimp only [Q3, Qr]; simp only [Function.comp_apply, pow_add, Equiv.Perm.mul_apply]
    have hx0 : G.Adj (Q3 0) x := by rw [hQ3_eq]; exact (hx35 3).mpr (Or.inl rfl)
    have hx2 : G.Adj (Q3 2) x := by rw [hQ3_eq]; exact (hx35 5).mpr (Or.inr rfl)
    have ⟨_, hex2, _, _⟩ := six_ear_subcycles hP hξ hP' hinj_im hmono h3i h3a h3c h3e h3n
      (h3r.symm ▸ hx_not) hx0 hx2
    have hF2_eq : ![Q3 0, Q3 1, Q3 2, x] = F₂ := by
      ext j; fin_cases j <;> simp [F₂, hQ3_eq] <;> rfl
    have h30 : Q3 3 = Qr 0 := by rw [hQ3_eq]; congr 1
    have h31 : Q3 4 = Qr 1 := by rw [hQ3_eq]; congr 1
    have h32 : Q3 5 = Qr 2 := by rw [hQ3_eq]; congr 1
    intro k hk
    rw [← hF2_eq]
    fin_cases k
    · change polyParity (ν' ∘ ![Q3 0, Q3 1, Q3 2, x]) (ν' (Qr 0)) = false
      rw [← h30]; exact hex2 3 (Or.inl rfl)
    · change polyParity (ν' ∘ ![Q3 0, Q3 1, Q3 2, x]) (ν' (Qr 1)) = false
      rw [← h31]; exact hex2 4 (Or.inr (Or.inl rfl))
    · change polyParity (ν' ∘ ![Q3 0, Q3 1, Q3 2, x]) (ν' (Qr 2)) = false
      rw [← h32]; exact hex2 5 (Or.inr (Or.inr rfl))
    · exact (hk ⟨0, rfl⟩).elim
    · exact (hk ⟨1, rfl⟩).elim
    · exact (hk ⟨2, rfl⟩).elim
  have hF₃_inj : Injective F₃ := fun p q hpq ↦ by
    fin_cases p <;> fin_cases q <;> try rfl
    all_goals
      exfalso
      simp only [F₃, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpq
      first | exact hb_not' ⟨_, hpq.symm⟩ | exact hb_not' ⟨_, hpq⟩
            | exact hx_not' ⟨_, hpq.symm⟩ | exact hx_not' ⟨_, hpq⟩
            | exact hxb hpq.symm | exact hxb hpq
            | exact absurd (hQr_inj hpq) (by decide)
  have hF₃_adj : ∀ j : Fin 4, G.Adj (F₃ j) (F₃ (finRotate 4 j)) := fun j ↦ by
    fin_cases j
    · exact ((hb02 2).mpr (Or.inr rfl)).symm
    · exact hQr_adj 2
    · exact (hx35 3).mpr (Or.inl rfl)
    · exact hbx.symm
  have hF₃_excl : ∀ k : Fin 6, Qr k ∉ Set.range F₃ →
      polyParity (ν' ∘ F₃) (ν' (Qr k)) = false := by
    intro k hk
    have hk_out : k = 4 ∨ k = 5 ∨ k = 0 ∨ k = 1 := by
      fin_cases k
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact (hk ⟨1, rfl⟩).elim
      · exact (hk ⟨2, rfl⟩).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have hnot_F3 : ∀ r : Fin 6, (r = 4 ∨ r = 5 ∨ r = 0 ∨ r = 1) → Qr r ∉ Set.range F₃ := by
      intro r hr ⟨j, hj⟩
      fin_cases j <;> simp only [F₃, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
      · exact hb_not' ⟨r, hj.symm⟩
      · rcases hr with rfl | rfl | rfl | rfl <;> exact absurd (hQr_inj hj) (by decide)
      · rcases hr with rfl | rfl | rfl | rfl <;> exact absurd (hQr_inj hj) (by decide)
      · exact hx_not' ⟨r, hj.symm⟩
    have h45 : G.Adj (Qr 4) (Qr 5) := hQr_adj 4
    have h50 : G.Adj (Qr 5) (Qr 0) := hQr_adj 5
    have h01 : G.Adj (Qr 0) (Qr 1) := hQr_adj 0
    have hwalk_to4 : ∀ r : Fin 6, (r = 4 ∨ r = 5 ∨ r = 0 ∨ r = 1) →
        ∃ w : G.Walk (Qr r) (Qr 4), ∀ z ∈ w.support, z ∉ Set.range F₃ := by
      rintro r (rfl | rfl | rfl | rfl)
      · exact ⟨.nil, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          rw [hz]; exact hnot_F3 4 (Or.inl rfl)⟩
      · exact ⟨.cons h45.symm .nil, fun z hz ↦ by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hnot_F3 5 (Or.inr (Or.inl rfl))
          · exact hnot_F3 4 (Or.inl rfl)⟩
      · exact ⟨.cons h50.symm (.cons h45.symm .nil), fun z hz ↦ by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact hnot_F3 0 (Or.inr (Or.inr (Or.inl rfl)))
          · exact hnot_F3 5 (Or.inr (Or.inl rfl))
          · exact hnot_F3 4 (Or.inl rfl)⟩
      · exact ⟨.cons h01.symm (.cons h50.symm (.cons h45.symm .nil)), fun z hz ↦ by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hnot_F3 1 (Or.inr (Or.inr (Or.inr rfl)))
          · exact hnot_F3 0 (Or.inr (Or.inr (Or.inl rfl)))
          · exact hnot_F3 5 (Or.inr (Or.inl rfl))
          · exact hnot_F3 4 (Or.inl rfl)⟩
    have hfalse4 := (enclosing_subcycle_isCCW_and_polyParity_false hP hξ hP' hinj_im hmono
      (by omega) hQr_adj hQr_ccw hQr_enc hQr_int (by omega) hF₃_inj hF₃_adj
      (fun j i hji ↦ by
        fin_cases j <;> simp only [F₃, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hji
        · exact (hb_not' ⟨i, hji.symm⟩).elim
        · have hi2 : i = 2 := (hQr_inj hji).symm; subst hi2; left; rfl
        · have hi3 : i = 3 := (hQr_inj hji).symm; subst hi3; right; rfl
        · exact (hx_not' ⟨i, hji.symm⟩).elim)
      (k₀ := 4)
      (fun r hr ↦ hwalk_to4 r (by
        fin_cases r
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact (hr ⟨1, rfl⟩).elim
        · exact (hr ⟨2, rfl⟩).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)))
      ⟨2, 3, rfl, hnot_F3 4 (Or.inl rfl), fun h ↦ hx_not' ⟨4, h.symm⟩, rfl⟩).2
    obtain ⟨wk, hwk⟩ := hwalk_to4 k hk_out
    exact (polyParity_eq_of_walk_disjoint hP' hinj_im hF₃_adj wk hwk).trans hfalse4
  have hF₄_inj : Injective F₄ := fun p q hpq ↦ by
    fin_cases p <;> fin_cases q <;> try rfl
    all_goals
      exfalso
      simp only [F₄, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpq
      first | exact hb_not' ⟨_, hpq.symm⟩ | exact hb_not' ⟨_, hpq⟩
            | exact hx_not' ⟨_, hpq.symm⟩ | exact hx_not' ⟨_, hpq⟩
            | exact hxb hpq.symm | exact hxb hpq
            | exact absurd (hQr_inj hpq) (by decide)
  have hF₄_adj : ∀ j : Fin 4, G.Adj (F₄ j) (F₄ (finRotate 4 j)) := fun j ↦ by
    fin_cases j
    · exact hbx
    · exact ((hx35 5).mpr (Or.inr rfl)).symm
    · exact hQr_adj 5
    · exact (hb02 0).mpr (Or.inl rfl)
  have hF₄_excl : ∀ k : Fin 6, Qr k ∉ Set.range F₄ →
      polyParity (ν' ∘ F₄) (ν' (Qr k)) = false := by
    intro k hk
    have hk_out : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
      fin_cases k
      · exact (hk ⟨3, rfl⟩).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact (hk ⟨2, rfl⟩).elim
    have hnot_F4 : ∀ r : Fin 6, (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) → Qr r ∉ Set.range F₄ := by
      intro r hr ⟨j, hj⟩
      fin_cases j <;> simp only [F₄, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
      · exact hb_not' ⟨r, hj.symm⟩
      · exact hx_not' ⟨r, hj.symm⟩
      · rcases hr with rfl | rfl | rfl | rfl <;> exact absurd (hQr_inj hj) (by decide)
      · rcases hr with rfl | rfl | rfl | rfl <;> exact absurd (hQr_inj hj) (by decide)
    have h12 : G.Adj (Qr 1) (Qr 2) := hQr_adj 1
    have h23 : G.Adj (Qr 2) (Qr 3) := hQr_adj 2
    have h34 : G.Adj (Qr 3) (Qr 4) := hQr_adj 3
    have hwalk_to1 : ∀ r : Fin 6, (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) →
        ∃ w : G.Walk (Qr r) (Qr 1), ∀ z ∈ w.support, z ∉ Set.range F₄ := by
      rintro r (rfl | rfl | rfl | rfl)
      · exact ⟨.nil, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          rw [hz]; exact hnot_F4 1 (Or.inl rfl)⟩
      · exact ⟨.cons h12.symm .nil, fun z hz ↦ by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hnot_F4 2 (Or.inr (Or.inl rfl))
          · exact hnot_F4 1 (Or.inl rfl)⟩
      · exact ⟨.cons h23.symm (.cons h12.symm .nil), fun z hz ↦ by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact hnot_F4 3 (Or.inr (Or.inr (Or.inl rfl)))
          · exact hnot_F4 2 (Or.inr (Or.inl rfl))
          · exact hnot_F4 1 (Or.inl rfl)⟩
      · exact ⟨.cons h34.symm (.cons h23.symm (.cons h12.symm .nil)), fun z hz ↦ by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hnot_F4 4 (Or.inr (Or.inr (Or.inr rfl)))
          · exact hnot_F4 3 (Or.inr (Or.inr (Or.inl rfl)))
          · exact hnot_F4 2 (Or.inr (Or.inl rfl))
          · exact hnot_F4 1 (Or.inl rfl)⟩
    have hfalse1 := (enclosing_subcycle_isCCW_and_polyParity_false hP hξ hP' hinj_im hmono
      (by omega) hQr_adj hQr_ccw hQr_enc hQr_int (by omega) hF₄_inj hF₄_adj
      (fun j i hji ↦ by
        fin_cases j <;> simp only [F₄, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hji
        · exact (hb_not' ⟨i, hji.symm⟩).elim
        · exact (hx_not' ⟨i, hji.symm⟩).elim
        · have hi5 : i = 5 := (hQr_inj hji).symm; subst hi5; left; rfl
        · have hi0 : i = 0 := (hQr_inj hji).symm; subst hi0; right; rfl)
      (k₀ := 1)
      (fun r hr ↦ hwalk_to1 r (by
        fin_cases r
        · exact (hr ⟨3, rfl⟩).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact (hr ⟨2, rfl⟩).elim))
      ⟨3, 0, rfl, hnot_F4 1 (Or.inl rfl), fun h ↦ hb_not' ⟨1, h.symm⟩, rfl⟩).2
    obtain ⟨wk, hwk⟩ := hwalk_to1 k hk_out
    exact (polyParity_eq_of_walk_disjoint hP' hinj_im hF₄_adj wk hwk).trans hfalse1
  have hxor := polyParity_six_four_quads_xor (P := ν' ∘ Qr) (a := ν' x) (b := ν' b) (z := ν' y)
  have h1e : ![(ν' ∘ Qr) 0, (ν' ∘ Qr) 1, (ν' ∘ Qr) 2, ν' b] = ν' ∘ F₁ := by
    ext k; fin_cases k <;> rfl
  have h2e : ![(ν' ∘ Qr) 3, (ν' ∘ Qr) 4, (ν' ∘ Qr) 5, ν' x] = ν' ∘ F₂ := by
    ext k; fin_cases k <;> rfl
  have h3e : ![ν' b, (ν' ∘ Qr) 2, (ν' ∘ Qr) 3, ν' x] = ν' ∘ F₃ := by
    ext k; fin_cases k <;> rfl
  have h4e : ![ν' b, ν' x, (ν' ∘ Qr) 5, (ν' ∘ Qr) 0] = ν' ∘ F₄ := by
    ext k; fin_cases k <;> rfl
  rw [h1e, h2e, h3e, h4e, hQr_enc y hy_not'] at hxor
  have hF₁_inj : Injective F₁ := fun p q hpq ↦ by
    fin_cases p <;> fin_cases q <;> try rfl
    all_goals
      exfalso
      simp only [F₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpq
      first | exact hb_not' ⟨_, hpq.symm⟩ | exact hb_not' ⟨_, hpq⟩
            | exact absurd (hQr_inj hpq) (by decide)
  have hF₁_adj : ∀ j : Fin 4, G.Adj (F₁ j) (F₁ (finRotate 4 j)) := fun j ↦ by
    fin_cases j
    · exact hQr_adj 0
    · exact hQr_adj 1
    · exact (hb02 2).mpr (Or.inr rfl)
    · exact ((hb02 0).mpr (Or.inl rfl)).symm
  have hF₂_adj : ∀ j : Fin 4, G.Adj (F₂ j) (F₂ (finRotate 4 j)) := fun j ↦ by
    fin_cases j
    · exact hQr_adj 3
    · exact hQr_adj 4
    · exact (hx35 5).mpr (Or.inr rfl)
    · exact ((hx35 3).mpr (Or.inl rfl)).symm
  have hb_not_F₂ : b ∉ Set.range F₂ := by
    rintro ⟨j, hj⟩
    fin_cases j <;> simp only [F₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · exact hb_not' ⟨3, hj⟩
    · exact hb_not' ⟨4, hj⟩
    · exact hb_not' ⟨5, hj⟩
    · exact hxb hj
  have hy_not_F₂ : y ∉ Set.range F₂ := by
    rintro ⟨j, hj⟩
    fin_cases j <;> simp only [F₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · exact hy_not' ⟨3, hj⟩
    · exact hy_not' ⟨4, hj⟩
    · exact hy_not' ⟨5, hj⟩
    · exact hxy hj
  have h0_not_F₂ : Qr 0 ∉ Set.range F₂ := by
    rintro ⟨j, hj⟩
    fin_cases j <;> simp only [F₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · exact absurd (hQr_inj hj) (by decide)
    · exact absurd (hQr_inj hj) (by decide)
    · exact absurd (hQr_inj hj) (by decide)
    · exact hx_not' ⟨0, hj.symm⟩
  have hF₂_y_false : polyParity (ν' ∘ F₂) (ν' y) = false := by
    have hf_b : polyParity (ν' ∘ F₂) (ν' b) = false :=
      (polyParity_eq_of_adj_disjoint hP' hinj_im hF₂_adj ((hb02 0).mpr (Or.inl rfl))
        h0_not_F₂ hb_not_F₂).symm.trans (hF₂_excl 0 h0_not_F₂)
    exact (polyParity_eq_of_adj_disjoint hP' hinj_im hF₂_adj hby hb_not_F₂ hy_not_F₂).symm.trans
      hf_b
  rw [hF₂_y_false, Bool.false_xor] at hxor
  have hkill_F : ∀ (F : Fin 4 → V), Injective F →
      (∀ j : Fin 4, G.Adj (F j) (F (finRotate 4 j))) →
      (∃ jb : Fin 4, F jb = b) → y ∉ Set.range F →
      (∀ k : Fin 6, Qr k ∉ Set.range F → polyParity (ν' ∘ F) (ν' (Qr k)) = false) →
      polyParity (ν' ∘ F) (ν' y) = true → False := by
    intro F hFi hFa ⟨jb, hjb⟩ hy_nF hFex hpar
    have hmem_ry : Qr ry ∈ Set.range F := by
      by_contra hnot
      have h1 := hFex ry hnot
      have h2 := polyParity_eq_of_adj_disjoint hP' hinj_im hFa hry_adj hnot hy_nF
      exact Bool.false_ne_true (h1.symm.trans (h2.trans hpar))
    obtain ⟨jr, hjr⟩ := hmem_ry
    have hj_ne : jb ≠ jr := fun h ↦ hb_not' ⟨ry, hjr.symm.trans (h ▸ hjb)⟩
    exact not_two_edges_into_four_cycle hP ht hξ hP' hinj_im hmono hFi hFa
      (i₁ := jb) (i₂ := jr) (u₁ := y) (u₂ := y)
      (fun h ↦ hj_ne (Prod.mk.inj h).1)
      ⟨hy_nF, hpar, hjb.symm ▸ hby⟩ ⟨hy_nF, hpar, hjr.symm ▸ hry_adj⟩
  have hor3 : polyParity (ν' ∘ F₁) (ν' y) = true ∨
      polyParity (ν' ∘ F₃) (ν' y) = true ∨ polyParity (ν' ∘ F₄) (ν' y) = true := by
    cases h1 : polyParity (ν' ∘ F₁) (ν' y) <;>
    cases h3 : polyParity (ν' ∘ F₃) (ν' y) <;>
    cases h4 : polyParity (ν' ∘ F₄) (ν' y)
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
                    | (rw [h1, h3, h4] at hxor; exact absurd hxor (by decide))
  rcases hor3 with h1 | h3 | h4
  · refine hkill_F F₁ hF₁_inj hF₁_adj ⟨3, rfl⟩ ?_ hF₁_excl h1
    rintro ⟨j, hj⟩
    fin_cases j <;> simp only [F₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · exact hy_not' ⟨0, hj⟩
    · exact hy_not' ⟨1, hj⟩
    · exact hy_not' ⟨2, hj⟩
    · exact hyb hj.symm
  · refine hkill_F F₃ hF₃_inj hF₃_adj ⟨0, rfl⟩ ?_ hF₃_excl h3
    rintro ⟨j, hj⟩
    fin_cases j <;> simp only [F₃, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · exact hyb hj.symm
    · exact hy_not' ⟨2, hj⟩
    · exact hy_not' ⟨3, hj⟩
    · exact hxy hj
  · refine hkill_F F₄ hF₄_inj hF₄_adj ⟨0, rfl⟩ ?_ hF₄_excl h4
    rintro ⟨j, hj⟩
    fin_cases j <;> simp only [F₄, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · exact hyb hj.symm
    · exact hxy hj
    · exact hy_not' ⟨5, hj⟩
    · exact hy_not' ⟨0, hj⟩

/-- **Inner-`P_3` classification inside any chordless enclosing CCW `6`-cycle**:
Given a chordless enclosing CCW `6`-cycle `Q` of `(G, ν)` (`TAR > 60°`) and `3` interior vertices
`a - b - d` (`¬ G.Adj a d`) with `5` total crossing edges to `Q`, there exists a cyclic rotation
`i₀ : Fin 6` and leaf ordering `(a', d')` (`{a', d'} = {a, d}`) such that `a'` connects to
`{0, 2}`, `b` connects to `{3}`, and `d'` connects to `{4, 0}` on `Q ∘ ⇑(finRotate 6 ^ i₀.1)`. -/
theorem inner_p3_inside_chordless_six_cycle [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {Q : Fin 6 → V} (hQ_inj : Injective Q)
    (hQ_adj : ∀ i : Fin 6, G.Adj (Q i) (Q (finRotate 6 i)))
    (hQ_ccw : IsCCWSimplePolygon (ν ∘ Q))
    (hQ_enc : ∀ v : V, v ∉ Set.range Q →
      polyParity ((fun w ↦ ξ * ν w) ∘ Q) (ξ * ν v) = true)
    (hQ_nc : ∀ i j : Fin 6, G.Adj (Q i) (Q j) →
      j = finRotate 6 i ∨ j = (finRotate 6).symm i)
    {a b d : V} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha_not : a ∉ Set.range Q) (hb_not : b ∉ Set.range Q) (hd_not : d ∉ Set.range Q)
    (hG_ab : G.Adj a b) (hG_bd : G.Adj b d) (hG_nad : ¬ G.Adj a d)
    (hE5 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) a).card +
      (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) b).card +
      (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) d).card = 5) :
    ∃ (i₀ : Fin 6) (a' d' : V),
      ((a' = a ∧ d' = d) ∨ (a' = d ∧ d' = a)) ∧
      (∀ k : Fin 6, G.Adj (Q ((finRotate 6 ^ i₀.1) k)) a' ↔ k = 0 ∨ k = 2) ∧
      (∀ k : Fin 6, G.Adj (Q ((finRotate 6 ^ i₀.1) k)) b ↔ k = 3) ∧
      (∀ k : Fin 6, G.Adj (Q ((finRotate 6 ^ i₀.1) k)) d' ↔ k = 4 ∨ k = 0) := by
  classical
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have hcf : G.CliqueFree 3 := cliqueFree_three_of_pi_div_three_lt_tar hD ht
  have hno_tri : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj x z := fun x y z hxy hyz hxz ↦
    hcf {x, y, z} ⟨by
      intro p hp q hq hpq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      all_goals first | exact (hpq rfl).elim | exact hxy | exact hxy.symm | exact hyz |
        exact hyz.symm | exact hxz | exact hxz.symm,
      by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyz.ne]
        · simp [hxy.ne, hxz.ne]⟩
  let ν' : V → ℂ := fun w ↦ ξ * ν w
  -- Helper: rotating `Q` by `rot : ℕ` preserves all enclosing chordless `6`-cycle hypotheses.
  have hrot_props : ∀ rot : ℕ,
      let Qr : Fin 6 → V := Q ∘ ⇑(finRotate 6 ^ rot)
      Injective Qr ∧ (∀ i : Fin 6, G.Adj (Qr i) (Qr (finRotate 6 i))) ∧
      IsCCWSimplePolygon (ν ∘ Qr) ∧
      (∀ v : V, v ∉ Set.range Qr → polyParity (ν' ∘ Qr) (ν' v) = true) ∧
      (∀ i j : Fin 6, G.Adj (Qr i) (Qr j) → j = finRotate 6 i ∨ j = (finRotate 6).symm i) ∧
      Set.range Qr = Set.range Q := by
    intro rot Qr
    have hrange : Set.range Qr = Set.range Q := by
      ext x; simp only [Set.mem_range, Qr, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨i, hi⟩ ↦ ⟨(finRotate 6 ^ rot).symm i, by
        rw [Equiv.apply_symm_apply]; exact hi⟩⟩
    have hcomm : ∀ x : Fin 6, (finRotate 6 ^ rot) (finRotate 6 x) =
        finRotate 6 ((finRotate 6 ^ rot) x) := fun x ↦ by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
    refine ⟨hQ_inj.comp (finRotate 6 ^ rot).injective,
      fun i ↦ by simpa only [Qr, Function.comp_apply, hcomm i] using hQ_adj ((finRotate 6 ^ rot) i),
      isCCWSimplePolygon_comp_finRotate_pow (by omega) hQ_ccw rot,
      fun v hv ↦ by
        rw [show ν' ∘ Qr = (ν' ∘ Q) ∘ ⇑(finRotate 6 ^ rot) from rfl, polyParity_comp_finRotate_pow]
        exact hQ_enc v (hrange ▸ hv),
      fun i j hij ↦ by
        rcases hQ_nc _ _ hij with h | h
        · left; exact (finRotate 6 ^ rot).injective (h.trans (hcomm i).symm)
        · right
          apply (finRotate 6 ^ rot).injective; apply (finRotate 6).injective
          rw [h, Equiv.apply_symm_apply, ← hcomm, Equiv.apply_symm_apply],
      hrange⟩
  -- Step 1: No vertex `w ∈ {a, b, d}` can have `≥ 3` neighbors on `Q` (3-quad star killer)!
  have hle3 : ∀ w : V, (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) w).card ≤ 3 := by
    intro w; by_contra hgt
    have h3 : 3 ≤ (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) w).card := by omega
    rcases six_cycle_three_neighbors_alt hQ_adj hcf h3 with h | h
    · have hsub : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) w) ⊆ {0, 2, 4} := fun i hi ↦ by
        have := (h i).mp (Finset.mem_filter.mp hi).2; simp [this]
      have hcard := (Finset.card_le_card hsub).trans
        (by decide : ({0, 2, 4} : Finset (Fin 6)).card ≤ 3)
      omega
    · have hsub : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) w) ⊆ {1, 3, 5} := fun i hi ↦ by
        have := (h i).mp (Finset.mem_filter.mp hi).2; simp [this]
      have hcard := (Finset.card_le_card hsub).trans
        (by decide : ({1, 3, 5} : Finset (Fin 6)).card ≤ 3)
      omega
  have hkill_star : ∀ {w u₁ u₂ : V}, w ∉ Set.range Q → u₁ ∉ Set.range Q → u₂ ∉ Set.range Q →
      u₁ ≠ w → u₂ ≠ w → G.Adj w u₁ →
      (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) w).card ≥ 3 →
      (∃ i : Fin 6, G.Adj (Q i) u₂) →
      (∃ wk : G.Walk u₁ u₂, ∀ z ∈ wk.support, z ∉ Set.range Q ∧ z ≠ w) → False := by
    intro w u₁ u₂ hw hu1 hu2 h1w h2w hwu1 h3 ⟨i2, hi2⟩ ⟨wk, hwk⟩
    rcases six_cycle_three_neighbors_alt hQ_adj hcf h3 with h024 | h135
    · exact six_star_kill_two_edges hP ht hξ hP' hinj_im hmono hQ_inj hQ_adj hQ_ccw hQ_enc hQ_nc
        hw ((h024 0).mpr (Or.inl rfl)) ((h024 2).mpr (Or.inr (Or.inl rfl)))
        ((h024 4).mpr (Or.inr (Or.inr rfl)))
        (fun h ↦ hw ⟨i2, (Prod.mk.inj h).1.symm⟩)
        (Or.inl rfl) (Or.inr ⟨i2, rfl⟩) ⟨hu1, h1w⟩ ⟨hu2, h2w⟩ hwu1 hi2 wk hwk
    · obtain ⟨h1, h2, h3', h4, h5, hrg⟩ := hrot_props 1
      have hQ1_0 : (Q ∘ ⇑(finRotate 6 ^ 1)) 0 = Q 1 := by
        simp only [Function.comp_apply]; congr 1
      have hQ1_2 : (Q ∘ ⇑(finRotate 6 ^ 1)) 2 = Q 3 := by
        simp only [Function.comp_apply]; congr 1
      have hQ1_4 : (Q ∘ ⇑(finRotate 6 ^ 1)) 4 = Q 5 := by
        simp only [Function.comp_apply]; congr 1
      exact six_star_kill_two_edges hP ht hξ hP' hinj_im hmono h1 h2 h3' h4 h5
        (hrg.symm ▸ hw) (hQ1_0.symm ▸ (h135 1).mpr (Or.inl rfl))
        (hQ1_2.symm ▸ (h135 3).mpr (Or.inr (Or.inl rfl)))
        (hQ1_4.symm ▸ (h135 5).mpr (Or.inr (Or.inr rfl)))
        (fun h ↦ hw ⟨i2, (Prod.mk.inj h).1.symm⟩)
        (Or.inl rfl) (Or.inr (hrg.symm ▸ ⟨i2, rfl⟩)) ⟨hrg.symm ▸ hu1, h1w⟩ ⟨hrg.symm ▸ hu2, h2w⟩
        hwu1 hi2 wk (fun z hz ↦ ⟨hrg.symm ▸ (hwk z hz).1, (hwk z hz).2⟩)
  set da := (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) a).card
  set db := (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) b).card
  set dd := (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) d).card
  have hda2 : da ≤ 2 := by
    by_contra hgt; have h3 : 3 ≤ da := by omega
    have hrem : 2 ≤ db + dd := by have := hle3 a; omega
    by_cases hdb : 0 < db
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp hdb
      exact hkill_star ha_not hb_not hb_not hab.symm hab.symm hG_ab h3
        ⟨i, (Finset.mem_filter.mp hi).2⟩
        ⟨.nil, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          rw [hz]; exact ⟨hb_not, hab.symm⟩⟩
    · have hdd : 0 < dd := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hdd
      exact hkill_star ha_not hb_not hd_not hab.symm had.symm hG_ab h3
        ⟨i, (Finset.mem_filter.mp hi).2⟩
        ⟨.cons hG_bd .nil, fun z hz ↦ by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact ⟨hb_not, hab.symm⟩
          · exact ⟨hd_not, had.symm⟩⟩
  have hdd2 : dd ≤ 2 := by
    by_contra hgt; have h3 : 3 ≤ dd := by omega
    have hrem : 2 ≤ da + db := by have := hle3 d; omega
    by_cases hdb : 0 < db
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp hdb
      exact hkill_star hd_not hb_not hb_not hbd hbd hG_bd.symm h3
        ⟨i, (Finset.mem_filter.mp hi).2⟩
        ⟨.nil, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          rw [hz]; exact ⟨hb_not, hbd⟩⟩
    · have hda : 0 < da := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hda
      exact hkill_star hd_not hb_not ha_not hbd had hG_bd.symm h3
        ⟨i, (Finset.mem_filter.mp hi).2⟩
        ⟨.cons hG_ab.symm .nil, fun z hz ↦ by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact ⟨hb_not, hbd⟩
          · exact ⟨ha_not, had⟩⟩
  have hdb2 : db ≤ 2 := by
    by_contra hgt; have h3 : 3 ≤ db := by omega
    have hrem : 2 ≤ da + dd := by have := hle3 b; omega
    by_cases hda : 0 < da
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp hda
      exact hkill_star hb_not ha_not ha_not hab hab hG_ab.symm h3
        ⟨i, (Finset.mem_filter.mp hi).2⟩
        ⟨.nil, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          rw [hz]; exact ⟨ha_not, hab⟩⟩
    · have hdd : 0 < dd := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hdd
      exact hkill_star hb_not hd_not hd_not hbd.symm hbd.symm hG_bd h3
        ⟨i, (Finset.mem_filter.mp hi).2⟩
        ⟨.nil, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          rw [hz]; exact ⟨hd_not, hbd.symm⟩⟩
  -- Step 2: Kill `db = 2` via the 4-quad partition (`inner_p3_kill_db2`)!
  have hdb_ne2 : db ≠ 2 := by
    intro hdb2_eq
    by_cases hda_eq2 : da = 2
    · exact inner_p3_kill_db2 hP ht hξ hP' hinj_im hmono hQ_inj hQ_adj hQ_ccw hQ_enc hQ_nc
        hab hbd.symm had hb_not ha_not hd_not hG_ab.symm hG_bd hdb2_eq hda_eq2 (by omega)
    · exact inner_p3_kill_db2 hP ht hξ hP' hinj_im hmono hQ_inj hQ_adj hQ_ccw hQ_enc hQ_nc
        hbd.symm hab had.symm hb_not hd_not ha_not hG_bd hG_ab.symm hdb2_eq (by omega) (by omega)
  -- Therefore `da = 2, db = 1, dd = 2`!
  have hda_eq2 : da = 2 := by omega
  have hdb_eq1 : db = 1 := by omega
  have hdd_eq2 : dd = 2 := by omega
  -- Step 3: Neither `a` nor `d` can have opposite `{0, 3}` neighbors (4 edges into a `5`-gon!).
  have hkill_opp : ∀ (x y : V), x ≠ b → y ≠ b → x ≠ y →
      x ∉ Set.range Q → y ∉ Set.range Q → G.Adj x b → G.Adj b y →
      (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) x).card = 2 →
      (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) y).card = 2 →
      ∃ i₀ : Fin 6, ∀ k : Fin 6, G.Adj (Q ((finRotate 6 ^ i₀.1) k)) x ↔ k = 0 ∨ k = 2 := by
    intro x y hxb hyb hxy hx_not hy_not hxb_e hby_e hNx2 hNy2
    obtain ⟨i₀, hx_dist2 | hx_opp⟩ := six_cycle_two_neighbors_shape hQ_adj hcf hNx2
    · exact ⟨i₀, hx_dist2⟩
    · exfalso
      obtain ⟨hQr_inj, hQr_adj, hQr_ccw, hQr_enc, hQr_nc, hQr_rg⟩ := hrot_props i₀.1
      let Qr : Fin 6 → V := Q ∘ ⇑(finRotate 6 ^ i₀.1)
      have hx_not' : x ∉ Set.range Qr := hQr_rg.symm ▸ hx_not
      have hb_not' : b ∉ Set.range Qr := hQr_rg.symm ▸ hb_not
      have hy_not' : y ∉ Set.range Qr := hQr_rg.symm ▸ hy_not
      obtain ⟨hex1, hex2⟩ := six_split_five_subcycles hP hξ hP' hinj_im hmono hQr_inj hQr_adj
        hQr_ccw hQr_enc hQr_nc hx_not' ((hx_opp 0).mpr (Or.inl rfl)) ((hx_opp 3).mpr (Or.inr rfl))
      let P₁ : Fin 5 → V := ![Qr 0, Qr 1, Qr 2, Qr 3, x]
      let P₂ : Fin 5 → V := ![Qr 0, x, Qr 3, Qr 4, Qr 5]
      have hP₁_inj : Injective P₁ := fun p q hpq ↦ by
        fin_cases p <;> fin_cases q <;> try rfl
        all_goals
          exfalso
          simp only [P₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpq
          first | exact hx_not' ⟨_, hpq.symm⟩ | exact hx_not' ⟨_, hpq⟩
                | exact absurd (hQr_inj hpq) (by decide)
      have hP₁_adj : ∀ j : Fin 5, G.Adj (P₁ j) (P₁ (finRotate 5 j)) := fun j ↦ by
        fin_cases j
        · exact hQr_adj 0
        · exact hQr_adj 1
        · exact hQr_adj 2
        · exact (hx_opp 3).mpr (Or.inr rfl)
        · exact ((hx_opp 0).mpr (Or.inl rfl)).symm
      have hP₂_inj : Injective P₂ := fun p q hpq ↦ by
        fin_cases p <;> fin_cases q <;> try rfl
        all_goals
          exfalso
          simp only [P₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpq
          first | exact hx_not' ⟨_, hpq.symm⟩ | exact hx_not' ⟨_, hpq⟩
                | exact absurd (hQr_inj hpq) (by decide)
      have hP₂_adj : ∀ j : Fin 5, G.Adj (P₂ j) (P₂ (finRotate 5 j)) := fun j ↦ by
        fin_cases j
        · exact (hx_opp 0).mpr (Or.inl rfl)
        · exact ((hx_opp 3).mpr (Or.inr rfl)).symm
        · exact hQr_adj 3
        · exact hQr_adj 4
        · exact hQr_adj 5
      have hNb1' : (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (Qr k) b).card = 1 := by
        rw [← hdb_eq1]
        refine Finset.card_bij (fun k _ ↦ (finRotate 6 ^ i₀.1) k) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
        · intro p _ q _ h; exact (finRotate 6 ^ i₀.1).injective h
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨(finRotate 6 ^ i₀.1).symm k, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Qr, Function.comp_apply,
              Equiv.apply_symm_apply]; exact hk, Equiv.apply_symm_apply _ _⟩
      have hNy2' : (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (Qr k) y).card = 2 := by
        rw [← hNy2]
        refine Finset.card_bij (fun k _ ↦ (finRotate 6 ^ i₀.1) k) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
        · intro p _ q _ h; exact (finRotate 6 ^ i₀.1).injective h
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨(finRotate 6 ^ i₀.1).symm k, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Qr, Function.comp_apply,
              Equiv.apply_symm_apply]; exact hk, Equiv.apply_symm_apply _ _⟩
      obtain ⟨rb, hrb_set⟩ := Finset.card_eq_one.mp hNb1'
      have hrb_mem : rb ∈ Finset.univ.filter (fun k : Fin 6 ↦ G.Adj (Qr k) b) := by
        rw [hrb_set]; exact Finset.mem_singleton_self rb
      have hrb_adj : G.Adj (Qr rb) b := (Finset.mem_filter.mp hrb_mem).2
      obtain ⟨y₁, y₂, hy_ne, hy_set⟩ := Finset.card_eq_two.mp hNy2'
      have hy1_mem : y₁ ∈ Finset.univ.filter (fun k : Fin 6 ↦ G.Adj (Qr k) y) := by
        rw [hy_set]; simp
      have hy2_mem : y₂ ∈ Finset.univ.filter (fun k : Fin 6 ↦ G.Adj (Qr k) y) := by
        rw [hy_set]; simp
      have hy1_adj : G.Adj (Qr y₁) y := (Finset.mem_filter.mp hy1_mem).2
      have hy2_adj : G.Adj (Qr y₂) y := (Finset.mem_filter.mp hy2_mem).2
      have hkill_P : ∀ (P : Fin 5 → V), Injective P →
          (∀ j : Fin 5, G.Adj (P j) (P (finRotate 5 j))) →
          (∃ jx : Fin 5, P jx = x) → b ∉ Set.range P → y ∉ Set.range P →
          (∀ k : Fin 6, Qr k ∉ Set.range P → polyParity (ν' ∘ P) (ν' (Qr k)) = false) →
          polyParity (ν' ∘ P) (ν' b) = true → False := by
        intro P hPi hPa ⟨jx, hjx⟩ hb_nP hy_nP hPex hpar_b
        have hpar_y : polyParity (ν' ∘ P) (ν' y) = true :=
          (polyParity_eq_of_adj_disjoint hP' hinj_im hPa hby_e hb_nP hy_nP).symm.trans hpar_b
        have hmem_of : ∀ {k : Fin 6} {w : V}, w ∉ Set.range P → polyParity (ν' ∘ P) (ν' w) = true →
            G.Adj (Qr k) w → ∃ j : Fin 5, P j = Qr k := by
          intro k w hw hpar hadj
          by_contra hnot
          have hk_nP : Qr k ∉ Set.range P := fun ⟨j, hj⟩ ↦ hnot ⟨j, hj⟩
          have h1 := hPex k hk_nP
          have h2 := polyParity_eq_of_adj_disjoint hP' hinj_im hPa hadj hk_nP hw
          exact Bool.false_ne_true (h1.symm.trans (h2.trans hpar))
        obtain ⟨jb, hjb⟩ := hmem_of hb_nP hpar_b hrb_adj
        obtain ⟨jy1, hjy1⟩ := hmem_of hy_nP hpar_y hy1_adj
        obtain ⟨jy2, hjy2⟩ := hmem_of hy_nP hpar_y hy2_adj
        have hne_xb : jx ≠ jb := fun h ↦ hx_not' ⟨rb, hjb.symm.trans (h ▸ hjx)⟩
        have hne_y12 : jy1 ≠ jy2 := fun h ↦ hy_ne (hQr_inj (hjy1.symm.trans (h ▸ hjy2)))
        let S : Finset (Fin 5 × V) := {(jx, b), (jb, b), (jy1, y), (jy2, y)}
        have hS4 : 4 ≤ S.card := by
          have hcard : S.card = 4 := by
            simp only [S]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hne_y12]
            · simp [hyb.symm]
            · simp [hne_xb, hyb.symm]
          omega
        refine not_four_edges_into_five_cycle hP ht hξ hP' hinj_im hmono hPi hPa S hS4 ?_
        intro p hp
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨hb_nP, hpar_b, hjx.symm ▸ hxb_e⟩
        · exact ⟨hb_nP, hpar_b, hjb.symm ▸ hrb_adj⟩
        · exact ⟨hy_nP, hpar_y, hjy1.symm ▸ hy1_adj⟩
        · exact ⟨hy_nP, hpar_y, hjy2.symm ▸ hy2_adj⟩
      have hxor := polyParity_six_split_five_xor (P := ν' ∘ Qr) (w := ν' x) (z := ν' b)
      have h1e : ![(ν' ∘ Qr) 0, (ν' ∘ Qr) 1, (ν' ∘ Qr) 2, (ν' ∘ Qr) 3, ν' x] = ν' ∘ P₁ := by
        ext k; fin_cases k <;> rfl
      have h2e : ![(ν' ∘ Qr) 0, ν' x, (ν' ∘ Qr) 3, (ν' ∘ Qr) 4, (ν' ∘ Qr) 5] = ν' ∘ P₂ := by
        ext k; fin_cases k <;> rfl
      rw [h1e, h2e, hQr_enc b hb_not'] at hxor
      have hor : polyParity (ν' ∘ P₁) (ν' b) = true ∨ polyParity (ν' ∘ P₂) (ν' b) = true := by
        cases h1 : polyParity (ν' ∘ P₁) (ν' b) <;> cases h2 : polyParity (ν' ∘ P₂) (ν' b)
        all_goals first | exact Or.inl rfl | exact Or.inr rfl
                        | (rw [h1, h2] at hxor; exact absurd hxor (by decide))
      rcases hor with h1 | h2
      · refine hkill_P P₁ hP₁_inj hP₁_adj ⟨4, rfl⟩ ?_ ?_ (fun k hk ↦ hex1 k (by
          fin_cases k
          · exact (hk ⟨0, rfl⟩).elim
          · exact (hk ⟨1, rfl⟩).elim
          · exact (hk ⟨2, rfl⟩).elim
          · exact (hk ⟨3, rfl⟩).elim
          · exact Or.inl rfl
          · exact Or.inr rfl)) h1
        · rintro ⟨j, hj⟩
          fin_cases j <;> simp only [P₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
          · exact hb_not' ⟨0, hj⟩
          · exact hb_not' ⟨1, hj⟩
          · exact hb_not' ⟨2, hj⟩
          · exact hb_not' ⟨3, hj⟩
          · exact hxb hj
        · rintro ⟨j, hj⟩
          fin_cases j <;> simp only [P₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
          · exact hy_not' ⟨0, hj⟩
          · exact hy_not' ⟨1, hj⟩
          · exact hy_not' ⟨2, hj⟩
          · exact hy_not' ⟨3, hj⟩
          · exact hxy hj
      · refine hkill_P P₂ hP₂_inj hP₂_adj ⟨1, rfl⟩ ?_ ?_ (fun k hk ↦ hex2 k (by
          fin_cases k
          · exact (hk ⟨0, rfl⟩).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hk ⟨2, rfl⟩).elim
          · exact (hk ⟨3, rfl⟩).elim
          · exact (hk ⟨4, rfl⟩).elim)) h2
        · rintro ⟨j, hj⟩
          fin_cases j <;> simp only [P₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
          · exact hb_not' ⟨0, hj⟩
          · exact hxb hj
          · exact hb_not' ⟨3, hj⟩
          · exact hb_not' ⟨4, hj⟩
          · exact hb_not' ⟨5, hj⟩
        · rintro ⟨j, hj⟩
          fin_cases j <;> simp only [P₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
          · exact hy_not' ⟨0, hj⟩
          · exact hxy hj
          · exact hy_not' ⟨3, hj⟩
          · exact hy_not' ⟨4, hj⟩
          · exact hy_not' ⟨5, hj⟩
  -- Both `a` and `d` have distance-`2` neighbors on `Q`! Rotate so `N_Qr(a) = {0, 2}`.
  obtain ⟨i₀, ha02⟩ := hkill_opp a d hab hbd.symm had ha_not hd_not hG_ab hG_bd hda_eq2 hdd_eq2
  obtain ⟨hQr_inj, hQr_adj, hQr_ccw, hQr_enc, hQr_nc, hQr_rg⟩ := hrot_props i₀.1
  let Qr : Fin 6 → V := Q ∘ ⇑(finRotate 6 ^ i₀.1)
  have ha_not' : a ∉ Set.range Qr := hQr_rg.symm ▸ ha_not
  have hb_not' : b ∉ Set.range Qr := hQr_rg.symm ▸ hb_not
  have hd_not' : d ∉ Set.range Qr := hQr_rg.symm ▸ hd_not
  have hQr_int := enclosing_chordless_int hP hξ hP' hinj_im hmono (by omega) hQr_inj hQr_adj
    hQr_ccw hQr_enc hQr_nc
  -- Also `d` has distance-`2` neighbors on `Qr`!
  obtain ⟨j₀, hd_rot⟩ := hkill_opp d a hbd.symm hab had.symm hd_not ha_not hG_bd.symm hG_ab.symm
    hdd_eq2 hda_eq2
  let k_d : Fin 6 := (finRotate 6 ^ i₀.1).symm j₀
  have hd_dist2 : ∀ k : Fin 6, G.Adj (Qr k) d ↔ k = k_d ∨ k = finRotate 6 (finRotate 6 k_d) := by
    intro k
    have h1 : Qr k =
        Q ((finRotate 6 ^ j₀.1) ((finRotate 6 ^ j₀.1).symm ((finRotate 6 ^ i₀.1) k))) := by
      dsimp only [Qr, Function.comp_apply]; rw [Equiv.apply_symm_apply]
    rw [h1, hd_rot]
    have hfin : ∀ a b c : Fin 6,
        (finRotate 6 ^ b.1).symm ((finRotate 6 ^ a.1) c) = 0 ∨
        (finRotate 6 ^ b.1).symm ((finRotate 6 ^ a.1) c) = 2 ↔
        c = (finRotate 6 ^ a.1).symm b ∨
        c = finRotate 6 (finRotate 6 ((finRotate 6 ^ a.1).symm b)) := by decide
    exact hfin i₀ j₀ k
  -- Helper: if ANY vertex `x ∈ {a, d}` has `N_Qr(x) = {r, r + 2}` and `y` is the other leaf
  -- (`G.Adj x b`, `G.Adj b y`), `b` and `y` lie outside `![Qr r, Qr (r+1), Qr (r+2), x]`
  -- AND neither `b` nor `y` can be adjacent to `Qr (r + 1)`!
  have hear_kill : ∀ (r : Fin 6) (x y : V),
      x ∉ Set.range Qr → y ∉ Set.range Qr → x ≠ b → y ≠ b → x ≠ y →
      G.Adj x b → G.Adj b y →
      (∀ k : Fin 6, G.Adj (Qr k) x ↔ k = r ∨ k = finRotate 6 (finRotate 6 r)) →
      (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (Qr k) y).card = 2 →
      ¬ G.Adj (Qr (finRotate 6 r)) b ∧ ¬ G.Adj (Qr (finRotate 6 r)) y ∧
      polyParity (ν' ∘ ![Qr r, Qr (finRotate 6 r), Qr (finRotate 6 (finRotate 6 r)), x]) (ν' y) =
        false := by
    intro r x y hx_n hy_n hxb hyb hxy hxb_e hby_e hx_r hNy2'
    obtain ⟨hRr_i, hRr_a, hRr_c, hRr_e, hRr_n, hRr_rg⟩ := hrot_props (i₀.1 + r.1)
    let Rr : Fin 6 → V := Q ∘ ⇑(finRotate 6 ^ (i₀.1 + r.1))
    have hRr_eq : ∀ t : Fin 6, Rr t = Qr ((finRotate 6 ^ r.1) t) := fun t ↦ by
      dsimp only [Rr, Qr]; simp only [Function.comp_apply, pow_add, Equiv.Perm.mul_apply]
    have hRr0 : Rr 0 = Qr r := by rw [hRr_eq]; congr 1; fin_cases r <;> decide
    have hRr1 : Rr 1 = Qr (finRotate 6 r) := by rw [hRr_eq]; congr 1; fin_cases r <;> decide
    have hRr2 : Rr 2 = Qr (finRotate 6 (finRotate 6 r)) := by
      rw [hRr_eq]; congr 1; fin_cases r <;> decide
    have hx_nR : x ∉ Set.range Rr := by
      rw [hRr_rg, ← hQr_rg]; exact hx_n
    have hb_nR : b ∉ Set.range Rr := by
      rw [hRr_rg, ← hQr_rg]; exact hb_not'
    have hy_nR : y ∉ Set.range Rr := by
      rw [hRr_rg, ← hQr_rg]; exact hy_n
    have hx0 : G.Adj (Rr 0) x := hRr0 ▸ (hx_r r).mpr (Or.inl rfl)
    have hx2 : G.Adj (Rr 2) x := hRr2 ▸ (hx_r _).mpr (Or.inr rfl)
    obtain ⟨_, hex1, _, hfalse_Q₂⟩ := six_ear_subcycles hP hξ hP' hinj_im hmono hRr_i hRr_a hRr_c
      hRr_e hRr_n hx_nR hx0 hx2
    let E₁ : Fin 4 → V := ![Rr 0, Rr 1, Rr 2, x]
    let E₂ : Fin 6 → V := ![Rr 0, x, Rr 2, Rr 3, Rr 4, Rr 5]
    have hE₁_inj : Injective E₁ := fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;> try rfl
      all_goals
        exfalso
        simp only [E₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpq
        first | exact hx_nR ⟨_, hpq.symm⟩ | exact hx_nR ⟨_, hpq⟩
              | exact absurd (hRr_i hpq) (by decide)
    have hE₁_adj : ∀ j : Fin 4, G.Adj (E₁ j) (E₁ (finRotate 4 j)) := fun j ↦ by
      fin_cases j
      · exact hRr_a 0
      · exact hRr_a 1
      · exact hx2
      · exact hx0.symm
    have hE₂_adj : ∀ j : Fin 6, G.Adj (E₂ j) (E₂ (finRotate 6 j)) := fun j ↦ by
      fin_cases j
      · exact hx0
      · exact hx2.symm
      · exact hRr_a 2
      · exact hRr_a 3
      · exact hRr_a 4
      · exact hRr_a 5
    have hb_nE₁ : b ∉ Set.range E₁ := by
      rintro ⟨j, hj⟩
      fin_cases j <;> simp only [E₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
      · exact hb_nR ⟨0, hj⟩
      · exact hb_nR ⟨1, hj⟩
      · exact hb_nR ⟨2, hj⟩
      · exact hxb hj
    have hy_nE₁ : y ∉ Set.range E₁ := by
      rintro ⟨j, hj⟩
      fin_cases j <;> simp only [E₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
      · exact hy_nR ⟨0, hj⟩
      · exact hy_nR ⟨1, hj⟩
      · exact hy_nR ⟨2, hj⟩
      · exact hxy hj
    have hpar_eq : polyParity (ν' ∘ E₁) (ν' b) = polyParity (ν' ∘ E₁) (ν' y) :=
      polyParity_eq_of_adj_disjoint hP' hinj_im hE₁_adj hby_e hb_nE₁ hy_nE₁
    have hy_false_E₁ : polyParity (ν' ∘ E₁) (ν' y) = false := by
      by_contra hne_f
      have htrue_y : polyParity (ν' ∘ E₁) (ν' y) = true := by
        cases h : polyParity (ν' ∘ E₁) (ν' y)
        · exact (hne_f h).elim
        · rfl
      have htrue_b : polyParity (ν' ∘ E₁) (ν' b) = true := hpar_eq.trans htrue_y
      have hNy_pos : 0 < (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (Rr k) y).card := by
        have hcard : (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (Rr k) y).card = 2 := by
          rw [← hNy2']
          refine Finset.card_bij (fun k _ ↦ (finRotate 6 ^ r.1) k) ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            rwa [← hRr_eq]
          · intro p _ q _ h; exact (finRotate 6 ^ r.1).injective h
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact ⟨(finRotate 6 ^ r.1).symm k, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hRr_eq,
                Equiv.apply_symm_apply]; exact hk, Equiv.apply_symm_apply _ _⟩
        omega
      obtain ⟨ky, hky⟩ := Finset.card_pos.mp hNy_pos
      have hky_adj : G.Adj (Rr ky) y := (Finset.mem_filter.mp hky).2
      have hky_in : Rr ky ∈ Set.range E₁ := by
        by_contra hnot
        have hk345 : ky = 3 ∨ ky = 4 ∨ ky = 5 := by
          fin_cases ky
          · exact (hnot ⟨0, rfl⟩).elim
          · exact (hnot ⟨1, rfl⟩).elim
          · exact (hnot ⟨2, rfl⟩).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        exact Bool.false_ne_true ((hex1 ky hk345).symm.trans
          ((polyParity_eq_of_adj_disjoint hP' hinj_im hE₁_adj hky_adj hnot hy_nE₁).trans htrue_y))
      obtain ⟨jy, hjy⟩ := hky_in
      exact not_two_edges_into_four_cycle hP ht hξ hP' hinj_im hmono hE₁_inj hE₁_adj
        (i₁ := (3 : Fin 4)) (i₂ := jy) (u₁ := b) (u₂ := y)
        (fun h ↦ hyb (Prod.mk.inj h).2.symm)
        ⟨hb_nE₁, htrue_b, hxb_e⟩ ⟨hy_nE₁, htrue_y, hjy.symm ▸ hky_adj⟩
    have hb_false_E₁ : polyParity (ν' ∘ E₁) (ν' b) = false := hpar_eq.trans hy_false_E₁
    have hE₁_eq : ![Qr r, Qr (finRotate 6 r), Qr (finRotate 6 (finRotate 6 r)), x] = E₁ := by
      ext j; fin_cases j <;> simp [E₁, hRr0, hRr1, hRr2]
    have hnot_adj1 : ∀ w : V, w ∉ Set.range Rr → w ≠ x → polyParity (ν' ∘ E₁) (ν' w) = false →
        ¬ G.Adj (Rr 1) w := by
      intro w hw_nR hwx hf_E1 hadj1
      have h1_nE₂ : Rr 1 ∉ Set.range E₂ := by
        rintro ⟨j, hj⟩
        fin_cases j <;> simp only [E₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact absurd (hRr_i hj) (by decide)
        · exact hx_nR ⟨1, hj.symm⟩
        · exact absurd (hRr_i hj) (by decide)
        · exact absurd (hRr_i hj) (by decide)
        · exact absurd (hRr_i hj) (by decide)
        · exact absurd (hRr_i hj) (by decide)
      have hw_nE₂ : w ∉ Set.range E₂ := by
        rintro ⟨j, hj⟩
        fin_cases j <;> simp only [E₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact hw_nR ⟨0, hj⟩
        · exact hwx hj.symm
        · exact hw_nR ⟨2, hj⟩
        · exact hw_nR ⟨3, hj⟩
        · exact hw_nR ⟨4, hj⟩
        · exact hw_nR ⟨5, hj⟩
      have hf_E2 : polyParity (ν' ∘ E₂) (ν' w) = false :=
        (polyParity_eq_of_adj_disjoint hP' hinj_im hE₂_adj hadj1 h1_nE₂ hw_nE₂).symm.trans
          hfalse_Q₂
      have hxor := polyParity_six_ear_xor (P := ν' ∘ Rr) (w := ν' x) (z := ν' w)
      have h1e : ![(ν' ∘ Rr) 0, (ν' ∘ Rr) 1, (ν' ∘ Rr) 2, ν' x] = ν' ∘ E₁ := by
        ext k; fin_cases k <;> rfl
      have h2e : ![(ν' ∘ Rr) 0, ν' x, (ν' ∘ Rr) 2, (ν' ∘ Rr) 3, (ν' ∘ Rr) 4, (ν' ∘ Rr) 5] =
          ν' ∘ E₂ := by ext k; fin_cases k <;> rfl
      rw [h1e, h2e, hRr_e w hw_nR, hf_E1, hf_E2] at hxor
      exact absurd hxor (by decide)
    exact ⟨hRr1 ▸ hnot_adj1 b hb_nR hxb.symm hb_false_E₁,
      hRr1 ▸ hnot_adj1 y hy_nR hxy.symm hy_false_E₁,
      hE₁_eq.symm ▸ hy_false_E₁⟩
  -- Apply `hear_kill` to `a` (`r = 0`): neither `b` nor `d` is adj to `Qr 1`, and `d` is outside
  -- `![Qr 0, Qr 1, Qr 2, a]`!
  have hNd2' : (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (Qr k) d).card = 2 := by
    rw [← hdd_eq2]
    refine Finset.card_bij (fun k _ ↦ (finRotate 6 ^ i₀.1) k) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · intro p _ q _ h; exact (finRotate 6 ^ i₀.1).injective h
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨(finRotate 6 ^ i₀.1).symm k, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Qr, Function.comp_apply,
          Equiv.apply_symm_apply]; exact hk, Equiv.apply_symm_apply _ _⟩
  have hNa2' : (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (Qr k) a).card = 2 := by
    rw [← hda_eq2]
    refine Finset.card_bij (fun k _ ↦ (finRotate 6 ^ i₀.1) k) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · intro p _ q _ h; exact (finRotate 6 ^ i₀.1).injective h
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨(finRotate 6 ^ i₀.1).symm k, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Qr, Function.comp_apply,
          Equiv.apply_symm_apply]; exact hk, Equiv.apply_symm_apply _ _⟩
  obtain ⟨hb_n1, hd_n1, hd_out_Ea⟩ := hear_kill 0 a d ha_not' hd_not' hab hbd.symm had hG_ab hG_bd
    ha02 hNd2'
  -- Also apply `hear_kill` to `d` (`r = k_d`)!
  obtain ⟨hb_nkd1, ha_nkd1, _⟩ := hear_kill k_d d a hd_not' ha_not' hbd.symm hab had.symm
    hG_bd.symm hG_ab.symm hd_dist2 hNa2'
  -- Extract unique neighbor `rb` of `b` on `Qr`.
  have hNb1' : (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (Qr k) b).card = 1 := by
    rw [← hdb_eq1]
    refine Finset.card_bij (fun k _ ↦ (finRotate 6 ^ i₀.1) k) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · intro p _ q _ h; exact (finRotate 6 ^ i₀.1).injective h
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨(finRotate 6 ^ i₀.1).symm k, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Qr, Function.comp_apply,
          Equiv.apply_symm_apply]; exact hk, Equiv.apply_symm_apply _ _⟩
  obtain ⟨rb, hrb_set⟩ := Finset.card_eq_one.mp hNb1'
  have hrb_iff : ∀ k : Fin 6, G.Adj (Qr k) b ↔ k = rb := fun k ↦ by
    have hm : k ∈ ({rb} : Finset (Fin 6)) ↔ k = rb := by simp
    rw [← hm, ← hrb_set]; simp
  have hrb_adj : G.Adj (Qr rb) b := (hrb_iff rb).mpr rfl
  -- `rb ∉ {0, 2}` (adj to `a`), `rb ≠ 1` (`hb_n1`), `rb ∉ {k_d, k_d+2}` (adj to `d`), `rb ≠ k_d+1`!
  have hrb_n0 : rb ≠ 0 := fun h ↦
    hno_tri _ _ _ ((ha02 0).mpr (Or.inl rfl)) hG_ab ((hrb_iff 0).mpr h.symm)
  have hrb_n2 : rb ≠ 2 := fun h ↦
    hno_tri _ _ _ ((ha02 2).mpr (Or.inr rfl)) hG_ab ((hrb_iff 2).mpr h.symm)
  have hrb_n1 : rb ≠ 1 := fun h ↦ hb_n1 ((hrb_iff 1).mpr h.symm)
  have hrb_nkd : rb ≠ k_d := fun h ↦
    hno_tri _ _ _ ((hd_dist2 k_d).mpr (Or.inl rfl)) hG_bd.symm ((hrb_iff k_d).mpr h.symm)
  have hrb_nkd2 : rb ≠ finRotate 6 (finRotate 6 k_d) := fun h ↦
    hno_tri _ _ _ ((hd_dist2 _).mpr (Or.inr rfl)) hG_bd.symm ((hrb_iff _).mpr h.symm)
  have hrb_nkd1 : rb ≠ finRotate 6 k_d := fun h ↦ hb_nkd1 ((hrb_iff _).mpr h.symm)
  -- Kill `k_d = 0` (`N_Qr(d) = {0, 2}`) via ray-ordering at `Qr 0`!
  have hkd_ne0 : k_d ≠ 0 := by
    intro hk0
    have hd0 : G.Adj (Qr 0) d := (hd_dist2 0).mpr (Or.inl hk0.symm)
    have hd2 : G.Adj (Qr 2) d := (hd_dist2 2).mpr (Or.inr (by rw [hk0]; decide))
    have ha0 : G.Adj (Qr 0) a := (ha02 0).mpr (Or.inl rfl)
    have ha2 : G.Adj (Qr 2) a := (ha02 2).mpr (Or.inr rfl)
    obtain ⟨hEa_ccw, _, _, _⟩ := six_ear_subcycles hP hξ hP' hinj_im hmono hQr_inj hQr_adj
      hQr_ccw hQr_enc hQr_nc ha_not' ha0 ha2
    obtain ⟨hEd_ccw, _, _, _⟩ := six_ear_subcycles hP hξ hP' hinj_im hmono hQr_inj hQr_adj
      hQr_ccw hQr_enc hQr_nc hd_not' hd0 hd2
    let Ea : Fin 4 → V := ![Qr 0, Qr 1, Qr 2, a]
    let Ed : Fin 4 → V := ![Qr 0, Qr 1, Qr 2, d]
    have hEa_adj : ∀ j : Fin 4, G.Adj (Ea j) (Ea (finRotate 4 j)) := fun j ↦ by
      fin_cases j
      · exact hQr_adj 0
      · exact hQr_adj 1
      · exact ha2
      · exact ha0.symm
    have hEd_inj : Injective Ed := fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;> try rfl
      all_goals
        exfalso
        simp only [Ed, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpq
        first | exact hd_not' ⟨_, hpq.symm⟩ | exact hd_not' ⟨_, hpq⟩
              | exact absurd (hQr_inj hpq) (by decide)
    have hEd_adj : ∀ j : Fin 4, G.Adj (Ed j) (Ed (finRotate 4 j)) := fun j ↦ by
      fin_cases j
      · exact hQr_adj 0
      · exact hQr_adj 1
      · exact hd2
      · exact hd0.symm
    have hEa_hd := isHeightDistinctCCW_of_ccw_mul_left hξ hEa_ccw hinj_im hmono
    have hEd_hd := isHeightDistinctCCW_of_ccw_mul_left hξ hEd_ccw hinj_im hmono
    -- Compare `ccwAngle (Qr 1 - Qr 0) (a - Qr 0)` vs `ccwAngle (Qr 1 - Qr 0) (d - Qr 0)`!
    let v1 := ν (Qr 1) - ν (Qr 0)
    let v5 := ν (Qr 5) - ν (Qr 0)
    let va := ν a - ν (Qr 0)
    let vd := ν d - ν (Qr 0)
    have hv1 : v1 ≠ 0 := sub_ne_zero.mpr (hD.1.ne (hQr_adj 0).ne.symm)
    have hv5 : v5 ≠ 0 := sub_ne_zero.mpr (hD.1.ne (hQr_adj 5).ne)
    have hva : va ≠ 0 := sub_ne_zero.mpr (hD.1.ne ha0.ne.symm)
    have hvd : vd ≠ 0 := sub_ne_zero.mpr (hD.1.ne hd0.ne.symm)
    have hsa := hQr_int 0 a ha0 (fun h ↦ ha_not' ⟨1, h.symm⟩) (fun h ↦ ha_not' ⟨5, h.symm⟩)
    have hsd := hQr_int 0 d hd0 (fun h ↦ hd_not' ⟨1, h.symm⟩) (fun h ↦ hd_not' ⟨5, h.symm⟩)
    have hdir_ne : (va.arg : Real.Angle) ≠ (vd.arg : Real.Angle) := by
      intro harg
      have hang := ht.trans_le (totalAngularResolution_le_incidentAngle ha0 hd0 had)
      have harg_eq : va.arg = vd.arg := by
        have hcoe : ((va.arg - vd.arg : ℝ) : Real.Angle) = 0 := by
          rw [Real.Angle.coe_sub, harg, sub_self]
        obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hcoe
        rw [zsmul_eq_mul] at hk
        have ha1 := Complex.neg_pi_lt_arg va; have ha2 := Complex.arg_le_pi va
        have hd1 := Complex.neg_pi_lt_arg vd; have hd2 := Complex.arg_le_pi vd
        have hk0 : k = 0 := by
          by_contra hk0
          rcases lt_or_gt_of_ne hk0 with hneg | hpos
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
            nlinarith [Real.pi_pos]
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
            nlinarith [Real.pi_pos]
        rw [hk0] at hk; simp at hk; linarith
      have hangle0 : incidentAngle ν (Qr 0) a d = 0 := by
        rw [incidentAngle_eq_angle]
        have hpos : ∃ r : ℝ, 0 < r ∧ va = r • vd := by
          refine ⟨‖va‖ / ‖vd‖, div_pos (norm_pos_iff.mpr hva) (norm_pos_iff.mpr hvd), ?_⟩
          have h1 := Complex.norm_mul_exp_arg_mul_I va
          have h2 := Complex.norm_mul_exp_arg_mul_I vd
          rw [Complex.real_smul, Complex.ofReal_div]
          have hnd : (‖vd‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hvd)
          calc va = ↑‖va‖ * Complex.exp (↑va.arg * Complex.I) := h1.symm
            _ = ↑‖va‖ / ↑‖vd‖ * (↑‖vd‖ * Complex.exp (↑va.arg * Complex.I)) := by
                field_simp [hnd]
            _ = ↑‖va‖ / ↑‖vd‖ * vd := by rw [harg_eq, h2]
        obtain ⟨r, hr, heq⟩ := hpos
        rw [show ν a - ν (Qr 0) = va from rfl, show ν d - ν (Qr 0) = vd from rfl, heq,
          InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
          InnerProductGeometry.angle_self hvd]
      linarith [Real.pi_pos]
    have hccw_ne : ccwAngle v1 va ≠ ccwAngle v1 vd := fun h ↦ by
      apply hdir_ne
      have := congrArg (fun x : ℝ ↦ (x : Real.Angle)) h
      rw [ccwAngle_coe_angle hv1 hva, ccwAngle_coe_angle hv1 hvd] at this
      exact sub_left_inj.mp this
    have h1a : (v1.arg : Real.Angle) ≠ (va.arg : Real.Angle) :=
      fun h ↦ sbtw_irrefl_left (h ▸ hsa)
    have h1d : (v1.arg : Real.Angle) ≠ (vd.arg : Real.Angle) :=
      fun h ↦ sbtw_irrefl_left (h ▸ hsd)
    have hrot4_0 : finRotate 4 0 = 1 ∧ (finRotate 4).symm 0 = 3 := by decide
    rcases lt_or_gt_of_ne hccw_ne with hlt | hgt
    · -- `ccwAngle v1 va < ccwAngle v1 vd` ⇒ `sbtw v1 va vd` ⇒ `polyParity Ed a = true`!
      have hs_ad : sbtw (v1.arg : Real.Angle) (va.arg : Real.Angle) (vd.arg : Real.Angle) :=
        (sbtw_iff_ccwAngle_lt hv1 hva hvd h1a hdir_ne h1d).mpr hlt
      have hs_rot : sbtw ((ν' (Ed (finRotate 4 0)) - ν' (Ed 0)).arg : Real.Angle)
          ((ν' a - ν' (Ed 0)).arg : Real.Angle)
          ((ν' (Ed ((finRotate 4).symm 0)) - ν' (Ed 0)).arg : Real.Angle) := by
        rw [hrot4_0.1, hrot4_0.2]
        simpa only [Ed, ν', v1, va, vd, mul_sub, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] using (sbtw_arg_mul_left hξ hv1 hva hvd).mpr hs_ad
      have ha_nEd : a ∉ Set.range Ed := by
        rintro ⟨j, hj⟩
        fin_cases j <;> simp only [Ed, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact ha_not' ⟨0, hj⟩
        · exact ha_not' ⟨1, hj⟩
        · exact ha_not' ⟨2, hj⟩
        · exact had hj.symm
      have htrue_a : polyParity (ν' ∘ Ed) (ν' a) = true :=
        (polyParity_eq_true_iff_sbtw_of_adj (i := (0 : Fin 4)) hP' hEd_adj hEd_hd ha_nEd ha0
          (hinj_im.ne ha0.ne.symm)).mpr hs_rot
      exact not_two_edges_into_four_cycle hP ht hξ hP' hinj_im hmono hEd_inj hEd_adj
        (i₁ := (0 : Fin 4)) (i₂ := (2 : Fin 4)) (u₁ := a) (u₂ := a)
        (fun h ↦ absurd (Prod.mk.inj h).1 (by decide))
        ⟨ha_nEd, htrue_a, ha0⟩ ⟨ha_nEd, htrue_a, ha2⟩
    · -- `ccwAngle v1 vd < ccwAngle v1 va` ⇒ `sbtw v1 vd va` ⇒ `polyParity Ea d = true`, contra!
      have hs_da : sbtw (v1.arg : Real.Angle) (vd.arg : Real.Angle) (va.arg : Real.Angle) :=
        (sbtw_iff_ccwAngle_lt hv1 hvd hva h1d hdir_ne.symm h1a).mpr hgt
      have hs_rot : sbtw ((ν' (Ea (finRotate 4 0)) - ν' (Ea 0)).arg : Real.Angle)
          ((ν' d - ν' (Ea 0)).arg : Real.Angle)
          ((ν' (Ea ((finRotate 4).symm 0)) - ν' (Ea 0)).arg : Real.Angle) := by
        rw [hrot4_0.1, hrot4_0.2]
        simpa only [Ea, ν', v1, va, vd, mul_sub, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] using (sbtw_arg_mul_left hξ hv1 hvd hva).mpr hs_da
      have hd_nEa : d ∉ Set.range Ea := by
        rintro ⟨j, hj⟩
        fin_cases j <;> simp only [Ea, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact hd_not' ⟨0, hj⟩
        · exact hd_not' ⟨1, hj⟩
        · exact hd_not' ⟨2, hj⟩
        · exact had hj
      have htrue_d : polyParity (ν' ∘ Ea) (ν' d) = true :=
        (polyParity_eq_true_iff_sbtw_of_adj (i := (0 : Fin 4)) hP' hEa_adj hEa_hd hd_nEa hd0
          (hinj_im.ne hd0.ne.symm)).mpr hs_rot
      exact Bool.false_ne_true (hd_out_Ea.symm.trans htrue_d)
  -- Now determine `(k_d, rb)` by finite case analysis on `Fin 6 × Fin 6`!
  have hkd_rb : (k_d = 4 ∧ rb = 3) ∨ (k_d = 2 ∧ rb = 5) := by
    have hkd_n1 : k_d ≠ 1 := fun h ↦ hd_n1 ((hd_dist2 1).mpr (Or.inl h.symm))
    have hkd_n5 : k_d ≠ 5 := fun h ↦ hd_n1 ((hd_dist2 1).mpr (Or.inr (by rw [h]; decide)))
    generalize hkd_eq : k_d = kd at hkd_ne0 hkd_n1 hkd_n5 hrb_nkd hrb_nkd1 hrb_nkd2
    fin_cases kd <;> fin_cases rb
    all_goals first
      | exact (hkd_ne0 rfl).elim | exact (hkd_n1 rfl).elim | exact (hkd_n5 rfl).elim
      | exact (hrb_n0 rfl).elim | exact (hrb_n1 rfl).elim | exact (hrb_n2 rfl).elim
      | exact (hrb_nkd (by decide)).elim | exact (hrb_nkd1 (by decide)).elim
      | exact (hrb_nkd2 (by decide)).elim
      | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  rcases hkd_rb with ⟨hk4, hrb3⟩ | ⟨hk2, hrb5⟩
  · refine ⟨i₀, a, d, Or.inl ⟨rfl, rfl⟩, ha02, fun k ↦ ?_, fun k ↦ ?_⟩
    · change G.Adj (Qr k) b ↔ _; rw [hrb_iff, hrb3]
    · change G.Adj (Qr k) d ↔ _; rw [hd_dist2, hk4]; fin_cases k <;> decide
  · -- Pure cyclic rotation by `+2` with `a ↔ d` swapped!
    refine ⟨finRotate 6 (finRotate 6 i₀), d, a, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · intro k; rw [finRotate6_pow_add2]
      change G.Adj (Qr (finRotate 6 (finRotate 6 k))) d ↔ _
      rw [hd_dist2, hk2]; fin_cases k <;> decide
    · intro k; rw [finRotate6_pow_add2]
      change G.Adj (Qr (finRotate 6 (finRotate 6 k))) b ↔ _
      rw [hrb_iff, hrb5]; fin_cases k <;> decide
    · intro k; rw [finRotate6_pow_add2]
      rw [ha02]; fin_cases k <;> decide

end InnerP3Main

end Papers.arxiv_1908_06504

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

public import Papers.arxiv_1908_06504.OuterSixChords

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin

/-!
# Case 4 (`k = 6`) of Lemma 3: Complete Classification (`E1, E3, E7, E8, E9`)

Combines `outer_six_not_inj_cases`, `outer_six_chord_case`, `outer_six_c4_case`, and the remaining
chordless outer `6`-cycle subcases (`n' = 1, 2` and `G' = P_3`) to prove `lemma_outer_six_cases`.

## Main results

- `outer_six_c4_case`: chordless outer `6`-cycle enclosing a `4`-cycle yields `E9b` and
  `IsE9CrossingSixGon G ν`.
- `lemma_outer_six_cases`: complete classification for `planeUnboundedCellSize G ν = 6`.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Polygonal
open scoped Real

section OuterSixMain

variable {V : Type*}

private theorem rotate_chordless_six {G : SimpleGraph V} {ν : V → ℂ} {ξ : ℂ}
    {c : Fin 6 → V} (hc_inj : Injective c)
    (hc_adj : ∀ i : Fin 6, G.Adj (c i) (c (finRotate 6 i)))
    (hc_ccw : IsCCWSimplePolygon (ν ∘ c))
    (hc_enc : ∀ v : V, v ∉ Set.range c →
      polyParity ((fun w ↦ ξ * ν w) ∘ c) (ξ * ν v) = true)
    (hc_nc : ∀ a b : Fin 6, G.Adj (c a) (c b) →
      b = finRotate 6 a ∨ b = (finRotate 6).symm a) (r : ℕ) :
    let d : Fin 6 → V := c ∘ ⇑(finRotate 6 ^ r)
    Injective d ∧ (∀ i : Fin 6, G.Adj (d i) (d (finRotate 6 i))) ∧
    IsCCWSimplePolygon (ν ∘ d) ∧
    (∀ v : V, v ∉ Set.range d → polyParity ((fun w ↦ ξ * ν w) ∘ d) (ξ * ν v) = true) ∧
    (∀ i j : Fin 6, G.Adj (d i) (d j) → j = finRotate 6 i ∨ j = (finRotate 6).symm i) ∧
    Set.range d = Set.range c := by
  let d : Fin 6 → V := c ∘ ⇑(finRotate 6 ^ r)
  have hrg : Set.range d = Set.range c := by
    ext x; simp only [Set.mem_range, d, Function.comp_apply]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, hk⟩, fun ⟨k, hk⟩ ↦ ⟨(finRotate 6 ^ r).symm k, by
      rw [Equiv.apply_symm_apply]; exact hk⟩⟩
  have hcomm : ∀ x : Fin 6, (finRotate 6 ^ r) (finRotate 6 x) =
      finRotate 6 ((finRotate 6 ^ r) x) := fun x ↦ by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
  refine ⟨hc_inj.comp (finRotate 6 ^ r).injective,
    fun i ↦ by simpa only [d, Function.comp_apply, hcomm i] using hc_adj ((finRotate 6 ^ r) i),
    isCCWSimplePolygon_comp_finRotate_pow (by omega) hc_ccw r,
    fun v hv ↦ by
      rw [show (fun w ↦ ξ * ν w) ∘ d = ((fun w ↦ ξ * ν w) ∘ c) ∘ ⇑(finRotate 6 ^ r) from rfl,
        polyParity_comp_finRotate_pow]
      exact hc_enc v (hrg ▸ hv),
    fun i j hij ↦ by
      rcases hc_nc _ _ hij with h | h
      · left; exact (finRotate 6 ^ r).injective (h.trans (hcomm i).symm)
      · right; apply (finRotate 6 ^ r).injective; apply (finRotate 6).injective
        rw [h, Equiv.apply_symm_apply, ← hcomm, Equiv.apply_symm_apply],
    hrg⟩

/-- **Subcase 5B of Lemma 3 (`k = 6`, `G' ≃g C_4`)**: a chordless outer `6`-cycle enclosing a
`4`-cycle with `5` crossing edges yields `E9b` together with `IsE9CrossingSixGon G ν`. -/
theorem outer_six_c4_case [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP_rot : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {c : Fin 6 → V} (hc_inj : Injective c)
    (hc_adj : ∀ i : Fin 6, G.Adj (c i) (c (finRotate 6 i)))
    (hc_ccw : IsCCWSimplePolygon (ν ∘ c))
    (hc_enc : ∀ v : V, v ∉ Set.range c →
      polyParity ((fun w ↦ ξ * ν w) ∘ c) (ξ * ν v) = true)
    (hc_nc : ∀ a b : Fin 6, G.Adj (c a) (c b) →
      b = finRotate 6 a ∨ b = (finRotate 6).symm a)
    (hn4 : Nat.card {x : V // x ∉ Finset.univ.image c} = 4)
    (hm4 : (G.induce {x : V | x ∉ Finset.univ.image c}).edgeSet.ncard = 4)
    (hEc5 : (Finset.univ.filter fun p : Fin 6 × V ↦
      p.2 ∉ Finset.univ.image c ∧ G.Adj (c p.1) p.2).card = 5) :
    Nonempty (G ≃g exceptionE9bGraph) ∧ IsE9CrossingSixGon G ν := by
  classical
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have hcf : G.CliqueFree 3 := cliqueFree_three_of_pi_div_three_lt_tar hD ht
  let νr : V → ℂ := fun w ↦ ξ * ν w
  let S : Finset V := Finset.univ.image c
  have hmem_S : ∀ x : V, x ∈ S ↔ x ∈ Set.range c := fun x ↦ by simp [S]
  let V' := {x : V // x ∉ S}
  let G' : SimpleGraph V' := G.induce {x : V | x ∉ S}
  let ν' : V' → ℂ := ν ∘ Subtype.val
  have hP'_ind : IsPlaneStraightLineDrawing G' ν' := induce_isPlaneStraightLineDrawing hP _
  have ht'_ind : Real.pi / 3 < totalAngularResolution G' ν' := lt_of_lt_of_le ht (tar_le_induce _)
  let E_cross : Finset (Fin 6 × V) := Finset.univ.filter fun p : Fin 6 × V ↦
    p.2 ∉ S ∧ G.Adj (c p.1) p.2
  have hE_sum_V' : E_cross.card =
      ∑ v : V', (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) v.1).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p hp ↦ ⟨⟨p.2, (Finset.mem_filter.mp hp).2.1⟩, p.1⟩) ?_ ?_ ?_
    · intro p hp; have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩⟩
    · intro a _ b _ h; obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp h
      exact Prod.ext (eq_of_heq h2) (congrArg Subtype.val h1)
    · intro ⟨v, i⟩ hv; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        true_and] at hv
      exact ⟨(i, v.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, hv⟩, rfl⟩
  have hrot1 := rotate_chordless_six hc_inj hc_adj hc_ccw hc_enc hc_nc 1
  -- ⇒ **`E9b`** + `IsE9CrossingSixGon`!
  have hcf' : G'.CliqueFree 3 := cliqueFree_three_of_pi_div_three_lt_tar
    (isPlaneStraightLineDrawing_iff.mp hP'_ind).1 ht'_ind
  obtain ⟨eC4⟩ := isExceptionE2_of_card_four_four hn4 hm4 hcf'
  let u : Fin 4 → V' := fun k ↦ eC4.symm k
  have hu_inj : Injective u := eC4.symm.injective
  have hu_adj : ∀ k : Fin 4, G.Adj (u k).1 (u (finRotate 4 k)).1 := fun k ↦
    (eC4.symm.map_rel_iff).mpr (by fin_cases k <;> decide)
  have hu_nadj : ∀ k : Fin 4, ¬ G.Adj (u k).1 (u (finRotate 4 (finRotate 4 k))).1 := fun k h ↦ by
    have h' : exceptionE2Graph.Adj k (finRotate 4 (finRotate 4 k)) := (eC4.symm.map_rel_iff).mp h
    fin_cases k <;> exact absurd h' (by decide)
  have hu_sum :
      ∑ k : Fin 4, (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) (u k).1).card = 5 := by
    rw [← hEc5, hE_sum_V']
    exact Fintype.sum_equiv eC4.symm.toEquiv
      (fun k : Fin 4 ↦ (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) (u k).1).card)
      (fun v : V' ↦ (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) v.1).card)
      fun _ ↦ rfl
  -- No vertex `u k` can have `≥ 3` neighbors on `c` (the other 3 form a `P_3` with BOTH ends
  -- adjacent to `u k`, killed by `six_star_kill_two_edges`)!
  have hu_le2 : ∀ k : Fin 4,
      (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) (u k).1).card ≤ 2 := by
    intro k; by_contra hgt
    have h3 : 3 ≤ (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) (u k).1).card := by omega
    let k1 := finRotate 4 k
    let k2 := finRotate 4 k1
    let k3 := finRotate 4 k2
    have h13 : k1 ≠ k3 := by fin_cases k <;> decide
    have hne_k : ∀ j : Fin 4, j = k1 ∨ j = k2 ∨ j = k3 → (u j).1 ≠ (u k).1 := fun j hj h ↦ by
      have hjk : j = k := hu_inj (Subtype.ext h)
      rcases hj with rfl | rfl | rfl <;> exact absurd hjk (by fin_cases k <;> decide)
    let hwk : G.Walk (u k1).1 (u k3).1 := .cons (hu_adj k1) (.cons (hu_adj k2) .nil)
    have hwk_av : ∀ z ∈ hwk.support, z ∉ Set.range c ∧ z ≠ (u k).1 := fun z hz ↦ by
      simp only [hwk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨fun hm ↦ (u k1).2 ((hmem_S _).mpr hm), hne_k k1 (Or.inl rfl)⟩
      · exact ⟨fun hm ↦ (u k2).2 ((hmem_S _).mpr hm), hne_k k2 (Or.inr (Or.inl rfl))⟩
      · exact ⟨fun hm ↦ (u k3).2 ((hmem_S _).mpr hm), hne_k k3 (Or.inr (Or.inr rfl))⟩
    have hadj_k3 : G.Adj (u k).1 (u k3).1 := by
      have h := hu_adj k3
      have hr : finRotate 4 k3 = k := by fin_cases k <;> decide
      rw [hr] at h; exact h.symm
    have huk_nc : (u k).1 ∉ Set.range c := fun hm ↦ (u k).2 ((hmem_S _).mpr hm)
    have hne_pair : ((u k).1, (u k1).1) ≠ ((u k).1, (u k3).1) := fun h ↦
      h13 (hu_inj (Subtype.ext (Prod.mk.inj h).2))
    rcases six_cycle_three_neighbors_alt hc_adj hcf h3 with h024 | h135
    · exact six_star_kill_two_edges hP ht hξ hP_rot hinj_im hmono hc_inj hc_adj hc_ccw hc_enc
        hc_nc huk_nc ((h024 0).mpr (Or.inl rfl)) ((h024 2).mpr (Or.inr (Or.inl rfl)))
        ((h024 4).mpr (Or.inr (Or.inr rfl))) hne_pair (Or.inl rfl) (Or.inl rfl)
        ⟨fun hm ↦ (u k1).2 ((hmem_S _).mpr hm), hne_k k1 (Or.inl rfl)⟩
        ⟨fun hm ↦ (u k3).2 ((hmem_S _).mpr hm), hne_k k3 (Or.inr (Or.inr rfl))⟩
        (hu_adj k) hadj_k3 hwk hwk_av
    · obtain ⟨h1i, h1a, h1c, h1e, h1n, h1rg⟩ := hrot1
      exact six_star_kill_two_edges hP ht hξ hP_rot hinj_im hmono h1i h1a h1c h1e h1n
        (h1rg.symm ▸ huk_nc) (show G.Adj (c 1) (u k).1 from (h135 1).mpr (Or.inl rfl))
        (show G.Adj (c 3) (u k).1 from (h135 3).mpr (Or.inr (Or.inl rfl)))
        (show G.Adj (c 5) (u k).1 from (h135 5).mpr (Or.inr (Or.inr rfl)))
        hne_pair (Or.inl rfl) (Or.inl rfl)
        ⟨h1rg.symm ▸ fun hm ↦ (u k1).2 ((hmem_S _).mpr hm), hne_k k1 (Or.inl rfl)⟩
        ⟨h1rg.symm ▸ fun hm ↦ (u k3).2 ((hmem_S _).mpr hm), hne_k k3 (Or.inr (Or.inr rfl))⟩
        (hu_adj k) hadj_k3 hwk (fun z hz ↦ ⟨h1rg.symm ▸ (hwk_av z hz).1, (hwk_av z hz).2⟩)
  -- Pick `k₀ : Fin 4` with `|N_c(u k₀)| = 2`!
  have hex_k0 : ∃ k₀ : Fin 4,
      (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) (u k₀).1).card = 2 := by
    by_contra hno; push Not at hno
    have hle1 : ∀ k : Fin 4, (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) (u k).1).card ≤ 1 :=
      fun k ↦ by have := hu_le2 k; have := hno k; omega
    have hsum_le4 :
        ∑ k : Fin 4, (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) (u k).1).card ≤ 4 :=
      (Finset.sum_le_sum fun k _ ↦ hle1 k).trans (by simp)
    omega
  obtain ⟨k₀, hk0_2⟩ := hex_k0
  let w0 := u k₀
  let w1 := u (finRotate 4 k₀)
  let w2 := u (finRotate 4 (finRotate 4 k₀))
  let w3 := u (finRotate 4 (finRotate 4 (finRotate 4 k₀)))
  have hw_ne : w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 := by
    refine ⟨hu_inj.ne (by fin_cases k₀ <;> decide), hu_inj.ne (by fin_cases k₀ <;> decide),
      hu_inj.ne (by fin_cases k₀ <;> decide), hu_inj.ne (by fin_cases k₀ <;> decide),
      hu_inj.ne (by fin_cases k₀ <;> decide), hu_inj.ne (by fin_cases k₀ <;> decide)⟩
  have hw_adj01 : G.Adj w0.1 w1.1 := hu_adj k₀
  have hw_adj12 : G.Adj w1.1 w2.1 := hu_adj (finRotate 4 k₀)
  have hw_adj23 : G.Adj w2.1 w3.1 := hu_adj (finRotate 4 (finRotate 4 k₀))
  have hw_adj30 : G.Adj w3.1 w0.1 := by
    have h := hu_adj (finRotate 4 (finRotate 4 (finRotate 4 k₀)))
    have hr : finRotate 4 (finRotate 4 (finRotate 4 (finRotate 4 k₀))) = k₀ := by
      fin_cases k₀ <;> decide
    rwa [hr] at h
  have hw_n02 : ¬ G.Adj w0.1 w2.1 := hu_nadj k₀
  have hw_n13 : ¬ G.Adj w1.1 w3.1 := hu_nadj (finRotate 4 k₀)
  have hw_all : ∀ x : V', x = w0 ∨ x = w1 ∨ x = w2 ∨ x = w3 := fun x ↦ by
    have hx : eC4 x = k₀ ∨ eC4 x = finRotate 4 k₀ ∨
        eC4 x = finRotate 4 (finRotate 4 k₀) ∨
        eC4 x = finRotate 4 (finRotate 4 (finRotate 4 k₀)) := by
      generalize eC4 x = j; fin_cases k₀ <;> fin_cases j <;> decide
    rcases hx with h | h | h | h
    · left; exact (eC4.symm_apply_apply x).symm.trans (congrArg u h)
    · right; left; exact (eC4.symm_apply_apply x).symm.trans (congrArg u h)
    · right; right; left; exact (eC4.symm_apply_apply x).symm.trans (congrArg u h)
    · right; right; right; exact (eC4.symm_apply_apply x).symm.trans (congrArg u h)
  have hsum_123 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) w1.1).card +
      (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) w2.1).card +
      (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) w3.1).card = 3 := by
    have huniv : (Finset.univ : Finset V') = {w0, w1, w2, w3} := by
      ext x; simp [hw_all x]
    have hs := hE_sum_V'
    rw [hEc5, huniv, Finset.sum_insert (by simp [hw_ne.1, hw_ne.2.1, hw_ne.2.2.1]),
      Finset.sum_insert (by simp [hw_ne.2.2.2.1, hw_ne.2.2.2.2.1]),
      Finset.sum_pair hw_ne.2.2.2.2.2] at hs
    have hw0_2 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) w0.1).card = 2 := hk0_2
    omega
  -- Rotate `c` so `w0` attaches at `{0, 2}` (kill `{0, 3}` via `not_four_edges_into_five_cycle`:
  -- 5 edges into `P₁` or `P₂`!).
  obtain ⟨i₀, hw0_dist2 | hw0_opp⟩ := six_cycle_two_neighbors_shape hc_adj hcf hk0_2
  swap
  · exfalso
    let d : Fin 6 → V := c ∘ ⇑(finRotate 6 ^ i₀.1)
    obtain ⟨hd_inj, hd_adj, hd_ccw, hd_enc, hd_nc, hd_rg⟩ :=
      rotate_chordless_six hc_inj hc_adj hc_ccw hc_enc hc_nc i₀.1
    have hw0_nd : w0.1 ∉ Set.range d := fun hm ↦ w0.2 ((hmem_S _).mpr (hd_rg ▸ hm))
    have hw1_nd : w1.1 ∉ Set.range d := fun hm ↦ w1.2 ((hmem_S _).mpr (hd_rg ▸ hm))
    have hw2_nd : w2.1 ∉ Set.range d := fun hm ↦ w2.2 ((hmem_S _).mpr (hd_rg ▸ hm))
    have hw3_nd : w3.1 ∉ Set.range d := fun hm ↦ w3.2 ((hmem_S _).mpr (hd_rg ▸ hm))
    obtain ⟨hex1, hex2⟩ := six_split_five_subcycles hP hξ hP_rot hinj_im hmono hd_inj hd_adj
      hd_ccw hd_enc hd_nc hw0_nd ((hw0_opp 0).mpr (Or.inl rfl)) ((hw0_opp 3).mpr (Or.inr rfl))
    let P₁ : Fin 5 → V := ![d 0, d 1, d 2, d 3, w0.1]
    let P₂ : Fin 5 → V := ![d 0, w0.1, d 3, d 4, d 5]
    have hP₁_inj : Injective P₁ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals
        (exfalso; simp only [P₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
         first | exact hw0_nd ⟨_, hab.symm⟩ | exact hw0_nd ⟨_, hab⟩
               | exact absurd (hd_inj hab) (by decide))
    have hP₁_adj : ∀ j : Fin 5, G.Adj (P₁ j) (P₁ (finRotate 5 j)) := fun j ↦ by
      fin_cases j
      · exact hd_adj 0
      · exact hd_adj 1
      · exact hd_adj 2
      · exact (hw0_opp 3).mpr (Or.inr rfl)
      · exact ((hw0_opp 0).mpr (Or.inl rfl)).symm
    have hP₂_inj : Injective P₂ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals
        (exfalso; simp only [P₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
         first | exact hw0_nd ⟨_, hab.symm⟩ | exact hw0_nd ⟨_, hab⟩
               | exact absurd (hd_inj hab) (by decide))
    have hP₂_adj : ∀ j : Fin 5, G.Adj (P₂ j) (P₂ (finRotate 5 j)) := fun j ↦ by
      fin_cases j
      · exact (hw0_opp 0).mpr (Or.inl rfl)
      · exact ((hw0_opp 3).mpr (Or.inr rfl)).symm
      · exact hd_adj 3
      · exact hd_adj 4
      · exact hd_adj 5
    -- Count edges from `{w1, w2, w3}` to `d` (`= 3`), plus `(w0, w1)` and `(w0, w3)` (`= 5`).
    let E123 : Finset (Fin 6 × V) := Finset.univ.filter fun p : Fin 6 × V ↦
      (p.2 = w1.1 ∨ p.2 = w2.1 ∨ p.2 = w3.1) ∧ G.Adj (d p.1) p.2
    have hE123_card : E123.card = 3 := by
      have h1 : E123.card = (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) w1.1).card +
          (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) w2.1).card +
          (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) w3.1).card := by
        have hbij : ∀ x : V, (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) x).card =
            ((Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) x).image (fun k ↦ (k, x))).card :=
          fun x ↦ (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1).symm
        rw [hbij w1.1, hbij w2.1, hbij w3.1]
        have hd12 : Disjoint ((Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) w1.1).image
            (fun k ↦ (k, w1.1))) ((Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) w2.1).image
            (fun k ↦ (k, w2.1))) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
          exact hw_ne.2.2.2.1 (Subtype.ext (Prod.mk.inj h2').2.symm)
        have hd123 : Disjoint (((Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) w1.1).image
            (fun k ↦ (k, w1.1))) ∪ ((Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) w2.1).image
            (fun k ↦ (k, w2.1)))) ((Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) w3.1).image
            (fun k ↦ (k, w3.1))) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
            exact hw_ne.2.2.2.2.1 (Subtype.ext (Prod.mk.inj h2').2.symm)
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
            exact hw_ne.2.2.2.2.2 (Subtype.ext (Prod.mk.inj h2').2.symm)
        rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123]
        have heq_E : E123 =
            (((Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) w1.1).image (fun k ↦ (k, w1.1))) ∪
             ((Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) w2.1).image (fun k ↦ (k, w2.1)))) ∪
            ((Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) w3.1).image (fun k ↦ (k, w3.1))) := by
          ext ⟨k, x⟩
          simp only [E123, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl | rfl | rfl, hadj⟩
            · exact Or.inl (Or.inl ⟨k, hadj, rfl, rfl⟩)
            · exact Or.inl (Or.inr ⟨k, hadj, rfl, rfl⟩)
            · exact Or.inr ⟨k, hadj, rfl, rfl⟩
          · rintro ((⟨k', h, rfl, rfl⟩ | ⟨k', h, rfl, rfl⟩) | ⟨k', h, rfl, rfl⟩)
            · exact ⟨Or.inl rfl, h⟩
            · exact ⟨Or.inr (Or.inl rfl), h⟩
            · exact ⟨Or.inr (Or.inr rfl), h⟩
        rw [heq_E]
      have hrot_eq : ∀ x : V, (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) x).card =
          (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) x).card := fun x ↦
        Finset.card_bij (fun k _ ↦ (finRotate 6 ^ i₀.1) k)
          (fun k hk ↦ by simpa [d] using hk) (fun _ _ _ _ h ↦ (finRotate 6 ^ i₀.1).injective h)
          (fun i hi ↦ ⟨(finRotate 6 ^ i₀.1).symm i, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, d, Function.comp_apply,
              Equiv.apply_symm_apply] at hi ⊢; exact hi, Equiv.apply_symm_apply _ _⟩)
      rw [h1, hrot_eq, hrot_eq, hrot_eq, hsum_123]
    have hkill_P : ∀ (P : Fin 5 → V), Injective P →
        (∀ j : Fin 5, G.Adj (P j) (P (finRotate 5 j))) →
        (∃ j0 : Fin 5, P j0 = w0.1) →
        w1.1 ∉ Set.range P → w2.1 ∉ Set.range P → w3.1 ∉ Set.range P →
        (∀ k : Fin 6, d k ∉ Set.range P → polyParity (νr ∘ P) (νr (d k)) = false) →
        polyParity (νr ∘ P) (νr w1.1) = true → False := by
      intro P hPi hPa ⟨j0, hj0⟩ h1n h2n h3n hPex hpar1
      have hpar2 : polyParity (νr ∘ P) (νr w2.1) = true :=
        (polyParity_eq_of_adj_disjoint hP_rot hinj_im hPa hw_adj12 h1n h2n).symm.trans hpar1
      have hpar3 : polyParity (νr ∘ P) (νr w3.1) = true :=
        (polyParity_eq_of_adj_disjoint hP_rot hinj_im hPa hw_adj23 h2n h3n).symm.trans hpar2
      have hpar_of : ∀ x : V, (x = w1.1 ∨ x = w2.1 ∨ x = w3.1) →
          x ∉ Set.range P ∧ polyParity (νr ∘ P) (νr x) = true := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨h1n, hpar1⟩
        · exact ⟨h2n, hpar2⟩
        · exact ⟨h3n, hpar3⟩
      have hlift : ∀ p ∈ E123, ∃ j : Fin 5, P j = d p.1 := fun p hp ↦ by
        have hp' := (Finset.mem_filter.mp hp).2
        have ⟨hxn, hxpar⟩ := hpar_of p.2 hp'.1
        by_contra hno
        have hdn : d p.1 ∉ Set.range P := fun ⟨j, hj⟩ ↦ hno ⟨j, hj⟩
        exact Bool.false_ne_true ((hPex p.1 hdn).symm.trans
          ((polyParity_eq_of_adj_disjoint hP_rot hinj_im hPa hp'.2 hdn hxn).trans hxpar))
      let S_cr : Finset (Fin 5 × V) := E123.attach.image fun ⟨p, hp⟩ ↦ ((hlift p hp).choose, p.2)
      have hScr_card : S_cr.card = 3 := by
        rw [Finset.card_image_of_injective _ fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦ by
          apply Subtype.ext; refine Prod.ext ?_ (Prod.mk.inj h).2
          have ha' := (hlift a ha).choose_spec; have hb' := (hlift b hb).choose_spec
          exact hd_inj (ha'.symm.trans (by rw [(Prod.mk.inj h).1]; exact hb'))]
        rw [Finset.card_attach, hE123_card]
      have hnot_in : ∀ x : V, (j0, x) ∉ S_cr := fun x hm ↦ by
        obtain ⟨⟨p, hp⟩, _, heq⟩ := Finset.mem_image.mp hm
        have h1 := (hlift p hp).choose_spec
        rw [(Prod.mk.inj heq).1, hj0] at h1
        exact hw0_nd ⟨p.1, h1.symm⟩
      let S_all : Finset (Fin 5 × V) := insert (j0, w1.1) (insert (j0, w3.1) S_cr)
      have hSall4 : 4 ≤ S_all.card := by
        have h1 : (j0, w1.1) ≠ (j0, w3.1) :=
          fun h ↦ hw_ne.2.2.2.2.1 (Subtype.ext (Prod.mk.inj h).2)
        rw [Finset.card_insert_of_notMem (by simp [h1, hnot_in]),
          Finset.card_insert_of_notMem (hnot_in w3.1), hScr_card]; omega
      refine not_four_edges_into_five_cycle hP ht hξ hP_rot hinj_im hmono hPi hPa S_all hSall4 ?_
      intro q hq
      simp only [S_all, Finset.mem_insert] at hq
      rcases hq with rfl | rfl | hq'
      · exact ⟨h1n, hpar1, hj0.symm ▸ hw_adj01⟩
      · exact ⟨h3n, hpar3, hj0.symm ▸ hw_adj30.symm⟩
      · obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hq'
        have hp' := (Finset.mem_filter.mp hp).2
        have ⟨hxn, hxpar⟩ := hpar_of p.2 hp'.1
        exact ⟨hxn, hxpar, (hlift p hp).choose_spec.symm ▸ hp'.2⟩
    have hxor := polyParity_six_split_five_xor (P := νr ∘ d) (w := νr w0.1) (z := νr w1.1)
    have h1e : ![(νr ∘ d) 0, (νr ∘ d) 1, (νr ∘ d) 2, (νr ∘ d) 3, νr w0.1] = νr ∘ P₁ := by
      ext k; fin_cases k <;> rfl
    have h2e : ![(νr ∘ d) 0, νr w0.1, (νr ∘ d) 3, (νr ∘ d) 4, (νr ∘ d) 5] = νr ∘ P₂ := by
      ext k; fin_cases k <;> rfl
    rw [h1e, h2e, hd_enc w1.1 hw1_nd] at hxor
    have horP : polyParity (νr ∘ P₁) (νr w1.1) = true ∨
        polyParity (νr ∘ P₂) (νr w1.1) = true := by
      cases h1 : polyParity (νr ∘ P₁) (νr w1.1) <;>
      cases h2 : polyParity (νr ∘ P₂) (νr w1.1) <;> simp [h1, h2] at hxor ⊢
    rcases horP with h1 | h2
    · refine hkill_P P₁ hP₁_inj hP₁_adj ⟨4, rfl⟩ ?_ ?_ ?_ (fun k hk ↦ hex1 k (by
        fin_cases k
        · exact (hk ⟨0, rfl⟩).elim
        · exact (hk ⟨1, rfl⟩).elim
        · exact (hk ⟨2, rfl⟩).elim
        · exact (hk ⟨3, rfl⟩).elim
        · exact Or.inl rfl
        · exact Or.inr rfl)) h1
      · rintro ⟨j, hj⟩; fin_cases j <;> simp only [P₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact hw1_nd ⟨0, hj⟩
        · exact hw1_nd ⟨1, hj⟩
        · exact hw1_nd ⟨2, hj⟩
        · exact hw1_nd ⟨3, hj⟩
        · exact hw_ne.1 (Subtype.ext hj)
      · rintro ⟨j, hj⟩; fin_cases j <;> simp only [P₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact hw2_nd ⟨0, hj⟩
        · exact hw2_nd ⟨1, hj⟩
        · exact hw2_nd ⟨2, hj⟩
        · exact hw2_nd ⟨3, hj⟩
        · exact hw_ne.2.1 (Subtype.ext hj)
      · rintro ⟨j, hj⟩; fin_cases j <;> simp only [P₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact hw3_nd ⟨0, hj⟩
        · exact hw3_nd ⟨1, hj⟩
        · exact hw3_nd ⟨2, hj⟩
        · exact hw3_nd ⟨3, hj⟩
        · exact hw_ne.2.2.1 (Subtype.ext hj)
    · refine hkill_P P₂ hP₂_inj hP₂_adj ⟨1, rfl⟩ ?_ ?_ ?_ (fun k hk ↦ hex2 k (by
        fin_cases k
        · exact (hk ⟨0, rfl⟩).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hk ⟨2, rfl⟩).elim
        · exact (hk ⟨3, rfl⟩).elim
        · exact (hk ⟨4, rfl⟩).elim)) h2
      · rintro ⟨j, hj⟩; fin_cases j <;> simp only [P₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact hw1_nd ⟨0, hj⟩
        · exact hw_ne.1 (Subtype.ext hj)
        · exact hw1_nd ⟨3, hj⟩
        · exact hw1_nd ⟨4, hj⟩
        · exact hw1_nd ⟨5, hj⟩
      · rintro ⟨j, hj⟩; fin_cases j <;> simp only [P₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact hw2_nd ⟨0, hj⟩
        · exact hw_ne.2.1 (Subtype.ext hj)
        · exact hw2_nd ⟨3, hj⟩
        · exact hw2_nd ⟨4, hj⟩
        · exact hw2_nd ⟨5, hj⟩
      · rintro ⟨j, hj⟩; fin_cases j <;> simp only [P₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact hw3_nd ⟨0, hj⟩
        · exact hw_ne.2.2.1 (Subtype.ext hj)
        · exact hw3_nd ⟨3, hj⟩
        · exact hw3_nd ⟨4, hj⟩
        · exact hw3_nd ⟨5, hj⟩
  -- Now `w0` attaches at `{d 0, d 2}`: delete `d 1` and reduce to inner `P_3`.
  let d : Fin 6 → V := c ∘ ⇑(finRotate 6 ^ i₀.1)
  obtain ⟨hd_inj, hd_adj, hd_ccw, hd_enc, hd_nc, hd_rg⟩ :=
    rotate_chordless_six hc_inj hc_adj hc_ccw hc_enc hc_nc i₀.1
  have hw0_nd : w0.1 ∉ Set.range d := fun hm ↦ w0.2 ((hmem_S _).mpr (hd_rg ▸ hm))
  have hw1_nd : w1.1 ∉ Set.range d := fun hm ↦ w1.2 ((hmem_S _).mpr (hd_rg ▸ hm))
  have hw2_nd : w2.1 ∉ Set.range d := fun hm ↦ w2.2 ((hmem_S _).mpr (hd_rg ▸ hm))
  have hw3_nd : w3.1 ∉ Set.range d := fun hm ↦ w3.2 ((hmem_S _).mpr (hd_rg ▸ hm))
  obtain ⟨_, _, hQ₂_ccw, hQ₂_f1⟩ := six_ear_subcycles hP hξ hP_rot hinj_im hmono hd_inj hd_adj
    hd_ccw hd_enc hd_nc hw0_nd ((hw0_dist2 0).mpr (Or.inl rfl)) ((hw0_dist2 2).mpr (Or.inr rfl))
  let Q₁ : Fin 4 → V := ![d 0, d 1, d 2, w0.1]
  let Q₂ : Fin 6 → V := ![d 0, w0.1, d 2, d 3, d 4, d 5]
  have hQ₁_inj : Injective Q₁ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      (exfalso; simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
       first | exact hw0_nd ⟨_, hab.symm⟩ | exact hw0_nd ⟨_, hab⟩
             | exact absurd (hd_inj hab) (by decide))
  have hQ₁_adj : ∀ j : Fin 4, G.Adj (Q₁ j) (Q₁ (finRotate 4 j)) := fun j ↦ by
    fin_cases j
    · exact hd_adj 0
    · exact hd_adj 1
    · exact (hw0_dist2 2).mpr (Or.inr rfl)
    · exact ((hw0_dist2 0).mpr (Or.inl rfl)).symm
  have hQ₂_inj : Injective Q₂ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      (exfalso; simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
       first | exact hw0_nd ⟨_, hab.symm⟩ | exact hw0_nd ⟨_, hab⟩
             | exact absurd (hd_inj hab) (by decide))
  have hQ₂_adj : ∀ j : Fin 6, G.Adj (Q₂ j) (Q₂ (finRotate 6 j)) := fun j ↦ by
    fin_cases j
    · exact (hw0_dist2 0).mpr (Or.inl rfl)
    · exact ((hw0_dist2 2).mpr (Or.inr rfl)).symm
    · exact hd_adj 2
    · exact hd_adj 3
    · exact hd_adj 4
    · exact hd_adj 5
  have hnot_Q₁ : ∀ x : V', x ≠ w0 → x.1 ∉ Set.range Q₁ := fun x hx ⟨j, hj⟩ ↦ by
    fin_cases j <;> simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · exact x.2 ((hmem_S _).mpr (hd_rg ▸ ⟨0, hj⟩))
    · exact x.2 ((hmem_S _).mpr (hd_rg ▸ ⟨1, hj⟩))
    · exact x.2 ((hmem_S _).mpr (hd_rg ▸ ⟨2, hj⟩))
    · exact hx (Subtype.ext hj.symm)
  have hnot_Q₂ : ∀ x : V', x ≠ w0 → x.1 ∉ Set.range Q₂ := fun x hx ⟨j, hj⟩ ↦ by
    fin_cases j <;> simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · exact x.2 ((hmem_S _).mpr (hd_rg ▸ ⟨0, hj⟩))
    · exact hx (Subtype.ext hj.symm)
    · exact x.2 ((hmem_S _).mpr (hd_rg ▸ ⟨2, hj⟩))
    · exact x.2 ((hmem_S _).mpr (hd_rg ▸ ⟨3, hj⟩))
    · exact x.2 ((hmem_S _).mpr (hd_rg ▸ ⟨4, hj⟩))
    · exact x.2 ((hmem_S _).mpr (hd_rg ▸ ⟨5, hj⟩))
  have hpar_eq12 : polyParity (νr ∘ Q₁) (νr w1.1) = polyParity (νr ∘ Q₁) (νr w2.1) :=
    polyParity_eq_of_adj_disjoint hP_rot hinj_im hQ₁_adj hw_adj12
      (hnot_Q₁ w1 hw_ne.1.symm) (hnot_Q₁ w2 hw_ne.2.1.symm)
  have hpar_eq23 : polyParity (νr ∘ Q₁) (νr w2.1) = polyParity (νr ∘ Q₁) (νr w3.1) :=
    polyParity_eq_of_adj_disjoint hP_rot hinj_im hQ₁_adj hw_adj23
      (hnot_Q₁ w2 hw_ne.2.1.symm) (hnot_Q₁ w3 hw_ne.2.2.1.symm)
  have hf_w1_Q₁ : polyParity (νr ∘ Q₁) (νr w1.1) = false := by
    by_contra hne_f
    have ht1 : polyParity (νr ∘ Q₁) (νr w1.1) = true := by
      cases h : polyParity (νr ∘ Q₁) (νr w1.1) <;> simp [h] at hne_f ⊢
    have ht3 : polyParity (νr ∘ Q₁) (νr w3.1) = true := (hpar_eq12.trans hpar_eq23).symm.trans ht1
    exact not_two_edges_into_four_cycle hP ht hξ hP_rot hinj_im hmono hQ₁_inj hQ₁_adj
      (i₁ := (3 : Fin 4)) (i₂ := (3 : Fin 4)) (u₁ := w1.1) (u₂ := w3.1)
      (fun h ↦ hw_ne.2.2.2.2.1 (Subtype.ext (Prod.mk.inj h).2))
      ⟨hnot_Q₁ w1 hw_ne.1.symm, ht1, hw_adj01⟩ ⟨hnot_Q₁ w3 hw_ne.2.2.1.symm, ht3, hw_adj30.symm⟩
  have htrue_Q₂ : ∀ x : V', x ≠ w0 → polyParity (νr ∘ Q₁) (νr x.1) = false →
      polyParity (νr ∘ Q₂) (νr x.1) = true := fun x _ hf ↦ by
    have hxor := polyParity_six_ear_xor (P := νr ∘ d) (w := νr w0.1) (z := νr x.1)
    have h1e : ![(νr ∘ d) 0, (νr ∘ d) 1, (νr ∘ d) 2, νr w0.1] = νr ∘ Q₁ := by
      ext k; fin_cases k <;> rfl
    have h2e : ![(νr ∘ d) 0, νr w0.1, (νr ∘ d) 2, (νr ∘ d) 3, (νr ∘ d) 4, (νr ∘ d) 5] =
        νr ∘ Q₂ := by ext k; fin_cases k <;> rfl
    rw [h1e, h2e, hd_enc x.1 (fun hm ↦ x.2 ((hmem_S _).mpr (hd_rg ▸ hm))), hf,
      Bool.false_xor] at hxor
    exact hxor.symm
  have ht_w1 : polyParity (νr ∘ Q₂) (νr w1.1) = true := htrue_Q₂ w1 hw_ne.1.symm hf_w1_Q₁
  have ht_w2 : polyParity (νr ∘ Q₂) (νr w2.1) = true :=
    htrue_Q₂ w2 hw_ne.2.1.symm (hpar_eq12.symm.trans hf_w1_Q₁)
  have ht_w3 : polyParity (νr ∘ Q₂) (νr w3.1) = true :=
    htrue_Q₂ w3 hw_ne.2.2.1.symm ((hpar_eq12.trans hpar_eq23).symm.trans hf_w1_Q₁)
  -- None of `w1, w2, w3` is adjacent to `d 1`!
  have hd1_nQ₂ : d 1 ∉ Set.range Q₂ := by
    rintro ⟨j, hj⟩; fin_cases j <;> simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · exact absurd (hd_inj hj) (by decide)
    · exact hw0_nd ⟨1, hj.symm⟩
    · exact absurd (hd_inj hj) (by decide)
    · exact absurd (hd_inj hj) (by decide)
    · exact absurd (hd_inj hj) (by decide)
    · exact absurd (hd_inj hj) (by decide)
  have hno_d1 : ∀ x : V', x ≠ w0 → polyParity (νr ∘ Q₂) (νr x.1) = true → ¬ G.Adj (d 1) x.1 :=
    fun x hx htx hadj ↦ Bool.false_ne_true (hQ₂_f1.symm.trans
      ((polyParity_eq_of_adj_disjoint hP_rot hinj_im hQ₂_adj hadj hd1_nQ₂
        (hnot_Q₂ x hx)).trans htx))
  have hw1_nd1 : ¬ G.Adj (d 1) w1.1 := hno_d1 w1 hw_ne.1.symm ht_w1
  have hw2_nd1 : ¬ G.Adj (d 1) w2.1 := hno_d1 w2 hw_ne.2.1.symm ht_w2
  have hw3_nd1 : ¬ G.Adj (d 1) w3.1 := hno_d1 w3 hw_ne.2.2.1.symm ht_w3
  -- Delete `d 1` → `G₂ = G.induce {x | x ≠ d 1}` and apply `inner_p3_inside_chordless_six_cycle`!
  let V₂ := {x : V // x ≠ d 1}
  let G₂ : SimpleGraph V₂ := G.induce {x : V | x ≠ d 1}
  let ν₂ : V₂ → ℂ := ν ∘ Subtype.val
  let Q₂' : Fin 6 → V₂ := fun j ↦ ⟨Q₂ j, fun h ↦ hd1_nQ₂ ⟨j, h⟩⟩
  have hQ₂'_inj : Injective Q₂' := fun a b h ↦ hQ₂_inj (congrArg Subtype.val h)
  have hQ₂'_nc : ∀ p q : Fin 6, G₂.Adj (Q₂' p) (Q₂' q) →
      q = finRotate 6 p ∨ q = (finRotate 6).symm p := by
    intro p q hpq
    change G.Adj (Q₂ p) (Q₂ q) at hpq
    fin_cases p <;> fin_cases q
    all_goals simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpq
    all_goals first
      | exact (hpq.ne rfl).elim
      | exact Or.inl (by decide) | exact Or.inr (by decide)
      | exact (absurd ((hw0_dist2 _).mp hpq) (by decide))
      | exact (absurd ((hw0_dist2 _).mp hpq.symm) (by decide))
      | (rcases hd_nc _ _ hpq with h | h <;> exact absurd h (by decide))
  let a₂ : V₂ := ⟨w1.1, fun h ↦ hw1_nd ⟨1, h.symm⟩⟩
  let b₂ : V₂ := ⟨w2.1, fun h ↦ hw2_nd ⟨1, h.symm⟩⟩
  let d₂ : V₂ := ⟨w3.1, fun h ↦ hw3_nd ⟨1, h.symm⟩⟩
  have hQ₂'_enc : ∀ x : V₂, x ∉ Set.range Q₂' →
      polyParity ((fun z ↦ ξ * ν₂ z) ∘ Q₂') (ξ * ν₂ x) = true := by
    intro x hx
    have hx_notS : x.1 ∉ S := fun hm ↦ by
      obtain ⟨k, hk⟩ := hd_rg.symm ▸ (hmem_S x.1).mp hm
      fin_cases k
      · exact hx ⟨0, Subtype.ext hk⟩
      · exact x.2 hk.symm
      · exact hx ⟨2, Subtype.ext hk⟩
      · exact hx ⟨3, Subtype.ext hk⟩
      · exact hx ⟨4, Subtype.ext hk⟩
      · exact hx ⟨5, Subtype.ext hk⟩
    rcases hw_all ⟨x.1, hx_notS⟩ with h | h | h | h
    · exact (hx ⟨1, Subtype.ext (congrArg Subtype.val h).symm⟩).elim
    · exact show polyParity (νr ∘ Q₂) (νr x.1) = true from (congrArg Subtype.val h).symm ▸ ht_w1
    · exact show polyParity (νr ∘ Q₂) (νr x.1) = true from (congrArg Subtype.val h).symm ▸ ht_w2
    · exact show polyParity (νr ∘ Q₂) (νr x.1) = true from (congrArg Subtype.val h).symm ▸ ht_w3
  have hE5_Q₂ : (Finset.univ.filter fun j : Fin 6 ↦ G₂.Adj (Q₂' j) a₂).card +
      (Finset.univ.filter fun j : Fin 6 ↦ G₂.Adj (Q₂' j) b₂).card +
      (Finset.univ.filter fun j : Fin 6 ↦ G₂.Adj (Q₂' j) d₂).card = 5 := by
    -- For each `x ∈ {w1, w2, w3}`, `|N_Q₂(x)| = |N_d(x)| + (if G.Adj w0 x then 1 else 0)` since
    -- `¬ G.Adj (d 1) x`!
    have hcnt : ∀ (x : V') (hx : x.1 ≠ d 1) (hn1 : ¬ G.Adj (d 1) x.1),
        (Finset.univ.filter fun j : Fin 6 ↦ G₂.Adj (Q₂' j) ⟨x.1, hx⟩).card =
          (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) x.1).card +
            if G.Adj w0.1 x.1 then 1 else 0 := by
      intro x hx hn1
      have hsum_f : ∀ P : Fin 6 → Prop, [DecidablePred P] →
          (Finset.univ.filter P).card =
            (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) +
            (if P 3 then 1 else 0) + (if P 4 then 1 else 0) + (if P 5 then 1 else 0) := by
        intro P _; rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_six]
      rw [hsum_f, hsum_f]
      simp only [G₂, Q₂', Q₂, SimpleGraph.induce_adj, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hn1, ↓reduceIte]
      omega
    have hrot_eq : ∀ x : V, (Finset.univ.filter fun k : Fin 6 ↦ G.Adj (d k) x).card =
        (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) x).card := fun x ↦
      Finset.card_bij (fun k _ ↦ (finRotate 6 ^ i₀.1) k)
        (fun k hk ↦ by simpa [d] using hk) (fun _ _ _ _ h ↦ (finRotate 6 ^ i₀.1).injective h)
        (fun i hi ↦ ⟨(finRotate 6 ^ i₀.1).symm i, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, d, Function.comp_apply,
            Equiv.apply_symm_apply] at hi ⊢; exact hi, Equiv.apply_symm_apply _ _⟩)
    rw [hcnt w1 _ hw1_nd1, hcnt w2 _ hw2_nd1, hcnt w3 _ hw3_nd1, hrot_eq, hrot_eq, hrot_eq]
    simp only [hw_adj01, hw_n02, hw_adj30.symm, ↓reduceIte]
    omega
  have hQ₂'_adj : ∀ j : Fin 6, G₂.Adj (Q₂' j) (Q₂' (finRotate 6 j)) := fun j ↦ hQ₂_adj j
  obtain ⟨j₀, a', d', had_swap, ha'02, hb'3, hd'40⟩ := inner_p3_inside_chordless_six_cycle
    (induce_isPlaneStraightLineDrawing hP _) (lt_of_lt_of_le ht (tar_le_induce _))
    hξ (induce_isPlaneStraightLineDrawing hP_rot _)
    (hinj_im.comp Subtype.val_injective) (fun x y h ↦ hmono x.1 y.1 h)
    hQ₂'_inj hQ₂'_adj hQ₂_ccw hQ₂'_enc hQ₂'_nc
    (fun h ↦ hw_ne.2.2.2.1 (Subtype.ext (congrArg (Subtype.val : V₂ → V) h)))
    (fun h ↦ hw_ne.2.2.2.2.1 (Subtype.ext (congrArg (Subtype.val : V₂ → V) h)))
    (fun h ↦ hw_ne.2.2.2.2.2 (Subtype.ext (congrArg (Subtype.val : V₂ → V) h)))
    (fun ⟨j, hj⟩ ↦ hnot_Q₂ w1 hw_ne.1.symm ⟨j, congrArg Subtype.val hj⟩)
    (fun ⟨j, hj⟩ ↦ hnot_Q₂ w2 hw_ne.2.1.symm ⟨j, congrArg Subtype.val hj⟩)
    (fun ⟨j, hj⟩ ↦ hnot_Q₂ w3 hw_ne.2.2.1.symm ⟨j, congrArg Subtype.val hj⟩)
    (show G₂.Adj a₂ b₂ from hw_adj12) (show G₂.Adj b₂ d₂ from hw_adj23)
    (show ¬ G₂.Adj a₂ d₂ from hw_n13) hE5_Q₂
  -- `Q₂' 1 = w0` is adjacent to BOTH `a'` and `d'`, forcing `j₀ = 1`!
  have hj0_eq1 : j₀ = 1 := by
    have hw0_a' : G₂.Adj (Q₂' 1) a' := by
      rcases had_swap with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hw_adj01
      · exact hw_adj30.symm
    have hw0_d' : G₂.Adj (Q₂' 1) d' := by
      rcases had_swap with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hw_adj30.symm
      · exact hw_adj01
    let r : Fin 6 := (finRotate 6 ^ j₀.1).symm 1
    have hr_eq : (finRotate 6 ^ j₀.1) r = 1 := Equiv.apply_symm_apply _ _
    have hr_a : r = 0 ∨ r = 2 := (ha'02 r).mp (by rw [hr_eq]; exact hw0_a')
    have hr_d : r = 4 ∨ r = 0 := (hd'40 r).mp (by rw [hr_eq]; exact hw0_d')
    have hr0 : r = 0 := by
      rcases hr_a with h | h <;> rcases hr_d with h' | h'
      · exact h
      · exact h
      · exact absurd (h.symm.trans h') (by decide)
      · exact h'
    rw [hr0] at hr_eq
    fin_cases j₀ <;> first | rfl | exact absurd hr_eq (by decide)
  subst hj0_eq1
  -- Read off all adjacencies on `d` and build BOTH `iso_exceptionE9b` AND `IsE9CrossingSixGon`!
  have ha'_d : ∀ k : Fin 6, G.Adj (d k) a'.1 ↔ k = 3 := fun k ↦ by
    fin_cases k
    · exact ⟨fun h ↦ absurd ((ha'02 5).mp h) (by decide), fun h ↦ absurd h (by decide)⟩
    · constructor
      · intro h; rcases had_swap with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (hw1_nd1 h).elim
        · exact (hw3_nd1 h).elim
      · intro h; exact absurd h (by decide)
    · exact ⟨fun h ↦ absurd ((ha'02 1).mp h) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ (ha'02 2).mpr (Or.inr rfl)⟩
    · exact ⟨fun h ↦ absurd ((ha'02 3).mp h) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((ha'02 4).mp h) (by decide), fun h ↦ absurd h (by decide)⟩
  have hb_d : ∀ k : Fin 6, G.Adj (d k) w2.1 ↔ k = 4 := fun k ↦ by
    fin_cases k
    · exact ⟨fun h ↦ absurd ((hb'3 5).mp h) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (hw2_nd1 h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hb'3 1).mp h) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hb'3 2).mp h) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ (hb'3 3).mpr rfl⟩
    · exact ⟨fun h ↦ absurd ((hb'3 4).mp h) (by decide), fun h ↦ absurd h (by decide)⟩
  have hd'_d : ∀ k : Fin 6, G.Adj (d k) d'.1 ↔ k = 5 := fun k ↦ by
    fin_cases k
    · exact ⟨fun h ↦ absurd ((hd'40 5).mp h) (by decide), fun h ↦ absurd h (by decide)⟩
    · constructor
      · intro h; rcases had_swap with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact (hw3_nd1 h).elim
        · exact (hw1_nd1 h).elim
      · intro h; exact absurd h (by decide)
    · exact ⟨fun h ↦ absurd ((hd'40 1).mp h) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hd'40 2).mp h) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd ((hd'40 3).mp h) (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ (hd'40 4).mpr (Or.inl rfl)⟩
  have hsw : a'.1 ∉ Set.range d ∧ d'.1 ∉ Set.range d ∧ w0.1 ≠ a'.1 ∧ w0.1 ≠ d'.1 ∧
      a'.1 ≠ w2.1 ∧ a'.1 ≠ d'.1 ∧ w2.1 ≠ d'.1 ∧
      G.Adj w0.1 a'.1 ∧ G.Adj a'.1 w2.1 ∧ G.Adj w2.1 d'.1 ∧ G.Adj d'.1 w0.1 ∧
      ¬ G.Adj a'.1 d'.1 ∧
      (∀ x : V, (∃ k : Fin 6, d k = x) ∨ x = w0.1 ∨ x = a'.1 ∨ x = w2.1 ∨ x = d'.1) := by
    rcases had_swap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hw1_nd, hw3_nd, fun h ↦ hw_ne.1 (Subtype.ext h), fun h ↦ hw_ne.2.2.1 (Subtype.ext h),
        fun h ↦ hw_ne.2.2.2.1 (Subtype.ext h), fun h ↦ hw_ne.2.2.2.2.1 (Subtype.ext h),
        fun h ↦ hw_ne.2.2.2.2.2 (Subtype.ext h), hw_adj01, hw_adj12, hw_adj23, hw_adj30, hw_n13,
        fun x ↦ if hx : x ∈ S then Or.inl (show x ∈ Set.range d from hd_rg.symm ▸ (hmem_S x).mp hx)
          else Or.inr ((hw_all ⟨x, hx⟩).elim (Or.inl ∘ congrArg Subtype.val)
            (fun h ↦ h.elim (Or.inr ∘ Or.inl ∘ congrArg Subtype.val)
              (fun h ↦ h.elim (Or.inr ∘ Or.inr ∘ Or.inl ∘ congrArg Subtype.val)
                (Or.inr ∘ Or.inr ∘ Or.inr ∘ congrArg Subtype.val))))⟩
    · exact ⟨hw3_nd, hw1_nd, fun h ↦ hw_ne.2.2.1 (Subtype.ext h), fun h ↦ hw_ne.1 (Subtype.ext h),
        fun h ↦ hw_ne.2.2.2.2.2 (Subtype.ext h.symm),
        fun h ↦ hw_ne.2.2.2.2.1 (Subtype.ext h.symm),
        fun h ↦ hw_ne.2.2.2.1 (Subtype.ext h.symm), hw_adj30.symm, hw_adj23.symm, hw_adj12.symm,
        hw_adj01.symm, fun h ↦ hw_n13 h.symm,
        fun x ↦ if hx : x ∈ S then Or.inl (show x ∈ Set.range d from hd_rg.symm ▸ (hmem_S x).mp hx)
          else Or.inr ((hw_all ⟨x, hx⟩).elim (Or.inl ∘ congrArg Subtype.val)
            (fun h ↦ h.elim (Or.inr ∘ Or.inr ∘ Or.inr ∘ congrArg Subtype.val)
              (fun h ↦ h.elim (Or.inr ∘ Or.inr ∘ Or.inl ∘ congrArg Subtype.val)
                (Or.inr ∘ Or.inl ∘ congrArg Subtype.val))))⟩
  obtain ⟨ha'nd, hd'nd, hw0a', hw0d', ha'w2, ha'd', hw2d',
    hG_w0a', hG_a'w2, hG_w2d', hG_d'w0, hG_na'd', hcov_e9b⟩ := hsw
  refine ⟨iso_exceptionE9b hd_inj
    (fun k h ↦ hw0_nd ⟨k, h.symm⟩) (fun k h ↦ ha'nd ⟨k, h.symm⟩)
    (fun k h ↦ hw2_nd ⟨k, h.symm⟩) (fun k h ↦ hd'nd ⟨k, h.symm⟩)
    hw0a' (fun h ↦ hw_ne.2.1 (Subtype.ext h)) hw0d' ha'w2 ha'd' hw2d'
    hcov_e9b hd_adj hd_nc hw0_dist2 ha'_d hb_d hd'_d
    hG_w0a' hG_a'w2 hG_w2d' hG_d'w0 hw_n02 hG_na'd', ?_⟩
  -- Build `IsE9CrossingSixGon G ν` using `P = Q₂ ∘ ⇑(finRotate 6 ^ 1)`.
  let P : Fin 6 → V := Q₂ ∘ ⇑(finRotate 6 ^ 1)
  have hP_inj : Injective P := hQ₂_inj.comp (finRotate 6 ^ 1).injective
  have hP_adj : ∀ k : Fin 6, G.Adj (P k) (P (finRotate 6 k)) := fun k ↦ by
    have hcm : (finRotate 6 ^ 1) (finRotate 6 k) = finRotate 6 ((finRotate 6 ^ 1) k) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
    simpa only [P, Function.comp_apply, hcm] using hQ₂_adj ((finRotate 6 ^ 1) k)
  have hP_ccw : IsCCWSimplePolygon (ν ∘ P) :=
    isCCWSimplePolygon_comp_finRotate_pow (by omega) hQ₂_ccw 1
  have hP_hd := isHeightDistinctCCW_of_ccw_mul_left hξ hP_ccw hinj_im hmono
  have hP_sbtw : ∀ (k : Fin 6) (w : V), w ∉ Set.range Q₂ → G.Adj (P k) w →
      polyParity (νr ∘ Q₂) (νr w) = true →
      sbtw ((ν (P (finRotate 6 k)) - ν (P k)).arg : Real.Angle)
        ((ν w - ν (P k)).arg : Real.Angle)
        ((ν (P ((finRotate 6).symm k)) - ν (P k)).arg : Real.Angle) := by
    intro k w hwn hadj hpar
    have hwn' : w ∉ Set.range P := fun ⟨j, hj⟩ ↦ hwn ⟨_, hj⟩
    have hpar' : polyParity (νr ∘ P) (νr w) = true := by
      rw [show νr ∘ P = (νr ∘ Q₂) ∘ ⇑(finRotate 6 ^ 1) from rfl, polyParity_comp_finRotate_pow]
      exact hpar
    have hs' := (polyParity_eq_true_iff_sbtw_of_adj hP_rot hP_adj hP_hd hwn' hadj
      (hinj_im.ne hadj.ne.symm)).mp hpar'
    exact (sbtw_arg_mul_left hξ (hP_ccw.1.edge_vec_ne_zero k)
      (sub_ne_zero.mpr (hD.1.ne hadj.ne.symm)) (hP_ccw.1.prev_vec_ne_zero k)).mp
      (by simpa only [νr, Function.comp_apply, mul_sub] using hs')
  have ha'_nQ₂ : a'.1 ∉ Set.range Q₂ := by
    rcases had_swap with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hnot_Q₂ w1 hw_ne.1.symm
    · exact hnot_Q₂ w3 hw_ne.2.2.1.symm
  have hd'_nQ₂ : d'.1 ∉ Set.range Q₂ := by
    rcases had_swap with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hnot_Q₂ w3 hw_ne.2.2.1.symm
    · exact hnot_Q₂ w1 hw_ne.1.symm
  have ht_a' : polyParity (νr ∘ Q₂) (νr a'.1) = true := by
    rcases had_swap with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ht_w1
    · exact ht_w3
  have ht_d' : polyParity (νr ∘ Q₂) (νr d'.1) = true := by
    rcases had_swap with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ht_w3
    · exact ht_w1
  refine ⟨P, a'.1, d'.1, a'.1, w2.1, d'.1, hP_inj, hP_adj, hP_ccw, ?_, ha'd',
    fun h ↦ ha'nd ⟨2, h.symm⟩, fun h ↦ ha'nd ⟨0, h.symm⟩,
    fun h ↦ hd'nd ⟨2, h.symm⟩, fun h ↦ hd'nd ⟨0, h.symm⟩,
    hP_sbtw 0 a'.1 ha'_nQ₂ hG_w0a' ht_a',
    hP_sbtw 0 d'.1 hd'_nQ₂ hG_d'w0.symm ht_d',
    (ha'_d 3).mpr rfl, fun h ↦ ha'nd ⟨4, h.symm⟩, fun h ↦ ha'nd ⟨2, h.symm⟩,
    hP_sbtw 2 a'.1 ha'_nQ₂ ((ha'_d 3).mpr rfl) ht_a',
    (hb_d 4).mpr rfl, fun h ↦ hw2_nd ⟨5, h.symm⟩, fun h ↦ hw2_nd ⟨3, h.symm⟩,
    hP_sbtw 3 w2.1 (hnot_Q₂ w2 hw_ne.2.1.symm) ((hb_d 4).mpr rfl) ht_w2,
    (hd'_d 5).mpr rfl, fun h ↦ hd'nd ⟨0, h.symm⟩, fun h ↦ hd'nd ⟨4, h.symm⟩,
    hP_sbtw 4 d'.1 hd'_nQ₂ ((hd'_d 5).mpr rfl) ht_d'⟩
  intro x
  constructor
  · intro hx
    rcases hcov_e9b x with ⟨k, rfl⟩ | rfl | rfl | rfl | rfl
    · rcases (hw0_dist2 k).mp hx.symm with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · exact (G.loopless.irrefl _ hx).elim
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact (hw_n02 hx).elim
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ((hw0_dist2 2).mpr (Or.inr rfl)).symm
    · exact ((hw0_dist2 0).mpr (Or.inl rfl)).symm
    · exact hG_w0a'
    · exact hG_d'w0.symm

/-- **Case 4 of Lemma 3 (`k = 6`)**: every connected plane drawing with `TAR > 60°` and outer face
size `6` satisfies `m + 6 ≤ 2n`, or is `E1`, `E3`, `E7`, `E8a`, `E8b`, or `E9a`/`E9b` together with
an `IsE9CrossingSixGon` witness. -/
theorem lemma_outer_six_cases [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected) (he : G.edgeSet.Nonempty)
    (ht : Real.pi / 3 < totalAngularResolution G ν)
    (hk6 : planeUnboundedCellSize G ν = 6) :
    G.edgeSet.ncard + 6 ≤ 2 * Nat.card V ∨
    IsExceptionE1 G ∨
    Nonempty (G ≃g exceptionE3Graph) ∨
    Nonempty (G ≃g exceptionE7Graph) ∨
    Nonempty (G ≃g exceptionE8aGraph) ∨
    Nonempty (G ≃g exceptionE8bGraph) ∨
    ((Nonempty (G ≃g exceptionE9aGraph) ∨ Nonempty (G ≃g exceptionE9bGraph)) ∧
      IsE9CrossingSixGon G ν) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hbound : G.edgeSet.ncard + 6 ≤ 2 * Nat.card V
  · exact Or.inl hbound
  have hm_eq : G.edgeSet.ncard + 5 = 2 * Nat.card V := by
    have hmain := lemma_main_plane hP hconn ht
    rw [hk6] at hmain; omega
  by_cases hinj_raw : Injective (fun i : Fin (planeUnboundedCellSize G ν) ↦
      outerFaceVert hP hconn he i.1)
  swap
  · rcases outer_six_not_inj_cases hP hconn he ht hk6 hm_eq hinj_raw with h1 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h3))
  -- Simple outer `6`-cycle `c : Fin 6 → V`!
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
  -- Every bounded face has `faceSize = 4`, hence every interior vertex has `G.degree ≥ 2`!
  have hfour : ∀ f : (planeRotation hP).Face, f ≠ planeOuterFace hP hconn he →
      faceSize (planeRotation hP) f = 4 := by
    intro f hf
    let _ : Fintype (planeRotation hP).Face := Fintype.ofFinite _
    let _ : DecidableEq (planeRotation hP).Face := Classical.decEq _
    have hid : 2 * G.edgeSet.ncard + planeUnboundedCellSize G ν + 4 +
        ∑ g ∈ Finset.univ.erase (planeOuterFace hP hconn he),
          (faceSize (planeRotation hP) g - 4) = 4 * Nat.card V :=
      plane_face_excess_identity hP hconn he ht
    have hsum0 : ∑ g ∈ Finset.univ.erase (planeOuterFace hP hconn he),
        (faceSize (planeRotation hP) g - 4) = 0 := by rw [hk6] at hid; omega
    have hterm0 : faceSize (planeRotation hP) f - 4 = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum0) f (Finset.mem_erase.mpr ⟨hf, Finset.mem_univ _⟩)
    have hge4 := four_le_faceSize_of_ne hP hconn ht hf
    omega
  let c : Fin 6 → V := fun i ↦ outerFaceVert hP hconn he i.1
  let eq6 : Fin 6 ≃ Fin (planeUnboundedCellSize G ν) := finCongr hk6.symm
  have hc_inj : Injective c := fun a b hab ↦ by
    have := hinj_raw (show outerFaceVert hP hconn he (eq6 a).1 =
      outerFaceVert hP hconn he (eq6 b).1 from hab)
    exact eq6.injective this
  obtain ⟨hc_adj_raw, hc_ccw_raw, hc_int_raw⟩ :=
    outerFace_simple_isCCW_and_interior hP hconn he (by omega) hinj_raw
  have hc_adj : ∀ i : Fin 6, G.Adj (c i) (c (finRotate 6 i)) := fun i ↦ by
    have h := hc_adj_raw (eq6 i)
    have hrot : (finRotate (planeUnboundedCellSize G ν) (eq6 i)).1 = (finRotate 6 i).1 := by
      rw [val_finRotate (by omega), val_finRotate (by omega)]; simp only [eq6, finCongr,
        Equiv.coe_fn_mk, Fin.val_cast, hk6]
    dsimp only [c]; rw [← hrot]; exact h
  have hc_ccw : IsCCWSimplePolygon (ν ∘ c) := by
    refine ⟨cycle_isSimplePolygon hP (by omega) hc_inj hc_adj, fun i hi ↦ ?_⟩
    have hmin := hc_ccw_raw.2 (eq6 i) fun j ↦ by
      have := hi (eq6.symm j)
      simpa only [Function.comp_apply, c, eq6, finCongr, Equiv.coe_fn_mk, Fin.val_cast,
        Equiv.coe_fn_symm_mk] using this
    have hrot1 : (finRotate (planeUnboundedCellSize G ν) (eq6 i)).1 = (finRotate 6 i).1 := by
      rw [val_finRotate (by omega), val_finRotate (by omega)]; simp only [eq6, finCongr,
        Equiv.coe_fn_mk, Fin.val_cast, hk6]
    have hrot2 : ((finRotate (planeUnboundedCellSize G ν)).symm (eq6 i)).1 =
        ((finRotate 6).symm i).1 := by
      have h1 : (finRotate (planeUnboundedCellSize G ν)).symm (eq6 i) =
          eq6 ((finRotate 6).symm i) := by
        apply (finRotate _).injective; rw [Equiv.apply_symm_apply]
        ext; rw [val_finRotate (by omega)]; simp only [eq6, finCongr, Equiv.coe_fn_mk, Fin.val_cast]
        have h2 := val_finRotate (p := 6) (by omega) ((finRotate 6).symm i)
        rw [Equiv.apply_symm_apply] at h2
        rw [hk6, ← h2]
      rw [h1]; rfl
    dsimp only [Function.comp_apply, c]; rw [← hrot1, ← hrot2]; exact hmin
  have hc_int : ∀ (i : Fin 6) (u : V), G.Adj (c i) u →
      u ≠ c (finRotate 6 i) → u ≠ c ((finRotate 6).symm i) →
      sbtw ((ν (c (finRotate 6 i)) - ν (c i)).arg : Real.Angle)
        ((ν u - ν (c i)).arg : Real.Angle)
        ((ν (c ((finRotate 6).symm i)) - ν (c i)).arg : Real.Angle) := by
    intro i u hadj h1 h2
    have hrot1 : (finRotate (planeUnboundedCellSize G ν) (eq6 i)).1 = (finRotate 6 i).1 := by
      rw [val_finRotate (by omega), val_finRotate (by omega)]; simp only [eq6, finCongr,
        Equiv.coe_fn_mk, Fin.val_cast, hk6]
    have hrot2 : ((finRotate (planeUnboundedCellSize G ν)).symm (eq6 i)).1 =
        ((finRotate 6).symm i).1 := by
      have h' : (finRotate (planeUnboundedCellSize G ν)).symm (eq6 i) =
          eq6 ((finRotate 6).symm i) := by
        apply (finRotate _).injective; rw [Equiv.apply_symm_apply]
        ext; rw [val_finRotate (by omega)]; simp only [eq6, finCongr, Equiv.coe_fn_mk, Fin.val_cast]
        have h'' := val_finRotate (p := 6) (by omega) ((finRotate 6).symm i)
        rw [Equiv.apply_symm_apply] at h''; rw [hk6, ← h'']
      rw [h']; rfl
    dsimp only [c]; rw [← hrot1, ← hrot2]
    exact hc_int_raw (eq6 i) u hadj
      (by dsimp only [c] at h1; rwa [← hrot1] at h1)
      (by dsimp only [c] at h2; rwa [← hrot2] at h2)
  obtain ⟨ξ, hξ, hP_rot, _, hinj_im, hmono⟩ := exists_global_height_rotation hP
  let νr : V → ℂ := fun w ↦ ξ * ν w
  have hc_enc : ∀ v : V, v ∉ Set.range c → polyParity (νr ∘ c) (νr v) = true := by
    intro v hv
    have hv_raw : v ∉ Set.range (fun i : Fin (planeUnboundedCellSize G ν) ↦
        outerFaceVert hP hconn he i.1) := by
      rintro ⟨i, hi⟩; exact hv ⟨eq6.symm i, by simpa [c, eq6] using hi⟩
    have htrue := outer_interior_polyParity_true hP hconn he (by omega) hinj_raw hξ hP_rot
      hinj_im hmono hv_raw
    have heq : polyParity (νr ∘ c) (νr v) =
        polyParity (νr ∘ fun i : Fin (planeUnboundedCellSize G ν) ↦
          outerFaceVert hP hconn he i.1) (νr v) := by
      rw [polyParity_eq_rayParity, polyParity_eq_rayParity]; unfold rayParity
      simp only [polyStart_eq, polyEnd_eq]
      refine Fintype.sum_equiv eq6 _ _ fun k ↦ ?_
      have hrot : (finRotate (planeUnboundedCellSize G ν) (eq6 k)).1 = (finRotate 6 k).1 := by
        rw [val_finRotate (by omega), val_finRotate (by omega)]; simp only [eq6, finCongr,
          Equiv.coe_fn_mk, Fin.val_cast, hk6]
      have h1 : (νr ∘ c) k = (νr ∘ fun i ↦ outerFaceVert hP hconn he i.1) (eq6 k) := rfl
      have h2 : (νr ∘ c) (finRotate 6 k) =
          (νr ∘ fun i ↦ outerFaceVert hP hconn he i.1) (finRotate _ (eq6 k)) := by
        simp only [Function.comp_apply, c, hrot]
      change (if RayCrosses ((νr ∘ c) k) ((νr ∘ c) (finRotate 6 k)) (νr v) then true else 0) =
        if RayCrosses ((νr ∘ fun i ↦ outerFaceVert hP hconn he i.1) (eq6 k))
          ((νr ∘ fun i ↦ outerFaceVert hP hconn he i.1) (finRotate _ (eq6 k))) (νr v)
          then true else 0
      rw [h1, h2]
    exact heq.trans htrue
  let S : Finset V := Finset.univ.image c
  have hS_card : S.card = 6 := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hmem_S : ∀ x : V, x ∈ S ↔ x ∈ Set.range c := fun x ↦ by simp [S]
  have hdeg_ge2 : ∀ v : V, v ∉ S → 2 ≤ G.degree v := fun v hv ↦ by
    have hv_raw : v ∉ Set.range (fun i : Fin (planeUnboundedCellSize G ν) ↦
        outerFaceVert hP hconn he i.1) := by
      rintro ⟨i, hi⟩; exact hv ((hmem_S v).mpr ⟨eq6.symm i, by simpa [c, eq6] using hi⟩)
    exact deg_ge_two_of_all_bounded_four hP hconn he (by omega) hinj_raw hfour hv_raw
  -- Set up `V' = {x // x ∉ S}`, `G'`, and `E_cross`.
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
  let E_cross : Finset (Fin 6 × V) := Finset.univ.filter fun p : Fin 6 × V ↦
    p.2 ∉ S ∧ G.Adj (c p.1) p.2
  -- Any chord of `c` must be opposite (`j = (finRotate 6 ^ 3) i`) by `CliqueFree 3`!
  have hchord_opp : ∀ i j : Fin 6, G.Adj (c i) (c j) →
      j = finRotate 6 i ∨ j = (finRotate 6).symm i ∨ j = (finRotate 6 ^ 3) i := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij.ne rfl).elim
      | exact Or.inl (by decide) | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (by decide))
      | exact (hno_tri _ _ _ (hc_adj 0) (hc_adj 1) hij).elim
      | exact (hno_tri _ _ _ (hc_adj 0) (hc_adj 1) hij.symm).elim
      | exact (hno_tri _ _ _ (hc_adj 1) (hc_adj 2) hij).elim
      | exact (hno_tri _ _ _ (hc_adj 1) (hc_adj 2) hij.symm).elim
      | exact (hno_tri _ _ _ (hc_adj 2) (hc_adj 3) hij).elim
      | exact (hno_tri _ _ _ (hc_adj 2) (hc_adj 3) hij.symm).elim
      | exact (hno_tri _ _ _ (hc_adj 3) (hc_adj 4) hij).elim
      | exact (hno_tri _ _ _ (hc_adj 3) (hc_adj 4) hij.symm).elim
      | exact (hno_tri _ _ _ (hc_adj 4) (hc_adj 5) hij).elim
      | exact (hno_tri _ _ _ (hc_adj 4) (hc_adj 5) hij.symm).elim
      | exact (hno_tri _ _ _ (hc_adj 5) (hc_adj 0) hij).elim
      | exact (hno_tri _ _ _ (hc_adj 5) (hc_adj 0) hij.symm).elim
  -- Branch on whether `c` has a chord (`G.Adj (c i₀) (c (i₀ + 3))`)!
  by_cases hhas_chord : ∃ i₀ : Fin 6, G.Adj (c i₀) (c ((finRotate 6 ^ 3) i₀))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (outer_six_chord_case hP ht hξ hP_rot hinj_im hmono
      hm_eq hc_inj hc_adj hc_ccw hc_enc hc_int hchord_opp hhas_chord))))
  -- **Subcase 4b-ii (`chords = 0`)**: `c` is chordless!
  have hc_nc : ∀ a b : Fin 6, G.Adj (c a) (c b) →
      b = finRotate 6 a ∨ b = (finRotate 6).symm a := fun a b hab ↦ by
    rcases hchord_opp a b hab with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hhas_chord ⟨a, h ▸ hab⟩).elim
  have hE_cross_le : E_cross.card ≤ 5 := by
    have hobs := obs_inner_degree_cycle hD ht (by omega) hc_adj_raw hc_ccw_raw
    have hfib : E_cross.card = ∑ i : Fin 6, (Finset.univ.filter fun u : V ↦
        u ∉ S ∧ G.Adj (c i) u).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp; simp only [E_cross, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] using hp
      · intro a _ b _ h; obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp h; exact Prod.ext h1 (eq_of_heq h2)
      · intro ⟨i, u⟩ hu; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
          true_and] at hu
        exact ⟨(i, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
    have hsum_eq : ∑ i : Fin (planeUnboundedCellSize G ν),
        innerDegree G ν (fun k ↦ outerFaceVert hP hconn he k.1) i =
        ∑ i : Fin 6, innerDegree G ν (fun k ↦ outerFaceVert hP hconn he k.1) (eq6 i) :=
      (Fintype.sum_equiv eq6 _ _ (fun _ ↦ rfl)).symm
    have hobs' : ∑ i : Fin 6, innerDegree G ν (fun k ↦ outerFaceVert hP hconn he k.1) (eq6 i) ≤
        2 * 6 - 7 := by rw [← hsum_eq, ← hk6]; exact hobs
    have hle : ∑ i : Fin 6, (Finset.univ.filter fun u : V ↦ u ∉ S ∧ G.Adj (c i) u).card ≤
        ∑ i : Fin 6, innerDegree G ν (fun k ↦ outerFaceVert hP hconn he k.1) (eq6 i) := by
      refine Finset.sum_le_sum fun i _ ↦ card_le_innerDegree _ fun u hu ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hadj' : G.Adj (outerFaceVert hP hconn he (eq6 i).1) u := hu.2
      have hnot1 : u ≠ outerFaceVert hP hconn he (finRotate _ (eq6 i)).1 := fun h ↦
        hu.1 ((hmem_S u).mpr ⟨eq6.symm (finRotate _ (eq6 i)), by simp [c, eq6, h]⟩)
      have hnot2 : u ≠ outerFaceVert hP hconn he ((finRotate _).symm (eq6 i)).1 := fun h ↦
        hu.1 ((hmem_S u).mpr ⟨eq6.symm ((finRotate _).symm (eq6 i)), by simp [c, eq6, h]⟩)
      exact ⟨hadj', hnot1, hnot2, hc_int_raw (eq6 i) u hadj' hnot1 hnot2⟩
    omega
  have hm_split : G'.edgeSet.ncard + E_cross.card + 6 = G.edgeSet.ncard := by
    let E_cyc : Finset (Sym2 V) := Finset.univ.image fun i : Fin 6 ↦ s(c i, c (finRotate 6 i))
    have hE_cyc_card : E_cyc.card = 6 := by
      rw [Finset.card_image_of_injective _ fun i j h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hc_inj h1
        · exfalso
          have hi := hc_inj h1; have hj := hc_inj h2
          exact finRotate_ne_symm (by omega) i (hj.trans (by rw [hi, Equiv.symm_apply_apply]))]
      rw [Finset.card_univ, Fintype.card_fin]
    let mapC : Fin 6 × V → Sym2 V := fun p ↦ s(c p.1, p.2)
    have hmapC_inj : Set.InjOn mapC E_cross := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (hc_inj h1) h2
      · exact (hb'.1 ((hmem_S _).mpr ⟨a.1, h1⟩)).elim
    let E_cr : Finset (Sym2 V) := E_cross.image mapC
    let mapI : Sym2 V' ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    let E_in : Finset (Sym2 V) := G'.edgeFinset.map mapI
    have hd1 : Disjoint E_cyc E_cr := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp h2
      have hp' := (Finset.mem_filter.mp hp).2
      rcases Sym2.eq_iff.mp hp_eq with ⟨_, h2'⟩ | ⟨_, h2'⟩
      · exact hp'.1 ((hmem_S _).mpr ⟨_, h2'.symm⟩)
      · exact hp'.1 ((hmem_S _).mpr ⟨_, h2'.symm⟩)
    have hd2 : Disjoint (E_cyc ∪ E_cr) E_in := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp h2
      induction e' using Sym2.ind with | _ a b =>
      change s(a.1, b.1) ∈ E_cyc ∪ E_cr at h1
      rcases Finset.mem_union.mp h1 with hc' | hcr'
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc'
        rcases Sym2.eq_iff.mp hi with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact a.2 ((hmem_S _).mpr ⟨i, h1'⟩)
        · exact b.2 ((hmem_S _).mpr ⟨i, h1'⟩)
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hcr'
        rcases Sym2.eq_iff.mp hp with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact a.2 ((hmem_S _).mpr ⟨p.1, h1'⟩)
        · exact b.2 ((hmem_S _).mpr ⟨p.1, h1'⟩)
    have hpart : G.edgeFinset = (E_cyc ∪ E_cr) ∪ E_in := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        E_cyc, E_cr, E_in, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        E_cross, Finset.mem_filter, mapC, mapI, Function.Embedding.coeFn_mk]
      constructor
      · intro hxy
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · left; left
          obtain ⟨i, rfl⟩ := (hmem_S x).mp hx; obtain ⟨j, rfl⟩ := (hmem_S y).mp hy
          rcases hc_nc i j hxy with rfl | rfl
          · exact ⟨i, rfl⟩
          · exact ⟨(finRotate 6).symm i, by rw [Equiv.apply_symm_apply, Sym2.eq_swap]⟩
        · left; right; obtain ⟨i, rfl⟩ := (hmem_S x).mp hx; exact ⟨(i, y), ⟨hy, hxy⟩, rfl⟩
        · left; right; obtain ⟨j, rfl⟩ := (hmem_S y).mp hy
          exact ⟨(j, x), ⟨hx, hxy.symm⟩, Sym2.eq_swap⟩
        · right; exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
      · rintro ((⟨i, h⟩ | ⟨p, ⟨_, hadj⟩, h⟩) | ⟨e', he', h⟩)
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hc_adj i
          · exact (hc_adj i).symm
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
      hE_cyc_card, Finset.card_image_of_injOn hmapC_inj, Finset.card_map]
    omega
  have hbal : G'.edgeSet.ncard + E_cross.card = 2 * Nat.card V' + 1 := by omega
  -- Helper: rotating `c` by `1` preserves all enclosing chordless `6`-cycle hypotheses.
  have hrot1 := rotate_chordless_six hc_inj hc_adj hc_ccw hc_enc hc_nc 1
  -- Helper: `E_cross.card = ∑ v : V', |N_c(v.1)|`.
  have hE_sum_V' : E_cross.card =
      ∑ v : V', (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) v.1).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p hp ↦ ⟨⟨p.2, (Finset.mem_filter.mp hp).2.1⟩, p.1⟩) ?_ ?_ ?_
    · intro p hp; have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩⟩
    · intro a _ b _ h; obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp h
      exact Prod.ext (eq_of_heq h2) (congrArg Subtype.val h1)
    · intro ⟨v, i⟩ hv; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        true_and] at hv
      exact ⟨(i, v.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, hv⟩, rfl⟩
  -- Case split on `Nat.card V'`: `0, 1, 2`, or `≥ 3`!
  by_cases hn'0 : Nat.card V' = 0
  · exfalso
    have hm'0 : G'.edgeSet.ncard = 0 := by
      have : IsEmpty V' :=
        (Nat.card_eq_zero.mp hn'0).resolve_right (not_infinite_iff_finite.mpr inferInstance)
      have hemp : G'.edgeSet = ∅ := by
        ext e; induction e using Sym2.ind with | _ a _ => exact (IsEmpty.false a).elim
      rw [hemp, Set.ncard_empty]
    have hEc0 : E_cross.card = 0 := by
      rw [hE_sum_V']
      have : IsEmpty V' :=
        (Nat.card_eq_zero.mp hn'0).resolve_right (not_infinite_iff_finite.mpr inferInstance)
      exact Finset.sum_eq_zero fun v _ ↦ (IsEmpty.false v).elim
    omega
  by_cases hn'1 : Nat.card V' = 1
  · -- **`n' = 1`**: `E_cross.card = 3` ⇒ **`E8a`**!
    right; right; right; right; left
    obtain ⟨⟨u, hu⟩, hu_uniq⟩ := Nat.card_eq_one_iff_exists.mp hn'1
    have hm'0 : G'.edgeSet.ncard = 0 := by
      have : Subsingleton V' := ⟨fun a b ↦ (hu_uniq a).trans (hu_uniq b).symm⟩
      have hemp : G'.edgeSet = ∅ := by
        ext e; induction e using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
        intro hab; exact hab.ne (Subsingleton.elim a b)
      rw [hemp, Set.ncard_empty]
    have hEc3 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) u).card = 3 := by
      have h1 : E_cross.card = (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) u).card := by
        rw [hE_sum_V']
        have huniv : (Finset.univ : Finset V') = {⟨u, hu⟩} := by
          ext x; simp [hu_uniq x]
        rw [huniv, Finset.sum_singleton]
      omega
    rcases six_cycle_three_neighbors_alt hc_adj hcf hEc3.ge with h024 | h135
    · exact iso_exceptionE8a hc_inj (fun k h ↦ hu ((hmem_S _).mpr ⟨k, h.symm⟩))
        (fun x ↦ if hx : x ∈ S then Or.inl ((hmem_S x).mp hx)
          else Or.inr (congrArg Subtype.val (hu_uniq ⟨x, hx⟩)))
        hc_adj hc_nc h024
    · obtain ⟨h1i, h1a, _, _, h1n, h1rg⟩ := hrot1
      refine iso_exceptionE8a h1i (fun k h ↦ hu ((hmem_S _).mpr (h1rg ▸ ⟨k, h.symm⟩)))
        (fun x ↦ if hx : x ∈ S then
            Or.inl (show x ∈ Set.range (c ∘ ⇑(finRotate 6 ^ 1)) from h1rg.symm ▸ (hmem_S x).mp hx)
          else Or.inr (congrArg Subtype.val (hu_uniq ⟨x, hx⟩)))
        h1a h1n fun k ↦ ?_
      change G.Adj (c ((finRotate 6 ^ 1) k)) u ↔ _
      rw [h135]; fin_cases k <;> decide
  by_cases hn'2 : Nat.card V' = 2
  · -- **`n' = 2`**: `m' = 1`, `E_cross.card = 4`, `(2, 2)` ⇒ **`E8b`**!
    right; right; right; right; right; left
    have hcard_V' : (Finset.univ : Finset V').card = 2 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hn'2]
    obtain ⟨u', v', huv'_ne, hV'_eq⟩ := Finset.card_eq_two.mp hcard_V'
    have hsum_uv : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) u'.1).card +
        (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) v'.1).card = E_cross.card := by
      rw [hE_sum_V', hV'_eq, Finset.sum_pair huv'_ne]
    -- Neither `u'` nor `v'` can have `≥ 3` neighbors on `c` (the other has `deg_G ≥ 2` ⇒ 2 edges
    -- into `range c ∪ {w}`, killed by `six_star_kill_two_edges`)!
    have hno_ge3 : ∀ x y : V', x ≠ y → (∀ z : V', z = x ∨ z = y) →
        ¬ (3 ≤ (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) x.1).card) := by
      intro x y hxy hall h3
      have hdeg_y : 2 ≤ (G.neighborFinset y.1).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_ge2 y.1 y.2
      obtain ⟨z₁, hz1, z₂, hz2, hz_ne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset y.1).card)
      have hyz1 : G.Adj z₁ y.1 := ((G.mem_neighborFinset _ _).mp hz1).symm
      have hyz2 : G.Adj z₂ y.1 := ((G.mem_neighborFinset _ _).mp hz2).symm
      have hmem_z : ∀ z : V, G.Adj z y.1 → z = x.1 ∨ z ∈ Set.range c := fun z hz ↦ by
        by_cases hzs : z ∈ S
        · exact Or.inr ((hmem_S z).mp hzs)
        · left
          rcases hall ⟨z, hzs⟩ with h | h
          · exact congrArg Subtype.val h
          · exact (hz.ne (congrArg Subtype.val h)).elim
      have hx_nc : x.1 ∉ Set.range c := fun hm ↦ x.2 ((hmem_S _).mpr hm)
      have hy_nc : y.1 ∉ Set.range c := fun hm ↦ y.2 ((hmem_S _).mpr hm)
      have hxy_val : y.1 ≠ x.1 := fun h ↦ hxy (Subtype.ext h.symm)
      rcases six_cycle_three_neighbors_alt hc_adj hcf h3 with h024 | h135
      · exact six_star_kill_two_edges hP ht hξ hP_rot hinj_im hmono hc_inj hc_adj hc_ccw hc_enc
          hc_nc hx_nc ((h024 0).mpr (Or.inl rfl)) ((h024 2).mpr (Or.inr (Or.inl rfl)))
          ((h024 4).mpr (Or.inr (Or.inr rfl))) (fun h ↦ hz_ne (Prod.mk.inj h).1)
          (hmem_z z₁ hyz1) (hmem_z z₂ hyz2) ⟨hy_nc, hxy_val⟩ ⟨hy_nc, hxy_val⟩ hyz1 hyz2 .nil
          (fun w hw ↦ by
            rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
            rw [hw]; exact ⟨hy_nc, hxy_val⟩)
      · obtain ⟨h1i, h1a, h1c, h1e, h1n, h1rg⟩ := hrot1
        exact six_star_kill_two_edges hP ht hξ hP_rot hinj_im hmono h1i h1a h1c h1e h1n
          (h1rg.symm ▸ hx_nc) (show G.Adj (c 1) x.1 from (h135 1).mpr (Or.inl rfl))
          (show G.Adj (c 3) x.1 from (h135 3).mpr (Or.inr (Or.inl rfl)))
          (show G.Adj (c 5) x.1 from (h135 5).mpr (Or.inr (Or.inr rfl)))
          (fun h ↦ hz_ne (Prod.mk.inj h).1)
          ((hmem_z z₁ hyz1).imp id (fun hm ↦ h1rg.symm ▸ hm))
          ((hmem_z z₂ hyz2).imp id (fun hm ↦ h1rg.symm ▸ hm))
          ⟨h1rg.symm ▸ hy_nc, hxy_val⟩ ⟨h1rg.symm ▸ hy_nc, hxy_val⟩ hyz1 hyz2 .nil
          (fun w hw ↦ by
            rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
            rw [hw]; exact ⟨h1rg.symm ▸ hy_nc, hxy_val⟩)
    have hall_uv : ∀ z : V', z = u' ∨ z = v' := fun z ↦ by
      have := hV'_eq ▸ Finset.mem_univ z; simpa using this
    have hu_le2 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) u'.1).card ≤ 2 := by
      by_contra hgt; exact hno_ge3 u' v' huv'_ne hall_uv (by omega)
    have hv_le2 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) v'.1).card ≤ 2 := by
      by_contra hgt
      exact hno_ge3 v' u' huv'_ne.symm (fun z ↦ (hall_uv z).symm) (by omega)
    have hm'_le1 : G'.edgeSet.ncard ≤ 1 := by
      have hle := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G')
      rw [Nat.card_eq_fintype_card] at hn'2; rw [hn'2] at hle
      have h1 : G'.edgeSet.ncard = G'.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
      rw [h1]; exact hle
    have hm'1 : G'.edgeSet.ncard = 1 := by omega
    have hu2 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) u'.1).card = 2 := by omega
    have hv2 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) v'.1).card = 2 := by omega
    have huv_adj : G.Adj u'.1 v'.1 := by
      have hne_E' : G'.edgeFinset.Nonempty := Finset.card_pos.mp (by
        have h1 : G'.edgeSet.ncard = G'.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
        omega)
      obtain ⟨e, he⟩ := hne_E'; induction e using Sym2.ind with | _ a b =>
      have hab : G'.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      rcases hall_uv a with rfl | rfl <;> rcases hall_uv b with rfl | rfl
      · exact (hab.ne rfl).elim
      · exact hab
      · exact hab.symm
      · exact (hab.ne rfl).elim
    obtain ⟨i₀, hu02, hv35⟩ := six_cycle_adj_two_two hP ht hξ hP_rot hinj_im hmono
      hc_inj hc_adj hc_ccw hc_enc hc_nc
      (fun hm ↦ u'.2 ((hmem_S _).mpr hm)) (fun hm ↦ v'.2 ((hmem_S _).mpr hm)) huv_adj hu2 hv2
    let d : Fin 6 → V := c ∘ ⇑(finRotate 6 ^ i₀.1)
    have hd_rg : Set.range d = Set.range c := by
      ext x; simp only [Set.mem_range, d, Function.comp_apply]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, hk⟩, fun ⟨k, hk⟩ ↦ ⟨(finRotate 6 ^ i₀.1).symm k, by
        rw [Equiv.apply_symm_apply]; exact hk⟩⟩
    have hcomm : ∀ x : Fin 6, (finRotate 6 ^ i₀.1) (finRotate 6 x) =
        finRotate 6 ((finRotate 6 ^ i₀.1) x) := fun x ↦ by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
    exact iso_exceptionE8b (hc_inj.comp (finRotate 6 ^ i₀.1).injective)
      (fun k h ↦ u'.2 ((hmem_S _).mpr (hd_rg ▸ ⟨k, h.symm⟩)))
      (fun k h ↦ v'.2 ((hmem_S _).mpr (hd_rg ▸ ⟨k, h.symm⟩)))
      (fun h ↦ huv'_ne (Subtype.ext h))
      (fun x ↦ if hx : x ∈ S then Or.inl (show x ∈ Set.range d from hd_rg.symm ▸ (hmem_S x).mp hx)
        else Or.inr ((hall_uv ⟨x, hx⟩).imp (congrArg Subtype.val) (congrArg Subtype.val)))
      (fun k ↦ by
        simpa only [d, Function.comp_apply, hcomm k] using hc_adj ((finRotate 6 ^ i₀.1) k))
      (fun a b hab ↦ by
        rcases hc_nc _ _ hab with h | h
        · left; exact (finRotate 6 ^ i₀.1).injective (h.trans (hcomm a).symm)
        · right; apply (finRotate 6 ^ i₀.1).injective; apply (finRotate 6).injective
          rw [h, Equiv.apply_symm_apply, ← hcomm, Equiv.apply_symm_apply])
      hu02 hv35 huv_adj
  -- **`n' ≥ 3`**: disconnected impossible; connected ⇒ `lemma_two_n_sub_five`.
  have hn'3 : 3 ≤ Nat.card V' := by omega
  have hconn' : G'.Connected := by
    by_contra hdisc
    rcases lemma_disconnected (isPlaneStraightLineDrawing_iff.mp hP'_ind).1 hdisc hn'3 ht'_ind
      with h | ⟨h3, h1⟩ <;> omega
  have hnot5 : ¬ (G'.edgeSet.ncard + 5 ≤ 2 * Nat.card V') := by omega
  have hor : (Nat.card V' = 3 ∧ G'.edgeSet.ncard = 2) ∨
      (Nat.card V' = 4 ∧ G'.edgeSet.ncard = 4) := by
    by_contra hno; push Not at hno
    exact hnot5 (lemma_two_n_sub_five hP'_ind hconn' hn'3 ht'_ind
      (fun ⟨h1, h2⟩ ↦ hno.1 h1 h2) (fun ⟨h1, h2⟩ ↦ hno.2 h1 h2))
  have hEc5 : E_cross.card = 5 := by
    rcases hor with ⟨hn3, hm2⟩ | ⟨hn4, hm4⟩ <;> omega
  right; right; right; right; right; right
  rcases hor with ⟨hn3, hm2⟩ | ⟨hn4, hm4⟩
  · -- **Subcase 5A (`G' = P_3`)** ⇒ **`E9a`** + `IsE9CrossingSixGon`!
    -- Find the degree-`2` center `b` and two leaves `a, d` of `G'`!
    have hcard3 : (Finset.univ : Finset V').card = 3 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hn3]
    obtain ⟨x, y, z, hxy, hxz, hyz, huniv3⟩ : ∃ x y z : V',
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (Finset.univ : Finset V') = {x, y, z} := by
      obtain ⟨x, s, hx, hs_eq, hs2⟩ := Finset.card_eq_succ.mp hcard3
      obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hs2
      have hxy : x ≠ y := fun h ↦ hx (by simp [h])
      have hxz : x ≠ z := fun h ↦ hx (by simp [h])
      exact ⟨x, y, z, hxy, hxz, hyz, hs_eq.symm⟩
    have hcf' : G'.CliqueFree 3 := cliqueFree_three_of_pi_div_three_lt_tar
      (isPlaneStraightLineDrawing_iff.mp hP'_ind).1 ht'_ind
    have hcardE2 : G'.edgeFinset.card = 2 := by
      have h1 : G'.edgeSet.ncard = G'.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
      omega
    -- Among `{x,y}, {y,z}, {x,z}`, exactly 2 are edges (`m' = 2` and `CliqueFree 3`).
    have hp3 : ∃ a b d : V', a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        (∀ w : V', w = a ∨ w = b ∨ w = d) ∧ G.Adj a.1 b.1 ∧ G.Adj b.1 d.1 ∧ ¬ G.Adj a.1 d.1 := by
      have hsub : G'.edgeFinset ⊆ {s(x, y), s(y, z), s(x, z)} := by
        intro e he; induction e using Sym2.ind with | _ p q =>
        have hpq : G'.Adj p q := SimpleGraph.mem_edgeFinset.mp he
        have hp : p = x ∨ p = y ∨ p = z := by
          have := huniv3 ▸ Finset.mem_univ p; simpa using this
        have hq : q = x ∨ q = y ∨ q = z := by
          have := huniv3 ▸ Finset.mem_univ q; simpa using this
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        all_goals first
          | exact (hpq.ne rfl).elim | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
          | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
          | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
      have hall3 : ∀ w : V', w = x ∨ w = y ∨ w = z := fun w ↦ by
        have := huniv3 ▸ Finset.mem_univ w; simpa using this
      by_cases h1 : G.Adj x.1 y.1
      · by_cases h2 : G.Adj y.1 z.1
        · exact ⟨x, y, z, hxy, hxz, hyz, hall3, h1, h2, hno_tri _ _ _ h1 h2⟩
        · have h3 : G.Adj x.1 z.1 := by
            by_contra h3
            have hsub1 : G'.edgeFinset ⊆ {s(x, y)} := fun e he ↦ by
              have hm := hsub he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl
              · rfl
              · exact (h2 (SimpleGraph.mem_edgeFinset.mp he)).elim
              · exact (h3 (SimpleGraph.mem_edgeFinset.mp he)).elim
            have := Finset.card_le_card hsub1; rw [Finset.card_singleton] at this; omega
          exact ⟨y, x, z, hxy.symm, hyz, hxz,
            fun w ↦ (hall3 w).elim (Or.inr ∘ Or.inl) (fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr)),
            h1.symm, h3, fun h ↦ h2 h⟩
      · have h2 : G.Adj y.1 z.1 := by
          by_contra h2
          have hsub1 : G'.edgeFinset ⊆ {s(x, z)} := fun e he ↦ by
            have hm := hsub he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl
            · exact (h1 (SimpleGraph.mem_edgeFinset.mp he)).elim
            · exact (h2 (SimpleGraph.mem_edgeFinset.mp he)).elim
            · rfl
          have := Finset.card_le_card hsub1; rw [Finset.card_singleton] at this; omega
        have h3 : G.Adj x.1 z.1 := by
          by_contra h3
          have hsub1 : G'.edgeFinset ⊆ {s(y, z)} := fun e he ↦ by
            have hm := hsub he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl
            · exact (h1 (SimpleGraph.mem_edgeFinset.mp he)).elim
            · rfl
            · exact (h3 (SimpleGraph.mem_edgeFinset.mp he)).elim
          have := Finset.card_le_card hsub1; rw [Finset.card_singleton] at this; omega
        exact ⟨x, z, y, hxz, hxy, hyz.symm,
          fun w ↦ (hall3 w).elim Or.inl (fun h ↦ h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)),
          h3, h2.symm, h1⟩
    obtain ⟨a, b, d, hab, had, hbd, hall_abd, hGab, hGbd, hGnad⟩ := hp3
    have hE5 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) a.1).card +
        (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) b.1).card +
        (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (c i) d.1).card = 5 := by
      rw [← hEc5, hE_sum_V']
      have huniv : (Finset.univ : Finset V') = {a, b, d} := by
        ext w; simp [hall_abd w]
      rw [huniv, Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd]; omega
    obtain ⟨i₀, a', d', had_swap, ha02, hb3, hd40⟩ := inner_p3_inside_chordless_six_cycle
      hP ht hξ hP_rot hinj_im hmono hc_inj hc_adj hc_ccw hc_enc hc_nc
      (fun h ↦ hab (Subtype.ext h)) (fun h ↦ had (Subtype.ext h)) (fun h ↦ hbd (Subtype.ext h))
      (fun hm ↦ a.2 ((hmem_S _).mpr hm)) (fun hm ↦ b.2 ((hmem_S _).mpr hm))
      (fun hm ↦ d.2 ((hmem_S _).mpr hm)) hGab hGbd hGnad hE5
    have hswap_props : a' ≠ b.1 ∧ a' ≠ d' ∧ b.1 ≠ d' ∧
        a' ∉ S ∧ d' ∉ S ∧ G.Adj a' b.1 ∧ G.Adj b.1 d' ∧ ¬ G.Adj a' d' ∧
        (∀ w : V', w.1 = a' ∨ w.1 = b.1 ∨ w.1 = d') := by
      rcases had_swap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h ↦ hab (Subtype.ext h), fun h ↦ had (Subtype.ext h),
          fun h ↦ hbd (Subtype.ext h), a.2, d.2, hGab, hGbd, hGnad,
          fun w ↦ (hall_abd w).elim (Or.inl ∘ congrArg Subtype.val)
            (fun h ↦ h.elim (Or.inr ∘ Or.inl ∘ congrArg Subtype.val)
              (Or.inr ∘ Or.inr ∘ congrArg Subtype.val))⟩
      · exact ⟨fun h ↦ hbd (Subtype.ext h.symm), fun h ↦ had (Subtype.ext h.symm),
          fun h ↦ hab (Subtype.ext h.symm), d.2, a.2, hGbd.symm, hGab.symm, fun h ↦ hGnad h.symm,
          fun w ↦ (hall_abd w).elim (Or.inr ∘ Or.inr ∘ congrArg Subtype.val)
            (fun h ↦ h.elim (Or.inr ∘ Or.inl ∘ congrArg Subtype.val)
              (Or.inl ∘ congrArg Subtype.val))⟩
    obtain ⟨ha'b, ha'd', hbd', ha'_nS, hd'_nS, hGa'b, hGbd', hGna'd', hall_a'⟩ := hswap_props
    let P : Fin 6 → V := c ∘ ⇑(finRotate 6 ^ i₀.1)
    obtain ⟨hP_inj, hP_adj, hP_ccw, hP_enc, hP_nc, hP_rg⟩ :=
      rotate_chordless_six hc_inj hc_adj hc_ccw hc_enc hc_nc i₀.1
    have hP_int := enclosing_chordless_int hP hξ hP_rot hinj_im hmono (by omega) hP_inj hP_adj
      hP_ccw hP_enc hP_nc
    have hcov : ∀ w : V, (∃ k : Fin 6, P k = w) ∨ w = a' ∨ w = b.1 ∨ w = d' := fun w ↦
      if hw : w ∈ S then Or.inl (show w ∈ Set.range P from hP_rg.symm ▸ (hmem_S w).mp hw)
      else Or.inr (hall_a' ⟨w, hw⟩)
    refine ⟨Or.inl (iso_exceptionE9a hP_inj
      (fun k h ↦ ha'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨k, h.symm⟩)))
      (fun k h ↦ b.2 ((hmem_S _).mpr (hP_rg ▸ ⟨k, h.symm⟩)))
      (fun k h ↦ hd'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨k, h.symm⟩)))
      ha'b ha'd' hbd' hcov hP_adj hP_nc ha02 hb3 hd40 hGa'b hGbd' hGna'd'), ?_⟩
    -- Build `IsE9CrossingSixGon G ν` with `P, a', d', a', b.1, d'`!
    refine ⟨P, a', d', a', b.1, d', hP_inj, hP_adj, hP_ccw, ?_, ha'd',
      fun h ↦ ha'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨1, h.symm⟩)),
      fun h ↦ ha'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨5, h.symm⟩)),
      fun h ↦ hd'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨1, h.symm⟩)),
      fun h ↦ hd'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨5, h.symm⟩)),
      hP_int 0 a' ((ha02 0).mpr (Or.inl rfl))
        (fun h ↦ ha'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨1, h.symm⟩)))
        (fun h ↦ ha'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨5, h.symm⟩))),
      hP_int 0 d' ((hd40 0).mpr (Or.inr rfl))
        (fun h ↦ hd'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨1, h.symm⟩)))
        (fun h ↦ hd'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨5, h.symm⟩))),
      (ha02 2).mpr (Or.inr rfl),
      fun h ↦ ha'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨3, h.symm⟩)),
      fun h ↦ ha'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨1, h.symm⟩)),
      hP_int 2 a' ((ha02 2).mpr (Or.inr rfl))
        (fun h ↦ ha'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨3, h.symm⟩)))
        (fun h ↦ ha'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨1, h.symm⟩))),
      (hb3 3).mpr rfl,
      fun h ↦ b.2 ((hmem_S _).mpr (hP_rg ▸ ⟨4, h.symm⟩)),
      fun h ↦ b.2 ((hmem_S _).mpr (hP_rg ▸ ⟨2, h.symm⟩)),
      hP_int 3 b.1 ((hb3 3).mpr rfl)
        (fun h ↦ b.2 ((hmem_S _).mpr (hP_rg ▸ ⟨4, h.symm⟩)))
        (fun h ↦ b.2 ((hmem_S _).mpr (hP_rg ▸ ⟨2, h.symm⟩))),
      (hd40 4).mpr (Or.inl rfl),
      fun h ↦ hd'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨5, h.symm⟩)),
      fun h ↦ hd'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨3, h.symm⟩)),
      hP_int 4 d' ((hd40 4).mpr (Or.inl rfl))
        (fun h ↦ hd'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨5, h.symm⟩)))
        (fun h ↦ hd'_nS ((hmem_S _).mpr (hP_rg ▸ ⟨3, h.symm⟩)))⟩
    intro w
    constructor
    · intro hw
      rcases hcov w with ⟨k, rfl⟩ | rfl | rfl | rfl
      · rcases hP_nc 0 k hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd ((hb3 0).mp hw) (by decide)
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact hP_adj 0
      · exact (hP_adj 5).symm
      · exact (ha02 0).mpr (Or.inl rfl)
      · exact (hd40 0).mpr (Or.inr rfl)
  · obtain ⟨hE9b, hW⟩ := outer_six_c4_case hP ht hξ hP_rot hinj_im hmono hc_inj hc_adj hc_ccw
      hc_enc hc_nc hn4 hm4 hEc5
    exact ⟨Or.inr hE9b, hW⟩

end OuterSixMain

end Papers.arxiv_1908_06504

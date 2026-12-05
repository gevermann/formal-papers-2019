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

public import Papers.arxiv_1908_06504.OuterFive

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin

/-!
# Enclosing-Cycle Separation and Inner-`P_3` Classification Helpers

Provides the geometric obstruction witness `IsE9CrossingSixGon` for Lemma 4 (Appendix C of
`arXiv:1908.06504`), the unoriented `5`-gon interior separation lemma
(`not_four_edges_into_five_cycle`), the general enclosing-cycle subcycle theorem
(`enclosing_subcycle_isCCW_and_polyParity_false`), cyclic rotation invariance for `polyParity` and
`IsCCWSimplePolygon`, and the classification `inner_p3_inside_chordless_six_cycle` of an inner
`P_3` with `5` crossing edges inside any chordless enclosing CCW `6`-cycle.

## Main definitions

- `IsE9CrossingSixGon`: geometric `6`-cycle witness for `E9a`/`E9b` with a degree-`4` vertex `P 0`
  having two interior neighbors and interior neighbors at `P 2, P 3, P 4`.

## Main results

- `not_four_edges_into_five_cycle`: at most `3` edges enter the interior of any simple `5`-cycle.
- `enclosing_subcycle_isCCW_and_polyParity_false`: any arc-respecting subcycle of an enclosing CCW
  simple cycle is CCW and excludes vertices on the complementary outer arc.
- `inner_p3_inside_chordless_six_cycle`: unique placement (up to cyclic rotation and leaf swap) of
  an inner `P_3` with `5` crossing edges inside a chordless enclosing CCW `6`-cycle.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Polygonal
open scoped Real

section EnclosingCycleSeparation

variable {V : Type*}

/-- Geometric witness for the `E9a`/`E9b` crossing obstruction (**Lemma 4**, Appendix C of
`arXiv:1908.06504`): a simple CCW `6`-cycle `P : Fin 6 → V` of `(G, ν)` whose vertex `P 0` has
degree `4` in `G` with two distinct interior neighbors `u, v`, and whose vertices `P 2, P 3, P 4`
each have an interior neighbor (`sbtw` between the two incident cycle rays of `P`). -/
@[expose] def IsE9CrossingSixGon (G : SimpleGraph V) (ν : V → ℂ) : Prop :=
  ∃ (P : Fin 6 → V) (u v w₂ w₃ w₄ : V),
    Injective P ∧
    (∀ i : Fin 6, G.Adj (P i) (P (finRotate 6 i))) ∧
    IsCCWSimplePolygon (ν ∘ P) ∧
    (∀ x : V, G.Adj (P 0) x ↔ x = P 1 ∨ x = P 5 ∨ x = u ∨ x = v) ∧
    u ≠ v ∧ u ≠ P 1 ∧ u ≠ P 5 ∧ v ≠ P 1 ∧ v ≠ P 5 ∧
    sbtw ((ν (P 1) - ν (P 0)).arg : Real.Angle)
      ((ν u - ν (P 0)).arg : Real.Angle)
      ((ν (P 5) - ν (P 0)).arg : Real.Angle) ∧
    sbtw ((ν (P 1) - ν (P 0)).arg : Real.Angle)
      ((ν v - ν (P 0)).arg : Real.Angle)
      ((ν (P 5) - ν (P 0)).arg : Real.Angle) ∧
    G.Adj (P 2) w₂ ∧ w₂ ≠ P 3 ∧ w₂ ≠ P 1 ∧
    sbtw ((ν (P 3) - ν (P 2)).arg : Real.Angle)
      ((ν w₂ - ν (P 2)).arg : Real.Angle)
      ((ν (P 1) - ν (P 2)).arg : Real.Angle) ∧
    G.Adj (P 3) w₃ ∧ w₃ ≠ P 4 ∧ w₃ ≠ P 2 ∧
    sbtw ((ν (P 4) - ν (P 3)).arg : Real.Angle)
      ((ν w₃ - ν (P 3)).arg : Real.Angle)
      ((ν (P 2) - ν (P 3)).arg : Real.Angle) ∧
    G.Adj (P 4) w₄ ∧ w₄ ≠ P 5 ∧ w₄ ≠ P 3 ∧
    sbtw ((ν (P 5) - ν (P 4)).arg : Real.Angle)
      ((ν w₄ - ν (P 4)).arg : Real.Angle)
      ((ν (P 3) - ν (P 4)).arg : Real.Angle)

/-- Cyclic rotation preserves `polyParity`. -/
theorem polyParity_comp_finRotate_pow {p : ℕ} (P : Fin p → ℂ) (k : ℕ) (z : ℂ) :
    polyParity (P ∘ ⇑(finRotate p ^ k)) z = polyParity P z := by
  classical
  rw [polyParity_eq_rayParity, polyParity_eq_rayParity]; unfold rayParity
  refine Fintype.sum_equiv (finRotate p ^ k) _ _ fun i ↦ ?_
  refine if_congr ?_ rfl rfl
  have hcomm : (finRotate p ^ k) (finRotate p i) = finRotate p ((finRotate p ^ k) i) := by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
  simp only [polyStart_eq, polyEnd_eq, Function.comp_apply, hcomm]

/-- Cyclic rotation preserves `IsCCWSimplePolygon`. -/
theorem isCCWSimplePolygon_comp_finRotate_pow {p : ℕ} (hp : 3 ≤ p) {P : Fin p → ℂ}
    (hccw : IsCCWSimplePolygon P) (k : ℕ) :
    IsCCWSimplePolygon (P ∘ ⇑(finRotate p ^ k)) := by
  have hcomm : ∀ i : Fin p,
      (finRotate p ^ k) (finRotate p i) = finRotate p ((finRotate p ^ k) i) := fun i ↦ by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
  have hcomm_symm : ∀ i : Fin p,
      (finRotate p ^ k) ((finRotate p).symm i) = (finRotate p).symm ((finRotate p ^ k) i) :=
    fun i ↦ by
      apply (finRotate p).injective
      rw [Equiv.apply_symm_apply, ← hcomm, Equiv.apply_symm_apply]
  refine ⟨⟨hp, hccw.1.2.1.comp (finRotate p ^ k).injective, fun i j hij ↦ ?_⟩, fun i hi ↦ ?_⟩
  · simp only [Function.comp_apply, hcomm i, hcomm j]
    exact hccw.1.2.2 ((finRotate p ^ k) i) ((finRotate p ^ k) j)
      ((finRotate p ^ k).injective.ne hij)
  · simp only [Function.comp_apply, hcomm i, hcomm_symm i]
    exact hccw.2 ((finRotate p ^ k) i) fun j ↦ by
      have h := hi ((finRotate p ^ k).symm j)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h

/-- `polyParity` XOR identity partitioning a `6`-gon via `b-{0,2}`, `a-{3,5}`, `b-a` into four
`4`-gons `![P 0, P 1, P 2, b]`, `![P 3, P 4, P 5, a]`, `![b, P 2, P 3, a]`, and
`![b, a, P 5, P 0]`. -/
theorem polyParity_six_four_quads_xor {P : Fin 6 → ℂ} {a b z : ℂ} :
    polyParity P z =
      xor (polyParity ![P 0, P 1, P 2, b] z)
        (xor (polyParity ![P 3, P 4, P 5, a] z)
          (xor (polyParity ![b, P 2, P 3, a] z) (polyParity ![b, a, P 5, P 0] z))) := by
  classical
  have hrot4 : finRotate 4 0 = 1 ∧ finRotate 4 1 = 2 ∧ finRotate 4 2 = 3 ∧ finRotate 4 3 = 0 := by
    decide
  have hrot6 : finRotate 6 0 = 1 ∧ finRotate 6 1 = 2 ∧ finRotate 6 2 = 3 ∧ finRotate 6 3 = 4 ∧
      finRotate 6 4 = 5 ∧ finRotate 6 5 = 0 := by decide
  rw [← Bool.add_eq_xor, ← Bool.add_eq_xor, ← Bool.add_eq_xor]
  simp only [polyParity_eq_rayParity, rayParity, polyStart_eq, polyEnd_eq, Fin.sum_univ_six,
    Fin.sum_univ_four,
    hrot4.1, hrot4.2.1, hrot4.2.2.1, hrot4.2.2.2,
    hrot6.1, hrot6.2.1, hrot6.2.2.1, hrot6.2.2.2.1, hrot6.2.2.2.2.1, hrot6.2.2.2.2.2,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    rayCrosses_reverse b (P 0) z, rayCrosses_reverse (P 2) b z,
    rayCrosses_reverse a (P 3) z, rayCrosses_reverse (P 5) a z, rayCrosses_reverse b a z]
  exact (by decide : ∀ e0 e1 e2 e3 e4 e5 g0 g2 g3 g5 gab : Bool,
    e0 + e1 + e2 + e3 + e4 + e5 =
      (e0 + e1 + g2 + g0) + ((e3 + e4 + g5 + g3) + ((g2 + e2 + g3 + gab) + (gab + g5 + e5 + g0))))
    _ _ _ _ _ _ _ _ _ _ _

/-- **CCW `5`-gon interior killer**: at most `3` pairs `(i, u)` can enter a CCW `5`-cycle. -/
theorem not_four_edges_into_ccw_five_cycle [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    {Q : Fin 5 → V} (hQ_adj : ∀ i : Fin 5, G.Adj (Q i) (Q (finRotate 5 i)))
    (hQ_ccw : IsCCWSimplePolygon (ν ∘ Q))
    (hQ_hd : IsHeightDistinctCCW ((fun v ↦ ξ * ν v) ∘ Q))
    (S : Finset (Fin 5 × V)) (hS4 : 4 ≤ S.card)
    (hS : ∀ p ∈ S, p.2 ∉ Set.range Q ∧
      polyParity ((fun v ↦ ξ * ν v) ∘ Q) (ξ * ν p.2) = true ∧ G.Adj (Q p.1) p.2) :
    False := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let ν' : V → ℂ := fun v ↦ ξ * ν v
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have hobs := obs_inner_degree_cycle hD ht (by omega) hQ_adj hQ_ccw
  let E : Finset (Fin 5 × V) := Finset.univ.filter fun p : Fin 5 × V ↦
    p.2 ∉ Set.range Q ∧ polyParity (ν' ∘ Q) (ν' p.2) = true ∧ G.Adj (Q p.1) p.2
  have hge4 : 4 ≤ E.card := hS4.trans (Finset.card_le_card fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS p hp⟩)
  have hfib : E.card = ∑ i : Fin 5, (Finset.univ.filter fun u : V ↦
      u ∉ Set.range Q ∧ polyParity (ν' ∘ Q) (ν' u) = true ∧ G.Adj (Q i) u).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] using hp
    · intro a _ b _ h; obtain ⟨h1', h2'⟩ := Sigma.ext_iff.mp h; exact Prod.ext h1' (eq_of_heq h2')
    · intro ⟨i, u⟩ hu; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        true_and] at hu
      exact ⟨(i, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
  have hle_sum : ∑ i : Fin 5, (Finset.univ.filter fun u : V ↦
      u ∉ Set.range Q ∧ polyParity (ν' ∘ Q) (ν' u) = true ∧ G.Adj (Q i) u).card ≤
      ∑ i : Fin 5, innerDegree G ν Q i := by
    refine Finset.sum_le_sum fun i _ ↦ card_le_innerDegree _ fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨hnot, hpar, hadj⟩ := hu
    have hu_im : (ν' u).im ≠ (ν' (Q i)).im := hinj_im.ne hadj.ne.symm
    have hsbtw' := (polyParity_eq_true_iff_sbtw_of_adj hP' hQ_adj hQ_hd hnot hadj hu_im).mp hpar
    have hne1 : ν (Q (finRotate 5 i)) - ν (Q i) ≠ 0 := hQ_ccw.1.edge_vec_ne_zero i
    have hne2 : ν u - ν (Q i) ≠ 0 := sub_ne_zero.mpr (hD.1.ne hadj.ne.symm)
    have hne3 : ν (Q ((finRotate 5).symm i)) - ν (Q i) ≠ 0 := hQ_ccw.1.prev_vec_ne_zero i
    have hsbtw : sbtw ((ν (Q (finRotate 5 i)) - ν (Q i)).arg : Real.Angle)
        ((ν u - ν (Q i)).arg : Real.Angle)
        ((ν (Q ((finRotate 5).symm i)) - ν (Q i)).arg : Real.Angle) :=
      (sbtw_arg_mul_left hξ hne1 hne2 hne3).mp (by simpa only [ν', mul_sub] using hsbtw')
    exact ⟨hadj, fun h ↦ hnot ⟨finRotate 5 i, h.symm⟩,
      fun h ↦ hnot ⟨(finRotate 5).symm i, h.symm⟩, hsbtw⟩
  omega

/-- **Unoriented `5`-gon interior killer**: at most `3` edges can enter the interior of ANY simple
`5`-cycle `Q` in a plane drawing with `TAR > 60°`. -/
theorem not_four_edges_into_five_cycle [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {Q : Fin 5 → V} (hQ_inj : Injective Q)
    (hQ_adj : ∀ i : Fin 5, G.Adj (Q i) (Q (finRotate 5 i)))
    (S : Finset (Fin 5 × V)) (hS4 : 4 ≤ S.card)
    (hS : ∀ p ∈ S, p.2 ∉ Set.range Q ∧
      polyParity ((fun v ↦ ξ * ν v) ∘ Q) (ξ * ν p.2) = true ∧ G.Adj (Q p.1) p.2) :
    False := by
  classical
  have hsimple := cycle_isSimplePolygon hP (by omega) hQ_inj hQ_adj
  rcases simplePolygon_ccw_or_rev hsimple with hccw | hccw
  · exact not_four_edges_into_ccw_five_cycle hP ht hξ hP' hinj_im hQ_adj hccw
      (isHeightDistinctCCW_of_ccw_mul_left hξ hccw hinj_im hmono) S hS4 hS
  · let Q' : Fin 5 → V := Q ∘ finRev 5
    have hfinRev5_inv : ∀ i : Fin 5, finRev 5 (finRev 5 i) = i := by intro i; fin_cases i <;> decide
    have hQ'_adj : ∀ i : Fin 5, G.Adj (Q' i) (Q' (finRotate 5 i)) := fun i ↦ by
      simp only [Q', Function.comp_apply, finRev_rotate (p := 5) (by omega)]
      have h := hQ_adj ((finRotate 5).symm (finRev 5 i))
      rw [Equiv.apply_symm_apply] at h; exact h.symm
    have hpar : ∀ z : ℂ, polyParity ((fun v ↦ ξ * ν v) ∘ Q') z =
        polyParity ((fun v ↦ ξ * ν v) ∘ Q) z := fun z ↦
      polyParity_comp_finRev (by omega) ((fun v ↦ ξ * ν v) ∘ Q) z
    have hrange : Set.range Q' = Set.range Q := by
      ext x; simp only [Set.mem_range, Q', Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨finRev 5 i, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨finRev 5 i, by rw [hfinRev5_inv]; exact hi⟩⟩
    let S' : Finset (Fin 5 × V) := S.image fun p ↦ (finRev 5 p.1, p.2)
    have hS'_card : S'.card = S.card := Finset.card_image_of_injective _ fun a b h ↦
      Prod.ext ((finRev 5).injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
    refine not_four_edges_into_ccw_five_cycle hP ht hξ hP' hinj_im hQ'_adj hccw
      (isHeightDistinctCCW_of_ccw_mul_left hξ hccw hinj_im hmono) S' (hS'_card.symm ▸ hS4) ?_
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hq' := hS q hq
    refine ⟨hrange ▸ hq'.1, (hpar _).trans hq'.2.1, ?_⟩
    simpa only [Q', Function.comp_apply, hfinRev5_inv] using hq'.2.2

/-- Local right-half-plane `cross2D` positivity from `sbtw`. -/
private theorem cross2D_pos_of_right_half_sbtw' {a b c : ℂ}
    (ha : 0 < a.re ∨ (a.re = 0 ∧ 0 < a.im))
    (hb : 0 < b.re ∨ (b.re = 0 ∧ 0 < b.im))
    (hc : 0 < c.re ∨ (c.re = 0 ∧ 0 < c.im))
    (hcross_ac : 0 < cross2D a c)
    (hs : sbtw (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle)) :
    0 < cross2D a b ∧ 0 < cross2D b c := by
  have ha0 : a ≠ 0 := fun h ↦ by subst h; simp at ha
  have hb0 : b ≠ 0 := fun h ↦ by subst h; simp at hb
  have hc0 : c ≠ 0 := fun h ↦ by subst h; simp at hc
  have hrange : ∀ z : ℂ, (0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)) →
      -(Real.pi / 2) < z.arg ∧ z.arg ≤ Real.pi / 2 := fun z hz ↦ by
    rcases hz with hre | ⟨hre, him⟩
    · exact ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre),
        (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)).le⟩
    · rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, him⟩]
      exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hcross_sin : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
      cross2D x y = ‖x‖ * ‖y‖ * Real.sin (y.arg - x.arg) := fun x y hx hy ↦ by
    have hx1 := Complex.cos_arg hx; have hx2 := Complex.sin_arg x
    have hy1 := Complex.cos_arg hy; have hy2 := Complex.sin_arg y
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    simp only [cross2D_eq_re_im]
    rw [Real.sin_sub,
      show x.re = ‖x‖ * Real.cos x.arg by field_simp [hnx] at hx1; linarith,
      show x.im = ‖x‖ * Real.sin x.arg by field_simp [hnx] at hx2; linarith,
      show y.re = ‖y‖ * Real.cos y.arg by field_simp [hny] at hy1; linarith,
      show y.im = ‖y‖ * Real.sin y.arg by field_simp [hny] at hy2; linarith]
    ring
  have hra := hrange a ha; have hrb := hrange b hb; have hrc := hrange c hc
  have hac_lt : a.arg < c.arg := by
    rw [hcross_sin a c ha0 hc0] at hcross_ac
    have hpos : 0 < ‖a‖ * ‖c‖ := mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr hc0)
    have hsin_pos : 0 < Real.sin (c.arg - a.arg) := by nlinarith
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, sub_self, Real.sin_zero] at hsin_pos; exact lt_irrefl 0 hsin_pos
    · have h1 : 0 < a.arg - c.arg := by linarith
      have h2 : a.arg - c.arg < Real.pi := by linarith
      have hs' := Real.sin_pos_of_pos_of_lt_pi h1 h2
      rw [show a.arg - c.arg = -(c.arg - a.arg) by ring, Real.sin_neg] at hs'
      linarith
  have hab_lt : a.arg < b.arg ∧ b.arg < c.arg := by
    have hne_ab : a.arg ≠ b.arg := fun h ↦ by
      have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      rw [← h] at hs; exact hs.2 btw_rfl_right
    have hne_bc : b.arg ≠ c.arg := fun h ↦ by
      have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      rw [h] at hs; exact hs.2 btw_rfl_left
    have haI : a.arg ∈ Ioo (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi) :=
      ⟨hra.1, by linarith [Real.pi_pos, hra.2]⟩
    have hbI : b.arg ∈ Ioo (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi) :=
      ⟨hrb.1, by linarith [Real.pi_pos, hrb.2]⟩
    have hcI : c.arg ∈ Ioo (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi) :=
      ⟨hrc.1, by linarith [Real.pi_pos, hrc.2]⟩
    rcases (sbtw_angle_iff_cyclic_lt haI hbI hcI hne_ab hne_bc hac_lt.ne).mp hs with
      h | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h
    · linarith
    · linarith
  constructor
  · rw [hcross_sin a b ha0 hb0]
    exact mul_pos (mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr hb0))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · rw [hcross_sin b c hb0 hc0]
    exact mul_pos (mul_pos (norm_pos_iff.mpr hb0) (norm_pos_iff.mpr hc0))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- **General Enclosing-Subcycle Orientation & Non-Enclosure Theorem**:
Let `Q : Fin p → V` (`p ≥ 4`) be ANY enclosing CCW simple cycle of a plane drawing `(G, ν)`
(meaning every `v ∉ Set.range Q` satisfies `polyParity (ν' ∘ Q) (ν' v) = true`, and every non-cycle
neighbor of `Q i` lies strictly in the CCW interior sector of `Q` at `Q i`), and let `R : Fin q → V`
(`q ≥ 3`) be an arc-respecting simple subcycle of `G` whose complementary arc contains `Q k₀`.
Then **BOTH** `IsCCWSimplePolygon (ν ∘ R)` **AND** `polyParity (ν' ∘ R) (ν' (Q k₀)) = false`! -/
theorem enclosing_subcycle_isCCW_and_polyParity_false [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {p : ℕ} (hp : 4 ≤ p) {Q : Fin p → V}
    (hQ_adj : ∀ i : Fin p, G.Adj (Q i) (Q (finRotate p i)))
    (hQ_ccw : IsCCWSimplePolygon (ν ∘ Q))
    (hQ_enc : ∀ v : V, v ∉ Set.range Q →
      polyParity ((fun w ↦ ξ * ν w) ∘ Q) (ξ * ν v) = true)
    (hQ_int : ∀ (i : Fin p) (u : V), G.Adj (Q i) u →
      u ≠ Q (finRotate p i) → u ≠ Q ((finRotate p).symm i) →
      sbtw ((ν (Q (finRotate p i)) - ν (Q i)).arg : Real.Angle)
        ((ν u - ν (Q i)).arg : Real.Angle)
        ((ν (Q ((finRotate p).symm i)) - ν (Q i)).arg : Real.Angle))
    {q : ℕ} (hq : 3 ≤ q) {R : Fin q → V} (hR_inj : Injective R)
    (hR_adj : ∀ j : Fin q, G.Adj (R j) (R (finRotate q j)))
    (hmatch : ∀ (j : Fin q) (i : Fin p), R j = Q i →
      R (finRotate q j) = Q (finRotate p i) ∨
      R ((finRotate q).symm j) = Q ((finRotate p).symm i))
    {k₀ : Fin p}
    (harc : ∀ r : Fin p, Q r ∉ Set.range R →
      ∃ w : G.Walk (Q r) (Q k₀), ∀ x ∈ w.support, x ∉ Set.range R)
    (hbdry : ∃ (j₀ : Fin q) (i₀ : Fin p),
      R j₀ = Q i₀ ∧ Q (finRotate p i₀) ∉ Set.range R ∧
      R (finRotate q j₀) ≠ Q (finRotate p i₀) ∧
      R ((finRotate q).symm j₀) = Q ((finRotate p).symm i₀)) :
    IsCCWSimplePolygon (ν ∘ R) ∧
      polyParity ((fun w ↦ ξ * ν w) ∘ R) (ξ * ν (Q k₀)) = false := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let ν' : V → ℂ := fun w ↦ ξ * ν w
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have hneV : (Finset.univ : Finset V).Nonempty := ⟨Q ⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨v_min, _, hv_min⟩ := Finset.exists_min_image Finset.univ (fun x ↦ lexCoord (ν x)) hneV
  have hv_min_all : ∀ x : V, lexCoord (ν v_min) ≤ lexCoord (ν x) := fun x ↦
    hv_min x (Finset.mem_univ x)
  have hv_min_on_Q : v_min ∈ Set.range Q := by
    by_contra hnot
    have htrue := hQ_enc v_min hnot
    have hfalse : polyParity (ν' ∘ Q) (ν' v_min) = false :=
      polyParity_eq_false_of_im_lt fun i ↦ hmono v_min (Q i) <|
        lt_of_le_of_ne (hv_min_all (Q i))
          (lexCoord_injective.ne (hD.1.ne fun h ↦ hnot ⟨i, h.symm⟩))
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  obtain ⟨i_min, hi_min⟩ := hv_min_on_Q
  obtain ⟨j₀, i₀, hR0, hnot1, hne1, hprev0⟩ := hbdry
  by_cases hmin_in_R : v_min ∈ Set.range R
  · obtain ⟨j_min, hj_min⟩ := hmin_in_R
    have hR_ccw : IsCCWSimplePolygon (ν ∘ R) := by
      refine ⟨cycle_isSimplePolygon hP hq hR_inj hR_adj, fun j₁ hj₁ ↦ ?_⟩
      have hj_eq : j_min = j₁ := hR_inj (hD.1 (lexCoord_injective
        (le_antisymm (hv_min_all (R j₁) |> fun h ↦ by rwa [← hj_min] at h) (hj₁ j_min))))
      subst hj_eq
      have hR_eq_Q : R j_min = Q i_min := hj_min.trans hi_min.symm
      have hright : ∀ u : V, u ≠ Q i_min →
          0 < (ν u - ν (Q i_min)).re ∨
            ((ν u - ν (Q i_min)).re = 0 ∧ 0 < (ν u - ν (Q i_min)).im) := by
        intro u hu
        have hlt : lexCoord (ν (Q i_min)) < lexCoord (ν u) :=
          lt_of_le_of_ne (hi_min ▸ hv_min_all u) (lexCoord_injective.ne (hD.1.ne hu.symm))
        rcases Prod.Lex.lt_iff.mp hlt with hre | ⟨hre, him⟩
        · simp only [ofLex_lexCoord] at hre; exact Or.inl (sub_pos.mpr hre)
        · simp only [ofLex_lexCoord] at hre him
          exact Or.inr ⟨sub_eq_zero.mpr hre.symm, sub_pos.mpr him⟩
      have hcr_Q : 0 < cross2D (ν (Q (finRotate p i_min)) - ν (Q i_min))
          (ν (Q ((finRotate p).symm i_min)) - ν (Q i_min)) :=
        hQ_ccw.2 i_min fun r ↦ by
          change lexCoord (ν (Q i_min)) ≤ lexCoord (ν (Q r))
          rw [hi_min]; exact hv_min_all (Q r)
      have ha_r := hright _ (hQ_adj i_min).ne.symm
      have hc_r := hright _ (by
        have h := hQ_adj ((finRotate p).symm i_min); rw [Equiv.apply_symm_apply] at h; exact h.ne)
      simp only [Function.comp_apply]
      rw [hR_eq_Q]
      rcases hmatch j_min i_min hR_eq_Q with hnext | hprev
      · rw [hnext]
        by_cases hp_eq : R ((finRotate q).symm j_min) = Q ((finRotate p).symm i_min)
        · rw [hp_eq]; exact hcr_Q
        · have hadj_p : G.Adj (Q i_min) (R ((finRotate q).symm j_min)) := by
            have h := hR_adj ((finRotate q).symm j_min); rw [Equiv.apply_symm_apply, hR_eq_Q] at h
            exact h.symm
          have hne_n : R ((finRotate q).symm j_min) ≠ Q (finRotate p i_min) := fun h ↦
            finRotate_ne_symm hq j_min (hR_inj (hnext.trans h.symm))
          have hs := hQ_int i_min _ hadj_p hne_n hp_eq
          exact (cross2D_pos_of_right_half_sbtw' ha_r (hright _ hadj_p.ne.symm) hc_r hcr_Q hs).1
      · rw [hprev]
        by_cases hn_eq : R (finRotate q j_min) = Q (finRotate p i_min)
        · rw [hn_eq]; exact hcr_Q
        · have hadj_n : G.Adj (Q i_min) (R (finRotate q j_min)) := hR_eq_Q ▸ hR_adj j_min
          have hne_p : R (finRotate q j_min) ≠ Q ((finRotate p).symm i_min) := fun h ↦
            finRotate_ne_symm hq j_min (hR_inj (h.trans hprev.symm))
          have hs := hQ_int i_min _ hadj_n hn_eq hne_p
          exact (cross2D_pos_of_right_half_sbtw' ha_r (hright _ hadj_n.ne.symm) hc_r hcr_Q hs).2
    have hR_hd := isHeightDistinctCCW_of_ccw_mul_left hξ hR_ccw hinj_im hmono
    have hadj01 : G.Adj (R j₀) (Q (finRotate p i₀)) := hR0 ▸ hQ_adj i₀
    have hfalse1 : polyParity (ν' ∘ R) (ν' (Q (finRotate p i₀))) = false := by
      by_contra hne_f
      have htrue1 : polyParity (ν' ∘ R) (ν' (Q (finRotate p i₀))) = true := by
        cases h : polyParity (ν' ∘ R) (ν' (Q (finRotate p i₀))) <;> simp_all
      have hsbtw' := (polyParity_eq_true_iff_sbtw_of_adj hP' hR_adj hR_hd hnot1 hadj01
        (hinj_im.ne hadj01.ne.symm)).mp htrue1
      have hne_a : ν (R (finRotate q j₀)) - ν (R j₀) ≠ 0 := hR_ccw.1.edge_vec_ne_zero j₀
      have hne_b : ν (Q (finRotate p i₀)) - ν (R j₀) ≠ 0 :=
        sub_ne_zero.mpr (hD.1.ne hadj01.ne.symm)
      have hne_c : ν (R ((finRotate q).symm j₀)) - ν (R j₀) ≠ 0 := hR_ccw.1.prev_vec_ne_zero j₀
      have hsbtw := (sbtw_arg_mul_left hξ hne_a hne_b hne_c).mp
        (by simpa only [ν', mul_sub] using hsbtw')
      rw [hR0, hprev0] at hsbtw
      have hadj_r : G.Adj (Q i₀) (R (finRotate q j₀)) := hR0 ▸ hR_adj j₀
      have hne_p : R (finRotate q j₀) ≠ Q ((finRotate p).symm i₀) := fun h ↦
        finRotate_ne_symm hq j₀ (hR_inj (h.trans hprev0.symm))
      have hsbtw_Q := hQ_int i₀ (R (finRotate q j₀)) hadj_r hne1 hne_p
      have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      exact hsbtw_Q.2 (btw_cyclic_right hsbtw.1)
    obtain ⟨w, hw⟩ := harc (finRotate p i₀) hnot1
    exact ⟨hR_ccw, (polyParity_eq_of_walk_disjoint hP' hinj_im hR_adj w hw).symm.trans hfalse1⟩
  · have hfalse_min : polyParity (ν' ∘ R) (ν' (Q i_min)) = false :=
      polyParity_eq_false_of_im_lt fun j ↦ hmono (Q i_min) (R j) <|
        lt_of_le_of_ne (hi_min ▸ hv_min_all (R j))
          (lexCoord_injective.ne (hD.1.ne fun h ↦ hmin_in_R ⟨j, h.symm.trans hi_min⟩))
    obtain ⟨w_min, hw_min⟩ := harc i_min (by rwa [hi_min])
    have hfalse_k0 : polyParity (ν' ∘ R) (ν' (Q k₀)) = false :=
      (polyParity_eq_of_walk_disjoint hP' hinj_im hR_adj w_min hw_min).symm.trans hfalse_min
    refine ⟨?_, hfalse_k0⟩
    have hsimple := cycle_isSimplePolygon hP hq hR_inj hR_adj
    rcases simplePolygon_ccw_or_rev hsimple with hccw | hcw
    · exact hccw
    · exfalso
      obtain ⟨w1, hw1⟩ := harc (finRotate p i₀) hnot1
      have hfalse1 : polyParity (ν' ∘ R) (ν' (Q (finRotate p i₀))) = false :=
        (polyParity_eq_of_walk_disjoint hP' hinj_im hR_adj w1 hw1).trans hfalse_k0
      let R' : Fin q → V := R ∘ finRev q
      have hfinRev_inv : ∀ j : Fin q, finRev q (finRev q j) = j := fun j ↦ (finRev q).left_inv j
      have hR'_adj : ∀ j : Fin q, G.Adj (R' j) (R' (finRotate q j)) := fun j ↦ by
        simp only [R', Function.comp_apply, finRev_rotate hq]
        have h := hR_adj ((finRotate q).symm (finRev q j))
        rw [Equiv.apply_symm_apply] at h; exact h.symm
      have hcw' : IsCCWSimplePolygon (ν ∘ R') := hcw
      have hR'_hd := isHeightDistinctCCW_of_ccw_mul_left hξ hcw' hinj_im hmono
      let j' : Fin q := finRev q j₀
      have hR'_j' : R' j' = Q i₀ := by
        simp only [R', j', Function.comp_apply, hfinRev_inv]; exact hR0
      have hR'_next : R' (finRotate q j') = Q ((finRotate p).symm i₀) := by
        simp only [R', j', Function.comp_apply, finRev_rotate hq, hfinRev_inv]; exact hprev0
      have hR'_prev : R' ((finRotate q).symm j') = R (finRotate q j₀) := by
        have h : finRev q ((finRotate q).symm j') = finRotate q j₀ := by
          have := finRev_rotate hq ((finRotate q).symm j')
          rw [Equiv.apply_symm_apply] at this
          have h2 := congrArg (finRotate q) this
          rw [Equiv.apply_symm_apply] at h2
          have h3 := congrArg (finRev q) h2
          rw [hfinRev_inv, hfinRev_inv] at h3
          -- Wait: compute directly via `finRev_rotate`!
          have hrot : finRev q (finRotate q j₀) = (finRotate q).symm (finRev q j₀) :=
            finRev_rotate hq j₀
          rw [← hrot, hfinRev_inv]
        simp only [R', Function.comp_apply, h]
      have hrange : Set.range R' = Set.range R := by
        ext x; simp only [Set.mem_range, R', Function.comp_apply]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨finRev q j, hj⟩,
          fun ⟨j, hj⟩ ↦ ⟨finRev q j, by rw [hfinRev_inv]; exact hj⟩⟩
      have hadj_r : G.Adj (Q i₀) (R (finRotate q j₀)) := hR0 ▸ hR_adj j₀
      have hne_p : R (finRotate q j₀) ≠ Q ((finRotate p).symm i₀) := fun h ↦
        finRotate_ne_symm hq j₀ (hR_inj (h.trans hprev0.symm))
      have hsbtw_Q := hQ_int i₀ (R (finRotate q j₀)) hadj_r hne1 hne_p
      have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      have hsbtw_R' : sbtw ((ν (R' (finRotate q j')) - ν (R' j')).arg : Real.Angle)
          ((ν (Q (finRotate p i₀)) - ν (R' j')).arg : Real.Angle)
          ((ν (R' ((finRotate q).symm j')) - ν (R' j')).arg : Real.Angle) := by
        rw [hR'_j', hR'_next, hR'_prev]
        exact sbtw_cyclic_right hsbtw_Q
      have hadj01 : G.Adj (R' j') (Q (finRotate p i₀)) := hR'_j' ▸ hQ_adj i₀
      have hne_a : ν (R' (finRotate q j')) - ν (R' j') ≠ 0 := hcw.1.edge_vec_ne_zero j'
      have hne_b : ν (Q (finRotate p i₀)) - ν (R' j') ≠ 0 :=
        sub_ne_zero.mpr (hD.1.ne hadj01.ne.symm)
      have hne_c : ν (R' ((finRotate q).symm j')) - ν (R' j') ≠ 0 := hcw.1.prev_vec_ne_zero j'
      have hsbtw_rot : sbtw ((ν' (R' (finRotate q j')) - ν' (R' j')).arg : Real.Angle)
          ((ν' (Q (finRotate p i₀)) - ν' (R' j')).arg : Real.Angle)
          ((ν' (R' ((finRotate q).symm j')) - ν' (R' j')).arg : Real.Angle) := by
        simpa only [ν', mul_sub] using (sbtw_arg_mul_left hξ hne_a hne_b hne_c).mpr hsbtw_R'
      have htrue' := (polyParity_eq_true_iff_sbtw_of_adj hP' hR'_adj hR'_hd
        (hrange ▸ hnot1) hadj01 (hinj_im.ne hadj01.ne.symm)).mpr hsbtw_rot
      have hpar := polyParity_comp_finRev hq (ν' ∘ R) (ν' (Q (finRotate p i₀)))
      exact Bool.false_ne_true (hfalse1.symm.trans (hpar.symm.trans htrue'))

/-- Interior `sbtw` property automatically follows for any chordless enclosing CCW cycle `Q`. -/
theorem enclosing_chordless_int {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {p : ℕ} (_hp : 4 ≤ p) {Q : Fin p → V} (_hQ_inj : Injective Q)
    (hQ_adj : ∀ i : Fin p, G.Adj (Q i) (Q (finRotate p i)))
    (hQ_ccw : IsCCWSimplePolygon (ν ∘ Q))
    (hQ_enc : ∀ v : V, v ∉ Set.range Q →
      polyParity ((fun w ↦ ξ * ν w) ∘ Q) (ξ * ν v) = true)
    (hQ_nc : ∀ i j : Fin p, G.Adj (Q i) (Q j) →
      j = finRotate p i ∨ j = (finRotate p).symm i)
    (i : Fin p) (u : V) (hadj : G.Adj (Q i) u)
    (hne1 : u ≠ Q (finRotate p i)) (hne2 : u ≠ Q ((finRotate p).symm i)) :
    sbtw ((ν (Q (finRotate p i)) - ν (Q i)).arg : Real.Angle)
      ((ν u - ν (Q i)).arg : Real.Angle)
      ((ν (Q ((finRotate p).symm i)) - ν (Q i)).arg : Real.Angle) := by
  have hu_not : u ∉ Set.range Q := by
    rintro ⟨j, rfl⟩
    rcases hQ_nc i j hadj with rfl | rfl
    · exact hne1 rfl
    · exact hne2 rfl
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have hQ_hd := isHeightDistinctCCW_of_ccw_mul_left hξ hQ_ccw hinj_im hmono
  have hsbtw' := (polyParity_eq_true_iff_sbtw_of_adj hP' hQ_adj hQ_hd hu_not hadj
    (hinj_im.ne hadj.ne.symm)).mp (hQ_enc u hu_not)
  have h1 : ν (Q (finRotate p i)) - ν (Q i) ≠ 0 := hQ_ccw.1.edge_vec_ne_zero i
  have h2 : ν u - ν (Q i) ≠ 0 := sub_ne_zero.mpr (hD.1.ne hadj.ne.symm)
  have h3 : ν (Q ((finRotate p).symm i)) - ν (Q i) ≠ 0 := hQ_ccw.1.prev_vec_ne_zero i
  exact (sbtw_arg_mul_left hξ h1 h2 h3).mp (by simpa only [mul_sub] using hsbtw')

end EnclosingCycleSeparation

section InnerP3Classification

variable {V : Type*}

/-- Helper: in a triangle-free graph, if `w` has at least `3` neighbors on a `6`-cycle `Q`, then its
neighbor set on `Q` is `{0, 2, 4}` or `{1, 3, 5}` (up to rotating by `0` or `1`, `Q 0, Q 2, Q 4`
are all adjacent to `w`). -/
theorem six_cycle_three_neighbors_alt {G : SimpleGraph V} [DecidableRel G.Adj] {Q : Fin 6 → V}
    (hQ_adj : ∀ i : Fin 6, G.Adj (Q i) (Q (finRotate 6 i)))
    (hcf : G.CliqueFree 3) {w : V}
    (h3 : 3 ≤ (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) w).card) :
    (∀ i : Fin 6, G.Adj (Q i) w ↔ i = 0 ∨ i = 2 ∨ i = 4) ∨
    (∀ i : Fin 6, G.Adj (Q i) w ↔ i = 1 ∨ i = 3 ∨ i = 5) := by
  classical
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
  have hno_adj : ∀ i : Fin 6, ¬ (G.Adj (Q i) w ∧ G.Adj (Q (finRotate 6 i)) w) := fun i ⟨h1, h2⟩ ↦
    hno_tri _ _ _ (hQ_adj i) h2 h1
  let A : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) w
  have hA3 : 3 ≤ A.card := h3
  have hpair : ∀ i : Fin 6, ¬ (i ∈ A ∧ finRotate 6 i ∈ A) := fun i ⟨h1, h2⟩ ↦
    hno_adj i ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have h01 : ¬ ((0 : Fin 6) ∈ A ∧ (1 : Fin 6) ∈ A) := hpair 0
  have h12 : ¬ ((1 : Fin 6) ∈ A ∧ (2 : Fin 6) ∈ A) := hpair 1
  have h23 : ¬ ((2 : Fin 6) ∈ A ∧ (3 : Fin 6) ∈ A) := hpair 2
  have h34 : ¬ ((3 : Fin 6) ∈ A ∧ (4 : Fin 6) ∈ A) := hpair 3
  have h45 : ¬ ((4 : Fin 6) ∈ A ∧ (5 : Fin 6) ∈ A) := hpair 4
  have h50 : ¬ ((5 : Fin 6) ∈ A ∧ (0 : Fin 6) ∈ A) := hpair 5
  have hpair_le : ∀ i j : Fin 6, ¬ (i ∈ A ∧ j ∈ A) →
      (if i ∈ A then 1 else 0) + (if j ∈ A then 1 else 0) ≤ 1 := by
    intro i j h
    split_ifs with hi hj
    · exact (h ⟨hi, hj⟩).elim
    · omega
    · omega
    · omega
  have hcard_eq : A.card =
      (if (0 : Fin 6) ∈ A then 1 else 0) + (if (1 : Fin 6) ∈ A then 1 else 0) +
      (if (2 : Fin 6) ∈ A then 1 else 0) + (if (3 : Fin 6) ∈ A then 1 else 0) +
      (if (4 : Fin 6) ∈ A then 1 else 0) + (if (5 : Fin 6) ∈ A then 1 else 0) := by
    have h1 : A.card = ∑ i : Fin 6, if i ∈ A then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, Fin.sum_univ_six]
  have hle12 := hpair_le 1 2 h12
  have hle23 := hpair_le 2 3 h23
  have hle34 := hpair_le 3 4 h34
  have hle45 := hpair_le 4 5 h45
  by_cases h0 : (0 : Fin 6) ∈ A
  · left
    have h1 : (1 : Fin 6) ∉ A := fun h ↦ h01 ⟨h0, h⟩
    have h5 : (5 : Fin 6) ∉ A := fun h ↦ h50 ⟨h, h0⟩
    have h2 : (2 : Fin 6) ∈ A := by
      by_contra h2
      have : A.card ≤ 2 := by
        rw [hcard_eq]; simp only [h0, h1, h2, h5, ↓reduceIte]; omega
      omega
    have h3' : (3 : Fin 6) ∉ A := fun h ↦ h23 ⟨h2, h⟩
    have h4 : (4 : Fin 6) ∈ A := by
      by_contra h4
      have : A.card ≤ 2 := by
        rw [hcard_eq]; simp only [h0, h1, h2, h3', h4, h5, ↓reduceIte]; omega
      omega
    intro i; fin_cases i
    all_goals simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1 h2 h3' h4 h5 ⊢
    all_goals first | exact ⟨fun _ ↦ by decide, fun _ ↦ by assumption⟩
                    | exact ⟨fun h ↦ absurd h (by assumption), fun h ↦ absurd h (by decide)⟩
  · right
    have h1 : (1 : Fin 6) ∈ A := by
      by_contra h1
      have : A.card ≤ 2 := by
        rw [hcard_eq]; simp only [h0, h1, ↓reduceIte]; omega
      omega
    have h2 : (2 : Fin 6) ∉ A := fun h ↦ h12 ⟨h1, h⟩
    have h3' : (3 : Fin 6) ∈ A := by
      by_contra h3'
      have : A.card ≤ 2 := by
        rw [hcard_eq]; simp only [h0, h1, h2, h3', ↓reduceIte]; omega
      omega
    have h4 : (4 : Fin 6) ∉ A := fun h ↦ h34 ⟨h3', h⟩
    have h5 : (5 : Fin 6) ∈ A := by
      by_contra h5
      have : A.card ≤ 2 := by
        rw [hcard_eq]; simp only [h0, h1, h2, h3', h4, h5, ↓reduceIte]; omega
      omega
    intro i; fin_cases i
    all_goals simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1 h2 h3' h4 h5 ⊢
    all_goals first | exact ⟨fun _ ↦ by decide, fun _ ↦ by assumption⟩
                    | exact ⟨fun h ↦ absurd h (by assumption), fun h ↦ absurd h (by decide)⟩

private theorem walk_nil_avoid {G : SimpleGraph V} {S : Set V} {a : V} (ha : a ∉ S) :
    ∃ p : G.Walk a a, ∀ x ∈ p.support, x ∉ S :=
  ⟨.nil, fun x hx ↦ by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; rwa [hx]⟩

private theorem walk_edge_avoid {G : SimpleGraph V} {S : Set V} {a b : V} (hab : G.Adj a b)
    (ha : a ∉ S) (hb : b ∉ S) : ∃ p : G.Walk a b, ∀ x ∈ p.support, x ∉ S :=
  ⟨.cons hab .nil, fun x hx ↦ by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption⟩

private theorem walk_two_avoid {G : SimpleGraph V} {S : Set V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) :
    ∃ p : G.Walk a c, ∀ x ∈ p.support, x ∉ S :=
  ⟨.cons hab (.cons hbc .nil), fun x hx ↦ by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption⟩

/-- Helper for the 3-quad star partition of a chordless enclosing CCW `6`-cycle `Q` by an interior
vertex `w` adjacent to `Q 0, Q 2, Q 4`: each of the three `4`-cycles `S₀ = ![w, Q 0, Q 1, Q 2]`,
`S₁ = ![w, Q 2, Q 3, Q 4]`, `S₂ = ![w, Q 4, Q 5, Q 0]` excludes the three opposite vertices of `Q`.
-/
theorem six_star_quad_excludes [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {Q : Fin 6 → V} (hQ_inj : Injective Q)
    (hQ_adj : ∀ i : Fin 6, G.Adj (Q i) (Q (finRotate 6 i)))
    (hQ_ccw : IsCCWSimplePolygon (ν ∘ Q))
    (hQ_enc : ∀ v : V, v ∉ Set.range Q →
      polyParity ((fun u ↦ ξ * ν u) ∘ Q) (ξ * ν v) = true)
    (hQ_nc : ∀ i j : Fin 6, G.Adj (Q i) (Q j) →
      j = finRotate 6 i ∨ j = (finRotate 6).symm i)
    {w : V} (hw_not : w ∉ Set.range Q)
    (hw0 : G.Adj (Q 0) w) (hw2 : G.Adj (Q 2) w) (hw4 : G.Adj (Q 4) w) :
    let ν' : V → ℂ := fun u ↦ ξ * ν u
    (∀ k : Fin 6, k = 3 ∨ k = 4 ∨ k = 5 →
      polyParity (ν' ∘ ![w, Q 0, Q 1, Q 2]) (ν' (Q k)) = false) ∧
    (∀ k : Fin 6, k = 5 ∨ k = 0 ∨ k = 1 →
      polyParity (ν' ∘ ![w, Q 2, Q 3, Q 4]) (ν' (Q k)) = false) ∧
    (∀ k : Fin 6, k = 1 ∨ k = 2 ∨ k = 3 →
      polyParity (ν' ∘ ![w, Q 4, Q 5, Q 0]) (ν' (Q k)) = false) := by
  have hQ_int := enclosing_chordless_int hP hξ hP' hinj_im hmono (by omega) hQ_inj hQ_adj hQ_ccw
    hQ_enc hQ_nc
  have hmk : ∀ (rot : ℕ) (k : Fin 6), (k = 3 ∨ k = 4 ∨ k = 5) →
      let Qr : Fin 6 → V := Q ∘ ⇑(finRotate 6 ^ rot)
      G.Adj (Qr 0) w → G.Adj (Qr 2) w →
      polyParity ((fun u ↦ ξ * ν u) ∘ ![w, Qr 0, Qr 1, Qr 2]) (ξ * ν (Qr k)) = false := by
    intro rot k hk Qr hr0 hr2
    have hQr_inj : Injective Qr := hQ_inj.comp (finRotate 6 ^ rot).injective
    have hQr_adj : ∀ i : Fin 6, G.Adj (Qr i) (Qr (finRotate 6 i)) := fun i ↦ by
      have hcomm : (finRotate 6 ^ rot) (finRotate 6 i) = finRotate 6 ((finRotate 6 ^ rot) i) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
      simpa only [Qr, Function.comp_apply, hcomm] using hQ_adj ((finRotate 6 ^ rot) i)
    have hQr_ccw : IsCCWSimplePolygon (ν ∘ Qr) :=
      isCCWSimplePolygon_comp_finRotate_pow (by omega) hQ_ccw rot
    have hQr_range : Set.range Qr = Set.range Q := by
      ext x; simp only [Set.mem_range, Qr, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨i, hi⟩ ↦ ⟨(finRotate 6 ^ rot).symm i, by
        rw [Equiv.apply_symm_apply]; exact hi⟩⟩
    have hQr_enc : ∀ v : V, v ∉ Set.range Qr →
        polyParity ((fun u ↦ ξ * ν u) ∘ Qr) (ξ * ν v) = true := fun v hv ↦ by
      rw [show (fun u ↦ ξ * ν u) ∘ Qr = ((fun u ↦ ξ * ν u) ∘ Q) ∘ ⇑(finRotate 6 ^ rot) from rfl,
        polyParity_comp_finRotate_pow]
      exact hQ_enc v (hQr_range ▸ hv)
    have hQr_nc : ∀ i j : Fin 6, G.Adj (Qr i) (Qr j) →
        j = finRotate 6 i ∨ j = (finRotate 6).symm i := fun i j hij ↦ by
      have hcomm : ∀ x : Fin 6, (finRotate 6 ^ rot) (finRotate 6 x) =
          finRotate 6 ((finRotate 6 ^ rot) x) := fun x ↦ by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
      rcases hQ_nc _ _ hij with h | h
      · left; exact (finRotate 6 ^ rot).injective (h.trans (hcomm i).symm)
      · right
        apply (finRotate 6 ^ rot).injective; apply (finRotate 6).injective
        rw [h, Equiv.apply_symm_apply, ← hcomm, Equiv.apply_symm_apply]
    have hQr_int := enclosing_chordless_int hP hξ hP' hinj_im hmono (by omega) hQr_inj hQr_adj
      hQr_ccw hQr_enc hQr_nc
    have hw_not_Qr : w ∉ Set.range Qr := hQr_range.symm ▸ hw_not
    let R : Fin 4 → V := ![w, Qr 0, Qr 1, Qr 2]
    have hR_inj : Injective R := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals
        exfalso
        simp only [R, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
        first | exact hw_not_Qr ⟨_, hab.symm⟩ | exact hw_not_Qr ⟨_, hab⟩
              | exact absurd (hQr_inj hab) (by decide)
    have hR_adj : ∀ j : Fin 4, G.Adj (R j) (R (finRotate 4 j)) := fun j ↦ by
      fin_cases j
      · exact hr0.symm
      · exact hQr_adj 0
      · exact hQr_adj 1
      · exact hr2
    have hnot_345 : ∀ r : Fin 6, (r = 3 ∨ r = 4 ∨ r = 5) → Qr r ∉ Set.range R := by
      intro r hr ⟨j, hj⟩
      fin_cases j <;> simp only [R, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
      · exact hw_not_Qr ⟨r, hj.symm⟩
      · rcases hr with rfl | rfl | rfl <;> exact absurd (hQr_inj hj) (by decide)
      · rcases hr with rfl | rfl | rfl <;> exact absurd (hQr_inj hj) (by decide)
      · rcases hr with rfl | rfl | rfl <;> exact absurd (hQr_inj hj) (by decide)
    have hres := enclosing_subcycle_isCCW_and_polyParity_false hP hξ hP' hinj_im hmono (by omega)
      hQr_adj hQr_ccw hQr_enc hQr_int (by omega) hR_inj hR_adj
      (fun j i hji ↦ by
        fin_cases j <;> simp only [R, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hji
        · exact (hw_not_Qr ⟨i, hji.symm⟩).elim
        · have hi0 : i = 0 := (hQr_inj hji).symm; subst hi0; left; rfl
        · have hi1 : i = 1 := (hQr_inj hji).symm; subst hi1; left; rfl
        · have hi2 : i = 2 := (hQr_inj hji).symm; subst hi2; right; rfl)
      (k₀ := k)
      (fun r hr ↦ by
        have hr345 : r = 3 ∨ r = 4 ∨ r = 5 := by
          fin_cases r
          · exact (hr ⟨1, rfl⟩).elim
          · exact (hr ⟨2, rfl⟩).elim
          · exact (hr ⟨3, rfl⟩).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have h34 : G.Adj (Qr 3) (Qr 4) := hQr_adj 3
        have h45 : G.Adj (Qr 4) (Qr 5) := hQr_adj 4
        have hn3 := hnot_345 3 (Or.inl rfl)
        have hn4 := hnot_345 4 (Or.inr (Or.inl rfl))
        have hn5 := hnot_345 5 (Or.inr (Or.inr rfl))
        rcases hr345 with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
        · exact walk_nil_avoid hn3
        · exact walk_edge_avoid h34 hn3 hn4
        · exact walk_two_avoid h34 h45 hn3 hn4 hn5
        · exact walk_edge_avoid h34.symm hn4 hn3
        · exact walk_nil_avoid hn4
        · exact walk_edge_avoid h45 hn4 hn5
        · exact walk_two_avoid h45.symm h34.symm hn5 hn4 hn3
        · exact walk_edge_avoid h45.symm hn5 hn4
        · exact walk_nil_avoid hn5)
      ⟨3, 2, rfl, hnot_345 3 (Or.inl rfl), fun h ↦ hw_not_Qr ⟨3, h.symm⟩, rfl⟩
    exact hres.2
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simpa [pow_zero] using hmk 0 k hk hw0 hw2
  · have h2v : ∀ i : Fin 6, (finRotate 6 ^ 2) i = ![2, 3, 4, 5, 0, 1] i := by decide
    have h0' : G.Adj ((Q ∘ ⇑(finRotate 6 ^ 2)) 0) w := by
      simp only [Function.comp_apply, h2v]; exact hw2
    have h2' : G.Adj ((Q ∘ ⇑(finRotate 6 ^ 2)) 2) w := by
      simp only [Function.comp_apply, h2v]; exact hw4
    rcases hk with rfl | rfl | rfl
    · simpa only [Function.comp_apply, h2v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hmk 2 3 (Or.inl rfl) h0' h2'
    · simpa only [Function.comp_apply, h2v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hmk 2 4 (Or.inr (Or.inl rfl)) h0' h2'
    · simpa only [Function.comp_apply, h2v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hmk 2 5 (Or.inr (Or.inr rfl)) h0' h2'
  · have h4v : ∀ i : Fin 6, (finRotate 6 ^ 4) i = ![4, 5, 0, 1, 2, 3] i := by decide
    have h0' : G.Adj ((Q ∘ ⇑(finRotate 6 ^ 4)) 0) w := by
      simp only [Function.comp_apply, h4v]; exact hw4
    have h2' : G.Adj ((Q ∘ ⇑(finRotate 6 ^ 4)) 2) w := by
      simp only [Function.comp_apply, h4v]; exact hw0
    rcases hk with rfl | rfl | rfl
    · simpa only [Function.comp_apply, h4v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hmk 4 3 (Or.inl rfl) h0' h2'
    · simpa only [Function.comp_apply, h4v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hmk 4 4 (Or.inr (Or.inl rfl)) h0' h2'
    · simpa only [Function.comp_apply, h4v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] using hmk 4 5 (Or.inr (Or.inr rfl)) h0' h2'

/-- **General 3-quad star killer**: inside a chordless enclosing CCW `6`-cycle `Q`, if an interior
vertex `w` is adjacent to `Q 0, Q 2, Q 4`, then NO other interior vertex `v` (`v ∉ range Q, v ≠ w`)
can have a path-connected subset `C ⊆ V \ (range Q ∪ {w})` with `≥ 2` distinct edges from
`range Q ∪ {w}` into `C`! Specifically, if `u₁, u₂ ∉ range Q ∪ {w}` are connected by a walk avoiding
`range Q ∪ {w}`, and `(x₁, u₁) ≠ (x₂, u₂)` with `x₁, x₂ ∈ range Q ∪ {w}`, `G.Adj x₁ u₁`,
`G.Adj x₂ u₂`, then `False`. -/
theorem six_star_kill_two_edges [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (ht : Real.pi / 3 < totalAngularResolution G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {Q : Fin 6 → V} (hQ_inj : Injective Q)
    (hQ_adj : ∀ i : Fin 6, G.Adj (Q i) (Q (finRotate 6 i)))
    (hQ_ccw : IsCCWSimplePolygon (ν ∘ Q))
    (hQ_enc : ∀ v : V, v ∉ Set.range Q →
      polyParity ((fun u ↦ ξ * ν u) ∘ Q) (ξ * ν v) = true)
    (hQ_nc : ∀ i j : Fin 6, G.Adj (Q i) (Q j) →
      j = finRotate 6 i ∨ j = (finRotate 6).symm i)
    {w : V} (hw_not : w ∉ Set.range Q)
    (hw0 : G.Adj (Q 0) w) (hw2 : G.Adj (Q 2) w) (hw4 : G.Adj (Q 4) w)
    {x₁ x₂ u₁ u₂ : V} (hne : (x₁, u₁) ≠ (x₂, u₂))
    (hx₁ : x₁ = w ∨ x₁ ∈ Set.range Q) (hx₂ : x₂ = w ∨ x₂ ∈ Set.range Q)
    (hu₁ : u₁ ∉ Set.range Q ∧ u₁ ≠ w) (hu₂ : u₂ ∉ Set.range Q ∧ u₂ ≠ w)
    (hadj₁ : G.Adj x₁ u₁) (hadj₂ : G.Adj x₂ u₂)
    (wk : G.Walk u₁ u₂) (hwk : ∀ z ∈ wk.support, z ∉ Set.range Q ∧ z ≠ w) :
    False := by
  let ν' : V → ℂ := fun u ↦ ξ * ν u
  obtain ⟨hex0, hex1, hex2⟩ := six_star_quad_excludes hP hξ hP' hinj_im hmono hQ_inj hQ_adj
    hQ_ccw hQ_enc hQ_nc hw_not hw0 hw2 hw4
  let S₀ : Fin 4 → V := ![w, Q 0, Q 1, Q 2]
  let S₁ : Fin 4 → V := ![w, Q 2, Q 3, Q 4]
  let S₂ : Fin 4 → V := ![w, Q 4, Q 5, Q 0]
  have hkill : ∀ (S : Fin 4 → V), Injective S → (∀ j : Fin 4, G.Adj (S j) (S (finRotate 4 j))) →
      S 0 = w →
      (∀ z : V, z ∈ Set.range S → z = w ∨ z ∈ Set.range Q) →
      (∀ i : Fin 6, Q i ∉ Set.range S → polyParity (ν' ∘ S) (ν' (Q i)) = false) →
      polyParity (ν' ∘ S) (ν' u₁) = true → False := by
    intro S hS_inj hS_adj hS0 hS_sub hS_excl hpar1
    have hnot_S : ∀ z : V, z ∉ Set.range Q ∧ z ≠ w → z ∉ Set.range S := fun z ⟨h1, h2⟩ hm ↦ by
      rcases hS_sub z hm with rfl | hQ'
      · exact h2 rfl
      · exact h1 hQ'
    have hu1_not : u₁ ∉ Set.range S := hnot_S u₁ hu₁
    have hu2_not : u₂ ∉ Set.range S := hnot_S u₂ hu₂
    have hpar2 : polyParity (ν' ∘ S) (ν' u₂) = true :=
      (polyParity_eq_of_walk_disjoint hP' hinj_im hS_adj wk
        (fun z hz ↦ hnot_S z (hwk z hz))).symm.trans hpar1
    have hmem_S : ∀ {x u : V}, (x = w ∨ x ∈ Set.range Q) → u ∉ Set.range S →
        polyParity (ν' ∘ S) (ν' u) = true → G.Adj x u → ∃ j : Fin 4, S j = x := by
      intro x u hx hu hpar hadj
      by_contra hnot
      have hx_not : x ∉ Set.range S := fun ⟨j, hj⟩ ↦ hnot ⟨j, hj⟩
      rcases hx with rfl | ⟨i, rfl⟩
      · exact hnot ⟨0, hS0⟩
      · have hfx := hS_excl i hx_not
        have heq := polyParity_eq_of_adj_disjoint hP' hinj_im hS_adj hadj hx_not hu
        exact Bool.false_ne_true (hfx.symm.trans (heq.trans hpar))
    obtain ⟨j₁, hj₁⟩ := hmem_S hx₁ hu1_not hpar1 hadj₁
    obtain ⟨j₂, hj₂⟩ := hmem_S hx₂ hu2_not hpar2 hadj₂
    refine not_two_edges_into_four_cycle hP ht hξ hP' hinj_im hmono hS_inj hS_adj
      (i₁ := j₁) (i₂ := j₂) (u₁ := u₁) (u₂ := u₂)
      (fun h ↦ hne (Prod.ext (by rw [← hj₁, ← hj₂, (Prod.mk.inj h).1]) (Prod.mk.inj h).2))
      ⟨hu1_not, hpar1, hj₁.symm ▸ hadj₁⟩ ⟨hu2_not, hpar2, hj₂.symm ▸ hadj₂⟩
  have hxor := polyParity_six_star_xor (P := ν' ∘ Q) (w := ν' w) (z := ν' u₁)
  have hS0_eq : ![ν' w, (ν' ∘ Q) 0, (ν' ∘ Q) 1, (ν' ∘ Q) 2] = ν' ∘ S₀ := by
    ext k; fin_cases k <;> rfl
  have hS1_eq : ![ν' w, (ν' ∘ Q) 2, (ν' ∘ Q) 3, (ν' ∘ Q) 4] = ν' ∘ S₁ := by
    ext k; fin_cases k <;> rfl
  have hS2_eq : ![ν' w, (ν' ∘ Q) 4, (ν' ∘ Q) 5, (ν' ∘ Q) 0] = ν' ∘ S₂ := by
    ext k; fin_cases k <;> rfl
  rw [hS0_eq, hS1_eq, hS2_eq, hQ_enc u₁ hu₁.1] at hxor
  have hor : polyParity (ν' ∘ S₀) (ν' u₁) = true ∨
      polyParity (ν' ∘ S₁) (ν' u₁) = true ∨ polyParity (ν' ∘ S₂) (ν' u₁) = true := by
    cases h0 : polyParity (ν' ∘ S₀) (ν' u₁) <;>
    cases h1 : polyParity (ν' ∘ S₁) (ν' u₁) <;>
    cases h2 : polyParity (ν' ∘ S₂) (ν' u₁)
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
                    | (rw [h0, h1, h2] at hxor; exact absurd hxor (by decide))
  rcases hor with h0 | h1 | h2
  · refine hkill S₀ (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals
        exfalso
        simp only [S₀, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
        first | exact hw_not ⟨_, hab.symm⟩ | exact hw_not ⟨_, hab⟩
              | exact absurd (hQ_inj hab) (by decide))
      (fun j ↦ by
        fin_cases j
        · exact hw0.symm
        · exact hQ_adj 0
        · exact hQ_adj 1
        · exact hw2)
      rfl (fun z ⟨j, hj⟩ ↦ by
        fin_cases j <;> simp only [S₀, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact Or.inl hj.symm
        · exact Or.inr ⟨_, hj⟩
        · exact Or.inr ⟨_, hj⟩
        · exact Or.inr ⟨_, hj⟩)
      (fun i hi ↦ hex0 i (by
        fin_cases i
        · exact (hi ⟨1, rfl⟩).elim
        · exact (hi ⟨2, rfl⟩).elim
        · exact (hi ⟨3, rfl⟩).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))) h0
  · refine hkill S₁ (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals
        exfalso
        simp only [S₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
        first | exact hw_not ⟨_, hab.symm⟩ | exact hw_not ⟨_, hab⟩
              | exact absurd (hQ_inj hab) (by decide))
      (fun j ↦ by
        fin_cases j
        · exact hw2.symm
        · exact hQ_adj 2
        · exact hQ_adj 3
        · exact hw4)
      rfl (fun z ⟨j, hj⟩ ↦ by
        fin_cases j <;> simp only [S₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact Or.inl hj.symm
        · exact Or.inr ⟨_, hj⟩
        · exact Or.inr ⟨_, hj⟩
        · exact Or.inr ⟨_, hj⟩)
      (fun i hi ↦ hex1 i (by
        fin_cases i
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (hi ⟨1, rfl⟩).elim
        · exact (hi ⟨2, rfl⟩).elim
        · exact (hi ⟨3, rfl⟩).elim
        · exact Or.inl rfl)) h1
  · refine hkill S₂ (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals
        exfalso
        simp only [S₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
        first | exact hw_not ⟨_, hab.symm⟩ | exact hw_not ⟨_, hab⟩
              | exact absurd (hQ_inj hab) (by decide))
      (fun j ↦ by
        fin_cases j
        · exact hw4.symm
        · exact hQ_adj 4
        · exact hQ_adj 5
        · exact hw0)
      rfl (fun z ⟨j, hj⟩ ↦ by
        fin_cases j <;> simp only [S₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
        · exact Or.inl hj.symm
        · exact Or.inr ⟨_, hj⟩
        · exact Or.inr ⟨_, hj⟩
        · exact Or.inr ⟨_, hj⟩)
      (fun i hi ↦ hex2 i (by
        fin_cases i
        · exact (hi ⟨3, rfl⟩).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (hi ⟨1, rfl⟩).elim
        · exact (hi ⟨2, rfl⟩).elim)) h2

/-- Helper: ear split of a chordless enclosing CCW `6`-cycle `Q` by `Q 0 — w — Q 2`:
`Q₁ = ![Q 0, Q 1, Q 2, w]` is CCW and excludes `Q 3, Q 4, Q 5`, and
`Q₂ = ![Q 0, w, Q 2, Q 3, Q 4, Q 5]` is CCW and excludes `Q 1`. -/
theorem six_ear_subcycles [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {Q : Fin 6 → V} (hQ_inj : Injective Q)
    (hQ_adj : ∀ i : Fin 6, G.Adj (Q i) (Q (finRotate 6 i)))
    (hQ_ccw : IsCCWSimplePolygon (ν ∘ Q))
    (hQ_enc : ∀ v : V, v ∉ Set.range Q →
      polyParity ((fun u ↦ ξ * ν u) ∘ Q) (ξ * ν v) = true)
    (hQ_nc : ∀ i j : Fin 6, G.Adj (Q i) (Q j) →
      j = finRotate 6 i ∨ j = (finRotate 6).symm i)
    {w : V} (hw_not : w ∉ Set.range Q)
    (hw0 : G.Adj (Q 0) w) (hw2 : G.Adj (Q 2) w) :
    let ν' : V → ℂ := fun u ↦ ξ * ν u
    IsCCWSimplePolygon (ν ∘ ![Q 0, Q 1, Q 2, w]) ∧
    (∀ k : Fin 6, k = 3 ∨ k = 4 ∨ k = 5 →
      polyParity (ν' ∘ ![Q 0, Q 1, Q 2, w]) (ν' (Q k)) = false) ∧
    IsCCWSimplePolygon (ν ∘ ![Q 0, w, Q 2, Q 3, Q 4, Q 5]) ∧
    polyParity (ν' ∘ ![Q 0, w, Q 2, Q 3, Q 4, Q 5]) (ν' (Q 1)) = false := by
  have hQ_int := enclosing_chordless_int hP hξ hP' hinj_im hmono (by omega) hQ_inj hQ_adj hQ_ccw
    hQ_enc hQ_nc
  let Q₁ : Fin 4 → V := ![Q 0, Q 1, Q 2, w]
  let Q₂ : Fin 6 → V := ![Q 0, w, Q 2, Q 3, Q 4, Q 5]
  have hQ₁_inj : Injective Q₁ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
      first | exact hw_not ⟨_, hab.symm⟩ | exact hw_not ⟨_, hab⟩
            | exact absurd (hQ_inj hab) (by decide)
  have hQ₁_adj : ∀ j : Fin 4, G.Adj (Q₁ j) (Q₁ (finRotate 4 j)) := fun j ↦ by
    fin_cases j
    · exact hQ_adj 0
    · exact hQ_adj 1
    · exact hw2
    · exact hw0.symm
  have hnot_345 : ∀ r : Fin 6, (r = 3 ∨ r = 4 ∨ r = 5) → Q r ∉ Set.range Q₁ := by
    intro r hr ⟨j, hj⟩
    fin_cases j <;> simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · rcases hr with rfl | rfl | rfl <;> exact absurd (hQ_inj hj) (by decide)
    · rcases hr with rfl | rfl | rfl <;> exact absurd (hQ_inj hj) (by decide)
    · rcases hr with rfl | rfl | rfl <;> exact absurd (hQ_inj hj) (by decide)
    · exact hw_not ⟨r, hj.symm⟩
  have h1 : ∀ k : Fin 6, (k = 3 ∨ k = 4 ∨ k = 5) →
      IsCCWSimplePolygon (ν ∘ Q₁) ∧
      polyParity ((fun u ↦ ξ * ν u) ∘ Q₁) (ξ * ν (Q k)) = false := fun k hk ↦
    enclosing_subcycle_isCCW_and_polyParity_false hP hξ hP' hinj_im hmono (by omega)
      hQ_adj hQ_ccw hQ_enc hQ_int (by omega) hQ₁_inj hQ₁_adj
      (fun j i hji ↦ by
        fin_cases j <;> simp only [Q₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hji
        · have hi0 : i = 0 := (hQ_inj hji).symm; subst hi0; left; rfl
        · have hi1 : i = 1 := (hQ_inj hji).symm; subst hi1; left; rfl
        · have hi2 : i = 2 := (hQ_inj hji).symm; subst hi2; right; rfl
        · exact (hw_not ⟨i, hji.symm⟩).elim)
      (k₀ := k)
      (fun r hr ↦ by
        have hr345 : r = 3 ∨ r = 4 ∨ r = 5 := by
          fin_cases r
          · exact (hr ⟨0, rfl⟩).elim
          · exact (hr ⟨1, rfl⟩).elim
          · exact (hr ⟨2, rfl⟩).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have h34 : G.Adj (Q 3) (Q 4) := hQ_adj 3
        have h45 : G.Adj (Q 4) (Q 5) := hQ_adj 4
        have hn3 := hnot_345 3 (Or.inl rfl)
        have hn4 := hnot_345 4 (Or.inr (Or.inl rfl))
        have hn5 := hnot_345 5 (Or.inr (Or.inr rfl))
        rcases hr345 with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
        · exact walk_nil_avoid hn3
        · exact walk_edge_avoid h34 hn3 hn4
        · exact walk_two_avoid h34 h45 hn3 hn4 hn5
        · exact walk_edge_avoid h34.symm hn4 hn3
        · exact walk_nil_avoid hn4
        · exact walk_edge_avoid h45 hn4 hn5
        · exact walk_two_avoid h45.symm h34.symm hn5 hn4 hn3
        · exact walk_edge_avoid h45.symm hn5 hn4
        · exact walk_nil_avoid hn5)
      ⟨2, 2, rfl, hnot_345 3 (Or.inl rfl), fun h ↦ hw_not ⟨3, h.symm⟩, rfl⟩
  have hQ₂_inj : Injective Q₂ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
      first | exact hw_not ⟨_, hab.symm⟩ | exact hw_not ⟨_, hab⟩
            | exact absurd (hQ_inj hab) (by decide)
  have hQ₂_adj : ∀ j : Fin 6, G.Adj (Q₂ j) (Q₂ (finRotate 6 j)) := fun j ↦ by
    fin_cases j
    · exact hw0
    · exact hw2.symm
    · exact hQ_adj 2
    · exact hQ_adj 3
    · exact hQ_adj 4
    · exact hQ_adj 5
  have hnot_1 : Q 1 ∉ Set.range Q₂ := by
    rintro ⟨j, hj⟩
    fin_cases j <;> simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · exact absurd (hQ_inj hj) (by decide)
    · exact hw_not ⟨1, hj.symm⟩
    · exact absurd (hQ_inj hj) (by decide)
    · exact absurd (hQ_inj hj) (by decide)
    · exact absurd (hQ_inj hj) (by decide)
    · exact absurd (hQ_inj hj) (by decide)
  have h2 := enclosing_subcycle_isCCW_and_polyParity_false hP hξ hP' hinj_im hmono (by omega)
    hQ_adj hQ_ccw hQ_enc hQ_int (by omega) hQ₂_inj hQ₂_adj
    (fun j i hji ↦ by
      fin_cases j <;> simp only [Q₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hji
      · have hi0 : i = 0 := (hQ_inj hji).symm; subst hi0; right; rfl
      · exact (hw_not ⟨i, hji.symm⟩).elim
      · have hi2 : i = 2 := (hQ_inj hji).symm; subst hi2; left; rfl
      · have hi3 : i = 3 := (hQ_inj hji).symm; subst hi3; left; rfl
      · have hi4 : i = 4 := (hQ_inj hji).symm; subst hi4; left; rfl
      · have hi5 : i = 5 := (hQ_inj hji).symm; subst hi5; left; rfl)
    (k₀ := 1)
    (fun r hr ↦ by
      have hr1 : r = 1 := by
        fin_cases r
        · exact (hr ⟨0, rfl⟩).elim
        · rfl
        · exact (hr ⟨2, rfl⟩).elim
        · exact (hr ⟨3, rfl⟩).elim
        · exact (hr ⟨4, rfl⟩).elim
        · exact (hr ⟨5, rfl⟩).elim
      subst hr1
      exact ⟨.nil, fun x hx ↦ by
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; rwa [hx]⟩)
    ⟨0, 0, rfl, hnot_1, fun h ↦ hw_not ⟨1, h.symm⟩, rfl⟩
  exact ⟨(h1 3 (Or.inl rfl)).1, fun k hk ↦ (h1 k hk).2, h2.1, h2.2⟩

/-- Helper: opposite `5`-gon split of a chordless enclosing CCW `6`-cycle `Q` by `Q 0 — w — Q 3`:
`P₁ = ![Q 0, Q 1, Q 2, Q 3, w]` excludes `Q 4, Q 5` and `P₂ = ![Q 0, w, Q 3, Q 4, Q 5]` excludes
`Q 1, Q 2`. -/
theorem six_split_five_subcycles [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν)
    {ξ : ℂ} (hξ : ξ ≠ 0) (hP' : IsPlaneStraightLineDrawing G (fun v ↦ ξ * ν v))
    (hinj_im : Injective (fun v : V ↦ (ξ * ν v).im))
    (hmono : ∀ u v : V, lexCoord (ν u) < lexCoord (ν v) → (ξ * ν u).im < (ξ * ν v).im)
    {Q : Fin 6 → V} (hQ_inj : Injective Q)
    (hQ_adj : ∀ i : Fin 6, G.Adj (Q i) (Q (finRotate 6 i)))
    (hQ_ccw : IsCCWSimplePolygon (ν ∘ Q))
    (hQ_enc : ∀ v : V, v ∉ Set.range Q →
      polyParity ((fun u ↦ ξ * ν u) ∘ Q) (ξ * ν v) = true)
    (hQ_nc : ∀ i j : Fin 6, G.Adj (Q i) (Q j) →
      j = finRotate 6 i ∨ j = (finRotate 6).symm i)
    {w : V} (hw_not : w ∉ Set.range Q)
    (hw0 : G.Adj (Q 0) w) (hw3 : G.Adj (Q 3) w) :
    let ν' : V → ℂ := fun u ↦ ξ * ν u
    (∀ k : Fin 6, k = 4 ∨ k = 5 →
      polyParity (ν' ∘ ![Q 0, Q 1, Q 2, Q 3, w]) (ν' (Q k)) = false) ∧
    (∀ k : Fin 6, k = 1 ∨ k = 2 →
      polyParity (ν' ∘ ![Q 0, w, Q 3, Q 4, Q 5]) (ν' (Q k)) = false) := by
  have hQ_int := enclosing_chordless_int hP hξ hP' hinj_im hmono (by omega) hQ_inj hQ_adj hQ_ccw
    hQ_enc hQ_nc
  let P₁ : Fin 5 → V := ![Q 0, Q 1, Q 2, Q 3, w]
  let P₂ : Fin 5 → V := ![Q 0, w, Q 3, Q 4, Q 5]
  have hP₁_inj : Injective P₁ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      simp only [P₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
      first | exact hw_not ⟨_, hab.symm⟩ | exact hw_not ⟨_, hab⟩
            | exact absurd (hQ_inj hab) (by decide)
  have hP₁_adj : ∀ j : Fin 5, G.Adj (P₁ j) (P₁ (finRotate 5 j)) := fun j ↦ by
    fin_cases j
    · exact hQ_adj 0
    · exact hQ_adj 1
    · exact hQ_adj 2
    · exact hw3
    · exact hw0.symm
  have hnot_45 : ∀ r : Fin 6, (r = 4 ∨ r = 5) → Q r ∉ Set.range P₁ := by
    intro r hr ⟨j, hj⟩
    fin_cases j <;> simp only [P₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · rcases hr with rfl | rfl <;> exact absurd (hQ_inj hj) (by decide)
    · rcases hr with rfl | rfl <;> exact absurd (hQ_inj hj) (by decide)
    · rcases hr with rfl | rfl <;> exact absurd (hQ_inj hj) (by decide)
    · rcases hr with rfl | rfl <;> exact absurd (hQ_inj hj) (by decide)
    · exact hw_not ⟨r, hj.symm⟩
  have hP₂_inj : Injective P₂ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      simp only [P₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab
      first | exact hw_not ⟨_, hab.symm⟩ | exact hw_not ⟨_, hab⟩
            | exact absurd (hQ_inj hab) (by decide)
  have hP₂_adj : ∀ j : Fin 5, G.Adj (P₂ j) (P₂ (finRotate 5 j)) := fun j ↦ by
    fin_cases j
    · exact hw0
    · exact hw3.symm
    · exact hQ_adj 3
    · exact hQ_adj 4
    · exact hQ_adj 5
  have hnot_12 : ∀ r : Fin 6, (r = 1 ∨ r = 2) → Q r ∉ Set.range P₂ := by
    intro r hr ⟨j, hj⟩
    fin_cases j <;> simp only [P₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj
    · rcases hr with rfl | rfl <;> exact absurd (hQ_inj hj) (by decide)
    · exact hw_not ⟨r, hj.symm⟩
    · rcases hr with rfl | rfl <;> exact absurd (hQ_inj hj) (by decide)
    · rcases hr with rfl | rfl <;> exact absurd (hQ_inj hj) (by decide)
    · rcases hr with rfl | rfl <;> exact absurd (hQ_inj hj) (by decide)
  constructor
  · intro k hk
    exact (enclosing_subcycle_isCCW_and_polyParity_false hP hξ hP' hinj_im hmono (by omega)
      hQ_adj hQ_ccw hQ_enc hQ_int (by omega) hP₁_inj hP₁_adj
      (fun j i hji ↦ by
        fin_cases j <;> simp only [P₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hji
        · have hi0 : i = 0 := (hQ_inj hji).symm; subst hi0; left; rfl
        · have hi1 : i = 1 := (hQ_inj hji).symm; subst hi1; left; rfl
        · have hi2 : i = 2 := (hQ_inj hji).symm; subst hi2; left; rfl
        · have hi3 : i = 3 := (hQ_inj hji).symm; subst hi3; right; rfl
        · exact (hw_not ⟨i, hji.symm⟩).elim)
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
        have h45 : G.Adj (Q 4) (Q 5) := hQ_adj 4
        have hn4 := hnot_45 4 (Or.inl rfl)
        have hn5 := hnot_45 5 (Or.inr rfl)
        rcases hr45 with rfl | rfl <;> rcases hk with rfl | rfl
        · exact walk_nil_avoid hn4
        · exact walk_edge_avoid h45 hn4 hn5
        · exact walk_edge_avoid h45.symm hn5 hn4
        · exact walk_nil_avoid hn5)
      ⟨3, 3, rfl, hnot_45 4 (Or.inl rfl), fun h ↦ hw_not ⟨4, h.symm⟩, rfl⟩).2
  · intro k hk
    exact (enclosing_subcycle_isCCW_and_polyParity_false hP hξ hP' hinj_im hmono (by omega)
      hQ_adj hQ_ccw hQ_enc hQ_int (by omega) hP₂_inj hP₂_adj
      (fun j i hji ↦ by
        fin_cases j <;> simp only [P₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hji
        · have hi0 : i = 0 := (hQ_inj hji).symm; subst hi0; right; rfl
        · exact (hw_not ⟨i, hji.symm⟩).elim
        · have hi3 : i = 3 := (hQ_inj hji).symm; subst hi3; left; rfl
        · have hi4 : i = 4 := (hQ_inj hji).symm; subst hi4; left; rfl
        · have hi5 : i = 5 := (hQ_inj hji).symm; subst hi5; left; rfl)
      (k₀ := k)
      (fun r hr ↦ by
        have hr12 : r = 1 ∨ r = 2 := by
          fin_cases r
          · exact (hr ⟨0, rfl⟩).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hr ⟨2, rfl⟩).elim
          · exact (hr ⟨3, rfl⟩).elim
          · exact (hr ⟨4, rfl⟩).elim
        have h12 : G.Adj (Q 1) (Q 2) := hQ_adj 1
        have hn1 := hnot_12 1 (Or.inl rfl)
        have hn2 := hnot_12 2 (Or.inr rfl)
        rcases hr12 with rfl | rfl <;> rcases hk with rfl | rfl
        · exact walk_nil_avoid hn1
        · exact walk_edge_avoid h12 hn1 hn2
        · exact walk_edge_avoid h12.symm hn2 hn1
        · exact walk_nil_avoid hn2)
      ⟨0, 0, rfl, hnot_12 1 (Or.inl rfl), fun h ↦ hw_not ⟨1, h.symm⟩, rfl⟩).2

/-- Helper: in a triangle-free graph, any vertex `w` with exactly `2` neighbors on a `6`-cycle `Q`
has neighbors at distance `2` or opposite (`3`) on `Q`. -/
theorem six_cycle_two_neighbors_shape {G : SimpleGraph V} [DecidableRel G.Adj] {Q : Fin 6 → V}
    (hQ_adj : ∀ i : Fin 6, G.Adj (Q i) (Q (finRotate 6 i)))
    (hcf : G.CliqueFree 3) {w : V}
    (h2 : (Finset.univ.filter fun i : Fin 6 ↦ G.Adj (Q i) w).card = 2) :
    ∃ i₀ : Fin 6,
      (∀ k : Fin 6, G.Adj (Q ((finRotate 6 ^ i₀.1) k)) w ↔ k = 0 ∨ k = 2) ∨
      (∀ k : Fin 6, G.Adj (Q ((finRotate 6 ^ i₀.1) k)) w ↔ k = 0 ∨ k = 3) := by
  classical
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
  obtain ⟨i₁, i₂, hne, hset⟩ := Finset.card_eq_two.mp h2
  have hiff : ∀ i : Fin 6, G.Adj (Q i) w ↔ i = i₁ ∨ i = i₂ := fun i ↦ by
    have hm : i ∈ ({i₁, i₂} : Finset (Fin 6)) ↔ i = i₁ ∨ i = i₂ := by simp
    rw [← hm, ← hset]; simp
  have hnonadj : ¬ G.Adj (Q i₁) (Q i₂) := fun h ↦
    hno_tri _ _ _ h ((hiff i₂).mpr (Or.inr rfl)) ((hiff i₁).mpr (Or.inl rfl))
  have hrot : ∃ i₀ : Fin 6,
      ((i₁ = (finRotate 6 ^ i₀.1) 0 ∧ i₂ = (finRotate 6 ^ i₀.1) 2) ∨
       (i₂ = (finRotate 6 ^ i₀.1) 0 ∧ i₁ = (finRotate 6 ^ i₀.1) 2)) ∨
      ((i₁ = (finRotate 6 ^ i₀.1) 0 ∧ i₂ = (finRotate 6 ^ i₀.1) 3) ∨
       (i₂ = (finRotate 6 ^ i₀.1) 0 ∧ i₁ = (finRotate 6 ^ i₀.1) 3)) := by
    fin_cases i₁ <;> fin_cases i₂
    all_goals first
      | exact (hne rfl).elim
      | exact (hnonadj (hQ_adj 0)).elim | exact (hnonadj (hQ_adj 0).symm).elim
      | exact (hnonadj (hQ_adj 1)).elim | exact (hnonadj (hQ_adj 1).symm).elim
      | exact (hnonadj (hQ_adj 2)).elim | exact (hnonadj (hQ_adj 2).symm).elim
      | exact (hnonadj (hQ_adj 3)).elim | exact (hnonadj (hQ_adj 3).symm).elim
      | exact (hnonadj (hQ_adj 4)).elim | exact (hnonadj (hQ_adj 4).symm).elim
      | exact (hnonadj (hQ_adj 5)).elim | exact (hnonadj (hQ_adj 5).symm).elim
      | exact ⟨0, Or.inl (Or.inl (by decide))⟩ | exact ⟨0, Or.inl (Or.inr (by decide))⟩
      | exact ⟨1, Or.inl (Or.inl (by decide))⟩ | exact ⟨1, Or.inl (Or.inr (by decide))⟩
      | exact ⟨2, Or.inl (Or.inl (by decide))⟩ | exact ⟨2, Or.inl (Or.inr (by decide))⟩
      | exact ⟨3, Or.inl (Or.inl (by decide))⟩ | exact ⟨3, Or.inl (Or.inr (by decide))⟩
      | exact ⟨4, Or.inl (Or.inl (by decide))⟩ | exact ⟨4, Or.inl (Or.inr (by decide))⟩
      | exact ⟨5, Or.inl (Or.inl (by decide))⟩ | exact ⟨5, Or.inl (Or.inr (by decide))⟩
      | exact ⟨0, Or.inr (Or.inl (by decide))⟩ | exact ⟨0, Or.inr (Or.inr (by decide))⟩
      | exact ⟨1, Or.inr (Or.inl (by decide))⟩ | exact ⟨1, Or.inr (Or.inr (by decide))⟩
      | exact ⟨2, Or.inr (Or.inl (by decide))⟩ | exact ⟨2, Or.inr (Or.inr (by decide))⟩
  obtain ⟨i₀, hcase⟩ := hrot
  refine ⟨i₀, ?_⟩
  rcases hcase with (⟨h1, h2'⟩ | ⟨h1, h2'⟩) | (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
  · left; intro k; rw [hiff, h1, h2']; fin_cases i₀ <;> fin_cases k <;> decide
  · left; intro k; rw [hiff, h2', h1]; fin_cases i₀ <;> fin_cases k <;> decide
  · right; intro k; rw [hiff, h1, h2']; fin_cases i₀ <;> fin_cases k <;> decide
  · right; intro k; rw [hiff, h2', h1]; fin_cases i₀ <;> fin_cases k <;> decide


end InnerP3Classification

end Papers.arxiv_1908_06504

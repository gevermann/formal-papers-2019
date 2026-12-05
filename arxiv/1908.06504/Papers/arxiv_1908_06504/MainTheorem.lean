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

public import Papers.arxiv_1908_06504.OuterSix

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Lemmas 3–4 and Theorem 1 (`2n - 6` Upper Bound)

Combines Cases 1–4 (`InnerDegree`, `OuterFive`, `OuterSix`, `EulerBound`) to establish **Lemma 3**
(`lemma:2n-6`), **Lemma 4** (Appendix C crossing-vertex obstruction for `E9a`/`E9b`), and
**Theorem 1** (`theorem:2n-6` of `arXiv:1908.06504`): every finite graph on `n ≥ 3` vertices
admitting a straight-line drawing with `TAR > 60°` has at most `2n - 6` edges unless it belongs to
the finite family of exceptions `E0–E9`.

## Main results

- `lemma_two_n_sub_six_detailed`, `lemma_two_n_sub_six`: **Lemma 3** (`lemma:2n-6`).
- `lemma_e9_crossing_tar_le`: **Lemma 4** (Appendix C crossing obstruction on `E9a`/`E9b`).
- `theorem_two_n_sub_six_drawing`, `theorem_two_n_sub_six`: **Theorem 1** (`theorem:2n-6`).
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open scoped Real

section LemmaThreeFourAndTheoremOne

variable {V : Type*}

/-- Detailed form of **Lemma 3** (`lemma:2n-6` of `arXiv:1908.06504`): every connected plane
straight-line drawing on `n ≥ 3` vertices with `TAR > 60°` either satisfies `m + 6 ≤ 2n`, is an
exception in `E1–E8`, or is `E9a`/`E9b` accompanied by an `IsE9CrossingSixGon` witness. -/
theorem lemma_two_n_sub_six_detailed [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected)
    (hn : 3 ≤ Nat.card V) (ht : Real.pi / 3 < totalAngularResolution G ν) :
    G.edgeSet.ncard + 6 ≤ 2 * Nat.card V ∨
    IsConnectedExceptionE1ToE8 G ∨
    ((Nonempty (G ≃g exceptionE9aGraph) ∨ Nonempty (G ≃g exceptionE9bGraph)) ∧
      IsE9CrossingSixGon G ν) := by
  have hD := (isPlaneStraightLineDrawing_iff.mp hP).1
  have he : G.edgeSet.Nonempty := by
    have : Fintype V := Fintype.ofFinite V
    have hgt1 : 1 < Fintype.card V := by rw [← Nat.card_eq_fintype_card]; omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hgt1
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨w⟩ := hconn u v
    cases w with
    | nil => exact (huv rfl).elim
    | cons hadj _ => exact ⟨s(u, _), hadj⟩
  have hk_ge4 : 4 ≤ planeUnboundedCellSize G ν := by
    have h := four_le_unboundedCellSize hD hconn hn ht
    rwa [unboundedCellSize_eq_planeUnboundedCellSize hP] at h
  by_cases hk7 : 7 ≤ planeUnboundedCellSize G ν
  · left; have h1 := lemma_main_plane hP hconn ht; omega
  have hk456 : planeUnboundedCellSize G ν = 4 ∨ planeUnboundedCellSize G ν = 5 ∨
      planeUnboundedCellSize G ν = 6 := by omega
  rcases hk456 with hk4 | hk5 | hk6
  · rcases lemma_outer_four_cases hP hconn hn ht hk4 with
      ⟨hn3, hm2⟩ | ⟨hn4, hm4⟩ |
      ⟨hn5, hm5, c, w, hc_inj, hw_ne, hcov, hc_adj, i₀, hw_i0, hw_u⟩ | h6
    · exact Or.inr (Or.inl (Or.inl (isExceptionE1_of_connected_edges hconn (by omega) (by omega))))
    · exact Or.inr (Or.inl (Or.inr (Or.inl (isExceptionE2_of_card_four_four hn4 hm4
        (cliqueFree_three_of_pi_div_three_lt_tar hD ht)))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
        (isExceptionE3_of_cycle_pendant (cliqueFree_three_of_pi_div_three_lt_tar hD ht) c w
          hc_inj hw_ne hcov hc_adj i₀ hw_i0 hw_u)))))
    · exact Or.inl h6
  · rcases lemma_outer_five_cases hP hconn he ht hk5 with h6 | h4 | h5 | h6e
    · exact Or.inl h6
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6e)))))))
  · rcases lemma_outer_six_cases hP hconn he ht hk6 with h6 | h1 | h3 | h7 | h8a | h8b | h9
    · exact Or.inl h6
    · exact Or.inr (Or.inl (Or.inl h1))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h3))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))))
    · exact Or.inr (Or.inl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8a)))))))))
    · exact Or.inr (Or.inl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8b)))))))))
    · exact Or.inr (Or.inr h9)

/-- **Lemma 3** (`lemma:2n-6` of `arXiv:1908.06504`): every connected plane straight-line drawing
on `n ≥ 3` vertices with `TAR > 60°` has at most `2n - 6` edges or is isomorphic to one of the
connected exception graphs `E1–E9`. -/
theorem lemma_two_n_sub_six [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hP : IsPlaneStraightLineDrawing G ν) (hconn : G.Connected)
    (hn : 3 ≤ Nat.card V) (ht : Real.pi / 3 < totalAngularResolution G ν) :
    G.edgeSet.ncard + 6 ≤ 2 * Nat.card V ∨ IsConnectedExceptionGraph G := by
  rcases lemma_two_n_sub_six_detailed hP hconn hn ht with h6 | h18 | ⟨h9a | h9b, _⟩
  · exact Or.inl h6
  · exact Or.inr (Or.inl h18)
  · exact Or.inr (Or.inr (Or.inl h9a))
  · exact Or.inr (Or.inr (Or.inr h9b))

/-- Helper: `ccwAngle a (-r • a) = Real.pi` for nonzero `a : ℂ` and `0 < r : ℝ`. -/
private theorem ccwAngle_neg_smul {a : ℂ} (ha : a ≠ 0) {r : ℝ} (hr : 0 < r) :
    ccwAngle a (-(r • a)) = Real.pi := by
  have hb : -(r • a) ≠ 0 := neg_ne_zero.mpr (smul_ne_zero hr.ne' ha)
  have harg_b : ((-(r • a)).arg : Real.Angle) = (a.arg : Real.Angle) + (Real.pi : Real.Angle) := by
    rw [Complex.arg_neg_coe_angle (smul_ne_zero hr.ne' ha), Complex.real_smul,
      Complex.arg_real_mul _ hr]
  have hcoe : ((ccwAngle a (-(r • a)) - Real.pi : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, ccwAngle_coe_angle ha hb, harg_b]; abel
  obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hcoe
  rw [zsmul_eq_mul] at hk
  have h1 := ccwAngle_pos a (-(r • a))
  have h2 := ccwAngle_le_two_pi a (-(r • a))
  have hk0 : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith only [hk, h1, h2, this, Real.pi_pos]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith only [hk, h1, h2, this, Real.pi_pos]
  rw [hk0, Int.cast_zero, zero_mul] at hk; linarith

/-- **Lemma 4** (Appendix C of `arXiv:1908.06504`): if `(G, ν)` carries an `IsE9CrossingSixGon`
witness whose degree-`4` vertex `P 0` is a crossing point (two collinear opposite neighbor pairs),
then `totalAngularResolution G ν ≤ Real.pi / 3`. -/
theorem lemma_e9_crossing_tar_le {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν)
    (hW : IsE9CrossingSixGon G ν)
    (hcross : ∀ v₀ : V,
      (∃ a b c d : V, (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
        ∀ x : V, G.Adj v₀ x ↔ x = a ∨ x = b ∨ x = c ∨ x = d) →
      ∃ a₁ b₁ a₂ b₂ : V,
        (a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₂ ≠ b₂) ∧
        (∀ x : V, G.Adj v₀ x ↔ x = a₁ ∨ x = b₁ ∨ x = a₂ ∨ x = b₂) ∧
        ν v₀ ∈ openSegment ℝ (ν a₁) (ν b₁) ∧ ν v₀ ∈ openSegment ℝ (ν a₂) (ν b₂)) :
    totalAngularResolution G ν ≤ Real.pi / 3 := by
  by_contra hlt; push Not at hlt
  obtain ⟨P, u, v, w₂, w₃, w₄, hP_inj, hP_adj, hP_ccw, hP0_deg,
    huv, hu1, hu5, hv1, hv5, hsu, hsv, hw2_adj, hw2_3, hw2_1, hsw2,
    hw3_adj, hw3_4, hw3_2, hsw3, hw4_adj, hw4_5, hw4_3, hsw4⟩ := hW
  have h15 : P 1 ≠ P 5 := hP_inj.ne (by decide)
  obtain ⟨a₁, b₁, a₂, b₂, hdist, hnb4, hseg1, hseg2⟩ :=
    hcross (P 0) ⟨P 1, P 5, u, v, ⟨h15, hu1.symm, hv1.symm, hu5.symm, hv5.symm, huv⟩, hP0_deg⟩
  have hccw_pi : ∀ {x y : V}, x ≠ y → ν (P 0) ∈ openSegment ℝ (ν x) (ν y) →
      ccwAngle (ν x - ν (P 0)) (ν y - ν (P 0)) = Real.pi ∧
      ccwAngle (ν y - ν (P 0)) (ν x - ν (P 0)) = Real.pi := by
    intro x y hxy hseg
    have h1 : ∀ {p q : V}, p ≠ q → ν (P 0) ∈ openSegment ℝ (ν p) (ν q) →
        ccwAngle (ν p - ν (P 0)) (ν q - ν (P 0)) = Real.pi := by
      intro p q hpq hs
      rw [openSegment_eq_image_lineMap] at hs
      obtain ⟨t, ⟨ht0, ht1⟩, htz⟩ := hs
      have hp0 : ν p - ν (P 0) ≠ 0 := by
        intro h; have hzp : ν (P 0) = ν p := (sub_eq_zero.mp h).symm
        rw [hzp, AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul] at htz
        have : (t : ℂ) * (ν q - ν p) = 0 := by push_cast at htz; linear_combination htz
        rcases mul_eq_zero.mp this with ht' | hsub
        · exact ht0.ne' (Complex.ofReal_eq_zero.mp ht')
        · exact hpq (hD.1 (sub_eq_zero.mp hsub).symm)
      have hrel : ν q - ν (P 0) = -(((1 - t) / t) • (ν p - ν (P 0))) := by
        simp only [← htz, AffineMap.lineMap_apply_module, Complex.real_smul]
        have ht0' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        push_cast; field_simp [ht0']; ring
      rw [hrel]
      exact ccwAngle_neg_smul hp0 (div_pos (by linarith) ht0)
    exact ⟨h1 hxy hseg, h1 hxy.symm (openSegment_symm ℝ (ν x) (ν y) ▸ hseg)⟩
  have hpi1 := hccw_pi hdist.1 hseg1
  have hpi2 := hccw_pi hdist.2.2.2.2.2 hseg2
  have hsum := simplePolygon_interiorAngle_sum hP_ccw
  rw [Fin.sum_univ_six] at hsum
  have hrot : finRotate 6 0 = 1 ∧ finRotate 6 1 = 2 ∧ finRotate 6 2 = 3 ∧ finRotate 6 3 = 4 ∧
      finRotate 6 4 = 5 ∧ finRotate 6 5 = 0 := by decide
  have hsrot : (finRotate 6).symm 0 = 5 ∧ (finRotate 6).symm 1 = 0 ∧ (finRotate 6).symm 2 = 1 ∧
      (finRotate 6).symm 3 = 2 ∧ (finRotate 6).symm 4 = 3 ∧ (finRotate 6).symm 5 = 4 := by decide
  simp only [Function.comp_apply, Fin.isValue, hrot.1, hrot.2.1, hrot.2.2.1, hrot.2.2.2.1,
    hrot.2.2.2.2.1, hrot.2.2.2.2.2, hsrot.1, hsrot.2.1, hsrot.2.2.1, hsrot.2.2.2.1,
    hsrot.2.2.2.2.1, hsrot.2.2.2.2.2] at hsum
  have hθ1 : Real.pi / 3 < ccwAngle (ν (P 2) - ν (P 1)) (ν (P 0) - ν (P 1)) :=
    lt_of_lt_of_le (hlt.trans_le (totalAngularResolution_le_incidentAngle (hP_adj 1) (hP_adj 0).symm
      (hP_inj.ne (by decide)))) (angle_le_ccwAngle (hP_ccw.1.edge_vec_ne_zero 1)
      (hP_ccw.1.prev_vec_ne_zero 1))
  have hθ5 : Real.pi / 3 < ccwAngle (ν (P 0) - ν (P 5)) (ν (P 4) - ν (P 5)) :=
    lt_of_lt_of_le (hlt.trans_le (totalAngularResolution_le_incidentAngle (hP_adj 5) (hP_adj 4).symm
      (hP_inj.ne (by decide)))) (angle_le_ccwAngle (hP_ccw.1.edge_vec_ne_zero 5)
      (hP_ccw.1.prev_vec_ne_zero 5))
  have hθ2 : 2 * Real.pi / 3 < ccwAngle (ν (P 3) - ν (P 2)) (ν (P 1) - ν (P 2)) := by
    have he2 : ν (P 3) - ν (P 2) ≠ 0 := hP_ccw.1.edge_vec_ne_zero 2
    have hp2 : ν (P 1) - ν (P 2) ≠ 0 := hP_ccw.1.prev_vec_ne_zero 2
    have hne_w : ν w₂ - ν (P 2) ≠ 0 := sub_ne_zero.mpr (hD.1.ne hw2_adj.ne.symm)
    rw [← ccwAngle_add_of_sbtw he2 hne_w hp2 hsw2]
    have ha1 := lt_of_lt_of_le (hlt.trans_le (totalAngularResolution_le_incidentAngle (hP_adj 2)
      hw2_adj hw2_3.symm)) (angle_le_ccwAngle he2 hne_w)
    have ha2 := lt_of_lt_of_le (hlt.trans_le (totalAngularResolution_le_incidentAngle hw2_adj
      (hP_adj 1).symm hw2_1)) (angle_le_ccwAngle hne_w hp2)
    rw [hrot.2.2.1] at ha1; linarith
  have hθ3 : 2 * Real.pi / 3 < ccwAngle (ν (P 4) - ν (P 3)) (ν (P 2) - ν (P 3)) := by
    have he3 : ν (P 4) - ν (P 3) ≠ 0 := hP_ccw.1.edge_vec_ne_zero 3
    have hp3 : ν (P 2) - ν (P 3) ≠ 0 := hP_ccw.1.prev_vec_ne_zero 3
    have hne_w : ν w₃ - ν (P 3) ≠ 0 := sub_ne_zero.mpr (hD.1.ne hw3_adj.ne.symm)
    rw [← ccwAngle_add_of_sbtw he3 hne_w hp3 hsw3]
    have ha1 := lt_of_lt_of_le (hlt.trans_le (totalAngularResolution_le_incidentAngle (hP_adj 3)
      hw3_adj hw3_4.symm)) (angle_le_ccwAngle he3 hne_w)
    have ha2 := lt_of_lt_of_le (hlt.trans_le (totalAngularResolution_le_incidentAngle hw3_adj
      (hP_adj 2).symm hw3_2)) (angle_le_ccwAngle hne_w hp3)
    rw [hrot.2.2.2.1] at ha1; linarith
  have hθ4 : 2 * Real.pi / 3 < ccwAngle (ν (P 5) - ν (P 4)) (ν (P 3) - ν (P 4)) := by
    have he4 : ν (P 5) - ν (P 4) ≠ 0 := hP_ccw.1.edge_vec_ne_zero 4
    have hp4 : ν (P 3) - ν (P 4) ≠ 0 := hP_ccw.1.prev_vec_ne_zero 4
    have hne_w : ν w₄ - ν (P 4) ≠ 0 := sub_ne_zero.mpr (hD.1.ne hw4_adj.ne.symm)
    rw [← ccwAngle_add_of_sbtw he4 hne_w hp4 hsw4]
    have ha1 := lt_of_lt_of_le (hlt.trans_le (totalAngularResolution_le_incidentAngle (hP_adj 4)
      hw4_adj hw4_5.symm)) (angle_le_ccwAngle he4 hne_w)
    have ha2 := lt_of_lt_of_le (hlt.trans_le (totalAngularResolution_le_incidentAngle hw4_adj
      (hP_adj 3).symm hw4_3)) (angle_le_ccwAngle hne_w hp4)
    rw [hrot.2.2.2.2.1] at ha1; linarith
  have hθ0 : 4 * Real.pi / 3 < ccwAngle (ν (P 1) - ν (P 0)) (ν (P 5) - ν (P 0)) := by
    have hadj_u : G.Adj (P 0) u := (hP0_deg u).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hadj_v : G.Adj (P 0) v := (hP0_deg v).mpr (Or.inr (Or.inr (Or.inr rfl)))
    have hr1 : ν (P 1) - ν (P 0) ≠ 0 := hP_ccw.1.edge_vec_ne_zero 0
    have hr5 : ν (P 5) - ν (P 0) ≠ 0 := hP_ccw.1.prev_vec_ne_zero 0
    have hru : ν u - ν (P 0) ≠ 0 := sub_ne_zero.mpr (hD.1.ne hadj_u.ne.symm)
    have hrv : ν v - ν (P 0) ≠ 0 := sub_ne_zero.mpr (hD.1.ne hadj_v.ne.symm)
    have huv_dir :
        ((ν u - ν (P 0)).arg : Real.Angle) ≠ ((ν v - ν (P 0)).arg : Real.Angle) := by
      intro harg
      have hang := hlt.trans_le (totalAngularResolution_le_incidentAngle hadj_u hadj_v huv)
      have harg_eq : (ν u - ν (P 0)).arg = (ν v - ν (P 0)).arg := by
        have hcoe : (((ν u - ν (P 0)).arg - (ν v - ν (P 0)).arg : ℝ) : Real.Angle) = 0 := by
          rw [Real.Angle.coe_sub, harg, sub_self]
        obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hcoe
        rw [zsmul_eq_mul] at hk
        have hu1' := Complex.neg_pi_lt_arg (ν u - ν (P 0))
        have hu2' := Complex.arg_le_pi (ν u - ν (P 0))
        have hv1' := Complex.neg_pi_lt_arg (ν v - ν (P 0))
        have hv2' := Complex.arg_le_pi (ν v - ν (P 0))
        have hk0 : k = 0 := by
          by_contra hk0
          rcases lt_or_gt_of_ne hk0 with hneg | hpos
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
            nlinarith only [hk, hu1', hu2', hv1', hv2', this, Real.pi_pos]
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
            nlinarith only [hk, hu1', hu2', hv1', hv2', this, Real.pi_pos]
        rw [hk0, Int.cast_zero, zero_mul] at hk; linarith
      have hpos : ∃ r : ℝ, 0 < r ∧ ν u - ν (P 0) = r • (ν v - ν (P 0)) := by
        refine ⟨‖ν u - ν (P 0)‖ / ‖ν v - ν (P 0)‖,
          div_pos (norm_pos_iff.mpr hru) (norm_pos_iff.mpr hrv), ?_⟩
        have h1 := Complex.norm_mul_exp_arg_mul_I (ν u - ν (P 0))
        have h2 := Complex.norm_mul_exp_arg_mul_I (ν v - ν (P 0))
        rw [Complex.real_smul, Complex.ofReal_div]
        have hnv : (‖ν v - ν (P 0)‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hrv)
        calc ν u - ν (P 0) = ↑‖ν u - ν (P 0)‖ * Complex.exp (↑(ν u - ν (P 0)).arg * Complex.I) :=
              h1.symm
          _ = ↑‖ν u - ν (P 0)‖ / ↑‖ν v - ν (P 0)‖ *
                (↑‖ν v - ν (P 0)‖ * Complex.exp (↑(ν u - ν (P 0)).arg * Complex.I)) := by
              field_simp [hnv]
          _ = ↑‖ν u - ν (P 0)‖ / ↑‖ν v - ν (P 0)‖ * (ν v - ν (P 0)) := by rw [harg_eq, h2]
      obtain ⟨r, hr, heq⟩ := hpos
      rw [incidentAngle_eq_angle, heq, InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
        InnerProductGeometry.angle_self hrv] at hang
      linarith [Real.pi_pos]
    have hccw_ne : ccwAngle (ν (P 1) - ν (P 0)) (ν u - ν (P 0)) ≠
        ccwAngle (ν (P 1) - ν (P 0)) (ν v - ν (P 0)) := fun h ↦ by
      apply huv_dir
      have := congrArg (fun x : ℝ ↦ (x : Real.Angle)) h
      rw [ccwAngle_coe_angle hr1 hru, ccwAngle_coe_angle hr1 hrv] at this
      exact sub_left_inj.mp this
    have hmain_ord : ∀ (u' v' : V), G.Adj (P 0) u' → G.Adj (P 0) v' → u' ≠ v' →
        u' ≠ P 1 → u' ≠ P 5 → v' ≠ P 1 → v' ≠ P 5 →
        (∀ x : V, G.Adj (P 0) x ↔ x = P 1 ∨ x = P 5 ∨ x = u' ∨ x = v') →
        sbtw ((ν (P 1) - ν (P 0)).arg : Real.Angle) ((ν u' - ν (P 0)).arg : Real.Angle)
          ((ν (P 5) - ν (P 0)).arg : Real.Angle) →
        sbtw ((ν (P 1) - ν (P 0)).arg : Real.Angle) ((ν v' - ν (P 0)).arg : Real.Angle)
          ((ν (P 5) - ν (P 0)).arg : Real.Angle) →
        ccwAngle (ν (P 1) - ν (P 0)) (ν u' - ν (P 0)) <
          ccwAngle (ν (P 1) - ν (P 0)) (ν v' - ν (P 0)) →
        4 * Real.pi / 3 < ccwAngle (ν (P 1) - ν (P 0)) (ν (P 5) - ν (P 0)) := by
      intro u' v' hau' hav' huv' hu1' hu5' hv1' hv5' hdeg' hsu' hsv' hlt_uv
      have hru' : ν u' - ν (P 0) ≠ 0 := sub_ne_zero.mpr (hD.1.ne hau'.ne.symm)
      have hrv' : ν v' - ν (P 0) ≠ 0 := sub_ne_zero.mpr (hD.1.ne hav'.ne.symm)
      have hadd_u := ccwAngle_add_of_sbtw hr1 hru' hr5 hsu'
      have hadd_v := ccwAngle_add_of_sbtw hr1 hrv' hr5 hsv'
      have hdir_uv :
          ((ν u' - ν (P 0)).arg : Real.Angle) ≠ ((ν v' - ν (P 0)).arg : Real.Angle) := by
        intro h; apply hlt_uv.ne
        have h1 := ccwAngle_coe_angle hr1 hru'; have h2 := ccwAngle_coe_angle hr1 hrv'
        have hcoe : ((ccwAngle (ν (P 1) - ν (P 0)) (ν u' - ν (P 0)) -
            ccwAngle (ν (P 1) - ν (P 0)) (ν v' - ν (P 0)) : ℝ) : Real.Angle) = 0 := by
          rw [Real.Angle.coe_sub, h1, h2, h, sub_self]
        obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hcoe
        rw [zsmul_eq_mul] at hk
        have ha1 := ccwAngle_pos (ν (P 1) - ν (P 0)) (ν u' - ν (P 0))
        have ha2 := ccwAngle_le_two_pi (ν (P 1) - ν (P 0)) (ν u' - ν (P 0))
        have hb1 := ccwAngle_pos (ν (P 1) - ν (P 0)) (ν v' - ν (P 0))
        have hb2 := ccwAngle_le_two_pi (ν (P 1) - ν (P 0)) (ν v' - ν (P 0))
        have hk0 : k = 0 := by
          by_contra hk0
          rcases lt_or_gt_of_ne hk0 with hneg | hpos
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
            nlinarith only [hk, ha1, ha2, hb1, hb2, this, Real.pi_pos]
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
            nlinarith only [hk, ha1, ha2, hb1, hb2, this, Real.pi_pos]
        rw [hk0, Int.cast_zero, zero_mul] at hk; linarith
      have hs_1uv : sbtw ((ν (P 1) - ν (P 0)).arg : Real.Angle)
          ((ν u' - ν (P 0)).arg : Real.Angle) ((ν v' - ν (P 0)).arg : Real.Angle) :=
        (sbtw_iff_ccwAngle_lt hr1 hru' hrv' (fun h ↦ sbtw_irrefl_left (h ▸ hsu')) hdir_uv
          (fun h ↦ sbtw_irrefl_left (h ▸ hsv'))).mpr hlt_uv
      have hadd_1uv := ccwAngle_add_of_sbtw hr1 hru' hrv' hs_1uv
      have hpair_cases :
          (ccwAngle (ν (P 1) - ν (P 0)) (ν (P 5) - ν (P 0)) = Real.pi ∧
            ccwAngle (ν u' - ν (P 0)) (ν v' - ν (P 0)) = Real.pi) ∨
          (ccwAngle (ν (P 1) - ν (P 0)) (ν u' - ν (P 0)) = Real.pi ∧
            ccwAngle (ν v' - ν (P 0)) (ν (P 5) - ν (P 0)) = Real.pi) ∨
          (ccwAngle (ν (P 1) - ν (P 0)) (ν v' - ν (P 0)) = Real.pi ∧
            ccwAngle (ν u' - ν (P 0)) (ν (P 5) - ν (P 0)) = Real.pi) := by
        have hm : ∀ x : V, x = a₁ ∨ x = b₁ ∨ x = a₂ ∨ x = b₂ ↔
            x = P 1 ∨ x = P 5 ∨ x = u' ∨ x = v' := fun x ↦ (hnb4 x).symm.trans (hdeg' x)
        have ha1_m := (hm a₁).mp (Or.inl rfl)
        have hb1_m := (hm b₁).mp (Or.inr (Or.inl rfl))
        have ha2_m := (hm a₂).mp (Or.inr (Or.inr (Or.inl rfl)))
        have hb2_m := (hm b₂).mp (Or.inr (Or.inr (Or.inr rfl)))
        rcases ha1_m with rfl | rfl | rfl | rfl <;> rcases hb1_m with rfl | rfl | rfl | rfl
        all_goals try exact (hdist.1 rfl).elim
        all_goals rcases ha2_m with rfl | rfl | rfl | rfl
        all_goals try exact (hdist.2.1 rfl).elim
        all_goals try exact (hdist.2.2.2.1 rfl).elim
        all_goals rcases hb2_m with rfl | rfl | rfl | rfl
        all_goals try exact (hdist.2.2.1 rfl).elim
        all_goals try exact (hdist.2.2.2.2.1 rfl).elim
        all_goals try exact (hdist.2.2.2.2.2 rfl).elim
        all_goals first
          | exact Or.inl ⟨hpi1.1, hpi2.1⟩ | exact Or.inl ⟨hpi1.1, hpi2.2⟩
          | exact Or.inl ⟨hpi1.2, hpi2.1⟩ | exact Or.inl ⟨hpi1.2, hpi2.2⟩
          | exact Or.inl ⟨hpi2.1, hpi1.1⟩ | exact Or.inl ⟨hpi2.1, hpi1.2⟩
          | exact Or.inl ⟨hpi2.2, hpi1.1⟩ | exact Or.inl ⟨hpi2.2, hpi1.2⟩
          | exact Or.inr (Or.inl ⟨hpi1.1, hpi2.1⟩) | exact Or.inr (Or.inl ⟨hpi1.1, hpi2.2⟩)
          | exact Or.inr (Or.inl ⟨hpi1.2, hpi2.1⟩) | exact Or.inr (Or.inl ⟨hpi1.2, hpi2.2⟩)
          | exact Or.inr (Or.inl ⟨hpi2.1, hpi1.1⟩) | exact Or.inr (Or.inl ⟨hpi2.1, hpi1.2⟩)
          | exact Or.inr (Or.inl ⟨hpi2.2, hpi1.1⟩) | exact Or.inr (Or.inl ⟨hpi2.2, hpi1.2⟩)
          | exact Or.inr (Or.inr ⟨hpi1.1, hpi2.1⟩) | exact Or.inr (Or.inr ⟨hpi1.1, hpi2.2⟩)
          | exact Or.inr (Or.inr ⟨hpi1.2, hpi2.1⟩) | exact Or.inr (Or.inr ⟨hpi1.2, hpi2.2⟩)
          | exact Or.inr (Or.inr ⟨hpi2.1, hpi1.1⟩) | exact Or.inr (Or.inr ⟨hpi2.1, hpi1.2⟩)
          | exact Or.inr (Or.inr ⟨hpi2.2, hpi1.1⟩) | exact Or.inr (Or.inr ⟨hpi2.2, hpi1.2⟩)
      rcases hpair_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
      · exfalso
        have hpos_u := ccwAngle_pos (ν (P 1) - ν (P 0)) (ν u' - ν (P 0))
        have hpos_v5 := ccwAngle_pos (ν v' - ν (P 0)) (ν (P 5) - ν (P 0))
        linarith
      · exfalso
        have hlt_2pi := ccwAngle_lt_two_pi_of_dir_ne hr1 hr5
          (fun h ↦ sbtw_irrefl_left_right (h ▸ hsu'))
        have hpos_uv := ccwAngle_pos (ν u' - ν (P 0)) (ν v' - ν (P 0))
        linarith
      · have hgt_u := lt_of_lt_of_le (hlt.trans_le (totalAngularResolution_le_incidentAngle
          (hP_adj 0) hau' hu1'.symm)) (angle_le_ccwAngle hr1 hru')
        rw [hrot.1] at hgt_u; linarith
    rcases lt_or_gt_of_ne hccw_ne with hlt' | hgt'
    · exact hmain_ord u v hadj_u hadj_v huv hu1 hu5 hv1 hv5 hP0_deg hsu hsv hlt'
    · exact hmain_ord v u hadj_v hadj_u huv.symm hv1 hv5 hu1 hu5
        (fun x ↦ by rw [hP0_deg]; tauto) hsv hsu hgt'
  norm_num at hsum
  linarith

/-- **Theorem 1** (`theorem:2n-6` of `arXiv:1908.06504`, drawing form): every straight-line
drawing `(G, ν)` of a finite graph on `n ≥ 3` vertices with `TAR > 60°` has at most `2n - 6` edges
unless `G` belongs to the finite exception family `E0–E9`. -/
theorem theorem_two_n_sub_six_drawing [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (hn : 3 ≤ Nat.card V)
    (ht : Real.pi / 3 < totalAngularResolution G ν) :
    G.edgeSet.ncard + 6 ≤ 2 * Nat.card V ∨ IsExceptionGraph G := by
  by_cases hconn : G.Connected
  swap
  · rcases lemma_disconnected hD hconn hn ht with h6 | hE0
    · exact Or.inl h6
    · exact Or.inr (Or.inl hE0)
  by_cases hcr : (CrossingPoints G ν).Nonempty
  swap
  · have hP : IsPlaneStraightLineDrawing G ν := isPlaneStraightLineDrawing_iff.mpr ⟨hD, by
      intro u₁ v₁ u₂ v₂ h₁ h₂ hne ⟨p, hp1, hp2⟩
      exact hcr ⟨p, u₁, v₁, u₂, v₂, h₁, h₂, hne, hp1, hp2⟩⟩
    rcases lemma_two_n_sub_six hP hconn hn ht with h6 | hE
    · exact Or.inl h6
    · exact Or.inr (Or.inr hE)
  left
  have ht0 : 0 < totalAngularResolution G ν := lt_trans (by positivity) ht
  have hfinP : Finite (PlanarizedVert G ν) := planarizedVert_finite hD ht0
  let _ : Fintype (PlanarizedVert G ν) := Fintype.ofFinite _
  have hPP := planarized_isPlaneStraightLineDrawing hD
  have hconnP := planarized_connected hD ht0 hconn
  have htP : Real.pi / 3 < totalAngularResolution (planarizedGraph G ν) (planarizedPos G ν) :=
    lt_of_lt_of_le ht (planarized_tar_ge hD ht)
  have hV := planarized_card_verts hD ht0
  have hE := planarized_card_edges hD ht
  obtain ⟨p, hp⟩ := hcr
  rcases lemma_two_n_sub_six_detailed hPP hconnP (by omega) htP with h6 | h18 | ⟨h9, hW⟩
  · omega
  · exfalso
    classical
    obtain ⟨a₁, b₁, a₂, b₂, hdist, hnb, _, _⟩ := planarized_crossing_degree_four hD ht ⟨p, hp⟩
    have hdeg4 : (planarizedGraph G ν).degree (Sum.inr ⟨p, hp⟩) = 4 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq : (planarizedGraph G ν).neighborFinset (Sum.inr ⟨p, hp⟩) = {a₁, b₁, a₂, b₂} := by
        ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        exact hnb x
      rw [heq, Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.1, hdist.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hdist.2.2.2.1, hdist.2.2.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hdist.2.2.2.2.2]), Finset.card_singleton]
    have hle3 := degree_le_three_of_E1ToE8 h18 (Sum.inr ⟨p, hp⟩)
    omega
  · exfalso
    classical
    have hdeg_eq4 : ∀ v₀ : PlanarizedVert G ν,
        (∃ a b c d : PlanarizedVert G ν,
          (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
          ∀ x, (planarizedGraph G ν).Adj v₀ x ↔ x = a ∨ x = b ∨ x = c ∨ x = d) →
        (planarizedGraph G ν).degree v₀ = 4 := by
      rintro v₀ ⟨a, b, c, d, hd, hiff⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq : (planarizedGraph G ν).neighborFinset v₀ = {a, b, c, d} := by
        ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        exact hiff x
      rw [heq, Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1, hd.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hd.2.2.2.2.2]), Finset.card_singleton]
    have huniq4 : ∀ v₀ v₁ : PlanarizedVert G ν,
        (planarizedGraph G ν).degree v₀ = 4 → (planarizedGraph G ν).degree v₁ = 4 → v₀ = v₁ := by
      have hdeg_iso : ∀ {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
          (e : planarizedGraph G ν ≃g H) (x : PlanarizedVert G ν),
          (planarizedGraph G ν).degree x = H.degree (e x) := by
        intro n H _ e x
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ ↦ e y)
          (fun y hy ↦ by
            simp only [SimpleGraph.mem_neighborFinset] at hy ⊢; exact e.map_rel_iff.mpr hy)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun y hy ↦ ⟨e.symm y, by
            simp only [SimpleGraph.mem_neighborFinset] at hy ⊢
            exact e.map_rel_iff.mp (by simpa using hy), e.apply_symm_apply y⟩)
      intro v₀ v₁ h0 h1
      rcases h9 with h9a | h9b
      · obtain ⟨e⟩ := h9a
        have he0 : e v₀ = 0 :=
          (exceptionE9a_degree_eq_four_iff (e v₀)).mp (by rw [← hdeg_iso e]; exact h0)
        have he1 : e v₁ = 0 :=
          (exceptionE9a_degree_eq_four_iff (e v₁)).mp (by rw [← hdeg_iso e]; exact h1)
        exact e.injective (he0.trans he1.symm)
      · obtain ⟨e⟩ := h9b
        have he0 : e v₀ = 6 :=
          (exceptionE9b_degree_eq_four_iff (e v₀)).mp (by rw [← hdeg_iso e]; exact h0)
        have he1 : e v₁ = 6 :=
          (exceptionE9b_degree_eq_four_iff (e v₁)).mp (by rw [← hdeg_iso e]; exact h1)
        exact e.injective (he0.trans he1.symm)
    obtain ⟨a₁, b₁, a₂, b₂, hdist, hnb, hs1, hs2⟩ := planarized_crossing_degree_four hD ht ⟨p, hp⟩
    have hcr4 : (planarizedGraph G ν).degree (Sum.inr ⟨p, hp⟩) = 4 :=
      hdeg_eq4 _ ⟨a₁, b₁, a₂, b₂, hdist, hnb⟩
    have hle := lemma_e9_crossing_tar_le (isPlaneStraightLineDrawing_iff.mp hPP).1 hW
      fun v₀ hv₀ ↦ by
        have hv0_eq : v₀ = Sum.inr ⟨p, hp⟩ := huniq4 v₀ _ (hdeg_eq4 v₀ hv₀) hcr4
        subst hv0_eq
        exact ⟨a₁, b₁, a₂, b₂, hdist, hnb, hs1, hs2⟩
    linarith

/-- **Theorem 1** (`theorem:2n-6` of `arXiv:1908.06504`, graph form): every finite graph `G` on
`n ≥ 3` vertices with `HasTARGt G (π / 3)` (`TAR(G) > 60°`) has at most `2n - 6` edges unless `G`
is one of the exceptions `E0–E9`. -/
theorem theorem_two_n_sub_six [Finite V] {G : SimpleGraph V}
    (hn : 3 ≤ Nat.card V) (hG : HasTARGt G (Real.pi / 3)) :
    G.edgeSet.ncard + 6 ≤ 2 * Nat.card V ∨ IsExceptionGraph G := by
  obtain ⟨ν, hD, ht⟩ := hG
  exact theorem_two_n_sub_six_drawing hD hn ht

end LemmaThreeFourAndTheoremOne

end Papers.arxiv_1908_06504

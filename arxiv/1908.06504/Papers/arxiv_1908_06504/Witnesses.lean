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

public import Papers.arxiv_1908_06504.Exceptions

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Tightness of Theorem 1 and Non-Vacuity Witnesses for `E9a`/`E9b`

Constructs the concentric-octagon tightness family (`n = 8k`, `m = 2n - 6`, `TAR > 60°`) for every
`k ≥ 1` (Section 2 of `arXiv:1908.06504`), together with explicit integer-coordinate plane drawings
witnessing `TAR > 60°` for exceptions `E9b` (`10` vertices, `15` edges) and `E9a` (`9` vertices,
`13` edges).

## Main definitions

- `octUnit`, `tightOctagonGraph`, `tightOctagonPos`: concentric-octagon tightness family.
- `e9bCoordsInt`, `e9bPos`, `e9aToE9b`: integer-coordinate plane drawings for `E9b` and `E9a`.

## Main results

- `exists_tight_two_n_sub_six`: tightness (`n = 8k`, `m = 2n - 6`, `TAR > 60°`) for all `k ≥ 1`.
- `witness_e9b_tar_gt_sixty`, `witness_e9a_tar_gt_sixty`: non-vacuity drawings for `E9b` and `E9a`.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open scoped Real

section TightnessAndWitnesses

/-- Algebraic `8`-th roots of unity `exp(j * π/4 * I)` on `Fin 8`. -/
noncomputable def octUnit : Fin 8 → ℂ :=
  ![1, ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩, Complex.I, ⟨-(Real.sqrt 2 / 2), Real.sqrt 2 / 2⟩,
    -1, ⟨-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)⟩, -Complex.I, ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)⟩]

private theorem octUnit_norm (j : Fin 8) : ‖octUnit j‖ = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.norm_def, Complex.normSq_apply]
  suffices h : (octUnit j).re * (octUnit j).re + (octUnit j).im * (octUnit j).im = 1 by
    rw [h, Real.sqrt_one]
  fin_cases j <;> simp only [octUnit, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] <;> nlinarith

private theorem finRotate_eight_eq :
    ∀ j : Fin 8, finRotate 8 j = ![1, 2, 3, 4, 5, 6, 7, 0] j := by decide

private theorem octUnit_mul_conj_rot (j : Fin 8) :
    octUnit (finRotate 8 j) * starRingEnd ℂ (octUnit j) = octUnit 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [finRotate_eight_eq]
  fin_cases j <;> apply Complex.ext <;>
    simp only [octUnit, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im] <;> nlinarith

private theorem octUnit_mul_conj_self (j : Fin 8) :
    octUnit j * starRingEnd ℂ (octUnit j) = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  fin_cases j <;> apply Complex.ext <;>
    simp only [octUnit, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im] <;> nlinarith

private theorem octUnit_injective : Injective octUnit := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  intro a b hab
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    exfalso
    have hre := congrArg Complex.re hab
    have him := congrArg Complex.im hab
    simp only [octUnit, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at hre him
    linarith

/-- Concentric-octagon tightness graph on `Fin k × Fin 8` (`n = 8k, m = 2n - 6`). -/
def tightOctagonGraph (k : ℕ) : SimpleGraph (Fin k × Fin 8) where
  Adj p q :=
    (p.1 = q.1 ∧ (q.2 = finRotate 8 p.2 ∨ p.2 = finRotate 8 q.2)) ∨
    (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) ∨
    (p.1.1 = 0 ∧ q.1.1 = 0 ∧
      ((p.2 = 0 ∧ q.2 = 4) ∨ (p.2 = 4 ∧ q.2 = 0) ∨
       (p.2 = 2 ∧ q.2 = 6) ∨ (p.2 = 6 ∧ q.2 = 2)))
  symm := ⟨fun p q h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, by tauto⟩)⟩
  loopless := ⟨fun ⟨l, j⟩ h ↦ by
    have hrot : ∀ x : Fin 8, x ≠ finRotate 8 x := by decide
    rcases h with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ | ⟨_, _, h3⟩
    · exact hrot j h2
    · exact hrot j h2
    · omega
    · omega
    · fin_cases j <;> simp at h3⟩

/-- Concentric-octagon straight-line embedding of `tightOctagonGraph k`. -/
noncomputable def tightOctagonPos (k : ℕ) : Fin k × Fin 8 → ℂ :=
  fun p ↦ (((p.1.1 : ℝ) + 1 : ℝ) : ℂ) * octUnit p.2

/-- Helper: `π / 3 < InnerProductGeometry.angle a b` from `2 * inner ℝ a b < ‖a‖ * ‖b‖`. -/
private theorem pi_div_three_lt_angle_of_two_mul_inner_lt {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 2 * inner ℝ a b < ‖a‖ * ‖b‖) :
    Real.pi / 3 < InnerProductGeometry.angle a b := by
  have hcos : Real.cos (InnerProductGeometry.angle a b) = inner ℝ a b / (‖a‖ * ‖b‖) :=
    InnerProductGeometry.cos_angle a b
  have hpos : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  have hlt_cos : Real.cos (InnerProductGeometry.angle a b) < Real.cos (Real.pi / 3) := by
    rw [hcos, Real.cos_pi_div_three, div_lt_iff₀ hpos]; linarith
  by_contra hle; push Not at hle
  have hge := Real.strictAntiOn_cos.antitoneOn
    ⟨InnerProductGeometry.angle_nonneg a b, InnerProductGeometry.angle_le_pi a b⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
  linarith

/-- Helper: strict sector test for `tightOctagonPos`: no point `w * conj(octUnit j)` of
`tightOctagonPos` satisfies `0 < im < re`. -/
private theorem not_strict_sector_octUnit (j j' : Fin 8) {r : ℝ} (hr : 0 < r) :
    ¬ (0 < ((r : ℂ) * octUnit j' * starRingEnd ℂ (octUnit j)).im ∧
       ((r : ℂ) * octUnit j' * starRingEnd ℂ (octUnit j)).im <
       ((r : ℂ) * octUnit j' * starRingEnd ℂ (octUnit j)).re) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hval : (r : ℂ) * octUnit j' * starRingEnd ℂ (octUnit j) =
      (r : ℂ) * (octUnit j' * starRingEnd ℂ (octUnit j)) := by ring
  rw [hval]
  suffices h : ¬ (0 < (octUnit j' * starRingEnd ℂ (octUnit j)).im ∧
      (octUnit j' * starRingEnd ℂ (octUnit j)).im < (octUnit j' * starRingEnd ℂ (octUnit j)).re) by
    rintro ⟨h1, h2⟩
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h1 h2
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h2
    exact h ⟨by nlinarith, by nlinarith⟩
  fin_cases j <;> fin_cases j' <;>
    simp only [octUnit, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im] <;>
    intro ⟨h1, h2⟩ <;> nlinarith

private theorem tightOctagonPos_norm (k : ℕ) (p : Fin k × Fin 8) :
    ‖tightOctagonPos k p‖ = (p.1.1 : ℝ) + 1 := by
  simp only [tightOctagonPos, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1.1 : ℝ) + 1), octUnit_norm, mul_one]

private theorem tightOctagon_card_edges (k : ℕ) (hk : 1 ≤ k) :
    (tightOctagonGraph k).edgeSet.ncard = 16 * k - 6 := by
  classical
  let E_oct : Finset (Sym2 (Fin k × Fin 8)) :=
    Finset.univ.image fun p : Fin k × Fin 8 ↦ s(p, (p.1, finRotate 8 p.2))
  let E_sp : Finset (Sym2 (Fin k × Fin 8)) :=
    (Finset.univ.filter fun p : Fin k × Fin 8 ↦ p.1.1 + 1 < k).attach.image fun ⟨p, hp⟩ ↦
      s(p, (⟨p.1.1 + 1, (Finset.mem_filter.mp hp).2⟩, p.2))
  let k0 : Fin k := ⟨0, by omega⟩
  let E_di : Finset (Sym2 (Fin k × Fin 8)) :=
    {s((k0, (0 : Fin 8)), (k0, 4)), s((k0, 2), (k0, 6))}
  have hE_oct_c : E_oct.card = 8 * k := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        have h2a := congrArg Prod.snd h1; have h2b := congrArg Prod.snd h2
        dsimp only at h2a h2b
        rw [h2a] at h2b
        have : ∀ x : Fin 8, finRotate 8 (finRotate 8 x) ≠ x := by decide
        exact this b.2 h2b]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  have hE_sp_c : E_sp.card = 8 * (k - 1) := by
    rw [Finset.card_image_of_injective _ fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦ by
      apply Subtype.ext
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        have h1a := congrArg (fun p : Fin k × Fin 8 ↦ p.1.1) h1
        have h1b := congrArg (fun p : Fin k × Fin 8 ↦ p.1.1) h2
        dsimp only at h1a h1b; omega]
    rw [Finset.card_attach]
    have hflt : (Finset.univ.filter fun p : Fin k × Fin 8 ↦ p.1.1 + 1 < k).card =
        (Finset.univ.filter fun l : Fin k ↦ l.1 + 1 < k).card * 8 := by
      have heq : (Finset.univ.filter fun p : Fin k × Fin 8 ↦ p.1.1 + 1 < k) =
          (Finset.univ.filter fun l : Fin k ↦ l.1 + 1 < k) ×ˢ (Finset.univ : Finset (Fin 8)) := by
        ext ⟨l, j⟩; simp
      rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hlk : (Finset.univ.filter fun l : Fin k ↦ l.1 + 1 < k).card = k - 1 := by
      have hcomp : (Finset.univ.filter fun l : Fin k ↦ l.1 + 1 < k) =
          Finset.univ.erase ⟨k - 1, by omega⟩ := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Fin.ext_iff, and_true]
        change l.1 + 1 < k ↔ l.1 ≠ k - 1
        have := l.2; omega
      rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hflt, hlk]; ring
  have hE_di_c : E_di.card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
    rintro (⟨⟨_, h1⟩, _⟩ | ⟨⟨_, h1⟩, _⟩) <;> exact absurd h1 (by decide)
  have hd1 : Disjoint E_oct E_sp := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨b, _⟩, _, hb⟩ := Finset.mem_image.mp h2
    rcases Sym2.eq_iff.mp hb with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · have h1v := congrArg (fun p : Fin k × Fin 8 ↦ p.1.1) h1'
      have h2v := congrArg (fun p : Fin k × Fin 8 ↦ p.1.1) h2'
      dsimp only at h1v h2v; omega
    · have h1v := congrArg (fun p : Fin k × Fin 8 ↦ p.1.1) h1'
      have h2v := congrArg (fun p : Fin k × Fin 8 ↦ p.1.1) h2'
      dsimp only at h1v h2v; omega
  have hd2 : Disjoint (E_oct ∪ E_sp) E_di := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [E_di, Finset.mem_insert, Finset.mem_singleton] at h2
    rcases Finset.mem_union.mp h1 with ho | hs'
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp ho
      rcases h2 with rfl | rfl <;>
      · rcases Sym2.eq_iff.mp ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have e1 := congrArg Prod.snd h1'; have e2 := congrArg Prod.snd h2'
          dsimp only at e1 e2; rw [e1] at e2; exact absurd e2 (by decide)
        · have e1 := congrArg Prod.snd h1'; have e2 := congrArg Prod.snd h2'
          dsimp only at e1 e2; rw [e1] at e2; exact absurd e2 (by decide)
    · obtain ⟨⟨b, _⟩, _, hb⟩ := Finset.mem_image.mp hs'
      rcases h2 with rfl | rfl <;>
      · rcases Sym2.eq_iff.mp hb with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have e1 := congrArg (fun p : Fin k × Fin 8 ↦ p.1.1) h1'
          have e2 := congrArg (fun p : Fin k × Fin 8 ↦ p.1.1) h2'
          dsimp only at e1 e2; omega
        · have e1 := congrArg (fun p : Fin k × Fin 8 ↦ p.1.1) h1'
          have e2 := congrArg (fun p : Fin k × Fin 8 ↦ p.1.1) h2'
          dsimp only at e1 e2; omega
  have hpart : (tightOctagonGraph k).edgeFinset = (E_oct ∪ E_sp) ∪ E_di := by
    ext e; induction e using Sym2.ind with | _ p q =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      E_oct, E_sp, E_di, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3⟩)
      · left; left; exact ⟨p, by congr 1; exact Prod.ext h1 h2.symm⟩
      · left; left; exact ⟨q, by rw [Sym2.eq_swap]; congr 1; exact Prod.ext h1.symm h2.symm⟩
      · left; right
        have hlt : p.1.1 + 1 < k := by have := q.1.2; omega
        refine ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, ?_⟩
        congr 1; exact Prod.ext (Fin.ext h2) h1
      · left; right
        have hlt : q.1.1 + 1 < k := by have := p.1.2; omega
        refine ⟨⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, ?_⟩
        rw [Sym2.eq_swap]; congr 1; exact Prod.ext (Fin.ext h2) h1.symm
      · right
        have hp1 : p.1 = k0 := Fin.ext h1; have hq1 : q.1 = k0 := Fin.ext h2
        rcases h3 with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩
        · left
          have hp' : p = (k0, 0) := Prod.ext hp1 hp2
          have hq' : q = (k0, 4) := Prod.ext hq1 hq2
          rw [hp', hq']
        · left
          have hp' : p = (k0, 4) := Prod.ext hp1 hp2
          have hq' : q = (k0, 0) := Prod.ext hq1 hq2
          rw [hp', hq', Sym2.eq_swap]
        · right
          have hp' : p = (k0, 2) := Prod.ext hp1 hp2
          have hq' : q = (k0, 6) := Prod.ext hq1 hq2
          rw [hp', hq']
        · right
          have hp' : p = (k0, 6) := Prod.ext hp1 hp2
          have hq' : q = (k0, 2) := Prod.ext hq1 hq2
          rw [hp', hq', Sym2.eq_swap]
    · rintro ((⟨a, ha⟩ | ⟨⟨b, hb⟩, hbe⟩) | (hd | hd))
      · rcases Sym2.eq_iff.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, Or.inl rfl⟩
        · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · rcases Sym2.eq_iff.mp hbe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · rcases Sym2.eq_iff.mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
      · rcases Sym2.eq_iff.mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)
  have h1 : (tightOctagonGraph k).edgeSet.ncard = (tightOctagonGraph k).edgeFinset.card := by
    rw [← Set.ncard_coe_finset]; simp
  rw [h1, hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    hE_oct_c, hE_sp_c, hE_di_c]
  omega

private theorem tightOctagon_isStraightLineDrawing (k : ℕ) :
    IsStraightLineDrawing (tightOctagonGraph k) (tightOctagonPos k) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinj : Injective (tightOctagonPos k) := by
    intro a b hab
    have h1 : (a.1.1 : ℝ) + 1 = (b.1.1 : ℝ) + 1 := by
      rw [← tightOctagonPos_norm k a, ← tightOctagonPos_norm k b, hab]
    have hl : a.1 = b.1 :=
      Fin.ext (by exact_mod_cast (by linarith : (a.1.1 : ℝ) = (b.1.1 : ℝ)))
    have hpos : (((a.1.1 : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hu : octUnit a.2 = octUnit b.2 := mul_left_cancel₀ hpos (by
      simpa only [tightOctagonPos, hl] using hab)
    exact Prod.ext hl (octUnit_injective hu)
  refine ⟨hinj, ?_⟩
  intro u v huv w hw
  rw [openSegment_eq_image_lineMap] at hw
  obtain ⟨t, ⟨ht0, ht1⟩, htw⟩ := hw
  rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul] at htw
  have hoct : ∀ (l : Fin k) (j : Fin 8) (s : ℝ), 0 < s → s < 1 →
      ((1 - s : ℝ) : ℂ) * tightOctagonPos k (l, j) +
          (s : ℂ) * tightOctagonPos k (l, finRotate 8 j) ≠
        tightOctagonPos k w := by
    intro l j s hs0 hs1 heq
    have hmul := congrArg (fun z : ℂ ↦ z * starRingEnd ℂ (octUnit j)) heq
    dsimp only [tightOctagonPos] at hmul
    have hlhs : (((1 - s : ℝ) : ℂ) * (↑((l.1 : ℝ) + 1) * octUnit j) +
          (s : ℂ) * (↑((l.1 : ℝ) + 1) * octUnit (finRotate 8 j))) * starRingEnd ℂ (octUnit j) =
        ↑((l.1 : ℝ) + 1) * (((1 - s : ℝ) : ℂ) + (s : ℂ) * octUnit 1) := by
      calc _ = ↑((l.1 : ℝ) + 1) *
            (((1 - s : ℝ) : ℂ) * (octUnit j * starRingEnd ℂ (octUnit j)) +
              (s : ℂ) * (octUnit (finRotate 8 j) * starRingEnd ℂ (octUnit j))) := by ring
        _ = _ := by rw [octUnit_mul_conj_self, octUnit_mul_conj_rot]; ring
    rw [hlhs] at hmul
    have hrw : (↑((w.1.1 : ℝ) + 1) * octUnit w.2) * starRingEnd ℂ (octUnit j) =
        ↑((w.1.1 : ℝ) + 1) * octUnit w.2 * starRingEnd ℂ (octUnit j) := rfl
    refine not_strict_sector_octUnit j w.2 (by positivity : (0 : ℝ) < (w.1.1 : ℝ) + 1) ?_
    rw [← hrw, ← hmul]
    have hl_pos : (0 : ℝ) < (l.1 : ℝ) + 1 := by positivity
    simp only [octUnit, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    constructor
    · have : 0 < ((l.1 : ℝ) + 1) * (s * (Real.sqrt 2 / 2)) := by positivity
      linarith
    · nlinarith
  have hspoke : ∀ (l₁ l₂ : Fin k) (j : Fin 8) (s : ℝ), 0 < s → s < 1 → l₁.1 + 1 = l₂.1 →
      ((1 - s : ℝ) : ℂ) * tightOctagonPos k (l₁, j) + (s : ℂ) * tightOctagonPos k (l₂, j) ≠
        tightOctagonPos k w := by
    intro l₁ l₂ j s hs0 hs1 hl12 heq
    have hpos_r : 0 < (1 - s) * ((l₁.1 : ℝ) + 1) + s * ((l₂.1 : ℝ) + 1) := by positivity
    have hcomb : ((1 - s : ℝ) : ℂ) * tightOctagonPos k (l₁, j) +
        (s : ℂ) * tightOctagonPos k (l₂, j) =
        (((1 - s) * ((l₁.1 : ℝ) + 1) + s * ((l₂.1 : ℝ) + 1) : ℝ) : ℂ) * octUnit j := by
      simp only [tightOctagonPos]; push_cast; ring
    rw [hcomb] at heq
    have hn := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos_r.le, octUnit_norm, mul_one,
      tightOctagonPos_norm k w] at hn
    have hl2_r : (l₂.1 : ℝ) = (l₁.1 : ℝ) + 1 := by exact_mod_cast hl12.symm
    rw [hl2_r] at hn
    have hlt1 : (l₁.1 : ℝ) < (w.1.1 : ℝ) := by nlinarith
    have hlt2 : (w.1.1 : ℝ) < (l₁.1 : ℝ) + 1 := by nlinarith
    have h1 : l₁.1 < w.1.1 := by exact_mod_cast hlt1
    have h2 : w.1.1 < l₁.1 + 1 := by exact_mod_cast hlt2
    omega
  rcases huv with ⟨hl, hj | hj⟩ | ⟨hj, hl | hl⟩ | ⟨hu0, hv0, hdi⟩
  · exact hoct u.1 u.2 t ht0 ht1 (by
      have hv_eq : v = (u.1, finRotate 8 u.2) := Prod.ext hl.symm hj
      simpa only [hv_eq] using htw)
  · exact hoct v.1 v.2 (1 - t) (by linarith) (by linarith) (by
      have hu_eq : u = (v.1, finRotate 8 v.2) := Prod.ext hl hj
      rw [show (1 - (1 - t) : ℝ) = t by ring, add_comm]
      simpa only [hu_eq] using htw)
  · rcases u with ⟨lu, ju⟩; rcases v with ⟨lv, jv⟩; dsimp only at hj hl ⊢; subst hj
    exact hspoke lu lv ju t ht0 ht1 hl htw
  · rcases u with ⟨lu, ju⟩; rcases v with ⟨lv, jv⟩; dsimp only at hj hl ⊢; subst hj
    exact hspoke lv lu ju (1 - t) (by linarith) (by linarith) hl
      (by rw [show (1 - (1 - t) : ℝ) = t by ring, add_comm]; exact htw)
  · have hlt1 :
        ‖((1 - t : ℝ) : ℂ) * tightOctagonPos k u + (t : ℂ) * tightOctagonPos k v‖ < 1 := by
      have hpos_uv : tightOctagonPos k v = -tightOctagonPos k u := by
        dsimp only [tightOctagonPos]
        rw [hu0, hv0]
        rcases hdi with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ <;>
          rw [hu2, hv2] <;>
          simp only [octUnit, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val] <;> ring
      rw [hpos_uv, show ((1 - t : ℝ) : ℂ) * tightOctagonPos k u +
            (t : ℂ) * -tightOctagonPos k u =
          ((1 - 2 * t : ℝ) : ℂ) * tightOctagonPos k u by push_cast; ring,
        norm_mul, Complex.norm_real, tightOctagonPos_norm k u, hu0]
      simp only [Nat.cast_zero, zero_add, mul_one, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hge1 : (1 : ℝ) ≤ ‖tightOctagonPos k w‖ := by
      rw [tightOctagonPos_norm k w]; linarith [Nat.cast_nonneg (α := ℝ) w.1.1]
    rw [htw] at hlt1; linarith

private noncomputable def octDir : Fin 4 → ℂ := ![1, -1, octUnit 1 - 1, octUnit 7 - 1]

private theorem octDir_angle_gt {d₁ d₂ : Fin 4} (hne : d₁ ≠ d₂) :
    Real.pi / 3 < InnerProductGeometry.angle (octDir d₁) (octDir d₂) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have ha1_ne : octUnit 1 - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [octUnit] at this
  have ha7_ne : octUnit 7 - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [octUnit] at this
  have hnorm1 : ‖octUnit 1 - 1‖ ^ 2 = 2 - Real.sqrt 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [octUnit]; nlinarith
  have hnorm7 : ‖octUnit 7 - 1‖ ^ 2 = 2 - Real.sqrt 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [octUnit]; nlinarith
  have h01 : Real.pi / 3 < InnerProductGeometry.angle (1 : ℂ) (-1 : ℂ) :=
    pi_div_three_lt_angle_of_two_mul_inner_lt one_ne_zero (by norm_num) (by simp; norm_num)
  have h02 : Real.pi / 3 < InnerProductGeometry.angle (1 : ℂ) (octUnit 1 - 1) :=
    pi_div_three_lt_angle_of_two_mul_inner_lt one_ne_zero ha1_ne (by
      have hin : inner ℝ (1 : ℂ) (octUnit 1 - 1) = Real.sqrt 2 / 2 - 1 := by
        simp [Complex.inner, octUnit]
      rw [hin, norm_one, one_mul]; have := norm_pos_iff.mpr ha1_ne; nlinarith)
  have h03 : Real.pi / 3 < InnerProductGeometry.angle (1 : ℂ) (octUnit 7 - 1) :=
    pi_div_three_lt_angle_of_two_mul_inner_lt one_ne_zero ha7_ne (by
      have hin : inner ℝ (1 : ℂ) (octUnit 7 - 1) = Real.sqrt 2 / 2 - 1 := by
        simp [Complex.inner, octUnit]
      rw [hin, norm_one, one_mul]; have := norm_pos_iff.mpr ha7_ne; nlinarith)
  have h12 : Real.pi / 3 < InnerProductGeometry.angle (-1 : ℂ) (octUnit 1 - 1) :=
    pi_div_three_lt_angle_of_two_mul_inner_lt (by norm_num) ha1_ne (by
      have hin : inner ℝ (-1 : ℂ) (octUnit 1 - 1) = 1 - Real.sqrt 2 / 2 := by
        simp [Complex.inner, octUnit]
      rw [hin, norm_neg, norm_one, one_mul]
      have hn_pos : 0 < ‖octUnit 1 - 1‖ := norm_pos_iff.mpr ha1_ne
      nlinarith [hnorm1])
  have h13 : Real.pi / 3 < InnerProductGeometry.angle (-1 : ℂ) (octUnit 7 - 1) :=
    pi_div_three_lt_angle_of_two_mul_inner_lt (by norm_num) ha7_ne (by
      have hin : inner ℝ (-1 : ℂ) (octUnit 7 - 1) = 1 - Real.sqrt 2 / 2 := by
        simp [Complex.inner, octUnit]
      rw [hin, norm_neg, norm_one, one_mul]
      have hn_pos : 0 < ‖octUnit 7 - 1‖ := norm_pos_iff.mpr ha7_ne
      nlinarith [hnorm7])
  have h23 : Real.pi / 3 < InnerProductGeometry.angle (octUnit 1 - 1) (octUnit 7 - 1) :=
    pi_div_three_lt_angle_of_two_mul_inner_lt ha1_ne ha7_ne (by
      have hin : inner ℝ (octUnit 1 - 1) (octUnit 7 - 1) = 1 - Real.sqrt 2 := by
        simp [Complex.inner, octUnit]; nlinarith
      rw [hin]
      have hp1 : 0 < ‖octUnit 1 - 1‖ := norm_pos_iff.mpr ha1_ne
      have hp7 : 0 < ‖octUnit 7 - 1‖ := norm_pos_iff.mpr ha7_ne
      nlinarith)
  fin_cases d₁ <;> fin_cases d₂
  all_goals try exact (hne rfl).elim
  all_goals simp only [octDir, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  all_goals first
    | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
    | (rw [InnerProductGeometry.angle_comm];
       first | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23)

private theorem tightOctagon_incident_gt (k : ℕ) :
    ∀ ⦃u v w : Fin k × Fin 8⦄,
      (tightOctagonGraph k).Adj u v → (tightOctagonGraph k).Adj u w → v ≠ w →
      Real.pi / 3 < incidentAngle (tightOctagonPos k) u v w := by
  have hD := tightOctagon_isStraightLineDrawing k
  intro u v w huv huw hvw
  have hdir : ∀ z : Fin k × Fin 8, (tightOctagonGraph k).Adj u z →
      ∃ (d : Fin 4) (r : ℝ), 0 < r ∧
        (tightOctagonPos k z - tightOctagonPos k u) * starRingEnd ℂ (octUnit u.2) =
          (r : ℂ) * octDir d := by
    intro z huz
    rcases huz with ⟨hl, hj | hj⟩ | ⟨hj, hl | hl⟩ | ⟨hu0, hz0, hdi⟩
    · refine ⟨2, (u.1.1 : ℝ) + 1, by positivity, ?_⟩
      dsimp only [tightOctagonPos, octDir]; rw [← hl, hj]
      calc (↑((u.1.1 : ℝ) + 1) * octUnit (finRotate 8 u.2) -
            ↑((u.1.1 : ℝ) + 1) * octUnit u.2) * starRingEnd ℂ (octUnit u.2)
          = ↑((u.1.1 : ℝ) + 1) * (octUnit (finRotate 8 u.2) * starRingEnd ℂ (octUnit u.2) -
            octUnit u.2 * starRingEnd ℂ (octUnit u.2)) := by ring
        _ = _ := by rw [octUnit_mul_conj_rot, octUnit_mul_conj_self]; rfl
    · refine ⟨3, (u.1.1 : ℝ) + 1, by positivity, ?_⟩
      have h7 : octUnit z.2 * starRingEnd ℂ (octUnit (finRotate 8 z.2)) = octUnit 7 := by
        have h1 := octUnit_mul_conj_rot z.2
        have h2 := congrArg (starRingEnd ℂ) h1
        simp only [map_mul, Complex.conj_conj, mul_comm] at h2
        rw [h2]; apply Complex.ext <;> simp [octUnit]
      dsimp only [tightOctagonPos, octDir]; rw [← hl, hj]
      calc (↑((u.1.1 : ℝ) + 1) * octUnit z.2 -
            ↑((u.1.1 : ℝ) + 1) * octUnit (finRotate 8 z.2)) *
              starRingEnd ℂ (octUnit (finRotate 8 z.2))
          = ↑((u.1.1 : ℝ) + 1) * (octUnit z.2 * starRingEnd ℂ (octUnit (finRotate 8 z.2)) -
            octUnit (finRotate 8 z.2) * starRingEnd ℂ (octUnit (finRotate 8 z.2))) := by ring
        _ = _ := by rw [h7, octUnit_mul_conj_self]; rfl
    · refine ⟨0, 1, by norm_num, ?_⟩
      dsimp only [tightOctagonPos, octDir]; rw [← hj]
      have hcast : ((z.1.1 : ℝ) + 1) - ((u.1.1 : ℝ) + 1) = 1 := by
        have : (z.1.1 : ℝ) = (u.1.1 : ℝ) + 1 := by exact_mod_cast hl.symm
        linarith
      calc (↑((z.1.1 : ℝ) + 1) * octUnit u.2 - ↑((u.1.1 : ℝ) + 1) * octUnit u.2) *
            starRingEnd ℂ (octUnit u.2)
          = (↑((z.1.1 : ℝ) + 1) - ↑((u.1.1 : ℝ) + 1)) *
            (octUnit u.2 * starRingEnd ℂ (octUnit u.2)) := by ring
        _ = _ := by rw [octUnit_mul_conj_self, ← Complex.ofReal_sub, hcast]; simp
    · refine ⟨1, 1, by norm_num, ?_⟩
      dsimp only [tightOctagonPos, octDir]; rw [← hj]
      have hcast : ((z.1.1 : ℝ) + 1) - ((u.1.1 : ℝ) + 1) = -1 := by
        have : (u.1.1 : ℝ) = (z.1.1 : ℝ) + 1 := by exact_mod_cast hl.symm
        linarith
      calc (↑((z.1.1 : ℝ) + 1) * octUnit u.2 - ↑((u.1.1 : ℝ) + 1) * octUnit u.2) *
            starRingEnd ℂ (octUnit u.2)
          = (↑((z.1.1 : ℝ) + 1) - ↑((u.1.1 : ℝ) + 1)) *
            (octUnit u.2 * starRingEnd ℂ (octUnit u.2)) := by ring
        _ = _ := by rw [octUnit_mul_conj_self, ← Complex.ofReal_sub, hcast]; simp
    · refine ⟨1, 2, by norm_num, ?_⟩
      dsimp only [tightOctagonPos, octDir]; rw [hu0, hz0]
      have hopp : octUnit z.2 * starRingEnd ℂ (octUnit u.2) = -1 := by
        rcases hdi with ⟨hu2, hz2⟩ | ⟨hu2, hz2⟩ | ⟨hu2, hz2⟩ | ⟨hu2, hz2⟩ <;>
          rw [hu2, hz2] <;> apply Complex.ext <;> simp [octUnit]
      simp only [Nat.cast_zero, zero_add, Complex.ofReal_one, one_mul, sub_mul, hopp,
        octUnit_mul_conj_self, Complex.ofReal_ofNat, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
  let rot : ℂ := starRingEnd ℂ (octUnit u.2)
  have hrot_ne : rot ≠ 0 := norm_ne_zero_iff.mp (by rw [Complex.norm_conj, octUnit_norm]; norm_num)
  have hang_rot : incidentAngle (tightOctagonPos k) u v w =
      InnerProductGeometry.angle ((tightOctagonPos k v - tightOctagonPos k u) * rot)
        ((tightOctagonPos k w - tightOctagonPos k u) * rot) := by
    rw [incidentAngle_eq_angle]
    rw [mul_comm _ rot, mul_comm _ rot, angle_mul_left hrot_ne]
  obtain ⟨d₁, r₁, hr1, hv_c⟩ := hdir v huv
  obtain ⟨d₂, r₂, hr2, hw_c⟩ := hdir w huw
  have hd_ne : d₁ ≠ d₂ := by
    rintro rfl
    have hveq : tightOctagonPos k v - tightOctagonPos k u =
        (r₁ / r₂ : ℝ) • (tightOctagonPos k w - tightOctagonPos k u) := by
      apply mul_right_cancel₀ hrot_ne
      rw [Complex.real_smul, mul_assoc, hw_c, hv_c]
      have hr2' : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2.ne'
      push_cast; field_simp [hr2']
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · apply hD.2 huw v
      rw [openSegment_eq_image_lineMap]
      refine ⟨r₁ / r₂, ⟨div_pos hr1 hr2, (div_lt_one hr2).mpr hlt⟩, ?_⟩
      have hlin : AffineMap.lineMap (tightOctagonPos k u) (tightOctagonPos k w) (r₁ / r₂) =
          tightOctagonPos k u + (r₁ / r₂) • (tightOctagonPos k w - tightOctagonPos k u) := by
        rw [AffineMap.lineMap_apply_module, smul_sub, sub_smul, one_smul]; abel
      rw [hlin, ← hveq]; abel
    · exact hvw (hD.1 (by rw [div_self hr1.ne', one_smul] at hveq; linear_combination hveq))
    · apply hD.2 huv w
      rw [openSegment_eq_image_lineMap]
      refine ⟨r₂ / r₁, ⟨div_pos hr2 hr1, (div_lt_one hr1).mpr hgt⟩, ?_⟩
      have hlin : AffineMap.lineMap (tightOctagonPos k u) (tightOctagonPos k v) (r₂ / r₁) =
          tightOctagonPos k u + (r₂ / r₁) • (tightOctagonPos k v - tightOctagonPos k u) := by
        rw [AffineMap.lineMap_apply_module, smul_sub, sub_smul, one_smul]; abel
      rw [hlin, hveq, smul_smul, div_mul_div_cancel₀ hr1.ne', div_self hr2.ne', one_smul]; abel
  rw [hang_rot, hv_c, hw_c, ← Complex.real_smul, ← Complex.real_smul,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hr1,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hr2]
  exact octDir_angle_gt hd_ne

private theorem tightOctagon_crossing_gt (k : ℕ) :
    ∀ ⦃u₁ v₁ u₂ v₂ : Fin k × Fin 8⦄,
      (tightOctagonGraph k).Adj u₁ v₁ → (tightOctagonGraph k).Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) →
      EdgesCross (tightOctagonPos k) u₁ v₁ u₂ v₂ →
      Real.pi / 3 < crossingAngle (tightOctagonPos k u₁) (tightOctagonPos k v₁)
        (tightOctagonPos k u₂) (tightOctagonPos k v₂) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hD := tightOctagon_isStraightLineDrawing k
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne ⟨p, hp1, hp2⟩
  have hoct_props : ∀ {a b : Fin k × Fin 8} {l : Fin k} {j : Fin 8},
      ((a = (l, j) ∧ b = (l, finRotate 8 j)) ∨ (a = (l, finRotate 8 j) ∧ b = (l, j))) →
      p ∈ openSegment ℝ (tightOctagonPos k a) (tightOctagonPos k b) →
      let w := p * starRingEnd ℂ (octUnit j)
      0 < w.im ∧ w.im < w.re ∧ w.re + (Real.sqrt 2 - 1) * w.im = (l.1 : ℝ) + 1 := by
    intro a b l j hab hp
    have hp' : p ∈ openSegment ℝ (tightOctagonPos k (l, j))
        (tightOctagonPos k (l, finRotate 8 j)) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp
      · rwa [openSegment_symm]
    rw [openSegment_eq_image_lineMap] at hp'
    obtain ⟨t, ⟨ht0, ht1⟩, htp⟩ := hp'
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul] at htp
    have hw_eq : p * starRingEnd ℂ (octUnit j) =
        ↑((l.1 : ℝ) + 1) * (((1 - t : ℝ) : ℂ) + (t : ℂ) * octUnit 1) := by
      rw [← htp]; dsimp only [tightOctagonPos]
      calc _ = ↑((l.1 : ℝ) + 1) *
            (((1 - t : ℝ) : ℂ) * (octUnit j * starRingEnd ℂ (octUnit j)) +
              (t : ℂ) * (octUnit (finRotate 8 j) * starRingEnd ℂ (octUnit j))) := by ring
        _ = _ := by rw [octUnit_mul_conj_self, octUnit_mul_conj_rot]; ring
    have hre : (p * starRingEnd ℂ (octUnit j)).re =
        ((l.1 : ℝ) + 1) * (1 - t + t * (Real.sqrt 2 / 2)) := by
      rw [hw_eq]; simp [octUnit]
    have him : (p * starRingEnd ℂ (octUnit j)).im =
        ((l.1 : ℝ) + 1) * (t * (Real.sqrt 2 / 2)) := by
      rw [hw_eq]; simp [octUnit]
    have hl_pos : (0 : ℝ) < (l.1 : ℝ) + 1 := by positivity
    have hcoeff : (1 - t + t * (Real.sqrt 2 / 2)) +
        (Real.sqrt 2 - 1) * (t * (Real.sqrt 2 / 2)) = 1 := by nlinarith
    refine ⟨by rw [him]; positivity, by rw [hre, him]; nlinarith, ?_⟩
    rw [hre, him]; linear_combination ((l.1 : ℝ) + 1) * hcoeff
  have hspoke_props : ∀ {a b : Fin k × Fin 8} {l : Fin k} {j : Fin 8},
      ((a.2 = j ∧ b.2 = j ∧ a.1 = l ∧ a.1.1 + 1 = b.1.1) ∨
       (a.2 = j ∧ b.2 = j ∧ b.1 = l ∧ b.1.1 + 1 = a.1.1)) →
      p ∈ openSegment ℝ (tightOctagonPos k a) (tightOctagonPos k b) →
      ∃ r : ℝ, (l.1 : ℝ) + 1 < r ∧ r < (l.1 : ℝ) + 2 ∧ p = (r : ℂ) * octUnit j := by
    intro a b l j hab hp
    rw [openSegment_eq_image_lineMap] at hp
    obtain ⟨t, ⟨ht0, ht1⟩, htp⟩ := hp
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul] at htp
    rcases hab with ⟨ha2, hb2, ha1, h12⟩ | ⟨ha2, hb2, hb1, h12⟩
    · refine ⟨(1 - t) * ((l.1 : ℝ) + 1) + t * ((l.1 : ℝ) + 2), by nlinarith, by nlinarith, ?_⟩
      rw [← htp]; dsimp only [tightOctagonPos]
      have hb_r : (b.1.1 : ℝ) = (l.1 : ℝ) + 1 := by exact_mod_cast (ha1 ▸ h12.symm)
      rw [ha1, ha2, hb2, hb_r]; push_cast; ring
    · refine ⟨(1 - t) * ((l.1 : ℝ) + 2) + t * ((l.1 : ℝ) + 1), by nlinarith, by nlinarith, ?_⟩
      rw [← htp]; dsimp only [tightOctagonPos]
      have ha_r : (a.1.1 : ℝ) = (l.1 : ℝ) + 1 := by exact_mod_cast (hb1 ▸ h12.symm)
      rw [hb1, ha2, hb2, ha_r]; push_cast; ring
  have hdiam_props : ∀ {a b : Fin k × Fin 8},
      a.1.1 = 0 ∧ b.1.1 = 0 ∧
        ((a.2 = 0 ∧ b.2 = 4) ∨ (a.2 = 4 ∧ b.2 = 0) ∨
         (a.2 = 2 ∧ b.2 = 6) ∨ (a.2 = 6 ∧ b.2 = 2)) →
      p ∈ openSegment ℝ (tightOctagonPos k a) (tightOctagonPos k b) →
      ‖p‖ < 1 ∧ ((p.im = 0 ∧ (a.2 = 0 ∨ a.2 = 4)) ∨ (p.re = 0 ∧ (a.2 = 2 ∨ a.2 = 6))) := by
    intro a b ⟨ha0, hb0, hdi⟩ hp
    rw [openSegment_eq_image_lineMap] at hp
    obtain ⟨t, ⟨ht0, ht1⟩, htp⟩ := hp
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul] at htp
    rcases hdi with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · have hp_eq : p = ((1 - 2 * t : ℝ) : ℂ) := by
        rw [← htp]; dsimp only [tightOctagonPos]; rw [ha0, hb0, ha2, hb2]
        simp only [octUnit, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val,
          Nat.cast_zero, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      refine ⟨by rw [hp_eq, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;>
          linarith, Or.inl ⟨by rw [hp_eq]; simp, Or.inl ha2⟩⟩
    · have hp_eq : p = ((2 * t - 1 : ℝ) : ℂ) := by
        rw [← htp]; dsimp only [tightOctagonPos]; rw [ha0, hb0, ha2, hb2]
        simp only [octUnit, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val,
          Nat.cast_zero, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      refine ⟨by rw [hp_eq, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;>
          linarith, Or.inl ⟨by rw [hp_eq]; simp, Or.inr ha2⟩⟩
    · have hp_eq : p = ((1 - 2 * t : ℝ) : ℂ) * Complex.I := by
        rw [← htp]; dsimp only [tightOctagonPos]; rw [ha0, hb0, ha2, hb2]
        simp only [octUnit, Fin.isValue, Matrix.cons_val,
          Nat.cast_zero, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      refine ⟨by rw [hp_eq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_lt]; constructor <;> linarith,
        Or.inr ⟨by rw [hp_eq]; simp, Or.inl ha2⟩⟩
    · have hp_eq : p = ((2 * t - 1 : ℝ) : ℂ) * Complex.I := by
        rw [← htp]; dsimp only [tightOctagonPos]; rw [ha0, hb0, ha2, hb2]
        simp only [octUnit, Fin.isValue, Matrix.cons_val,
          Nat.cast_zero, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      refine ⟨by rw [hp_eq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_lt]; constructor <;> linarith,
        Or.inr ⟨by rw [hp_eq]; simp, Or.inr ha2⟩⟩
  have hsect_disj : ∀ (j₁ j₂ : Fin 8), j₁ ≠ j₂ →
      ¬ (0 < (p * starRingEnd ℂ (octUnit j₁)).im ∧
         (p * starRingEnd ℂ (octUnit j₁)).im < (p * starRingEnd ℂ (octUnit j₁)).re ∧
         0 < (p * starRingEnd ℂ (octUnit j₂)).im ∧
         (p * starRingEnd ℂ (octUnit j₂)).im < (p * starRingEnd ℂ (octUnit j₂)).re) := by
    intro j₁ j₂ hjne ⟨h1, h2, h3, h4⟩
    fin_cases j₁ <;> fin_cases j₂
    all_goals try exact (hjne rfl).elim
    all_goals
      simp only [octUnit, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h1 h2 h3 h4
      nlinarith
  have hoct_not_axis : ∀ (j : Fin 8),
      0 < (p * starRingEnd ℂ (octUnit j)).im →
      (p * starRingEnd ℂ (octUnit j)).im < (p * starRingEnd ℂ (octUnit j)).re →
      p.im ≠ 0 ∧ p.re ≠ 0 := by
    intro j h1 h2
    fin_cases j <;>
      simp only [octUnit, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h1 h2 <;>
      exact ⟨by intro h; nlinarith, by intro h; nlinarith⟩
  have hoct_ex : ∀ {a b : Fin k × Fin 8},
      (a.1 = b.1 ∧ (b.2 = finRotate 8 a.2 ∨ a.2 = finRotate 8 b.2)) →
      ∃ l j, (a = (l, j) ∧ b = (l, finRotate 8 j)) ∨
             (a = (l, finRotate 8 j) ∧ b = (l, j)) := by
    rintro a b ⟨hl, hj | hj⟩
    · exact ⟨a.1, a.2, Or.inl ⟨rfl, Prod.ext hl.symm hj⟩⟩
    · exact ⟨b.1, b.2, Or.inr ⟨Prod.ext hl hj, rfl⟩⟩
  have hsp_ex : ∀ {a b : Fin k × Fin 8},
      (a.2 = b.2 ∧ (a.1.1 + 1 = b.1.1 ∨ b.1.1 + 1 = a.1.1)) →
      ∃ l j, (a.2 = j ∧ b.2 = j ∧ a.1 = l ∧ a.1.1 + 1 = b.1.1) ∨
             (a.2 = j ∧ b.2 = j ∧ b.1 = l ∧ b.1.1 + 1 = a.1.1) := by
    rintro a b ⟨hj, hl | hl⟩
    · exact ⟨a.1, a.2, Or.inl ⟨rfl, hj.symm, rfl, hl⟩⟩
    · exact ⟨b.1, b.2, Or.inr ⟨hj, rfl, rfl, hl⟩⟩
  have hne1 : tightOctagonPos k v₁ - tightOctagonPos k u₁ ≠ 0 :=
    sub_ne_zero.mpr (hD.1.ne h₁.ne.symm)
  have hne2 : tightOctagonPos k v₂ - tightOctagonPos k u₂ ≠ 0 :=
    sub_ne_zero.mpr (hD.1.ne h₂.ne.symm)
  rcases h₁ with ho1 | hs1 | hd1 <;> rcases h₂ with ho2 | hs2 | hd2
  · exfalso
    obtain ⟨l₁, j₁, h1'⟩ := hoct_ex ho1; obtain ⟨l₂, j₂, h2'⟩ := hoct_ex ho2
    obtain ⟨a1, b1, c1⟩ := hoct_props h1' hp1
    obtain ⟨a2, b2, c2⟩ := hoct_props h2' hp2
    by_cases hj : j₁ = j₂
    · subst hj
      have hl_eq : l₁ = l₂ :=
        Fin.ext (by exact_mod_cast (by linarith : (l₁.1 : ℝ) = (l₂.1 : ℝ)))
      subst hl_eq
      rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact hne Sym2.eq_swap
      · exact hne Sym2.eq_swap
      · exact hne rfl
    · exact hsect_disj j₁ j₂ hj ⟨a1, b1, a2, b2⟩
  · exfalso
    obtain ⟨l₁, j₁, h1'⟩ := hoct_ex ho1; obtain ⟨l₂, j₂, h2'⟩ := hsp_ex hs2
    obtain ⟨a1, b1, _⟩ := hoct_props h1' hp1
    obtain ⟨r, hr1, _, hrp⟩ := hspoke_props h2' hp2
    have hr_pos : 0 < r := by linarith [Nat.cast_nonneg (α := ℝ) l₂.1]
    exact not_strict_sector_octUnit j₁ j₂ hr_pos (hrp ▸ ⟨a1, b1⟩)
  · exfalso
    obtain ⟨l₁, j₁, h1'⟩ := hoct_ex ho1
    obtain ⟨a1, b1, _⟩ := hoct_props h1' hp1
    obtain ⟨_, ⟨him0, _⟩ | ⟨hre0, _⟩⟩ := hdiam_props hd2 hp2
    · exact (hoct_not_axis j₁ a1 b1).1 him0
    · exact (hoct_not_axis j₁ a1 b1).2 hre0
  · exfalso
    obtain ⟨l₁, j₁, h1'⟩ := hsp_ex hs1; obtain ⟨l₂, j₂, h2'⟩ := hoct_ex ho2
    obtain ⟨r, hr1, _, hrp⟩ := hspoke_props h1' hp1
    obtain ⟨a2, b2, _⟩ := hoct_props h2' hp2
    have hr_pos : 0 < r := by linarith [Nat.cast_nonneg (α := ℝ) l₁.1]
    exact not_strict_sector_octUnit j₂ j₁ hr_pos (hrp ▸ ⟨a2, b2⟩)
  · exfalso
    obtain ⟨l₁, j₁, h1'⟩ := hsp_ex hs1; obtain ⟨l₂, j₂, h2'⟩ := hsp_ex hs2
    obtain ⟨r₁, hr1a, hr1b, hp1'⟩ := hspoke_props h1' hp1
    obtain ⟨r₂, hr2a, hr2b, hp2'⟩ := hspoke_props h2' hp2
    have hreq : r₁ = r₂ := by
      have hn1 : ‖p‖ = r₁ := by
        rw [hp1', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), octUnit_norm,
          mul_one]
      have hn2 : ‖p‖ = r₂ := by
        rw [hp2', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), octUnit_norm,
          mul_one]
      linarith
    subst hreq
    have hj : j₁ = j₂ := octUnit_injective (mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (by linarith : r₁ ≠ 0)) (hp1'.symm.trans hp2'))
    subst hj
    have hl : l₁ = l₂ := Fin.ext (by
      have hlt1 : l₁.1 < l₂.1 + 1 := by
        exact_mod_cast (by linarith : (l₁.1 : ℝ) < (l₂.1 : ℝ) + 1)
      have hlt2 : l₂.1 < l₁.1 + 1 := by
        exact_mod_cast (by linarith : (l₂.1 : ℝ) < (l₁.1 : ℝ) + 1)
      omega)
    subst hl
    rcases h1' with ⟨ha2, hb2, ha1, h12⟩ | ⟨ha2, hb2, hb1, h12⟩ <;>
    rcases h2' with ⟨hc2, hd2', hc1, h34⟩ | ⟨hc2, hd2', hd1', h34⟩
    · exact hne (by congr 1 <;> exact Prod.ext (Fin.ext (by omega)) (by omega))
    · exact hne (by rw [Sym2.eq_swap]; congr 1 <;>
        exact Prod.ext (Fin.ext (by omega)) (by omega))
    · exact hne (by rw [Sym2.eq_swap]; congr 1 <;>
        exact Prod.ext (Fin.ext (by omega)) (by omega))
    · exact hne (by congr 1 <;> exact Prod.ext (Fin.ext (by omega)) (by omega))
  · exfalso
    obtain ⟨l₁, j₁, h1'⟩ := hsp_ex hs1
    obtain ⟨r₁, hr1a, _, hp1'⟩ := hspoke_props h1' hp1
    obtain ⟨hlt1, _⟩ := hdiam_props hd2 hp2
    have hn1 : ‖p‖ = r₁ := by
      rw [hp1', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), octUnit_norm,
        mul_one]
    have : (1 : ℝ) ≤ r₁ := by linarith [Nat.cast_nonneg (α := ℝ) l₁.1]
    linarith
  · exfalso
    obtain ⟨l₂, j₂, h2'⟩ := hoct_ex ho2
    obtain ⟨a2, b2, _⟩ := hoct_props h2' hp2
    obtain ⟨_, ⟨him0, _⟩ | ⟨hre0, _⟩⟩ := hdiam_props hd1 hp1
    · exact (hoct_not_axis j₂ a2 b2).1 him0
    · exact (hoct_not_axis j₂ a2 b2).2 hre0
  · exfalso
    obtain ⟨l₂, j₂, h2'⟩ := hsp_ex hs2
    obtain ⟨r₂, hr2a, _, hp2'⟩ := hspoke_props h2' hp2
    obtain ⟨hlt1, _⟩ := hdiam_props hd1 hp1
    have hn2 : ‖p‖ = r₂ := by
      rw [hp2', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), octUnit_norm,
        mul_one]
    have : (1 : ℝ) ≤ r₂ := by linarith [Nat.cast_nonneg (α := ℝ) l₂.1]
    linarith
  · obtain ⟨hu10, hv10, hdi1⟩ := hd1
    obtain ⟨hu20, hv20, hdi2⟩ := hd2
    have hkill_eq : ∀ {a b c d : Fin 8},
        u₁.2 = a → v₁.2 = b → u₂.2 = c → v₂.2 = d → (a = c ∧ b = d ∨ a = d ∧ b = c) → False := by
      rintro a b c d ha hb hc hd' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne (by
          have h1 : u₁ = u₂ := Prod.ext (Fin.ext (by omega)) (ha.trans hc.symm)
          have h2 : v₁ = v₂ := Prod.ext (Fin.ext (by omega)) (hb.trans hd'.symm)
          rw [h1, h2])
      · exact hne (by
          have h1 : u₁ = v₂ := Prod.ext (Fin.ext (by omega)) (ha.trans hd'.symm)
          have h2 : v₁ = u₂ := Prod.ext (Fin.ext (by omega)) (hb.trans hc.symm)
          rw [h1, h2, Sym2.eq_swap])
    have hperp : inner ℝ (tightOctagonPos k v₁ - tightOctagonPos k u₁)
        (tightOctagonPos k v₂ - tightOctagonPos k u₂) = 0 := by
      rcases hdi1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases hdi2 with ⟨hc, hd'⟩ | ⟨hc, hd'⟩ | ⟨hc, hd'⟩ | ⟨hc, hd'⟩
      · exact (hkill_eq ha hb hc hd' (Or.inl ⟨rfl, rfl⟩)).elim
      · exact (hkill_eq ha hb hc hd' (Or.inr ⟨rfl, rfl⟩)).elim
      · dsimp only [tightOctagonPos]; rw [hu10, hv10, hu20, hv20, ha, hb, hc, hd']
        simp [octUnit, Complex.inner]
      · dsimp only [tightOctagonPos]; rw [hu10, hv10, hu20, hv20, ha, hb, hc, hd']
        simp [octUnit, Complex.inner]
      · exact (hkill_eq ha hb hc hd' (Or.inr ⟨rfl, rfl⟩)).elim
      · exact (hkill_eq ha hb hc hd' (Or.inl ⟨rfl, rfl⟩)).elim
      · dsimp only [tightOctagonPos]; rw [hu10, hv10, hu20, hv20, ha, hb, hc, hd']
        simp [octUnit, Complex.inner]
      · dsimp only [tightOctagonPos]; rw [hu10, hv10, hu20, hv20, ha, hb, hc, hd']
        simp [octUnit, Complex.inner]
      · dsimp only [tightOctagonPos]; rw [hu10, hv10, hu20, hv20, ha, hb, hc, hd']
        simp [octUnit, Complex.inner]
      · dsimp only [tightOctagonPos]; rw [hu10, hv10, hu20, hv20, ha, hb, hc, hd']
        simp [octUnit, Complex.inner]
      · exact (hkill_eq ha hb hc hd' (Or.inl ⟨rfl, rfl⟩)).elim
      · exact (hkill_eq ha hb hc hd' (Or.inr ⟨rfl, rfl⟩)).elim
      · dsimp only [tightOctagonPos]; rw [hu10, hv10, hu20, hv20, ha, hb, hc, hd']
        simp [octUnit, Complex.inner]
      · dsimp only [tightOctagonPos]; rw [hu10, hv10, hu20, hv20, ha, hb, hc, hd']
        simp [octUnit, Complex.inner]
      · exact (hkill_eq ha hb hc hd' (Or.inr ⟨rfl, rfl⟩)).elim
      · exact (hkill_eq ha hb hc hd' (Or.inl ⟨rfl, rfl⟩)).elim
    have hang1 : Real.pi / 3 < InnerProductGeometry.angle
        (tightOctagonPos k v₁ - tightOctagonPos k u₁)
        (tightOctagonPos k v₂ - tightOctagonPos k u₂) :=
      pi_div_three_lt_angle_of_two_mul_inner_lt hne1 hne2 (by
        rw [hperp, mul_zero]; exact mul_pos (norm_pos_iff.mpr hne1) (norm_pos_iff.mpr hne2))
    have hang2 : Real.pi / 3 < Real.pi - InnerProductGeometry.angle
        (tightOctagonPos k v₁ - tightOctagonPos k u₁)
        (tightOctagonPos k v₂ - tightOctagonPos k u₂) := by
      have hsub : Real.pi - InnerProductGeometry.angle
          (tightOctagonPos k v₁ - tightOctagonPos k u₁)
          (tightOctagonPos k v₂ - tightOctagonPos k u₂) =
        InnerProductGeometry.angle
          (tightOctagonPos k v₁ - tightOctagonPos k u₁)
          (-(tightOctagonPos k v₂ - tightOctagonPos k u₂)) := by
        rw [InnerProductGeometry.angle_neg_right]
      rw [hsub]
      refine pi_div_three_lt_angle_of_two_mul_inner_lt hne1 (neg_ne_zero.mpr hne2) ?_
      rw [inner_neg_right, hperp, neg_zero, mul_zero]
      exact mul_pos (norm_pos_iff.mpr hne1) (norm_pos_iff.mpr (neg_ne_zero.mpr hne2))
    exact lt_min hang1 hang2

/-- **Tightness of Theorem 1** (Section 2 of `arXiv:1908.06504`): for every `k ≥ 1`, there exists
a graph `G` on `n = 8k` vertices with `m = 2n - 6` edges and a straight-line drawing with
`TAR > 60°`. -/
theorem exists_tight_two_n_sub_six (k : ℕ) (hk : 1 ≤ k) :
    Nat.card (Fin k × Fin 8) = 8 * k ∧
    (tightOctagonGraph k).edgeSet.ncard + 6 = 2 * Nat.card (Fin k × Fin 8) ∧
    IsStraightLineDrawing (tightOctagonGraph k) (tightOctagonPos k) ∧
    Real.pi / 3 < totalAngularResolution (tightOctagonGraph k) (tightOctagonPos k) := by
  have hcardV : Nat.card (Fin k × Fin 8) = 8 * k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  have hcardE := tightOctagon_card_edges k hk
  refine ⟨hcardV, by omega, tightOctagon_isStraightLineDrawing k,
    (lt_totalAngularResolution_iff (by linarith [Real.pi_pos])).mpr
      ⟨tightOctagon_incident_gt k, tightOctagon_crossing_gt k⟩⟩

/-- Integer coordinates of the non-vacuity plane drawing of `exceptionE9bGraph`. -/
def e9bCoordsInt : Fin 10 → ℤ × ℤ :=
  ![(-23, 6), (0, 34), (23, 6), (18, -17), (0, -26),
    (-18, -17), (0, 1), (5, -7), (0, -14), (-5, -7)]

/-- Complex embedding of `exceptionE9bGraph` (`TAR > 60°`, `0` crossings). -/
noncomputable def e9bPos (v : Fin 10) : ℂ := ⟨(e9bCoordsInt v).1, (e9bCoordsInt v).2⟩

/-- Decidable integer predicate verifying `TAR > 60°` for all incident pairs of `e9bPos`. -/
private def e9bAngOk : Bool :=
  (List.finRange 10).all fun u ↦
    (List.finRange 10).all fun a ↦
      (List.finRange 10).all fun b ↦
        if exceptionE9bGraph.Adj u a ∧ exceptionE9bGraph.Adj u b ∧ a ≠ b then
          let pu := e9bCoordsInt u; let pa := e9bCoordsInt a; let pb := e9bCoordsInt b
          let va1 := pa.1 - pu.1; let va2 := pa.2 - pu.2
          let vb1 := pb.1 - pu.1; let vb2 := pb.2 - pu.2
          let dot := va1 * vb1 + va2 * vb2
          let na := va1 * va1 + va2 * va2
          let nb := vb1 * vb1 + vb2 * vb2
          decide (dot ≤ 0 ∨ 4 * dot * dot < na * nb)
        else true

private theorem e9bAngOk_eq_true : e9bAngOk = true := by decide

/-- Decidable integer predicate verifying no vertex lies on any open edge of `e9bPos`. -/
private def e9bNoVertOnSeg : Bool :=
  (List.finRange 10).all fun u ↦
    (List.finRange 10).all fun v ↦
      (List.finRange 10).all fun w ↦
        if exceptionE9bGraph.Adj u v then
          let pu := e9bCoordsInt u; let pv := e9bCoordsInt v; let pw := e9bCoordsInt w
          let uv1 := pv.1 - pu.1; let uv2 := pv.2 - pu.2
          let uw1 := pw.1 - pu.1; let uw2 := pw.2 - pu.2
          let cr := uv1 * uw2 - uv2 * uw1
          let dot := uv1 * uw1 + uv2 * uw2
          let nsq := uv1 * uv1 + uv2 * uv2
          decide (cr ≠ 0 ∨ dot ≤ 0 ∨ nsq ≤ dot)
        else true

private theorem e9bNoVertOnSeg_eq_true : e9bNoVertOnSeg = true := by decide

/-- Decidable integer predicate verifying strict half-plane separation for all distinct edge pairs
of `e9bPos`. -/
private def e9bEdgesSep : Bool :=
  (List.finRange 10).all fun a ↦
    (List.finRange 10).all fun b ↦
      (List.finRange 10).all fun c ↦
        (List.finRange 10).all fun d ↦
          if exceptionE9bGraph.Adj a b ∧ exceptionE9bGraph.Adj c d ∧ s(a, b) ≠ s(c, d) then
            let pa := e9bCoordsInt a; let pb := e9bCoordsInt b
            let pc := e9bCoordsInt c; let pd := e9bCoordsInt d
            let ab1 := pb.1 - pa.1; let ab2 := pb.2 - pa.2
            let cd1 := pd.1 - pc.1; let cd2 := pd.2 - pc.2
            let c1 := ab1 * (pc.2 - pa.2) - ab2 * (pc.1 - pa.1)
            let c2 := ab1 * (pd.2 - pa.2) - ab2 * (pd.1 - pa.1)
            let c3 := cd1 * (pa.2 - pc.2) - cd2 * (pa.1 - pc.1)
            let c4 := cd1 * (pb.2 - pc.2) - cd2 * (pb.1 - pc.1)
            decide (((0 ≤ c1 ∧ 0 ≤ c2) ∧ (0 < c1 ∨ 0 < c2)) ∨
              ((c1 ≤ 0 ∧ c2 ≤ 0) ∧ (c1 < 0 ∨ c2 < 0)) ∨
              ((0 ≤ c3 ∧ 0 ≤ c4) ∧ (0 < c3 ∨ 0 < c4)) ∨
              ((c3 ≤ 0 ∧ c4 ≤ 0) ∧ (c3 < 0 ∨ c4 < 0)))
          else true

private theorem e9bEdgesSep_eq_true : e9bEdgesSep = true := by decide

/-- Unconditional non-vacuity witness for Exception `E9b` (`10` vertices, `15` edges):
`e9bPos` is a plane straight-line drawing of `exceptionE9bGraph` with `TAR > 60°`. -/
theorem witness_e9b_tar_gt_sixty :
    IsPlaneStraightLineDrawing exceptionE9bGraph e9bPos ∧
    Real.pi / 3 < totalAngularResolution exceptionE9bGraph e9bPos := by
  have hinj : Injective e9bPos := by
    have h0 : Injective e9bCoordsInt := by decide
    intro a b hab
    apply h0
    have h1 := congrArg Complex.re hab; have h2 := congrArg Complex.im hab
    simp only [e9bPos] at h1 h2
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hno_v : ∀ ⦃u v : Fin 10⦄, exceptionE9bGraph.Adj u v →
      ∀ w : Fin 10, e9bPos w ∉ openSegment ℝ (e9bPos u) (e9bPos v) := by
    intro u v huv w hw
    have hok := e9bNoVertOnSeg_eq_true
    simp only [e9bNoVertOnSeg, List.all_eq_true, List.mem_finRange, true_implies] at hok
    have h1 := hok u v w
    simp only [huv, ↓reduceIte, decide_eq_true_iff] at h1
    rw [openSegment_eq_image_lineMap] at hw
    obtain ⟨t, ⟨ht0, ht1⟩, htw⟩ := hw
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul] at htw
    have hre := congrArg Complex.re htw; have him := congrArg Complex.im htw
    simp only [e9bPos, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
    set ux : ℝ := ((e9bCoordsInt u).1 : ℝ); set uy : ℝ := ((e9bCoordsInt u).2 : ℝ)
    set vx : ℝ := ((e9bCoordsInt v).1 : ℝ); set vy : ℝ := ((e9bCoordsInt v).2 : ℝ)
    set wx : ℝ := ((e9bCoordsInt w).1 : ℝ); set wy : ℝ := ((e9bCoordsInt w).2 : ℝ)
    have hdx : wx - ux = t * (vx - ux) := by linarith
    have hdy : wy - uy = t * (vy - uy) := by linarith
    have hne_uv : (vx - ux) * (vx - ux) + (vy - uy) * (vy - uy) > 0 := by
      have hne : e9bPos v ≠ e9bPos u := hinj.ne huv.ne.symm
      by_contra hle; push Not at hle
      have hx0 : vx = ux := by nlinarith
      have hy0 : vy = uy := by nlinarith
      exact hne (Complex.ext hx0 hy0)
    rcases h1 with hcr | hdot | hnsq
    · have hcr' : (vx - ux) * (wy - uy) - (vy - uy) * (wx - ux) ≠ 0 := by
        dsimp only [ux, uy, vx, vy, wx, wy]; exact_mod_cast hcr
      apply hcr'; rw [hdx, hdy]; ring
    · have hdot' : (vx - ux) * (wx - ux) + (vy - uy) * (wy - uy) ≤ 0 := by
        dsimp only [ux, uy, vx, vy, wx, wy]; exact_mod_cast hdot
      rw [hdx, hdy] at hdot'
      have : (vx - ux) * (t * (vx - ux)) + (vy - uy) * (t * (vy - uy)) =
          t * ((vx - ux) * (vx - ux) + (vy - uy) * (vy - uy)) := by ring
      nlinarith
    · have hnsq' : (vx - ux) * (vx - ux) + (vy - uy) * (vy - uy) ≤
          (vx - ux) * (wx - ux) + (vy - uy) * (wy - uy) := by
        dsimp only [ux, uy, vx, vy, wx, wy]; exact_mod_cast hnsq
      rw [hdx, hdy] at hnsq'
      have : (vx - ux) * (t * (vx - ux)) + (vy - uy) * (t * (vy - uy)) =
          t * ((vx - ux) * (vx - ux) + (vy - uy) * (vy - uy)) := by ring
      nlinarith
  have hno_cr : ∀ ⦃a b c d : Fin 10⦄, exceptionE9bGraph.Adj a b → exceptionE9bGraph.Adj c d →
      s(a, b) ≠ s(c, d) → ¬ EdgesCross e9bPos a b c d := by
    intro a b c d hab hcd hne ⟨p, hp1, hp2⟩
    have hok := e9bEdgesSep_eq_true
    simp only [e9bEdgesSep, List.all_eq_true, List.mem_finRange, true_implies] at hok
    have h1 := hok a b c d
    simp only [hab, hcd, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
      decide_eq_true_iff] at h1
    have hsep : ∀ {x y z w : Fin 10}, p ∈ openSegment ℝ (e9bPos x) (e9bPos y) →
        p ∈ openSegment ℝ (e9bPos z) (e9bPos w) →
        let px := e9bCoordsInt x; let py := e9bCoordsInt y
        let pz := e9bCoordsInt z; let pw := e9bCoordsInt w
        let c1 := (py.1 - px.1) * (pz.2 - px.2) - (py.2 - px.2) * (pz.1 - px.1)
        let c2 := (py.1 - px.1) * (pw.2 - px.2) - (py.2 - px.2) * (pw.1 - px.1)
        ¬ (((0 ≤ c1 ∧ 0 ≤ c2) ∧ (0 < c1 ∨ 0 < c2)) ∨
           ((c1 ≤ 0 ∧ c2 ≤ 0) ∧ (c1 < 0 ∨ c2 < 0))) := by
      intro x y z w hxy hzw px py pz pw c1 c2 hbad
      rw [openSegment_eq_image_lineMap] at hxy hzw
      obtain ⟨t, ⟨ht0, ht1⟩, hpt⟩ := hxy
      obtain ⟨s, ⟨hs0, hs1⟩, hps⟩ := hzw
      rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul] at hpt hps
      have hre1 := congrArg Complex.re hpt; have him1 := congrArg Complex.im hpt
      have hre2 := congrArg Complex.re hps; have him2 := congrArg Complex.im hps
      simp only [e9bPos, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre1 him1 hre2 him2
      have hzero : (1 - s) * (c1 : ℝ) + s * (c2 : ℝ) = 0 := by
        have hc1 : (c1 : ℝ) = ((py.1 : ℝ) - px.1) * ((pz.2 : ℝ) - px.2) -
            ((py.2 : ℝ) - px.2) * ((pz.1 : ℝ) - px.1) := by
          dsimp [c1, px, py, pz]; push_cast; ring
        have hc2 : (c2 : ℝ) = ((py.1 : ℝ) - px.1) * ((pw.2 : ℝ) - px.2) -
            ((py.2 : ℝ) - px.2) * ((pw.1 : ℝ) - px.1) := by
          dsimp [c2, px, py, pw]; push_cast; ring
        rw [hc1, hc2]
        have h1 : (p.re - px.1) = t * ((py.1 : ℝ) - px.1) := by linarith
        have h2 : (p.im - px.2) = t * ((py.2 : ℝ) - px.2) := by linarith
        have h3 : (1 - s) * ((pz.1 : ℝ) - px.1) + s * ((pw.1 : ℝ) - px.1) = p.re - px.1 := by
          linarith
        have h4 : (1 - s) * ((pz.2 : ℝ) - px.2) + s * ((pw.2 : ℝ) - px.2) = p.im - px.2 := by
          linarith
        have hcomb : (1 - s) * (((py.1 : ℝ) - px.1) * ((pz.2 : ℝ) - px.2) -
              ((py.2 : ℝ) - px.2) * ((pz.1 : ℝ) - px.1)) +
            s * (((py.1 : ℝ) - px.1) * ((pw.2 : ℝ) - px.2) -
              ((py.2 : ℝ) - px.2) * ((pw.1 : ℝ) - px.1)) =
            ((py.1 : ℝ) - px.1) * ((1 - s) * ((pz.2 : ℝ) - px.2) + s * ((pw.2 : ℝ) - px.2)) -
            ((py.2 : ℝ) - px.2) * ((1 - s) * ((pz.1 : ℝ) - px.1) + s * ((pw.1 : ℝ) - px.1)) := by
          ring
        rw [hcomb, h3, h4, h1, h2]; ring
      rcases hbad with ⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩
      · have h1' : (0 : ℝ) ≤ c1 := by exact_mod_cast h1
        have h2' : (0 : ℝ) ≤ c2 := by exact_mod_cast h2
        have h3' : (0 : ℝ) < c1 := by exact_mod_cast h3
        nlinarith
      · have h1' : (0 : ℝ) ≤ c1 := by exact_mod_cast h1
        have h2' : (0 : ℝ) ≤ c2 := by exact_mod_cast h2
        have h3' : (0 : ℝ) < c2 := by exact_mod_cast h3
        nlinarith
      · have h1' : (c1 : ℝ) ≤ 0 := by exact_mod_cast h1
        have h2' : (c2 : ℝ) ≤ 0 := by exact_mod_cast h2
        have h3' : (c1 : ℝ) < 0 := by exact_mod_cast h3
        nlinarith
      · have h1' : (c1 : ℝ) ≤ 0 := by exact_mod_cast h1
        have h2' : (c2 : ℝ) ≤ 0 := by exact_mod_cast h2
        have h3' : (c2 : ℝ) < 0 := by exact_mod_cast h3
        nlinarith
    rcases h1 with h | h | h | h
    · exact hsep hp1 hp2 (Or.inl h)
    · exact hsep hp1 hp2 (Or.inr h)
    · exact hsep hp2 hp1 (Or.inl h)
    · exact hsep hp2 hp1 (Or.inr h)
  have hP : IsPlaneStraightLineDrawing exceptionE9bGraph e9bPos :=
    isPlaneStraightLineDrawing_iff.mpr ⟨⟨hinj, hno_v⟩, hno_cr⟩
  refine ⟨hP, (lt_totalAngularResolution_iff (by linarith [Real.pi_pos])).mpr
    ⟨?_, fun _ _ _ _ h₁ h₂ hne hcr ↦ (hno_cr h₁ h₂ hne hcr).elim⟩⟩
  intro u a b hua hub hab
  have hok := e9bAngOk_eq_true
  simp only [e9bAngOk, List.all_eq_true, List.mem_finRange, true_implies] at hok
  have h1 := hok u a b
  simp only [hua, hub, hab, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
    decide_eq_true_iff] at h1
  have hva : e9bPos a - e9bPos u ≠ 0 := sub_ne_zero.mpr (hinj.ne hua.ne.symm)
  have hvb : e9bPos b - e9bPos u ≠ 0 := sub_ne_zero.mpr (hinj.ne hub.ne.symm)
  refine pi_div_three_lt_angle_of_two_mul_inner_lt hva hvb ?_
  have hin : inner ℝ (e9bPos a - e9bPos u) (e9bPos b - e9bPos u) =
      (((e9bCoordsInt a).1 - (e9bCoordsInt u).1) * ((e9bCoordsInt b).1 - (e9bCoordsInt u).1) +
       ((e9bCoordsInt a).2 - (e9bCoordsInt u).2) * ((e9bCoordsInt b).2 - (e9bCoordsInt u).2) :
        ℤ) := by
    simp [Complex.inner, e9bPos]; ring
  have hna : ‖e9bPos a - e9bPos u‖ ^ 2 =
      (((e9bCoordsInt a).1 - (e9bCoordsInt u).1) * ((e9bCoordsInt a).1 - (e9bCoordsInt u).1) +
       ((e9bCoordsInt a).2 - (e9bCoordsInt u).2) * ((e9bCoordsInt a).2 - (e9bCoordsInt u).2) :
        ℤ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [e9bPos]
  have hnb : ‖e9bPos b - e9bPos u‖ ^ 2 =
      (((e9bCoordsInt b).1 - (e9bCoordsInt u).1) * ((e9bCoordsInt b).1 - (e9bCoordsInt u).1) +
       ((e9bCoordsInt b).2 - (e9bCoordsInt u).2) * ((e9bCoordsInt b).2 - (e9bCoordsInt u).2) :
        ℤ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [e9bPos]
  have hp1 : 0 < ‖e9bPos a - e9bPos u‖ := norm_pos_iff.mpr hva
  have hp2 : 0 < ‖e9bPos b - e9bPos u‖ := norm_pos_iff.mpr hvb
  rcases h1 with hle | hlt
  · have hle' : inner ℝ (e9bPos a - e9bPos u) (e9bPos b - e9bPos u) ≤ 0 := by
      rw [hin]; exact_mod_cast hle
    nlinarith
  · have hlt' : 4 * inner ℝ (e9bPos a - e9bPos u) (e9bPos b - e9bPos u) ^ 2 <
        ‖e9bPos a - e9bPos u‖ ^ 2 * ‖e9bPos b - e9bPos u‖ ^ 2 := by
      rw [hin, hna, hnb, sq, ← mul_assoc]
      exact_mod_cast hlt
    nlinarith [mul_pos hp1 hp2]

/-- Embedding of `exceptionE9aGraph` as an induced subgraph of `exceptionE9bGraph`. -/
def e9aToE9b : Fin 9 → Fin 10 := ![6, 2, 3, 4, 5, 0, 7, 8, 9]

/-- Unconditional non-vacuity witness for Exception `E9a` (`9` vertices, `13` edges): obtained
directly by restricting `e9bPos` along `e9aToE9b`. -/
theorem witness_e9a_tar_gt_sixty :
    IsPlaneStraightLineDrawing exceptionE9aGraph (e9bPos ∘ e9aToE9b) ∧
    Real.pi / 3 < totalAngularResolution exceptionE9aGraph (e9bPos ∘ e9aToE9b) := by
  obtain ⟨hP, ht⟩ := witness_e9b_tar_gt_sixty
  have hinj : Injective e9aToE9b := by decide
  have hcomap : exceptionE9aGraph = exceptionE9bGraph.comap e9aToE9b := by
    ext u v; revert u v; decide
  rw [hcomap]
  refine ⟨isPlaneStraightLineDrawing_iff.mpr
      ⟨⟨(isPlaneStraightLineDrawing_iff.mp hP).1.1.comp hinj,
        fun _ _ huv w hw ↦ (isPlaneStraightLineDrawing_iff.mp hP).1.2 huv (e9aToE9b w) hw⟩,
      fun _ _ _ _ h₁ h₂ hne ↦ (isPlaneStraightLineDrawing_iff.mp hP).2 h₁ h₂ fun h ↦ hne (by
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hinj h1, hinj h2]
        · rw [hinj h1, hinj h2, Sym2.eq_swap])⟩,
    lt_of_lt_of_le ht (totalAngularResolution_comap e9bPos hinj)⟩

end TightnessAndWitnesses

end Papers.arxiv_1908_06504

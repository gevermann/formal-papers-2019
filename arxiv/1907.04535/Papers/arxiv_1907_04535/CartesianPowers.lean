module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar, Balázs Patkós, Gregor Rus,
   Ismael G. Yero, "On general position sets in Cartesian products", arXiv:1907.04535,
   https://arxiv.org/abs/1907.04535. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04535.CartesianPowersProb
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.EReal.Basic

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers

/-!
# Explicit Bad-Triple Probabilities, Cycle Limit, and Star-Graph Errata

This module completes Section 5 of `arXiv:1907.04535` by establishing exact `p(G)` formulas for
complete graphs and cycles, `lim_{k → ∞} p(C_k) = 1/4`, the open problem on `gp_□(C_k)`, and the
repaired star-graph formulas and counterexamples (Errata 4 and 5), under standard Lean axioms.

## Main declarations

- **Complete graphs & cycles**: `Papers.arxiv_1907_04535.badProb_completeGraph`,
  `Papers.arxiv_1907_04535.badProb_cycleGraph_even`,
  `Papers.arxiv_1907_04535.badProb_cycleGraph_odd`,
  `Papers.arxiv_1907_04535.tendsto_badProb_cycleGraph`,
  `Papers.arxiv_1907_04535.cycleLimsupRatioConjecture`,
  `Papers.arxiv_1907_04535.cycleLimsupRatioConjecture_def`,
  `Papers.arxiv_1907_04535.cycleLimsupRatioConjecture_iff`.
- **Star-graph Errata 4 & 5 repairs & disproofs**:
  `Papers.arxiv_1907_04535.badProb_starGraph`,
  `Papers.arxiv_1907_04535.badProb_starGraph_one_ne_paper`,
  `Papers.arxiv_1907_04535.not_forall_badProb_starGraph_paper`,
  `Papers.arxiv_1907_04535.gpBoxLimsup_starGraph_ge`,
  `Papers.arxiv_1907_04535.not_logb_two_le_gpBoxLimsup_starGraph_eight`,
  `Papers.arxiv_1907_04535.not_forall_logb_two_le_gpBoxLimsup_starGraph`.

## Source correspondence

- `p(K_n)`, `p(C_{2k})`, `p(C_{2k+1})`, `\lim p(C_k) = 1/4` (`main.tex:1145-1147`):
  `badProb_completeGraph`, `badProb_cycleGraph_even`, `badProb_cycleGraph_odd`,
  `tendsto_badProb_cycleGraph`.
- Final `problem` (`main.tex:1149-1151`): `cycleLimsupRatioConjecture`.

## Formalization Notes

See `README.md#formalization-notes` (Errata 4 and 5, `main.tex:1145`):
- Erratum 4: the paper reports `p(S_k) = 1/(k+1) + (k/(k+1)) * ((2k+1)/(k+1)^2)`,
  which omits `k` non-bad diagonal leaf triples `(x, y, y)` with `x = 0` and `y ≠ 0`; the exact
  value is `(3k^2 + 2k + 1)/(k + 1)^3` (`badProb_starGraph`, disproved at `k = 1`).
- Erratum 5: the paper states `\gp_{\square}(S_k) \ge \log_2(p'(S_k)^{-1/2})`, using base `2`
  instead of base `|V(S_k)| = k + 1` (`gpBoxLimsup_starGraph_ge`, disproved at `k = 8`).
-/

public section

namespace Papers.arxiv_1907_04535

open SimpleGraph

/-! ### 1. Explicit `p(G)` Formulas, Cycle Limit, and Open Problem -/

section ExplicitBadProb

private lemma card_pair_eq_or {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (Finset.univ.filter fun p : α × α ↦ p.1 = a ∨ p.2 = a).card = 2 * Fintype.card α - 1 := by
  let S := Finset.univ.filter fun p : α × α ↦ p.1 = a ∨ p.2 = a
  let C := (Finset.univ.erase a) ×ˢ (Finset.univ.erase a)
  have hdisj : Disjoint S C := Finset.disjoint_left.mpr fun ⟨y, z⟩ hS hC ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [C, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hC
    tauto
  have hunion : S ∪ C = Finset.univ := by
    ext ⟨y, z⟩
    simp only [S, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_erase, and_true, iff_true]
    tauto
  have hsum : S.card + C.card = Fintype.card α * Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod]
  have hC : C.card = (Fintype.card α - 1) * (Fintype.card α - 1) := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have h1 : (Fintype.card α - 1) * (Fintype.card α - 1) + (2 * Fintype.card α - 1) =
      Fintype.card α * Fintype.card α := by
    zify [hpos, show 1 ≤ 2 * Fintype.card α by omega]; ring
  change S.card = _
  omega

/-- Exact bad-triple probability for the complete graph `K_n` (`n ≥ 1`):
`badProb (completeGraph (Fin n)) = (2 * n - 1) / n^2`. -/
theorem badProb_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    badProb (completeGraph (Fin n)) = (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2 := by
  classical
  rw [badProb_eq_filter_card, Fintype.card_fin]
  have hed : ∀ u v : Fin n, (completeGraph (Fin n)).edist u v = if u = v then 0 else 1 := by
    intro u v
    split_ifs with huv
    · subst huv; simp
    · rw [edist_eq_one_iff_adj]; exact huv
  have hbad_iff : ∀ t : Fin n × Fin n × Fin n,
      ((completeGraph (Fin n)).edist t.2.1 t.2.2 =
        (completeGraph (Fin n)).edist t.2.1 t.1 + (completeGraph (Fin n)).edist t.1 t.2.2) ↔
      (t.1 = t.2.1 ∨ t.1 = t.2.2) := by
    rintro ⟨x, y, z⟩
    dsimp only
    rw [hed y z, hed y x, hed x z]
    constructor
    · intro heq
      by_contra hno
      rw [not_or] at hno
      have hxy : y ≠ x := fun h ↦ hno.1 h.symm
      have hxz : x ≠ z := hno.2
      simp only [hxy, hxz, ↓reduceIte] at heq
      split_ifs at heq <;> exact absurd heq (by decide)
    · rintro (rfl | rfl) <;> simp
  have hfilt :
      (Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦
        (completeGraph (Fin n)).edist t.2.1 t.2.2 =
          (completeGraph (Fin n)).edist t.2.1 t.1 +
            (completeGraph (Fin n)).edist t.1 t.2.2) =
      Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦ t.1 = t.2.1 ∨ t.1 = t.2.2 := by
    ext t; simp [hbad_iff]
  have hcount :
      (Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦
        t.1 = t.2.1 ∨ t.1 = t.2.2).card = n * (2 * n - 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hfib : ∀ x : Fin n,
        (∑ p : Fin n × Fin n, if x = p.1 ∨ x = p.2 then 1 else 0) = 2 * n - 1 := fun x ↦ by
      rw [← Finset.card_filter]
      simpa [eq_comm, Fintype.card_fin] using card_pair_eq_or x
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hfilt, hcount]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcast : ((n * (2 * n - 1) : ℕ) : ℝ) = (n : ℝ) * (2 * (n : ℝ) - 1) := by
    push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  field_simp [hn_pos.ne']

private lemma fin_sub_val {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  by_cases hba : b.val ≤ a.val
  · simp only [hba, ↓reduceIte]
    exact Fin.sub_val_of_le (Fin.le_def.mpr hba)
  · simp only [hba, ↓reduceIte]
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    have : NeZero n := ⟨hn.ne'⟩
    have hadd : (a - b + b).val = a.val := by rw [sub_add_cancel]
    rw [Fin.val_add] at hadd
    have hlt : (a - b).val < n := (a - b).isLt
    have hb : b.val < n := b.isLt
    have ha : a.val < n := a.isLt
    by_cases hsum : (a - b).val + b.val < n
    · rw [Nat.mod_eq_of_lt hsum] at hadd; omega
    · have hlt2 : (a - b).val + b.val - n < n := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hadd
      omega

private lemma dist_cycleGraph_zero {n : ℕ} [NeZero n] (y : Fin n) :
    (cycleGraph n).dist y 0 = min y.val (n - y.val) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · rw [dist_cycleGraph, fin_sub_val y 0, fin_sub_val 0 y]
    have hy := y.isLt
    have hypos : 0 < y.val := Nat.pos_of_ne_zero (fun h ↦ hy0 (Fin.ext h))
    simp [Nat.not_le.mpr hypos]

private lemma dist_cycleGraph_eq {n : ℕ} (y z : Fin n) :
    (cycleGraph n).dist y z =
      if y.val ≤ z.val then min (z.val - y.val) (n + y.val - z.val)
      else min (y.val - z.val) (n + z.val - y.val) := by
  rw [dist_cycleGraph, fin_sub_val y z, fin_sub_val z y]
  rcases Nat.lt_trichotomy y.val z.val with hlt | heq | hgt
  · have hle : y.val ≤ z.val := le_of_lt hlt
    have hnle : ¬ z.val ≤ y.val := not_le.mpr hlt
    simp [hle, hnle, min_comm]
  · have hfin : y = z := Fin.ext heq
    subst hfin; simp
  · have hle : z.val ≤ y.val := le_of_lt hgt
    have hnle : ¬ y.val ≤ z.val := not_le.mpr hgt
    simp [hle, hnle]

private lemma card_triangle_pairs (k : ℕ) :
    2 * ((Finset.Ico 1 k ×ˢ Finset.Ico 1 (k + 1)).filter fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ k).card =
      k * (k - 1) := by
  let rect := Finset.Ico 1 k ×ˢ Finset.Ico 1 (k + 1)
  let T := rect.filter fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ k
  let C := rect.filter fun p : ℕ × ℕ ↦ k < p.1 + p.2
  have hTC : T.card + C.card = rect.card := by
    have hdisj : Disjoint T C := Finset.disjoint_left.mpr fun p hT hC ↦
      by have := (Finset.mem_filter.mp hT).2; have := (Finset.mem_filter.mp hC).2; omega
    have hunion : T ∪ C = rect := by
      ext p; simp only [T, C, Finset.mem_union, Finset.mem_filter]
      by_cases h : p.1 + p.2 ≤ k
      · simp [h]
      · simp [h, show k < p.1 + p.2 by omega]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbij : T.card = C.card :=
    Finset.card_bij (fun p _ ↦ (k - p.1, k + 1 - p.2))
      (fun ⟨a, b⟩ hp ↦ by
        simp only [T, C, rect, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢
        omega)
      (fun ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq ↦ by
        simp only [T, rect, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp₁ hp₂
        simp only [Prod.mk.injEq] at heq
        ext <;> dsimp <;> omega)
      (fun ⟨a, b⟩ hp ↦ by
        simp only [T, C, rect, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢
        exact ⟨(k - a, k + 1 - b), by omega, by ext <;> dsimp <;> omega⟩)
  have hrect : rect.card = k * (k - 1) := by
    rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico, mul_comm]; simp
  change 2 * T.card = k * (k - 1)
  omega

private lemma badProb_cycleGraph_formula {n : ℕ} (hn : 2 ≤ n) :
    badProb (cycleGraph n) =
      (((2 * n - 1) + (n / 2) * (n / 2 - 1) : ℕ) : ℝ) / (n : ℝ) ^ 2 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact connected_cycleGraph_add_one
  rw [badProb_eq_filter_card, Fintype.card_fin]
  let badFin := Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦
    (cycleGraph n).edist t.2.1 t.2.2 =
      (cycleGraph n).edist t.2.1 t.1 + (cycleGraph n).edist t.1 t.2.2
  let badZero := Finset.univ.filter fun p : Fin n × Fin n ↦
    (cycleGraph n).dist p.1 p.2 = (cycleGraph n).dist p.1 0 + (cycleGraph n).dist 0 p.2
  have hfib : ∀ x : Fin n,
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        (cycleGraph n).edist p.1 p.2 =
          (cycleGraph n).edist p.1 x + (cycleGraph n).edist x p.2).card =
        badZero.card := fun x ↦ by
    refine Finset.card_bij (fun p _ ↦ (p.1 - x, p.2 - x)) ?_ ?_ ?_
    · rintro ⟨y, z⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [← (hconn y z).coe_dist_eq_edist, ← (hconn y x).coe_dist_eq_edist,
        ← (hconn x z).coe_dist_eq_edist, ← Nat.cast_add, Nat.cast_inj] at hp
      simp only [badZero, Finset.mem_filter, Finset.mem_univ, true_and, dist_cycleGraph] at hp ⊢
      have h1 : (y - x) - (z - x) = y - z := by abel
      have h2 : (z - x) - (y - x) = z - y := by abel
      have h3 : (y - x) - 0 = y - x := sub_zero _
      have h4 : 0 - (y - x) = x - y := by abel
      have h5 : 0 - (z - x) = x - z := by abel
      have h6 : (z - x) - 0 = z - x := sub_zero _
      rw [h1, h2, h3, h4, h5, h6]; exact hp
    · rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (sub_left_injective heq.1) (sub_left_injective heq.2)
    · rintro ⟨y, z⟩ hp
      simp only [badZero, Finset.mem_filter, Finset.mem_univ, true_and, dist_cycleGraph] at hp
      refine ⟨(y + x, z + x), ?_, by ext <;> simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← (hconn (y + x) (z + x)).coe_dist_eq_edist,
        ← (hconn (y + x) x).coe_dist_eq_edist,
        ← (hconn x (z + x)).coe_dist_eq_edist, ← Nat.cast_add, Nat.cast_inj]
      simp only [dist_cycleGraph]
      have h1 : (y + x) - (z + x) = y - z := by abel
      have h2 : (z + x) - (y + x) = z - y := by abel
      have h3 : (y + x) - x = y := add_sub_cancel_right y x
      have h4 : x - (y + x) = 0 - y := by abel
      have h5 : x - (z + x) = 0 - z := by abel
      have h6 : (z + x) - x = z := add_sub_cancel_right z x
      rw [h1, h2, h3, h4, h5, h6]; simpa using hp
  have hbad_card : badFin.card = n * badZero.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hsum : ∀ x : Fin n,
        (∑ p : Fin n × Fin n,
          if (cycleGraph n).edist p.1 p.2 =
            (cycleGraph n).edist p.1 x + (cycleGraph n).edist x p.2
          then 1 else 0) = badZero.card := fun x ↦ by rw [← Finset.card_filter]; exact hfib x
    simp_rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let k := n / 2
  let Z0 := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = 0 ∨ p.2 = 0
  let Z1 := Finset.univ.filter fun p : Fin n × Fin n ↦
    0 < p.1.val ∧ 0 < n - p.2.val ∧ p.1.val + (n - p.2.val) ≤ k
  let Z2 := Finset.univ.filter fun p : Fin n × Fin n ↦
    0 < n - p.1.val ∧ 0 < p.2.val ∧ (n - p.1.val) + p.2.val ≤ k
  have hchar : ∀ p : Fin n × Fin n, p ∈ badZero ↔ p ∈ Z0 ∨ p ∈ Z1 ∨ p ∈ Z2 := fun ⟨y, z⟩ ↦ by
    simp only [badZero, Z0, Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [dist_cycleGraph_eq, dist_cycleGraph_zero, (cycleGraph n).dist_comm (u := 0) (v := z),
      dist_cycleGraph_zero]
    have hy := y.isLt; have hz := z.isLt
    rw [show (y = 0) ↔ y.val = 0 from Fin.ext_iff, show (z = 0) ↔ z.val = 0 from Fin.ext_iff]
    simp only [Nat.min_def]
    split_ifs <;> dsimp [k] <;> omega
  have hdisj01 : Disjoint Z0 Z1 := Finset.disjoint_left.mpr fun ⟨y, z⟩ h0 h1 ↦ by
    simp only [Z0, Z1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rcases h0 with hy0 | hz0
    · simp [hy0] at h1
    · have := z.isLt; simp [hz0] at h1; omega
  have hdisj02 : Disjoint Z0 Z2 := Finset.disjoint_left.mpr fun ⟨y, z⟩ h0 h2 ↦ by
    simp only [Z0, Z2, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h2
    rcases h0 with hy0 | hz0
    · have := y.isLt; simp [hy0] at h2; omega
    · simp [hz0] at h2
  have hdisj12 : Disjoint Z1 Z2 := Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
    simp only [Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hpart : badZero.card = Z0.card + Z1.card + Z2.card := by
    have heq : badZero = Z0 ∪ (Z1 ∪ Z2) := by ext p; simp [hchar]
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩),
      Finset.card_union_of_disjoint hdisj12, add_assoc]
  have hZ0_card : Z0.card = 2 * n - 1 := by
    simpa [Z0, Fintype.card_fin] using card_pair_eq_or (0 : Fin n)
  let T := (Finset.Ico 1 k ×ˢ Finset.Ico 1 (k + 1)).filter fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ k
  have hZ1_card : Z1.card = T.card :=
    Finset.card_bij (fun p _ ↦ (p.1.val, n - p.2.val))
      (fun ⟨y, z⟩ hyz ↦ by
        simp only [Z1, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_Ico] at hyz ⊢
        omega)
      (fun p₁ _ p₂ _ heq ↦ by
        have hz1 := p₁.2.isLt; have hz2 := p₂.2.isLt
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Fin.ext heq.1) (Fin.ext (by omega)))
      (fun ⟨a, b⟩ hab ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hab
        refine ⟨(⟨a, by omega⟩, ⟨n - b, by omega⟩), ?_, ?_⟩
        · simp only [Z1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext
          · rfl
          · dsimp; omega)
  have hZ2_card : Z2.card = Z1.card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun ⟨y, z⟩ hp ↦ by
        simp only [Z2, Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.1, hp.1, by omega⟩)
      (fun _ _ _ _ heq ↦ by simp only [Prod.mk.injEq] at heq; ext <;> simp [heq])
      (fun ⟨y, z⟩ hp ↦ by
        simp only [Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(z, y), ?_, rfl⟩
        simp only [Z2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp.2.1, hp.1, by rw [add_comm]; exact hp.2.2⟩)
  have hbadZero_card : badZero.card = (2 * n - 1) + k * (k - 1) := by
    have hT : 2 * T.card = k * (k - 1) := card_triangle_pairs k
    rw [hpart, hZ0_card, hZ2_card, hZ1_card]
    omega
  change (badFin.card : ℝ) / (n : ℝ) ^ 3 = _
  rw [hbad_card, hbadZero_card]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  dsimp [k]
  push_cast
  field_simp [hn_pos.ne']

/-- Exact bad-triple probability for even cycles `C_{2k}` (`k ≥ 2`):
`badProb (cycleGraph (2 * k)) = (k * (k + 3) - 1) / (4 * k^2)`. -/
theorem badProb_cycleGraph_even {k : ℕ} (hk : 2 ≤ k) :
    badProb (cycleGraph (2 * k)) =
      ((k : ℝ) * ((k : ℝ) + 3) - 1) / (4 * (k : ℝ) ^ 2) := by
  have h := badProb_cycleGraph_formula (n := 2 * k) (by omega)
  rw [h, show 2 * k / 2 = k by omega]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * (2 * k)), Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  ring

/-- Exact bad-triple probability for odd cycles `C_{2k+1}` (`k ≥ 1`):
`badProb (cycleGraph (2 * k + 1)) = (k * (k + 3) + 1) / (2 * k + 1)^2`. -/
theorem badProb_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    badProb (cycleGraph (2 * k + 1)) =
      ((k : ℝ) * ((k : ℝ) + 3) + 1) / (2 * (k : ℝ) + 1) ^ 2 := by
  have h := badProb_cycleGraph_formula (n := 2 * k + 1) (by omega)
  rw [h, show (2 * k + 1) / 2 = k by omega]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * (2 * k + 1)), Nat.cast_sub hk]
  push_cast
  ring

/-- Asymptotic limit of the bad-triple probability for cycles:
`lim_{k → ∞} p(C_k) = 1 / 4`. -/
theorem tendsto_badProb_cycleGraph :
    Filter.Tendsto (fun k : ℕ ↦ badProb (cycleGraph k)) Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have heven : Filter.Tendsto (fun k : ℕ ↦ badProb (cycleGraph (2 * k)))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
    have hfun : ∀ᶠ k : ℕ in Filter.atTop,
        badProb (cycleGraph (2 * k)) =
          1 / 4 + 3 / (4 * (k : ℝ)) - 1 / (4 * (k : ℝ) ^ 2) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      rw [badProb_cycleGraph_even hk]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk0]
    rw [Filter.tendsto_congr' hfun]
    have h1 := tendsto_const_div_natCast_atTop (3 / 4 : ℝ)
    have h2 : Filter.Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) / ((k : ℝ) * (k : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop)
    have hcomb := (tendsto_const_nhds (x := (1 / 4 : ℝ))).add h1 |>.sub h2
    simp only [add_zero, sub_zero] at hcomb
    exact hcomb.congr fun k ↦ by ring
  have hodd : Filter.Tendsto (fun k : ℕ ↦ badProb (cycleGraph (2 * k + 1)))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
    have hfun : ∀ᶠ k : ℕ in Filter.atTop,
        badProb (cycleGraph (2 * k + 1)) =
          ((1 : ℝ) + 3 / (k : ℝ) + 1 / (k : ℝ) ^ 2) / ((2 : ℝ) + 1 / (k : ℝ)) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      rw [badProb_cycleGraph_odd hk]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk0]
    rw [Filter.tendsto_congr' hfun]
    have hinv := tendsto_const_div_natCast_atTop 1
    have h3 := tendsto_const_div_natCast_atTop 3
    have hsq : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) Filter.atTop (nhds 0) := by
      simpa [pow_two, div_mul_div_comm] using hinv.mul hinv
    have hnum : Filter.Tendsto
        (fun k : ℕ ↦ (1 : ℝ) + 3 / (k : ℝ) + 1 / (k : ℝ) ^ 2) Filter.atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h3).add hsq
    have hden : Filter.Tendsto (fun k : ℕ ↦ ((2 : ℝ) + 1 / (k : ℝ)) ^ 2)
        Filter.atTop (nhds 4) := by
      have h2 : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) + 1 / (k : ℝ)) Filter.atTop (nhds 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hinv
      convert h2.pow 2 using 1
      norm_num
    have hdiv := hnum.div hden (by norm_num)
    simpa [Pi.div_def] using hdiv
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := heven ε hε
  obtain ⟨K₂, hK₂⟩ := hodd ε hε
  refine ⟨max (2 * K₁) (2 * K₂ + 1), fun m hm ↦ ?_⟩
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact hK₁ k (by omega)
  · exact hK₂ k (by omega)

/-- Open problem from the end of Section 5:
whether `liminf_{k → ∞} gp_□(C_k) / log_k 2 > 1` in `EReal` (guarding unbounded `liminf` on `ℝ`). -/
@[expose] noncomputable def cycleLimsupRatioConjecture : Prop :=
  (1 : EReal) < Filter.liminf
    (fun k : ℕ ↦ ((gpBoxLimsup (cycleGraph k) / Real.logb (k : ℝ) 2 : ℝ) : EReal))
    Filter.atTop

/-- Definitional expansion of `cycleLimsupRatioConjecture`. -/
theorem cycleLimsupRatioConjecture_def :
    cycleLimsupRatioConjecture ↔
      (1 : EReal) < Filter.liminf
        (fun k : ℕ ↦ ((gpBoxLimsup (cycleGraph k) / Real.logb (k : ℝ) 2 : ℝ) : EReal))
        Filter.atTop :=
  Iff.rfl

/-- Characterization of `cycleLimsupRatioConjecture`. -/
@[simp]
theorem cycleLimsupRatioConjecture_iff :
    cycleLimsupRatioConjecture ↔
      (1 : EReal) < Filter.liminf
        (fun k : ℕ ↦ ((gpBoxLimsup (cycleGraph k) / Real.logb (k : ℝ) 2 : ℝ) : EReal))
        Filter.atTop :=
  Iff.rfl

end ExplicitBadProb

/-! ### 2. Star-Graph Errata 4 & 5 Repairs and Counterexamples -/

section StarErrata

private lemma edist_starGraph_zero_left {k : ℕ} {v : Fin (k + 1)} (hv : v ≠ 0) :
    (starGraph (0 : Fin (k + 1))).edist 0 v = 1 := by
  simp [edist_starGraph, hv.symm]

private lemma edist_starGraph_zero_right {k : ℕ} {u : Fin (k + 1)} (hu : u ≠ 0) :
    (starGraph (0 : Fin (k + 1))).edist u 0 = 1 := by
  simp [edist_starGraph, hu]

private lemma edist_starGraph_leaves {k : ℕ} {u v : Fin (k + 1)}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    (starGraph (0 : Fin (k + 1))).edist u v = 2 := by
  simp [edist_starGraph, huv, hu, hv]

private lemma starGraph_edist_eq_zero_iff {k : ℕ} (y z : Fin (k + 1)) :
    ((starGraph (0 : Fin (k + 1))).edist y z =
      (starGraph (0 : Fin (k + 1))).edist y 0 +
        (starGraph (0 : Fin (k + 1))).edist 0 z) ↔ ¬ (y = z ∧ y ≠ 0) := by
  constructor
  · rintro heq ⟨rfl, hy0⟩
    rw [edist_self, edist_starGraph_zero_right hy0, edist_starGraph_zero_left hy0] at heq
    exact absurd heq (by decide)
  · intro h
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · have hyz : y ≠ z := fun heq ↦ h ⟨heq, hy0⟩
        rw [edist_starGraph_leaves hy0 hz0 hyz, edist_starGraph_zero_right hy0,
          edist_starGraph_zero_left hz0]
        decide

private lemma starGraph_edist_eq_leaf_iff {k : ℕ} {x : Fin (k + 1)} (hx0 : x ≠ 0)
    (y z : Fin (k + 1)) :
    ((starGraph (0 : Fin (k + 1))).edist y z =
      (starGraph (0 : Fin (k + 1))).edist y x +
        (starGraph (0 : Fin (k + 1))).edist x z) ↔ (y = x ∨ z = x) := by
  constructor
  · intro heq
    by_contra hno
    rw [not_or] at hno
    have hyx : y ≠ x := hno.1
    have hzx : z ≠ x := hno.2
    rcases eq_or_ne y 0 with rfl | hy0 <;> rcases eq_or_ne z 0 with rfl | hz0
    · rw [edist_self, edist_starGraph_zero_left hx0, edist_starGraph_zero_right hx0] at heq
      exact absurd heq (by decide)
    · rw [edist_starGraph_zero_left hz0, edist_starGraph_zero_left hx0,
        edist_starGraph_leaves hx0 hz0 hzx.symm] at heq
      exact absurd heq (by decide)
    · rw [edist_starGraph_zero_right hy0, edist_starGraph_leaves hy0 hx0 hyx,
        edist_starGraph_zero_right hx0] at heq
      exact absurd heq (by decide)
    · by_cases hyz : y = z
      · subst hyz
        rw [edist_self, edist_starGraph_leaves hy0 hx0 hyx,
          edist_starGraph_leaves hx0 hy0 hzx.symm] at heq
        exact absurd heq (by decide)
      · rw [edist_starGraph_leaves hy0 hz0 hyz, edist_starGraph_leaves hy0 hx0 hyx,
          edist_starGraph_leaves hx0 hz0 hzx.symm] at heq
        exact absurd heq (by decide)
  · rintro (rfl | rfl) <;> simp

/-- Exact bad-triple probability for the `k`-leaf star graph `S_k = starGraph (0 : Fin (k + 1))`:
`badProb (starGraph (0 : Fin (k + 1))) = (3 * k^2 + 2 * k + 1) / (k + 1)^3` (Erratum 4 repair). -/
theorem badProb_starGraph {k : ℕ} :
    badProb (starGraph (0 : Fin (k + 1))) =
      (3 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1) / ((k : ℝ) + 1) ^ 3 := by
  classical
  rw [badProb_eq_filter_card, Fintype.card_fin]
  let G := starGraph (0 : Fin (k + 1))
  let bad := Finset.univ.filter fun t : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) ↦
    G.edist t.2.1 t.2.2 = G.edist t.2.1 t.1 + G.edist t.1 t.2.2
  have hfib0 :
      (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) ↦
        G.edist p.1 p.2 = G.edist p.1 0 + G.edist 0 p.2).card = k ^ 2 + k + 1 := by
    let S := Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) ↦
      G.edist p.1 p.2 = G.edist p.1 0 + G.edist 0 p.2
    let C := (Finset.univ.erase (0 : Fin (k + 1))).image fun y ↦ (y, y)
    have hdisj : Disjoint S C := Finset.disjoint_left.mpr fun ⟨y, z⟩ hS hC ↦ by
      simp only [S, G, Finset.mem_filter, Finset.mem_univ, true_and,
        starGraph_edist_eq_zero_iff] at hS
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hC
      rw [Finset.mem_erase] at hw
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      exact hS ⟨rfl, hw.1⟩
    have hunion : S ∪ C = Finset.univ := by
      ext ⟨y, z⟩
      simp only [S, C, G, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        starGraph_edist_eq_zero_iff, Finset.mem_image, Finset.mem_erase, iff_true]
      by_cases hyz : y = z
      · by_cases hy0 : y = 0
        · subst hyz; subst hy0; left; simp
        · right; exact ⟨y, ⟨hy0, trivial⟩, Prod.ext rfl hyz⟩
      · left; simp [hyz]
    have hsum : S.card + C.card = (k + 1) * (k + 1) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    have hCcard : C.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hpow : k ^ 2 + k + 1 + k = (k + 1) * (k + 1) := by ring
    change S.card = _; omega
  have hfib_leaf : ∀ x : Fin (k + 1), x ≠ 0 →
      (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) ↦
        G.edist p.1 p.2 = G.edist p.1 x + G.edist x p.2).card = 2 * k + 1 := by
    intro x hx0
    have hfilt :
        (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) ↦
          G.edist p.1 p.2 = G.edist p.1 x + G.edist x p.2) =
        Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 = x ∨ p.2 = x := by
      ext ⟨y, z⟩
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and,
        starGraph_edist_eq_leaf_iff hx0]
    rw [hfilt, card_pair_eq_or x, Fintype.card_fin]
    omega
  have htotal : bad.card = 3 * k ^ 2 + 2 * k + 1 := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have h0 :
        (∑ p : Fin (k + 1) × Fin (k + 1),
          if G.edist p.1 p.2 = G.edist p.1 0 + G.edist 0 p.2 then 1 else 0) =
          k ^ 2 + k + 1 := by rw [← Finset.card_filter]; exact hfib0
    have hsucc : ∀ i : Fin k,
        (∑ p : Fin (k + 1) × Fin (k + 1),
          if G.edist p.1 p.2 = G.edist p.1 i.succ + G.edist i.succ p.2 then 1 else 0) =
          2 * k + 1 := fun i ↦ by
      rw [← Finset.card_filter]; exact hfib_leaf i.succ (Fin.succ_ne_zero i)
    change (∑ p : Fin (k + 1) × Fin (k + 1), _) + ∑ i : Fin k, _ = _
    rw [h0]
    simp_rw [hsucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  change (bad.card : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 3 = _
  rw [htotal]; push_cast; ring

/-- Counterexample to the paper's star probability formula (Erratum 4): at `k = 1`,
`badProb (starGraph (0 : Fin 2)) = 3 / 4`, whereas the paper's formula
`1 / (k + 1) + (k / (k + 1)) * ((2 * k + 1) / (k + 1)^2)` evaluates to `7 / 8`. -/
theorem badProb_starGraph_one_ne_paper :
    badProb (starGraph (0 : Fin (1 + 1))) ≠
      1 / ((1 : ℝ) + 1) + ((1 : ℝ) / ((1 : ℝ) + 1)) * ((2 * (1 : ℝ) + 1) / ((1 : ℝ) + 1) ^ 2) := by
  rw [badProb_starGraph]
  norm_num

/-- Universal negation of the paper's star probability formula. -/
theorem not_forall_badProb_starGraph_paper :
    ¬ ∀ k : ℕ, 1 ≤ k →
      badProb (starGraph (0 : Fin (k + 1))) =
        1 / ((k : ℝ) + 1) +
          ((k : ℝ) / ((k : ℝ) + 1)) * ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) :=
  fun h ↦ badProb_starGraph_one_ne_paper (by simpa using h 1 le_rfl)

private lemma enat_two_mul_inj {u v : ℕ∞} (h : 2 * u = 2 * v) : u = v := by
  have htop : (2 : ℕ∞) * ⊤ = ⊤ := by decide
  cases u with
  | top =>
    cases v with
    | top => rfl
    | coe b => rw [htop] at h; cases h
  | coe a =>
    cases v with
    | top => rw [htop] at h; cases h
    | coe b => norm_cast at h; congr 1; omega

private lemma generalPositionNumber_boxPower_completeGraph_le_starGraph (k n : ℕ) :
    (boxPower n (completeGraph (Fin k))).generalPositionNumber ≤
      (boxPower n (starGraph (0 : Fin (k + 1)))).generalPositionNumber := by
  classical
  let G := boxPower n (completeGraph (Fin k))
  let H := boxPower n (starGraph (0 : Fin (k + 1)))
  let φ : (Fin n → Fin k) → (Fin n → Fin (k + 1)) := fun x i ↦ (x i).succ
  have hinj : Function.Injective φ := fun x y heq ↦
    funext fun i ↦ Fin.succ_injective _ (congrFun heq i)
  have hedist_step : ∀ u v : Fin k,
      (starGraph (0 : Fin (k + 1))).edist u.succ v.succ =
        2 * (completeGraph (Fin k)).edist u v := fun u v ↦ by
    rw [edist_starGraph]
    by_cases huv : u = v
    · subst huv; simp
    · have hsuc : u.succ ≠ v.succ := fun h ↦ huv (Fin.succ_injective _ h)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsuc h)),
        ite_eq_right_iff.mpr (by
          rintro (h | h)
          · exact (Fin.succ_ne_zero u h).elim
          · exact (Fin.succ_ne_zero v h).elim),
        edist_eq_one_iff_adj.mpr huv]
      norm_num
  have hedist : ∀ x y : Fin n → Fin k, H.edist (φ x) (φ y) = 2 * G.edist x y := fun x y ↦ by
    change (boxPower n (starGraph (0 : Fin (k + 1)))).edist (φ x) (φ y) =
      2 * (boxPower n (completeGraph (Fin k))).edist x y
    rw [boxPower_def, boxPower_def, edist_piBoxProd, edist_piBoxProd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hedist_step (x i) (y i)
  obtain ⟨S, hS, hScard⟩ := G.exists_isGeneralPositionSet_ncard_eq
  have himg_gp : H.IsGeneralPositionSet (φ '' S) := by
    rw [isGeneralPositionSet_iff_edist_ne] at hS ⊢
    rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ hreach hzx hzy heq
    have hreach' : G.Reachable x y := by
      have hne : H.edist (φ x) (φ y) ≠ ⊤ := edist_ne_top_iff_reachable.mpr hreach
      rw [hedist] at hne
      exact edist_ne_top_iff_reachable.mp fun htop ↦ hne (by rw [htop]; simp)
    apply hS hx hy hz hreach' (fun h ↦ hzx (congrArg φ h)) (fun h ↦ hzy (congrArg φ h))
    rw [hedist, hedist, hedist, ← mul_add] at heq
    exact enat_two_mul_inj heq
  rw [← hScard, ← Set.ncard_image_of_injective S hinj]
  exact himg_gp.ncard_le_generalPositionNumber

/-- Repaired star-graph logarithmic lower bound (Erratum 5 repair): for `k ≥ 2`,
`log_{k+1}(((2*k - 1)/k^2)^{-1/2}) ≤ gp_□(S_k)`. -/
theorem gpBoxLimsup_starGraph_ge {k : ℕ} (hk : 2 ≤ k) :
    Real.logb ((k + 1 : ℕ) : ℝ) (((2 * (k : ℝ) - 1) / (k : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) ≤
      gpBoxLimsup (starGraph (0 : Fin (k + 1))) := by
  have hk1 : 1 ≤ k := by omega
  have hconnK : (completeGraph (Fin k)).Connected := @connected_top (Fin k) ⟨⟨0, by omega⟩⟩
  have hcardK : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  have hcardS : 2 ≤ Fintype.card (Fin (k + 1)) := by rw [Fintype.card_fin]; omega
  let p' : ℝ := (2 * (k : ℝ) - 1) / (k : ℝ) ^ 2
  have hp'_pos : 0 < p' := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [p']; apply div_pos <;> nlinarith
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) * p' ^ (-(n : ℝ) / 2) ≤
        ((boxPower n (starGraph (0 : Fin (k + 1)))).generalPositionNumber : ℝ) := by
    intro n _
    have h1 := half_badProb_rpow_le_generalPositionNumber_boxPower hconnK hcardK n
    rw [badProb_completeGraph hk1] at h1
    have h2 :
        ((boxPower n (completeGraph (Fin k))).generalPositionNumber : ℝ) ≤
          ((boxPower n (starGraph (0 : Fin (k + 1)))).generalPositionNumber : ℝ) := by
      exact_mod_cast generalPositionNumber_boxPower_completeGraph_le_starGraph k n
    exact h1.trans h2
  simpa [Fintype.card_fin] using logb_rpow_le_gpBoxLimsup_of_boxPower hcardS hp'_pos hbound

/-- Counterexample to the paper's base-`2` star bound (Erratum 5): at `k = 8`,
`log_2(((2*8 - 1)/8^2)^{-1/2}) = log_2(8/√15) > 1 ≥ gp_□(S_8)`. -/
theorem not_logb_two_le_gpBoxLimsup_starGraph_eight :
    ¬ (Real.logb 2 (((2 * (8 : ℝ) - 1) / (8 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) ≤
      gpBoxLimsup (starGraph (0 : Fin (8 + 1)))) := by
  intro hle
  have hgp_le : gpBoxLimsup (starGraph (0 : Fin (8 + 1))) ≤ 1 :=
    gpBoxLimsup_le_one (starGraph (0 : Fin (8 + 1))) (by rw [Fintype.card_fin]; omega)
  have h1_lt : 1 < Real.logb 2 (((2 * (8 : ℝ) - 1) / (8 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity)]
    have hsq : (4 : ℝ) < (((2 * (8 : ℝ) - 1) / (8 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hpos : 0 ≤ ((2 * (8 : ℝ) - 1) / (8 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by positivity
    simpa using (show (2 : ℝ) < ((2 * (8 : ℝ) - 1) / (8 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) by nlinarith)
  linarith

/-- Universal negation of the paper's base-`2` star bound. -/
theorem not_forall_logb_two_le_gpBoxLimsup_starGraph :
    ¬ ∀ k : ℕ, 2 ≤ k →
      Real.logb 2 (((2 * (k : ℝ) - 1) / (k : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) ≤
        gpBoxLimsup (starGraph (0 : Fin (k + 1))) :=
  fun h ↦ not_logb_two_le_gpBoxLimsup_starGraph_eight (by simpa using h 8 (by omega))

end StarErrata

end Papers.arxiv_1907_04535

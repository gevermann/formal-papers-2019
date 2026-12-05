module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Simon Rubinstein-Salzedo,
   "Diophantine Tuples over $\mathbb{Z}_p$", arXiv:1902.09048 (v1),
   https://arxiv.org/abs/1902.09048. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_1902_09048.CharacterBounds
public import Papers.arxiv_1902_09048.Reduction

import Mathlib.Data.Nat.PrimeFin

/-!
# Higher $D(r)$ $m$-Tuples ($m \ge 4$) and General-$m$ Asymptotics

This module formalizes the asymptotic theory of $\mathrm{dioph}_m^r$ for general $m \ge 3$
(`arXiv:1902.09048v1` §6–§7) over finite fields, $\mathbb{Z}_p$, and local-field valuation rings
$\mathcal{O}_K$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1902_09048.diophErrorConst`,
  `Papers.arxiv_1902_09048.abs_diophFin_sub_inv_two_pow_choose_le`,
  `Papers.arxiv_1902_09048.abs_diophLocalRing_sub_inv_two_pow_choose_le`: uniform $O(|F|^{-1/2})$
  and $O(|\kappa_K|^{-1/2})$ bounds on $\mathrm{dioph}_m^r - 2^{-\binom{m}{2}}$ for $r \ne 0$.
* `Papers.arxiv_1902_09048.exists_diophFin_zmod_sub_inv_two_pow_choose_le`,
  `Papers.arxiv_1902_09048.isBigO_diophFin_zmod_sub_inv_two_pow_choose`,
  `Papers.arxiv_1902_09048.exists_diophPadic_sub_inv_two_pow_choose_le`,
  `Papers.arxiv_1902_09048.isBigO_diophPadic_sub_inv_two_pow_choose`,
  `Papers.arxiv_1902_09048.isBigO_diophLocalRing_sub_inv_two_pow_choose`: quantitative and
  asymptotic $2^{-\binom{m}{2}} + O(p^{-1/2})$ formulas for nonzero $r \in \mathbb{Z}$.
* `Papers.arxiv_1902_09048.not_isBigO_diophFin_zmod_zero_sub_inv_two_pow_choose`,
  `Papers.arxiv_1902_09048.not_isBigO_diophPadic_zero_sub_inv_two_pow_choose`,
  `Papers.arxiv_1902_09048.not_isBigO_diophPadic_four_zero_sub_inv_sixty_four`,
  `Papers.arxiv_1902_09048.not_isBigO_diophLocalRing_zero_sub_inv_two_pow_choose`: counterexamples
  at $r = 0$ witnessing the necessity of $r \ne 0$.

## Source correspondence

* §6, Theorem 6.1 (`main.tex` lines 669–674): `abs_diophFin_sub_inv_two_pow_choose_le`,
  `exists_diophFin_zmod_sub_inv_two_pow_choose_le`,
  `isBigO_diophFin_zmod_sub_inv_two_pow_choose`.
* §6, $\mathbb{Z}_p$ asymptotic (`main.tex` line 675):
  `exists_diophPadic_sub_inv_two_pow_choose_le`, `isBigO_diophPadic_sub_inv_two_pow_choose`.
* §7, second asymptotic theorem (`main.tex` lines 775–779):
  `isBigO_diophLocalRing_sub_inv_two_pow_choose`.

## Formalization notes

* In `arXiv:1902.09048v1` §6–§7 (`main.tex` lines 673–689, 775–778), the asymptotic formulas
  $2^{-\binom{m}{2}} + O(p^{-1/2})$ ($m \ge 3$) and $1/64 + O(p^{-1/2})$ ($m = 4$) require
  $r \ne 0$: at $r = 0$,
  $\mathrm{dioph}_m^0 \ge 2 ((q - 1) / (2 q))^m \to 2^{1 - m} > 2^{-\binom{m}{2}}$
  for all $m \ge 3$, witnessed by `not_isBigO_diophFin_zmod_zero_sub_inv_two_pow_choose`,
  `not_isBigO_diophPadic_zero_sub_inv_two_pow_choose`,
  `not_isBigO_diophPadic_four_zero_sub_inv_sixty_four`, and
  `not_isBigO_diophLocalRing_zero_sub_inv_two_pow_choose`.
-/

public section

open MeasureTheory ValuativeRel IsNonarchimedeanLocalField

namespace Papers.arxiv_1902_09048

/-! ### General-$m$ Finite-Field, $p$-adic, and Local-Ring Asymptotic Bounds -/

/-- Explicit finite-field error constant for $|\mathrm{dioph}_m^r(F) - 2^{-\binom{m}{2}}|$:
$C_m = 12 m^2 + m + 2 \binom{m}{2}$. -/
def diophErrorConst (m : ℕ) : ℝ :=
  12 * (m : ℝ) ^ 2 + (m : ℝ) + 2 * (m.choose 2 : ℝ)

/-- Unfolding equation for `diophErrorConst`. -/
theorem diophErrorConst_def (m : ℕ) :
    diophErrorConst m = 12 * (m : ℝ) ^ 2 + (m : ℝ) + 2 * (m.choose 2 : ℝ) := by
  rfl

/-- Nonnegativity of `diophErrorConst m`. -/
theorem diophErrorConst_nonneg (m : ℕ) : 0 ≤ diophErrorConst m := by
  rw [diophErrorConst_def]; positivity

private def upperPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun e : Fin m × Fin m ↦ e.1 < e.2

private theorem card_upperPairs (m : ℕ) : (upperPairs m).card = m.choose 2 := by
  have hbij : (upperPairs m).card = ((Finset.univ : Finset (Fin m)).powersetCard 2).card := by
    refine Finset.card_bij (fun e _ ↦ {e.1, e.2}) ?_ ?_ ?_
    · intro e he
      rw [upperPairs, Finset.mem_filter] at he
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair he.2.ne⟩
    · intro e₁ he₁ e₂ he₂ heq
      rw [upperPairs, Finset.mem_filter] at he₁ he₂
      have hm1 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
      have hm2 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset (Fin m)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exact absurd (h1.trans h2.symm) he₁.2.ne
      · exact Prod.ext h1 h2
      · exact absurd (lt_trans (h1 ▸ he₂.2 : e₂.1 < e₁.1) (h2 ▸ he₁.2 : e₁.1 < e₂.1)) (lt_irrefl _)
      · exact absurd (h1.trans h2.symm) he₁.2.ne
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          by simpa using Finset.pair_comm y x⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

private theorem isDrTuple_iff_upperPairs {R : Type*} [CommRing R] {m : ℕ} (r : R)
    (a : Fin m → R) :
    IsDrTuple r a ↔ ∀ e ∈ upperPairs m, IsSquare (a e.1 * a e.2 + r) := by
  rw [isDrTuple_def]
  constructor
  · intro h e he
    rw [upperPairs, Finset.mem_filter] at he
    exact h e.1 e.2 he.2
  · intro h i j hij
    exact h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)

private noncomputable def finEraseEquiv {F : Type*} {m : ℕ} (k : Fin m) :
    (Fin m → F) ≃ F × ({i : Fin m // i ≠ k} → F) where
  toFun a := (a k, fun i ↦ a i.1)
  invFun p i := by
    classical
    exact if h : i = k then p.1 else p.2 ⟨i, h⟩
  left_inv a := by
    ext i
    classical
    by_cases h : i = k <;> simp [h]
  right_inv p := by
    classical
    ext x
    · simp
    · simp [x.2]

private theorem finEraseEquiv_apply_ne {F : Type*} {m : ℕ} (k : Fin m) (x : F)
    (b : {i : Fin m // i ≠ k} → F) {i : Fin m} (hi : i ≠ k) :
    (finEraseEquiv k).symm (x, b) i = b ⟨i, hi⟩ := by
  change (if h : i = k then x else b ⟨i, h⟩) = _
  simp [hi]

private theorem finEraseEquiv_apply_eq {F : Type*} {m : ℕ} (k : Fin m) (x : F)
    (b : {i : Fin m // i ≠ k} → F) :
    (finEraseEquiv k).symm (x, b) k = x := by
  change (if h : k = k then x else b ⟨k, h⟩) = x
  simp

private theorem card_ne_zero_in_sub {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {m : ℕ}
    (k : Fin m) :
    (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ ∃ i, b i = 0).card ≤
      (m - 1) * Fintype.card F ^ (m - 2) := by
  classical
  have hsub : Finset.univ.filter (fun b : {i : Fin m // i ≠ k} → F ↦ ∃ i, b i = 0) ⊆
      Finset.univ.biUnion (fun i : {i : Fin m // i ≠ k} ↦
        Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ b i = 0) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨i, hi⟩ := hb.2
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hcard_slice (i : {i : Fin m // i ≠ k}) :
      (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ b i = 0).card =
        Fintype.card F ^ (m - 2) := by
    have hm1 : 1 ≤ m := Fin.pos k
    have hc_sub : Fintype.card {j : Fin m // j ≠ k} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    let e1 : {b : {j : Fin m // j ≠ k} → F // b i = 0} ≃
        ({j : {j : Fin m // j ≠ k} // j ≠ i} → F) :=
      { toFun b j := b.1 j.1
        invFun g := ⟨fun j ↦ if hj : j = i then 0 else g ⟨j, hj⟩, by simp⟩
        left_inv b := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [b.2]
          · simp [hj]
        right_inv g := by
          ext j
          simp [j.2] }
    rw [← Fintype.card_coe]
    have hcoe_eq : Fintype.card (Finset.univ.filter fun b : {j : Fin m // j ≠ k} → F ↦ b i = 0) =
        Fintype.card {b : {j : Fin m // j ≠ k} → F // b i = 0} := by
      refine Fintype.card_congr
        ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
         fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcoe_eq, Fintype.card_congr e1, Fintype.card_fun, Fintype.card_subtype_compl, hc_sub]
    simp [Nat.sub_sub]
  have hc_idx : (Finset.univ : Finset {i : Fin m // i ≠ k}).card = m - 1 := by
    rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  calc (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ ∃ i, b i = 0).card
      ≤ (Finset.univ.biUnion fun i : {i : Fin m // i ≠ k} ↦
          Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ b i = 0).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ i : {i : Fin m // i ≠ k},
          (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ b i = 0).card :=
          Finset.card_biUnion_le
    _ = (m - 1) * Fintype.card F ^ (m - 2) := by
          rw [Finset.sum_congr rfl fun i _ ↦ hcard_slice i, Finset.sum_const, hc_idx, smul_eq_mul]

private theorem card_not_inj_in_sub {F : Type*} [Fintype F] [DecidableEq F] {m : ℕ}
    (k : Fin m) :
    (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ ¬ Function.Injective b).card ≤
      (m - 1).choose 2 * Fintype.card F ^ (m - 2) := by
  classical
  let P : Finset ({i : Fin m // i ≠ k} × {i : Fin m // i ≠ k}) :=
    (Finset.univ : Finset ({i : Fin m // i ≠ k} × {i : Fin m // i ≠ k})).filter
      fun p ↦ p.1.1 < p.2.1
  have hsub : Finset.univ.filter (fun b : {i : Fin m // i ≠ k} → F ↦ ¬ Function.Injective b) ⊆
      P.biUnion (fun p ↦
        Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ b p.1 = b p.2) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    simp only [Function.Injective, not_forall] at hb
    obtain ⟨i, j, hij, hne⟩ := hb.2
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hlt
    · exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩⟩
  have hcard_slice (p : {i : Fin m // i ≠ k} × {i : Fin m // i ≠ k}) (hp : p ∈ P) :
      (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ b p.1 = b p.2).card =
        Fintype.card F ^ (m - 2) := by
    rw [Finset.mem_filter] at hp
    have hpne : p.1 ≠ p.2 := fun h ↦ absurd (congrArg Subtype.val h) hp.2.ne
    have hc_sub : Fintype.card {j : Fin m // j ≠ k} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
    let e1 : {b : {j : Fin m // j ≠ k} → F // b p.1 = b p.2} ≃
        ({j : {j : Fin m // j ≠ k} // j ≠ p.1} → F) :=
      { toFun b j := b.1 j.1
        invFun g := ⟨fun j ↦ if hj : j = p.1 then g ⟨p.2, hpne.symm⟩ else g ⟨j, hj⟩,
          by simp [hpne.symm]⟩
        left_inv b := by
          ext j
          by_cases hj : j = p.1
          · subst hj; simpa using b.2.symm
          · simp [hj]
        right_inv g := by
          ext j
          simp [j.2] }
    rw [← Fintype.card_coe]
    have hcoe_eq : Fintype.card (Finset.univ.filter fun b : {j : Fin m // j ≠ k} → F ↦
        b p.1 = b p.2) = Fintype.card {b : {j : Fin m // j ≠ k} → F // b p.1 = b p.2} := by
      refine Fintype.card_congr
        ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
         fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcoe_eq, Fintype.card_congr e1, Fintype.card_fun, Fintype.card_subtype_compl, hc_sub]
    simp [Nat.sub_sub]
  have hP_card : P.card = (m - 1).choose 2 := by
    have hc_sub : Fintype.card {j : Fin m // j ≠ k} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
    have hbij : P.card = ((Finset.univ : Finset {j : Fin m // j ≠ k}).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        have hne : p.1 ≠ p.2 := fun h ↦ absurd (congrArg Subtype.val h) hp.2.ne
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_filter] at hp₁ hp₂
        have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset {j : Fin m // j ≠ k}) :=
          heq ▸ Finset.mem_insert_self _ _
        have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset {j : Fin m // j ≠ k}) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · exact absurd (congrArg Subtype.val (h1.trans h2.symm)) hp₁.2.ne
        · exact Prod.ext h1 h2
        · exact absurd (lt_trans (congrArg Subtype.val h1 ▸ hp₂.2 : p₂.1.1 < p₁.1.1)
            (congrArg Subtype.val h2 ▸ hp₁.2 : p₁.1.1 < p₂.1.1)) (lt_irrefl _)
        · exact absurd (congrArg Subtype.val (h1.trans h2.symm)) hp₁.2.ne
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
        have hcoe : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
        rcases lt_or_gt_of_ne hcoe with hlt | hlt
        · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            by simpa using Finset.pair_comm y x⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, hc_sub]
  calc (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ ¬ Function.Injective b).card
      ≤ (P.biUnion fun p ↦
          Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ b p.1 = b p.2).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ b p.1 = b p.2).card :=
          Finset.card_biUnion_le
    _ = (m - 1).choose 2 * Fintype.card F ^ (m - 2) := by
          rw [Finset.sum_congr rfl fun p hp ↦ hcard_slice p hp, Finset.sum_const, hP_card,
            smul_eq_mul]

/-- Uniform finite-field asymptotic bound: over any finite field $F$ of odd characteristic, for
all $m : \mathbb{N}$ and all $r \ne 0$ in $F$,
$|\mathrm{dioph}_m^r(F) - 2^{-\binom{m}{2}}| \le \mathrm{diophErrorConst}\,m / \sqrt{|F|}$. -/
theorem abs_diophFin_sub_inv_two_pow_choose_le {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) (m : ℕ) {r : F} (hr : r ≠ 0) :
    |diophFin F m r - 1 / (2 : ℝ) ^ (m.choose 2)| ≤
      diophErrorConst m / Real.sqrt (Nat.card F : ℝ) := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  set q : ℕ := Fintype.card F
  have hcardF : (Nat.card F : ℝ) = (q : ℝ) := by rw [Nat.card_eq_fintype_card]
  rw [hcardF]
  have hq3 : 3 ≤ q := by
    obtain ⟨h3, hle⟩ := ringChar_ge_three_and_le_natCard hchar
    rw [Nat.card_eq_fintype_card] at hle
    exact h3.trans hle
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ q))
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hchoose : m.choose 2 = 0 := Nat.choose_eq_zero_of_lt hm2
    have hdioph1 : diophFin F m r = 1 := by
      have huniv : diophTupleSet m r = Set.univ := by
        ext a
        rw [diophTupleSet_def, Set.mem_ofPred_eq, isDrTuple_def]
        refine iff_true_intro fun i j hij ↦ absurd (by omega : i = j) hij.ne
      rw [diophFin_eq_natCard_div, huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fun,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hqm_ne : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m hq_pos.ne'
      simp [q, hqm_ne]
    rw [hdioph1, hchoose, pow_zero, div_one, sub_self, abs_zero]
    exact div_nonneg (diophErrorConst_nonneg m) hsqrt_pos.le
  · set C : ℕ := m.choose 2
    set E : Finset (Fin m × Fin m) := upperPairs m
    have hE_card : E.card = C := card_upperPairs m
    let good : (Fin m → F) → Prop := fun a ↦ ∀ e ∈ E, a e.1 * a e.2 + r ≠ 0
    let indDr : (Fin m → F) → ℝ := fun a ↦ if IsDrTuple r a then (2 : ℝ) ^ C else 0
    let prodChi : (Fin m → F) → ℝ := fun a ↦
      ∏ e ∈ E, (1 + (quadraticChar F (a e.1 * a e.2 + r) : ℝ))
    have hgood_eq : ∀ a : Fin m → F, good a → indDr a = prodChi a := by
      intro a ha
      dsimp [indDr, prodChi]
      by_cases hdr : IsDrTuple r a
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdr h)]
        rw [isDrTuple_iff_upperPairs] at hdr
        have hterm (e : Fin m × Fin m) (he : e ∈ E) :
            (1 + (quadraticChar F (a e.1 * a e.2 + r) : ℝ)) = 2 := by
          have hnz := ha e he
          have hsq := hdr e he
          have hχ : quadraticChar F (a e.1 * a e.2 + r) = 1 :=
            (quadraticChar_one_iff_isSquare hnz).mpr hsq
          rw [hχ]; norm_num
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, hE_card]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdr)]
        rw [isDrTuple_iff_upperPairs] at hdr
        push Not at hdr
        obtain ⟨e₀, he₀, hnsq⟩ := hdr
        have hχ : quadraticChar F (a e₀.1 * a e₀.2 + r) = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
        have hzero : (1 + (quadraticChar F (a e₀.1 * a e₀.2 + r) : ℝ)) = 0 := by
          rw [hχ]; norm_num
        exact (Finset.prod_eq_zero he₀ hzero).symm
    have hbad_bound : ∀ a : Fin m → F, |indDr a - prodChi a| ≤ (2 : ℝ) ^ C := by
      intro a
      have hind_nonneg : 0 ≤ indDr a := by
        dsimp [indDr]; split_ifs <;> positivity
      have hind_le : indDr a ≤ (2 : ℝ) ^ C := by
        dsimp [indDr]; split_ifs <;> [exact le_rfl; positivity]
      have hprod_nonneg : 0 ≤ prodChi a := by
        refine Finset.prod_nonneg fun e _ ↦ ?_
        rcases quadraticChar_isQuadratic F (a e.1 * a e.2 + r) with h | h | h <;>
          rw [h] <;> norm_num
      have hprod_le : prodChi a ≤ (2 : ℝ) ^ C := by
        have hle_each : ∀ e ∈ E, (1 + (quadraticChar F (a e.1 * a e.2 + r) : ℝ)) ≤ 2 := by
          intro e _
          rcases quadraticChar_isQuadratic F (a e.1 * a e.2 + r) with h | h | h <;>
            rw [h] <;> norm_num
        have h0_each : ∀ e ∈ E, (0 : ℝ) ≤ 1 + (quadraticChar F (a e.1 * a e.2 + r) : ℝ) := by
          intro e _
          rcases quadraticChar_isQuadratic F (a e.1 * a e.2 + r) with h | h | h <;>
            rw [h] <;> norm_num
        calc prodChi a ≤ ∏ _e ∈ E, (2 : ℝ) := Finset.prod_le_prod₀ h0_each hle_each
          _ = (2 : ℝ) ^ C := by rw [Finset.prod_const, hE_card]
      rw [abs_le]
      constructor <;> linarith
    have hbad_card :
        (Finset.univ.filter fun a : Fin m → F ↦ ¬ good a).card ≤ C * q ^ (m - 1) := by
      have hsub : Finset.univ.filter (fun a : Fin m → F ↦ ¬ good a) ⊆
          E.biUnion fun e ↦ Finset.univ.filter fun a : Fin m → F ↦ a e.1 * a e.2 + r = 0 := by
        intro a ha
        rw [Finset.mem_filter] at ha
        have hnot := ha.2
        simp only [good, not_forall, not_not] at hnot
        obtain ⟨e, he, hze⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hze⟩⟩
      have hslice (e : Fin m × Fin m) (he : e ∈ E) :
          (Finset.univ.filter fun a : Fin m → F ↦ a e.1 * a e.2 + r = 0).card ≤ q ^ (m - 1) := by
        have he' : e ∈ upperPairs m := he
        rw [upperPairs, Finset.mem_filter] at he'
        have hene : e.1 ≠ e.2 := he'.2.ne
        have hinj :
            Function.Injective fun a : {a : Fin m → F // a e.1 * a e.2 + r = 0} ↦
              (fun j : {j : Fin m // j ≠ e.1} ↦ a.1 j.1) := by
          intro a₁ a₂ haeq
          refine Subtype.ext (funext fun i ↦ ?_)
          by_cases hi : i = e.1
          · subst hi
            have he2 : a₁.1 e.2 = a₂.1 e.2 := congrFun haeq ⟨e.2, hene.symm⟩
            have hnz2 : a₁.1 e.2 ≠ 0 := fun h0 ↦ hr (by simpa [h0] using a₁.2)
            have hmul1 : a₁.1 e.1 * a₁.1 e.2 = -r := eq_neg_of_add_eq_zero_left a₁.2
            have hmul2 : a₂.1 e.1 * a₁.1 e.2 = -r := by
              rw [he2]; exact eq_neg_of_add_eq_zero_left a₂.2
            exact mul_right_cancel₀ hnz2 (hmul1.trans hmul2.symm)
          · exact congrFun haeq ⟨i, hi⟩
        have hle := Fintype.card_le_of_injective _ hinj
        rw [← Fintype.card_coe]
        have hcoe_eq : Fintype.card (Finset.univ.filter fun a : Fin m → F ↦ a e.1 * a e.2 + r = 0) =
            Fintype.card {a : Fin m → F // a e.1 * a e.2 + r = 0} := by
          refine Fintype.card_congr
            ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
             fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
             fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [hcoe_eq]
        refine hle.trans_eq ?_
        rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin]
        simp [q]
      calc (Finset.univ.filter fun a : Fin m → F ↦ ¬ good a).card
          ≤ (E.biUnion fun e ↦ Finset.univ.filter fun a : Fin m → F ↦ a e.1 * a e.2 + r = 0).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ e ∈ E, (Finset.univ.filter fun a : Fin m → F ↦ a e.1 * a e.2 + r = 0).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ E, q ^ (m - 1) := Finset.sum_le_sum fun e he ↦ hslice e he
        _ = C * q ^ (m - 1) := by rw [Finset.sum_const, hE_card, smul_eq_mul]
    have hdiff_bad :
        |∑ a : Fin m → F, (indDr a - prodChi a)| ≤ (2 : ℝ) ^ C * (C : ℝ) * (q : ℝ) ^ (m - 1) := by
      have hsplit : ∑ a : Fin m → F, (indDr a - prodChi a) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin m → F ↦ ¬ good a), (indDr a - prodChi a) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ good a)
          (fun a ↦ indDr a - prodChi a)]
        have hzero :
            ∑ a ∈ Finset.univ.filter (fun a : Fin m → F ↦ good a), (indDr a - prodChi a) = 0 :=
          Finset.sum_eq_zero fun a ha ↦ sub_eq_zero.mpr (hgood_eq a (Finset.mem_filter.mp ha).2)
        rw [hzero, zero_add]
      rw [hsplit]
      calc |∑ a ∈ Finset.univ.filter (fun a : Fin m → F ↦ ¬ good a), (indDr a - prodChi a)|
          ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin m → F ↦ ¬ good a), |indDr a - prodChi a| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin m → F ↦ ¬ good a), (2 : ℝ) ^ C :=
              Finset.sum_le_sum fun a _ ↦ hbad_bound a
        _ = ((Finset.univ.filter fun a : Fin m → F ↦ ¬ good a).card : ℝ) * (2 : ℝ) ^ C := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((C * q ^ (m - 1) : ℕ) : ℝ) * (2 : ℝ) ^ C := by
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbad_card) (by positivity)
        _ = (2 : ℝ) ^ C * (C : ℝ) * (q : ℝ) ^ (m - 1) := by push_cast; ring
    have hexp_prod :
        ∑ a : Fin m → F, prodChi a =
          (q : ℝ) ^ m +
            ∑ S ∈ E.powerset.erase ∅,
              ∑ a : Fin m → F, ∏ e ∈ S, (quadraticChar F (a e.1 * a e.2 + r) : ℝ) := by
      have hpow (a : Fin m → F) :
          prodChi a = ∑ S ∈ E.powerset, ∏ e ∈ S, (quadraticChar F (a e.1 * a e.2 + r) : ℝ) :=
        Finset.prod_one_add E
      simp_rw [hpow]
      rw [Finset.sum_comm]
      have hmem : (∅ : Finset (Fin m × Fin m)) ∈ E.powerset := Finset.empty_mem_powerset E
      rw [← Finset.add_sum_erase E.powerset _ hmem]
      congr 1
      simp [q]
    have hsubset_bound :
        ∀ S ∈ E.powerset.erase ∅,
          |∑ a : Fin m → F, ∏ e ∈ S, (quadraticChar F (a e.1 * a e.2 + r) : ℝ)| ≤
            (12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) + ((m : ℝ) + (C : ℝ))) * (q : ℝ) ^ (m - 1) := by
      intro S hS
      have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
      have hS_sub : S ⊆ E := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
      obtain ⟨e₀, he₀⟩ := hS_ne
      let k : Fin m := e₀.1
      let S_inc : Finset (Fin m × Fin m) := S.filter fun e ↦ e.1 = k ∨ e.2 = k
      let S_oth : Finset (Fin m × Fin m) := S.filter fun e ↦ ¬ (e.1 = k ∨ e.2 = k)
      have he₀_inc : e₀ ∈ S_inc := Finset.mem_filter.mpr ⟨he₀, Or.inl rfl⟩
      have hS_inc_ne : S_inc.Nonempty := ⟨e₀, he₀_inc⟩
      have he₀_sub : e₀ ∈ upperPairs m := hS_sub he₀
      have hk_ne_e02 : e₀.2 ≠ k := by
        rw [upperPairs, Finset.mem_filter] at he₀_sub
        exact he₀_sub.2.ne'
      let other : (Fin m × Fin m) → {i : Fin m // i ≠ k} := fun e ↦
        if h1 : e.1 = k then
          if h2 : e.2 ≠ k then ⟨e.2, h2⟩ else ⟨e₀.2, hk_ne_e02⟩
        else ⟨e.1, h1⟩
      have hother_mem : ∀ e ∈ S_inc,
          (e.1 = k ∧ (other e).1 = e.2) ∨ (e.2 = k ∧ (other e).1 = e.1) := by
        intro e he
        have heS : e ∈ S := (Finset.mem_filter.mp he).1
        have heE : e ∈ upperPairs m := hS_sub heS
        have he_lt : e.1 < e.2 := (Finset.mem_filter.mp heE).2
        have hinc := (Finset.mem_filter.mp he).2
        by_cases h1 : e.1 = k
        · have h2 : e.2 ≠ k := by rw [← h1]; exact he_lt.ne'
          left
          refine ⟨h1, ?_⟩
          simp [other, h1, h2]
        · right
          have h2 : e.2 = k := hinc.resolve_left h1
          refine ⟨h2, ?_⟩
          simp [other, h1]
      have hother_inj : (S_inc : Set (Fin m × Fin m)).InjOn other := by
        intro e₁ he₁ e₂ he₂ heq
        have h1 := hother_mem e₁ he₁
        have h2 := hother_mem e₂ he₂
        have he₁_E : e₁ ∈ upperPairs m := hS_sub (Finset.mem_filter.mp he₁).1
        have he₂_E : e₂ ∈ upperPairs m := hS_sub (Finset.mem_filter.mp he₂).1
        have he₁_lt : e₁.1 < e₁.2 := (Finset.mem_filter.mp he₁_E).2
        have he₂_lt : e₂.1 < e₂.2 := (Finset.mem_filter.mp he₂_E).2
        have hval : (other e₁).1 = (other e₂).1 := congrArg Subtype.val heq
        rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · exact Prod.ext (ha1.trans ha2.symm) (hb1.symm.trans (hval.trans hb2))
        · have hlt1 : k < (other e₁).1 := hb1 ▸ ha1 ▸ he₁_lt
          have hlt2 : (other e₂).1 < k := hb2 ▸ ha2 ▸ he₂_lt
          exact absurd (hlt1.trans_eq hval) hlt2.asymm
        · have hlt1 : (other e₁).1 < k := hb1 ▸ ha1 ▸ he₁_lt
          have hlt2 : k < (other e₂).1 := hb2 ▸ ha2 ▸ he₂_lt
          exact absurd (hlt2.trans_eq hval.symm) hlt1.asymm
        · exact Prod.ext (hb1.symm.trans (hval.trans hb2)) (ha1.trans ha2.symm)
      let N : Finset {i : Fin m // i ≠ k} := S_inc.image other
      have hN_ne : N.Nonempty := ⟨other e₀, Finset.mem_image.mpr ⟨e₀, he₀_inc, rfl⟩⟩
      have hN_card_le : N.card ≤ m := by
        have hsub : N ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin] at hle
        omega
      let isGoodB : ({i : Fin m // i ≠ k} → F) → Prop :=
        fun b ↦ (∀ i, b i ≠ 0) ∧ Function.Injective b
      have hbadB_card :
          (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ ¬ isGoodB b).card ≤
            ((m - 1) + (m - 1).choose 2) * q ^ (m - 2) := by
        have hsub : Finset.univ.filter (fun b : {i : Fin m // i ≠ k} → F ↦ ¬ isGoodB b) ⊆
            (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ ∃ i, b i = 0) ∪
              (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ ¬ Function.Injective b) := by
          intro b hb
          rw [Finset.mem_filter] at hb
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases hnz : ∀ i, b i ≠ 0
          · right
            refine ⟨Finset.mem_univ _, fun hinj ↦ hb.2 ⟨hnz, hinj⟩⟩
          · left
            push Not at hnz
            exact ⟨Finset.mem_univ _, hnz⟩
        have hc1 := card_ne_zero_in_sub (F := F) k
        have hc2 := card_not_inj_in_sub (F := F) k
        have hun := Finset.card_union_le
          (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ ∃ i, b i = 0)
          (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ ¬ Function.Injective b)
        calc (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ ¬ isGoodB b).card
            ≤ ((Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ ∃ i, b i = 0) ∪
                (Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦
                  ¬ Function.Injective b)).card := Finset.card_le_card hsub
          _ ≤ (m - 1) * q ^ (m - 2) + (m - 1).choose 2 * q ^ (m - 2) :=
              hun.trans (Nat.add_le_add hc1 hc2)
          _ = ((m - 1) + (m - 1).choose 2) * q ^ (m - 2) := by ring
      have hsplit_S : S = S_inc ∪ S_oth := by
        ext e
        simp only [S_inc, S_oth, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj_S : Disjoint S_inc S_oth :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hprod_equiv (x : F) (b : {i : Fin m // i ≠ k} → F) :
          (∏ e ∈ S, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
              (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)) =
            (∏ e ∈ S_oth, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
                (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)) *
              (∏ i ∈ N, (quadraticChar F (b i * x + r) : ℝ)) := by
        rw [hsplit_S, Finset.prod_union hdisj_S, mul_comm]
        have hinc_eq :
            (∏ e ∈ S_inc, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
                (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)) =
              (∏ i ∈ N, (quadraticChar F (b i * x + r) : ℝ)) := by
          refine Finset.prod_bij (fun e _ ↦ other e)
            (fun e he ↦ Finset.mem_image.mpr ⟨e, he, rfl⟩)
            (fun e₁ he₁ e₂ he₂ heq ↦ hother_inj he₁ he₂ heq)
            (fun i hi ↦ by obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi; exact ⟨e, he, rfl⟩)
            (fun e he ↦ ?_)
          have heE : e ∈ upperPairs m := hS_sub (Finset.mem_filter.mp he).1
          have he_lt : e.1 < e.2 := (Finset.mem_filter.mp heE).2
          rcases hother_mem e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have he2_ne : e.2 ≠ k := by rw [← h1]; exact he_lt.ne'
            have hsub_val : other e = ⟨e.2, he2_ne⟩ := Subtype.ext h2
            rw [h1, finEraseEquiv_apply_eq, finEraseEquiv_apply_ne k x b he2_ne,
              mul_comm, hsub_val]
          · have he1_ne : e.1 ≠ k := by rw [← h1]; exact he_lt.ne
            have hsub_val : other e = ⟨e.1, he1_ne⟩ := Subtype.ext h2
            rw [h1, finEraseEquiv_apply_eq, finEraseEquiv_apply_ne k x b he1_ne, hsub_val]
        rw [hinc_eq]
      have hoth_const (x : F) (b : {i : Fin m // i ≠ k} → F) :
          |(∏ e ∈ S_oth, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
              (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ))| ≤ 1 := by
        have h1_each : ∀ e ∈ S_oth,
            |(quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
              (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)| ≤ 1 := by
          intro e _
          rcases quadraticChar_isQuadratic F _ with h | h | h <;> rw [h] <;> norm_num
        calc |(∏ e ∈ S_oth, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
                (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ))|
            = ∏ e ∈ S_oth, |(quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
                (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)| := Finset.abs_prod _ _
          _ ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) h1_each
      have hoth_indep (b : {i : Fin m // i ≠ k} → F) (x y : F) :
          (∏ e ∈ S_oth, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
              (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)) =
            (∏ e ∈ S_oth, (quadraticChar F ((finEraseEquiv k).symm (y, b) e.1 *
                (finEraseEquiv k).symm (y, b) e.2 + r) : ℝ)) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hnot := (Finset.mem_filter.mp he).2
        push Not at hnot
        rw [finEraseEquiv_apply_ne k x b hnot.1, finEraseEquiv_apply_ne k x b hnot.2,
          finEraseEquiv_apply_ne k y b hnot.1, finEraseEquiv_apply_ne k y b hnot.2]
      have hinner_good (b : {i : Fin m // i ≠ k} → F) (hb : isGoodB b) :
          |∑ x : F, ∏ e ∈ S, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
              (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)| ≤
            12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) := by
        have hfix : ∀ x : F,
            (∏ e ∈ S_oth, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
                (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)) =
              (∏ e ∈ S_oth, (quadraticChar F ((finEraseEquiv k).symm (0, b) e.1 *
                  (finEraseEquiv k).symm (0, b) e.2 + r) : ℝ)) := fun x ↦ hoth_indep b x 0
        have hsum_eq :
            (∑ x : F, ∏ e ∈ S, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
                (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)) =
              (∏ e ∈ S_oth, (quadraticChar F ((finEraseEquiv k).symm (0, b) e.1 *
                  (finEraseEquiv k).symm (0, b) e.2 + r) : ℝ)) *
                (∑ x : F, ∏ i ∈ N, (quadraticChar F (b i * x + r) : ℝ)) := by
          simp_rw [hprod_equiv, hfix, ← Finset.mul_sum]
        rw [hsum_eq, abs_mul]
        let fEmb : {i : Fin m // i ≠ k} ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
        let Nf : Finset (Fin m) := N.map fEmb
        let bf : Fin m → F := fun i ↦ if hi : i = k then 0 else b ⟨i, hi⟩
        have hNf_ne : Nf.Nonempty := by
          obtain ⟨j, hj⟩ := hN_ne
          exact ⟨fEmb j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
        have hNf_card : Nf.card = N.card := Finset.card_map _
        have hbf_nz : ∀ i ∈ Nf, bf i ≠ 0 := by
          intro i hi
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
          change (if hi : j.1 = k then 0 else b ⟨j.1, hi⟩) ≠ 0
          split_ifs with hj
          · exact absurd hj j.2
          · exact hb.1 j
        have hbf_inj : (Nf : Set (Fin m)).InjOn bf := by
          intro i₁ hi₁ i₂ hi₂ heq
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hi₁
          obtain ⟨j₂, _, rfl⟩ := Finset.mem_map.mp hi₂
          change (if hi : j₁.1 = k then 0 else b ⟨j₁.1, hi⟩) =
            (if hi : j₂.1 = k then 0 else b ⟨j₂.1, hi⟩) at heq
          by_cases hj₁ : j₁.1 = k
          · exact absurd hj₁ j₁.2
          · by_cases hj₂ : j₂.1 = k
            · exact absurd hj₂ j₂.2
            · simp only [hj₁, ↓reduceDIte, hj₂] at heq
              exact congrArg Subtype.val (hb.2 heq)
        have hstep := abs_sum_prod_quadraticChar_linear_le hchar hNf_ne hbf_nz hbf_inj hr
        have hprod_bf (x : F) :
            (∏ i ∈ N, (quadraticChar F (b i * x + r) : ℝ)) =
              (∏ i ∈ Nf, (quadraticChar F (bf i * x + r) : ℝ)) := by
          dsimp [Nf]
          rw [Finset.prod_map]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          change (quadraticChar F (b j * x + r) : ℝ) =
            (quadraticChar F ((if hi : j.1 = k then 0 else b ⟨j.1, hi⟩) * x + r) : ℝ)
          split_ifs with hj
          · exact absurd hj j.2
          · rfl
        have hcast : (∑ x : F, ∏ i ∈ N, (quadraticChar F (b i * x + r) : ℝ)) =
            ((∑ x : F, ∏ i ∈ Nf, quadraticChar F (bf i * x + r) : ℤ) : ℝ) := by
          simp_rw [hprod_bf]; push_cast; rfl
        have hN_real : (Nf.card : ℝ) ≤ (m : ℝ) := by
          rw [hNf_card]; exact Nat.cast_le.mpr hN_card_le
        rw [hcast]
        calc |∏ e ∈ S_oth, (quadraticChar F ((finEraseEquiv k).symm (0, b) e.1 *
                (finEraseEquiv k).symm (0, b) e.2 + r) : ℝ)| *
              |((∑ x : F, ∏ i ∈ Nf, quadraticChar F (bf i * x + r) : ℤ) : ℝ)|
            ≤ 1 * (12 * (Nf.card : ℝ) ^ 2 * Real.sqrt (q : ℝ)) :=
              mul_le_mul (hoth_const 0 b) (by simpa using hstep) (abs_nonneg _) zero_le_one
          _ ≤ 12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hN_real 2)
                  (by norm_num)) hsqrt_pos.le
      have hinner_bad (b : {i : Fin m // i ≠ k} → F) :
          |∑ x : F, ∏ e ∈ S, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
              (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)| ≤ (q : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm (x : F) :
            |∏ e ∈ S, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
                (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)| ≤ 1 := by
          rw [Finset.abs_prod]
          have h1_each : ∀ e ∈ S,
              |(quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
                (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)| ≤ 1 := by
            intro e _
            rcases quadraticChar_isQuadratic F _ with h | h | h <;> rw [h] <;> norm_num
          exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) h1_each
        exact (Finset.sum_le_sum fun x _ ↦ hterm x).trans (by simp [q])
      have hreidx :
          (∑ a : Fin m → F, ∏ e ∈ S, (quadraticChar F (a e.1 * a e.2 + r) : ℝ)) =
            ∑ b : {i : Fin m // i ≠ k} → F,
              ∑ x : F, ∏ e ∈ S, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
                (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ) := by
        rw [← Equiv.sum_comp (finEraseEquiv k).symm]
        rw [Fintype.sum_prod_type_right]
      rw [hreidx]
      let G : ({i : Fin m // i ≠ k} → F) → ℝ := fun b ↦
        ∑ x : F, ∏ e ∈ S, (quadraticChar F ((finEraseEquiv k).symm (x, b) e.1 *
          (finEraseEquiv k).symm (x, b) e.2 + r) : ℝ)
      calc |∑ b : {i : Fin m // i ≠ k} → F, G b|
          ≤ ∑ b : {i : Fin m // i ≠ k} → F, |G b| := Finset.abs_sum_le_sum_abs _ _
        _ = (∑ b ∈ Finset.univ.filter (fun b : {i : Fin m // i ≠ k} → F ↦ isGoodB b), |G b|) +
              (∑ b ∈ Finset.univ.filter (fun b : {i : Fin m // i ≠ k} → F ↦ ¬ isGoodB b),
                |G b|) := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ (∑ _b ∈ Finset.univ.filter (fun b : {i : Fin m // i ≠ k} → F ↦ isGoodB b),
                12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ)) +
              (∑ _b ∈ Finset.univ.filter (fun b : {i : Fin m // i ≠ k} → F ↦ ¬ isGoodB b),
                (q : ℝ)) := by
              refine add_le_add (Finset.sum_le_sum fun b hb ↦ ?_) (Finset.sum_le_sum fun b _ ↦ ?_)
              · exact hinner_good b (Finset.mem_filter.mp hb).2
              · exact hinner_bad b
        _ ≤ (∑ _b : {i : Fin m // i ≠ k} → F, 12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ)) +
              ((Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦ ¬ isGoodB b).card : ℝ) *
                (q : ℝ) := by
              refine add_le_add ?_ (by rw [Finset.sum_const, nsmul_eq_mul])
              exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ ≤ (q : ℝ) ^ (m - 1) * (12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ)) +
              (((m - 1 : ℕ) : ℝ) + ((m - 1).choose 2 : ℝ)) * (q : ℝ) ^ (m - 2) * (q : ℝ) := by
              have hc_all : Fintype.card ({i : Fin m // i ≠ k} → F) = q ^ (m - 1) := by
                rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin]
                simp [q]
              refine add_le_add ?_ ?_
              · rw [Finset.sum_const, Finset.card_univ, hc_all, nsmul_eq_mul, Nat.cast_pow]
              · have hbc : ((Finset.univ.filter fun b : {i : Fin m // i ≠ k} → F ↦
                    ¬ isGoodB b).card : ℝ) ≤
                    ((((m - 1) + (m - 1).choose 2) * q ^ (m - 2) : ℕ) : ℝ) :=
                  Nat.cast_le.mpr hbadB_card
                push_cast at hbc
                exact mul_le_mul_of_nonneg_right hbc hq_pos.le
        _ = 12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (m - 1) +
              (((m - 1 : ℕ) : ℝ) + ((m - 1).choose 2 : ℝ)) * (q : ℝ) ^ (m - 1) := by
              have hqpow : (q : ℝ) ^ (m - 2) * (q : ℝ) = (q : ℝ) ^ (m - 1) := by
                rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
              rw [mul_assoc _ ((q : ℝ) ^ (m - 2)) (q : ℝ), hqpow]
              ring
        _ ≤ (12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) + ((m : ℝ) + (C : ℝ))) * (q : ℝ) ^ (m - 1) := by
              have hm_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
              have hc_le : ((m - 1).choose 2 : ℝ) ≤ (C : ℝ) :=
                Nat.cast_le.mpr (Nat.choose_le_choose 2 (Nat.sub_le m 1))
              have hle1 : ((m - 1 : ℕ) : ℝ) + ((m - 1).choose 2 : ℝ) ≤ (m : ℝ) + (C : ℝ) :=
                add_le_add hm_le hc_le
              nlinarith [pow_nonneg hq_pos.le (m - 1)]
    have hsum_ind :
        ∑ a : Fin m → F, indDr a = (2 : ℝ) ^ C * (Nat.card (diophTupleSet m r) : ℝ) := by
      rw [diophTupleSet_def]
      have hrewrite : ∑ a : Fin m → F, indDr a =
          (2 : ℝ) ^ C * ∑ a : Fin m → F, (if IsDrTuple r a then (1 : ℝ) else 0) := by
        dsimp [indDr]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs <;> simp
      rw [hrewrite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Fintype.card_coe]
      congr 1
      rw [Nat.card_eq_fintype_card]
      exact congrArg Nat.cast (Fintype.card_congr
        ⟨fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩,
         fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩)
    have htotal_err :
        |(2 : ℝ) ^ C * (Nat.card (diophTupleSet m r) : ℝ) - (q : ℝ) ^ m| ≤
          (2 : ℝ) ^ C * (12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) + (m : ℝ) + 2 * (C : ℝ)) *
            (q : ℝ) ^ (m - 1) := by
      have hident : (2 : ℝ) ^ C * (Nat.card (diophTupleSet m r) : ℝ) - (q : ℝ) ^ m =
          (∑ a : Fin m → F, (indDr a - prodChi a)) +
            ∑ S ∈ E.powerset.erase ∅,
              ∑ a : Fin m → F, ∏ e ∈ S, (quadraticChar F (a e.1 * a e.2 + r) : ℝ) := by
        rw [Finset.sum_sub_distrib, hsum_ind, hexp_prod]
        ring
      have hcard_erase : (E.powerset.erase ∅).card ≤ 2 ^ C := by
        calc (E.powerset.erase ∅).card ≤ E.powerset.card := Finset.card_erase_le
          _ = 2 ^ E.card := Finset.card_powerset E
          _ = 2 ^ C := by rw [hE_card]
      have hsum_subset_abs :
          |∑ S ∈ E.powerset.erase ∅,
              ∑ a : Fin m → F, ∏ e ∈ S, (quadraticChar F (a e.1 * a e.2 + r) : ℝ)| ≤
            (2 : ℝ) ^ C *
              ((12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) + ((m : ℝ) + (C : ℝ))) *
                (q : ℝ) ^ (m - 1)) := by
        calc |∑ S ∈ E.powerset.erase ∅,
                ∑ a : Fin m → F, ∏ e ∈ S, (quadraticChar F (a e.1 * a e.2 + r) : ℝ)|
            ≤ ∑ S ∈ E.powerset.erase ∅,
                |∑ a : Fin m → F, ∏ e ∈ S, (quadraticChar F (a e.1 * a e.2 + r) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _S ∈ E.powerset.erase ∅,
                (12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) + ((m : ℝ) + (C : ℝ))) *
                  (q : ℝ) ^ (m - 1) := Finset.sum_le_sum hsubset_bound
          _ = ((E.powerset.erase ∅).card : ℝ) *
                ((12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) + ((m : ℝ) + (C : ℝ))) *
                  (q : ℝ) ^ (m - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ C *
                ((12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) + ((m : ℝ) + (C : ℝ))) *
                  (q : ℝ) ^ (m - 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast hcard_erase
      rw [hident]
      calc |(∑ a : Fin m → F, (indDr a - prodChi a)) +
              ∑ S ∈ E.powerset.erase ∅,
                ∑ a : Fin m → F, ∏ e ∈ S, (quadraticChar F (a e.1 * a e.2 + r) : ℝ)|
          ≤ |∑ a : Fin m → F, (indDr a - prodChi a)| +
              |∑ S ∈ E.powerset.erase ∅,
                ∑ a : Fin m → F, ∏ e ∈ S, (quadraticChar F (a e.1 * a e.2 + r) : ℝ)| :=
            abs_add_le _ _
        _ ≤ (2 : ℝ) ^ C * (C : ℝ) * (q : ℝ) ^ (m - 1) +
              (2 : ℝ) ^ C *
                ((12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) + ((m : ℝ) + (C : ℝ))) *
                  (q : ℝ) ^ (m - 1)) := add_le_add hdiff_bad hsum_subset_abs
        _ = (2 : ℝ) ^ C * (12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) + (m : ℝ) + 2 * (C : ℝ)) *
              (q : ℝ) ^ (m - 1) := by ring
    have hdioph_eq : diophFin F m r = (Nat.card (diophTupleSet m r) : ℝ) / (q : ℝ) ^ m := by
      rw [diophFin_eq_natCard_div, Nat.card_eq_fintype_card (α := F)]
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ C * (q : ℝ) ^ m := by positivity
    have hdiff_div :
        diophFin F m r - 1 / (2 : ℝ) ^ C =
          ((2 : ℝ) ^ C * (Nat.card (diophTupleSet m r) : ℝ) - (q : ℝ) ^ m) /
            ((2 : ℝ) ^ C * (q : ℝ) ^ m) := by
      rw [hdioph_eq]
      have h2C : (2 : ℝ) ^ C ≠ 0 := by positivity
      have hqm : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m hq_pos.ne'
      field_simp [h2C, hqm]
    rw [hdiff_div, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hpow_q : (q : ℝ) ^ (m - 1) * (q : ℝ) = (q : ℝ) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hdiv_sqrt : (q : ℝ) ^ (m - 1) = (q : ℝ) ^ m / (q : ℝ) := by
      field_simp [hq_pos.ne']
      exact hpow_q
    have hq_inv : (1 : ℝ) / (q : ℝ) ≤ 1 / Real.sqrt (q : ℝ) := by
      have hle_q : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
        calc Real.sqrt (q : ℝ) = Real.sqrt (q : ℝ) * 1 := (mul_one _).symm
          _ ≤ Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_ge1 hsqrt_pos.le
          _ = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
      exact one_div_le_one_div_of_le hsqrt_pos hle_q
    calc |(2 : ℝ) ^ C * (Nat.card (diophTupleSet m r) : ℝ) - (q : ℝ) ^ m|
        ≤ (2 : ℝ) ^ C * (12 * (m : ℝ) ^ 2 * Real.sqrt (q : ℝ) + (m : ℝ) + 2 * (C : ℝ)) *
            (q : ℝ) ^ (m - 1) := htotal_err
      _ = (2 : ℝ) ^ C * (q : ℝ) ^ m *
            (12 * (m : ℝ) ^ 2 * (Real.sqrt (q : ℝ) / (q : ℝ)) +
              ((m : ℝ) + 2 * (C : ℝ)) / (q : ℝ)) := by
          rw [hdiv_sqrt]; ring
      _ = (2 : ℝ) ^ C * (q : ℝ) ^ m *
            (12 * (m : ℝ) ^ 2 * (1 / Real.sqrt (q : ℝ)) +
              ((m : ℝ) + 2 * (C : ℝ)) * (1 / (q : ℝ))) := by
          have hsqq : Real.sqrt (q : ℝ) / (q : ℝ) = 1 / Real.sqrt (q : ℝ) := by
            field_simp [hq_pos.ne', hsqrt_pos.ne']
            exact Real.sq_sqrt hq_pos.le
          rw [hsqq, div_eq_mul_one_div ((m : ℝ) + 2 * (C : ℝ))]
      _ ≤ (2 : ℝ) ^ C * (q : ℝ) ^ m *
            (12 * (m : ℝ) ^ 2 * (1 / Real.sqrt (q : ℝ)) +
              ((m : ℝ) + 2 * (C : ℝ)) * (1 / Real.sqrt (q : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
          exact mul_le_mul_of_nonneg_left hq_inv (by positivity)
      _ = (diophErrorConst m / Real.sqrt (q : ℝ)) * ((2 : ℝ) ^ C * (q : ℝ) ^ m) := by
          rw [diophErrorConst_def]; ring

/-- Uniform local-ring asymptotic bound: over $\mathcal{O}_K$ for a nonarchimedean local field $K$
with $\mathrm{char}\,\kappa_K \ne 2$, for every $m : \mathbb{N}$ and unit
$r \in \mathcal{O}_K^\times$,
$|\mathrm{dioph}_m^r(\mathcal{O}_K) - 2^{-\binom{m}{2}}| \le
(\mathrm{diophErrorConst}\,m + m + \binom{m}{2}) / \sqrt{|\kappa_K|}$. -/
theorem abs_diophLocalRing_sub_inv_two_pow_choose_le
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hchar : ringChar 𝓀[K] ≠ 2) (m : ℕ) {r : 𝒪[K]} (hr : IsUnit r) :
    |diophLocalRing K m r - 1 / (2 : ℝ) ^ (m.choose 2)| ≤
      (diophErrorConst m + (m : ℝ) + (m.choose 2 : ℝ)) / Real.sqrt (Nat.card 𝓀[K] : ℝ) := by
  have hred := abs_diophLocalRing_sub_diophFin_le hchar m hr
  have hr_res : IsLocalRing.residue 𝒪[K] r ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit r).mpr hr
  have hfin := abs_diophFin_sub_inv_two_pow_choose_le hchar m hr_res
  obtain ⟨h3, hle⟩ := ringChar_ge_three_and_le_natCard (F := 𝓀[K]) hchar
  have hq3 : 3 ≤ Nat.card 𝓀[K] := h3.trans hle
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card 𝓀[K])
  have hsqrt_pos : 0 < Real.sqrt (Nat.card 𝓀[K] : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Nat.card 𝓀[K] : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ Nat.card 𝓀[K]))
  have hle_q : Real.sqrt (Nat.card 𝓀[K] : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) := by
    calc Real.sqrt (Nat.card 𝓀[K] : ℝ) = Real.sqrt (Nat.card 𝓀[K] : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (Nat.card 𝓀[K] : ℝ) * Real.sqrt (Nat.card 𝓀[K] : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_ge1 hsqrt_pos.le
      _ = (Nat.card 𝓀[K] : ℝ) := Real.mul_self_sqrt hq_pos.le
  have hred_sqrt :
      |diophLocalRing K m r - diophFin 𝓀[K] m (IsLocalRing.residue 𝒪[K] r)| ≤
        ((m : ℝ) + (m.choose 2 : ℝ)) / Real.sqrt (Nat.card 𝓀[K] : ℝ) :=
    hred.trans (div_le_div_of_nonneg_left (by positivity) hsqrt_pos hle_q)
  calc |diophLocalRing K m r - 1 / (2 : ℝ) ^ (m.choose 2)|
      ≤ |diophLocalRing K m r - diophFin 𝓀[K] m (IsLocalRing.residue 𝒪[K] r)| +
          |diophFin 𝓀[K] m (IsLocalRing.residue 𝒪[K] r) - 1 / (2 : ℝ) ^ (m.choose 2)| :=
        abs_sub_le _ _ _
    _ ≤ ((m : ℝ) + (m.choose 2 : ℝ)) / Real.sqrt (Nat.card 𝓀[K] : ℝ) +
          diophErrorConst m / Real.sqrt (Nat.card 𝓀[K] : ℝ) := add_le_add hred_sqrt hfin
    _ = (diophErrorConst m + (m : ℝ) + (m.choose 2 : ℝ)) / Real.sqrt (Nat.card 𝓀[K] : ℝ) := by ring

/-- Quantitative $p$-adic bound (line 675, all primes $p$): for fixed nonzero $r \in \mathbb{Z}$
and $m : \mathbb{N}$, there exists $C \ge 0$ such that for all primes $p$,
$|\mathrm{dioph}_m^r(\mathbb{Z}_p) - 2^{-\binom{m}{2}}| \le C / \sqrt{p}$. -/
theorem exists_diophPadic_sub_inv_two_pow_choose_le (m : ℕ) {r : ℤ} (hr : r ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],
      |diophPadic m p (r : ℤ_[p]) - 1 / (2 : ℝ) ^ (m.choose 2)| ≤ C / Real.sqrt (p : ℝ) := by
  let C : ℝ := max (diophErrorConst m + (m : ℝ) + (m.choose 2 : ℝ)) (max 2 r.natAbs : ℝ)
  have hC0 : 0 ≤ diophErrorConst m + (m : ℝ) + (m.choose 2 : ℝ) :=
    add_nonneg (add_nonneg (diophErrorConst_nonneg m) (Nat.cast_nonneg m)) (Nat.cast_nonneg _)
  refine ⟨C, le_trans hC0 (le_max_left _ _), fun p _ ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  by_cases hle : p ≤ max 2 r.natAbs
  · let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
    have _ := padicHaarMeasure_isProbabilityMeasure p
    have h0 : 0 ≤ diophPadic m p (r : ℤ_[p]) := by
      rw [diophPadic_def]; exact diophMeasure_nonneg _ _ _
    have h1 : diophPadic m p (r : ℤ_[p]) ≤ 1 := by
      rw [diophPadic_def]; exact diophMeasure_le_one _ _ _
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m.choose 2) :=
      one_le_pow₀ (by norm_num)
    have hinv_le1 : 1 / (2 : ℝ) ^ (m.choose 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hpow_ge1
    have habs : |diophPadic m p (r : ℤ_[p]) - 1 / (2 : ℝ) ^ (m.choose 2)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [show 0 ≤ 1 / (2 : ℝ) ^ (m.choose 2) by positivity]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le
    have hsqrt_le_p : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
      calc Real.sqrt (p : ℝ) = Real.sqrt (p : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_left ((Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt hp1)) hsqrt_pos.le
        _ = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    have hle_real : (p : ℝ) ≤ ((max 2 r.natAbs : ℕ) : ℝ) := Nat.cast_le.mpr hle
    have hmax_eq : ((max 2 r.natAbs : ℕ) : ℝ) = (max 2 r.natAbs : ℝ) := by push_cast; rfl
    have hpC : (p : ℝ) ≤ C := (hle_real.trans_eq hmax_eq).trans (le_max_right _ _)
    calc |diophPadic m p (r : ℤ_[p]) - 1 / (2 : ℝ) ^ (m.choose 2)|
        ≤ 1 := habs
      _ = Real.sqrt (p : ℝ) / Real.sqrt (p : ℝ) := (div_self hsqrt_pos.ne').symm
      _ ≤ (p : ℝ) / Real.sqrt (p : ℝ) := div_le_div_of_nonneg_right hsqrt_le_p hsqrt_pos.le
      _ ≤ C / Real.sqrt (p : ℝ) := div_le_div_of_nonneg_right hpC hsqrt_pos.le
  · push Not at hle
    have hp2 : p ≠ 2 := by have := le_max_left 2 r.natAbs; omega
    have hpr : r.natAbs < p := lt_of_le_of_lt (le_max_right 2 r.natAbs) hle
    have hto : PadicInt.toZMod (r : ℤ_[p]) ≠ 0 := by
      rw [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hdvd
      have hdvd_nat : p ∣ r.natAbs := Int.natCast_dvd.mp hdvd
      have hle_abs : p ≤ r.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hr) hdvd_nat
      omega
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    have hred := abs_diophPadic_sub_diophFin_le m hp2 hto
    have hfin := abs_diophFin_sub_inv_two_pow_choose_le hchar m hto
    rw [Nat.card_zmod] at hfin
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le
    have hsqrt_le_p : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
      calc Real.sqrt (p : ℝ) = Real.sqrt (p : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_left ((Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt hp1)) hsqrt_pos.le
        _ = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    have hred_sqrt :
        |diophPadic m p (r : ℤ_[p]) - diophFin (ZMod p) m (PadicInt.toZMod (r : ℤ_[p]))| ≤
          ((m : ℝ) + (m.choose 2 : ℝ)) / Real.sqrt (p : ℝ) :=
      hred.trans (div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le_p)
    calc |diophPadic m p (r : ℤ_[p]) - 1 / (2 : ℝ) ^ (m.choose 2)|
        ≤ |diophPadic m p (r : ℤ_[p]) - diophFin (ZMod p) m (PadicInt.toZMod (r : ℤ_[p]))| +
            |diophFin (ZMod p) m (PadicInt.toZMod (r : ℤ_[p])) - 1 / (2 : ℝ) ^ (m.choose 2)| :=
          abs_sub_le _ _ _
      _ ≤ ((m : ℝ) + (m.choose 2 : ℝ)) / Real.sqrt (p : ℝ) +
            diophErrorConst m / Real.sqrt (p : ℝ) := add_le_add hred_sqrt hfin
      _ = (diophErrorConst m + (m : ℝ) + (m.choose 2 : ℝ)) / Real.sqrt (p : ℝ) := by ring
      _ ≤ C / Real.sqrt (p : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) hsqrt_pos.le

/-- Quantitative finite-field bound over $\mathbb{Z}/p\mathbb{Z}$ across all primes $p$:
for fixed nonzero $r \in \mathbb{Z}$ and $m : \mathbb{N}$, there exists $C \ge 0$ such that
$|\mathrm{dioph}_m^r(\mathbb{Z}/p\mathbb{Z}) - 2^{-\binom{m}{2}}| \le C / \sqrt{p}$ for all primes
$p$. -/
theorem exists_diophFin_zmod_sub_inv_two_pow_choose_le (m : ℕ) {r : ℤ} (hr : r ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],
      |diophFin (ZMod p) m (r : ZMod p) - 1 / (2 : ℝ) ^ (m.choose 2)| ≤ C / Real.sqrt (p : ℝ) := by
  let C : ℝ := max (diophErrorConst m) (max 2 r.natAbs : ℝ)
  refine ⟨C, le_trans (diophErrorConst_nonneg m) (le_max_left _ _), fun p _ ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le
  have hsqrt_le_p : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
    calc Real.sqrt (p : ℝ) = Real.sqrt (p : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_left ((Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt hp1)) hsqrt_pos.le
      _ = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
  by_cases hle : p ≤ max 2 r.natAbs
  · let _ := finCountingProb_isProbabilityMeasure (ZMod p)
    have h0 : 0 ≤ diophFin (ZMod p) m (r : ZMod p) := by
      rw [diophFin_def]; exact diophMeasure_nonneg _ _ _
    have h1 : diophFin (ZMod p) m (r : ZMod p) ≤ 1 := by
      rw [diophFin_def]; exact diophMeasure_le_one _ _ _
    have hinv_le1 : 1 / (2 : ℝ) ^ (m.choose 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have habs : |diophFin (ZMod p) m (r : ZMod p) - 1 / (2 : ℝ) ^ (m.choose 2)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [show 0 ≤ 1 / (2 : ℝ) ^ (m.choose 2) by positivity]
    have hle_real : (p : ℝ) ≤ ((max 2 r.natAbs : ℕ) : ℝ) := Nat.cast_le.mpr hle
    have hmax_eq : ((max 2 r.natAbs : ℕ) : ℝ) = (max 2 r.natAbs : ℝ) := by push_cast; rfl
    have hpC : (p : ℝ) ≤ C := (hle_real.trans_eq hmax_eq).trans (le_max_right _ _)
    calc |diophFin (ZMod p) m (r : ZMod p) - 1 / (2 : ℝ) ^ (m.choose 2)|
        ≤ 1 := habs
      _ = Real.sqrt (p : ℝ) / Real.sqrt (p : ℝ) := (div_self hsqrt_pos.ne').symm
      _ ≤ (p : ℝ) / Real.sqrt (p : ℝ) := div_le_div_of_nonneg_right hsqrt_le_p hsqrt_pos.le
      _ ≤ C / Real.sqrt (p : ℝ) := div_le_div_of_nonneg_right hpC hsqrt_pos.le
  · push Not at hle
    have hp2 : p ≠ 2 := by have := le_max_left 2 r.natAbs; omega
    have hpr : r.natAbs < p := lt_of_le_of_lt (le_max_right 2 r.natAbs) hle
    have hr_mod : (r : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hdvd
      have hdvd_nat : p ∣ r.natAbs := Int.natCast_dvd.mp hdvd
      have hle_abs : p ≤ r.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hr) hdvd_nat
      omega
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    have hfin := abs_diophFin_sub_inv_two_pow_choose_le hchar m hr_mod
    rw [Nat.card_zmod] at hfin
    exact hfin.trans (div_le_div_of_nonneg_right (le_max_left _ _) hsqrt_pos.le)

/-- For fixed nonzero $r \in \mathbb{Z}$ and $m : \mathbb{N}$,
$\mathrm{dioph}_m^r(\mathbb{Z}/p\mathbb{Z}) - 2^{-\binom{m}{2}} = O(p^{-1/2})$ along primes
$p \to \infty$. -/
theorem isBigO_diophFin_zmod_sub_inv_two_pow_choose (m : ℕ) {r : ℤ} (hr : r ≠ 0) :
    (fun p : {p : ℕ // p.Prime} ↦
      let _ : Fact p.1.Prime := ⟨p.2⟩
      diophFin (ZMod p.1) m (r : ZMod p.1) - 1 / (2 : ℝ) ^ (m.choose 2)) =O[Filter.atTop]
    (fun p : {p : ℕ // p.Prime} ↦ (p.1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C, _, hC⟩ := exists_diophFin_zmod_sub_inv_two_pow_choose_le m hr
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun p ↦ ?_)
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hp_nonneg : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
  have hrpow : (p.1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (p.1 : ℝ) := by
    rw [Real.rpow_neg hp_nonneg, ← Real.sqrt_eq_rpow, one_div]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hp_nonneg _), hrpow, mul_one_div]
  exact hC p.1

/-- For fixed nonzero $r \in \mathbb{Z}$ and $m : \mathbb{N}$,
$\mathrm{dioph}_m^r(\mathbb{Z}_p) - 2^{-\binom{m}{2}} = O(p^{-1/2})$ along primes $p \to \infty$. -/
theorem isBigO_diophPadic_sub_inv_two_pow_choose (m : ℕ) {r : ℤ} (hr : r ≠ 0) :
    (fun p : {p : ℕ // p.Prime} ↦
      let _ : Fact p.1.Prime := ⟨p.2⟩
      diophPadic m p.1 (r : ℤ_[p.1]) - 1 / (2 : ℝ) ^ (m.choose 2)) =O[Filter.atTop]
    (fun p : {p : ℕ // p.Prime} ↦ (p.1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C, _, hC⟩ := exists_diophPadic_sub_inv_two_pow_choose_le m hr
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun p ↦ ?_)
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hp_nonneg : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
  have hrpow : (p.1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (p.1 : ℝ) := by
    rw [Real.rpow_neg hp_nonneg, ← Real.sqrt_eq_rpow, one_div]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hp_nonneg _), hrpow, mul_one_div]
  exact hC p.1

/-- For fixed nonzero $r \in \mathbb{Z}$, $m : \mathbb{N}$, and any sequence $K_i$ of
nonarchimedean local fields (in particular characteristic-$0$ local fields) whose residue
characteristics $p_i = \mathrm{char}\,\kappa_{K_i}$ tend to $\infty$,
$\mathrm{dioph}_m^r(\mathcal{O}_{K_i}) - 2^{-\binom{m}{2}} = O(p_i^{-1/2})$. -/
theorem isBigO_diophLocalRing_sub_inv_two_pow_choose.{u} (m : ℕ) {r : ℤ} (hr : r ≠ 0)
    (K : ℕ → Type u) [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)]
    [∀ i, TopologicalSpace (K i)] [∀ i, IsNonarchimedeanLocalField (K i)]
    (hp : Filter.Tendsto (fun i ↦ ringChar 𝓀[K i]) Filter.atTop Filter.atTop) :
    (fun i ↦ diophLocalRing (K i) m (r : 𝒪[K i]) - 1 / (2 : ℝ) ^ (m.choose 2)) =O[Filter.atTop]
    (fun i ↦ (ringChar 𝓀[K i] : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (diophErrorConst m + (m : ℝ) + (m.choose 2 : ℝ)) ?_
  filter_upwards [hp.eventually_gt_atTop (max 2 r.natAbs)] with i hi
  have hchar2 : ringChar 𝓀[K i] ≠ 2 := by have := le_max_left 2 r.natAbs; omega
  have hgt : r.natAbs < ringChar 𝓀[K i] := lt_of_le_of_lt (le_max_right 2 r.natAbs) hi
  have hres_ne : IsLocalRing.residue 𝒪[K i] (r : 𝒪[K i]) ≠ 0 := by
    rw [map_intCast]
    intro h0
    have hdvd : (ringChar 𝓀[K i] : ℤ) ∣ r :=
      (CharP.intCast_eq_zero_iff 𝓀[K i] (ringChar 𝓀[K i]) r).mp h0
    have hdvd_nat : ringChar 𝓀[K i] ∣ r.natAbs := Int.natCast_dvd.mp hdvd
    have hle : ringChar 𝓀[K i] ≤ r.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hr) hdvd_nat
    omega
  have hu : IsUnit (r : 𝒪[K i]) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres_ne
  obtain ⟨_, hle_card⟩ := ringChar_ge_three_and_le_natCard (F := 𝓀[K i]) hchar2
  have hchar_pos : (0 : ℝ) < (ringChar 𝓀[K i] : ℝ) := by
    exact_mod_cast (by omega : 0 < ringChar 𝓀[K i])
  have hsqrt_le : Real.sqrt (ringChar 𝓀[K i] : ℝ) ≤ Real.sqrt (Nat.card 𝓀[K i] : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hle_card)
  have hbound := (abs_diophLocalRing_sub_inv_two_pow_choose_le hchar2 m hu).trans
    (div_le_div_of_nonneg_left (add_nonneg (add_nonneg (diophErrorConst_nonneg m)
      (Nat.cast_nonneg m)) (Nat.cast_nonneg _)) (Real.sqrt_pos.mpr hchar_pos) hsqrt_le)
  have hrpow : (ringChar 𝓀[K i] : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (ringChar 𝓀[K i] : ℝ) := by
    rw [Real.rpow_neg hchar_pos.le, ← Real.sqrt_eq_rpow, one_div]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hchar_pos.le _), hrpow, mul_one_div]
  exact hbound

private theorem bernoulli_one_sub_le_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
    by_cases hneg : 1 - ((n + 1 : ℕ) : ℝ) * x ≤ 0
    · exact hneg.trans (pow_nonneg (sub_nonneg.mpr hx1) _)
    · push Not at hneg
      have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hprev : 0 ≤ 1 - (n : ℝ) * x := by
        have : (n : ℝ) * x ≤ ((n + 1 : ℕ) : ℝ) * x := by
          push_cast; nlinarith
        linarith
      calc 1 - ((n + 1 : ℕ) : ℝ) * x
          ≤ (1 - (n : ℝ) * x) * (1 - x) := by
            push_cast
            nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]
        _ ≤ (1 - x) ^ n * (1 - x) :=
            mul_le_mul_of_nonneg_right (bernoulli_one_sub_le_pow hx0 hx1 n) h1mx
        _ = (1 - x) ^ (n + 1) := (pow_succ _ n).symm

private theorem two_mul_zero_pow_sub_ge {m : ℕ} (hm : 3 ≤ m) {x : ℝ}
    (hx : (4 * m + 1 : ℝ) ≤ x) :
    1 / (2 * (2 : ℝ) ^ (m.choose 2)) ≤
      2 * ((x - 1) / (2 * x)) ^ m - 1 / (2 : ℝ) ^ (m.choose 2) := by
  have hx_pos : 0 < x := by
    have : (13 : ℝ) ≤ (4 * m + 1 : ℝ) := by exact_mod_cast (by omega : 13 ≤ 4 * m + 1)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1mx : (x - 1) / (2 * x) = (1 - 1 / x) * (1 / 2) := by
    field_simp [hx_pos.ne']
  have hinv_nonneg : 0 ≤ 1 / x := one_div_nonneg.mpr hx_pos.le
  have hinv_le1 : 1 / x ≤ 1 := by
    rw [div_le_one hx_pos]
    have : (13 : ℝ) ≤ (4 * m + 1 : ℝ) := by exact_mod_cast (by omega : 13 ≤ 4 * m + 1)
    linarith
  have hbern := bernoulli_one_sub_le_pow hinv_nonneg hinv_le1 m
  have hm_div_le : (m : ℝ) * (1 / x) ≤ 1 / 4 := by
    have h4m : 4 * (m : ℝ) ≤ x := by linarith
    rw [← div_eq_mul_one_div, div_le_div_iff₀ hx_pos (by norm_num)]
    linarith
  have hthree_fourths : (3 / 4 : ℝ) ≤ (1 - 1 / x) ^ m := by linarith
  have hpow_ge : 2 * ((3 / 4 : ℝ) * (1 / 2) ^ m) ≤ 2 * ((x - 1) / (2 * x)) ^ m := by
    rw [h1mx, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hthree_fourths (by positivity)) (by norm_num)
  have hm_le_choose : m ≤ m.choose 2 := by
    have hmul : m * 2 ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
    rw [Nat.choose_two_right]
    exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by linarith)
  have hpow_inv_le : (1 : ℝ) / (2 : ℝ) ^ (m.choose 2) ≤ (1 : ℝ) / (2 : ℝ) ^ m :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm_le_choose)
  calc 1 / (2 * (2 : ℝ) ^ (m.choose 2))
      = 3 / 2 * (1 / (2 : ℝ) ^ (m.choose 2)) - 1 / (2 : ℝ) ^ (m.choose 2) := by ring
    _ ≤ 3 / 2 * (1 / (2 : ℝ) ^ m) - 1 / (2 : ℝ) ^ (m.choose 2) := by linarith
    _ = 2 * ((3 / 4 : ℝ) * (1 / 2) ^ m) - 1 / (2 : ℝ) ^ (m.choose 2) := by
        rw [one_div_pow]; ring
    _ ≤ 2 * ((x - 1) / (2 * x)) ^ m - 1 / (2 : ℝ) ^ (m.choose 2) := by linarith

private theorem false_of_sqrt_inv_bound {m q : ℕ} (hq_pos : 0 < q) {y C : ℝ}
    (hlow : 1 / (2 * (2 : ℝ) ^ (m.choose 2)) ≤ y)
    (hK : (⌈2 * (2 : ℝ) ^ (m.choose 2) * max C 0⌉₊ + 1) ^ 2 ≤ q)
    (hbound : ‖y‖ ≤ C * ‖(q : ℝ) ^ (-(1 / 2 : ℝ))‖) : False := by
  let K : ℕ := ⌈2 * (2 : ℝ) ^ (m.choose 2) * max C 0⌉₊ + 1
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_real_pos
  have hrpow : (q : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (q : ℝ) := by
    rw [Real.rpow_neg hq_real_pos.le, ← Real.sqrt_eq_rpow, one_div]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hq_real_pos.le _), hrpow] at hbound
  have h1 : 1 / (2 * (2 : ℝ) ^ (m.choose 2)) ≤ C * (1 / Real.sqrt (q : ℝ)) :=
    hlow.trans ((le_abs_self _).trans hbound)
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg K)]
    exact Real.sqrt_le_sqrt
      (by simpa only [K, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
        (Nat.cast_le (α := ℝ)).mpr hK)
  have hK_gt : 2 * (2 : ℝ) ^ (m.choose 2) * max C 0 < (K : ℝ) := by
    have hceil : 2 * (2 : ℝ) ^ (m.choose 2) * max C 0 ≤
        (⌈2 * (2 : ℝ) ^ (m.choose 2) * max C 0⌉₊ : ℝ) := Nat.le_ceil _
    have hK_real : (K : ℝ) = (⌈2 * (2 : ℝ) ^ (m.choose 2) * max C 0⌉₊ : ℝ) + 1 := by
      push_cast [K]; rfl
    linarith
  have hmul : (1 / (2 * (2 : ℝ) ^ (m.choose 2))) * Real.sqrt (q : ℝ) ≤
      (C * (1 / Real.sqrt (q : ℝ))) * Real.sqrt (q : ℝ) :=
    mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
  rw [mul_assoc, one_div_mul_cancel hsqrt_pos.ne', mul_one] at hmul
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hmul2 : Real.sqrt (q : ℝ) ≤ 2 * (2 : ℝ) ^ (m.choose 2) * max C 0 := by
    have hpos2 : (0 : ℝ) < 2 * (2 : ℝ) ^ (m.choose 2) := by positivity
    calc Real.sqrt (q : ℝ)
        = (2 * (2 : ℝ) ^ (m.choose 2)) *
            ((1 / (2 * (2 : ℝ) ^ (m.choose 2))) * Real.sqrt (q : ℝ)) := by
          field_simp [hpos2.ne']
      _ ≤ (2 * (2 : ℝ) ^ (m.choose 2)) * C := mul_le_mul_of_nonneg_left hmul hpos2.le
      _ ≤ (2 * (2 : ℝ) ^ (m.choose 2)) * max C 0 :=
          mul_le_mul_of_nonneg_left hC_le hpos2.le
      _ = 2 * (2 : ℝ) ^ (m.choose 2) * max C 0 := by ring
  linarith

/-- At $r = 0$, for every $m \ge 3$,
$\mathrm{dioph}_m^0(\mathbb{Z}/p\mathbb{Z}) - 2^{-\binom{m}{2}}$ is not $O(p^{-1/2})$ along
primes $p \to \infty$. -/
theorem not_isBigO_diophFin_zmod_zero_sub_inv_two_pow_choose {m : ℕ} (hm : 3 ≤ m) :
    ¬ ((fun p : {p : ℕ // p.Prime} ↦
          let _ : Fact p.1.Prime := ⟨p.2⟩
          diophFin (ZMod p.1) m 0 - 1 / (2 : ℝ) ^ (m.choose 2)) =O[Filter.atTop]
        (fun p : {p : ℕ // p.Prime} ↦ (p.1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have _ : Nonempty {p : ℕ // p.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  rw [Filter.eventually_atTop] at hC
  obtain ⟨p₀, hp₀⟩ := hC
  let K : ℕ := ⌈2 * (2 : ℝ) ^ (m.choose 2) * max C 0⌉₊ + 1
  let N : ℕ := max (max p₀.1 (4 * m + 1)) (K ^ 2)
  obtain ⟨p₁, hp₁_ge, hp₁_prime⟩ := Nat.exists_infinite_primes N
  let _ : Fact p₁.Prime := ⟨hp₁_prime⟩
  have hp₀_le : p₀ ≤ ⟨p₁, hp₁_prime⟩ :=
    (le_max_left p₀.1 _).trans ((le_max_left _ _).trans hp₁_ge)
  have hp4m : 4 * m + 1 ≤ p₁ := (le_max_right p₀.1 _).trans ((le_max_left _ _).trans hp₁_ge)
  have hpK2 : K ^ 2 ≤ p₁ := (le_max_right _ _).trans hp₁_ge
  have hp2 : p₁ ≠ 2 := by omega
  have hchar : ringChar (ZMod p₁) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hge_fin := diophFin_zero_ge (F := ZMod p₁) hchar (m := m) (by omega)
  rw [Nat.card_zmod] at hge_fin
  have hgap := two_mul_zero_pow_sub_ge hm (show (4 * m + 1 : ℝ) ≤ (p₁ : ℝ) by exact_mod_cast hp4m)
  have hlow : 1 / (2 * (2 : ℝ) ^ (m.choose 2)) ≤
      diophFin (ZMod p₁) m 0 - 1 / (2 : ℝ) ^ (m.choose 2) := by linarith
  exact false_of_sqrt_inv_bound hp₁_prime.pos hlow hpK2 (hp₀ ⟨p₁, hp₁_prime⟩ hp₀_le)

/-- At $r = 0$, for every $m \ge 3$,
$\mathrm{dioph}_m^0(\mathbb{Z}_p) - 2^{-\binom{m}{2}}$ is not $O(p^{-1/2})$ along primes
$p \to \infty$. -/
theorem not_isBigO_diophPadic_zero_sub_inv_two_pow_choose {m : ℕ} (hm : 3 ≤ m) :
    ¬ ((fun p : {p : ℕ // p.Prime} ↦
          let _ : Fact p.1.Prime := ⟨p.2⟩
          diophPadic m p.1 0 - 1 / (2 : ℝ) ^ (m.choose 2)) =O[Filter.atTop]
        (fun p : {p : ℕ // p.Prime} ↦ (p.1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have _ : Nonempty {p : ℕ // p.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  rw [Filter.eventually_atTop] at hC
  obtain ⟨p₀, hp₀⟩ := hC
  let K : ℕ := ⌈2 * (2 : ℝ) ^ (m.choose 2) * max C 0⌉₊ + 1
  let N : ℕ := max (max p₀.1 (4 * m + 1)) (K ^ 2)
  obtain ⟨p₁, hp₁_ge, hp₁_prime⟩ := Nat.exists_infinite_primes N
  let _ : Fact p₁.Prime := ⟨hp₁_prime⟩
  have hp₀_le : p₀ ≤ ⟨p₁, hp₁_prime⟩ :=
    (le_max_left p₀.1 _).trans ((le_max_left _ _).trans hp₁_ge)
  have hp4m : 4 * m + 1 ≤ p₁ := (le_max_right p₀.1 _).trans ((le_max_left _ _).trans hp₁_ge)
  have hpK2 : K ^ 2 ≤ p₁ := (le_max_right _ _).trans hp₁_ge
  have hp2 : p₁ ≠ 2 := by omega
  have hge_pad := diophPadic_zero_ge (p := p₁) hp2 (m := m) (by omega)
  have hgap := two_mul_zero_pow_sub_ge hm (show (4 * m + 1 : ℝ) ≤ (p₁ : ℝ) by exact_mod_cast hp4m)
  have hlow : 1 / (2 * (2 : ℝ) ^ (m.choose 2)) ≤
      diophPadic m p₁ 0 - 1 / (2 : ℝ) ^ (m.choose 2) := by linarith
  exact false_of_sqrt_inv_bound hp₁_prime.pos hlow hpK2 (hp₀ ⟨p₁, hp₁_prime⟩ hp₀_le)

/-- Specialization of `not_isBigO_diophPadic_zero_sub_inv_two_pow_choose` to $m = 4$ ($1 / 64$). -/
theorem not_isBigO_diophPadic_four_zero_sub_inv_sixty_four :
    ¬ ((fun p : {p : ℕ // p.Prime} ↦
          let _ : Fact p.1.Prime := ⟨p.2⟩
          diophPadic 4 p.1 0 - 1 / 64) =O[Filter.atTop]
        (fun p : {p : ℕ // p.Prime} ↦ (p.1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  simpa [show (4 : ℕ).choose 2 = 6 by decide, show (2 : ℝ) ^ (6 : ℕ) = 64 by norm_num] using
    not_isBigO_diophPadic_zero_sub_inv_two_pow_choose (m := 4) (by decide)

/-- At $r = 0$, for any sequence $K_i$ of nonarchimedean local fields (in particular
characteristic-$0$ local fields) with $\mathrm{char}\,\kappa_{K_i} \to \infty$ and $m \ge 3$,
$\mathrm{dioph}_m^0(\mathcal{O}_{K_i}) - 2^{-\binom{m}{2}}$ is not $O(p_i^{-1/2})$. -/
theorem not_isBigO_diophLocalRing_zero_sub_inv_two_pow_choose.{u} {m : ℕ} (hm : 3 ≤ m)
    (K : ℕ → Type u) [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)]
    [∀ i, TopologicalSpace (K i)] [∀ i, IsNonarchimedeanLocalField (K i)]
    (hp : Filter.Tendsto (fun i ↦ ringChar 𝓀[K i]) Filter.atTop Filter.atTop) :
    ¬ ((fun i ↦ diophLocalRing (K i) m 0 - 1 / (2 : ℝ) ^ (m.choose 2)) =O[Filter.atTop]
        (fun i ↦ (ringChar 𝓀[K i] : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  let L : ℕ := ⌈2 * (2 : ℝ) ^ (m.choose 2) * max C 0⌉₊ + 1
  have hev := hC.and (hp.eventually_gt_atTop (max (4 * m + 1) (L ^ 2)))
  obtain ⟨i, hbound, hgt⟩ := hev.exists
  have hp4m : 4 * m + 1 ≤ ringChar 𝓀[K i] := (le_max_left _ _).trans hgt.le
  have hpL2 : L ^ 2 ≤ ringChar 𝓀[K i] := (le_max_right _ _).trans hgt.le
  have hchar2 : ringChar 𝓀[K i] ≠ 2 := by omega
  obtain ⟨_, hle_q⟩ := ringChar_ge_three_and_le_natCard (F := 𝓀[K i]) hchar2
  have hge_loc := diophLocalRing_zero_ge (K := K i) hchar2 (m := m) (by omega)
  have hq4m : (4 * m + 1 : ℝ) ≤ (Nat.card 𝓀[K i] : ℝ) := by exact_mod_cast hp4m.trans hle_q
  have hgap := two_mul_zero_pow_sub_ge hm hq4m
  have hlow : 1 / (2 * (2 : ℝ) ^ (m.choose 2)) ≤
      diophLocalRing (K i) m 0 - 1 / (2 : ℝ) ^ (m.choose 2) := by linarith
  exact false_of_sqrt_inv_bound (by omega) hlow hpL2 hbound

/-- At $r = 0$, on the concrete sequence $K_i = \mathbb{Q}_{p_i}$ where $p_i$ is the $i$-th prime
(`Nat.nth Nat.Prime i`), $\mathrm{dioph}_m^0(\mathcal{O}_{\mathbb{Q}_{p_i}}) - 2^{-\binom{m}{2}}$
is not $O(p_i^{-1/2})$ for any $m \ge 3$. -/
theorem not_isBigO_diophLocalRing_nthPrime_zero {m : ℕ} (hm : 3 ≤ m) :
    ¬ ((fun i : ℕ ↦
          let _ : Fact (Nat.nth Nat.Prime i).Prime :=
            ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
          diophLocalRing ℚ_[Nat.nth Nat.Prime i] m 0 - 1 / (2 : ℝ) ^ (m.choose 2)) =O[Filter.atTop]
        (fun i : ℕ ↦
          let _ : Fact (Nat.nth Nat.Prime i).Prime :=
            ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
          (ringChar 𝓀[ℚ_[Nat.nth Nat.Prime i]] : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  let _ : ∀ i : ℕ, Fact (Nat.nth Nat.Prime i).Prime :=
    fun i ↦ ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
  have htend : Filter.Tendsto
      (fun i : ℕ ↦ ringChar 𝓀[ℚ_[Nat.nth Nat.Prime i]]) Filter.atTop Filter.atTop := by
    simp_rw [ringChar_residueField_padic]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  exact not_isBigO_diophLocalRing_zero_sub_inv_two_pow_choose hm
    (fun i ↦ ℚ_[Nat.nth Nat.Prime i]) htend

end Papers.arxiv_1902_09048

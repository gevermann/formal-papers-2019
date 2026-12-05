module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel D. Day, Pamela Fleischmann, Florin
   Manea, Dirk Nowotka, "k-Spectra of weakly-c-Balanced Words", arXiv:1904.09125 (v2),
   https://arxiv.org/abs/1904.09125. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_1904_09125.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# Deleting Sequences and Exact $k$-Spectrum Formulas for Alternating and Weakly-$c$-Balanced Words

This module formalizes deleting sequences, their equivalence relation on finite binary words,
reduction and normal-form lemmas for prefixes of $(\mathtt{a}\mathtt{b})^\omega$, the exact
binomial formula for the $\ell$-spectrum cardinality of $(\mathtt{a}\mathtt{b})^\omega$ prefixes,
and the $k$-spectrum cardinality of $(\mathtt{a}\mathtt{b})^{k-c}\mathtt{a}^c$.

## Main declarations

- `Papers.arxiv_1904_09125.DelSeq`, `Papers.arxiv_1904_09125.deleteAt`,
  `Papers.arxiv_1904_09125.DelSeqEquiv`: deleting sequences (`Fin k ↪o Fin n`), deletion of
  indexed positions, and deleting-sequence equivalence.
- `Papers.arxiv_1904_09125.reduceDelSeq`,
  `Papers.arxiv_1904_09125.deleteAt_altPrefix_reduce`: left-shifting consecutive deleted
  positions on prefixes of $(\mathtt{a}\mathtt{b})^\omega$.
- `Papers.arxiv_1904_09125.IsNormalPrefix`, `Papers.arxiv_1904_09125.IsNormalDelSeq`,
  `Papers.arxiv_1904_09125.exists_normal_delSeq`,
  `Papers.arxiv_1904_09125.deleteAt_altPrefix_ne_of_normal`: existence and uniqueness of normal
  deleting sequences on `altPrefix n`.
- `Papers.arxiv_1904_09125.card_kSpectrum_altPrefix`,
  `Papers.arxiv_1904_09125.card_kSpectrum_altPrefix_of_le`: exact formula and half-length
  corollary for the $\ell$-spectrum of `altPrefix n`.
- `Papers.arxiv_1904_09125.card_kSpectrum_altPow_append_taPow_le`,
  `Papers.arxiv_1904_09125.card_kSpectrum_altPow_append_taPow_gt`,
  `Papers.arxiv_1904_09125.card_kSpectrum_taPow_eq_one`,
  `Papers.arxiv_1904_09125.maxcbalanced_counterexample`: exact $i$-spectrum formula for
  $(\mathtt{a}\mathtt{b})^{k-c}\mathtt{a}^c$, together with a counterexample to the extra `+ 1`
  term in the source paper.

## Source correspondence

Corresponds to Section 3 (`card_c_balanced.tex:272-275, 299-451`) of `arXiv:1904.09125v2`:
- `card_c_balanced.tex:272-275`: `example_tb_taPow_append_ta`
- `card_c_balanced.tex:306-315` (Definition 7): `DelSeq`, `deleteAt`,
  `DelSeqEquiv`, `delSeq_example_abbaa`
- `card_c_balanced.tex:323-330` (Lemma 8): `reduceDelSeq`,
  `deleteAt_altPrefix_reduce`
- `card_c_balanced.tex:344-350` (Lemma 9): `IsNormalPrefix`,
  `IsNormalDelSeq`, `exists_normal_delSeq`
- `card_c_balanced.tex:365-374` (Lemma 10):
  `deleteAt_altPrefix_ne_of_normal`
- `card_c_balanced.tex:405-413` (Theorem 11): `card_kSpectrum_altPrefix`,
  `card_kSpectrum_altPrefix_of_le`
- `card_c_balanced.tex:418-447` (Theorem 12):
  `card_kSpectrum_altPow_append_taPow_le`, `card_kSpectrum_altPow_append_taPow_gt`,
  `card_kSpectrum_taPow_eq_one`, `maxcbalanced_counterexample`

## Formalization notes

In Theorem 12 (`card_c_balanced.tex:419, 444-445`), for $k \ge i > k - c$, the geometric sum
$\sum_{j = i+c-k}^{i-1} 2^{i-j-1}$ equals $2^{k-c} - 1$, so adding the $1$ for $\mathtt{a}^i$
yields $2^{k-c}$ rather than $1 + 2^{k-c}$, and the $(\mathtt{a}\mathtt{b})^{k-c-1}\mathtt{a}$
term assumes $c < k$. We refute the literal formula at $(k, c, i) = (3, 1, 3)$ in
`maxcbalanced_counterexample` and prove the sharp formulas in
`card_kSpectrum_altPow_append_taPow_gt` and `card_kSpectrum_taPow_eq_one`.
-/

public section

namespace Papers.arxiv_1904_09125

open scoped List

section DeletingSequence

/-- A deleting sequence of length `k` for words of length `n` is a strictly increasing map
`Fin k ↪o Fin n` selecting the positions to remove. -/
abbrev DelSeq (n k : ℕ) : Type := Fin k ↪o Fin n

private def keptIndices {n k : ℕ} (σ : Fin k ↪o Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i ↦ decide (∀ r : Fin k, σ r ≠ i)

private lemma pairwise_lt_finRange (n : ℕ) : List.Pairwise (· < ·) (List.finRange n) := by
  rw [List.pairwise_iff_getElem]
  intro i j _ _ hij
  simpa [Fin.lt_def] using hij

private lemma keptIndices_pairwise {n k : ℕ} (σ : Fin k ↪o Fin n) :
    List.Pairwise (· < ·) (keptIndices σ) :=
  (pairwise_lt_finRange n).filter _

private lemma mem_keptIndices {n k : ℕ} {σ : Fin k ↪o Fin n} {i : Fin n} :
    i ∈ keptIndices σ ↔ ∀ r : Fin k, σ r ≠ i := by
  simp [keptIndices]

private lemma length_keptIndices {n k : ℕ} (σ : Fin k ↪o Fin n) :
    (keptIndices σ).length = n - k := by
  have hnd : (keptIndices σ).Nodup := (keptIndices_pairwise σ).imp ne_of_lt
  have hfin : (keptIndices σ).toFinset = (Finset.univ.map σ.toEmbedding)ᶜ := by
    ext i; simp [keptIndices]
  rw [← List.toFinset_card_of_nodup hnd, hfin, Finset.card_compl]
  simp

private lemma eq_of_pairwise_lt {n : ℕ} {l₁ l₂ : List (Fin n)}
    (h₁ : List.Pairwise (· < ·) l₁) (h₂ : List.Pairwise (· < ·) l₂)
    (hmem : ∀ i : Fin n, i ∈ l₁ ↔ i ∈ l₂) : l₁ = l₂ := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ ha hb ↦ absurd (lt_trans ha hb) (lt_irrefl _))
    h₁ h₂ ?_
  rw [List.perm_ext_iff_of_nodup (h₁.imp ne_of_lt) (h₂.imp ne_of_lt)]
  exact hmem

/-- The scattered factor obtained from `w` by deleting the positions in the image of `σ`. -/
@[expose] def deleteAt (w : List Bool) {k : ℕ} (σ : Fin k ↪o Fin w.length) : List Bool :=
  ((List.finRange w.length).filter fun i ↦ decide (∀ j : Fin k, σ j ≠ i)).map fun i ↦ w[i]

/-- Definitional unfolding of `deleteAt`. -/
lemma deleteAt_def (w : List Bool) {k : ℕ} (σ : Fin k ↪o Fin w.length) :
    deleteAt w σ =
      ((List.finRange w.length).filter fun i ↦ decide (∀ j : Fin k, σ j ≠ i)).map
        fun i ↦ w[i] := rfl

private lemma deleteAt_eq_map_keptIndices (w : List Bool) {k : ℕ} (σ : Fin k ↪o Fin w.length) :
    deleteAt w σ = (keptIndices σ).map fun i ↦ w[i] := rfl

/-- Characterization of `deleteAt` using `i ∉ Set.range σ`. -/
lemma deleteAt_eq_filter_notMem_range (w : List Bool) {k : ℕ} (σ : Fin k ↪o Fin w.length)
    [DecidablePred (· ∉ Set.range σ)] :
    deleteAt w σ =
      ((List.finRange w.length).filter fun i ↦ decide (i ∉ Set.range σ)).map fun i ↦ w[i] := by
  rw [deleteAt_def]; congr 1
  exact List.filter_congr fun i _ ↦ by simp [Set.mem_range, eq_comm]

/-- Deleting `k` positions from `w` yields a word of length `w.length - k`. -/
@[simp, grind =] lemma length_deleteAt (w : List Bool) {k : ℕ} (σ : Fin k ↪o Fin w.length) :
    (deleteAt w σ).length = w.length - k := by
  rw [deleteAt_eq_map_keptIndices, List.length_map, length_keptIndices]

/-- The result of `deleteAt w σ` is a sublist (scattered factor) of `w`. -/
lemma deleteAt_sublist (w : List Bool) {k : ℕ} (σ : Fin k ↪o Fin w.length) :
    deleteAt w σ <+ w := by
  rw [deleteAt_eq_map_keptIndices]
  have hsub : keptIndices σ <+ List.finRange w.length := List.filter_sublist
  have hmap : (List.finRange w.length).map (fun i ↦ w[i]) = w :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  simpa only [hmap] using hsub.map fun i ↦ w[i]

/-- Every sublist `u <+ w` arises as `deleteAt w σ` for a deleting sequence of length
`w.length - u.length`. -/
lemma exists_delSeq_of_sublist {u w : List Bool} (h : u <+ w) :
    ∃ σ : Fin (w.length - u.length) ↪o Fin w.length, deleteAt w σ = u := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  let S : Finset (Fin w.length) := Finset.univ.map e.toEmbedding
  have hcard : Sᶜ.card = w.length - u.length := by simp [S, Finset.card_compl]
  let σ : Fin (w.length - u.length) ↪o Fin w.length := Sᶜ.orderEmbOfFin hcard
  refine ⟨σ, ?_⟩
  have hmap : Finset.univ.map σ.toEmbedding = Sᶜ := by ext x; simp [σ]
  have hofFn_pw : List.Pairwise (· < ·) (List.ofFn e) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    have hlt : (⟨i, hi⟩ : Fin u.length) < ⟨j, hj⟩ := Fin.mk_lt_mk.mpr hij
    simpa [Fin.lt_def] using Fin.lt_def.mp (e.strictMono hlt)
  have hkept_eq : keptIndices σ = List.ofFn e := by
    refine eq_of_pairwise_lt (keptIndices_pairwise σ) hofFn_pw fun i ↦ ?_
    rw [mem_keptIndices, List.mem_ofFn]
    constructor
    · intro hi
      by_contra hnot
      have hi_not : i ∉ S := fun hiS ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hiS
        exact hnot ⟨j, hj⟩
      obtain ⟨r, _, hr⟩ := Finset.mem_map.mp (hmap ▸ Finset.mem_compl.mpr hi_not)
      exact hi r hr
    · rintro ⟨j, rfl⟩ r hr
      have hmem : e j ∈ Finset.univ.map σ.toEmbedding :=
        Finset.mem_map.mpr ⟨r, Finset.mem_univ _, hr⟩
      rw [hmap, Finset.mem_compl] at hmem
      exact hmem (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  rw [deleteAt_eq_map_keptIndices, hkept_eq]
  exact List.ext_getElem (by simp) fun i _ hi₂ ↦ by simpa using (he ⟨i, hi₂⟩).symm

/-- Membership in `w.kSpectrum ℓ` (for `ℓ ≤ w.length`) in terms of deleting sequences of length
`w.length - ℓ`. -/
lemma mem_kSpectrum_iff_exists_delSeq {u w : List Bool} {ℓ : ℕ} (hℓ : ℓ ≤ w.length) :
    u ∈ w.kSpectrum ℓ ↔
      ∃ σ : Fin (w.length - ℓ) ↪o Fin w.length, deleteAt w σ = u := by
  rw [List.mem_kSpectrum_iff]
  constructor
  · rintro ⟨hsub, hlen⟩
    obtain ⟨σ, hσ⟩ := exists_delSeq_of_sublist hsub
    subst hlen; exact ⟨σ, hσ⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨deleteAt_sublist w σ, by rw [length_deleteAt]; omega⟩

/-- Equivalence of deleting sequences on `w`: two deleting sequences are equivalent if they yield
the same scattered factor. -/
@[expose] def DelSeqEquiv (w : List Bool) {k : ℕ} (σ₁ σ₂ : Fin k ↪o Fin w.length) : Prop :=
  deleteAt w σ₁ = deleteAt w σ₂

/-- Definitional unfolding of `DelSeqEquiv`. -/
lemma delSeqEquiv_def (w : List Bool) {k : ℕ} (σ₁ σ₂ : Fin k ↪o Fin w.length) :
    DelSeqEquiv w σ₁ σ₂ = (deleteAt w σ₁ = deleteAt w σ₂) := rfl

/-- Equational characterization of `DelSeqEquiv`. -/
@[simp, grind =] lemma delSeqEquiv_iff (w : List Bool) {k : ℕ}
    (σ₁ σ₂ : Fin k ↪o Fin w.length) :
    DelSeqEquiv w σ₁ σ₂ ↔ deleteAt w σ₁ = deleteAt w σ₂ := Iff.rfl

/-- Reflexivity of `DelSeqEquiv`. -/
lemma delSeqEquiv_refl (w : List Bool) {k : ℕ} (σ : Fin k ↪o Fin w.length) :
    DelSeqEquiv w σ σ := rfl

/-- Symmetry of `DelSeqEquiv`. -/
lemma delSeqEquiv_symm {w : List Bool} {k : ℕ} {σ₁ σ₂ : Fin k ↪o Fin w.length}
    (h : DelSeqEquiv w σ₁ σ₂) : DelSeqEquiv w σ₂ σ₁ := h.symm

/-- Transitivity of `DelSeqEquiv`. -/
lemma delSeqEquiv_trans {w : List Bool} {k : ℕ} {σ₁ σ₂ σ₃ : Fin k ↪o Fin w.length}
    (h₁ : DelSeqEquiv w σ₁ σ₂) (h₂ : DelSeqEquiv w σ₂ σ₃) :
    DelSeqEquiv w σ₁ σ₃ := h₁.trans h₂

/-- Computable decidability of `DelSeqEquiv`. -/
instance instDecidableDelSeqEquiv (w : List Bool) {k : ℕ} (σ₁ σ₂ : Fin k ↪o Fin w.length) :
    Decidable (DelSeqEquiv w σ₁ σ₂) :=
  inferInstanceAs (Decidable (deleteAt w σ₁ = deleteAt w σ₂))

/-- Example of equivalent deleting sequences for `w = abbaa`: `(0, 2, 3)`, `(0, 2, 4)`,
`(0, 1, 3)`, and `(0, 1, 4)` (0-based) all yield `ba`. -/
theorem delSeq_example_abbaa :
    let w : List Bool := [ta, tb, tb, ta, ta]
    let σ₁ : Fin 3 ↪o Fin w.length := OrderEmbedding.ofStrictMono
      (fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3) (by decide)
    let σ₂ : Fin 3 ↪o Fin w.length := OrderEmbedding.ofStrictMono
      (fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4) (by decide)
    let σ₃ : Fin 3 ↪o Fin w.length := OrderEmbedding.ofStrictMono
      (fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3) (by decide)
    let σ₄ : Fin 3 ↪o Fin w.length := OrderEmbedding.ofStrictMono
      (fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 4) (by decide)
    deleteAt w σ₁ = [tb, ta] ∧
      DelSeqEquiv w σ₁ σ₂ ∧ DelSeqEquiv w σ₁ σ₃ ∧ DelSeqEquiv w σ₁ σ₄ := by
  decide

end DeletingSequence

section ReductionAndNormalForm

private lemma exists_least_nat {P : ℕ → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  classical exact ⟨Nat.find h, Nat.find_spec h, fun _ hm ↦ Nat.find_min h hm⟩

private lemma le_orderEmbedding_apply {k n : ℕ} (σ : Fin k ↪o Fin n) (i : Fin k) :
    i.1 ≤ (σ i).1 := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_lt hm
    have hlt : (⟨m, hm_lt⟩ : Fin k) < ⟨m + 1, hm⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)
    have hstep : (σ ⟨m, hm_lt⟩).1 < (σ ⟨m + 1, hm⟩).1 := Fin.lt_def.mp (σ.strictMono hlt)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hm_lt) hstep)

private lemma orderEmbedding_add_le {k n : ℕ} (σ : Fin k ↪o Fin n) {i r : ℕ} (hir : i + r < k) :
    (σ ⟨i, by omega⟩).1 + r ≤ (σ ⟨i + r, hir⟩).1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (by omega)
    have hlt : (⟨i + r, by omega⟩ : Fin k) < ⟨i + (r + 1), hir⟩ := Fin.mk_lt_mk.mpr (by omega)
    have hstep := Fin.lt_def.mp (σ.strictMono hlt)
    omega

private lemma orderEmbedding_val_eq {k n : ℕ} (σ : Fin k ↪o Fin n) {a : Fin k} {m : ℕ}
    (hm : m < k) (ham : a.1 = m) : (σ a).1 = (σ ⟨m, hm⟩).1 :=
  congrArg (fun x : Fin k ↦ (σ x).1) (Fin.ext ham)

private def castPrefixDelSeq {n k : ℕ} (σ : Fin k ↪o Fin n) :
    Fin k ↪o Fin (altPrefix n).length :=
  σ.trans (Fin.castOrderIso (length_altPrefix n).symm).toOrderEmbedding

private lemma castPrefixDelSeq_apply {n k : ℕ} (σ : Fin k ↪o Fin n) (i : Fin k) :
    (castPrefixDelSeq σ i).1 = (σ i).1 := rfl

private def altWord {n k : ℕ} (σ : Fin k ↪o Fin n) : List Bool :=
  (keptIndices σ).map fun i ↦ decide (i.1 % 2 = 1)

private lemma keptIndices_castPrefixDelSeq {n k : ℕ} (σ : Fin k ↪o Fin n) :
    keptIndices (castPrefixDelSeq σ) =
      (keptIndices σ).map (Fin.cast (length_altPrefix n).symm) := by
  refine eq_of_pairwise_lt (keptIndices_pairwise _) ?_ fun i ↦ ?_
  · exact List.pairwise_map.mpr
      ((keptIndices_pairwise σ).imp fun {a b} h ↦ Fin.lt_def.mpr (Fin.lt_def.mp h))
  · simp only [mem_keptIndices, List.mem_map]
    refine ⟨fun hi ↦ ⟨i.cast (length_altPrefix n), fun r hr ↦ ?_, Fin.ext rfl⟩,
      fun ⟨a, ha, hia⟩ r hr ↦ ?_⟩
    · exact hi r (Fin.ext (by rw [castPrefixDelSeq_apply]; exact congrArg Fin.val hr))
    · exact ha r (Fin.ext (by
        rw [← castPrefixDelSeq_apply]
        exact (congrArg Fin.val hr).trans (congrArg Fin.val hia).symm))

private lemma deleteAt_altPrefix_eq {n k : ℕ} (σ : Fin k ↪o Fin n) :
    deleteAt (altPrefix n) (castPrefixDelSeq σ) = altWord σ := by
  rw [deleteAt_eq_map_keptIndices, keptIndices_castPrefixDelSeq, List.map_map, altWord]
  refine List.map_congr_left fun i _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [Fin.getElem_fin]; exact getElem_altPrefix i.isLt

private def shiftPairFn {n k : ℕ} (σ : Fin k ↪o Fin n) (j : ℕ) (i : Fin k) : Fin n :=
  if i.1 = j ∨ i.1 = j + 1 then
    ⟨(σ i).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (σ i).isLt⟩
  else σ i

private def shiftPairDelSeq {n k : ℕ} (σ : Fin k ↪o Fin n) (j : ℕ) (hj_lt : j + 1 < k)
    (hp : 1 ≤ (σ ⟨j, by omega⟩).1)
    (hgap : ∀ h : 1 ≤ j, (σ ⟨j - 1, by omega⟩).1 + 1 < (σ ⟨j, by omega⟩).1) :
    Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (shiftPairFn σ j)
    (fun a b hab ↦ by
      simp only [Fin.lt_def] at hab ⊢
      have hab_s : (σ a).1 < (σ b).1 := σ.strictMono hab
      dsimp [shiftPairFn]
      by_cases ha : a.1 = j ∨ a.1 = j + 1 <;> by_cases hb : b.1 = j ∨ b.1 = j + 1
      · simp only [ha, hb, ↓reduceIte]
        have ha_eq : a.1 = j := by rcases ha with h | h <;> rcases hb with h' | h' <;> omega
        have hpa : (σ a).1 = (σ ⟨j, by omega⟩).1 := orderEmbedding_val_eq σ (by omega) ha_eq
        omega
      · simp only [ha, hb, ↓reduceIte]; omega
      · simp only [ha, hb, ↓reduceIte]
        have hga := hgap (by omega)
        have hσa : (σ a).1 ≤ (σ ⟨j - 1, by omega⟩).1 :=
          σ.monotone (Fin.le_def.mpr (by dsimp; omega))
        have hσb : (σ ⟨j, by omega⟩).1 ≤ (σ b).1 :=
          σ.monotone (Fin.le_def.mpr (by dsimp; omega))
        omega
      · simp only [ha, hb, ↓reduceIte]; exact hab_s)

private lemma shiftPairDelSeq_apply {n k : ℕ} (σ : Fin k ↪o Fin n) (j : ℕ) (hj_lt : j + 1 < k)
    (hp : 1 ≤ (σ ⟨j, by omega⟩).1)
    (hgap : ∀ h : 1 ≤ j, (σ ⟨j - 1, by omega⟩).1 + 1 < (σ ⟨j, by omega⟩).1) (i : Fin k) :
    (shiftPairDelSeq σ j hj_lt hp hgap i).1 =
      if i.1 = j ∨ i.1 = j + 1 then (σ i).1 - 1 else (σ i).1 := by
  dsimp [shiftPairDelSeq, OrderEmbedding.ofStrictMono, shiftPairFn]
  split_ifs <;> rfl

private lemma altWord_shiftPair {n k : ℕ} (σ : Fin k ↪o Fin n) (j : ℕ)
    (hj_lt : j + 1 < k) (hp : 1 ≤ (σ ⟨j, by omega⟩).1)
    (hgap : ∀ h : 1 ≤ j, (σ ⟨j - 1, by omega⟩).1 + 1 < (σ ⟨j, by omega⟩).1)
    (hconsec : (σ ⟨j, by omega⟩).1 + 1 = (σ ⟨j + 1, hj_lt⟩).1) :
    altWord σ = altWord (shiftPairDelSeq σ j hj_lt hp hgap) := by
  let σ' := shiftPairDelSeq σ j hj_lt hp hgap
  let p := (σ ⟨j, by omega⟩).1
  have hp1 : 1 ≤ p := hp
  have hp1_lt : p + 1 < n := by have hlt := (σ ⟨j + 1, hj_lt⟩).isLt; omega
  let l₁ := keptIndices σ
  let l₂ := keptIndices σ'
  let g : Fin n → Fin n := fun i ↦ if i.1 = p - 1 then ⟨p + 1, hp1_lt⟩ else i
  have hl₁_not : ∀ i ∈ l₁, i.1 ≠ p ∧ i.1 ≠ p + 1 := fun i hi ↦ by
    rw [mem_keptIndices] at hi
    exact ⟨fun h ↦ hi ⟨j, by omega⟩ (Fin.ext h.symm),
      fun h ↦ hi ⟨j + 1, hj_lt⟩ (Fin.ext (h.trans hconsec).symm)⟩
  have hmap_pw : List.Pairwise (· < ·) (l₁.map g) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_map] at ha hb
    have hma := hl₁_not l₁[a] (List.getElem_mem ha)
    have hmb := hl₁_not l₁[b] (List.getElem_mem hb)
    have hlt_l : l₁[a].1 < l₁[b].1 :=
      List.pairwise_iff_getElem.mp (keptIndices_pairwise σ) a b ha hb hab
    simp only [List.getElem_map, Fin.lt_def]
    dsimp [g]
    split_ifs <;> try (dsimp only; omega)
    exact hlt_l
  have hpm1_mem : (⟨p - 1, by omega⟩ : Fin n) ∈ l₁ := by
    rw [mem_keptIndices]; intro r hr
    have hr' := congrArg Fin.val hr; dsimp only at hr'
    rcases Nat.lt_trichotomy r.1 j with h | h | h
    · have hga := hgap (by omega)
      have hle : (σ r).1 ≤ (σ ⟨j - 1, by omega⟩).1 := σ.monotone (Fin.le_def.mpr (by dsimp; omega))
      omega
    · have := orderEmbedding_val_eq σ (by omega) h; omega
    · have hle : p ≤ (σ r).1 := σ.monotone (Fin.le_def.mpr (by dsimp; omega)); omega
  have hpp1_mem : (⟨p + 1, hp1_lt⟩ : Fin n) ∈ l₂ := by
    rw [mem_keptIndices]; intro r hr
    have hr' := congrArg Fin.val hr
    rw [shiftPairDelSeq_apply] at hr'; dsimp only at hr'
    split_ifs at hr'
    · have hle : (σ r).1 ≤ (σ ⟨j + 1, hj_lt⟩).1 := σ.monotone (Fin.le_def.mpr (by dsimp; omega))
      omega
    · rcases Nat.lt_trichotomy r.1 j with h' | h' | h'
      · have hlt_fin : r < ⟨j, by omega⟩ := Fin.lt_def.mpr (by dsimp; exact h')
        have hlt := Fin.lt_def.mp (σ.strictMono hlt_fin)
        omega
      · omega
      · have hlt_fin : (⟨j + 1, hj_lt⟩ : Fin k) < r := Fin.lt_def.mpr (by dsimp; omega)
        have hlt := Fin.lt_def.mp (σ.strictMono hlt_fin)
        omega
  have hmap_eq : l₁.map g = l₂ := by
    refine eq_of_pairwise_lt hmap_pw (keptIndices_pairwise σ') fun z ↦ ?_
    by_cases hz1 : z.1 = p - 1
    · refine ⟨?_, fun hz2 ↦ ?_⟩
      · rw [List.mem_map]; rintro ⟨x, _, hgx⟩
        have hx' := congrArg Fin.val hgx; dsimp [g] at hx'
        split_ifs at hx' <;> (try dsimp only at hx') <;> omega
      · rw [mem_keptIndices] at hz2
        have hval : (σ' ⟨j, by omega⟩).1 = p - 1 := by
          simp only [σ', shiftPairDelSeq_apply, true_or, ↓reduceIte]; rfl
        exact absurd (Fin.ext (hval.trans hz1.symm)) (hz2 ⟨j, by omega⟩)
    · by_cases hz2 : z.1 = p
      · refine ⟨?_, fun hz2' ↦ ?_⟩
        · rw [List.mem_map]; rintro ⟨x, hx, hgx⟩
          have hx_not := hl₁_not x hx
          have hx' := congrArg Fin.val hgx; dsimp [g] at hx'
          split_ifs at hx' <;> (try dsimp only at hx') <;> omega
        · rw [mem_keptIndices] at hz2'
          have hval : (σ' ⟨j + 1, hj_lt⟩).1 = p := by
            simp only [σ', shiftPairDelSeq_apply, or_true, ↓reduceIte]; omega
          exact absurd (Fin.ext (hval.trans hz2.symm)) (hz2' ⟨j + 1, hj_lt⟩)
      · by_cases hz3 : z.1 = p + 1
        · have hz_eq : z = ⟨p + 1, hp1_lt⟩ := Fin.ext hz3
          subst hz_eq
          exact ⟨fun _ ↦ hpp1_mem,
            fun _ ↦ List.mem_map.mpr ⟨⟨p - 1, by omega⟩, hpm1_mem, Fin.ext (by simp [g])⟩⟩
        · constructor
          · rw [List.mem_map]; rintro ⟨x, hx, hgx⟩
            have hx_eq : x = z := Fin.ext (by
              have hx' := congrArg Fin.val hgx; dsimp [g] at hx'
              split_ifs at hx' <;> (try dsimp only at hx') <;> omega)
            subst hx_eq; rw [mem_keptIndices] at hx ⊢; intro r hr
            have hr' := congrArg Fin.val hr; rw [shiftPairDelSeq_apply] at hr'
            split_ifs at hr' with h
            · rcases h with h | h
              · have := orderEmbedding_val_eq σ (by omega) h; omega
              · have := orderEmbedding_val_eq σ hj_lt h; omega
            · exact hx r (Fin.ext hr')
          · intro hz
            refine List.mem_map.mpr ⟨z, ?_, Fin.ext (by dsimp [g]; split_ifs; omega)⟩
            rw [mem_keptIndices] at hz ⊢; intro r hr
            have hr' := congrArg Fin.val hr
            by_cases h : r.1 = j ∨ r.1 = j + 1
            · rcases h with h | h
              · have := orderEmbedding_val_eq σ (by omega) h; omega
              · have := orderEmbedding_val_eq σ hj_lt h; omega
            · exact hz r (Fin.ext (by simp [σ', shiftPairDelSeq_apply, h, hr']))
  change l₁.map (fun i ↦ decide (i.1 % 2 = 1)) = l₂.map (fun i ↦ decide (i.1 % 2 = 1))
  rw [← hmap_eq, List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  dsimp [g]; split_ifs with hi
  · dsimp only; rw [hi, show (p + 1) % 2 = (p - 1) % 2 by omega]
  · rfl

/-- Shifting `σ` at indices `(j, j + 1)` left by `1` for `1 ≤ j` when `σ (j - 1) + 1 < σ j`
and `σ j + 1 = σ (j + 1)`. -/
def reduceDelSeq {n k : ℕ} (σ : Fin k ↪o Fin n) (j : ℕ) (hj1 : 1 ≤ j) (hj_lt : j + 1 < k)
    (hgap : (σ ⟨j - 1, by omega⟩).1 + 1 < (σ ⟨j, by omega⟩).1)
    (hconsec : (σ ⟨j, by omega⟩).1 + 1 = (σ ⟨j + 1, hj_lt⟩).1) :
    Fin k ↪o Fin n :=
  shiftPairDelSeq σ j hj_lt (by omega) (fun _ ↦ hgap)

/-- Evaluation of `reduceDelSeq` at any index `i : Fin k`. -/
@[simp, grind =] lemma reduceDelSeq_apply {n k : ℕ} (σ : Fin k ↪o Fin n) (j : ℕ) (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < k)
    (hgap : (σ ⟨j - 1, by omega⟩).1 + 1 < (σ ⟨j, by omega⟩).1)
    (hconsec : (σ ⟨j, by omega⟩).1 + 1 = (σ ⟨j + 1, hj_lt⟩).1) (i : Fin k) :
    (reduceDelSeq σ j hj1 hj_lt hgap hconsec i).1 =
      if i.1 = j ∨ i.1 = j + 1 then (σ i).1 - 1 else (σ i).1 :=
  shiftPairDelSeq_apply σ j hj_lt (by omega) (fun _ ↦ hgap) i

/-- Definitional unfolding of `reduceDelSeq` as a function `Fin k → Fin n`. -/
lemma reduceDelSeq_def {n k : ℕ} (σ : Fin k ↪o Fin n) (j : ℕ) (hj1 : 1 ≤ j) (hj_lt : j + 1 < k)
    (hgap : (σ ⟨j - 1, by omega⟩).1 + 1 < (σ ⟨j, by omega⟩).1)
    (hconsec : (σ ⟨j, by omega⟩).1 + 1 = (σ ⟨j + 1, hj_lt⟩).1) :
    ⇑(reduceDelSeq σ j hj1 hj_lt hgap hconsec) =
      fun i : Fin k ↦
        if i.1 = j ∨ i.1 = j + 1 then
          ⟨(σ i).1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (σ i).isLt⟩
        else σ i := by
  funext i
  exact Fin.ext (by rw [reduceDelSeq_apply]; split_ifs <;> rfl)

/-- Left-shifting two consecutive deleted positions `(j, j + 1)` with `j ≥ 1` and a gap before `j`
produces an equivalent deleting sequence on `altPrefix n`. -/
theorem deleteAt_altPrefix_reduce {n k : ℕ} (σ : Fin k ↪o Fin n) (j : ℕ) (hj1 : 1 ≤ j)
    (hj_lt : j + 1 < k)
    (hgap : (σ ⟨j - 1, by omega⟩).1 + 1 < (σ ⟨j, by omega⟩).1)
    (hconsec : (σ ⟨j, by omega⟩).1 + 1 = (σ ⟨j + 1, hj_lt⟩).1) :
    DelSeqEquiv (altPrefix n)
      (σ.trans (Fin.castOrderIso (length_altPrefix n).symm).toOrderEmbedding)
      ((reduceDelSeq σ j hj1 hj_lt hgap hconsec).trans
        (Fin.castOrderIso (length_altPrefix n).symm).toOrderEmbedding) := by
  change DelSeqEquiv (altPrefix n) (castPrefixDelSeq σ)
    (castPrefixDelSeq (reduceDelSeq σ j hj1 hj_lt hgap hconsec))
  rw [delSeqEquiv_iff, deleteAt_altPrefix_eq, deleteAt_altPrefix_eq]
  exact altWord_shiftPair σ j hj_lt (by omega) (fun _ ↦ hgap) hconsec

/-- Normal-form predicate with explicit prefix length `j`: `σ` deletes `0, ..., j - 1`, skips `j`
(if `j < k`), and has no two consecutive positions from index `j` onward. -/
@[expose] def IsNormalPrefix {n k : ℕ} (j : ℕ) (σ : Fin k ↪o Fin n) : Prop :=
  j ≤ k ∧
    (∀ i : Fin k, i.1 < j → (σ i).1 = i.1) ∧
    (∀ hj : j < k, j < (σ ⟨j, hj⟩).1) ∧
    (∀ i : Fin k, ∀ hi : i.1 + 1 < k, j ≤ i.1 →
      (σ i).1 + 1 < (σ ⟨i.1 + 1, hi⟩).1)

/-- Definitional unfolding of `IsNormalPrefix`. -/
lemma isNormalPrefix_def {n k : ℕ} (j : ℕ) (σ : Fin k ↪o Fin n) :
    IsNormalPrefix j σ =
      (j ≤ k ∧ (∀ i : Fin k, i.1 < j → (σ i).1 = i.1) ∧ (∀ hj : j < k, j < (σ ⟨j, hj⟩).1) ∧
        (∀ i : Fin k, ∀ hi : i.1 + 1 < k, j ≤ i.1 →
          (σ i).1 + 1 < (σ ⟨i.1 + 1, hi⟩).1)) := rfl

/-- Equational characterization of `IsNormalPrefix`. -/
lemma isNormalPrefix_iff {n k : ℕ} {j : ℕ} {σ : Fin k ↪o Fin n} :
    IsNormalPrefix j σ ↔
      j ≤ k ∧ (∀ i : Fin k, i.1 < j → (σ i).1 = i.1) ∧ (∀ hj : j < k, j < (σ ⟨j, hj⟩).1) ∧
        (∀ i : Fin k, ∀ hi : i.1 + 1 < k, j ≤ i.1 →
          (σ i).1 + 1 < (σ ⟨i.1 + 1, hi⟩).1) := Iff.rfl

/-- Uniqueness of the prefix length `j` in `IsNormalPrefix`. -/
lemma isNormalPrefix_unique {n k : ℕ} {j₁ j₂ : ℕ} {σ : Fin k ↪o Fin n}
    (h₁ : IsNormalPrefix j₁ σ) (h₂ : IsNormalPrefix j₂ σ) : j₁ = j₂ := by
  by_contra hne
  rcases Nat.lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hj₁ : j₁ < k := hlt.trans_le h₂.1
    have hgt1 := h₁.2.2.1 hj₁
    have heq2 := h₂.2.1 ⟨j₁, hj₁⟩ hlt
    dsimp only at heq2; omega
  · exact hne rfl
  · have hj₂ : j₂ < k := hgt.trans_le h₁.1
    have hgt2 := h₂.2.2.1 hj₂
    have heq1 := h₁.2.1 ⟨j₂, hj₂⟩ hgt
    dsimp only at heq1; omega

/-- A deleting sequence `σ` is in normal form if it satisfies `IsNormalPrefix j σ` for some
`j ≤ k`. -/
@[expose] def IsNormalDelSeq {n k : ℕ} (σ : Fin k ↪o Fin n) : Prop :=
  ∃ j, IsNormalPrefix j σ

/-- Definitional unfolding of `IsNormalDelSeq`. -/
lemma isNormalDelSeq_def {n k : ℕ} (σ : Fin k ↪o Fin n) :
    IsNormalDelSeq σ = ∃ j, IsNormalPrefix j σ := rfl

/-- Equational characterization of `IsNormalDelSeq`. -/
lemma isNormalDelSeq_iff {n k : ℕ} {σ : Fin k ↪o Fin n} :
    IsNormalDelSeq σ ↔ ∃ j, IsNormalPrefix j σ := Iff.rfl

private lemma normal_add_two_mul_le {n k : ℕ} {j : ℕ} {σ : Fin k ↪o Fin n}
    (h : IsNormalPrefix j σ) {i r : ℕ} (hi : j ≤ i) (hir : i + r < k) :
    (σ ⟨i, by omega⟩).1 + 2 * r ≤ (σ ⟨i + r, hir⟩).1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (by omega)
    have h0 := h.2.2.2 ⟨i + r, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hstep : (σ ⟨i + r, by omega⟩).1 + 1 < (σ ⟨i + (r + 1), hir⟩).1 := by
      simpa [Nat.add_assoc] using h0
    omega

private lemma normal_prefix_step_from {n k : ℕ} {j : ℕ} {σ : Fin k ↪o Fin n}
    (h : IsNormalPrefix j σ) {r : ℕ} (hr : j + r < k) :
    j + 1 + 2 * r ≤ (σ ⟨j + r, hr⟩).1 := by
  have h0 : j < (σ ⟨j, by omega⟩).1 := h.2.2.1 (by omega : j < k)
  have hstep := normal_add_two_mul_le h le_rfl hr
  omega

private def HasPrefixOrConsec {n k : ℕ} (σ : Fin k ↪o Fin n) : Prop :=
  (∃ i : Fin k, ∃ hi : i.1 + 1 < k, (σ i).1 + 1 = (σ ⟨i.1 + 1, hi⟩).1) ∨
    (∃ hk : 0 < k, (σ ⟨0, hk⟩).1 = 0)

private lemma exists_normal_delSeq_aux (n k : ℕ) :
    ∀ M : ℕ, ∀ σ : Fin k ↪o Fin n, (∑ i : Fin k, (σ i).1) = M →
      ∃ j : ℕ, ∃ σ' : Fin k ↪o Fin n,
        IsNormalPrefix j σ' ∧ altWord σ = altWord σ' ∧
          (HasPrefixOrConsec σ' ↔ HasPrefixOrConsec σ) := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro σ hM
    by_cases hnorm : IsNormalDelSeq σ
    · obtain ⟨j, hj⟩ := hnorm; exact ⟨j, σ, hj, rfl, Iff.rfl⟩
    · have hex_ne : ∃ i : ℕ, ∃ hi : i < k, (σ ⟨i, hi⟩).1 ≠ i := by
        by_contra hall; push Not at hall
        exact hnorm ⟨k, le_rfl, fun i _ ↦ hall i.1 i.2, fun hk ↦ by omega, fun i _ hi ↦ by omega⟩
      obtain ⟨j, ⟨hj_lt, hj_ne⟩, hj_min⟩ := exists_least_nat hex_ne
      have hj_gt : j < (σ ⟨j, hj_lt⟩).1 := by
        have hle := le_orderEmbedding_apply σ ⟨j, hj_lt⟩
        dsimp only at hle; omega
      have hj_pref : ∀ i : Fin k, i.1 < j → (σ i).1 = i.1 := fun i hi ↦ by
        by_contra hne; exact hj_min i.1 hi ⟨i.2, hne⟩
      have hex_consec : ∃ i : ℕ, ∃ hi : i + 1 < k,
          j ≤ i ∧ (σ ⟨i, by omega⟩).1 + 1 = (σ ⟨i + 1, hi⟩).1 := by
        by_contra hno; push Not at hno
        apply hnorm
        refine ⟨j, le_of_lt hj_lt, hj_pref, fun _ ↦ hj_gt, fun i hi hji ↦ ?_⟩
        have hlt_s : (σ i).1 < (σ ⟨i.1 + 1, hi⟩).1 :=
          Fin.lt_def.mp (σ.strictMono (Fin.lt_def.mpr (by dsimp; exact Nat.lt_succ_self i.1)))
        have heq_l : (σ i).1 = (σ ⟨i.1, by omega⟩).1 := orderEmbedding_val_eq σ _ rfl
        have hne := hno i.1 hi hji
        omega
      obtain ⟨i₀, ⟨hi₀_lt, hi₀_ge, hi₀_consec⟩, hi₀_min⟩ := exists_least_nat hex_consec
      have hp_pos : 1 ≤ (σ ⟨i₀, by omega⟩).1 := by
        rcases Nat.eq_zero_or_pos i₀ with rfl | _
        · have heq := orderEmbedding_val_eq σ hj_lt
            (show (⟨0, by omega⟩ : Fin k).1 = j by dsimp; omega)
          omega
        · have hle := le_orderEmbedding_apply σ ⟨i₀, by omega⟩
          dsimp only at hle; omega
      have hgap : ∀ h : 1 ≤ i₀, (σ ⟨i₀ - 1, by omega⟩).1 + 1 < (σ ⟨i₀, by omega⟩).1 := by
        intro hi₀1
        by_cases hji₀ : j < i₀
        · have hmin := hi₀_min (i₀ - 1) (by omega)
          push Not at hmin
          have hne := hmin (by omega) (by omega)
          have heq_r : (σ ⟨i₀ - 1 + 1, by omega⟩).1 = (σ ⟨i₀, by omega⟩).1 :=
            orderEmbedding_val_eq σ (by omega) (by dsimp; omega)
          have hlt_s := Fin.lt_def.mp (σ.strictMono
            (Fin.mk_lt_mk.mpr (by omega) : (⟨i₀ - 1, by omega⟩ : Fin k) < ⟨i₀, by omega⟩))
          omega
        · have hij : i₀ = j := by omega
          have hp_prev := hj_pref ⟨i₀ - 1, by omega⟩ (by dsimp; omega)
          dsimp only at hp_prev
          have hlt_j : (σ ⟨j, hj_lt⟩).1 = (σ ⟨i₀, by omega⟩).1 :=
            orderEmbedding_val_eq σ _ hij.symm
          omega
      let σ₁ := shiftPairDelSeq σ i₀ hi₀_lt hp_pos hgap
      have heqv₁ := altWord_shiftPair σ i₀ hi₀_lt hp_pos hgap hi₀_consec
      have hsum_lt : (∑ i : Fin k, (σ₁ i).1) < M := by
        rw [← hM]
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨i₀, by omega⟩, Finset.mem_univ _, ?_⟩
        · simp only [σ₁, shiftPairDelSeq_apply]; split_ifs <;> omega
        · simp only [σ₁, shiftPairDelSeq_apply, true_or, ↓reduceIte]; omega
      obtain ⟨j', σ', hj', heqv₂, hhas⟩ := ih _ hsum_lt σ₁ rfl
      have hhas₁ : HasPrefixOrConsec σ₁ ↔ HasPrefixOrConsec σ := by
        have hσ : HasPrefixOrConsec σ := Or.inl ⟨⟨i₀, by omega⟩, hi₀_lt, hi₀_consec⟩
        have hσ₁ : HasPrefixOrConsec σ₁ := Or.inl ⟨⟨i₀, by omega⟩, hi₀_lt, by
          simp only [σ₁, shiftPairDelSeq_apply, true_or, or_true, ↓reduceIte]; omega⟩
        exact ⟨fun _ ↦ hσ, fun _ ↦ hσ₁⟩
      exact ⟨j', σ', hj', heqv₁.trans heqv₂, hhas.trans hhas₁⟩

/-- Existence of a normal-form deleting sequence equivalent to any deleting sequence `σ` on
`altPrefix n`, together with the characterization of `1 ≤ j`. -/
theorem exists_normal_delSeq {n k : ℕ} (σ : Fin k ↪o Fin n) :
    ∃ (j : ℕ) (σ' : Fin k ↪o Fin n),
      IsNormalPrefix j σ' ∧
      DelSeqEquiv (altPrefix n)
        (σ.trans (Fin.castOrderIso (length_altPrefix n).symm).toOrderEmbedding)
        (σ'.trans (Fin.castOrderIso (length_altPrefix n).symm).toOrderEmbedding) ∧
      (1 ≤ j ↔
        (∃ i : Fin k, ∃ hi : i.1 + 1 < k,
          (σ i).1 + 1 = (σ ⟨i.1 + 1, hi⟩).1) ∨
        (∃ hk : 0 < k, (σ ⟨0, hk⟩).1 = 0)) := by
  obtain ⟨j, σ', hj, heqv, hhas⟩ := exists_normal_delSeq_aux n k _ σ rfl
  refine ⟨j, σ', hj, ?_, ?_⟩
  · change DelSeqEquiv (altPrefix n) (castPrefixDelSeq σ) (castPrefixDelSeq σ')
    rw [delSeqEquiv_iff, deleteAt_altPrefix_eq, deleteAt_altPrefix_eq]; exact heqv
  · dsimp only [HasPrefixOrConsec] at hhas; rw [← hhas]
    constructor
    · intro hj1
      have h0k : 0 < k := lt_of_lt_of_le (by omega) hj.1
      exact Or.inr ⟨h0k, hj.2.1 ⟨0, h0k⟩ hj1⟩
    · intro h; by_contra hj0
      have hj_eq : j = 0 := by omega
      subst hj_eq
      rcases h with ⟨i, hi, hconsec⟩ | ⟨hk, hzero⟩
      · have := hj.2.2.2 i hi (Nat.zero_le _); omega
      · have := hj.2.2.1 hk; omega

private lemma filter_split_lt_ge (n a : ℕ) (l : List (Fin n)) (hl : List.Pairwise (· < ·) l) :
    l = l.filter (fun i : Fin n ↦ decide (i.1 < a)) ++
      l.filter (fun i : Fin n ↦ decide (a ≤ i.1)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hpw := List.pairwise_cons.mp hl
    have ih' := ih hpw.2
    by_cases hxa : x.1 < a
    · simp [hxa, show ¬ a ≤ x.1 by omega, ← ih']
    · have hxs1 : xs.filter (fun i : Fin n ↦ decide (i.1 < a)) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy
        have := Fin.lt_def.mp (hpw.1 y hy); simp only [decide_eq_true_eq]; omega
      have hxs2 : xs.filter (fun i : Fin n ↦ decide (a ≤ i.1)) = xs := by
        rw [List.filter_eq_self]; intro y hy
        have := Fin.lt_def.mp (hpw.1 y hy); simp only [decide_eq_true_eq]; omega
      simp [hxa, show a ≤ x.1 by omega, hxs1, hxs2]

private lemma filter_ge_head_eq {n a : ℕ} {l : List (Fin n)} (hl : List.Pairwise (· < ·) l)
    {b : Fin n} (hb_mem : b ∈ l) (hab : a ≤ b.1) (hb_min : ∀ y ∈ l, a ≤ y.1 → b ≤ y) :
    ∃ tail : List (Fin n), l.filter (fun i : Fin n ↦ decide (a ≤ i.1)) = b :: tail := by
  have hpw := hl.filter (fun i : Fin n ↦ decide (a ≤ i.1))
  cases h : l.filter (fun i : Fin n ↦ decide (a ≤ i.1)) with
  | nil =>
    have hb_f : b ∈ l.filter (fun i : Fin n ↦ decide (a ≤ i.1)) :=
      List.mem_filter.mpr ⟨hb_mem, decide_eq_true hab⟩
    rw [h] at hb_f; simp at hb_f
  | cons y ys =>
    have hy_mem : y ∈ l.filter (fun i : Fin n ↦ decide (a ≤ i.1)) := h ▸ List.mem_cons_self
    rw [List.mem_filter, decide_eq_true_eq] at hy_mem
    have hby : b ≤ y := hb_min y hy_mem.1 hy_mem.2
    have hb_f : b ∈ y :: ys := h ▸ List.mem_filter.mpr ⟨hb_mem, decide_eq_true hab⟩
    rcases List.mem_cons.mp hb_f with rfl | hb_ys
    · exact ⟨ys, rfl⟩
    · rw [h] at hpw
      exact absurd (lt_of_lt_of_le ((List.pairwise_cons.mp hpw).1 b hb_ys) hby) (lt_irrefl _)

private lemma head_altWord_of_isNormalPrefix {n k j : ℕ} {σ : Fin k ↪o Fin n}
    (hj : IsNormalPrefix j σ) (hjn : j < n) :
    (altWord σ)[0]? = some (decide (j % 2 = 1)) := by
  let l := keptIndices σ
  have hb_mem : (⟨j, hjn⟩ : Fin n) ∈ l := by
    rw [mem_keptIndices]; intro t ht
    have ht' := congrArg Fin.val ht; dsimp only at ht'
    rcases lt_or_ge t.1 j with htj | htj
    · have := hj.2.1 t htj; omega
    · have hj_lt_k : j < k := lt_of_le_of_lt htj t.isLt
      have hle' : (σ ⟨j, hj_lt_k⟩).1 ≤ (σ t).1 := σ.monotone (Fin.le_def.mpr (by dsimp; omega))
      have hgt' : j < (σ ⟨j, hj_lt_k⟩).1 := hj.2.2.1 hj_lt_k
      omega
  obtain ⟨tail, htail⟩ := filter_ge_head_eq (keptIndices_pairwise σ) hb_mem (Nat.zero_le _)
    (fun y hy _ ↦ by
      by_contra hnot; rw [mem_keptIndices] at hy; simp only [Fin.le_def] at hnot
      have hlt' : y.1 < j := by omega
      have hyk : y.1 < k := hlt'.trans_le hj.1
      exact hy ⟨y.1, hyk⟩ (Fin.ext (hj.2.1 ⟨y.1, hyk⟩ hlt')))
  have hfl : l.filter (fun i : Fin n ↦ decide (0 ≤ i.1)) = l := by
    rw [List.filter_eq_self]; intro _ _; simp
  rw [hfl] at htail
  rw [altWord]
  change (l.map fun i ↦ decide (i.1 % 2 = 1))[0]? = _
  rw [htail, List.map_cons, List.getElem?_cons_zero]

private lemma mem_keptIndices_lt_iff {n k j r : ℕ} {σ : Fin k ↪o Fin n}
    (hj : IsNormalPrefix j σ) (hjk : j + r ≤ k) {p : ℕ}
    (hp : ∀ hr : j + r < k, j + p ≤ (σ ⟨j + r, hr⟩).1)
    {i : Fin n} (hi : i.1 < j + p) :
    i ∈ keptIndices σ ↔
      j ≤ i.1 ∧ ∀ s : ℕ, ∀ hs : s < r, (σ ⟨j + s, by omega⟩).1 - j ≠ i.1 - j := by
  rw [mem_keptIndices]
  constructor
  · intro hnot
    have hij : j ≤ i.1 := by
      by_contra hlt'
      have hlt_lt : i.1 < j := Nat.not_le.mp hlt'
      have hik : i.1 < k := hlt_lt.trans_le hj.1
      exact hnot ⟨i.1, hik⟩ (Fin.ext (hj.2.1 ⟨i.1, hik⟩ hlt_lt))
    refine ⟨hij, fun s hs heq ↦ ?_⟩
    have h0 := normal_prefix_step_from hj (by omega : j + s < k)
    exact hnot ⟨j + s, by omega⟩ (Fin.ext (by omega))
  · rintro ⟨hij, hfor⟩ t ht
    have ht' := congrArg Fin.val ht
    rcases lt_or_ge t.1 j with htj | htj
    · have := hj.2.1 t htj; omega
    · rcases lt_or_ge t.1 (j + r) with htr | htr
      · have h0 := normal_prefix_step_from hj (by omega : j + (t.1 - j) < k)
        have hteq : (⟨j + (t.1 - j), by omega⟩ : Fin k) = t := by ext; dsimp; omega
        have heq_s := hfor (t.1 - j) (by omega)
        simp only [hteq] at heq_s; omega
      · have hjrk : j + r < k := by omega
        have hle' : (σ ⟨j + r, hjrk⟩).1 ≤ (σ t).1 := σ.monotone (Fin.le_def.mpr (by dsimp; omega))
        have hp' := hp hjrk; omega

private lemma altWord_ne_of_mismatch
    {n k : ℕ} {σ₁ σ₂ : Fin k ↪o Fin n} {j₁ j₂ r : ℕ}
    (hj₁ : IsNormalPrefix j₁ σ₁) (hj₂ : IsNormalPrefix j₂ σ₂)
    (hmod : j₁ % 2 = j₂ % 2) (hr₁ : j₁ + r < k) (hr₂ : r ≤ k - j₂)
    (hpref : ∀ s : ℕ, ∀ hs : s < r,
      (σ₁ ⟨j₁ + s, by omega⟩).1 - j₁ = (σ₂ ⟨j₂ + s, by omega⟩).1 - j₂)
    (hp₁ : (σ₁ ⟨j₁ + r, hr₁⟩).1 - j₁ + 1 < n - j₁)
    (hp₂ : (σ₁ ⟨j₁ + r, hr₁⟩).1 - j₁ < n - j₂)
    (hlt : ∀ hr2 : j₂ + r < k,
      (σ₁ ⟨j₁ + r, hr₁⟩).1 - j₁ < (σ₂ ⟨j₂ + r, hr2⟩).1 - j₂) :
    altWord σ₁ ≠ altWord σ₂ := by
  let p := (σ₁ ⟨j₁ + r, hr₁⟩).1 - j₁
  have hp_step := normal_prefix_step_from hj₁ hr₁
  have hp_pos : 1 ≤ p := by omega
  have hp_eq : j₁ + p = (σ₁ ⟨j₁ + r, hr₁⟩).1 := by omega
  let l₁ := keptIndices σ₁
  let l₂ := keptIndices σ₂
  have hl₁_pw := keptIndices_pairwise σ₁
  have hl₂_pw := keptIndices_pairwise σ₂
  let b₁ : Fin n := ⟨j₁ + p + 1, by omega⟩
  let b₂ : Fin n := ⟨j₂ + p, by omega⟩
  have hb₁_mem : b₁ ∈ l₁ := by
    rw [mem_keptIndices]; intro t ht
    have ht' := congrArg Fin.val ht; dsimp [b₁] at ht'
    rcases le_or_gt t.1 (j₁ + r) with hle | hgt
    · have hle' : (σ₁ t).1 ≤ (σ₁ ⟨j₁ + r, hr₁⟩).1 := σ₁.monotone (Fin.le_def.mpr (by dsimp; omega))
      omega
    · have hjr1 : j₁ + r + 1 < k := by omega
      have hstep : (σ₁ ⟨j₁ + r, hr₁⟩).1 + 1 < (σ₁ ⟨j₁ + r + 1, hjr1⟩).1 := by
        simpa using hj₁.2.2.2 ⟨j₁ + r, hr₁⟩ hjr1 (Nat.le_add_right j₁ r)
      have hle' : (σ₁ ⟨j₁ + r + 1, hjr1⟩).1 ≤ (σ₁ t).1 :=
        σ₁.monotone (Fin.le_def.mpr (by dsimp; omega))
      omega
  have hb₁_min : ∀ y ∈ l₁, j₁ + p ≤ y.1 → b₁ ≤ y := by
    intro y hy hya; rw [mem_keptIndices] at hy
    have hne : y.1 ≠ j₁ + p := fun heq ↦
      hy ⟨j₁ + r, hr₁⟩ (Fin.ext (hp_eq.symm.trans heq.symm))
    simp only [Fin.le_def, b₁]; omega
  have hb₂_mem : b₂ ∈ l₂ := by
    rw [mem_keptIndices]; intro t ht
    have ht' := congrArg Fin.val ht; dsimp [b₂] at ht'
    rcases lt_or_ge t.1 (j₂ + r) with hlt' | hge'
    · by_cases htj₂ : t.1 < j₂
      · have := hj₂.2.1 t htj₂; omega
      · have hpr := hpref (t.1 - j₂) (by omega)
        have hteq : (⟨j₂ + (t.1 - j₂), by omega⟩ : Fin k) = t := by ext; dsimp; omega
        rw [hteq] at hpr
        have hlt_s := Fin.lt_def.mp (σ₁.strictMono
          (Fin.mk_lt_mk.mpr (by omega) : (⟨j₁ + (t.1 - j₂), by omega⟩ : Fin k) < ⟨j₁ + r, hr₁⟩))
        have h0 := normal_prefix_step_from hj₁ (by omega : j₁ + (t.1 - j₂) < k)
        omega
    · have hj₂r : j₂ + r < k := by omega
      have hlt' := hlt hj₂r
      have hle' : (σ₂ ⟨j₂ + r, hj₂r⟩).1 ≤ (σ₂ t).1 :=
        σ₂.monotone (Fin.le_def.mpr (by dsimp; omega))
      have hle_j := le_orderEmbedding_apply σ₂ ⟨j₂ + r, hj₂r⟩
      omega
  obtain ⟨tail₁, htail₁⟩ := filter_ge_head_eq hl₁_pw hb₁_mem (by simp [b₁]) hb₁_min
  obtain ⟨tail₂, htail₂⟩ := filter_ge_head_eq (a := j₂ + p) hl₂_pw hb₂_mem (by simp [b₂])
    (fun y _ hya ↦ by simp only [Fin.le_def, b₂]; omega)
  let pre₁ := l₁.filter fun i : Fin n ↦ decide (i.1 < j₁ + p)
  let pre₂ := l₂.filter fun i : Fin n ↦ decide (i.1 < j₂ + p)
  have hj₁_le : j₁ ≤ k := hj₁.1
  have hj₂_le : j₂ ≤ k := hj₂.1
  have hp_sub₂ : ∀ hr2 : j₂ + r < k, j₂ + p ≤ (σ₂ ⟨j₂ + r, hr2⟩).1 := fun hr2 ↦ by
    have := hlt hr2; have := le_orderEmbedding_apply σ₂ ⟨j₂ + r, hr2⟩; omega
  have hpre_len : pre₁.length = pre₂.length := by
    rw [← List.toFinset_card_of_nodup ((hl₁_pw.filter _).imp ne_of_lt),
      ← List.toFinset_card_of_nodup ((hl₂_pw.filter _).imp ne_of_lt)]
    refine Finset.card_bij
      (fun i hi ↦ ⟨i.1 - j₁ + j₂, by
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi; omega⟩)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun z hz ↦ ?_)
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi ⊢
      have h1 := (mem_keptIndices_lt_iff hj₁ (by omega) (fun _ ↦ le_of_eq hp_eq) hi.2).mp hi.1
      have h2 : (⟨i.1 - j₁ + j₂, by omega⟩ : Fin n).1 < j₂ + p := by dsimp; omega
      rw [mem_keptIndices_lt_iff hj₂ (by omega) hp_sub₂ h2]
      exact ⟨⟨by dsimp; omega,
        fun s hs ↦ by have hpr := hpref s hs; have := h1.2 s hs; dsimp; omega⟩, h2⟩
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi₁ hi₂
      have h1 := (mem_keptIndices_lt_iff hj₁ (by omega) (fun _ ↦ le_of_eq hp_eq) hi₁.2).mp hi₁.1
      have h2 := (mem_keptIndices_lt_iff hj₁ (by omega) (fun _ ↦ le_of_eq hp_eq) hi₂.2).mp hi₂.1
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hz ⊢
      have h1 := (mem_keptIndices_lt_iff hj₂ (by omega) hp_sub₂ hz.2).mp hz.1
      have h2 : (⟨z.1 - j₂ + j₁, by omega⟩ : Fin n).1 < j₁ + p := by dsimp; omega
      refine ⟨⟨z.1 - j₂ + j₁, by omega⟩, ⟨?_, h2⟩, Fin.ext (by dsimp; omega)⟩
      rw [mem_keptIndices_lt_iff hj₁ (by omega) (fun _ ↦ le_of_eq hp_eq) h2]
      exact ⟨by dsimp; omega,
        fun s hs ↦ by have hpr := hpref s hs; have := h1.2 s hs; dsimp; omega⟩
  intro heq
  change l₁.map (fun i ↦ decide (i.1 % 2 = 1)) = l₂.map (fun i ↦ decide (i.1 % 2 = 1)) at heq
  have hsplit₁ := filter_split_lt_ge n (j₁ + p) l₁ hl₁_pw
  have hsplit₂ := filter_split_lt_ge n (j₂ + p) l₂ hl₂_pw
  change l₁ = pre₁ ++ l₁.filter (fun i : Fin n ↦ decide (j₁ + p ≤ i.1)) at hsplit₁
  change l₂ = pre₂ ++ l₂.filter (fun i : Fin n ↦ decide (j₂ + p ≤ i.1)) at hsplit₂
  rw [htail₁] at hsplit₁; rw [htail₂] at hsplit₂
  rw [hsplit₁, hsplit₂, List.map_append, List.map_append, List.map_cons, List.map_cons] at heq
  have hlen : (pre₁.map fun i ↦ decide (i.1 % 2 = 1)).length =
      (pre₂.map fun i ↦ decide (i.1 % 2 = 1)).length := by simp [hpre_len]
  have hhead := List.head_eq_of_cons_eq (List.append_inj heq hlen).2
  dsimp [b₁, b₂] at hhead
  have hmod1 : (j₁ + p + 1) % 2 = 1 - (j₂ + p) % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one (j₂ + p) with hm | hm <;> simp [hm, hmod1] at hhead

private lemma altWord_ne_of_normal_le {n k j₁ j₂ : ℕ} {σ₁ σ₂ : Fin k ↪o Fin n}
    (hj₁ : IsNormalPrefix j₁ σ₁) (hj₂ : IsNormalPrefix j₂ σ₂)
    (hle : j₁ ≤ j₂) (hne : σ₁ ≠ σ₂) :
    altWord σ₁ ≠ altWord σ₂ := by
  classical
  rcases eq_or_lt_of_le hle with rfl | hjlt
  · have hex : ∃ r : ℕ, ∃ hr : j₁ + r < k, (σ₁ ⟨j₁ + r, hr⟩).1 ≠ (σ₂ ⟨j₁ + r, hr⟩).1 := by
      by_contra hall; push Not at hall; apply hne; ext i
      by_cases hi : i.1 < j₁
      · rw [hj₁.2.1 i hi, hj₂.2.1 i hi]
      · have hieq : (⟨j₁ + (i.1 - j₁), by omega⟩ : Fin k) = i := by ext; dsimp; omega
        simpa [hieq] using hall (i.1 - j₁) (by omega)
    obtain ⟨r, ⟨hr_lt, hr_ne⟩, hr_min⟩ := exists_least_nat hex
    have hpref : ∀ s : ℕ, ∀ hs : s < r,
        (σ₁ ⟨j₁ + s, by omega⟩).1 - j₁ = (σ₂ ⟨j₁ + s, by omega⟩).1 - j₁ := fun s hs ↦ by
      by_contra hne'; exact hr_min s hs ⟨by omega, fun h ↦ hne' (by omega)⟩
    have := normal_prefix_step_from hj₁ hr_lt; have := normal_prefix_step_from hj₂ hr_lt
    have := (σ₁ ⟨j₁ + r, hr_lt⟩).isLt; have := (σ₂ ⟨j₁ + r, hr_lt⟩).isLt
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · exact altWord_ne_of_mismatch hj₁ hj₂ rfl hr_lt (by omega) hpref
        (by omega) (by omega) (fun _ ↦ by omega)
    · exact fun h ↦ altWord_ne_of_mismatch hj₂ hj₁ rfl hr_lt (by omega)
        (fun s hs ↦ (hpref s hs).symm) (by omega) (by omega) (fun _ ↦ by omega) h.symm
  · have hj₁_lt_k : j₁ < k := hjlt.trans_le hj₂.1
    have hj₂_le : j₂ ≤ k := hj₂.1
    have hk_lt_n : k < n := by
      have := hj₁.2.2.1 hj₁_lt_k
      have := orderEmbedding_add_le σ₁ (i := j₁) (r := k - 1 - j₁) (by omega)
      have := (σ₁ ⟨j₁ + (k - 1 - j₁), by omega⟩).isLt
      omega
    intro heq
    have hhead_eq := congrArg (fun l : List Bool ↦ l[0]?) heq
    rw [head_altWord_of_isNormalPrefix hj₁ (hj₁_lt_k.trans hk_lt_n),
      head_altWord_of_isNormalPrefix hj₂ (hj₂.1.trans_lt hk_lt_n), Option.some.injEq] at hhead_eq
    have hmod : j₁ % 2 = j₂ % 2 := by
      rcases Nat.mod_two_eq_zero_or_one j₁ with m₁ | m₁ <;>
        rcases Nat.mod_two_eq_zero_or_one j₂ with m₂ | m₂ <;> simp [m₁, m₂] at hhead_eq ⊢
    have hd2 : 2 ≤ j₂ - j₁ := by omega
    by_cases hex_diff : ∃ s : ℕ, ∃ hs : s < k - j₂,
        (σ₁ ⟨j₁ + s, by omega⟩).1 - j₁ ≠ (σ₂ ⟨j₂ + s, by omega⟩).1 - j₂
    · obtain ⟨r, ⟨hr_lt, hr_ne⟩, hr_min⟩ := exists_least_nat hex_diff
      have hpref : ∀ s : ℕ, ∀ hs : s < r,
          (σ₁ ⟨j₁ + s, by omega⟩).1 - j₁ = (σ₂ ⟨j₂ + s, by omega⟩).1 - j₂ := fun s hs ↦ by
        by_contra hne'; exact hr_min s hs ⟨by omega, hne'⟩
      have := (σ₂ ⟨j₂ + r, by omega⟩).isLt
      have := le_orderEmbedding_apply σ₂ ⟨j₂ + r, by omega⟩
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · exact altWord_ne_of_mismatch hj₁ hj₂ hmod (by omega) (le_of_lt hr_lt) hpref
          (by omega) (by omega) (fun _ ↦ hlt) heq
      · have hup₁ : (σ₁ ⟨j₁ + r, by omega⟩).1 - j₁ ≤ n - j₂ - 1 := by
          have := orderEmbedding_add_le σ₁ (i := j₁ + r) (r := k - 1 - (j₁ + r)) (by omega)
          have := (σ₁ ⟨j₁ + r + (k - 1 - (j₁ + r)), by omega⟩).isLt
          have := normal_prefix_step_from hj₁ (by omega : j₁ + r < k)
          omega
        have := (σ₁ ⟨j₁ + r, by omega⟩).isLt
        exact altWord_ne_of_mismatch hj₂ hj₁ hmod.symm (by omega) (by omega)
          (fun s hs ↦ (hpref s hs).symm) (by omega) (by omega) (fun _ ↦ hgt) heq.symm
    · push Not at hex_diff
      have hr₁ : j₁ + (k - j₂) < k := by omega
      have hbound : (σ₁ ⟨j₁ + (k - j₂), hr₁⟩).1 - j₁ < n - j₂ := by
        have := normal_add_two_mul_le hj₁ (i := j₁ + (k - j₂)) (r := j₂ - j₁ - 1)
          (by omega) (by omega)
        have := (σ₁ ⟨j₁ + (k - j₂) + (j₂ - j₁ - 1), by omega⟩).isLt
        omega
      exact altWord_ne_of_mismatch hj₁ hj₂ hmod hr₁ le_rfl (fun s hs ↦ hex_diff s hs)
        (by omega) hbound (fun _ ↦ by omega) heq

/-- Uniqueness of normal-form deleting sequences on `altPrefix n`: distinct normal deleting
sequences yield distinct scattered factors. -/
theorem deleteAt_altPrefix_ne_of_normal {n k : ℕ} {σ₁ σ₂ : Fin k ↪o Fin n}
    (h₁ : IsNormalDelSeq σ₁) (h₂ : IsNormalDelSeq σ₂) (hne : σ₁ ≠ σ₂) :
    deleteAt (altPrefix n)
        (σ₁.trans (Fin.castOrderIso (length_altPrefix n).symm).toOrderEmbedding) ≠
      deleteAt (altPrefix n)
        (σ₂.trans (Fin.castOrderIso (length_altPrefix n).symm).toOrderEmbedding) := by
  change deleteAt (altPrefix n) (castPrefixDelSeq σ₁) ≠
    deleteAt (altPrefix n) (castPrefixDelSeq σ₂)
  rw [ne_eq, deleteAt_altPrefix_eq, deleteAt_altPrefix_eq]
  obtain ⟨j₁, hj₁⟩ := h₁; obtain ⟨j₂, hj₂⟩ := h₂
  rcases le_total j₁ j₂ with hle | hle
  · exact altWord_ne_of_normal_le hj₁ hj₂ hle hne
  · exact (altWord_ne_of_normal_le hj₂ hj₁ hle hne.symm).symm

end ReductionAndNormalForm

section AltPrefixSpectrum

private def decodeNormalFn (n ℓ j : ℕ) (hℓ : ℓ ≤ n) (hj : j ≤ n - ℓ)
    (T : Finset (Fin ℓ)) (hT : T.card = n - ℓ - j) (i : Fin (n - ℓ)) : Fin n :=
  if hi : i.1 < j then ⟨i.1, by omega⟩
  else
    let r : Fin (n - ℓ - j) := ⟨i.1 - j, by omega⟩
    let τ := T.orderEmbOfFin hT
    have hℓ_pos : 0 < ℓ := (τ r).pos
    ⟨j + 1 + (τ r).1 + r.1, by have htr := (τ r).isLt; omega⟩

private def decodeNormalDelSeq (n ℓ j : ℕ) (hℓ : ℓ ≤ n) (hj : j ≤ n - ℓ)
    (T : Finset (Fin ℓ)) (hT : T.card = n - ℓ - j) : Fin (n - ℓ) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (decodeNormalFn n ℓ j hℓ hj T hT)
    (fun a b hab ↦ by
      simp only [Fin.lt_def] at hab ⊢; dsimp [decodeNormalFn]
      by_cases ha : a.1 < j <;> by_cases hb : b.1 < j
      · simp only [ha, hb, ↓reduceDIte]; exact hab
      · simp only [ha, hb, ↓reduceDIte]
        have := (T.orderEmbOfFin hT ⟨b.1 - j, by omega⟩).pos; omega
      · simp only [ha, hb, ↓reduceDIte]; omega
      · simp only [ha, hb, ↓reduceDIte]
        have := Fin.lt_def.mp ((T.orderEmbOfFin hT).strictMono
          (Fin.mk_lt_mk.mpr (by omega) :
            (⟨a.1 - j, by omega⟩ : Fin (n - ℓ - j)) < ⟨b.1 - j, by omega⟩))
        omega)

private lemma decodeNormalDelSeq_apply {n ℓ j : ℕ} (hℓ : ℓ ≤ n) (hj : j ≤ n - ℓ)
    (T : Finset (Fin ℓ)) (hT : T.card = n - ℓ - j) (i : Fin (n - ℓ)) :
    (decodeNormalDelSeq n ℓ j hℓ hj T hT i).1 =
      if hi : i.1 < j then i.1
      else j + 1 + (T.orderEmbOfFin hT ⟨i.1 - j, by omega⟩).1 + (i.1 - j) := by
  dsimp [decodeNormalDelSeq, OrderEmbedding.ofStrictMono, decodeNormalFn]; split_ifs <;> rfl

private lemma decodeNormalDelSeq_isNormalPrefix (n ℓ j : ℕ) (hℓ : ℓ ≤ n) (hj : j ≤ n - ℓ)
    (T : Finset (Fin ℓ)) (hT : T.card = n - ℓ - j) :
    IsNormalPrefix j (decodeNormalDelSeq n ℓ j hℓ hj T hT) := by
  refine ⟨hj, fun i hi ↦ ?_, fun hjk ↦ ?_, fun i hi hji ↦ ?_⟩
  · simp [decodeNormalDelSeq_apply, hi]
  · simp [decodeNormalDelSeq_apply]; omega
  · have hni : ¬ i.1 < j := by omega
    have hni1 : ¬ (i.1 + 1) < j := by omega
    have hτ := Fin.lt_def.mp ((T.orderEmbOfFin hT).strictMono
      (Fin.mk_lt_mk.mpr (by omega) :
        (⟨i.1 - j, by omega⟩ : Fin (n - ℓ - j)) < ⟨i.1 + 1 - j, by omega⟩))
    rw [decodeNormalDelSeq_apply, decodeNormalDelSeq_apply]; dsimp only
    simp only [hni, hni1, ↓reduceDIte]; omega

private lemma decodeNormalDelSeq_injective (n ℓ j : ℕ) (hℓ : ℓ ≤ n) (hj : j ≤ n - ℓ) :
    ∀ T₁ : {T : Finset (Fin ℓ) // T.card = n - ℓ - j},
      ∀ T₂ : {T : Finset (Fin ℓ) // T.card = n - ℓ - j},
        decodeNormalDelSeq n ℓ j hℓ hj T₁.1 T₁.2 =
          decodeNormalDelSeq n ℓ j hℓ hj T₂.1 T₂.2 → T₁ = T₂ := by
  rintro ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ heq
  have himg₁ : T₁ = Finset.univ.map (T₁.orderEmbOfFin hT₁).toEmbedding := by ext y; simp
  have himg₂ : T₂ = Finset.univ.map (T₂.orderEmbOfFin hT₂).toEmbedding := by ext y; simp
  have hτ : T₁.orderEmbOfFin hT₁ = T₂.orderEmbOfFin hT₂ := by
    ext r
    have hev := congrArg (fun f : Fin (n - ℓ) ↪o Fin n ↦ (f ⟨j + r.1, by omega⟩).1) heq
    rw [decodeNormalDelSeq_apply, decodeNormalDelSeq_apply] at hev
    have hnot : ¬ ((⟨j + r.1, by omega⟩ : Fin (n - ℓ)).1 < j) := by dsimp; omega
    have hidx : (⟨(⟨j + r.1, by omega⟩ : Fin (n - ℓ)).1 - j, by dsimp; omega⟩ :
        Fin (n - ℓ - j)) = r := Fin.ext (by dsimp; omega)
    simp only [hnot, ↓reduceDIte, hidx] at hev
    omega
  refine Subtype.ext ?_; dsimp only; rw [himg₁, himg₂, hτ]

private lemma exists_decodeNormalDelSeq_of_isNormalPrefix {n ℓ j : ℕ} (hℓ : ℓ ≤ n)
    {σ : Fin (n - ℓ) ↪o Fin n} (hσ : IsNormalPrefix j σ) :
    ∃ T : Finset (Fin ℓ), ∃ hT : T.card = n - ℓ - j,
      decodeNormalDelSeq n ℓ j hℓ hσ.1 T hT = σ := by
  let τ : Fin (n - ℓ - j) ↪o Fin ℓ :=
    OrderEmbedding.ofStrictMono
      (fun r : Fin (n - ℓ - j) ↦
        ⟨(σ ⟨j + r.1, by omega⟩).1 - (j + 1 + r.1), by
          have := normal_add_two_mul_le hσ (i := j + r.1) (r := n - ℓ - 1 - (j + r.1))
            (Nat.le_add_right j r.1) (by omega)
          have := (σ ⟨j + r.1 + (n - ℓ - 1 - (j + r.1)), by omega⟩).isLt
          have := normal_prefix_step_from hσ (by omega : j + r.1 < n - ℓ)
          omega⟩)
      (fun a b hab ↦ by
        simp only [Fin.lt_def] at hab ⊢
        have hstep := normal_add_two_mul_le hσ (i := j + a.1) (r := b.1 - a.1)
          (Nat.le_add_right j a.1) (by omega)
        have hlow := normal_prefix_step_from hσ (by omega : j + a.1 < n - ℓ)
        have hieq : (⟨j + a.1 + (b.1 - a.1), by omega⟩ : Fin (n - ℓ)) = ⟨j + b.1, by omega⟩ := by
          ext; dsimp; omega
        rw [hieq] at hstep; omega)
  let T : Finset (Fin ℓ) := Finset.univ.map τ.toEmbedding
  have hT : T.card = n - ℓ - j := by simp [T]
  refine ⟨T, hT, ?_⟩
  have hτ_eq : T.orderEmbOfFin hT = τ :=
    (Finset.orderEmbOfFin_unique' hT (fun r ↦ by simp [T])).symm
  ext i; rw [decodeNormalDelSeq_apply]; split_ifs with hi
  · exact (hσ.2.1 i hi).symm
  · rw [hτ_eq]
    have hlow := normal_prefix_step_from hσ (by omega : j + (i.1 - j) < n - ℓ)
    have hieq : (⟨j + (i.1 - j), by omega⟩ : Fin (n - ℓ)) = i := by ext; dsimp; omega
    have hval : (τ ⟨i.1 - j, by omega⟩).1 = (σ i).1 - (j + 1 + (i.1 - j)) := by
      dsimp [τ, OrderEmbedding.ofStrictMono]; simp [hieq]
    rw [hval]; simp only [hieq] at hlow; omega

private lemma mem_kSpectrum_altPrefix_iff {u : List Bool} {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    u ∈ (altPrefix n).kSpectrum ℓ ↔
      ∃ σ : Fin (n - ℓ) ↪o Fin n, deleteAt (altPrefix n) (castPrefixDelSeq σ) = u := by
  rw [mem_kSpectrum_iff_exists_delSeq (by simpa [length_altPrefix] using hℓ)]
  let eDom : Fin (n - ℓ) ≃o Fin ((altPrefix n).length - ℓ) :=
    Fin.castOrderIso (by rw [length_altPrefix])
  let eCod : Fin (altPrefix n).length ≃o Fin n := Fin.castOrderIso (length_altPrefix n)
  constructor
  · rintro ⟨σ, rfl⟩
    let σ₀ : Fin (n - ℓ) ↪o Fin n := eDom.toOrderEmbedding.trans (σ.trans eCod.toOrderEmbedding)
    refine ⟨σ₀, ?_⟩
    rw [deleteAt_eq_map_keptIndices, deleteAt_eq_map_keptIndices]; congr 1
    refine eq_of_pairwise_lt (keptIndices_pairwise _) (keptIndices_pairwise _) fun i ↦ ?_
    rw [mem_keptIndices, mem_keptIndices]
    refine ⟨fun hi r hr ↦ hi (eDom.symm r) (Fin.ext ?_),
      fun hi r hr ↦ hi (eDom r) (Fin.ext ?_)⟩ <;>
      simpa [castPrefixDelSeq_apply, σ₀, eDom, eCod] using congrArg Fin.val hr
  · rintro ⟨σ₀, rfl⟩
    let σ : Fin ((altPrefix n).length - ℓ) ↪o Fin (altPrefix n).length :=
      eDom.symm.toOrderEmbedding.trans (castPrefixDelSeq σ₀)
    refine ⟨σ, ?_⟩
    rw [deleteAt_eq_map_keptIndices, deleteAt_eq_map_keptIndices]; congr 1
    refine eq_of_pairwise_lt (keptIndices_pairwise _) (keptIndices_pairwise _) fun i ↦ ?_
    rw [mem_keptIndices, mem_keptIndices]
    refine ⟨fun hi r hr ↦ hi (eDom r) (Fin.ext ?_),
      fun hi r hr ↦ hi (eDom.symm r) (Fin.ext ?_)⟩ <;>
      simpa [σ, castPrefixDelSeq_apply, eDom] using congrArg Fin.val hr

/-- Exact formula for the cardinality of the `ℓ`-spectrum of `altPrefix n`. -/
theorem card_kSpectrum_altPrefix {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    ((altPrefix n).kSpectrum ℓ).card =
      ∑ j ∈ Finset.range (n - ℓ + 1), Nat.choose ℓ (n - ℓ - j) := by
  let branch (j : ℕ) (hj : j ≤ n - ℓ) : Finset (List Bool) :=
    ((Finset.univ : Finset (Fin ℓ)).powersetCard (n - ℓ - j)).attach.image fun T ↦
      deleteAt (altPrefix n)
        (castPrefixDelSeq (decodeNormalDelSeq n ℓ j hℓ hj T.1 (Finset.mem_powersetCard.mp T.2).2))
  have hcov : (altPrefix n).kSpectrum ℓ =
      (Finset.range (n - ℓ + 1)).attach.biUnion fun j ↦
        branch j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)) := by
    ext u; rw [mem_kSpectrum_altPrefix_iff hℓ, Finset.mem_biUnion]
    constructor
    · rintro ⟨σ₀, rfl⟩
      obtain ⟨j, σ', hj, heqv, _⟩ := exists_normal_delSeq σ₀
      obtain ⟨T, hT, hσ'⟩ := exists_decodeNormalDelSeq_of_isNormalPrefix hℓ hj
      refine ⟨⟨j, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj.1)⟩, Finset.mem_attach _ _, ?_⟩
      rw [Finset.mem_image]
      refine ⟨⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩⟩,
        Finset.mem_attach _ _, ?_⟩
      rw [← hσ'] at heqv; exact heqv.symm
    · rintro ⟨⟨j, hj_mem⟩, _, hu⟩
      simp only [branch, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hu
      obtain ⟨T, hT, rfl⟩ := hu
      exact ⟨decodeNormalDelSeq n ℓ j hℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)) T
        (Finset.mem_powersetCard.mp hT).2, rfl⟩
  rw [hcov, Finset.card_biUnion]
  · have hsum : (∑ j ∈ (Finset.range (n - ℓ + 1)).attach,
        (branch j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))).card) =
        ∑ j ∈ (Finset.range (n - ℓ + 1)).attach, Nat.choose ℓ (n - ℓ - j.1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.1 ≤ n - ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
      dsimp [branch]
      rw [Finset.card_image_of_injective]
      · simp [Finset.card_powersetCard]
      · rintro ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ hdel
        have hT₁' := (Finset.mem_powersetCard.mp hT₁).2
        have hT₂' := (Finset.mem_powersetCard.mp hT₂).2
        have hdec : decodeNormalDelSeq n ℓ j.1 hℓ hj T₁ hT₁' =
            decodeNormalDelSeq n ℓ j.1 hℓ hj T₂ hT₂' := by
          by_contra hne
          exact deleteAt_altPrefix_ne_of_normal
            ⟨j.1, decodeNormalDelSeq_isNormalPrefix n ℓ j.1 hℓ hj T₁ hT₁'⟩
            ⟨j.1, decodeNormalDelSeq_isNormalPrefix n ℓ j.1 hℓ hj T₂ hT₂'⟩ hne hdel
        have hTeq : T₁ = T₂ := congrArg Subtype.val
          (decodeNormalDelSeq_injective n ℓ j.1 hℓ hj ⟨T₁, hT₁'⟩ ⟨T₂, hT₂'⟩ hdec)
        exact Subtype.ext hTeq
    rw [hsum]
    exact Finset.sum_attach (Finset.range (n - ℓ + 1)) (fun j ↦ Nat.choose ℓ (n - ℓ - j))
  · rintro ⟨j₁, hj₁⟩ _ ⟨j₂, hj₂⟩ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro u hu₁ hu₂
    simp only [branch, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hu₁ hu₂
    obtain ⟨T₁, hT₁, hu₁⟩ := hu₁; obtain ⟨T₂, hT₂, hu₂⟩ := hu₂
    have hj₁' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have hj₂' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    have hnorm₁ := decodeNormalDelSeq_isNormalPrefix n ℓ j₁ hℓ hj₁' T₁
      (Finset.mem_powersetCard.mp hT₁).2
    have hnorm₂ := decodeNormalDelSeq_isNormalPrefix n ℓ j₂ hℓ hj₂' T₂
      (Finset.mem_powersetCard.mp hT₂).2
    have hσ_ne : decodeNormalDelSeq n ℓ j₁ hℓ hj₁' T₁ _ ≠
        decodeNormalDelSeq n ℓ j₂ hℓ hj₂' T₂ _ := fun heq ↦ hne (Subtype.ext (by
      dsimp; rw [heq] at hnorm₁; exact isNormalPrefix_unique hnorm₁ hnorm₂))
    exact deleteAt_altPrefix_ne_of_normal ⟨j₁, hnorm₁⟩ ⟨j₂, hnorm₂⟩ hσ_ne (hu₁.trans hu₂.symm)

/-- When `2 * ℓ ≤ n`, the `ℓ`-spectrum of `altPrefix n` has full cardinality `2 ^ ℓ`. -/
theorem card_kSpectrum_altPrefix_of_le {n ℓ : ℕ} (hℓ : 2 * ℓ ≤ n) :
    ((altPrefix n).kSpectrum ℓ).card = 2 ^ ℓ := by
  rw [card_kSpectrum_altPrefix (by omega)]
  have hrefl : (∑ j ∈ Finset.range (n - ℓ + 1), Nat.choose ℓ (n - ℓ - j)) =
      ∑ j ∈ Finset.range (n - ℓ + 1), Nat.choose ℓ (n - ℓ + 1 - 1 - j) :=
    Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hrefl, Finset.sum_range_reflect (Nat.choose ℓ) (n - ℓ + 1)]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : ℓ + 1 ≤ n - ℓ + 1))]
  · exact Nat.sum_range_choose ℓ
  · intro r _ hr; rw [Finset.mem_range] at hr; exact Nat.choose_eq_zero_of_lt (by omega)

end AltPrefixSpectrum

section MaxCBalanced

/-- Motivating example from Section 3 (`card_c_balanced.tex:272-275` of `arXiv:1904.09125v2`)
comparing `w₁ = b a^2 b^2 a` and `w₂ = (b a)^3`: both have `3`-spectrum of cardinality `8`, while
`(w₁ ++ [a]).kSpectrum 4` has cardinality `11` (and in particular `≠ 10` and `≠ 12`), whereas
`(w₂ ++ [a]).kSpectrum 4` has cardinality `12`. -/
theorem example_tb_taPow_append_ta :
    let w₁ : List Bool := [tb, ta, ta, tb, tb, ta]
    let w₂ : List Bool := wordPow [tb, ta] 3
    (w₁.kSpectrum 3).card = 8 ∧ (w₂.kSpectrum 3).card = 8 ∧
      ((w₁ ++ [ta]).kSpectrum 4).card = 11 ∧ ((w₁ ++ [ta]).kSpectrum 4).card ≠ 10 ∧
      ((w₂ ++ [ta]).kSpectrum 4).card = 12 := by
  decide

private lemma sum_range_pow_two_add_one (m : ℕ) :
    (∑ r ∈ Finset.range m, 2 ^ r) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Nat.pow_succ]; omega

private lemma exists_split_last_tb {u : List Bool} (hu : 0 < u.count tb) :
    ∃ (v : List Bool) (j : ℕ), u = v ++ [tb] ++ taPow j := by
  induction u using List.reverseRecOn with
  | nil => simp at hu
  | append_singleton xs x ih =>
    cases x
    · have hxs : 0 < xs.count tb := by
        rw [List.count_append, show [false].count tb = 0 by decide] at hu; exact hu
      obtain ⟨v, j, hv⟩ := ih hxs
      have h1 : taPow j ++ [ta] = taPow (j + 1) := by rw [taPow_add j 1]; rfl
      refine ⟨v, j + 1, ?_⟩
      simp only [hv, List.append_assoc, h1]
    · exact ⟨xs, 0, by rw [taPow_zero, List.append_nil]⟩

private lemma taPow_split_eq_inj {v₁ v₂ : List Bool} {j₁ j₂ : ℕ}
    (h : v₁ ++ [tb] ++ taPow j₁ = v₂ ++ [tb] ++ taPow j₂) : v₁ = v₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing v₁ v₂ j₁ j₂
    · exact this h.symm (Ne.symm hne) (by omega)
    have hrev := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_cons, reverse_taPow, List.append_assoc,
      List.singleton_append] at hrev
    have hget := congrArg (fun l : List Bool ↦ l[j₁]?) hrev
    have hlhs : (taPow j₁ ++ tb :: v₁.reverse)[j₁]? = some tb := by
      rw [getElem?_pos _ _ (by simp), List.getElem_append_right (by simp)]; simp
    have hrhs : (taPow j₂ ++ tb :: v₂.reverse)[j₁]? = some ta := by
      rw [getElem?_pos _ _ (by simp; omega), List.getElem_append_left (by simp [hlt])]
      simp [taPow_def]
    rw [hlhs, hrhs] at hget
    exact Bool.noConfusion (Option.some.inj hget)
  subst hj
  have h' : v₁ ++ ([tb] ++ taPow j₁) = v₂ ++ ([tb] ++ taPow j₁) := by
    simpa [List.append_assoc] using h
  exact ⟨List.append_cancel_right h', rfl⟩

private lemma sublist_append_tb_taPow_left {v L R : List Bool} {j : ℕ}
    (hsub : v ++ [tb] ++ taPow j <+ L ++ [tb] ++ R) (hno : ¬ (tb :: taPow j <+ R)) :
    v <+ L := by
  have hsub' : v ++ ([tb] ++ taPow j) <+ L ++ ([tb] ++ R) := by
    simpa [List.append_assoc] using hsub
  rw [List.sublist_append_iff] at hsub'
  obtain ⟨x, y, hxy, hxL, hyR⟩ := hsub'
  by_cases hx : x.length ≤ v.length
  · obtain ⟨z, hz⟩ :=
      List.prefix_of_prefix_length_le ⟨y, hxy.symm⟩ (List.prefix_append v ([tb] ++ taPow j)) hx
    have hy_eq : z ++ ([tb] ++ taPow j) = y :=
      List.append_cancel_left (by rw [← List.append_assoc, hz, hxy])
    rw [← hy_eq] at hyR
    cases z with
    | nil => simp only [List.append_nil] at hz; rwa [← hz]
    | cons c zs =>
      rw [List.cons_append] at hyR
      cases hyR with
      | cons _ hy' => exact absurd ((List.sublist_append_right (c :: zs) _).trans hy') hno
      | cons_cons _ hy' => exact absurd ((List.sublist_append_right zs _).trans hy') hno
  · have hv_pref : v <+: x :=
      List.prefix_of_prefix_length_le (List.prefix_append v ([tb] ++ taPow j)) ⟨y, hxy.symm⟩
        (by omega)
    exact hv_pref.sublist.trans hxL

private lemma not_tb_taPow_sublist_altPow_taPow {m c j : ℕ} (hcj : c + m = j) :
    ¬ (tb :: taPow j <+ altPow m ++ taPow c) := by
  intro hsub
  cases m with
  | zero =>
    have h1 : 1 ≤ (tb :: taPow j).count tb := List.count_pos_iff.mpr List.mem_cons_self
    have h2 := h1.trans (hsub.count_le tb)
    rw [altPow_zero, List.nil_append, count_tb_taPow] at h2
    omega
  | succ m =>
    rw [altPow_succ, List.cons_append, List.cons_append] at hsub
    cases hsub with
    | cons _ hsub' =>
      have hc := ((List.sublist_cons_self tb _).trans hsub').count_le ta
      have h0 : ([tb] ++ altPow m ++ taPow c).count ta = (altPow m ++ taPow c).count ta := by
        rw [List.count_append, List.count_append, show [tb].count ta = 0 by decide, Nat.zero_add,
          ← List.count_append]
      rw [h0, List.count_append, count_ta_taPow, count_ta_altPow, count_ta_taPow] at hc
      omega

private lemma altPow_append_taPow_split_ge {k c j : ℕ} (hc : c ≤ j) (hj : j < k) :
    altPow (k - c) ++ taPow c =
      (altPow (k - j - 1) ++ [ta]) ++ [tb] ++ (altPow (j - c) ++ taPow c) := by
  have hkc : k - c = (k - j - 1) + 1 + (j - c) := by omega
  conv_lhs => rw [hkc, altPow_add, altPow_add, altPow_succ]
  simp [List.append_assoc]

private lemma altPow_append_taPow_split_lt {k c : ℕ} (hc : c < k) :
    altPow (k - c) ++ taPow c = (altPow (k - c - 1) ++ [ta]) ++ [tb] ++ taPow c := by
  have hkc : k - c = (k - c - 1) + 1 := by omega
  conv_lhs => rw [hkc, altPow_add, altPow_succ]
  simp [List.append_assoc]

/-- For `i ≤ k - c`, `altPow (k - c) ++ taPow c` has full `i`-spectrum of cardinality `2 ^ i`. -/
theorem card_kSpectrum_altPow_append_taPow_le {k c i : ℕ} (hi : i ≤ k - c) :
    ((altPow (k - c) ++ taPow c).kSpectrum i).card = 2 ^ i := by
  have hsub : altPow (k - c) <+ altPow (k - c) ++ taPow c := List.sublist_append_left _ _
  have hle := List.card_kSpectrum_le_of_sublist hsub i
  have hpow := List.card_kSpectrum_le_pow (altPow (k - c) ++ taPow c) i
  conv_lhs at hle => rw [← altPrefix_two_mul, card_kSpectrum_altPrefix_of_le (by omega)]
  simp only [Fintype.card_bool] at hpow
  omega

/-- When `c = k` and `i ≤ k`, `taPow k` has `i`-spectrum of cardinality `1`. -/
theorem card_kSpectrum_taPow_eq_one {k i : ℕ} (hi : i ≤ k) :
    ((taPow k).kSpectrum i).card = 1 := by
  rw [taPow_def, List.kSpectrum_replicate ta hi, Finset.card_singleton]

/-- Counterexample showing that the literal extra `1 +` in `1 + 2^{k-c}` in the source paper's
formula for `maxcbalanced` fails at `(k, c, i) = (3, 1, 3)` (`7 ≠ 8`). -/
theorem maxcbalanced_counterexample :
    ((altPow (3 - 1) ++ taPow 1).kSpectrum 3).card ≠
      1 + 2 ^ (3 - 1) +
        ∑ j ∈ Finset.range (3 + 1 - 3),
          ((altPow (3 - 1 - 1) ++ [ta]).kSpectrum (3 - j - 1)).card := by
  decide

/-- Repaired exact formula for the `i`-spectrum cardinality of `altPow (k - c) ++ taPow c` when
`c < k` and `k - c < i ≤ k`. -/
theorem card_kSpectrum_altPow_append_taPow_gt {k c i : ℕ} (hc : c < k) (hi₁ : k - c < i)
    (hi₂ : i ≤ k) :
    ((altPow (k - c) ++ taPow c).kSpectrum i).card =
      2 ^ (k - c) +
        ∑ j ∈ Finset.range (i + c - k),
          ((altPow (k - c - 1) ++ [ta]).kSpectrum (i - j - 1)).card := by
  let w : List Bool := altPow (k - c) ++ taPow c
  let bucket (j : ℕ) : Finset (List Bool) :=
    if c ≤ j then
      ((altPow (k - j - 1) ++ [ta]).kSpectrum (i - j - 1)).image fun v ↦ v ++ [tb] ++ taPow j
    else
      ((altPow (k - c - 1) ++ [ta]).kSpectrum (i - j - 1)).image fun v ↦ v ++ [tb] ++ taPow j
  have hcov : w.kSpectrum i = insert (taPow i) ((Finset.range i).biUnion bucket) := by
    ext u; rw [List.mem_kSpectrum_iff, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro ⟨hu_sub, hu_len⟩
      by_cases htb : u.count tb = 0
      · left; refine List.eq_replicate_iff.mpr ⟨by simp [hu_len], fun x hx ↦ ?_⟩
        rcases eq_ta_or_tb x with rfl | rfl
        · rfl
        · have : 0 < u.count tb := List.count_pos_iff.mpr hx; omega
      · right; obtain ⟨v, j, rfl⟩ := exists_split_last_tb (Nat.pos_of_ne_zero htb)
        have hj_lt : j < i := by
          simp only [List.length_append, List.length_singleton, length_taPow] at hu_len; omega
        have hv_len : v.length = i - j - 1 := by
          simp only [List.length_append, List.length_singleton, length_taPow] at hu_len; omega
        refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
        dsimp [bucket]; split_ifs with hcj <;> rw [Finset.mem_image] <;>
          refine ⟨v, List.mem_kSpectrum_iff.mpr ⟨?_, hv_len⟩, rfl⟩
        · rw [show w = _ from altPow_append_taPow_split_ge hcj (by omega)] at hu_sub
          exact sublist_append_tb_taPow_left hu_sub (not_tb_taPow_sublist_altPow_taPow (by omega))
        · rw [show w = _ from altPow_append_taPow_split_lt hc] at hu_sub
          refine sublist_append_tb_taPow_left hu_sub fun hsub_c ↦ ?_
          have h1 : 1 ≤ (tb :: taPow j).count tb := List.count_pos_iff.mpr List.mem_cons_self
          have h2 := h1.trans (hsub_c.count_le tb)
          rw [count_tb_taPow] at h2; omega
    · rintro (rfl | ⟨j, hj, hu⟩)
      · refine ⟨taPow_sublist_iff.mpr ?_, length_taPow i⟩
        simp only [w, List.count_append, count_ta_altPow, count_ta_taPow]; omega
      · rw [Finset.mem_range] at hj; dsimp [bucket] at hu
        split_ifs at hu with hcj <;> rw [Finset.mem_image] at hu <;>
          obtain ⟨v, hv, rfl⟩ := hu <;> rw [List.mem_kSpectrum_iff] at hv <;>
          refine ⟨?_, by simp [hv.2]; omega⟩
        · rw [show w = _ from altPow_append_taPow_split_ge hcj (by omega)]
          refine (hv.1.append (List.Sublist.refl [tb])).append ?_
          rw [taPow_sublist_iff]
          simp only [List.count_append, count_ta_altPow, count_ta_taPow]; omega
        · rw [show w = _ from altPow_append_taPow_split_lt hc]
          refine (hv.1.append (List.Sublist.refl [tb])).append ?_
          rw [taPow_sublist_iff, count_ta_taPow]; omega
  have hnot_mem : taPow i ∉ (Finset.range i).biUnion bucket := by
    intro hmem; rw [Finset.mem_biUnion] at hmem; obtain ⟨j, _, hu⟩ := hmem
    dsimp [bucket] at hu; split_ifs at hu <;>
    · rw [Finset.mem_image] at hu; obtain ⟨_, _, hv⟩ := hu
      have hcnt := congrArg (List.count tb) hv
      rw [count_tb_taPow, List.count_append, List.count_append,
        show [tb].count tb = 1 by decide] at hcnt
      omega
  have hdisj : (Finset.range i : Set ℕ).PairwiseDisjoint bucket := by
    intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro u hu₁ hu₂
    dsimp [bucket] at hu₁ hu₂; split_ifs at hu₁ <;> split_ifs at hu₂ <;>
    · rw [Finset.mem_image] at hu₁ hu₂
      obtain ⟨_, _, rfl⟩ := hu₁; obtain ⟨_, _, heqv⟩ := hu₂
      exact hne (taPow_split_eq_inj heqv).2.symm
  have hbucket_card : ∀ j ∈ Finset.range i,
      (bucket j).card =
        if j < i + c - k then ((altPow (k - c - 1) ++ [ta]).kSpectrum (i - j - 1)).card
        else 2 ^ (i - j - 1) := by
    intro j hj; rw [Finset.mem_range] at hj
    have hinj : Function.Injective (fun v : List Bool ↦ v ++ [tb] ++ taPow j) :=
      fun _ _ h ↦ (taPow_split_eq_inj h).1
    dsimp [bucket]; split_ifs with hcj hlt
    · omega
    · rw [Finset.card_image_of_injective _ hinj, ← altPrefix_two_mul_add_one,
        card_kSpectrum_altPrefix_of_le (by omega)]
    · rw [Finset.card_image_of_injective _ hinj]
    · rw [Finset.card_image_of_injective _ hinj, ← altPrefix_two_mul_add_one,
        card_kSpectrum_altPrefix_of_le (by omega)]
  rw [hcov, Finset.card_insert_of_notMem hnot_mem, Finset.card_biUnion hdisj]
  have hsplit_range : Finset.range i = Finset.range (i + c - k) ∪ Finset.Ico (i + c - k) i := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj_range : Disjoint (Finset.range (i + c - k)) (Finset.Ico (i + c - k) i) := by
    rw [Finset.disjoint_left]; intro j h₁ h₂
    simp only [Finset.mem_range, Finset.mem_Ico] at h₁ h₂; omega
  have hsum_eq : (∑ j ∈ Finset.range i, (bucket j).card) =
      (∑ j ∈ Finset.range (i + c - k),
        ((altPow (k - c - 1) ++ [ta]).kSpectrum (i - j - 1)).card) +
      (∑ j ∈ Finset.Ico (i + c - k) i, 2 ^ (i - j - 1)) := by
    rw [Finset.sum_congr rfl hbucket_card, hsplit_range, Finset.sum_union hdisj_range]
    congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_range] at hj; simp [hj]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; simp [show ¬ j < i + c - k by omega]
  have hgeom : (∑ j ∈ Finset.Ico (i + c - k) i, 2 ^ (i - j - 1)) + 1 = 2 ^ (k - c) := by
    have hIco : Finset.Ico (i + c - k) i =
        (Finset.range (k - c)).image (fun r ↦ i + c - k + r) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - (i + c - k), by omega, by omega⟩, fun ⟨r, hr, hj⟩ ↦ by omega⟩
    rw [hIco, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    have hshift : (∑ r ∈ Finset.range (k - c), 2 ^ (i - (i + c - k + r) - 1)) =
        ∑ r ∈ Finset.range (k - c), 2 ^ (k - c - 1 - r) :=
      Finset.sum_congr rfl fun r hr ↦ by rw [Finset.mem_range] at hr; congr 1; omega
    rw [hshift, Finset.sum_range_reflect (fun r ↦ 2 ^ r) (k - c)]
    exact sum_range_pow_two_add_one (k - c)
  rw [hsum_eq]; omega

end MaxCBalanced

end Papers.arxiv_1904_09125

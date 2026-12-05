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

public import Papers.arxiv_1904_09125.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Exact $k$-Spectrum Counts for Block-Structured Weakly-$0$-Balanced Words

This module formalizes the exact $k$-spectrum cardinality counts (Lemma 16) and the auxiliary
family $\mathtt{a}^{k-1}\mathtt{b}^i\mathtt{a}\mathtt{b}^{k-i}$ from Section 4
(`strictly.tex:350-448`) of `arXiv:1904.09125v2`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_09125.gensquares_one_product`, `Papers.arxiv_1904_09125.gensquares_one`:
  exact cardinality $k(i+1) - i^2 + 1 = (i+1)(k-i+1)$ for
  $\mathtt{a}^{k-i}\mathtt{b}^k\mathtt{a}^i$.
- `Papers.arxiv_1904_09125.gensquares_helper_alt`, `Papers.arxiv_1904_09125.gensquares_two`:
  exact cardinality $k + i(k + 1 - i)$ for $\mathtt{a}^{k-1}\mathtt{b}^i\mathtt{a}\mathtt{b}^{k-i}$
  and specialization $3k - 2$ at $i = 2$.
- `Papers.arxiv_1904_09125.gensquares_three_counterexample`,
  `Papers.arxiv_1904_09125.gensquares_three_exact`: refutation of the literal third bullet of
  Lemma 16 at $(k, j) = (6, 3)$ ($29 \ne 32$) and sharp repair.
- `Papers.arxiv_1904_09125.gensquares_four_counterexample`,
  `Papers.arxiv_1904_09125.gensquares_four_exact`: refutation of the literal fourth bullet of
  Lemma 16 at $(k, j) = (5, 2)$ ($18 \ne 19$) and sharp repair.

## Source correspondence

Corresponds to `strictly.tex:350-448` of `arXiv:1904.09125v2`:
- `strictly.tex:350-360` (Lemma 16): `gensquares_one`, `gensquares_two`,
  `gensquares_helper_alt`, `gensquares_three_counterexample`, `gensquares_three_exact`,
  `gensquares_four_counterexample`, `gensquares_four_exact`.

## Formalization notes

Two literal formulas in Lemma 16 (`strictly.tex:355-358`) are refuted and repaired sharply
(in addition to a sign typo `k(i+1)-i^2-1` in the source proof at `strictly.tex:370` of the valid
first bullet `k(i+1)-i^2+1` at `strictly.tex:353`):
1. For $\mathtt{a}^{k-2}\mathtt{b}^j\mathtt{a}\mathtt{b}^{k-j}\mathtt{a}$, the source claims
   $k(2j+2) - 6j + 2$, which gives $32$ at $(k, j) = (6, 3)$ whereas the true $6$-spectrum size
   is $29$ (`gensquares_three_counterexample`). The sharp formula is $4k - 4$ when $j = 1$ and
   $2j(k - j) + 2k + j - 4$ when $2 \le j \le k - 1$ (`gensquares_three_exact`).
2. For $\mathtt{a}^{k-2}\mathtt{b}^j\mathtt{a}^2\mathtt{b}^{k-j}$, the source claims
   $k(2j+1) - 4j + 2$, which gives $19$ at $(k, j) = (5, 2)$ whereas the true $5$-spectrum size
   is $18$ (`gensquares_four_counterexample`). The sharp formula is $3k - 2$ when $j = 1$ and
   $2j(k + 1 - j) + k - 3$ when $2 \le j \le k - 1$ (`gensquares_four_exact`).
-/

public section

namespace Papers.arxiv_1904_09125

open scoped List

section BlockHelpers

private lemma beq_ta_ta : (ta == ta) = true := rfl
private lemma beq_ta_tb : (ta == tb) = false := rfl
private lemma beq_tb_ta : (tb == ta) = false := rfl
private lemma beq_tb_tb : (tb == tb) = true := rfl

private lemma taPow_append_singleton (r : ℕ) : taPow r ++ [ta] = taPow (r + 1) := by
  rw [show [ta] = taPow 1 from rfl, ← taPow_add]

private lemma tbPow_replicate_inj {a b : ℕ} (h : tbPow a = tbPow b) : a = b := by
  simpa using congrArg List.length h

private lemma sublist_singleton_iff {u : List Bool} {a : Bool} : u <+ [a] ↔ u = [] ∨ u = [a] :=
  ⟨fun h ↦ by cases h with
    | cons _ h' => exact Or.inl (List.sublist_nil.mp h')
    | cons_cons _ h' => exact Or.inr (congrArg (a :: ·) (List.sublist_nil.mp h')),
   by rintro (rfl | rfl) <;> simp⟩

private lemma getLast?_append_singleton (l : List Bool) (a : Bool) :
    (l ++ [a]).getLast? = some a := by
  induction l with
  | nil => rfl
  | cons _ xs ih => cases xs <;> simp_all

private lemma taPow_append_tb_cons_inj :
    ∀ {r₁ r₂ : ℕ} {l₁ l₂ : List Bool},
      taPow r₁ ++ tb :: l₁ = taPow r₂ ++ tb :: l₂ → r₁ = r₂ ∧ l₁ = l₂
  | 0, 0, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | 0, _ + 1, _, _, h => (tb_ne_ta (List.cons.inj h).1).elim
  | _ + 1, 0, _, _, h => (ta_ne_tb (List.cons.inj h).1).elim
  | _ + 1, _ + 1, _, _, h => by
    obtain ⟨hr, hl⟩ := taPow_append_tb_cons_inj (List.cons.inj h).2
    exact ⟨congrArg Nat.succ hr, hl⟩

private lemma tbPow_append_ta_cons_inj :
    ∀ {s₁ s₂ : ℕ} {l₁ l₂ : List Bool},
      tbPow s₁ ++ ta :: l₁ = tbPow s₂ ++ ta :: l₂ → s₁ = s₂ ∧ l₁ = l₂
  | 0, 0, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | 0, _ + 1, _, _, h => (ta_ne_tb (List.cons.inj h).1).elim
  | _ + 1, 0, _, _, h => (tb_ne_ta (List.cons.inj h).1).elim
  | _ + 1, _ + 1, _, _, h => by
    obtain ⟨hs, hl⟩ := tbPow_append_ta_cons_inj (List.cons.inj h).2
    exact ⟨congrArg Nat.succ hs, hl⟩

private lemma taPow_tbPow_succ_taPow_inj {r₁ r₂ s₁ s₂ t₁ t₂ : ℕ}
    (h : taPow r₁ ++ tbPow (s₁ + 1) ++ taPow t₁ =
      taPow r₂ ++ tbPow (s₂ + 1) ++ taPow t₂) : r₁ = r₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have h' : taPow r₁ ++ tb :: (tbPow s₁ ++ taPow t₁) =
      taPow r₂ ++ tb :: (tbPow s₂ ++ taPow t₂) := by
    simpa [tbPow_succ, List.append_assoc] using h
  obtain ⟨hr, hl⟩ := taPow_append_tb_cons_inj h'
  obtain ⟨hs, ht⟩ := tbPow_append_taPow_inj hl; exact ⟨hr, hs, ht⟩

private lemma taPow_tbPow_succ_ta_tbPow_inj {r₁ r₂ s₁ s₂ t₁ t₂ : ℕ}
    (h : taPow r₁ ++ tbPow (s₁ + 1) ++ [ta] ++ tbPow t₁ =
      taPow r₂ ++ tbPow (s₂ + 1) ++ [ta] ++ tbPow t₂) : r₁ = r₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have h1 : taPow r₁ ++ tb :: (tbPow s₁ ++ ta :: tbPow t₁) =
      taPow r₂ ++ tb :: (tbPow s₂ ++ ta :: tbPow t₂) := by
    simpa [tbPow_succ, List.append_assoc] using h
  obtain ⟨hr, h2⟩ := taPow_append_tb_cons_inj h1
  obtain ⟨hs, h3⟩ := tbPow_append_ta_cons_inj h2; exact ⟨hr, hs, tbPow_replicate_inj h3⟩

private lemma taPow_tbPow_succ_ta_ta_tbPow_inj {r₁ r₂ s₁ s₂ t₁ t₂ : ℕ}
    (h : taPow r₁ ++ tbPow (s₁ + 1) ++ [ta, ta] ++ tbPow t₁ =
      taPow r₂ ++ tbPow (s₂ + 1) ++ [ta, ta] ++ tbPow t₂) : r₁ = r₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have h1 : taPow r₁ ++ tb :: (tbPow s₁ ++ ta :: ta :: tbPow t₁) =
      taPow r₂ ++ tb :: (tbPow s₂ ++ ta :: ta :: tbPow t₂) := by
    simpa [tbPow_succ, List.append_assoc] using h
  obtain ⟨hr, h2⟩ := taPow_append_tb_cons_inj h1
  obtain ⟨hs, h3⟩ := tbPow_append_ta_cons_inj h2
  exact ⟨hr, hs, tbPow_replicate_inj (List.cons.inj h3).2⟩

private lemma taPow_tbPow_succ_ta_tbPow_succ_ta_inj {r₁ r₂ s₁₁ s₂₁ s₁₂ s₂₂ : ℕ}
    (h : taPow r₁ ++ tbPow (s₁₁ + 1) ++ [ta] ++ tbPow (s₁₂ + 1) ++ [ta] =
      taPow r₂ ++ tbPow (s₂₁ + 1) ++ [ta] ++ tbPow (s₂₂ + 1) ++ [ta]) :
    r₁ = r₂ ∧ s₁₁ = s₂₁ ∧ s₁₂ = s₂₂ := by
  have h1 : taPow r₁ ++ tb :: (tbPow s₁₁ ++ ta :: (tbPow (s₁₂ + 1) ++ [ta])) =
      taPow r₂ ++ tb :: (tbPow s₂₁ ++ ta :: (tbPow (s₂₂ + 1) ++ [ta])) := by
    simpa [tbPow_succ, List.append_assoc] using h
  obtain ⟨hr, h2⟩ := taPow_append_tb_cons_inj h1
  obtain ⟨hs1, h3⟩ := tbPow_append_ta_cons_inj h2
  have h3' : tbPow (s₁₂ + 1) ++ ta :: ([] : List Bool) =
      tbPow (s₂₂ + 1) ++ ta :: ([] : List Bool) := by simpa using h3
  obtain ⟨hs2, _⟩ := tbPow_append_ta_cons_inj h3'; exact ⟨hr, hs1, by omega⟩

private lemma dropWhile_ta_taPow (r : ℕ) : (taPow r).dropWhile (· == ta) = [] := by
  induction r with
  | zero => rfl
  | succ _ ih => rw [taPow_succ, List.dropWhile_cons, beq_ta_ta]; exact ih

private lemma dropWhile_ta_taPow_append_tb_cons (r : ℕ) (xs : List Bool) :
    (taPow r ++ tb :: xs).dropWhile (· == ta) = tb :: xs := by
  induction r with
  | zero => rw [taPow_zero, List.nil_append, List.dropWhile_cons, beq_tb_ta]; rfl
  | succ _ ih => rw [taPow_succ, List.cons_append, List.dropWhile_cons, beq_ta_ta]; exact ih

private lemma dropWhile_tb_tbPow_append_ta_cons (s : ℕ) (xs : List Bool) :
    (tbPow s ++ ta :: xs).dropWhile (· == tb) = ta :: xs := by
  induction s with
  | zero => rw [tbPow_zero, List.nil_append, List.dropWhile_cons, beq_ta_tb]; rfl
  | succ _ ih => rw [tbPow_succ, List.cons_append, List.dropWhile_cons, beq_tb_tb]; exact ih

private lemma dropWhile_ta_taPow_tbPow (r s : ℕ) :
    (taPow r ++ tbPow s).dropWhile (· == ta) = tbPow s := by
  cases s with
  | zero => rw [tbPow_zero, List.append_nil]; exact dropWhile_ta_taPow r
  | succ s => rw [tbPow_succ]; exact dropWhile_ta_taPow_append_tb_cons r (tbPow s)

private lemma dropWhile_ta_taPow_tbPow_succ (r s : ℕ) (xs : List Bool) :
    (taPow r ++ tbPow (s + 1) ++ xs).dropWhile (· == ta) = tb :: (tbPow s ++ xs) := by
  rw [tbPow_succ, List.append_assoc, List.cons_append]
  exact dropWhile_ta_taPow_append_tb_cons r (tbPow s ++ xs)

private lemma tbPow_sublist_tbPow_add {a b s : ℕ} (hs : s ≤ a + b) :
    tbPow s <+ tbPow a ++ tbPow b := by
  rw [← tbPow_add, tbPow_def, tbPow_def, List.replicate_sublist_replicate]; exact hs

private lemma sublist_taPow_le {a b : ℕ} (h : a ≤ b) : taPow a <+ taPow b := by
  rw [taPow_def, taPow_def, List.replicate_sublist_replicate]; exact h

private lemma sublist_tbPow_le {a b : ℕ} (h : a ≤ b) : tbPow a <+ tbPow b := by
  rw [tbPow_def, tbPow_def, List.replicate_sublist_replicate]; exact h

private lemma card_prod_erase {a b : ℕ} (x : Fin a × Fin b) :
    ((Finset.univ : Finset (Fin a × Fin b)).erase x).card = a * b - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private lemma card_filter_sum_le_pred_two {a b n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = n) (hn : 2 ≤ n) :
    ((Finset.univ : Finset (Fin a × Fin b)).filter
      fun p ↦ (p.1.1 + 1) + (p.2.1 + 1) ≤ n - 2).card =
      if a = 1 then b - 2 else if b = 1 then a - 2 else a * b - 3 := by
  by_cases ha1 : a = 1
  · subst ha1; simp only [ite_true]
    rw [← Finset.card_range (b - 2)]
    refine Finset.card_bij (fun p _ ↦ p.2.1) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun m hm ↦ ⟨(0, ⟨m, by rw [Finset.mem_range] at hm; omega⟩), ?_, rfl⟩)
    · rw [Finset.mem_filter] at hp; exact Finset.mem_range.mpr (by omega)
    · exact Prod.ext (Subsingleton.elim _ _) (Fin.ext h)
    · rw [Finset.mem_range] at hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (0 + 1) + (m + 1) ≤ n - 2; omega
  · by_cases hb1 : b = 1
    · subst hb1; simp only [ha1, ite_false, ite_true]
      rw [← Finset.card_range (a - 2)]
      refine Finset.card_bij (fun p _ ↦ p.1.1) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        (fun m hm ↦ ⟨(⟨m, by rw [Finset.mem_range] at hm; omega⟩, 0), ?_, rfl⟩)
      · rw [Finset.mem_filter] at hp; exact Finset.mem_range.mpr (by omega)
      · exact Prod.ext (Fin.ext h) (Subsingleton.elim _ _)
      · rw [Finset.mem_range] at hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (m + 1) + (0 + 1) ≤ n - 2; omega
    · simp only [ha1, hb1, ite_false]
      let p₀ : Fin a × Fin b := (⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩)
      let p₁ : Fin a × Fin b := (⟨a - 2, by omega⟩, ⟨b - 1, by omega⟩)
      let p₂ : Fin a × Fin b := (⟨a - 1, by omega⟩, ⟨b - 2, by omega⟩)
      let B : Finset (Fin a × Fin b) := {p₀, p₁, p₂}
      have h01 : p₀ ≠ p₁ := fun h ↦ by
        have := congrArg (fun x : Fin a × Fin b ↦ x.1.1) h; dsimp [p₀, p₁] at this; omega
      have h02 : p₀ ≠ p₂ := fun h ↦ by
        have := congrArg (fun x : Fin a × Fin b ↦ x.2.1) h; dsimp [p₀, p₂] at this; omega
      have h12 : p₁ ≠ p₂ := fun h ↦ by
        have := congrArg (fun x : Fin a × Fin b ↦ x.1.1) h; dsimp [p₁, p₂] at this; omega
      have hB : B.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
      have heq : (Finset.univ : Finset (Fin a × Fin b)).filter
          (fun p ↦ (p.1.1 + 1) + (p.2.1 + 1) ≤ n - 2) = Finset.univ \ B := by
        ext ⟨⟨px, hpx⟩, ⟨py, hpy⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, B,
          Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
        dsimp only [p₀, p₁, p₂]
        refine ⟨fun hle hmem ↦ ?_, fun hno ↦ ?_⟩
        · rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · by_contra hgt
          by_cases h1 : px = a - 1 <;> by_cases h2 : py = b - 1
          · exact hno (Or.inl ⟨h1, h2⟩)
          · exact hno (Or.inr (Or.inr ⟨h1, by omega⟩))
          · exact hno (Or.inr (Or.inl ⟨by omega, h2⟩))
          · omega
      rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hB]

private lemma card_biUnion_of_tag {n : ℕ} (F : Fin n → Finset (List Bool))
    (tag : List Bool → ℕ) (htag : ∀ i : Fin n, ∀ u ∈ F i, tag u = i.1) :
    (Finset.univ.biUnion F).card = ∑ i : Fin n, (F i).card := by
  refine Finset.card_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun u hui huj ↦ ?_
  exact hij (Fin.ext ((htag i u hui).symm.trans (htag j u huj)))

end BlockHelpers

section ExactCounts

/-- Product formula for the $k$-spectrum of $\mathtt{a}^{k-i}\mathtt{b}^k\mathtt{a}^i$ valid for
all $i \le k$. -/
theorem gensquares_one_product {k i : ℕ} (hi : i ≤ k) :
    ((taPow (k - i) ++ tbPow k ++ taPow i).kSpectrum k).card = (i + 1) * (k - i + 1) := by
  set w := taPow (k - i) ++ tbPow k ++ taPow i
  let f : Fin (i + 1) × Fin (k - i + 1) → List Bool :=
    fun p ↦ taPow p.2.1 ++ tbPow (k - p.2.1 - p.1.1) ++ taPow p.1.1
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨t₁, ht1⟩, ⟨r₁, hr1⟩⟩ ⟨⟨t₂, ht2⟩, ⟨r₂, hr2⟩⟩ h
    have hb := congrArg (List.count tb) h
    simp only [f, List.count_append, count_tb_taPow, count_tb_tbPow,
      Nat.add_zero, Nat.zero_add] at hb
    by_cases hs0 : k - r₁ - t₁ = 0
    · have ht : t₁ = t₂ := by omega
      have hr : r₁ = r₂ := by omega
      subst ht hr; rfl
    · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hs0
      dsimp only [f] at h
      rw [hs] at h; rw [hs, eq_comm] at hb; rw [hb] at h
      obtain ⟨hr, _, ht⟩ := taPow_tbPow_succ_taPow_inj h; subst ht hr; rfl
  have himg : w.kSpectrum k = Finset.univ.image f := by
    ext u; rw [List.mem_kSpectrum_iff, Finset.mem_image]; constructor
    · rintro ⟨hsub, hlen⟩
      rw [show w = taPow (k - i) ++ (tbPow k ++ taPow i) by simp [w, List.append_assoc],
        List.sublist_append_iff] at hsub
      obtain ⟨u₁, u₂₃, hu1, hu₁, hu₂₃⟩ := hsub
      rw [List.sublist_append_iff] at hu₂₃; obtain ⟨u₂, u₃, hu2, hu₂, hu₃⟩ := hu₂₃
      obtain ⟨r, hr, rfl⟩ := sublist_taPow_iff.mp hu₁
      obtain ⟨s, hs, rfl⟩ := sublist_tbPow_iff.mp hu₂
      obtain ⟨t, ht, rfl⟩ := sublist_taPow_iff.mp hu₃
      rw [hu1, hu2] at hlen; simp only [List.length_append, length_taPow, length_tbPow] at hlen
      refine ⟨(⟨t, by omega⟩, ⟨r, by omega⟩), Finset.mem_univ _, ?_⟩
      rw [hu1, hu2]; simp [f, show k - r - t = s by omega, List.append_assoc]
    · rintro ⟨⟨⟨t, ht⟩, ⟨r, hr⟩⟩, _, rfl⟩
      exact ⟨((sublist_taPow_le (by omega)).append (sublist_tbPow_le (by omega))).append
        (sublist_taPow_le (by omega)), by simp [f]; omega⟩
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- Exact $k$-spectrum cardinality of $\mathtt{a}^{k-i}\mathtt{b}^k\mathtt{a}^i$ for $i \le k$. -/
theorem gensquares_one {k i : ℕ} (hi : i ≤ k) :
    ((taPow (k - i) ++ tbPow k ++ taPow i).kSpectrum k).card = k * (i + 1) - i ^ 2 + 1 := by
  rw [gensquares_one_product hi]
  have hsq : i ^ 2 ≤ k * (i + 1) := by
    calc i ^ 2 = i * i := Nat.pow_two i
      _ ≤ k * i := Nat.mul_le_mul_right i hi
      _ ≤ k * (i + 1) := Nat.mul_le_mul_left k (Nat.le_succ i)
  zify [hi, hsq]; ring

/-- Exact $k$-spectrum cardinality of $\mathtt{a}^{k-1}\mathtt{b}^i\mathtt{a}\mathtt{b}^{k-i}$
for $1 \le i \le k$. -/
theorem gensquares_helper_alt {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ((taPow (k - 1) ++ tbPow i ++ [ta] ++ tbPow (k - i)).kSpectrum k).card =
      k + i * (k + 1 - i) := by
  set w := taPow (k - 1) ++ tbPow i ++ [ta] ++ tbPow (k - i)
  let A : Finset (List Bool) := (Finset.range k).image fun r ↦ taPow r ++ tbPow (k - r)
  let B : Finset (List Bool) := {taPow k}
  let P : Finset (Fin i × Fin (k - i + 1)) :=
    Finset.univ.erase (⟨i - 1, by omega⟩, ⟨k - i, by omega⟩)
  let mkC : Fin i × Fin (k - i + 1) → List Bool := fun p ↦
    taPow (k - 1 - (p.1.1 + 1) - p.2.1) ++ tbPow (p.1.1 + 1) ++ [ta] ++ tbPow p.2.1
  let C : Finset (List Bool) := P.image mkC
  have hA_inj : Set.InjOn (fun r ↦ taPow r ++ tbPow (k - r)) (Finset.range k) :=
    fun _ _ _ _ h ↦ (taPow_append_tbPow_inj h).1
  have hC_inj : Set.InjOn mkC P := fun _ _ _ _ h ↦ by
    obtain ⟨_, hs, ht⟩ := taPow_tbPow_succ_ta_tbPow_inj h; ext <;> omega
  have hspec : w.kSpectrum k = A ∪ B ∪ C := by
    ext u; rw [List.mem_kSpectrum_iff, Finset.mem_union, Finset.mem_union]; constructor
    · rintro ⟨hsub, hlen⟩
      rw [show w = taPow (k - 1) ++ (tbPow i ++ ([ta] ++ tbPow (k - i))) by
        simp [w, List.append_assoc], List.sublist_append_iff] at hsub
      obtain ⟨u₁, u₂₃₄, hu1, hu₁, hu₂₃₄⟩ := hsub
      rw [List.sublist_append_iff] at hu₂₃₄; obtain ⟨u₂, u₃₄, hu2, hu₂, hu₃₄⟩ := hu₂₃₄
      rw [List.sublist_append_iff] at hu₃₄; obtain ⟨u₃, u₄, hu3, hu₃, hu₄⟩ := hu₃₄
      obtain ⟨r, hr, rfl⟩ := sublist_taPow_iff.mp hu₁
      obtain ⟨s₁, hs₁, rfl⟩ := sublist_tbPow_iff.mp hu₂
      obtain ⟨s₂, hs₂, rfl⟩ := sublist_tbPow_iff.mp hu₄
      obtain rfl | rfl := sublist_singleton_iff.mp hu₃ <;>
        (rw [hu1, hu2, hu3] at hlen ⊢; simp only [List.length_append, List.length_nil,
          List.length_singleton, length_taPow, length_tbPow] at hlen)
      · left; left; refine Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
        rw [List.nil_append, ← tbPow_add, show s₁ + s₂ = k - r by omega]
      · by_cases hs10 : s₁ = 0
        · subst hs10; rw [tbPow_zero, List.nil_append]
          by_cases hs20 : s₂ = 0
          · subst hs20; left; right; rw [Finset.mem_singleton, tbPow_zero, List.append_nil,
              taPow_append_singleton, show r + 1 = k by omega]
          · left; left; refine Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr (by omega), ?_⟩
            rw [← List.append_assoc, taPow_append_singleton, show s₂ = k - (r + 1) by omega]
        · right; let p : Fin i × Fin (k - i + 1) := (⟨s₁ - 1, by omega⟩, ⟨s₂, by omega⟩)
          have hp_mem : p ∈ P := Finset.mem_erase.mpr ⟨fun heq ↦ by
            have h1 := congrArg (fun x : Fin i × Fin (k - i + 1) ↦ x.1.1) heq
            have h2 := congrArg (fun x : Fin i × Fin (k - i + 1) ↦ x.2.1) heq
            dsimp [p] at h1 h2; omega, Finset.mem_univ _⟩
          refine Finset.mem_image.mpr ⟨p, hp_mem, ?_⟩
          have hs1' : s₁ - 1 + 1 = s₁ := by omega
          have hrs : k - 1 - s₁ - s₂ = r := by omega
          dsimp only [mkC, p]; rw [hs1', hrs]; simp only [List.append_assoc]
    · rintro ((hA | hB) | hC)
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hA; rw [Finset.mem_range] at hr
        refine ⟨?_, by simp; omega⟩
        have h2' : tbPow (k - r) <+ tbPow i ++ [ta] ++ tbPow (k - i) := by
          rw [List.append_assoc]
          exact (tbPow_sublist_tbPow_add (by omega)).trans
            ((List.Sublist.refl _).append ((List.Sublist.refl _).cons ta))
        simpa [w, List.append_assoc] using (sublist_taPow_le (by omega)).append h2'
      · rw [Finset.mem_singleton.mp hB]; refine ⟨?_, length_taPow k⟩
        rw [show taPow k = taPow (k - 1) ++ [ta] from by
          rw [taPow_append_singleton]; congr 1; omega]
        simp [w, List.append_assoc]
      · obtain ⟨⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hC
        have hp_ne := (Finset.mem_erase.mp hp).1
        have hp_sum : p1 + 1 + p2 ≤ k - 1 := by
          by_contra hgt
          have h1 : p1 = i - 1 := by omega
          have h2 : p2 = k - i := by omega
          subst h1 h2; exact hp_ne rfl
        refine ⟨(((sublist_taPow_le (by omega)).append (sublist_tbPow_le hp1)).append
          (List.Sublist.refl [ta])).append (sublist_tbPow_le (by omega)), ?_⟩
        simp only [mkC, List.length_append, length_taPow, length_tbPow, List.length_singleton]
        omega
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp huA; rw [Finset.mem_range] at hr
    have hb := congrArg (List.count tb) (Finset.mem_singleton.mp huB)
    simp only [List.count_append, count_tb_taPow, count_tb_tbPow, Nat.zero_add] at hb; omega
  have hAC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun u huAB huC ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp huC
    have hcount_rhs : ((mkC p).dropWhile (· == ta)).count ta = 1 := by
      have hdw : (mkC p).dropWhile (· == ta) = tb :: (tbPow p.1.1 ++ [ta] ++ tbPow p.2.1) := by
        simpa [mkC, List.append_assoc] using dropWhile_ta_taPow_tbPow_succ
          (k - 1 - (p.1.1 + 1) - p.2.1) p.1.1 ([ta] ++ tbPow p.2.1)
      rw [hdw, List.count_cons_of_ne tb_ne_ta, List.count_append, List.count_append,
        count_ta_tbPow, List.count_cons_self, List.count_nil, count_ta_tbPow]
    rcases Finset.mem_union.mp huAB with huA | huB
    · obtain ⟨r, _, heq⟩ := Finset.mem_image.mp huA
      rw [← heq, dropWhile_ta_taPow_tbPow, count_ta_tbPow] at hcount_rhs; omega
    · rw [Finset.mem_singleton.mp huB, dropWhile_ta_taPow] at hcount_rhs; simp at hcount_rhs
  have hpos : 1 ≤ i * (k + 1 - i) := Nat.mul_pos hi1 (by omega)
  rw [hspec, Finset.card_union_of_disjoint hAC, Finset.card_union_of_disjoint hAB,
    Finset.card_image_of_injOn hA_inj, Finset.card_range, Finset.card_singleton,
    Finset.card_image_of_injOn hC_inj, card_prod_erase _, show k - i + 1 = k + 1 - i by omega]
  omega

/-- Exact $k$-spectrum cardinality of $\mathtt{a}^{k-1}\mathtt{b}^2\mathtt{a}\mathtt{b}^{k-2}$
for $2 \le k$: equals $3k - 2$. -/
theorem gensquares_two {k : ℕ} (hk : 2 ≤ k) :
    ((taPow (k - 1) ++ [tb, tb, ta] ++ tbPow (k - 2)).kSpectrum k).card = 3 * k - 2 := by
  have heq : taPow (k - 1) ++ [tb, tb, ta] ++ tbPow (k - 2) =
      taPow (k - 1) ++ tbPow 2 ++ [ta] ++ tbPow (k - 2) := by
    simp [tbPow_def, List.append_assoc]
  rw [heq, gensquares_helper_alt (by decide) hk]; omega

private def classify7 (u : List Bool) : ℕ :=
  let rest := u.dropWhile (· == ta)
  if rest.count ta = 0 then
    if rest.length = 0 then 2 else if rest.length = 1 then 1 else 0
  else if rest.count ta = 1 then
    if u.getLast? = some ta then 3 else 4
  else
    if rest.dropWhile (· == tb) = [ta, ta] then 5 else 6

private lemma classify7_S0 {r s : ℕ} (hs : 2 ≤ s) : classify7 (taPow r ++ tbPow s) = 0 := by
  rw [classify7, dropWhile_ta_taPow_tbPow, count_ta_tbPow, length_tbPow]
  simp [show s ≠ 0 by omega, show s ≠ 1 by omega]

private lemma classify7_S1 (r : ℕ) : classify7 (taPow r ++ [tb]) = 1 := by
  rw [show [tb] = tbPow 1 from rfl, classify7, dropWhile_ta_taPow_tbPow, count_ta_tbPow,
    length_tbPow]; rfl

private lemma classify7_S2 (r : ℕ) : classify7 (taPow r) = 2 := by
  rw [classify7, dropWhile_ta_taPow]; rfl

private lemma classify7_S3 (r s : ℕ) : classify7 (taPow r ++ tbPow (s + 1) ++ [ta]) = 3 := by
  have hd : (taPow r ++ tbPow (s + 1) ++ [ta]).dropWhile (· == ta) =
      tb :: (tbPow s ++ [ta]) := by
    simpa [List.append_assoc] using dropWhile_ta_taPow_tbPow_succ r s [ta]
  have hcnt : (tb :: (tbPow s ++ [ta])).count ta = 1 := by
    simp [List.count_cons_of_ne tb_ne_ta, count_ta_tbPow]
  rw [classify7, hd, hcnt, getLast?_append_singleton]; rfl

private lemma classify7_S4 (r s₁ s₂ : ℕ) :
    classify7 (taPow r ++ tbPow (s₁ + 1) ++ [ta] ++ tbPow (s₂ + 1)) = 4 := by
  have hd : (taPow r ++ tbPow (s₁ + 1) ++ [ta] ++ tbPow (s₂ + 1)).dropWhile (· == ta) =
      tb :: (tbPow s₁ ++ [ta] ++ tbPow (s₂ + 1)) := by
    simpa [List.append_assoc] using dropWhile_ta_taPow_tbPow_succ r s₁ ([ta] ++ tbPow (s₂ + 1))
  have hl : (taPow r ++ tbPow (s₁ + 1) ++ [ta] ++ tbPow (s₂ + 1)).getLast? = some tb := by
    rw [show tbPow (s₂ + 1) = tbPow s₂ ++ [tb] from by rw [tbPow_add]; rfl, ← List.append_assoc]
    exact getLast?_append_singleton _ tb
  have hcnt : (tb :: (tbPow s₁ ++ [ta] ++ tbPow (s₂ + 1))).count ta = 1 := by
    simp [List.count_cons_of_ne tb_ne_ta, count_ta_tbPow]
  dsimp only [classify7]; rw [hd, hcnt, hl]
  simp

private lemma classify7_S5 (r s : ℕ) :
    classify7 (taPow r ++ tbPow (s + 1) ++ [ta, ta]) = 5 := by
  have hd : (taPow r ++ tbPow (s + 1) ++ [ta, ta]).dropWhile (· == ta) =
      tbPow (s + 1) ++ ta :: [ta] := by
    simpa [tbPow_succ, List.append_assoc] using dropWhile_ta_taPow_tbPow_succ r s [ta, ta]
  have hcnt : (tbPow (s + 1) ++ ta :: [ta]).count ta = 2 := by
    simp [count_ta_tbPow, List.count_cons_self]
  dsimp only [classify7]
  rw [hd, hcnt, dropWhile_tb_tbPow_append_ta_cons (s + 1) [ta]]
  rfl

private lemma classify7_S6 (r s₁ s₂ : ℕ) :
    classify7 (taPow r ++ tbPow (s₁ + 1) ++ [ta] ++ tbPow (s₂ + 1) ++ [ta]) = 6 := by
  have hd : (taPow r ++ tbPow (s₁ + 1) ++ [ta] ++ tbPow (s₂ + 1) ++ [ta]).dropWhile (· == ta) =
      tbPow (s₁ + 1) ++ ta :: (tbPow (s₂ + 1) ++ [ta]) := by
    simpa [tbPow_succ, List.append_assoc] using
      dropWhile_ta_taPow_tbPow_succ r s₁ (ta :: (tbPow (s₂ + 1) ++ [ta]))
  have hd2 : (tbPow (s₁ + 1) ++ ta :: (tbPow (s₂ + 1) ++ [ta])).dropWhile (· == tb) =
      ta :: tbPow (s₂ + 1) ++ [ta] := by
    simpa [List.append_assoc] using
      dropWhile_tb_tbPow_append_ta_cons (s₁ + 1) (tbPow (s₂ + 1) ++ [ta])
  have hcnt : (tbPow (s₁ + 1) ++ ta :: (tbPow (s₂ + 1) ++ [ta])).count ta = 2 := by
    simp [count_ta_tbPow, List.count_cons_self]
  dsimp only [classify7]; rw [hd, hcnt, hd2]
  simp

/-- Sharp repaired $k$-spectrum cardinality of
$\mathtt{a}^{k-2}\mathtt{b}^j\mathtt{a}\mathtt{b}^{k-j}\mathtt{a}$ for $2 \le k$ and
$1 \le j \le k - 1$: equals $4k - 4$ for $j = 1$ and $2j(k - j) + 2k + j - 4$ for $j \ge 2$. -/
theorem gensquares_three_exact {k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    ((taPow (k - 2) ++ tbPow j ++ [ta] ++ tbPow (k - j) ++ [ta]).kSpectrum k).card =
      if j = 1 then 4 * k - 4 else 2 * j * (k - j) + 2 * k + j - 4 := by
  set w := taPow (k - 2) ++ tbPow j ++ [ta] ++ tbPow (k - j) ++ [ta]
  let S₀ : Finset (List Bool) := (Finset.range (k - 1)).image fun r ↦ taPow r ++ tbPow (k - r)
  let S₁ : Finset (List Bool) := {taPow (k - 1) ++ [tb]}
  let S₂ : Finset (List Bool) := {taPow k}
  let S₃ : Finset (List Bool) :=
    (Finset.range (k - 1)).image fun r ↦ taPow r ++ tbPow (k - 1 - r) ++ [ta]
  let P₄ : Finset (Fin j × Fin (k - j)) :=
    Finset.univ.erase (⟨j - 1, by omega⟩, ⟨k - j - 1, by omega⟩)
  let mk₄ : Fin j × Fin (k - j) → List Bool := fun p ↦
    taPow (k - 1 - (p.1.1 + 1) - (p.2.1 + 1)) ++ tbPow (p.1.1 + 1) ++ [ta] ++ tbPow (p.2.1 + 1)
  let S₄ : Finset (List Bool) := P₄.image mk₄
  let S₅ : Finset (List Bool) := (Finset.range (min j (k - 2))).image fun s ↦
    taPow (k - 2 - (s + 1)) ++ tbPow (s + 1) ++ [ta, ta]
  let P₆ : Finset (Fin j × Fin (k - j)) :=
    Finset.univ.filter fun p ↦ (p.1.1 + 1) + (p.2.1 + 1) ≤ k - 2
  let mk₆ : Fin j × Fin (k - j) → List Bool := fun p ↦
    taPow (k - 2 - (p.1.1 + 1) - (p.2.1 + 1)) ++ tbPow (p.1.1 + 1) ++ [ta] ++
      tbPow (p.2.1 + 1) ++ [ta]
  let S₆ : Finset (List Bool) := P₆.image mk₆
  let F : Fin 7 → Finset (List Bool)
    | ⟨0, _⟩ => S₀ | ⟨1, _⟩ => S₁ | ⟨2, _⟩ => S₂ | ⟨3, _⟩ => S₃
    | ⟨4, _⟩ => S₄ | ⟨5, _⟩ => S₅ | ⟨6, _⟩ => S₆
  have hS₀_inj : Set.InjOn (fun r ↦ taPow r ++ tbPow (k - r)) (Finset.range (k - 1)) :=
    fun _ _ _ _ h ↦ (taPow_append_tbPow_inj h).1
  have hS₃_inj : Set.InjOn (fun r ↦ taPow r ++ tbPow (k - 1 - r) ++ [ta])
      (Finset.range (k - 1)) := fun r₁ hr₁ r₂ hr₂ h ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 - r₁ ≠ 0)
    obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 - r₂ ≠ 0)
    have h' : taPow r₁ ++ tbPow (m₁ + 1) ++ [ta] ++ tbPow 0 =
        taPow r₂ ++ tbPow (m₂ + 1) ++ [ta] ++ tbPow 0 := by simpa [hm₁, hm₂] using h
    exact (taPow_tbPow_succ_ta_tbPow_inj h').1
  have hS₄_inj : Set.InjOn mk₄ P₄ := fun _ _ _ _ h ↦ by
    obtain ⟨_, h1, h2⟩ := taPow_tbPow_succ_ta_tbPow_inj h; ext <;> omega
  have hS₅_inj : Set.InjOn (fun s ↦ taPow (k - 2 - (s + 1)) ++ tbPow (s + 1) ++ [ta, ta])
      (Finset.range (min j (k - 2))) := fun s₁ _ s₂ _ h ↦ by
    have h' : taPow (k - 2 - (s₁ + 1)) ++ tbPow (s₁ + 1) ++ [ta, ta] ++ tbPow 0 =
        taPow (k - 2 - (s₂ + 1)) ++ tbPow (s₂ + 1) ++ [ta, ta] ++ tbPow 0 := by simpa using h
    have hs := (taPow_tbPow_succ_ta_ta_tbPow_inj h').2.1; omega
  have hS₆_inj : Set.InjOn mk₆ P₆ := fun _ _ _ _ h ↦ by
    obtain ⟨_, h1, h2⟩ := taPow_tbPow_succ_ta_tbPow_succ_ta_inj h; ext <;> omega
  have hspec : w.kSpectrum k = Finset.univ.biUnion F := by
    ext u; rw [List.mem_kSpectrum_iff, Finset.mem_biUnion]; constructor
    · rintro ⟨hsub, hlen⟩
      rw [show w = taPow (k - 2) ++ (tbPow j ++ ([ta] ++ (tbPow (k - j) ++ [ta]))) by
        simp [w, List.append_assoc], List.sublist_append_iff] at hsub
      obtain ⟨u₁, u₂₃₄₅, hu1, hu₁, hu₂₃₄₅⟩ := hsub
      rw [List.sublist_append_iff] at hu₂₃₄₅; obtain ⟨u₂, u₃₄₅, hu2, hu₂, hu₃₄₅⟩ := hu₂₃₄₅
      rw [List.sublist_append_iff] at hu₃₄₅; obtain ⟨u₃, u₄₅, hu3, hu₃, hu₄₅⟩ := hu₃₄₅
      rw [List.sublist_append_iff] at hu₄₅; obtain ⟨u₄, u₅, hu4, hu₄, hu₅⟩ := hu₄₅
      obtain ⟨r, hr, rfl⟩ := sublist_taPow_iff.mp hu₁
      obtain ⟨s₁, hs₁, rfl⟩ := sublist_tbPow_iff.mp hu₂
      obtain ⟨s₂, hs₂, rfl⟩ := sublist_tbPow_iff.mp hu₄
      obtain rfl | rfl := sublist_singleton_iff.mp hu₃ <;>
        obtain rfl | rfl := sublist_singleton_iff.mp hu₅ <;>
        (rw [hu1, hu2, hu3, hu4] at hlen ⊢
         simp only [List.length_append, List.length_nil, List.length_singleton, length_taPow,
           length_tbPow] at hlen)
      · refine ⟨0, Finset.mem_univ _, Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), ?_⟩⟩
        simp only [List.nil_append, List.append_nil, ← tbPow_add, show s₁ + s₂ = k - r by omega]
      · refine ⟨3, Finset.mem_univ _, Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), ?_⟩⟩
        simp only [List.nil_append, ← List.append_assoc, ← tbPow_add,
          show s₁ + s₂ = k - 1 - r by omega]
      · rw [List.append_nil]
        by_cases hs10 : s₁ = 0
        · subst hs10; rw [tbPow_zero, List.nil_append]
          by_cases hs21 : s₂ = 1
          · subst hs21; refine ⟨1, Finset.mem_univ _, Finset.mem_singleton.mpr ?_⟩
            rw [← List.append_assoc, show r = k - 2 by omega, taPow_append_singleton,
              show k - 2 + 1 = k - 1 by omega]; rfl
          · refine ⟨0, Finset.mem_univ _, Finset.mem_image.mpr
                ⟨r + 1, Finset.mem_range.mpr (by omega), ?_⟩⟩
            rw [← List.append_assoc, taPow_append_singleton, show s₂ = k - (r + 1) by omega]
        · by_cases hs20 : s₂ = 0
          · subst hs20; refine ⟨3, Finset.mem_univ _, Finset.mem_image.mpr
                ⟨r, Finset.mem_range.mpr (by omega), ?_⟩⟩
            rw [tbPow_zero, List.append_nil, ← List.append_assoc, show s₁ = k - 1 - r by omega]
          · let p : Fin j × Fin (k - j) := (⟨s₁ - 1, by omega⟩, ⟨s₂ - 1, by omega⟩)
            have hp : p ∈ P₄ := Finset.mem_erase.mpr ⟨fun heq ↦ by
              have h1 := congrArg (fun x : Fin j × Fin (k - j) ↦ x.1.1) heq
              have h2 := congrArg (fun x : Fin j × Fin (k - j) ↦ x.2.1) heq
              dsimp [p] at h1 h2; omega, Finset.mem_univ _⟩
            refine ⟨4, Finset.mem_univ _, Finset.mem_image.mpr ⟨p, hp, ?_⟩⟩
            have hs1' : s₁ - 1 + 1 = s₁ := by omega
            have hs2' : s₂ - 1 + 1 = s₂ := by omega
            have hrs : k - 1 - s₁ - s₂ = r := by omega
            dsimp only [mk₄, p]; rw [hs1', hs2', hrs]; simp only [List.append_assoc]
      · by_cases hs10 : s₁ = 0
        · subst hs10; rw [tbPow_zero, List.nil_append]
          by_cases hs20 : s₂ = 0
          · subst hs20; refine ⟨2, Finset.mem_univ _, Finset.mem_singleton.mpr ?_⟩
            rw [tbPow_zero, List.nil_append, ← List.append_assoc, taPow_append_singleton,
              taPow_append_singleton, show r + 1 + 1 = k by omega]
          · refine ⟨3, Finset.mem_univ _, Finset.mem_image.mpr
                ⟨r + 1, Finset.mem_range.mpr (by omega), ?_⟩⟩
            rw [← List.append_assoc, ← List.append_assoc, taPow_append_singleton,
              show s₂ = k - 1 - (r + 1) by omega]
        · by_cases hs20 : s₂ = 0
          · subst hs20; refine ⟨5, Finset.mem_univ _, Finset.mem_image.mpr
                ⟨s₁ - 1, Finset.mem_range.mpr (by omega), ?_⟩⟩
            have hs1' : s₁ - 1 + 1 = s₁ := by omega
            have hrs : k - 2 - s₁ = r := by omega
            rw [hs1', hrs, tbPow_zero]; simp [List.append_assoc]
          · let p : Fin j × Fin (k - j) := (⟨s₁ - 1, by omega⟩, ⟨s₂ - 1, by omega⟩)
            have hp : p ∈ P₆ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [p]; omega⟩
            refine ⟨6, Finset.mem_univ _, Finset.mem_image.mpr ⟨p, hp, ?_⟩⟩
            have hs1' : s₁ - 1 + 1 = s₁ := by omega
            have hs2' : s₂ - 1 + 1 = s₂ := by omega
            have hrs : k - 2 - s₁ - s₂ = r := by omega
            dsimp only [mk₆, p]; rw [hs1', hs2', hrs]; simp only [List.append_assoc]
    · rintro ⟨i, _, hi⟩; fin_cases i
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi; rw [Finset.mem_range] at hr
        refine ⟨?_, by simp; omega⟩
        have hmid : tbPow j ++ tbPow (k - j) <+ tbPow j ++ ([ta] ++ (tbPow (k - j) ++ [ta])) :=
          (List.Sublist.refl _).append
            (((List.Sublist.refl _).trans (List.sublist_append_left _ [ta])).cons ta)
        simpa [w, List.append_assoc] using (sublist_taPow_le (by omega)).append
          ((tbPow_sublist_tbPow_add (by omega)).trans hmid)
      · rw [Finset.mem_singleton.mp hi]; refine ⟨?_, by simp; omega⟩
        have hta : taPow (k - 1) = taPow (k - 2) ++ [ta] := by
          rw [taPow_append_singleton]; congr 1; omega
        have hb : [tb] <+ tbPow (k - j) := by
          rw [show [tb] = tbPow 1 from rfl]; exact sublist_tbPow_le (by omega)
        have hmid : [ta, tb] <+ tbPow j ++ [ta] ++ tbPow (k - j) ++ [ta] := by
          simpa [List.append_assoc] using
            ((List.nil_sublist (tbPow j)).append (hb.cons_cons ta)).append (List.nil_sublist [ta])
        simpa [w, hta, List.append_assoc] using (List.Sublist.refl (taPow (k - 2))).append hmid
      · rw [Finset.mem_singleton.mp hi]; refine ⟨?_, length_taPow k⟩
        have hta : taPow k = taPow (k - 2) ++ [ta, ta] := by
          rw [show [ta, ta] = taPow 2 from rfl, ← taPow_add]; congr 1; omega
        simp [w, hta, List.append_assoc]
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi; rw [Finset.mem_range] at hr
        refine ⟨?_, by simp; omega⟩
        have h1 : tbPow j ++ tbPow (k - j) <+ tbPow j ++ [ta] ++ tbPow (k - j) := by simp
        have h2 := ((tbPow_sublist_tbPow_add (by omega : k - 1 - r ≤ j + (k - j))).trans h1).append
          (List.Sublist.refl [ta])
        simpa [w, List.append_assoc] using (sublist_taPow_le (by omega : r ≤ k - 2)).append h2
      · obtain ⟨⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hi
        have hp_ne := (Finset.mem_erase.mp hp).1
        have hp_sum : (p1 + 1) + (p2 + 1) ≤ k - 1 := by
          by_contra hgt
          have h1 : p1 = j - 1 := by omega
          have h2 : p2 = k - j - 1 := by omega
          subst h1 h2; exact hp_ne rfl
        refine ⟨((((sublist_taPow_le (by omega)).append (sublist_tbPow_le hp1)).append
          (List.Sublist.refl [ta])).append (sublist_tbPow_le hp2)).trans
          (List.sublist_append_left _ [ta]), by simp [mk₄]; omega⟩
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi; rw [Finset.mem_range] at hs
        refine ⟨?_, by simp; omega⟩
        simpa [w, List.append_assoc] using
          ((sublist_taPow_le (by omega : k - 2 - (s + 1) ≤ k - 2)).append
            (sublist_tbPow_le (by omega : s + 1 ≤ j))).append
            (by simp : [ta, ta] <+ [ta] ++ tbPow (k - j) ++ [ta])
      · obtain ⟨⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hi
        have hp_sum := (Finset.mem_filter.mp hp).2; dsimp only at hp_sum
        refine ⟨((((sublist_taPow_le (by omega)).append (sublist_tbPow_le hp1)).append
          (List.Sublist.refl [ta])).append (sublist_tbPow_le hp2)).append
          (List.Sublist.refl [ta]), by simp [mk₆]; omega⟩
  have htag : ∀ i : Fin 7, ∀ u ∈ F i, classify7 u = i.1 := by
    intro i u hu; fin_cases i
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu; rw [Finset.mem_range] at hr
      exact classify7_S0 (by omega)
    · rw [Finset.mem_singleton.mp hu]; exact classify7_S1 (k - 1)
    · rw [Finset.mem_singleton.mp hu]; exact classify7_S2 k
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu; rw [Finset.mem_range] at hr
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 - r ≠ 0)
      rw [hm]; exact classify7_S3 r m
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu; exact classify7_S4 _ p.1.1 p.2.1
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu; exact classify7_S5 _ s
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu; exact classify7_S6 _ p.1.1 p.2.1
  rw [hspec, card_biUnion_of_tag F classify7 htag]
  simp only [Fin.sum_univ_seven, F]
  rw [Finset.card_image_of_injOn hS₀_inj, Finset.card_range, Finset.card_singleton,
    Finset.card_singleton, Finset.card_image_of_injOn hS₃_inj, Finset.card_range,
    Finset.card_image_of_injOn hS₄_inj, card_prod_erase _, Finset.card_image_of_injOn hS₅_inj,
    Finset.card_range, Finset.card_image_of_injOn hS₆_inj,
    card_filter_sum_le_pred_two hj1 (by omega : 1 ≤ k - j) (by omega) hk]
  split_ifs with hj1_if hjtop_if
  · subst hj1_if; rw [show 1 * (k - 1) = k - 1 from Nat.one_mul _]
    by_cases hk2 : k = 2
    · subst hk2; decide
    · have : min 1 (k - 2) = 1 := by omega
      omega
  · rw [show j = k - 1 by omega, show k - (k - 1) = 1 by omega, Nat.mul_one,
      show min (k - 1) (k - 2) = k - 2 by omega]; omega
  · have hmin : min j (k - 2) = j := by omega
    have hge1 : 1 ≤ j * (k - j) := Nat.mul_pos hj1 (by omega)
    have hge3 : 3 ≤ j * (k - j) := by
      have := Nat.mul_le_mul (by omega : 2 ≤ j) (by omega : 2 ≤ k - j); omega
    have h2mul : 2 * j * (k - j) = j * (k - j) + j * (k - j) := by ring
    rw [hmin, h2mul]; omega

/-- Refutation at $(k, j) = (6, 3)$: the $6$-spectrum of
$\mathtt{a}^4\mathtt{b}^3\mathtt{a}\mathtt{b}^3\mathtt{a}$ has cardinality
$29 \ne 6(2 \cdot 3 + 2) - 6 \cdot 3 + 2 = 32$. -/
theorem gensquares_three_counterexample :
    ((taPow 4 ++ tbPow 3 ++ [ta] ++ tbPow 3 ++ [ta]).kSpectrum 6).card = 29 ∧
      29 ≠ 6 * (2 * 3 + 2) - 6 * 3 + 2 :=
  ⟨gensquares_three_exact (k := 6) (j := 3) (by omega) (by omega) (by omega), by decide⟩

/-- Sharp repaired $k$-spectrum cardinality of
$\mathtt{a}^{k-2}\mathtt{b}^j\mathtt{a}^2\mathtt{b}^{k-j}$ for $2 \le k$ and $1 \le j \le k - 1$:
equals $3k - 2$ for $j = 1$ and $2j(k + 1 - j) + k - 3$ for $j \ge 2$. -/
theorem gensquares_four_exact {k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    ((taPow (k - 2) ++ tbPow j ++ [ta, ta] ++ tbPow (k - j)).kSpectrum k).card =
      if j = 1 then 3 * k - 2 else 2 * j * (k + 1 - j) + k - 3 := by
  set w := taPow (k - 2) ++ tbPow j ++ [ta, ta] ++ tbPow (k - j)
  let T₀ : Finset (List Bool) := (Finset.range (k + 1)).image fun r ↦ taPow r ++ tbPow (k - r)
  let P₁ : Finset (Fin j × Fin (k - j + 1)) :=
    Finset.univ.erase (⟨j - 1, by omega⟩, ⟨k - j, by omega⟩)
  let mk₁ : Fin j × Fin (k - j + 1) → List Bool := fun p ↦
    taPow (k - 1 - (p.1.1 + 1) - p.2.1) ++ tbPow (p.1.1 + 1) ++ [ta] ++ tbPow p.2.1
  let T₁ : Finset (List Bool) := P₁.image mk₁
  let P₂ : Finset (Fin j × Fin (k - j + 1)) :=
    Finset.univ.filter fun p ↦ (p.1.1 + 1) + p.2.1 ≤ k - 2
  let mk₂ : Fin j × Fin (k - j + 1) → List Bool := fun p ↦
    taPow (k - 2 - (p.1.1 + 1) - p.2.1) ++ tbPow (p.1.1 + 1) ++ [ta, ta] ++ tbPow p.2.1
  let T₂ : Finset (List Bool) := P₂.image mk₂
  let F : Fin 3 → Finset (List Bool)
    | ⟨0, _⟩ => T₀ | ⟨1, _⟩ => T₁ | ⟨2, _⟩ => T₂
  have hT₀_inj : Set.InjOn (fun r ↦ taPow r ++ tbPow (k - r)) (Finset.range (k + 1)) :=
    fun _ _ _ _ h ↦ (taPow_append_tbPow_inj h).1
  have hT₁_inj : Set.InjOn mk₁ P₁ := fun _ _ _ _ h ↦ by
    obtain ⟨_, h1, h2⟩ := taPow_tbPow_succ_ta_tbPow_inj h; ext <;> omega
  have hT₂_inj : Set.InjOn mk₂ P₂ := fun _ _ _ _ h ↦ by
    obtain ⟨_, h1, h2⟩ := taPow_tbPow_succ_ta_ta_tbPow_inj h; ext <;> omega
  have hspec : w.kSpectrum k = Finset.univ.biUnion F := by
    ext u; rw [List.mem_kSpectrum_iff, Finset.mem_biUnion]; constructor
    · rintro ⟨hsub, hlen⟩
      rw [show w = taPow (k - 2) ++ (tbPow j ++ ([ta, ta] ++ tbPow (k - j))) by
        simp [w, List.append_assoc], List.sublist_append_iff] at hsub
      obtain ⟨u₁, u₂₃₄, hu1, hu₁, hu₂₃₄⟩ := hsub
      rw [List.sublist_append_iff] at hu₂₃₄; obtain ⟨u₂, u₃₄, hu2, hu₂, hu₃₄⟩ := hu₂₃₄
      rw [List.sublist_append_iff] at hu₃₄; obtain ⟨u₃, u₄, hu3, hu₃, hu₄⟩ := hu₃₄
      obtain ⟨r, hr, rfl⟩ := sublist_taPow_iff.mp hu₁
      obtain ⟨s₁, hs₁, rfl⟩ := sublist_tbPow_iff.mp hu₂
      obtain ⟨c, hc, rfl⟩ := sublist_taPow_iff.mp (by simpa [taPow_def] using hu₃ : u₃ <+ taPow 2)
      obtain ⟨s₂, hs₂, rfl⟩ := sublist_tbPow_iff.mp hu₄
      rw [hu1, hu2, hu3] at hlen ⊢
      simp only [List.length_append, length_taPow, length_tbPow] at hlen
      by_cases hcs : c = 0 ∨ s₁ = 0
      · refine ⟨0, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
        rcases hcs with rfl | rfl
        · refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
          rw [taPow_zero, List.nil_append, ← tbPow_add, show s₁ + s₂ = k - r by omega]
        · refine ⟨r + c, Finset.mem_range.mpr (by omega), ?_⟩
          rw [tbPow_zero, List.nil_append, ← List.append_assoc, ← taPow_add,
            show s₂ = k - (r + c) by omega]
      · have hc12 : c = 1 ∨ c = 2 := by omega
        rcases hc12 with rfl | rfl
        · let p : Fin j × Fin (k - j + 1) := (⟨s₁ - 1, by omega⟩, ⟨s₂, by omega⟩)
          have hp : p ∈ P₁ := Finset.mem_erase.mpr ⟨fun heq ↦ by
            have h1 := congrArg (fun x : Fin j × Fin (k - j + 1) ↦ x.1.1) heq
            have h2 := congrArg (fun x : Fin j × Fin (k - j + 1) ↦ x.2.1) heq
            dsimp [p] at h1 h2; omega, Finset.mem_univ _⟩
          refine ⟨1, Finset.mem_univ _, Finset.mem_image.mpr ⟨p, hp, ?_⟩⟩
          have hs1' : s₁ - 1 + 1 = s₁ := by omega
          have hrs : k - 1 - s₁ - s₂ = r := by omega
          dsimp only [mk₁, p]; rw [hs1', hrs]; simp [taPow_def, List.append_assoc]
        · let p : Fin j × Fin (k - j + 1) := (⟨s₁ - 1, by omega⟩, ⟨s₂, by omega⟩)
          have hp : p ∈ P₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [p]; omega⟩
          refine ⟨2, Finset.mem_univ _, Finset.mem_image.mpr ⟨p, hp, ?_⟩⟩
          have hs1' : s₁ - 1 + 1 = s₁ := by omega
          have hrs : k - 2 - s₁ - s₂ = r := by omega
          dsimp only [mk₂, p]; rw [hs1', hrs]; simp [taPow_def, List.append_assoc]
    · rintro ⟨i, _, hi⟩; fin_cases i
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi; rw [Finset.mem_range] at hr
        refine ⟨?_, by simp; omega⟩
        by_cases htail : k - r ≤ k - j
        · let r₀ := min r (k - 2)
          have hsub : taPow r₀ ++ taPow (r - r₀) ++ tbPow (k - r) <+
              taPow (k - 2) ++ [ta, ta] ++ tbPow (k - j) :=
            ((sublist_taPow_le (Nat.min_le_right _ _)).append
              (by simpa [taPow_def] using sublist_taPow_le (by omega : r - r₀ ≤ 2))).append
              (sublist_tbPow_le htail)
          rw [← taPow_add, show r₀ + (r - r₀) = r by omega] at hsub
          exact hsub.trans (by simp [w, List.append_assoc])
        · exact ((sublist_taPow_le (by omega : r ≤ k - 2)).append
            (tbPow_sublist_tbPow_add (by omega : k - r ≤ j + (k - j)))).trans
            (by simp [w, List.append_assoc])
      · obtain ⟨⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hi
        have hp_ne := (Finset.mem_erase.mp hp).1
        have hp_sum : p1 + 1 + p2 ≤ k - 1 := by
          by_contra hgt
          have h1 : p1 = j - 1 := by omega
          have h2 : p2 = k - j := by omega
          subst h1 h2; exact hp_ne rfl
        refine ⟨(((sublist_taPow_le (by omega)).append (sublist_tbPow_le hp1)).append
          (by decide : [ta] <+ [ta, ta])).append (sublist_tbPow_le (by omega)),
          by simp [mk₁]; omega⟩
      · obtain ⟨⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hi
        have hp_sum := (Finset.mem_filter.mp hp).2; dsimp only at hp_sum
        refine ⟨(((sublist_taPow_le (by omega)).append (sublist_tbPow_le hp1)).append
          (List.Sublist.refl [ta, ta])).append (sublist_tbPow_le (by omega)),
          by simp [mk₂]; omega⟩
  have htag : ∀ i : Fin 3, ∀ u ∈ F i, (u.dropWhile (· == ta)).count ta = i.1 := by
    intro i u hu; fin_cases i
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu; rw [dropWhile_ta_taPow_tbPow, count_ta_tbPow]
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
      have hd : (mk₁ p).dropWhile (· == ta) = tb :: (tbPow p.1.1 ++ [ta] ++ tbPow p.2.1) := by
        simpa [mk₁, List.append_assoc] using dropWhile_ta_taPow_tbPow_succ
          (k - 1 - (p.1.1 + 1) - p.2.1) p.1.1 ([ta] ++ tbPow p.2.1)
      rw [hd, List.count_cons_of_ne tb_ne_ta, List.count_append, List.count_append,
        count_ta_tbPow, List.count_cons_self, List.count_nil, count_ta_tbPow]
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
      have hd : (mk₂ p).dropWhile (· == ta) = tb :: (tbPow p.1.1 ++ [ta, ta] ++ tbPow p.2.1) := by
        simpa [mk₂, List.append_assoc] using dropWhile_ta_taPow_tbPow_succ
          (k - 2 - (p.1.1 + 1) - p.2.1) p.1.1 ([ta, ta] ++ tbPow p.2.1)
      rw [hd, List.count_cons_of_ne tb_ne_ta, List.count_append, List.count_append,
        count_ta_tbPow, List.count_cons_self, List.count_cons_self, List.count_nil,
        count_ta_tbPow]
  have hP₂_card : P₂.card = if j = 1 then k - 2 else j * (k - j + 1) - 3 := by
    have hcongr : P₂ = (Finset.univ : Finset (Fin j × Fin (k - j + 1))).filter
        fun p ↦ (p.1.1 + 1) + (p.2.1 + 1) ≤ (k + 1) - 2 := by
      ext p; simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hcongr, card_filter_sum_le_pred_two hj1 (Nat.succ_pos _) (by omega) (by omega)]
    have hne : k - j + 1 ≠ 1 := by omega
    simp only [hne, ite_false]
    by_cases hj1' : j = 1
    · subst hj1'; simp only [ite_true]; omega
    · simp only [hj1', ite_false]
  rw [hspec, card_biUnion_of_tag F (fun u ↦ (u.dropWhile (· == ta)).count ta) htag]
  simp only [Fin.sum_univ_three, F]
  rw [Finset.card_image_of_injOn hT₀_inj, Finset.card_range,
    Finset.card_image_of_injOn hT₁_inj, card_prod_erase _,
    Finset.card_image_of_injOn hT₂_inj, hP₂_card]
  have hki : k - j + 1 = k + 1 - j := by omega
  by_cases hj1_if : j = 1
  · subst hj1_if; simp only [ite_true]; rw [show 1 * (k - 1 + 1) = k by omega]; omega
  · simp only [hj1_if, ite_false]
    have hge1 : 1 ≤ j * (k + 1 - j) := Nat.mul_pos hj1 (by omega)
    have hge3 : 3 ≤ j * (k + 1 - j) := by
      have := Nat.mul_le_mul (by omega : 2 ≤ j) (by omega : 2 ≤ k + 1 - j); omega
    have h2mul : 2 * j * (k + 1 - j) = j * (k + 1 - j) + j * (k + 1 - j) := by ring
    rw [hki] at *; rw [h2mul]; omega

/-- Refutation at $(k, j) = (5, 2)$: the $5$-spectrum of
$\mathtt{a}^3\mathtt{b}^2\mathtt{a}^2\mathtt{b}^3$ has cardinality
$18 \ne 5(2 \cdot 2 + 1) - 4 \cdot 2 + 2 = 19$. -/
theorem gensquares_four_counterexample :
    ((taPow 3 ++ tbPow 2 ++ [ta, ta] ++ tbPow 3).kSpectrum 5).card = 18 ∧
      18 ≠ 5 * (2 * 2 + 1) - 4 * 2 + 2 :=
  ⟨gensquares_four_exact (k := 5) (j := 2) (by omega) (by omega) (by omega), by decide⟩

end ExactCounts

end Papers.arxiv_1904_09125

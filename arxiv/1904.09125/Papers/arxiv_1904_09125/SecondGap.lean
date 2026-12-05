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

public import Papers.arxiv_1904_09125.FirstGapAndExactCounts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The Second Spectrum Gap and Square Cardinalities for Weakly-$0$-Balanced Words

This module formalizes the lower bounds (Lemma 17), the unified induction characterization for
non-exceptional weakly-$0$-balanced words of length $2k$ ($\Sigma_{\mathrm{wzb}}^{2k}$,
represented by `isStrictlyBalanced`), the second spectrum gap $\{2k + 1, \dots, 3k - 4\}$ for
$k \ge 5$ (Theorem 18), and the realizability of all square cardinalities $n^2 \ge 4$
(Corollary 19) from Section 4 (`strictly.tex:468-683`) of `arXiv:1904.09125v2`. All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_09125.lemhelp3_one`, `Papers.arxiv_1904_09125.lemhelp3_two`,
  `Papers.arxiv_1904_09125.lemhelp3_two_ge_three_mul_sub_four`,
  `Papers.arxiv_1904_09125.altBlocksWord`, `Papers.arxiv_1904_09125.lemhelp3_three`:
  $3k - 3$ and $3k - 4$ lower bounds for multi-block weakly-$0$-balanced words.
- `Papers.arxiv_1904_09125.card_kSpectrum_ge_three_mul_sub_three_of_not_exceptional`:
  unified inductive lower bound $|\mathrm{ScatFact}_k(w)| \ge 3k - 3$ for all $k \ge 4$ and
  weakly-$0$-balanced $w$ of length $2k$ outside the eight extremal words.
- `Papers.arxiv_1904_09125.second_gap`,
  `Papers.arxiv_1904_09125.card_kSpectrum_not_between_two_mul_and_three_mul_sub_four`:
  the second spectrum gap between $2k + 1$ and $3k - 4$ for $k \ge 5$.
- `Papers.arxiv_1904_09125.card_kSpectrum_half_taPow_tbPow_taPow`,
  `Papers.arxiv_1904_09125.exists_strictlyBalanced_kSpectrum_card_sq`:
  every square $n^2 \ge 4$ occurs as a $k$-spectrum cardinality.

## Source correspondence

Corresponds to `strictly.tex:468-683` of `arXiv:1904.09125v2`:
- `strictly.tex:468-479` (Lemma 17): `lemhelp3_one`, `lemhelp3_two`,
  `lemhelp3_two_ge_three_mul_sub_four`, `lemhelp3_three`
- `strictly.tex:628-633` (Theorem 18): `second_gap`,
  `card_kSpectrum_not_between_two_mul_and_three_mul_sub_four`
- `strictly.tex:667-673` (Corollary 19): `card_kSpectrum_half_taPow_tbPow_taPow`,
  `exists_strictlyBalanced_kSpectrum_card_sq`.

## Formalization notes

The source proofs of Lemma 17, Theorem 18, and Corollary 19 contain secondary proof typos
(misstated polynomial formulas inherited from Lemma 16, `k - 3` written for `k - 2` at
`strictly.tex:539`, omission of $\mathtt{b}^k\mathtt{a}^k$ among excluded words at
`strictly.tex:637-647`, `(i+1)k - 4i + 6` at `strictly.tex:653`, and `- 1` instead of `+ 1` at
`strictly.tex:680-681`). The theorem statements themselves are valid and proved directly here.
(See `## Formalization Notes` in `README.md`.)
-/

public section

namespace Papers.arxiv_1904_09125

open scoped List

section SecondGapHelpers

private lemma beq_ta_ta : (ta == ta) = true := rfl
private lemma beq_ta_tb : (ta == tb) = false := rfl
private lemma beq_tb_ta : (tb == ta) = false := rfl
private lemma beq_tb_tb : (tb == tb) = true := rfl

private lemma flipWord_singleton_ta : flipWord [ta] = [tb] := rfl
private lemma flipWord_singleton_tb : flipWord [tb] = [ta] := rfl
private lemma flipWord_pair_tb_ta : flipWord [tb, ta] = [ta, tb] := rfl

private lemma taPow_append_singleton (r : ℕ) : taPow r ++ [ta] = taPow (r + 1) := by
  rw [show [ta] = taPow 1 from rfl, ← taPow_add]

private lemma tbPow_append_singleton (s : ℕ) : tbPow s ++ [tb] = tbPow (s + 1) := by
  rw [show [tb] = tbPow 1 from rfl, ← tbPow_add]

private lemma tbPow_replicate_inj {a b : ℕ} (h : tbPow a = tbPow b) : a = b := by
  simpa using congrArg List.length h

private lemma sublist_taPow_le {a b : ℕ} (h : a ≤ b) : taPow a <+ taPow b := by
  rw [taPow_def, taPow_def, List.replicate_sublist_replicate]; exact h

private lemma sublist_tbPow_le {a b : ℕ} (h : a ≤ b) : tbPow a <+ tbPow b := by
  rw [tbPow_def, tbPow_def, List.replicate_sublist_replicate]; exact h

private lemma tbPow_sublist_tbPow_add {a b s : ℕ} (hs : s ≤ a + b) :
    tbPow s <+ tbPow a ++ tbPow b := by
  rw [← tbPow_add]; exact sublist_tbPow_le hs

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

private lemma taPow_tbPow_succ_ta_tbPow_inj {r₁ r₂ s₁ s₂ t₁ t₂ : ℕ}
    (h : taPow r₁ ++ tbPow (s₁ + 1) ++ [ta] ++ tbPow t₁ =
      taPow r₂ ++ tbPow (s₂ + 1) ++ [ta] ++ tbPow t₂) : r₁ = r₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have h1 : taPow r₁ ++ tb :: (tbPow s₁ ++ ta :: tbPow t₁) =
      taPow r₂ ++ tb :: (tbPow s₂ ++ ta :: tbPow t₂) := by
    simpa [tbPow_succ, List.append_assoc] using h
  obtain ⟨hr, h2⟩ := taPow_append_tb_cons_inj h1
  obtain ⟨hs, h3⟩ := tbPow_append_ta_cons_inj h2
  exact ⟨hr, hs, tbPow_replicate_inj h3⟩

private lemma taPow_tbPow_succ_ta_ta_tbPow_inj {r₁ r₂ s₁ s₂ t₁ t₂ : ℕ}
    (h : taPow r₁ ++ tbPow (s₁ + 1) ++ [ta, ta] ++ tbPow t₁ =
      taPow r₂ ++ tbPow (s₂ + 1) ++ [ta, ta] ++ tbPow t₂) : r₁ = r₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have h1 : taPow r₁ ++ tb :: (tbPow s₁ ++ ta :: ta :: tbPow t₁) =
      taPow r₂ ++ tb :: (tbPow s₂ ++ ta :: ta :: tbPow t₂) := by
    simpa [tbPow_succ, List.append_assoc] using h
  obtain ⟨hr, h2⟩ := taPow_append_tb_cons_inj h1
  obtain ⟨hs, h3⟩ := tbPow_append_ta_cons_inj h2
  exact ⟨hr, hs, tbPow_replicate_inj (List.cons.inj h3).2⟩

private lemma dropWhile_ta_taPow (r : ℕ) : (taPow r).dropWhile (· == ta) = [] := by
  induction r with
  | zero => rfl
  | succ _ ih => rw [taPow_succ, List.dropWhile_cons, beq_ta_ta]; exact ih

private lemma dropWhile_ta_taPow_append_tb_cons (r : ℕ) (xs : List Bool) :
    (taPow r ++ tb :: xs).dropWhile (· == ta) = tb :: xs := by
  induction r with
  | zero => rw [taPow_zero, List.nil_append, List.dropWhile_cons, beq_tb_ta]; rfl
  | succ _ ih => rw [taPow_succ, List.cons_append, List.dropWhile_cons, beq_ta_ta]; exact ih

private lemma dropWhile_ta_taPow_tbPow (r s : ℕ) :
    (taPow r ++ tbPow s).dropWhile (· == ta) = tbPow s := by
  cases s with
  | zero => rw [tbPow_zero, List.append_nil]; exact dropWhile_ta_taPow r
  | succ s => rw [tbPow_succ]; exact dropWhile_ta_taPow_append_tb_cons r (tbPow s)

private lemma dropWhile_ta_taPow_tbPow_succ (r s : ℕ) (xs : List Bool) :
    (taPow r ++ tbPow (s + 1) ++ xs).dropWhile (· == ta) = tb :: (tbPow s ++ xs) := by
  rw [tbPow_succ, List.append_assoc, List.cons_append]
  exact dropWhile_ta_taPow_append_tb_cons r (tbPow s ++ xs)

private lemma card_prod_erase {a b : ℕ} (x : Fin a × Fin b) :
    ((Finset.univ : Finset (Fin a × Fin b)).erase x).card = a * b - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private lemma card_biUnion_of_tag {n : ℕ} (F : Fin n → Finset (List Bool))
    (tag : List Bool → ℕ) (htag : ∀ i : Fin n, ∀ u ∈ F i, tag u = i.1) :
    (Finset.univ.biUnion F).card = ∑ i : Fin n, (F i).card := by
  refine Finset.card_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun u hui huj ↦ ?_
  exact hij (Fin.ext ((htag i u hui).symm.trans (htag j u huj)))

private lemma image_range_subset_kSpectrum {m k : ℕ} {w : List Bool} {f : ℕ → List Bool}
    (h : ∀ r < m, f r <+ w ∧ (f r).length = k) :
    (Finset.range m).image f ⊆ w.kSpectrum k := fun _ hu ↦ by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
  exact List.mem_kSpectrum_iff.mpr (h r (Finset.mem_range.mp hr))

private lemma card_kSpectrum_ge_sum_of_tag {n k : ℕ} {w : List Bool}
    (F : Fin n → Finset (List Bool)) (tag : List Bool → ℕ)
    (hsub : ∀ idx : Fin n, F idx ⊆ w.kSpectrum k)
    (htag : ∀ idx : Fin n, ∀ u ∈ F idx, tag u = idx.1) :
    ∑ idx : Fin n, (F idx).card ≤ (w.kSpectrum k).card := by
  have hle : (Finset.univ.biUnion F).card ≤ (w.kSpectrum k).card :=
    Finset.card_le_card (Finset.biUnion_subset.mpr fun idx _ ↦ hsub idx)
  rwa [card_biUnion_of_tag F tag htag] at hle

private lemma equivUpToRevFlip_twoBlock_iff {k : ℕ} {w : List Bool} :
    EquivUpToRevFlip (taPow k ++ tbPow k) w ↔
      w = taPow k ++ tbPow k ∨ w = tbPow k ++ taPow k := by
  simp only [equivUpToRevFlip_def, List.reverse_append, reverse_taPow, reverse_tbPow,
    flipWord_append, flipWord_taPow, flipWord_tbPow]
  tauto

private lemma equivUpToRevFlip_e3_iff {k : ℕ} {w : List Bool} :
    EquivUpToRevFlip (taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1)) w ↔
      w = taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1) ∨
        w = tbPow (k - 1) ++ [ta, tb] ++ taPow (k - 1) := by
  simp only [equivUpToRevFlip_def, List.reverse_append, reverse_taPow, reverse_tbPow,
    flipWord_append, flipWord_taPow, flipWord_tbPow, flipWord_pair_tb_ta,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.append_assoc]
  tauto

private lemma equivUpToRevFlip_e4_iff {k : ℕ} {w : List Bool} :
    EquivUpToRevFlip (taPow (k - 1) ++ tbPow k ++ [ta]) w ↔
      w = taPow (k - 1) ++ tbPow k ++ [ta] ∨
        w = [ta] ++ tbPow k ++ taPow (k - 1) ∨
        w = tbPow (k - 1) ++ taPow k ++ [tb] ∨
        w = [tb] ++ taPow k ++ tbPow (k - 1) := by
  simp only [equivUpToRevFlip_def, List.reverse_append, reverse_taPow, reverse_tbPow,
    flipWord_append, flipWord_taPow, flipWord_tbPow, flipWord_singleton_ta,
    List.reverse_singleton, List.append_assoc]

private lemma exists_sublist_counts :
    ∀ (w : List Bool) (a b : ℕ), a ≤ w.count ta → b ≤ w.count tb →
      ∃ u : List Bool, u <+ w ∧ u.count ta = a ∧ u.count tb = b
  | [], a, b, ha, hb => by
    simp only [List.count_nil] at ha hb
    rw [show a = 0 by omega, show b = 0 by omega]
    exact ⟨[], List.Sublist.refl [], rfl, rfl⟩
  | false :: xs, a, b, ha, hb => by
    have ha' : a ≤ xs.count ta + 1 := by
      rwa [show (false :: xs).count ta = xs.count ta + 1 from List.count_cons_self] at ha
    have hb' : b ≤ xs.count tb := by
      rwa [show (false :: xs).count tb = xs.count tb from List.count_cons_of_ne ta_ne_tb] at hb
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨u, hu, hua, hub⟩ := exists_sublist_counts xs 0 b (Nat.zero_le _) hb'
      exact ⟨u, hu.cons false, hua, hub⟩
    · obtain ⟨u, hu, hua, hub⟩ := exists_sublist_counts xs (a - 1) b (by omega) hb'
      exact ⟨ta :: u, hu.cons_cons false, by rw [List.count_cons_self, hua]; omega,
        by rwa [List.count_cons_of_ne ta_ne_tb]⟩
  | true :: xs, a, b, ha, hb => by
    have ha' : a ≤ xs.count ta := by
      rwa [show (true :: xs).count ta = xs.count ta from List.count_cons_of_ne tb_ne_ta] at ha
    have hb' : b ≤ xs.count tb + 1 := by
      rwa [show (true :: xs).count tb = xs.count tb + 1 from List.count_cons_self] at hb
    by_cases hb0 : b = 0
    · subst hb0
      obtain ⟨u, hu, hua, hub⟩ := exists_sublist_counts xs a 0 ha' (Nat.zero_le _)
      exact ⟨u, hu.cons true, hua, hub⟩
    · obtain ⟨u, hu, hua, hub⟩ := exists_sublist_counts xs a (b - 1) ha' (by omega)
      exact ⟨tb :: u, hu.cons_cons true, by rwa [List.count_cons_of_ne tb_ne_ta],
        by rw [List.count_cons_self, hub]; omega⟩

private lemma split_leading_ta :
    ∀ (w : List Bool), w.head? = some ta → 1 ≤ w.count tb →
      ∃ ℓ : ℕ, ∃ x : List Bool, 1 ≤ ℓ ∧ ℓ ≤ w.count ta ∧ w = taPow ℓ ++ [tb] ++ x
  | [], h, _ => by simp at h
  | x :: xs, hx, htb => by
    have hxa : x = ta := by simpa using hx
    subst hxa
    have htb' : 1 ≤ xs.count tb := by
      rwa [show (ta :: xs).count tb = xs.count tb from List.count_cons_of_ne ta_ne_tb] at htb
    cases xs with
    | nil => simp at htb'
    | cons y ys =>
      rcases eq_ta_or_tb y with rfl | rfl
      · obtain ⟨ℓ, x', hℓ1, hℓc, hsplit⟩ := split_leading_ta (ta :: ys) rfl htb'
        refine ⟨ℓ + 1, x', by omega, by simp only [List.count_cons_self] at hℓc ⊢; omega, ?_⟩
        rw [taPow_succ, List.cons_append, List.cons_append, ← hsplit]
      · refine ⟨1, ys, le_rfl, ?_, by simp [taPow_def]⟩
        simp only [List.count_cons, beq_self_eq_true, tb_ne_ta, beq_iff_eq, ite_true, ite_false]
        omega

private lemma split_single_ta :
    ∀ (w : List Bool), w.count ta = 1 →
      ∃ p q : ℕ, p + q = w.count tb ∧ w = tbPow p ++ [ta] ++ tbPow q
  | [], h => by simp at h
  | x :: xs, h => by
    rcases eq_ta_or_tb x with rfl | rfl
    · have hxs : xs.count ta = 0 := by simp only [List.count_cons_self] at h; omega
      have hxs_eq : xs = tbPow xs.length := List.eq_replicate_iff.mpr ⟨rfl, fun a ha ↦ by
        rcases eq_ta_or_tb a with rfl | rfl
        · exact False.elim (by have := List.count_pos_iff.mpr ha; omega)
        · rfl⟩
      refine ⟨0, xs.length, ?_, ?_⟩
      · conv_rhs => rw [List.count_cons_of_ne ta_ne_tb, hxs_eq, count_tb_tbPow]
        omega
      · rw [tbPow_zero, List.nil_append, List.singleton_append, ← hxs_eq]
    · have hxs : xs.count ta = 1 := by
        rwa [show (tb :: xs).count ta = xs.count ta from List.count_cons_of_ne tb_ne_ta] at h
      obtain ⟨p, q, hpq, hsplit⟩ := split_single_ta xs hxs
      refine ⟨p + 1, q, by simp only [List.count_cons_self]; omega, ?_⟩
      rw [tbPow_succ, List.cons_append, List.cons_append, ← hsplit]

private lemma split_first_ta_in_word :
    ∀ (x : List Bool), 1 ≤ x.count ta → ∃ d : ℕ, ∃ z : List Bool, x = tbPow d ++ [ta] ++ z
  | [], h => by simp at h
  | a :: xs, h => by
    rcases eq_ta_or_tb a with rfl | rfl
    · exact ⟨0, xs, rfl⟩
    · have h' : 1 ≤ xs.count ta := by simpa [List.count_cons_of_ne tb_ne_ta] using h
      obtain ⟨d, z, hx⟩ := split_first_ta_in_word xs h'
      exact ⟨d + 1, z, by rw [tbPow_succ, List.cons_append, List.cons_append, ← hx]⟩

private lemma taPow_prefix_cancel {a b : ℕ} {rest ys : List Bool} (hab : a ≤ b)
    (h : taPow a ++ rest = taPow b ++ ys) : rest = taPow (b - a) ++ ys := by
  have hb : taPow b = taPow a ++ taPow (b - a) := by
    rw [← taPow_add, Nat.add_sub_cancel' hab]
  rw [hb, List.append_assoc] at h
  exact List.append_cancel_left h

private lemma taPow_append_eq_tb_cons_eq_zero {a : ℕ} {rest ys : List Bool}
    (h : taPow a ++ rest = tb :: ys) : a = 0 ∧ rest = tb :: ys := by
  cases a with
  | zero => simpa using h
  | succ a' =>
    rw [taPow_succ, List.cons_append] at h
    exact (ta_ne_tb (List.cons.inj h).1).elim

end SecondGapHelpers

section LemHelp3

private def classify5 (u : List Bool) : ℕ :=
  let rest := u.dropWhile (· == ta)
  if rest.count ta = 0 then 0
  else if rest.count ta = 1 then
    if u.getLast? = some ta then 1 else 2
  else
    if u.getLast? = some ta then 3 else 4

private lemma classify5_S0 (r s : ℕ) : classify5 (taPow r ++ tbPow s) = 0 := by
  rw [classify5, dropWhile_ta_taPow_tbPow, count_ta_tbPow]; rfl

private lemma classify5_S1 (r s : ℕ) : classify5 (taPow r ++ tbPow (s + 1) ++ [ta]) = 1 := by
  have hd : (taPow r ++ tbPow (s + 1) ++ [ta]).dropWhile (· == ta) =
      tb :: (tbPow s ++ [ta]) := by
    simpa [List.append_assoc] using dropWhile_ta_taPow_tbPow_succ r s [ta]
  have hc : (tb :: (tbPow s ++ [ta])).count ta = 1 := by
    simp [List.count_cons_of_ne tb_ne_ta, count_ta_tbPow]
  rw [classify5, hd, hc, getLast?_append_singleton]; rfl

private lemma classify5_S2 (r s₁ s₂ : ℕ) :
    classify5 (taPow r ++ tbPow (s₁ + 1) ++ [ta] ++ tbPow (s₂ + 1)) = 2 := by
  have hd : (taPow r ++ tbPow (s₁ + 1) ++ [ta] ++ tbPow (s₂ + 1)).dropWhile (· == ta) =
      tb :: (tbPow s₁ ++ [ta] ++ tbPow (s₂ + 1)) := by
    simpa [List.append_assoc] using dropWhile_ta_taPow_tbPow_succ r s₁ ([ta] ++ tbPow (s₂ + 1))
  have hl : (taPow r ++ tbPow (s₁ + 1) ++ [ta] ++ tbPow (s₂ + 1)).getLast? = some tb := by
    rw [← tbPow_append_singleton s₂, ← List.append_assoc]
    exact getLast?_append_singleton _ tb
  have hc : (tb :: (tbPow s₁ ++ [ta] ++ tbPow (s₂ + 1))).count ta = 1 := by
    simp [List.count_cons_of_ne tb_ne_ta, count_ta_tbPow]
  dsimp only [classify5]; rw [hd, hc, hl]; simp

private lemma classify5_S3 (r s : ℕ) :
    classify5 (taPow r ++ tbPow (s + 1) ++ [ta, ta]) = 3 := by
  have hd : (taPow r ++ tbPow (s + 1) ++ [ta, ta]).dropWhile (· == ta) =
      tb :: (tbPow s ++ [ta, ta]) := by
    simpa [List.append_assoc] using dropWhile_ta_taPow_tbPow_succ r s [ta, ta]
  have hl : (taPow r ++ tbPow (s + 1) ++ [ta, ta]).getLast? = some ta := by
    rw [show ([ta, ta] : List Bool) = [ta] ++ [ta] from rfl, ← List.append_assoc]
    exact getLast?_append_singleton _ ta
  have hc : (tb :: (tbPow s ++ [ta, ta])).count ta = 2 := by
    simp [List.count_cons_of_ne tb_ne_ta, count_ta_tbPow, List.count_cons_self]
  dsimp only [classify5]; rw [hd, hc, hl]; simp

private lemma classify5_S4 (r s : ℕ) :
    classify5 (taPow r ++ [tb, ta, ta] ++ tbPow (s + 1)) = 4 := by
  have hd : (taPow r ++ [tb, ta, ta] ++ tbPow (s + 1)).dropWhile (· == ta) =
      tb :: (ta :: ta :: tbPow (s + 1)) := by
    simpa [List.append_assoc] using
      dropWhile_ta_taPow_append_tb_cons r (ta :: ta :: tbPow (s + 1))
  have hl : (taPow r ++ [tb, ta, ta] ++ tbPow (s + 1)).getLast? = some tb := by
    rw [← tbPow_append_singleton s, ← List.append_assoc]
    exact getLast?_append_singleton _ tb
  have hc : (tb :: (ta :: ta :: tbPow (s + 1))).count ta = 2 := by
    simp [List.count_cons_of_ne tb_ne_ta, List.count_cons_self, count_ta_tbPow]
  dsimp only [classify5]; rw [hd, hc, hl]; simp

/-- First item of the helper lower-bound lemma: for $1 \le i, j \le k - 2$ with $i + j \le k - 1$,
the $k$-spectrum of $\mathtt{a}^{k-2}\mathtt{b}^i\mathtt{a}\mathtt{b}^j\mathtt{a}
\mathtt{b}^{k-i-j}$ has cardinality at least $3k - 3$. -/
theorem lemhelp3_one {k i j : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k - 2) (hj1 : 1 ≤ j) (hjk : j ≤ k - 2) (hij : i + j ≤ k - 1) :
    3 * k - 3 ≤
      ((taPow (k - 2) ++ tbPow i ++ [ta] ++ tbPow j ++ [ta] ++ tbPow (k - i - j)).kSpectrum
        k).card := by
  have hk3 : 3 ≤ k := by omega
  by_cases hk4 : k = 3
  · subst hk4
    have hi_eq : i = 1 := by omega
    have hj_eq : j = 1 := by omega
    subst hi_eq hj_eq
    decide
  · have hk : 4 ≤ k := by omega
    set w := taPow (k - 2) ++ tbPow i ++ [ta] ++ tbPow j ++ [ta] ++ tbPow (k - i - j)
    let S₀ : Finset (List Bool) :=
      (Finset.range (k + 1)).image fun r ↦ taPow r ++ tbPow (k - r)
    let S₁ : Finset (List Bool) :=
      (Finset.range (i + j)).image fun s ↦ taPow (k - 1 - (s + 1)) ++ tbPow (s + 1) ++ [ta]
    let P₂ : Finset (Fin i × Fin (k - i)) :=
      Finset.univ.erase (⟨i - 1, by omega⟩, ⟨k - i - 1, by omega⟩)
    let mk₂ : Fin i × Fin (k - i) → List Bool := fun p ↦
      taPow (k - 1 - (p.1.1 + 1) - (p.2.1 + 1)) ++ tbPow (p.1.1 + 1) ++ [ta] ++
        tbPow (p.2.1 + 1)
    let S₂ : Finset (List Bool) := P₂.image mk₂
    let S₃ : Finset (List Bool) :=
      (Finset.range i).image fun s ↦ taPow (k - 2 - (s + 1)) ++ tbPow (s + 1) ++ [ta, ta]
    let S₄ : Finset (List Bool) :=
      if i = 1 then
        (Finset.range (min (k - 1 - j) (k - 3))).image fun s ↦
          taPow (k - 3 - (s + 1)) ++ [tb, ta, ta] ++ tbPow (s + 1)
      else ∅
    let F : Fin 5 → Finset (List Bool)
      | ⟨0, _⟩ => S₀ | ⟨1, _⟩ => S₁ | ⟨2, _⟩ => S₂ | ⟨3, _⟩ => S₃ | ⟨4, _⟩ => S₄
    have hS₀_inj : Set.InjOn (fun r ↦ taPow r ++ tbPow (k - r)) (Finset.range (k + 1)) :=
      fun _ _ _ _ h ↦ (taPow_append_tbPow_inj h).1
    have hS₁_inj : Set.InjOn (fun s ↦ taPow (k - 1 - (s + 1)) ++ tbPow (s + 1) ++ [ta])
        (Finset.range (i + j)) := fun s₁ _ s₂ _ h ↦ by
      have h' : taPow (k - 1 - (s₁ + 1)) ++ tbPow (s₁ + 1) ++ [ta] ++ tbPow 0 =
          taPow (k - 1 - (s₂ + 1)) ++ tbPow (s₂ + 1) ++ [ta] ++ tbPow 0 := by simpa using h
      exact (taPow_tbPow_succ_ta_tbPow_inj h').2.1
    have hS₂_inj : Set.InjOn mk₂ P₂ := fun _ _ _ _ h ↦ by
      obtain ⟨_, h1, h2⟩ := taPow_tbPow_succ_ta_tbPow_inj h
      ext <;> omega
    have hS₃_inj : Set.InjOn (fun s ↦ taPow (k - 2 - (s + 1)) ++ tbPow (s + 1) ++ [ta, ta])
        (Finset.range i) := fun s₁ _ s₂ _ h ↦ by
      have h' : taPow (k - 2 - (s₁ + 1)) ++ tbPow (s₁ + 1) ++ [ta, ta] ++ tbPow 0 =
          taPow (k - 2 - (s₂ + 1)) ++ tbPow (s₂ + 1) ++ [ta, ta] ++ tbPow 0 := by simpa using h
      exact (taPow_tbPow_succ_ta_ta_tbPow_inj h').2.1
    have hS₄_inj : Set.InjOn
        (fun s ↦ taPow (k - 3 - (s + 1)) ++ [tb, ta, ta] ++ tbPow (s + 1))
        (Finset.range (min (k - 1 - j) (k - 3))) := fun s₁ _ s₂ _ h ↦ by
      have h1 : taPow (k - 3 - (s₁ + 1)) ++ tb :: ([ta, ta] ++ tbPow (s₁ + 1)) =
          taPow (k - 3 - (s₂ + 1)) ++ tb :: ([ta, ta] ++ tbPow (s₂ + 1)) := by
        simpa [List.append_assoc] using h
      obtain ⟨_, hrest⟩ := taPow_append_tb_cons_inj h1
      have hrep := tbPow_replicate_inj (List.cons.inj (List.cons.inj hrest).2).2
      omega
    have hS₀_sub : S₀ ⊆ w.kSpectrum k := image_range_subset_kSpectrum fun r hr ↦ by
      refine ⟨?_, by simp; omega⟩
      by_cases hrk2 : r ≤ k - 2
      · have hmid : tbPow (k - r) <+ tbPow i ++ [ta] ++ tbPow j ++ [ta] ++ tbPow (k - i - j) := by
          have h1 : tbPow (k - r) <+ tbPow i ++ tbPow j ++ tbPow (k - i - j) := by
            rw [← tbPow_add, ← tbPow_add]; exact sublist_tbPow_le (by omega)
          have h2 : tbPow i ++ tbPow j ++ tbPow (k - i - j) <+
              tbPow i ++ [ta] ++ tbPow j ++ [ta] ++ tbPow (k - i - j) := by
            simp [List.append_assoc]
          simpa [List.append_assoc] using h1.trans h2
        simpa [w, List.append_assoc] using (sublist_taPow_le hrk2).append hmid
      · by_cases hrk1 : r = k - 1
        · subst hrk1
          have ha : taPow (k - 1) = taPow (k - 2) ++ [ta] := by
            rw [taPow_append_singleton]; congr 1; omega
          have ha_sub : taPow (k - 1) <+
              taPow (k - 2) ++ tbPow i ++ [ta] ++ tbPow j ++ [ta] := by
            rw [ha]; simp [List.append_assoc]
          have hb_sub : tbPow (k - (k - 1)) <+ tbPow (k - i - j) :=
            sublist_tbPow_le (by omega)
          simpa [w, List.append_assoc] using ha_sub.append hb_sub
        · have hrk : r = k := by omega
          subst hrk
          rw [Nat.sub_self, tbPow_zero, List.append_nil]
          exact taPow_sublist_iff.mpr (by simp [w]; omega)
    have hS₁_sub : S₁ ⊆ w.kSpectrum k := image_range_subset_kSpectrum fun s hs ↦ by
      refine ⟨?_, by simp; omega⟩
      have hmid : tbPow (s + 1) <+ tbPow i ++ [ta] ++ tbPow j := by
        have h1 : tbPow (s + 1) <+ tbPow i ++ tbPow j := tbPow_sublist_tbPow_add (by omega)
        have h2 : tbPow i ++ tbPow j <+ tbPow i ++ [ta] ++ tbPow j := by
          simp [List.append_assoc]
        exact h1.trans h2
      have hright : [ta] <+ [ta] ++ tbPow (k - i - j) := List.sublist_append_left _ _
      simpa [w, List.append_assoc] using
        ((sublist_taPow_le (by omega : k - 1 - (s + 1) ≤ k - 2)).append hmid).append hright
    have hS₂_sub : S₂ ⊆ w.kSpectrum k := Finset.image_subset_iff.mpr fun p hp ↦ by
      rcases p with ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
      have hp_ne := (Finset.mem_erase.mp hp).1
      have hp_sum : (p1 + 1) + (p2 + 1) ≤ k - 1 := by
        by_contra hgt
        have h1 : p1 = i - 1 := by omega
        have h2 : p2 = k - i - 1 := by omega
        subst h1 h2; exact hp_ne rfl
      rw [List.mem_kSpectrum_iff]
      refine ⟨?_, by simp [mk₂]; omega⟩
      have hright : tbPow (p2 + 1) <+ tbPow j ++ [ta] ++ tbPow (k - i - j) := by
        have h1 : tbPow (p2 + 1) <+ tbPow j ++ tbPow (k - i - j) :=
          tbPow_sublist_tbPow_add (by omega)
        have h2 : tbPow j ++ tbPow (k - i - j) <+ tbPow j ++ [ta] ++ tbPow (k - i - j) := by
          simp [List.append_assoc]
        exact h1.trans h2
      simpa [w, mk₂, List.append_assoc] using
        (((sublist_taPow_le (by omega)).append (sublist_tbPow_le hp1)).append
          (List.Sublist.refl [ta])).append hright
    have hS₃_sub : S₃ ⊆ w.kSpectrum k := image_range_subset_kSpectrum fun s hs ↦ by
      refine ⟨?_, by simp; omega⟩
      have hright : [ta, ta] <+ [ta] ++ tbPow j ++ [ta] ++ tbPow (k - i - j) := by
        simp [List.append_assoc]
      simpa [w, List.append_assoc] using
        ((sublist_taPow_le (by omega : k - 2 - (s + 1) ≤ k - 2)).append
          (sublist_tbPow_le (by omega : s + 1 ≤ i))).append hright
    have hS₄_sub : S₄ ⊆ w.kSpectrum k := by
      by_cases hi_eq : i = 1
      · simp only [S₄, hi_eq, ite_true]
        refine image_range_subset_kSpectrum fun s hs ↦ ⟨?_, by simp; omega⟩
        have hmid : [tb, ta, ta] <+ tbPow 1 ++ [ta] ++ tbPow j ++ [ta] := by
          simp [tbPow_def]
        simpa [w, hi_eq, List.append_assoc] using
          ((sublist_taPow_le (by omega : k - 3 - (s + 1) ≤ k - 2)).append hmid).append
            (sublist_tbPow_le (by omega : s + 1 ≤ k - 1 - j))
      · simp [S₄, hi_eq]
    have hsub : ∀ idx : Fin 5, F idx ⊆ w.kSpectrum k
      | ⟨0, _⟩ => hS₀_sub | ⟨1, _⟩ => hS₁_sub | ⟨2, _⟩ => hS₂_sub
      | ⟨3, _⟩ => hS₃_sub | ⟨4, _⟩ => hS₄_sub
    have htag : ∀ idx : Fin 5, ∀ u ∈ F idx, classify5 u = idx.1 := by
      intro idx u hu; fin_cases idx
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu; exact classify5_S0 r (k - r)
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu; exact classify5_S1 _ s
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu; exact classify5_S2 _ p.1.1 p.2.1
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu; exact classify5_S3 _ s
      · dsimp only [F] at hu
        by_cases hi_eq : i = 1
        · simp only [S₄, hi_eq, ite_true, Finset.mem_image] at hu
          obtain ⟨s, _, rfl⟩ := hu; exact classify5_S4 _ s
        · simp [S₄, hi_eq] at hu
    have hle := card_kSpectrum_ge_sum_of_tag F classify5 hsub htag
    rw [Fin.sum_univ_five] at hle
    dsimp only [F] at hle
    rw [Finset.card_image_of_injOn hS₀_inj, Finset.card_range,
      Finset.card_image_of_injOn hS₁_inj, Finset.card_range,
      Finset.card_image_of_injOn hS₂_inj, card_prod_erase _,
      Finset.card_image_of_injOn hS₃_inj, Finset.card_range] at hle
    by_cases hi_eq : i = 1
    · simp only [S₄, hi_eq, ite_true, Finset.card_image_of_injOn hS₄_inj, Finset.card_range] at hle
      rw [Nat.one_mul] at hle
      omega
    · simp only [S₄, hi_eq, ite_false, Finset.card_empty] at hle
      have hge1 : 1 ≤ i * (k - i) := Nat.mul_pos hi1 (by omega)
      have hmul : 2 * k - 4 ≤ i * (k - i) := by
        have hpos : 0 ≤ ((i : ℤ) - 2) * ((k : ℤ) - i - 2) := mul_nonneg (by omega) (by omega)
        zify [show i ≤ k by omega, show 4 ≤ 2 * k by omega] at hpos ⊢
        nlinarith
      omega

private lemma card_kSpectrum_gensquares_four_ge {k j : ℕ}
    (hk : 3 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    3 * k - 3 ≤ ((taPow (k - 2) ++ tbPow j ++ [ta, ta] ++ tbPow (k - j)).kSpectrum k).card := by
  by_cases htop : j = k
  · subst j
    rw [Nat.sub_self, tbPow_zero, List.append_nil]
    have h := gensquares_one (k := k) (i := 2) (by omega)
    have heq : taPow (k - 2) ++ tbPow k ++ [ta, ta] =
        taPow (k - 2) ++ tbPow k ++ taPow 2 := rfl
    rw [heq, h]
    omega
  · rw [gensquares_four_exact (by omega) hj1 (by omega)]
    split_ifs with hj_eq
    · omega
    · have hge1 : 1 ≤ j * (k + 1 - j) := Nat.mul_pos hj1 (by omega)
      have hmul : 2 * (k - 1) ≤ j * (k + 1 - j) := by
        have hpos : 0 ≤ ((j : ℤ) - 2) * ((k : ℤ) - 1 - j) := mul_nonneg (by omega) (by omega)
        zify [show 1 ≤ k by omega, show j ≤ k + 1 by omega] at hpos ⊢
        nlinarith
      have h2mul : 2 * j * (k + 1 - j) = j * (k + 1 - j) + j * (k + 1 - j) := by ring
      rw [h2mul]
      omega

/-- Second item of the helper lower-bound lemma (in strengthened $3k - 3$ form): for $k \ge 3$,
$s_1 + s_2 + s_3 = k$, $r_1 + r_2 = 2$, and $s_1 \ge 1$, the $k$-spectrum of
$\mathtt{a}^{k-2}\mathtt{b}^{s_1}\mathtt{a}^{r_1}\mathtt{b}^{s_2}\mathtt{a}^{r_2}
\mathtt{b}^{s_3}$ has cardinality at least $3k - 3$. -/
theorem lemhelp3_two {k s₁ s₂ s₃ r₁ r₂ : ℕ}
    (hk : 3 ≤ k) (hs : s₁ + s₂ + s₃ = k) (hr : r₁ + r₂ = 2) (hs1 : 1 ≤ s₁) :
    3 * k - 3 ≤
      ((taPow (k - 2) ++ tbPow s₁ ++ taPow r₁ ++ tbPow s₂ ++ taPow r₂ ++ tbPow s₃).kSpectrum
        k).card := by
  have hr_cases : (r₁ = 0 ∧ r₂ = 2) ∨ (r₁ = 1 ∧ r₂ = 1) ∨ (r₁ = 2 ∧ r₂ = 0) := by omega
  rcases hr_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have heq : taPow (k - 2) ++ tbPow s₁ ++ taPow 0 ++ tbPow s₂ ++ taPow 2 ++ tbPow s₃ =
        taPow (k - 2) ++ tbPow (s₁ + s₂) ++ [ta, ta] ++ tbPow (k - (s₁ + s₂)) := by
      rw [taPow_zero, List.append_nil, show taPow 2 = [ta, ta] from rfl,
        show k - (s₁ + s₂) = s₃ by omega]
      simp [tbPow_add, List.append_assoc]
    rw [heq]
    exact card_kSpectrum_gensquares_four_ge hk (by omega) (by omega)
  · by_cases hs20 : s₂ = 0
    · subst hs20
      have heq : taPow (k - 2) ++ tbPow s₁ ++ taPow 1 ++ tbPow 0 ++ taPow 1 ++ tbPow s₃ =
          taPow (k - 2) ++ tbPow s₁ ++ [ta, ta] ++ tbPow (k - s₁) := by
        rw [tbPow_zero, List.append_nil, show taPow 1 = [ta] from rfl,
          show k - s₁ = s₃ by omega]
        simp [List.append_assoc]
      rw [heq]
      exact card_kSpectrum_gensquares_four_ge hk hs1 (by omega)
    · by_cases hs30 : s₃ = 0
      · subst hs30
        have heq : taPow (k - 2) ++ tbPow s₁ ++ taPow 1 ++ tbPow s₂ ++ taPow 1 ++ tbPow 0 =
            taPow (k - 2) ++ tbPow s₁ ++ [ta] ++ tbPow (k - s₁) ++ [ta] := by
          rw [tbPow_zero, List.append_nil, show taPow 1 = [ta] from rfl,
            show k - s₁ = s₂ by omega]
        rw [heq, gensquares_three_exact (by omega) hs1 (by omega)]
        split_ifs with hs1_eq
        · omega
        · have hge1 : 1 ≤ s₁ * (k - s₁) := Nat.mul_pos hs1 (by omega)
          have hmul : k - 1 ≤ s₁ * (k - s₁) := by
            have hpos : 0 ≤ ((s₁ : ℤ) - 1) * ((k : ℤ) - 1 - s₁) :=
              mul_nonneg (by omega) (by omega)
            zify [show 1 ≤ k by omega, show s₁ ≤ k by omega] at hpos ⊢
            nlinarith
          have h2mul : 2 * s₁ * (k - s₁) = s₁ * (k - s₁) + s₁ * (k - s₁) := by ring
          rw [h2mul]
          omega
      · have heq : taPow (k - 2) ++ tbPow s₁ ++ taPow 1 ++ tbPow s₂ ++ taPow 1 ++ tbPow s₃ =
            taPow (k - 2) ++ tbPow s₁ ++ [ta] ++ tbPow s₂ ++ [ta] ++ tbPow (k - s₁ - s₂) := by
          rw [show taPow 1 = [ta] from rfl, show k - s₁ - s₂ = s₃ by omega]
        rw [heq]
        exact lemhelp3_one hs1 (by omega) (by omega) (by omega) (by omega)
  · have heq : taPow (k - 2) ++ tbPow s₁ ++ taPow 2 ++ tbPow s₂ ++ taPow 0 ++ tbPow s₃ =
        taPow (k - 2) ++ tbPow s₁ ++ [ta, ta] ++ tbPow (k - s₁) := by
      rw [taPow_zero, List.append_nil, show taPow 2 = [ta, ta] from rfl,
        show k - s₁ = s₂ + s₃ by omega]
      simp [tbPow_add, List.append_assoc]
    rw [heq]
    exact card_kSpectrum_gensquares_four_ge hk hs1 (by omega)

/-- Source-literal $3k - 4$ lower bound for the second item of the helper lemma. -/
theorem lemhelp3_two_ge_three_mul_sub_four {k s₁ s₂ s₃ r₁ r₂ : ℕ}
    (hk : 3 ≤ k) (hs : s₁ + s₂ + s₃ = k) (hr : r₁ + r₂ = 2) (hs1 : 1 ≤ s₁) :
    3 * k - 4 ≤
      ((taPow (k - 2) ++ tbPow s₁ ++ taPow r₁ ++ tbPow s₂ ++ taPow r₂ ++ tbPow s₃).kSpectrum
        k).card :=
  le_trans (by omega) (lemhelp3_two hk hs hr hs1)

private lemma card_kSpectrum_succ_ge_add_four_of_split {k r₁ : ℕ} {rest : List Bool}
    (hk : 4 ≤ k) (hr1 : 1 ≤ r₁) (hrk : r₁ ≤ k - 2)
    (hca : rest.count ta = k + 1 - r₁) (hcb : rest.count tb = k) :
    ((taPow (r₁ - 1) ++ rest).kSpectrum k).card + 4 ≤
      ((taPow r₁ ++ [tb] ++ rest).kSpectrum (k + 1)).card := by
  classical
  set w := taPow r₁ ++ [tb] ++ rest
  set w' := taPow (r₁ - 1) ++ rest
  have hsub_w' : ta :: w' <+ w := by
    have hr1' : taPow r₁ = ta :: taPow (r₁ - 1) := by
      conv_lhs => rw [show r₁ = (r₁ - 1) + 1 by omega, taPow_succ]
    have hmid : w' <+ taPow (r₁ - 1) ++ [tb] ++ rest := by
      simp [w']
    simpa [w, hr1', List.append_assoc] using hmid.cons_cons ta
  let A : Finset (List Bool) := (w'.kSpectrum k).image (ta :: ·)
  have hA_sub : A ⊆ w.kSpectrum (k + 1) := fun u hu ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [List.mem_kSpectrum_iff] at hv ⊢
    exact ⟨(hv.1.cons_cons ta).trans hsub_w', by simp [hv.2]⟩
  have hA_card : A.card = (w'.kSpectrum k).card :=
    Finset.card_image_of_injOn fun _ _ _ _ h ↦ (List.cons.inj h).2
  have hEx : ∀ t : Fin 4, ∃ u : List Bool, u <+ rest ∧ u.count ta = t.1 ∧ u.count tb = k - t.1 :=
    fun t ↦ exists_sublist_counts rest t.1 (k - t.1) (by omega) (by omega)
  let mkB : Fin 4 → List Bool := fun t ↦ tb :: (hEx t).choose
  let B : Finset (List Bool) := Finset.univ.image mkB
  have hB_inj : Function.Injective mkB := fun t₁ t₂ h ↦ by
    have h1 := (hEx t₁).choose_spec.2.1
    have h2 := (hEx t₂).choose_spec.2.1
    have hc := congrArg (List.count ta) h
    simp only [mkB, List.count_cons_of_ne tb_ne_ta] at hc
    exact Fin.ext (by omega)
  have hB_sub : B ⊆ w.kSpectrum (k + 1) := fun u hu ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hsub, hta, htb⟩ := (hEx t).choose_spec
    rw [List.mem_kSpectrum_iff]
    refine ⟨?_, ?_⟩
    · have h1 : mkB t <+ [tb] ++ rest := hsub.cons_cons tb
      simpa [w, List.append_assoc] using h1.trans (List.sublist_append_right (taPow r₁) _)
    · have hlen := count_ta_add_count_tb (hEx t).choose
      have ht_le : t.1 ≤ 3 := Nat.lt_succ_iff.mp t.2
      simp only [mkB, List.length_cons]
      omega
  have hB_card : B.card = 4 := by
    rw [Finset.card_image_of_injective _ hB_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp huA
    obtain ⟨t, _, heq⟩ := Finset.mem_image.mp huB
    exact tb_ne_ta (List.cons.inj heq).1
  have hle := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card] at hle
  exact hle

private lemma card_kSpectrum_case5_ge {k a b : ℕ} (hk : 4 ≤ k) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hab : a + b = k) :
    3 * (k + 1) - 3 ≤ ((taPow a ++ [tb] ++ taPow b ++ tbPow k ++ [ta]).kSpectrum (k + 1)).card := by
  set w := taPow a ++ [tb] ++ taPow b ++ tbPow k ++ [ta]
  let tag : List Bool → ℕ := fun u ↦
    if (u.dropWhile (· == ta)).count ta = 0 then 0
    else if u.getLast? = some ta then 1
    else if u.head? = some tb then 2
    else 3
  let G₀ : Finset (List Bool) :=
    (Finset.range (k + 2)).image fun r ↦ taPow r ++ tbPow (k + 1 - r)
  let G₁ : Finset (List Bool) :=
    (Finset.range k).image fun s ↦ taPow (k - (s + 1)) ++ tbPow (s + 1) ++ [ta]
  let G₂ : Finset (List Bool) :=
    (Finset.range b).image fun t ↦ [tb] ++ taPow (t + 1) ++ tbPow (k - (t + 1))
  let G₃ : Finset (List Bool) :=
    (Finset.range (a - 1)).image fun t ↦ taPow (t + 1) ++ [tb] ++ taPow b ++ tbPow (a - (t + 1))
  let F : Fin 4 → Finset (List Bool)
    | ⟨0, _⟩ => G₀ | ⟨1, _⟩ => G₁ | ⟨2, _⟩ => G₂ | ⟨3, _⟩ => G₃
  have hG₀_inj : Set.InjOn (fun r ↦ taPow r ++ tbPow (k + 1 - r)) (Finset.range (k + 2)) :=
    fun _ _ _ _ h ↦ (taPow_append_tbPow_inj h).1
  have hG₁_inj : Set.InjOn (fun s ↦ taPow (k - (s + 1)) ++ tbPow (s + 1) ++ [ta])
      (Finset.range k) := fun s₁ _ s₂ _ h ↦ by
    have h' : taPow (k - (s₁ + 1)) ++ tbPow (s₁ + 1) ++ [ta] ++ tbPow 0 =
        taPow (k - (s₂ + 1)) ++ tbPow (s₂ + 1) ++ [ta] ++ tbPow 0 := by simpa using h
    exact (taPow_tbPow_succ_ta_tbPow_inj h').2.1
  have hG₂_inj : Set.InjOn (fun t ↦ [tb] ++ taPow (t + 1) ++ tbPow (k - (t + 1)))
      (Finset.range b) := fun t₁ _ t₂ _ h ↦ by
    have hc := congrArg (List.count ta) h
    simp only [List.count_append, List.count_cons, tb_ne_ta, beq_iff_eq,
      ite_false, count_ta_taPow, count_ta_tbPow] at hc
    omega
  have hG₃_inj : Set.InjOn
      (fun t ↦ taPow (t + 1) ++ [tb] ++ taPow b ++ tbPow (a - (t + 1)))
      (Finset.range (a - 1)) := fun t₁ _ t₂ _ h ↦ by
    have h1 : taPow (t₁ + 1) ++ tb :: (taPow b ++ tbPow (a - (t₁ + 1))) =
        taPow (t₂ + 1) ++ tb :: (taPow b ++ tbPow (a - (t₂ + 1))) := by
      simpa [List.append_assoc] using h
    have hr := (taPow_append_tb_cons_inj h1).1
    omega
  have hG₀_sub : G₀ ⊆ w.kSpectrum (k + 1) := image_range_subset_kSpectrum fun r hr ↦ by
    refine ⟨?_, by simp; omega⟩
    by_cases hra : r ≤ a
    · have hb_sub : tbPow (k + 1 - r) <+ [tb] ++ taPow b ++ tbPow k ++ [ta] := by
        have h1 : tbPow (k + 1 - r) <+ [tb] ++ tbPow k := by
          rw [show [tb] = tbPow 1 from rfl, ← tbPow_add]; exact sublist_tbPow_le (by omega)
        have h2 : [tb] ++ tbPow k <+ [tb] ++ taPow b ++ tbPow k ++ [ta] := by
          simp [List.append_assoc]
        exact h1.trans h2
      simpa [w, List.append_assoc] using (sublist_taPow_le hra).append hb_sub
    · by_cases hrk : r ≤ k
      · have ha_sub : taPow r <+ taPow a ++ [tb] ++ taPow b := by
          rw [show r = a + (r - a) by omega, taPow_add]
          simpa [List.append_assoc] using
            ((List.Sublist.refl (taPow a)).append (List.nil_sublist [tb])).append
              (sublist_taPow_le (by omega : r - a ≤ b))
        have hb_sub : tbPow (k + 1 - r) <+ tbPow k ++ [ta] :=
          (sublist_tbPow_le (by omega : k + 1 - r ≤ k)).trans (List.sublist_append_left _ _)
        simpa [w, List.append_assoc] using ha_sub.append hb_sub
      · have hr_eq : r = k + 1 := by omega
        subst hr_eq
        rw [Nat.sub_self, tbPow_zero, List.append_nil]
        exact taPow_sublist_iff.mpr (by simp [w]; omega)
  have hG₁_sub : G₁ ⊆ w.kSpectrum (k + 1) := image_range_subset_kSpectrum fun s hs ↦ by
    refine ⟨?_, by simp; omega⟩
    by_cases hr_le : k - (s + 1) ≤ a
    · have hb_sub : tbPow (s + 1) <+ [tb] ++ taPow b ++ tbPow k := by
        have h1 : tbPow (s + 1) <+ [tb] ++ tbPow k := by
          rw [show [tb] = tbPow 1 from rfl, ← tbPow_add]; exact sublist_tbPow_le (by omega)
        have h2 : [tb] ++ tbPow k <+ [tb] ++ taPow b ++ tbPow k := by simp
        exact h1.trans h2
      simpa [w, List.append_assoc] using
        ((sublist_taPow_le hr_le).append hb_sub).append (List.Sublist.refl [ta])
    · have ha_sub : taPow (k - (s + 1)) <+ taPow a ++ [tb] ++ taPow b := by
        rw [show k - (s + 1) = a + (k - (s + 1) - a) by omega, taPow_add]
        simpa [List.append_assoc] using
          ((List.Sublist.refl (taPow a)).append (List.nil_sublist [tb])).append
            (sublist_taPow_le (by omega : k - (s + 1) - a ≤ b))
      have hb_sub : tbPow (s + 1) <+ tbPow k := sublist_tbPow_le (by omega)
      simpa [w, List.append_assoc] using (ha_sub.append hb_sub).append (List.Sublist.refl [ta])
  have hG₂_sub : G₂ ⊆ w.kSpectrum (k + 1) := image_range_subset_kSpectrum fun t ht ↦ by
    refine ⟨?_, by simp; omega⟩
    have h1 : [tb] ++ taPow (t + 1) ++ tbPow (k - (t + 1)) <+
        [tb] ++ taPow b ++ tbPow k :=
      ((List.Sublist.refl [tb]).append (sublist_taPow_le (by omega))).append
        (sublist_tbPow_le (by omega))
    have h2 : [tb] ++ taPow b ++ tbPow k <+ w := by simp [w, List.append_assoc]
    exact h1.trans h2
  have hG₃_sub : G₃ ⊆ w.kSpectrum (k + 1) := image_range_subset_kSpectrum fun t ht ↦ by
    refine ⟨?_, by simp; omega⟩
    have h1 : taPow (t + 1) ++ [tb] ++ taPow b ++ tbPow (a - (t + 1)) <+
        taPow a ++ [tb] ++ taPow b ++ tbPow k :=
      (((sublist_taPow_le (by omega)).append (List.Sublist.refl [tb])).append
        (List.Sublist.refl (taPow b))).append (sublist_tbPow_le (by omega))
    exact h1.trans (List.sublist_append_left _ [ta])
  have hsub : ∀ idx : Fin 4, F idx ⊆ w.kSpectrum (k + 1)
    | ⟨0, _⟩ => hG₀_sub | ⟨1, _⟩ => hG₁_sub | ⟨2, _⟩ => hG₂_sub | ⟨3, _⟩ => hG₃_sub
  have htag : ∀ idx : Fin 4, ∀ u ∈ F idx, tag u = idx.1 := by
    intro idx u hu; fin_cases idx
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
      simp only [tag, dropWhile_ta_taPow_tbPow, count_ta_tbPow, ite_true]
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
      have hd : (taPow (k - (s + 1)) ++ tbPow (s + 1) ++ [ta]).dropWhile (· == ta) =
          tb :: (tbPow s ++ [ta]) := by
        simpa [List.append_assoc] using dropWhile_ta_taPow_tbPow_succ (k - (s + 1)) s [ta]
      have hcnt : (tb :: (tbPow s ++ [ta])).count ta ≠ 0 := by
        simp [List.count_cons_of_ne tb_ne_ta, count_ta_tbPow]
      simp only [tag, hd, hcnt, ite_false, getLast?_append_singleton, ite_true]
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_range] at ht
      have hdw : ([tb] ++ taPow (t + 1) ++ tbPow (k - (t + 1))).dropWhile (· == ta) =
          tb :: (taPow (t + 1) ++ tbPow (k - (t + 1))) := by
        simp
      have hcnt : (tb :: (taPow (t + 1) ++ tbPow (k - (t + 1)))).count ta ≠ 0 := by
        simp [List.count_cons_of_ne tb_ne_ta, count_ta_taPow]
      have hl : ([tb] ++ taPow (t + 1) ++ tbPow (k - (t + 1))).getLast? = some tb := by
        rw [show k - (t + 1) = (k - (t + 1) - 1) + 1 by omega, ← tbPow_append_singleton,
          ← List.append_assoc]
        exact getLast?_append_singleton _ tb
      have hh : ([tb] ++ taPow (t + 1) ++ tbPow (k - (t + 1))).head? = some tb := rfl
      dsimp only [tag]
      rw [hdw, ite_eq_right_iff.mpr fun h ↦ (hcnt h).elim, hl, hh]
      simp
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_range] at ht
      have hdw : (taPow (t + 1) ++ [tb] ++ taPow b ++ tbPow (a - (t + 1))).dropWhile (· == ta) =
          tb :: (taPow b ++ tbPow (a - (t + 1))) := by
        simpa [List.append_assoc] using
          dropWhile_ta_taPow_append_tb_cons (t + 1) (taPow b ++ tbPow (a - (t + 1)))
      have hcnt : (tb :: (taPow b ++ tbPow (a - (t + 1)))).count ta ≠ 0 := by
        simp [List.count_cons_of_ne tb_ne_ta, count_ta_taPow]; omega
      have hl : (taPow (t + 1) ++ [tb] ++ taPow b ++ tbPow (a - (t + 1))).getLast? = some tb := by
        rw [show a - (t + 1) = (a - (t + 1) - 1) + 1 by omega, ← tbPow_append_singleton,
          ← List.append_assoc]
        exact getLast?_append_singleton _ tb
      have hh : (taPow (t + 1) ++ [tb] ++ taPow b ++ tbPow (a - (t + 1))).head? = some ta := by
        rw [taPow_succ]; rfl
      dsimp only [tag]
      rw [hdw, ite_eq_right_iff.mpr fun h ↦ (hcnt h).elim, hl, hh]
      simp
  have hle := card_kSpectrum_ge_sum_of_tag F tag hsub htag
  rw [Fin.sum_univ_four] at hle
  dsimp only [F] at hle
  rw [Finset.card_image_of_injOn hG₀_inj, Finset.card_range,
    Finset.card_image_of_injOn hG₁_inj, Finset.card_range,
    Finset.card_image_of_injOn hG₂_inj, Finset.card_range,
    Finset.card_image_of_injOn hG₃_inj, Finset.card_range] at hle
  omega

private lemma card_kSpectrum_case7_ge {k : ℕ} (hk : 4 ≤ k) :
    3 * (k + 1) - 3 ≤ (([ta] ++ tbPow k ++ taPow k ++ [tb]).kSpectrum (k + 1)).card := by
  set w := [ta] ++ tbPow k ++ taPow k ++ [tb]
  let tag : List Bool → ℕ := fun u ↦
    if u.count ta = 0 ∨ u.count tb = 0 then 0
    else if u.head? = some ta then 1
    else if u.getLast? = some ta then 0
    else 2
  let H₀ : Finset (List Bool) :=
    (Finset.range (k + 2)).image fun r ↦ tbPow r ++ taPow (k + 1 - r)
  let H₁ : Finset (List Bool) :=
    (Finset.range k).image fun r ↦ [ta] ++ tbPow (r + 1) ++ taPow (k - (r + 1))
  let H₂ : Finset (List Bool) :=
    (Finset.range (k - 1)).image fun r ↦ tbPow (r + 1) ++ taPow (k - (r + 1)) ++ [tb]
  let F : Fin 3 → Finset (List Bool)
    | ⟨0, _⟩ => H₀ | ⟨1, _⟩ => H₁ | ⟨2, _⟩ => H₂
  have hH₀_inj : Set.InjOn (fun r ↦ tbPow r ++ taPow (k + 1 - r)) (Finset.range (k + 2)) :=
    fun _ _ _ _ h ↦ (tbPow_append_taPow_inj h).1
  have hH₁_inj : Set.InjOn (fun r ↦ [ta] ++ tbPow (r + 1) ++ taPow (k - (r + 1)))
      (Finset.range k) := fun r₁ _ r₂ _ h ↦ by
    have h' : tbPow (r₁ + 1) ++ taPow (k - (r₁ + 1)) =
        tbPow (r₂ + 1) ++ taPow (k - (r₂ + 1)) := by
      simpa [List.append_assoc] using (List.cons.inj h).2
    have hr := (tbPow_append_taPow_inj h').1
    omega
  have hH₂_inj : Set.InjOn (fun r ↦ tbPow (r + 1) ++ taPow (k - (r + 1)) ++ [tb])
      (Finset.range (k - 1)) := fun r₁ _ r₂ _ h ↦ by
    have hc := congrArg (List.count tb) h
    simp only [List.count_append, count_tb_tbPow, count_tb_taPow, List.count_singleton_self] at hc
    omega
  have hH₀_sub : H₀ ⊆ w.kSpectrum (k + 1) := image_range_subset_kSpectrum fun r hr ↦ by
    refine ⟨?_, by simp; omega⟩
    by_cases hr0 : r = 0
    · subst hr0; rw [tbPow_zero, List.nil_append, Nat.sub_zero]
      exact taPow_sublist_iff.mpr (by simp [w])
    · by_cases hrk : r ≤ k
      · have h1 : tbPow r ++ taPow (k + 1 - r) <+ tbPow k ++ taPow k :=
          (sublist_tbPow_le hrk).append (sublist_taPow_le (by omega))
        have h2 : tbPow k ++ taPow k <+ w := by simp [w, List.append_assoc]
        exact h1.trans h2
      · have hr_eq : r = k + 1 := by omega
        subst hr_eq; rw [Nat.sub_self, taPow_zero, List.append_nil]
        exact tbPow_sublist_iff.mpr (by simp [w])
  have hH₁_sub : H₁ ⊆ w.kSpectrum (k + 1) := image_range_subset_kSpectrum fun r hr ↦ by
    refine ⟨?_, by simp; omega⟩
    have h1 : [ta] ++ tbPow (r + 1) ++ taPow (k - (r + 1)) <+
        [ta] ++ tbPow k ++ taPow k :=
      ((List.Sublist.refl [ta]).append (sublist_tbPow_le (by omega))).append
        (sublist_taPow_le (by omega))
    exact h1.trans (List.sublist_append_left _ [tb])
  have hH₂_sub : H₂ ⊆ w.kSpectrum (k + 1) := image_range_subset_kSpectrum fun r hr ↦ by
    refine ⟨?_, by simp; omega⟩
    have h1 : tbPow (r + 1) ++ taPow (k - (r + 1)) ++ [tb] <+ tbPow k ++ taPow k ++ [tb] :=
      ((sublist_tbPow_le (by omega)).append (sublist_taPow_le (by omega))).append
        (List.Sublist.refl [tb])
    simpa [w, List.append_assoc] using h1.trans (List.sublist_append_right [ta] _)
  have hsub : ∀ idx : Fin 3, F idx ⊆ w.kSpectrum (k + 1)
    | ⟨0, _⟩ => hH₀_sub | ⟨1, _⟩ => hH₁_sub | ⟨2, _⟩ => hH₂_sub
  have htag : ∀ idx : Fin 3, ∀ u ∈ F idx, tag u = idx.1 := by
    intro idx u hu; fin_cases idx
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_range] at hr
      by_cases h0 : r = 0 ∨ r = k + 1
      · have hzero : (tbPow r ++ taPow (k + 1 - r)).count ta = 0 ∨
            (tbPow r ++ taPow (k + 1 - r)).count tb = 0 := by
          rcases h0 with rfl | rfl <;> simp
        dsimp only [tag]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hzero).elim]
      · have hne0 : ¬ ((tbPow r ++ taPow (k + 1 - r)).count ta = 0 ∨
            (tbPow r ++ taPow (k + 1 - r)).count tb = 0) := by
          simp only [List.count_append, count_ta_tbPow, count_ta_taPow, count_tb_tbPow,
            count_tb_taPow, Nat.zero_add, Nat.add_zero]
          omega
        have hh : (tbPow r ++ taPow (k + 1 - r)).head? = some tb := by
          rw [show r = (r - 1) + 1 by omega, tbPow_succ]; rfl
        have hl : (tbPow r ++ taPow (k + 1 - r)).getLast? = some ta := by
          rw [show k + 1 - r = (k - r) + 1 by omega, ← taPow_append_singleton,
            ← List.append_assoc]
          exact getLast?_append_singleton _ ta
        dsimp only [tag]
        rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim, hh, hl]
        simp
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_range] at hr
      have hne0 : ¬ (([ta] ++ tbPow (r + 1) ++ taPow (k - (r + 1))).count ta = 0 ∨
            ([ta] ++ tbPow (r + 1) ++ taPow (k - (r + 1))).count tb = 0) := by
        simp [count_ta_tbPow, count_tb_taPow]
      have hh : ([ta] ++ tbPow (r + 1) ++ taPow (k - (r + 1))).head? = some ta := rfl
      dsimp only [tag]
      rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim, hh]
      simp
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_range] at hr
      have hne0 : ¬ ((tbPow (r + 1) ++ taPow (k - (r + 1)) ++ [tb]).count ta = 0 ∨
            (tbPow (r + 1) ++ taPow (k - (r + 1)) ++ [tb]).count tb = 0) := by
        simp [count_ta_tbPow, count_tb_taPow]; omega
      have hh : (tbPow (r + 1) ++ taPow (k - (r + 1)) ++ [tb]).head? = some tb := by
        rw [tbPow_succ]; rfl
      have hl : (tbPow (r + 1) ++ taPow (k - (r + 1)) ++ [tb]).getLast? = some tb :=
        getLast?_append_singleton _ tb
      dsimp only [tag]
      rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim, hh, hl]
      simp
  have hle := card_kSpectrum_ge_sum_of_tag F tag hsub htag
  rw [Fin.sum_univ_three] at hle
  dsimp only [F] at hle
  rw [Finset.card_image_of_injOn hH₀_inj, Finset.card_range,
    Finset.card_image_of_injOn hH₁_inj, Finset.card_range,
    Finset.card_image_of_injOn hH₂_inj, Finset.card_range] at hle
  omega

private lemma card_kSpectrum_succ_of_exceptional {k r₁ : ℕ} {rest : List Bool}
    (hk : 4 ≤ k) (hr1 : 1 ≤ r₁) (hrk : r₁ ≤ k - 2)
    (hne4 : ¬ EquivUpToRevFlip (taPow k ++ tbPow (k + 1) ++ [ta]) (taPow r₁ ++ [tb] ++ rest))
    (hex : taPow (r₁ - 1) ++ rest = taPow k ++ tbPow k ∨
      taPow (r₁ - 1) ++ rest = tbPow k ++ taPow k ∨
      EquivUpToRevFlip (taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1)) (taPow (r₁ - 1) ++ rest) ∨
      EquivUpToRevFlip (taPow (k - 1) ++ tbPow k ++ [ta]) (taPow (r₁ - 1) ++ rest)) :
    3 * (k + 1) - 3 ≤ ((taPow r₁ ++ [tb] ++ rest).kSpectrum (k + 1)).card := by
  set w := taPow r₁ ++ [tb] ++ rest
  rcases hex with hw' | hw' | hw' | hw'
  · have hrest : rest = taPow (k + 1 - r₁) ++ tbPow k := by
      have h := taPow_prefix_cancel (by omega : r₁ - 1 ≤ k) hw'
      simpa [show k - (r₁ - 1) = k + 1 - r₁ by omega] using h
    let w_rf := (flipWord w).reverse
    have hcard : (w.kSpectrum (k + 1)).card = (w_rf.kSpectrum (k + 1)).card :=
      card_kSpectrum_eq_of_equivUpToRevFlip (Or.inr (Or.inr (Or.inr rfl))) (k + 1)
    have hwrf : w_rf =
        taPow ((k + 1) - 1) ++ tbPow (k + 1 - r₁) ++ [ta] ++ tbPow ((k + 1) - (k + 1 - r₁)) := by
      dsimp only [w_rf]
      have hflip : flipWord w = tbPow r₁ ++ [ta] ++ tbPow (k + 1 - r₁) ++ taPow k := by
        simp [w, hrest, List.append_assoc]
      rw [hflip, List.reverse_append, List.reverse_append, List.reverse_append, reverse_taPow,
        reverse_tbPow, List.reverse_singleton, show (k + 1) - 1 = k by omega,
        show (k + 1) - (k + 1 - r₁) = r₁ by omega]
      simp [List.append_assoc]
    rw [hcard, hwrf, gensquares_helper_alt (by omega) (by omega),
      show k + 1 + 1 - (k + 1 - r₁) = r₁ + 1 by omega]
    have hmul : 2 * k ≤ (k + 1 - r₁) * (r₁ + 1) := by
      have hpos : 0 ≤ ((r₁ : ℤ) - 1) * ((k : ℤ) - 1 - r₁) := mul_nonneg (by omega) (by omega)
      zify [show r₁ ≤ k + 1 by omega, show 4 ≤ k by omega] at hpos ⊢
      nlinarith
    omega
  · have htbk : tbPow k = tb :: tbPow (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, tbPow_succ]
    have htb : taPow (r₁ - 1) ++ rest = tb :: (tbPow (k - 1) ++ taPow k) := by
      rw [hw', htbk, List.cons_append]
    obtain ⟨hr0, hrest⟩ := taPow_append_eq_tb_cons_eq_zero htb
    have hr_eq : r₁ = 1 := by omega
    exfalso; apply hne4
    have he4 : EquivUpToRevFlip (taPow ((k + 1) - 1) ++ tbPow (k + 1) ++ [ta]) w := by
      rw [equivUpToRevFlip_e4_iff]; right; left
      rw [← List.cons_append, ← htbk] at hrest
      rw [show w = [ta] ++ ([tb] ++ rest) from by simp [w, hr_eq], hrest,
        ← List.append_assoc [tb] (tbPow k), show [tb] = tbPow 1 from rfl, ← tbPow_add,
        show 1 + k = k + 1 by omega, show (k + 1) - 1 = k by omega]
      simp
    simpa using he4
  · rw [equivUpToRevFlip_e3_iff] at hw'
    rcases hw' with hw' | hw'
    · have hrest : rest = taPow (k - r₁) ++ [tb, ta] ++ tbPow (k - 1) := by
        simpa [show (k - 1) - (r₁ - 1) = k - r₁ by omega, List.append_assoc] using
          taPow_prefix_cancel (by omega : r₁ - 1 ≤ k - 1) (by simpa [List.append_assoc] using hw')
      let w_rf := (flipWord w).reverse
      have hcard : (w.kSpectrum (k + 1)).card = (w_rf.kSpectrum (k + 1)).card :=
        card_kSpectrum_eq_of_equivUpToRevFlip (Or.inr (Or.inr (Or.inr rfl))) (k + 1)
      have hwrf : w_rf = taPow ((k + 1) - 2) ++ tbPow 1 ++ [ta] ++ tbPow (k - r₁) ++
          [ta] ++ tbPow ((k + 1) - 1 - (k - r₁)) := by
        dsimp only [w_rf]
        have hflip : flipWord w =
            tbPow r₁ ++ [ta] ++ tbPow (k - r₁) ++ [ta, tb] ++ taPow (k - 1) := by
          simp [w, hrest, List.append_assoc]
        rw [hflip, List.reverse_append, List.reverse_append, List.reverse_append,
          List.reverse_append, reverse_taPow, reverse_tbPow, show (k + 1) - 2 = k - 1 by omega,
          show (k + 1) - 1 - (k - r₁) = r₁ by omega, show tbPow 1 = [tb] from rfl]
        simp [List.append_assoc]
      rw [hcard, hwrf]
      exact lemhelp3_one le_rfl (by omega) (by omega) (by omega) (by omega)
    · have htbk : tbPow (k - 1) = tb :: tbPow (k - 2) := by
        rw [show k - 1 = (k - 2) + 1 by omega, tbPow_succ]
      have htb : taPow (r₁ - 1) ++ rest = tb :: (tbPow (k - 2) ++ [ta, tb] ++ taPow (k - 1)) := by
        rw [hw', htbk, List.cons_append, List.cons_append]
      obtain ⟨hr0, hrest⟩ := taPow_append_eq_tb_cons_eq_zero htb
      have hr_eq : r₁ = 1 := by omega
      have hw_rev : w.reverse = taPow ((k + 1) - 2) ++ tbPow 1 ++ taPow 1 ++ tbPow k ++
          taPow 1 ++ tbPow 0 := by
        have hrest' : rest = tbPow (k - 1) ++ [ta, tb] ++ taPow (k - 1) := by
          rw [hrest, ← List.cons_append, ← List.cons_append, ← htbk]
        have htb_add : [tb] ++ tbPow (k - 1) = tbPow k := by
          rw [show [tb] = tbPow 1 from rfl, ← tbPow_add, show 1 + (k - 1) = k by omega]
        have hw_eq : w = [ta] ++ tbPow k ++ [ta, tb] ++ taPow (k - 1) := by
          rw [show w = [ta, tb] ++ rest by simp [w, hr_eq], hrest',
            show [ta, tb] = [ta] ++ [tb] from rfl, List.append_assoc, List.append_assoc,
            ← List.append_assoc [tb] (tbPow (k - 1)), htb_add]
          simp [List.append_assoc]
        rw [hw_eq, List.reverse_append, List.reverse_append, List.reverse_append, reverse_taPow,
          reverse_tbPow, show (k + 1) - 2 = k - 1 by omega, show taPow 1 = [ta] from rfl,
          show tbPow 1 = [tb] from rfl, tbPow_zero]
        simp [List.append_assoc]
      rw [← List.card_kSpectrum_reverse, hw_rev]
      exact lemhelp3_two (by omega) (by omega) rfl le_rfl
  · rw [equivUpToRevFlip_e4_iff] at hw'
    rcases hw' with hw' | hw' | hw' | hw'
    · have hrest : rest = taPow (k - r₁) ++ tbPow k ++ [ta] := by
        simpa [show (k - 1) - (r₁ - 1) = k - r₁ by omega, List.append_assoc] using
          taPow_prefix_cancel (by omega : r₁ - 1 ≤ k - 1) (by simpa [List.append_assoc] using hw')
      have hw_eq : w = taPow r₁ ++ [tb] ++ taPow (k - r₁) ++ tbPow k ++ [ta] := by
        simp [w, hrest, List.append_assoc]
      rw [hw_eq]
      exact card_kSpectrum_case5_ge hk hr1 (by omega) (by omega)
    · by_cases hr_eq1 : r₁ = 1
      · have hrest : rest = [ta] ++ tbPow k ++ taPow (k - 1) := by
          simpa [hr_eq1] using hw'
        have hw_rev : w.reverse = taPow ((k + 1) - 2) ++ tbPow k ++ taPow 1 ++ tbPow 1 ++
            taPow 1 ++ tbPow 0 := by
          have hw_eq : w = [ta, tb, ta] ++ tbPow k ++ taPow (k - 1) := by
            simp [w, hr_eq1, hrest, List.append_assoc]
          rw [hw_eq, List.reverse_append, List.reverse_append, reverse_taPow, reverse_tbPow,
            show (k + 1) - 2 = k - 1 by omega, show taPow 1 = [ta] from rfl,
            show tbPow 1 = [tb] from rfl, tbPow_zero]
          simp [List.append_assoc]
        rw [← List.card_kSpectrum_reverse, hw_rev]
        exact lemhelp3_two (by omega) (by omega) rfl (by omega)
      · have hr_eq2 : r₁ = 2 := by
          by_contra hne2
          have hr3 : 3 ≤ r₁ := by omega
          rw [show r₁ - 1 = (r₁ - 3) + 2 by omega, taPow_succ, taPow_succ,
            List.cons_append, List.cons_append, show ([ta] : List Bool) ++ tbPow k ++
              taPow (k - 1) = ta :: (tbPow k ++ taPow (k - 1)) from rfl] at hw'
          have h2 := (List.cons.inj hw').2
          rw [show k = (k - 1) + 1 by omega, tbPow_succ, List.cons_append] at h2
          exact ta_ne_tb (List.cons.inj h2).1
        have hrest : rest = tbPow k ++ taPow (k - 1) := by
          have hw'' : [ta] ++ rest = [ta] ++ (tbPow k ++ taPow (k - 1)) := by
            simpa [hr_eq2, List.append_assoc] using hw'
          exact List.append_cancel_left hw''
        have hw_rev : w.reverse = taPow ((k + 1) - 2) ++ tbPow (k + 1) ++ taPow 2 := by
          have hw_eq : w = [ta, ta, tb] ++ tbPow k ++ taPow (k - 1) := by
            simp [w, hr_eq2, hrest, List.append_assoc]
          rw [hw_eq, List.reverse_append, List.reverse_append, reverse_taPow, reverse_tbPow,
            show (k + 1) - 2 = k - 1 by omega, show taPow 2 = [ta, ta] from rfl,
            show tbPow (k + 1) = tbPow k ++ [tb] from (tbPow_append_singleton k).symm]
          simp [List.append_assoc]
        rw [← List.card_kSpectrum_reverse, hw_rev, gensquares_one (k := k + 1) (i := 2) (by omega)]
        omega
    · have htbk : tbPow (k - 1) = tb :: tbPow (k - 2) := by
        rw [show k - 1 = (k - 2) + 1 by omega, tbPow_succ]
      have htb : taPow (r₁ - 1) ++ rest = tb :: (tbPow (k - 2) ++ taPow k ++ [tb]) := by
        rw [hw', htbk, List.cons_append, List.cons_append]
      obtain ⟨hr0, hrest⟩ := taPow_append_eq_tb_cons_eq_zero htb
      have hr_eq : r₁ = 1 := by omega
      have hrest' : rest = tbPow (k - 1) ++ taPow k ++ [tb] := by
        rw [hrest, ← List.cons_append, ← List.cons_append, ← htbk]
      have htb_add : [tb] ++ tbPow (k - 1) = tbPow k := by
        rw [show [tb] = tbPow 1 from rfl, ← tbPow_add, show 1 + (k - 1) = k by omega]
      have hw_eq : w = [ta] ++ tbPow k ++ taPow k ++ [tb] := by
        rw [show w = [ta] ++ ([tb] ++ rest) by simp [w, hr_eq], hrest']
        simp only [List.append_assoc]
        rw [← List.append_assoc [tb] (tbPow (k - 1)), htb_add]
      rw [hw_eq]
      exact card_kSpectrum_case7_ge hk
    · have htb : taPow (r₁ - 1) ++ rest = tb :: (taPow k ++ tbPow (k - 1)) := by
        simpa [List.append_assoc] using hw'
      obtain ⟨hr0, hrest⟩ := taPow_append_eq_tb_cons_eq_zero htb
      have hr_eq : r₁ = 1 := by omega
      let w_rf := (flipWord w).reverse
      have hcard : (w.kSpectrum (k + 1)).card = (w_rf.kSpectrum (k + 1)).card :=
        card_kSpectrum_eq_of_equivUpToRevFlip (Or.inr (Or.inr (Or.inr rfl))) (k + 1)
      have hwrf : w_rf = taPow ((k + 1) - 2) ++ tbPow k ++ taPow 2 ++ tbPow 1 ++ taPow 0 ++
          tbPow 0 := by
        dsimp only [w_rf]
        have hflip : flipWord w = [tb, ta, ta] ++ tbPow k ++ taPow (k - 1) := by
          simp [w, hr_eq, hrest, List.append_assoc]
        rw [hflip, List.reverse_append, List.reverse_append, reverse_taPow, reverse_tbPow,
          show (k + 1) - 2 = k - 1 by omega, show taPow 2 = [ta, ta] from rfl,
          show tbPow 1 = [tb] from rfl, taPow_zero, tbPow_zero]
        simp [List.append_assoc]
      rw [hcard, hwrf]
      exact lemhelp3_two (by omega) (by omega) rfl (by omega)

/-- Unified inductive lower bound: for every $k \ge 4$, any strictly balanced word $w$ of
length $2k$ outside the eight extremal words $\mathtt{a}^k\mathtt{b}^k$,
$\mathtt{b}^k\mathtt{a}^k$, and the reversal/renaming orbits of
$\mathtt{a}^{k-1}\mathtt{b}\mathtt{a}\mathtt{b}^{k-1}$ and
$\mathtt{a}^{k-1}\mathtt{b}^k\mathtt{a}$ has $k$-spectrum of cardinality at least $3k - 3$. -/
theorem card_kSpectrum_ge_three_mul_sub_three_of_not_exceptional {k : ℕ} {w : List Bool}
    (hk : 4 ≤ k) (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k)
    (hne1 : w ≠ taPow k ++ tbPow k) (hne2 : w ≠ tbPow k ++ taPow k)
    (hne3 : ¬ EquivUpToRevFlip (taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1)) w)
    (hne4 : ¬ EquivUpToRevFlip (taPow (k - 1) ++ tbPow k ++ [ta]) w) :
    3 * k - 3 ≤ (w.kSpectrum k).card := by
  induction k, hk using Nat.le_induction generalizing w with
  | base =>
    have hge := card_kSpectrum_ge_two_mul_add_one (by omega) hw hlen hne1 hne2 hne3 hne4
    omega
  | succ k hk ih =>
    have hwne : w ≠ [] := fun h ↦ by simp [h] at hlen
    obtain ⟨w', heqv, hhead⟩ := equivUpToRevFlip_starts_ta hwne
    have hcard : (w.kSpectrum (k + 1)).card = (w'.kSpectrum (k + 1)).card :=
      card_kSpectrum_eq_of_equivUpToRevFlip heqv (k + 1)
    have hw' : isStrictlyBalanced w' := (isStrictlyBalanced_of_equivUpToRevFlip heqv).mpr hw
    have hlen' : w'.length = 2 * (k + 1) := (length_of_equivUpToRevFlip heqv).trans hlen
    have ⟨hca', hcb'⟩ := counts_of_isStrictlyBalanced_length hw' hlen'
    have hne1' : w' ≠ taPow (k + 1) ++ tbPow (k + 1) := fun h ↦ by
      rcases equivUpToRevFlip_twoBlock_iff.mp (equivUpToRevFlip_symm (h ▸ heqv)) with h0 | h0
      · exact hne1 h0
      · exact hne2 h0
    have hne3' : ¬ EquivUpToRevFlip (taPow k ++ [tb, ta] ++ tbPow k) w' :=
      fun h ↦ hne3 (by simpa using equivUpToRevFlip_trans h (equivUpToRevFlip_symm heqv))
    have hne4' : ¬ EquivUpToRevFlip (taPow k ++ tbPow (k + 1) ++ [ta]) w' :=
      fun h ↦ hne4 (by simpa using equivUpToRevFlip_trans h (equivUpToRevFlip_symm heqv))
    rw [hcard]
    obtain ⟨r₁, rest, hr1, hrc, hw'_split⟩ := split_leading_ta w' hhead (by omega)
    have hxa : rest.count ta = k + 1 - r₁ := by
      have hc := congrArg (List.count ta) hw'_split
      simp only [List.count_append, count_ta_taPow, List.count_cons_of_ne tb_ne_ta,
        List.count_nil, hca'] at hc
      omega
    have hxb : rest.count tb = k := by
      have hc := congrArg (List.count tb) hw'_split
      simp only [List.count_append, count_tb_taPow, List.count_cons_self, List.count_nil,
        hcb'] at hc
      omega
    by_cases hrk1 : r₁ = k + 1
    · subst hrk1
      have hrest0 : rest = tbPow k := List.eq_replicate_iff.mpr
        ⟨by rw [← count_ta_add_count_tb rest, hxa, hxb]; omega, fun c hc ↦ by
          rcases eq_ta_or_tb c with rfl | rfl
          · have := List.count_pos_iff.mpr hc; omega
          · rfl⟩
      exfalso; apply hne1'
      rw [hw'_split, hrest0]
      have htb : [tb] ++ tbPow k = tbPow (k + 1) := by
        rw [show [tb] = tbPow 1 from rfl, ← tbPow_add, Nat.add_comm]
      simp [List.append_assoc, htb]
    · by_cases hrk : r₁ = k
      · subst r₁
        obtain ⟨p, q, hpq, hrest⟩ := split_single_ta rest (by omega)
        have hpq' : p + q = k := hpq.trans hxb
        let i := p + 1
        have hw'_eq : w' = taPow ((k + 1) - 1) ++ tbPow i ++ [ta] ++ tbPow (k + 1 - i) := by
          rw [hw'_split, hrest, show tbPow i = [tb] ++ tbPow p from by
            rw [show i = 1 + p by omega, tbPow_add]; rfl, show q = k + 1 - i by omega,
            show (k + 1) - 1 = k by omega]
          simp [List.append_assoc]
        rw [hw'_eq, gensquares_helper_alt (by omega) (by omega)]
        by_cases hi1 : i = 1
        · exfalso; apply hne3'; rw [hw'_eq, hi1]
          simp [tbPow_def, show (k + 1) - 1 = k by omega, List.append_assoc, equivUpToRevFlip_refl]
        · by_cases hitop : i = k + 1
          · exfalso; apply hne4'; rw [hw'_eq, hitop]
            simp [show (k + 1) - 1 = k by omega, List.append_assoc, equivUpToRevFlip_refl]
          · have hmul : 2 * k ≤ i * (k + 1 + 1 - i) := by
              have hpos : 0 ≤ ((i : ℤ) - 2) * ((k : ℤ) - i) := mul_nonneg (by omega) (by omega)
              zify [show i ≤ k + 1 + 1 by omega] at hpos ⊢
              nlinarith
            omega
      · by_cases hrk_sub : r₁ = k - 1
        · subst r₁
          obtain ⟨p₁, y₁, hy1⟩ := split_first_ta_in_word rest (by omega)
          have hy1a : y₁.count ta = 1 := by
            have hc := congrArg (List.count ta) hy1
            simp only [List.count_append, count_ta_tbPow, List.count_cons_self,
              List.count_nil, hxa] at hc
            omega
          obtain ⟨s₂, s₃, hs23, hy1_split⟩ := split_single_ta y₁ hy1a
          have hw'_eq : w' = taPow ((k + 1) - 2) ++ tbPow (p₁ + 1) ++ taPow 1 ++ tbPow s₂ ++
              taPow 1 ++ tbPow s₃ := by
            rw [hw'_split, hy1, hy1_split, show (k + 1) - 2 = k - 1 by omega,
              show taPow 1 = [ta] from rfl, show tbPow (p₁ + 1) = tb :: tbPow p₁ from rfl]
            simp [List.append_assoc]
          have hs_sum : (p₁ + 1) + s₂ + s₃ = k + 1 := by
            have hc := congrArg (List.count tb) hw'_eq
            simp only [hcb', List.count_append, count_tb_taPow, count_tb_tbPow] at hc
            omega
          rw [hw'_eq]
          exact lemhelp3_two (by omega) hs_sum rfl (by omega)
        · have hrk2 : r₁ ≤ k - 2 := by omega
          rw [hw'_split]
          set w'' := taPow (r₁ - 1) ++ rest
          have hstep := card_kSpectrum_succ_ge_add_four_of_split hk hr1 hrk2 hxa hxb
          change (w''.kSpectrum k).card + 4 ≤
            ((taPow r₁ ++ [tb] ++ rest).kSpectrum (k + 1)).card at hstep
          by_cases hex : w'' = taPow k ++ tbPow k ∨ w'' = tbPow k ++ taPow k ∨
              EquivUpToRevFlip (taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1)) w'' ∨
              EquivUpToRevFlip (taPow (k - 1) ++ tbPow k ++ [ta]) w''
          · exact card_kSpectrum_succ_of_exceptional hk hr1 hrk2 (hw'_split ▸ hne4') hex
          · push Not at hex
            have hw''_ta : w''.count ta = k := by
              simp only [w'', List.count_append, count_ta_taPow, hxa]
              omega
            have hw''_bal : isStrictlyBalanced w'' := by
              rw [isStrictlyBalanced_def, hw''_ta]
              simp only [w'', List.count_append, count_tb_taPow, hxb, Nat.zero_add]
            have hw''_len : w''.length = 2 * k := by
              rw [length_of_isStrictlyBalanced hw''_bal, hw''_ta]
            have hih := ih hw''_bal hw''_len hex.1 hex.2.1 hex.2.2.1 hex.2.2.2
            omega

/-- Concatenation of alternating $\mathtt{a}$-blocks and $\mathtt{b}$-blocks:
$\mathtt{a}^{r_0}\mathtt{b}^{s_0}\cdots\mathtt{a}^{r_{n-1}}\mathtt{b}^{s_{n-1}}$. -/
@[expose] def altBlocksWord {n : ℕ} (r s : Fin n → ℕ) : List Bool :=
  (List.ofFn fun i : Fin n ↦ taPow (r i) ++ tbPow (s i)).flatten

lemma altBlocksWord_def {n : ℕ} (r s : Fin n → ℕ) :
    altBlocksWord r s = (List.ofFn fun i : Fin n ↦ taPow (r i) ++ tbPow (s i)).flatten :=
  rfl

@[simp] lemma altBlocksWord_zero (r s : Fin 0 → ℕ) : altBlocksWord r s = [] := rfl

lemma altBlocksWord_succ {n : ℕ} (r s : Fin (n + 1) → ℕ) :
    altBlocksWord r s =
      taPow (r 0) ++ tbPow (s 0) ++ altBlocksWord (fun i ↦ r i.succ) (fun i ↦ s i.succ) := by
  rw [altBlocksWord_def, List.ofFn_succ, List.flatten_cons, ← altBlocksWord_def]

lemma altBlocksWord_succ_last {n : ℕ} (r s : Fin (n + 1) → ℕ) :
    altBlocksWord r s =
      altBlocksWord (fun i ↦ r i.castSucc) (fun i ↦ s i.castSucc) ++
        (taPow (r (Fin.last n)) ++ tbPow (s (Fin.last n))) := by
  rw [altBlocksWord_def, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    List.flatten_singleton, ← altBlocksWord_def]

@[simp, grind =] lemma count_ta_altBlocksWord {n : ℕ} (r s : Fin n → ℕ) :
    (altBlocksWord r s).count ta = ∑ i, r i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altBlocksWord_succ, List.count_append, List.count_append, count_ta_taPow,
      count_ta_tbPow, Nat.add_zero, ih, Fin.sum_univ_succ]

@[simp, grind =] lemma count_tb_altBlocksWord {n : ℕ} (r s : Fin n → ℕ) :
    (altBlocksWord r s).count tb = ∑ i, s i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altBlocksWord_succ, List.count_append, List.count_append, count_tb_taPow,
      count_tb_tbPow, Nat.zero_add, ih, Fin.sum_univ_succ]

@[simp, grind =] lemma length_altBlocksWord {n : ℕ} (r s : Fin n → ℕ) :
    (altBlocksWord r s).length = ∑ i, (r i + s i) := by
  have h := count_ta_add_count_tb (altBlocksWord r s)
  rw [count_ta_altBlocksWord, count_tb_altBlocksWord, ← Finset.sum_add_distrib] at h
  exact h.symm

lemma isStrictlyBalanced_altBlocksWord {n : ℕ} {r s : Fin n → ℕ}
    (hsum : ∑ i, r i = ∑ i, s i) : isStrictlyBalanced (altBlocksWord r s) := by
  rw [isStrictlyBalanced_def, count_ta_altBlocksWord, count_tb_altBlocksWord, hsum]

/-- Third item of the helper lower-bound lemma: any alternating block concatenation
$\mathtt{a}^{r_0}\mathtt{b}^{s_0}\cdots\mathtt{a}^{r_{n-1}}\mathtt{b}^{s_{n-1}}$ with
$r_i, s_i \ge 1$, $r_0 \le k - 3$, and $\sum r_i = \sum s_i = k$ ($k \ge 4$) has $k$-spectrum of
cardinality at least $3k - 3$. -/
theorem lemhelp3_three {k n : ℕ} [NeZero n] {r s : Fin n → ℕ}
    (hk : 4 ≤ k) (hr1 : ∀ i, 1 ≤ r i) (hs1 : ∀ i, 1 ≤ s i)
    (hr0 : r 0 ≤ k - 3) (hsum_r : ∑ i, r i = k) (hsum_s : ∑ i, s i = k) :
    3 * k - 3 ≤ ((altBlocksWord r s).kSpectrum k).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  set w := altBlocksWord r s
  have hw_bal : isStrictlyBalanced w := isStrictlyBalanced_altBlocksWord (hsum_r.trans hsum_s.symm)
  have hw_len : w.length = 2 * k := by
    have h := length_of_isStrictlyBalanced hw_bal
    rwa [count_ta_altBlocksWord, hsum_r] at h
  have hw_prefix : ∃ y, w = taPow (r 0) ++ tb :: y := by
    refine ⟨tbPow (s 0 - 1) ++ altBlocksWord (fun i ↦ r i.succ) (fun i ↦ s i.succ), ?_⟩
    rw [show w = altBlocksWord r s from rfl, altBlocksWord_succ,
      show s 0 = (s 0 - 1) + 1 by have := hs1 0; omega, tbPow_succ]
    simp [List.append_assoc]
  obtain ⟨y, hy⟩ := hw_prefix
  have hhead : w.head? = some ta := by
    rw [hy, show r 0 = (r 0 - 1) + 1 by have := hr1 0; omega, taPow_succ]
    rfl
  have hlast : w.getLast? = some tb := by
    have hlast_s := hs1 (Fin.last m)
    rw [show w = altBlocksWord r s from rfl, altBlocksWord_succ_last,
      show s (Fin.last m) = (s (Fin.last m) - 1) + 1 by omega, ← tbPow_append_singleton,
      ← List.append_assoc, ← List.append_assoc]
    exact getLast?_append_singleton _ tb
  have hget_tb : w[r 0]? = some tb := by
    rw [hy, List.getElem?_append_right (by simp), length_taPow, Nat.sub_self]; rfl
  have hne1 : w ≠ taPow k ++ tbPow k := fun heq ↦ by
    have h1 := congrArg (fun l : List Bool ↦ l[r 0]?) heq
    have hlt : r 0 < (taPow k).length := by simp; omega
    have h2 : (taPow k ++ tbPow k)[r 0]? = some ta := by
      rw [List.getElem?_append_left hlt, taPow_def, List.getElem?_replicate,
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (by omega)))]
    rw [hget_tb, h2, Option.some.injEq] at h1
    exact tb_ne_ta h1
  have hne2 : w ≠ tbPow k ++ taPow k := fun heq ↦ by
    have h1 := congrArg List.head? heq
    rw [hhead, show k = (k - 1) + 1 by omega, tbPow_succ, List.cons_append] at h1
    exact ta_ne_tb (Option.some.inj h1)
  have hne3 : ¬ EquivUpToRevFlip (taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1)) w := by
    rw [equivUpToRevFlip_e3_iff]
    rintro (heq | heq)
    · have h1 := congrArg (fun l : List Bool ↦ l[r 0]?) heq
      have hlt : r 0 < (taPow (k - 1)).length := by simp; omega
      have h2 : (taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1))[r 0]? = some ta := by
        rw [List.append_assoc, List.getElem?_append_left hlt, taPow_def, List.getElem?_replicate,
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (by omega)))]
      rw [hget_tb, h2, Option.some.injEq] at h1
      exact tb_ne_ta h1
    · have h1 := congrArg List.head? heq
      rw [hhead, show k - 1 = (k - 2) + 1 by omega, tbPow_succ, List.cons_append,
        List.cons_append] at h1
      exact ta_ne_tb (Option.some.inj h1)
  have hne4 : ¬ EquivUpToRevFlip (taPow (k - 1) ++ tbPow k ++ [ta]) w := by
    rw [equivUpToRevFlip_e4_iff]
    rintro (heq | heq | heq | heq)
    · have h1 := congrArg (fun l : List Bool ↦ l[r 0]?) heq
      have hlt : r 0 < (taPow (k - 1)).length := by simp; omega
      have h2 : (taPow (k - 1) ++ tbPow k ++ [ta])[r 0]? = some ta := by
        rw [List.append_assoc, List.getElem?_append_left hlt, taPow_def, List.getElem?_replicate,
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (by omega)))]
      rw [hget_tb, h2, Option.some.injEq] at h1
      exact tb_ne_ta h1
    · have h1 := congrArg List.getLast? heq
      rw [hlast, show k - 1 = (k - 2) + 1 by omega, ← taPow_append_singleton,
        ← List.append_assoc, getLast?_append_singleton] at h1
      exact tb_ne_ta (Option.some.inj h1)
    · have h1 := congrArg List.head? heq
      rw [hhead, show k - 1 = (k - 2) + 1 by omega, tbPow_succ, List.cons_append,
        List.cons_append] at h1
      exact ta_ne_tb (Option.some.inj h1)
    · have h1 := congrArg List.head? heq
      rw [hhead, show [tb] = tb :: ([] : List Bool) from rfl, List.cons_append,
        List.cons_append] at h1
      exact ta_ne_tb (Option.some.inj h1)
  exact card_kSpectrum_ge_three_mul_sub_three_of_not_exceptional hk hw_bal hw_len
    hne1 hne2 hne3 hne4

end LemHelp3

section SecondGapAndSquares

/-- Range formulation of the second spectrum gap: for $k \ge 5$, no strictly balanced word of
length $2k$ has $k$-spectrum cardinality in $[2k + 1, 3k - 4]$. -/
theorem card_kSpectrum_not_between_two_mul_and_three_mul_sub_four {k : ℕ} {w : List Bool}
    (hk : 5 ≤ k) (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k) :
    ¬ (2 * k + 1 ≤ (w.kSpectrum k).card ∧ (w.kSpectrum k).card ≤ 3 * k - 4) := by
  rintro ⟨hlo, hhi⟩
  have hne1 : w ≠ taPow k ++ tbPow k := fun h ↦ by
    subst h
    rw [card_kSpectrum_taPow_append_tbPow le_rfl le_rfl] at hlo
    omega
  have hne2 : w ≠ tbPow k ++ taPow k := fun h ↦ by
    subst h
    rw [card_kSpectrum_tbPow_append_taPow le_rfl le_rfl] at hlo
    omega
  have hne3 : ¬ EquivUpToRevFlip (taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1)) w := fun h ↦ by
    rw [← card_kSpectrum_eq_of_equivUpToRevFlip h k,
      card_kSpectrum_taPow_pred_tb_ta_tbPow_pred (by omega)] at hlo
    omega
  have hne4 : ¬ EquivUpToRevFlip (taPow (k - 1) ++ tbPow k ++ [ta]) w := fun h ↦ by
    rw [← card_kSpectrum_eq_of_equivUpToRevFlip h k,
      card_kSpectrum_taPow_pred_tbPow_ta (by omega)] at hlo
    omega
  have hge := card_kSpectrum_ge_three_mul_sub_three_of_not_exceptional (by omega) hw hlen
    hne1 hne2 hne3 hne4
  omega

/-- Second spectrum gap: for $k \ge 5$ and $1 \le i \le k - 4$, there is no strictly balanced
word of length $2k$ whose $k$-spectrum has cardinality $2k + i$. -/
theorem second_gap {k i : ℕ} (hk : 5 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ k - 4) :
    ¬ ∃ w : List Bool, isStrictlyBalanced w ∧ w.length = 2 * k ∧
      (w.kSpectrum k).card = 2 * k + i := by
  rintro ⟨w, hw, hlen, hcard⟩
  exact card_kSpectrum_not_between_two_mul_and_three_mul_sub_four hk hw hlen
    ⟨by omega, by omega⟩

/-- Exact square cardinality for $\mathtt{a}^m\mathtt{b}^{2m}\mathtt{a}^m$: for $1 \le m$, its
$(2m)$-spectrum has cardinality $(m + 1)^2$. -/
theorem card_kSpectrum_half_taPow_tbPow_taPow {m : ℕ} (hm : 1 ≤ m) :
    ((taPow m ++ tbPow (2 * m) ++ taPow m).kSpectrum (2 * m)).card = (m + 1) ^ 2 := by
  have h := gensquares_one_product (k := 2 * m) (i := m) (by omega)
  rw [show 2 * m - m = m by omega] at h
  rw [h]
  ring

/-- Every square integer $n^2 \ge 4$ occurs as the $k$-spectrum cardinality of a strictly balanced
word of length $2k$. -/
theorem exists_strictlyBalanced_kSpectrum_card_sq {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℕ, ∃ w : List Bool, isStrictlyBalanced w ∧ w.length = 2 * k ∧
      (w.kSpectrum k).card = n ^ 2 := by
  let m := n - 1
  refine ⟨2 * m, taPow m ++ tbPow (2 * m) ++ taPow m, ?_, ?_, ?_⟩
  · simp [isStrictlyBalanced_def]; omega
  · simp; omega
  · rw [card_kSpectrum_half_taPow_tbPow_taPow (by omega), show m + 1 = n by omega]

end SecondGapAndSquares

end Papers.arxiv_1904_09125

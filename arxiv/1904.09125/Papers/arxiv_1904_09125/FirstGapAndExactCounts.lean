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

public import Papers.arxiv_1904_09125.CBalancedLowerBounds
public import Papers.arxiv_1904_09125.ExactCounts
public import Papers.arxiv_1904_09125.MaxSpectrumGap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# The First Spectrum Gap and $3$-Spectrum Classification for Weakly-$0$-Balanced Words

This module formalizes the characterization of weakly-$0$-balanced words of length $2k$
($\Sigma_{\mathrm{wzb}}^{2k}$, represented by `isStrictlyBalanced`) with $k$-spectrum cardinality
$2k$ together with the first gap $\{k + 2, \dots, 2k - 1\}$ (Theorem 15), and the complete
classification of possible $3$-spectrum cardinalities $\{4, 6, 7, 8\}$ for weakly-$0$-balanced
words of length $6$ from Section 4 (`strictly.tex:6-12, 203-344`) of `arXiv:1904.09125v2`. All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_09125.card_kSpectrum_taPow_pred_tb_ta_tbPow_pred`,
  `Papers.arxiv_1904_09125.card_kSpectrum_taPow_pred_tbPow_ta`: exact $k$-spectrum size $2k$
  for $\mathtt{a}^{k-1}\mathtt{b}\mathtt{a}\mathtt{b}^{k-1}$ and
  $\mathtt{a}^{k-1}\mathtt{b}^k\mathtt{a}$.
- `Papers.arxiv_1904_09125.card_kSpectrum_ge_two_mul_add_one`,
  `Papers.arxiv_1904_09125.lem2k_iff`, `Papers.arxiv_1904_09125.lem2k_first_gap`:
  classification of $|\mathrm{ScatFact}_k(w)| = 2k$ and nonexistence of spectra of size
  $2k - i$ for $1 \le i \le k - 2$ (Theorem 15).
- `Papers.arxiv_1904_09125.card_kSpectrum_three_mem`,
  `Papers.arxiv_1904_09125.kSpectrum_three_card_mem_iff`: realizable $3$-spectrum sizes
  $\{4, 6, 7, 8\}$ for weakly-$0$-balanced words of length $6$.

## Source correspondence

Corresponds to `strictly.tex:6-12, 203-344` of `arXiv:1904.09125v2`:
- `strictly.tex:212-220` (Theorem 15): `lem2k_iff`, `lem2k_first_gap`,
  `card_kSpectrum_ge_two_mul_add_one`, `card_kSpectrum_taPow_pred_tb_ta_tbPow_pred`,
  `card_kSpectrum_taPow_pred_tbPow_ta`
- `strictly.tex:6-12, 203-209, 335-336`: `card_kSpectrum_three_mem`, `kSpectrum_three_card_mem_iff`.

## Formalization notes

None in this module beyond the proof-case organization (`strictly.tex:245-333`), which here routes
the $\ell = 1$ and $2 \le \ell \le k - 2$ cases directly via
`card_kSpectrum_ge_add_three_of_strictlyBalanced` and bucketed subword counts.
(See `## Formalization Notes` in `README.md`.)
-/

public section

namespace Papers.arxiv_1904_09125

open scoped List

section FirstGapHelpers

private lemma beq_ta_tb : (ta == tb) = false := rfl
private lemma beq_tb_tb : (tb == tb) = true := rfl

private lemma tbPow_append_ta_cons_inj :
    ∀ {s₁ s₂ : ℕ} {l₁ l₂ : List Bool},
      tbPow s₁ ++ ta :: l₁ = tbPow s₂ ++ ta :: l₂ → s₁ = s₂ ∧ l₁ = l₂
  | 0, 0, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | 0, _ + 1, _, _, h => (ta_ne_tb (List.cons.inj h).1).elim
  | _ + 1, 0, _, _, h => (tb_ne_ta (List.cons.inj h).1).elim
  | _ + 1, _ + 1, _, _, h => by
    obtain ⟨hs, hl⟩ := tbPow_append_ta_cons_inj (List.cons.inj h).2
    exact ⟨congrArg Nat.succ hs, hl⟩

private lemma sublist_taPow_le {a b : ℕ} (h : a ≤ b) : taPow a <+ taPow b := by
  rw [taPow_def, taPow_def, List.replicate_sublist_replicate]; exact h

private lemma sublist_tbPow_le {a b : ℕ} (h : a ≤ b) : tbPow a <+ tbPow b := by
  rw [tbPow_def, tbPow_def, List.replicate_sublist_replicate]; exact h

private lemma dropWhile_tb_tbPow_append_ta_cons (s : ℕ) (xs : List Bool) :
    (tbPow s ++ ta :: xs).dropWhile (· == tb) = ta :: xs := by
  induction s with
  | zero => rw [tbPow_zero, List.nil_append, List.dropWhile_cons, beq_ta_tb]; rfl
  | succ _ ih => rw [tbPow_succ, List.cons_append, List.dropWhile_cons, beq_tb_tb]; exact ih

private lemma dropWhile_tb_append_ta_cons (p q : List Bool) :
    (p ++ ta :: q).dropWhile (· == tb) = p.dropWhile (· == tb) ++ ta :: q := by
  induction p with
  | nil =>
    rw [List.nil_append, List.dropWhile_nil, List.nil_append, List.dropWhile_cons, beq_ta_tb]; rfl
  | cons x _ ih =>
    rcases eq_ta_or_tb x with rfl | rfl
    · rw [List.cons_append, List.dropWhile_cons, beq_ta_tb, List.dropWhile_cons, beq_ta_tb]; rfl
    · rw [List.cons_append, List.dropWhile_cons, beq_tb_tb, List.dropWhile_cons, beq_tb_tb]
      exact ih

private lemma card_biUnion_of_tag {n : ℕ} (F : Fin n → Finset (List Bool))
    (tag : List Bool → ℕ) (htag : ∀ i : Fin n, ∀ u ∈ F i, tag u = i.1) :
    (Finset.univ.biUnion F).card = ∑ i : Fin n, (F i).card := by
  refine Finset.card_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun u hui huj ↦ ?_
  exact hij (Fin.ext ((htag i u hui).symm.trans (htag j u huj)))

private lemma equivUpToRevFlip_twoBlock_iff {k : ℕ} {w : List Bool} :
    EquivUpToRevFlip (taPow k ++ tbPow k) w ↔
      w = taPow k ++ tbPow k ∨ w = tbPow k ++ taPow k := by
  simp only [equivUpToRevFlip_def, List.reverse_append, reverse_taPow, reverse_tbPow,
    flipWord_append, flipWord_taPow, flipWord_tbPow]
  tauto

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

private lemma split_first_tb_before_ta :
    ∀ (x : List Bool) {m k : ℕ}, x.count ta = m → x.count tb = k → x ≠ taPow m ++ tbPow k →
      ∃ p₀ : ℕ, ∃ x₁ : List Bool, p₀ < m ∧ x = taPow p₀ ++ [tb] ++ x₁
  | [], m, k, ha, hb, hne => by
    simp only [List.count_nil] at ha hb; subst ha hb; exact (hne rfl).elim
  | a :: xs, m, k, ha, hb, hne => by
    rcases eq_ta_or_tb a with rfl | rfl
    · have hm1 : 1 ≤ m := by simp only [List.count_cons_self] at ha; omega
      have ha' : xs.count ta = m - 1 := by simp only [List.count_cons_self] at ha; omega
      have hb' : xs.count tb = k := by simpa [List.count_cons_of_ne ta_ne_tb] using hb
      have hne' : xs ≠ taPow (m - 1) ++ tbPow k := fun h ↦ hne (by
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); subst hm'; simp [h])
      obtain ⟨p₀, x₁, hp₀, hx⟩ := split_first_tb_before_ta xs ha' hb' hne'
      exact ⟨p₀ + 1, x₁, by omega, by rw [taPow_succ, List.cons_append, List.cons_append, ← hx]⟩
    · have hne0 : m ≠ 0 := fun hm0 ↦ hne (by
        subst hm0
        have hx_tb : xs = tbPow xs.length := List.eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ by
          rcases eq_ta_or_tb c with rfl | rfl
          · have := List.count_pos_iff.mpr hc
            simp only [List.count_cons_of_ne tb_ne_ta] at ha; omega
          · rfl⟩
        rw [List.count_cons_self, hx_tb, count_tb_tbPow] at hb
        rw [taPow_zero, List.nil_append, ← hb, tbPow_succ]; exact congrArg (tb :: ·) hx_tb)
      exact ⟨0, xs, Nat.pos_of_ne_zero hne0, rfl⟩

private lemma split_first_ta_in_word :
    ∀ (x : List Bool), 1 ≤ x.count ta → ∃ d : ℕ, ∃ z : List Bool, x = tbPow d ++ [ta] ++ z
  | [], h => by simp at h
  | a :: xs, h => by
    rcases eq_ta_or_tb a with rfl | rfl
    · exact ⟨0, xs, rfl⟩
    · have h' : 1 ≤ xs.count ta := by simpa [List.count_cons_of_ne tb_ne_ta] using h
      obtain ⟨d, z, hx⟩ := split_first_ta_in_word xs h'
      exact ⟨d + 1, z, by rw [tbPow_succ, List.cons_append, List.cons_append, ← hx]⟩

private lemma split_ta_before_tb :
    ∀ (x : List Bool) {m k : ℕ}, x.count ta = m → x.count tb = k → x ≠ tbPow k ++ taPow m →
      ∃ u v : List Bool, x = u ++ [ta] ++ v ∧ 1 ≤ v.count tb
  | [], m, k, ha, hb, hne => by
    simp only [List.count_nil] at ha hb; subst ha hb; exact (hne rfl).elim
  | a :: xs, m, k, ha, hb, hne => by
    rcases eq_ta_or_tb a with rfl | rfl
    · by_cases htb0 : xs.count tb = 0
      · have hxs_ta : xs = taPow xs.length := List.eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ by
          rcases eq_ta_or_tb c with rfl | rfl
          · rfl
          · have := List.count_pos_iff.mpr hc; omega⟩
        have hk0 : k = 0 := by rw [List.count_cons_of_ne ta_ne_tb, htb0] at hb; exact hb.symm
        rw [List.count_cons_self, hxs_ta, count_ta_taPow] at ha
        exact (hne (by
          rw [hk0, tbPow_zero, List.nil_append, ← ha, taPow_succ]
          exact congrArg (ta :: ·) hxs_ta)).elim
      · exact ⟨[], xs, rfl, Nat.pos_of_ne_zero htb0⟩
    · have ha' : xs.count ta = m := by simpa [List.count_cons_of_ne tb_ne_ta] using ha
      have hk1 : 1 ≤ k := by simp only [List.count_cons_self] at hb; omega
      have hb' : xs.count tb = k - 1 := by simp only [List.count_cons_self] at hb; omega
      have hne' : xs ≠ tbPow (k - 1) ++ taPow m := fun h ↦ hne (by
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); subst hk'; simp [h])
      obtain ⟨u, v, hx, hv⟩ := split_ta_before_tb xs ha' hb' hne'
      exact ⟨tb :: u, v, by simp [hx], hv⟩

private lemma exists_sublist_counts_full :
    ∀ (w : List Bool) (a b : ℕ), a ≤ w.count ta → b ≤ w.count tb →
      ∃ u : List Bool, u <+ w ∧ u.count ta = a ∧ u.count tb = b
  | [], a, b, ha, hb => by
    simp only [List.count_nil] at ha hb
    rw [show a = 0 by omega, show b = 0 by omega]; exact ⟨[], List.Sublist.refl [], rfl, rfl⟩
  | false :: xs, a, b, ha, hb => by
    have ha' : a ≤ xs.count ta + 1 := by
      rwa [show (false :: xs).count ta = xs.count ta + 1 from List.count_cons_self] at ha
    have hb' : b ≤ xs.count tb := by
      rwa [show (false :: xs).count tb = xs.count tb from List.count_cons_of_ne ta_ne_tb] at hb
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨u, hu, hua, hub⟩ := exists_sublist_counts_full xs 0 b (Nat.zero_le _) hb'
      exact ⟨u, hu.cons false, hua, hub⟩
    · obtain ⟨u, hu, hua, hub⟩ := exists_sublist_counts_full xs (a - 1) b (by omega) hb'
      exact ⟨ta :: u, hu.cons_cons false, by rw [List.count_cons_self, hua]; omega,
        by rwa [List.count_cons_of_ne ta_ne_tb]⟩
  | true :: xs, a, b, ha, hb => by
    have ha' : a ≤ xs.count ta := by
      rwa [show (true :: xs).count ta = xs.count ta from List.count_cons_of_ne tb_ne_ta] at ha
    have hb' : b ≤ xs.count tb + 1 := by
      rwa [show (true :: xs).count tb = xs.count tb + 1 from List.count_cons_self] at hb
    by_cases hb0 : b = 0
    · subst hb0
      obtain ⟨u, hu, hua, hub⟩ := exists_sublist_counts_full xs a 0 ha' (Nat.zero_le _)
      exact ⟨u, hu.cons true, hua, hub⟩
    · obtain ⟨u, hu, hua, hub⟩ := exists_sublist_counts_full xs a (b - 1) ha' (by omega)
      exact ⟨tb :: u, hu.cons_cons true, by rwa [List.count_cons_of_ne tb_ne_ta],
        by rw [List.count_cons_self, hub]; omega⟩

private lemma append_ta_cons_inj_of_count_ta :
    ∀ {p₁ p₂ q₁ q₂ : List Bool},
      p₁ ++ ta :: q₁ = p₂ ++ ta :: q₂ → p₁.count ta = p₂.count ta → p₁ = p₂ ∧ q₁ = q₂
  | [], [], _, _, h, _ => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, h, hc => by have := (List.cons.inj h).1; subst this; simp at hc
  | x :: _, [], _, _, h, hc => by have hx : x = ta := (List.cons.inj h).1; subst hx; simp at hc
  | x :: xs, y :: ys, _, _, h, hc => by
    obtain ⟨hxy, hrest⟩ := List.cons.inj h; subst hxy
    have hc' : xs.count ta = ys.count ta := by
      rcases eq_ta_or_tb x with rfl | rfl
      · simp only [List.count_cons_self] at hc; omega
      · simp only [List.count_cons_of_ne tb_ne_ta] at hc; exact hc
    obtain ⟨hp, hq⟩ := append_ta_cons_inj_of_count_ta hrest hc'
    exact ⟨congrArg (x :: ·) hp, hq⟩

private lemma two_sublists_of_starts_tb {y : List Bool} {A B a b : ℕ}
    (hhead : y.head? = some tb) (ha : y.count ta = A) (hb : y.count tb = B)
    (hne : y ≠ tbPow B ++ taPow A)
    (ha1 : 1 ≤ a) (haA : a ≤ A) (hb1 : 1 ≤ b) (hbB : b < B) :
    ∃ u₁ u₂ : List Bool, u₁ <+ y ∧ u₂ <+ y ∧
      u₁.count ta = a ∧ u₁.count tb = b ∧ u₂.count ta = a ∧ u₂.count tb = b ∧ u₁ ≠ u₂ := by
  obtain ⟨p₀, q₀, hy_split, hp₀_b, hq₀_b⟩ :
      ∃ p q : List Bool, y = p ++ ta :: q ∧ 1 ≤ p.count tb ∧ 1 ≤ q.count tb := by
    cases y with
    | nil => simp at hhead
    | cons c rest =>
      have hc : c = tb := by simpa using hhead
      subst hc
      have hB1 : 1 ≤ B := by rw [List.count_cons_self] at hb; omega
      have hrest_ne : rest ≠ tbPow (B - 1) ++ taPow A := fun h ↦ hne (by
        obtain ⟨B', hB'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0); subst hB'; simp [h])
      obtain ⟨u, v, hsplit, hv⟩ := split_ta_before_tb rest
        (by simpa [List.count_cons_of_ne tb_ne_ta] using ha)
        (by simp only [List.count_cons_self] at hb; omega) hrest_ne
      exact ⟨tb :: u, v, by simp [hsplit], by simp [List.count_cons_self], hv⟩
  have hsum_a : p₀.count ta + q₀.count ta + 1 = A := by
    have hca := congrArg (List.count ta) hy_split
    rw [ha, List.count_append, List.count_cons_self] at hca; omega
  have hsum_b : p₀.count tb + q₀.count tb = B := by
    have hcb := congrArg (List.count tb) hy_split
    rw [hb, List.count_append, List.count_cons_of_ne ta_ne_tb] at hcb; exact hcb.symm
  let a₁ := min (a - 1) (p₀.count ta)
  obtain ⟨p₀', hp₀'_sub, hp₀'_a, hp₀'_b⟩ :=
    exists_sublist_counts_full p₀ a₁ (p₀.count tb) (min_le_right _ _) le_rfl
  obtain ⟨q₀', hq₀'_sub, hq₀'_a, hq₀'_b⟩ :=
    exists_sublist_counts_full q₀ (a - 1 - a₁) (q₀.count tb) (by omega) le_rfl
  let y' := p₀' ++ ta :: q₀'
  have hy'_sub : y' <+ y := hy_split ▸ hp₀'_sub.append (hq₀'_sub.cons_cons ta)
  have hy'_a : y'.count ta = a := by
    simp only [y', List.count_append, List.count_cons_self, hp₀'_a, hq₀'_a]; omega
  have hy'_b : y'.count tb = B := by
    simp only [y', List.count_append, List.count_cons_of_ne ta_ne_tb, hp₀'_b, hq₀'_b]; omega
  have hy'_ne : y' ≠ tbPow B ++ taPow a := fun heq ↦ by
    have hdrop := congrArg (fun l ↦ l.dropWhile (· == tb)) heq
    have hright : (tbPow B ++ taPow a).dropWhile (· == tb) = taPow a := by
      obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      rw [ha', taPow_succ]; exact dropWhile_tb_tbPow_append_ta_cons B (taPow a')
    rw [dropWhile_tb_append_ta_cons p₀' q₀', hright] at hdrop
    have hcb := congrArg (List.count tb) hdrop
    simp only [List.count_append, List.count_cons_of_ne ta_ne_tb, count_tb_taPow, hq₀'_b] at hcb
    omega
  let x₁ := b - q₀'.count tb; let x₂ := x₁ + 1
  obtain ⟨p₁, hp₁_sub, hp₁_a, hp₁_b⟩ :=
    exists_sublist_counts_full p₀' (p₀'.count ta) x₁ le_rfl (by omega)
  obtain ⟨q₁, hq₁_sub, hq₁_a, hq₁_b⟩ :=
    exists_sublist_counts_full q₀' (q₀'.count ta) (b - x₁) le_rfl (by omega)
  obtain ⟨p₂, hp₂_sub, hp₂_a, hp₂_b⟩ :=
    exists_sublist_counts_full p₀' (p₀'.count ta) x₂ le_rfl (by omega)
  obtain ⟨q₂, hq₂_sub, hq₂_a, hq₂_b⟩ :=
    exists_sublist_counts_full q₀' (q₀'.count ta) (b - x₂) le_rfl (by omega)
  let u₁ := p₁ ++ ta :: q₁; let u₂ := p₂ ++ ta :: q₂
  have hsum_y' : p₀'.count ta + (q₀'.count ta + 1) = a := by
    simpa [y', List.count_append, List.count_cons_self] using hy'_a
  refine ⟨u₁, u₂, (hp₁_sub.append (hq₁_sub.cons_cons ta)).trans hy'_sub,
    (hp₂_sub.append (hq₂_sub.cons_cons ta)).trans hy'_sub,
    by simp [u₁, hp₁_a, hq₁_a]; omega, by simp [u₁, hp₁_b, hq₁_b]; omega,
    by simp [u₂, hp₂_a, hq₂_a]; omega, by simp [u₂, hp₂_b, hq₂_b]; omega, fun heq ↦ by
    obtain ⟨hp_eq, _⟩ := append_ta_cons_inj_of_count_ta heq (hp₁_a.trans hp₂_a.symm)
    have hcb := congrArg (List.count tb) hp_eq; rw [hp₁_b, hp₂_b] at hcb; omega⟩

private lemma card_kSpectrum_ge_of_ell_eq_one {k : ℕ} {w : List Bool}
    (hk : 4 ≤ k) (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k)
    (hhead : w = ta :: tb :: w.drop 2)
    (hne4 : ¬ EquivUpToRevFlip (taPow (k - 1) ++ tbPow k ++ [ta]) w) :
    2 * k + 1 ≤ (w.kSpectrum k).card := by
  set y := w.drop 2
  have ⟨hca, hcb⟩ := counts_of_isStrictlyBalanced_length hw hlen
  have hya : y.count ta = k - 1 := by
    have h := congrArg (List.count ta) hhead
    simp only [List.count_cons, beq_self_eq_true, tb_ne_ta, beq_iff_eq, ite_true, ite_false,
      hca] at h; omega
  have hyb : y.count tb = k - 1 := by
    have h := congrArg (List.count tb) hhead
    simp only [List.count_cons, beq_self_eq_true, ta_ne_tb, beq_iff_eq, ite_true, ite_false,
      hcb] at h; omega
  by_cases hy2 : y = tbPow (k - 1) ++ taPow (k - 1)
  · exfalso; apply hne4; refine Or.inr (Or.inl ?_)
    rw [hhead, hy2]
    have hrev : (taPow (k - 1) ++ tbPow k ++ [ta]).reverse = ta :: tbPow k ++ taPow (k - 1) := by
      simp [List.append_assoc]
    rw [hrev, show tbPow k = tb :: tbPow (k - 1) from by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hk', Nat.succ_sub_one, tbPow_succ]]; rfl
  · by_cases hy1 : y = taPow (k - 1) ++ tbPow (k - 1)
    · let w' := (flipWord w).reverse
      have h1 : w = [ta, tb] ++ (taPow (k - 1) ++ tbPow (k - 1)) := by rw [hhead, hy1]; rfl
      have hk1 : k - (k - 1) = 1 := by omega
      have hw'_eq : w' = taPow (k - 1) ++ tbPow (k - 1) ++ [ta] ++ tbPow (k - (k - 1)) := by
        dsimp only [w']; rw [hk1, tbPow_succ, tbPow_zero, h1]
        have hflip : flipWord ([ta, tb] ++ (taPow (k - 1) ++ tbPow (k - 1))) =
            [tb, ta] ++ (tbPow (k - 1) ++ taPow (k - 1)) := by
          simp
        rw [hflip, List.reverse_append, List.reverse_append, reverse_tbPow, reverse_taPow]
        simp [List.append_assoc]
      have hcard : (w.kSpectrum k).card = (w'.kSpectrum k).card :=
        card_kSpectrum_eq_of_equivUpToRevFlip (Or.inr (Or.inr (Or.inr rfl))) k
      rw [hcard, hw'_eq, gensquares_helper_alt (by omega) (by omega),
        show k + 1 - (k - 1) = 2 by omega]; omega
    · have hge_y := card_kSpectrum_ge_add_three_of_strictlyBalanced (k := k - 1) (by omega)
        (by rw [isStrictlyBalanced_def, hya, hyb])
        (by rw [← count_ta_add_count_tb y, hya, hyb]; omega) hy1 hy2
      let imgA : Finset (List Bool) := (y.kSpectrum (k - 1)).image (ta :: ·)
      let imgB : Finset (List Bool) := (y.kSpectrum (k - 1)).image (tb :: ·)
      have hsubA : imgA ⊆ w.kSpectrum k := fun u hu ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu; rw [List.mem_kSpectrum_iff] at hv ⊢
        exact ⟨hhead ▸ (hv.1.cons tb).cons_cons ta, by simp [hv.2]; omega⟩
      have hsubB : imgB ⊆ w.kSpectrum k := fun u hu ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu; rw [List.mem_kSpectrum_iff] at hv ⊢
        exact ⟨hhead ▸ (hv.1.cons_cons tb).cons ta, by simp [hv.2]; omega⟩
      have hdisj : Disjoint imgA imgB := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact tb_ne_ta (List.cons.inj heq).1
      have hle := Finset.card_le_card (Finset.union_subset hsubA hsubB)
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn (fun _ _ _ _ h ↦ (List.cons.inj h).2),
        Finset.card_image_of_injOn (fun _ _ _ _ h ↦ (List.cons.inj h).2)] at hle
      omega

private lemma three_count_ta_one_of_mid_ell {k ℓ : ℕ} {x : List Bool}
    (hk : 4 ≤ k) (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k - 2)
    (hxa : x.count ta = k - ℓ) (hxb : x.count tb = k - 1)
    (hne1 : x ≠ taPow (k - ℓ) ++ tbPow (k - 1))
    (hne2 : x ≠ tbPow (k - 1) ++ taPow (k - ℓ)) :
    ∃ a₁ a₂ a₃ : ℕ, a₁ < k ∧ a₂ < k ∧ a₃ < k ∧ a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      tbPow a₁ ++ [ta] ++ tbPow (k - 1 - a₁) ∈ (taPow ℓ ++ [tb] ++ x).kSpectrum k ∧
      tbPow a₂ ++ [ta] ++ tbPow (k - 1 - a₂) ∈ (taPow ℓ ++ [tb] ++ x).kSpectrum k ∧
      tbPow a₃ ++ [ta] ++ tbPow (k - 1 - a₃) ∈ (taPow ℓ ++ [tb] ++ x).kSpectrum k := by
  set w := taPow ℓ ++ [tb] ++ x
  have hmem_zero : tbPow 0 ++ [ta] ++ tbPow (k - 1 - 0) ∈ w.kSpectrum k := by
    rw [List.mem_kSpectrum_iff]; refine ⟨?_, by simp; omega⟩
    have ha : [ta] <+ taPow ℓ := by
      rw [show [ta] = taPow 1 from rfl]; exact sublist_taPow_le (by omega)
    simpa [w, List.append_assoc] using ha.append ((tbPow_sublist_iff.mpr (by omega)).cons tb)
  obtain ⟨p₀, x₁, hp₀, hx_split⟩ := split_first_tb_before_ta x hxa hxb hne1
  have hx1_a : x₁.count ta = k - ℓ - p₀ := by
    have hc := congrArg (List.count ta) hx_split
    simp only [List.count_append, count_ta_taPow, List.count_cons_of_ne tb_ne_ta,
      List.count_nil, hxa] at hc; omega
  have hx1_b : x₁.count tb = k - 2 := by
    have hc := congrArg (List.count tb) hx_split
    simp only [List.count_append, count_tb_taPow, List.count_cons_self, List.count_nil,
      hxb] at hc; omega
  obtain ⟨d, z, hx1_split⟩ := split_first_ta_in_word x₁ (by omega)
  have hd_le : d ≤ k - 2 := by
    have hc := congrArg (List.count tb) hx1_split
    simp only [List.count_append, count_tb_tbPow, List.count_cons_of_ne ta_ne_tb,
      List.count_nil, hx1_b] at hc; omega
  have hz_b : z.count tb = k - 2 - d := by
    have hc := congrArg (List.count tb) hx1_split
    simp only [List.count_append, count_tb_tbPow, List.count_cons_of_ne ta_ne_tb,
      List.count_nil, hx1_b] at hc; omega
  have hw_eq : w = taPow ℓ ++ [tb] ++ taPow p₀ ++ [tb] ++ tbPow d ++ [ta] ++ z := by
    simp only [w, hx_split, hx1_split, List.append_assoc]
  have hmem_d1 : tbPow (d + 1) ++ [ta] ++ tbPow (k - 1 - (d + 1)) ∈ w.kSpectrum k := by
    rw [List.mem_kSpectrum_iff]; refine ⟨?_, by simp; omega⟩; rw [hw_eq]
    have hb1 : tbPow (d + 1) <+ [tb] ++ taPow p₀ ++ [tb] ++ tbPow d := by
      rw [show d + 1 = 1 + d by omega, tbPow_add, tbPow_succ, tbPow_zero]
      simp [List.append_assoc]
    simpa [List.append_assoc] using
      ((hb1.append (List.Sublist.refl [ta])).append (tbPow_sublist_iff.mpr (by omega))).trans
        (List.sublist_append_right (taPow ℓ) _)
  by_cases hd_top : d ≤ k - 3
  · have hmem_d2 : tbPow (d + 2) ++ [ta] ++ tbPow (k - 1 - (d + 2)) ∈ w.kSpectrum k := by
      rw [List.mem_kSpectrum_iff]; refine ⟨?_, by simp; omega⟩; rw [hw_eq]
      have hb1 : tbPow (d + 2) <+ [tb] ++ taPow p₀ ++ [tb] ++ tbPow d := by
        rw [show d + 2 = 1 + (1 + d) by omega, tbPow_add, tbPow_add, tbPow_succ, tbPow_zero]
        simp [List.append_assoc]
      simpa [List.append_assoc] using
        ((hb1.append (List.Sublist.refl [ta])).append (tbPow_sublist_iff.mpr (by omega))).trans
          (List.sublist_append_right (taPow ℓ) _)
    exact ⟨0, d + 1, d + 2, by omega, by omega, by omega, by omega, by omega, by omega,
      hmem_zero, hmem_d1, hmem_d2⟩
  · have hd_eq : d = k - 2 := by omega
    subst hd_eq
    have hp0_pos : 1 ≤ p₀ := by
      by_contra h0
      have hp00 : p₀ = 0 := by omega
      have hza : z.count ta = k - ℓ - 1 := by
        have hc := congrArg (List.count ta) hx1_split
        simp only [List.count_append, count_ta_tbPow, List.count_cons_self, List.count_nil,
          hx1_a] at hc; omega
      have hz_ta : z = taPow (k - ℓ - 1) := List.eq_replicate_iff.mpr
        ⟨by rw [← count_ta_add_count_tb z, hza, hz_b]; omega, fun c hc ↦ by
          rcases eq_ta_or_tb c with rfl | rfl
          · rfl
          · have := List.count_pos_iff.mpr hc; omega⟩
      apply hne2
      rw [hx_split, hp00, taPow_zero, List.nil_append, hx1_split, hz_ta,
        show k - 1 = k - 2 + 1 by omega, show k - ℓ = k - ℓ - 1 + 1 by omega,
        tbPow_succ, taPow_succ]
      simp [List.append_assoc]
    have hmem_one : tbPow 1 ++ [ta] ++ tbPow (k - 1 - 1) ∈ w.kSpectrum k := by
      rw [List.mem_kSpectrum_iff]; refine ⟨?_, by simp; omega⟩
      rw [hw_eq, show k - 1 - 1 = k - 2 by omega]
      have hM : [ta] <+ taPow p₀ := by
        rw [show [ta] = taPow 1 from rfl]; exact sublist_taPow_le hp0_pos
      have hR : tbPow (k - 2) <+ [tb] ++ tbPow (k - 2) ++ [ta] ++ z := by simp [List.append_assoc]
      simpa [List.append_assoc] using
        (((by simp [tbPow_def] : tbPow 1 <+ [tb]).append hM).append hR).trans
          (List.sublist_append_right (taPow ℓ) _)
    exact ⟨0, 1, k - 2 + 1, by omega, by omega, by omega, by omega, by omega, by omega,
      hmem_zero, hmem_one, hmem_d1⟩

private lemma card_kSpectrum_ge_of_mid_ell {k ℓ : ℕ} {x : List Bool}
    (hk : 4 ≤ k) (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k - 2)
    (hxa : x.count ta = k - ℓ) (hxb : x.count tb = k - 1) :
    2 * k + 1 ≤ ((taPow ℓ ++ [tb] ++ x).kSpectrum k).card := by
  classical
  set w := taPow ℓ ++ [tb] ++ x
  set m := k - ℓ
  by_cases h1 : x = taPow m ++ tbPow (k - 1)
  · let w' := (flipWord w).reverse
    have hw1 : w = taPow ℓ ++ [tb] ++ taPow m ++ tbPow (k - 1) := by
      simp [w, h1, List.append_assoc]
    have hw'_eq : w' = taPow (k - 1) ++ tbPow m ++ [ta] ++ tbPow (k - m) := by
      dsimp only [w']; rw [show k - m = ℓ by omega]
      have hflip : flipWord (taPow ℓ ++ [tb] ++ taPow m ++ tbPow (k - 1)) =
          tbPow ℓ ++ [ta] ++ tbPow m ++ taPow (k - 1) := by
        have hftb : flipWord [tb] = [ta] := rfl
        simp only [flipWord_append, flipWord_taPow, flipWord_tbPow, hftb]
      rw [hw1, hflip, List.reverse_append, List.reverse_append, List.reverse_append,
        reverse_taPow, reverse_tbPow]
      simp [List.append_assoc]
    have hcard : (w.kSpectrum k).card = (w'.kSpectrum k).card :=
      card_kSpectrum_eq_of_equivUpToRevFlip (Or.inr (Or.inr (Or.inr rfl))) k
    rw [hcard, hw'_eq, gensquares_helper_alt (by omega) (by omega), show k + 1 - m = ℓ + 1 by omega]
    have hpos : 1 ≤ (m - 1) * (ℓ - 1) := Nat.mul_pos (by omega) (by omega)
    have hml : m + ℓ = k := by omega
    zify [show 1 ≤ m by omega, show 1 ≤ ℓ by omega] at hpos hml ⊢; nlinarith
  · by_cases h2 : x = tbPow (k - 1) ++ taPow m
    · have hw_eq : w = taPow ℓ ++ tbPow k ++ taPow m := by
        rw [show k = (k - 1) + 1 by omega, tbPow_succ]; simp [w, h2, List.append_assoc]
      rw [hw_eq, show ℓ = k - m by omega, gensquares_one_product (show m ≤ k by omega),
        show k - m = ℓ by omega]
      have hpos : 1 ≤ (m - 1) * (ℓ - 1) := Nat.mul_pos (by omega) (by omega)
      have hml : m + ℓ = k := by omega
      zify [show 1 ≤ m by omega, show 1 ≤ ℓ by omega] at hpos hml ⊢; nlinarith
    · let y := [tb] ++ x
      have hy_head : y.head? = some tb := rfl
      have hy_a : y.count ta = m := by simpa [y, List.count_cons_of_ne tb_ne_ta] using hxa
      have hy_b : y.count tb = k := by simp [y, List.count_cons_self, hxb]; omega
      have hy_ne : y ≠ tbPow k ++ taPow m := fun h ↦ h2 (by
        rw [show k = (k - 1) + 1 by omega, tbPow_succ, List.cons_append] at h
        exact (List.cons.inj h).2)
      have hy_w : taPow ℓ ++ y = w := by simp [w, y, List.append_assoc]
      have hsub_w : y <+ w := hy_w ▸ List.sublist_append_right (taPow ℓ) y
      obtain ⟨a₁, a₂, a₃, ha1, ha2, ha3, h12, h13, h23, hm1, hm2, hm3⟩ :=
        three_count_ta_one_of_mid_ell hk hℓ2 hℓk hxa hxb h1 h2
      let S : ℕ → Finset (List Bool) := fun t ↦ (w.kSpectrum k).filter fun u ↦ u.count ta = t
      have hS_card : ∀ t : Fin (k + 1),
          (if t.1 = 0 ∨ t.1 = k then 1 else if t.1 = 1 then 3 else 2) ≤ (S t.1).card := by
        intro t
        have ht_le : t.1 ≤ k := Nat.lt_succ_iff.mp t.2
        split_ifs with h01 ht1
        · rcases h01 with h0 | hk'
          · exact Finset.card_pos.mpr ⟨tbPow k, Finset.mem_filter.mpr
              ⟨tbPow_mem_kSpectrum_iff.mpr (by simp [w, hxb]; omega),
               (count_ta_tbPow k).trans h0.symm⟩⟩
          · exact Finset.card_pos.mpr ⟨taPow k, Finset.mem_filter.mpr
              ⟨taPow_mem_kSpectrum_iff.mpr (by simp [w, hxa]; omega),
               (count_ta_taPow k).trans hk'.symm⟩⟩
        · let v₁ := tbPow a₁ ++ [ta] ++ tbPow (k - 1 - a₁)
          let v₂ := tbPow a₂ ++ [ta] ++ tbPow (k - 1 - a₂)
          let v₃ := tbPow a₃ ++ [ta] ++ tbPow (k - 1 - a₃)
          have hne_fn : ∀ a b, a ≠ b →
              tbPow a ++ [ta] ++ tbPow (k - 1 - a) ≠
                tbPow b ++ [ta] ++ tbPow (k - 1 - b) := fun a b hab heq ↦ by
            have heq' : tbPow a ++ ta :: tbPow (k - 1 - a) =
                tbPow b ++ ta :: tbPow (k - 1 - b) := by
              simpa [List.append_assoc] using heq
            exact hab (tbPow_append_ta_cons_inj heq').1
          have hsub3 : {v₁, v₂, v₃} ⊆ S t.1 := fun u hu ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · rcases hu with rfl | rfl | rfl <;> assumption
            · rcases hu with rfl | rfl | rfl <;>
                simp only [v₁, v₂, v₃, List.count_append, count_ta_tbPow, List.count_cons_self,
                  List.count_nil, Nat.zero_add, Nat.add_zero, ht1]
          have hc : ({v₁, v₂, v₃} : Finset (List Bool)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair (hne_fn a₂ a₃ h23)]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne_fn a₁ a₂ h12, hne_fn a₁ a₃ h13⟩
          exact hc ▸ Finset.card_le_card hsub3
        · by_cases htm : t.1 ≤ m
          · obtain ⟨u₁, u₂, hu1, hu2, ha1', hb1', ha2', hb2', hune⟩ :=
              two_sublists_of_starts_tb (a := t.1) (b := k - t.1) hy_head hy_a hy_b hy_ne
                (by omega) htm (by omega) (by omega)
            have hsub2 : {u₁, u₂} ⊆ S t.1 := by
              rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              refine ⟨Finset.mem_filter.mpr ⟨List.mem_kSpectrum_iff.mpr ⟨hu1.trans hsub_w,
                  by have := count_ta_add_count_tb u₁; omega⟩, ha1'⟩,
                Finset.mem_filter.mpr ⟨List.mem_kSpectrum_iff.mpr ⟨hu2.trans hsub_w,
                  by have := count_ta_add_count_tb u₂; omega⟩, ha2'⟩⟩
            exact Finset.card_pair hune ▸ Finset.card_le_card hsub2
          · let r := t.1 - m
            have hr_le : r ≤ ℓ := by dsimp [r, m]; omega
            obtain ⟨v₁, v₂, hv1, hv2, hva1, hvb1, hva2, hvb2, hvne⟩ :=
              two_sublists_of_starts_tb (a := m) (b := k - t.1) hy_head hy_a hy_b hy_ne
                (by omega) le_rfl (by omega) (by omega)
            let u₁ := taPow r ++ v₁; let u₂ := taPow r ++ v₂
            have hv1_len : v₁.length = m + (k - t.1) := by
              have := count_ta_add_count_tb v₁; omega
            have hv2_len : v₂.length = m + (k - t.1) := by
              have := count_ta_add_count_tb v₂; omega
            have hune : u₁ ≠ u₂ := fun h ↦ hvne (List.append_cancel_left h)
            have hsub2 : {u₁, u₂} ⊆ S t.1 := by
              rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              refine ⟨Finset.mem_filter.mpr ⟨List.mem_kSpectrum_iff.mpr
                  ⟨by rw [← hy_w]; exact (sublist_taPow_le hr_le).append hv1,
                    by simp [u₁, hv1_len]; dsimp [r]; omega⟩,
                  by simp [u₁, hva1]; dsimp [r]; omega⟩,
                Finset.mem_filter.mpr ⟨List.mem_kSpectrum_iff.mpr
                  ⟨by rw [← hy_w]; exact (sublist_taPow_le hr_le).append hv2,
                    by simp [u₂, hv2_len]; dsimp [r]; omega⟩,
                  by simp [u₂, hva2]; dsimp [r]; omega⟩⟩
            exact Finset.card_pair hune ▸ Finset.card_le_card hsub2
      have hbi : (Finset.univ.biUnion (fun t : Fin (k + 1) ↦ S t.1)).card =
          ∑ t : Fin (k + 1), (S t.1).card :=
        card_biUnion_of_tag (fun t : Fin (k + 1) ↦ S t.1) (List.count ta)
          (fun _ _ hu ↦ (Finset.mem_filter.mp hu).2)
      have hle : ∑ t : Fin (k + 1), (S t.1).card ≤ (w.kSpectrum k).card :=
        hbi ▸ Finset.card_le_card (Finset.biUnion_subset.mpr fun t _ ↦ Finset.filter_subset _ _)
      have hsum_ge := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hS_card t
      have hsum_val :
          ∑ t : Fin (k + 1), (if t.1 = 0 ∨ t.1 = k then 1 else if t.1 = 1 then 3 else 2) =
            2 * k + 1 := by
        have hsum_z :
            (∑ t ∈ Finset.range (k + 1),
              ((if t = 0 ∨ t = k then 1 else if t = 1 then 3 else 2 : ℕ) : ℤ)) =
              ((2 * k + 1 : ℕ) : ℤ) := by
          have hcongr : ∑ t ∈ Finset.range (k + 1),
              ((if t = 0 ∨ t = k then 1 else if t = 1 then 3 else 2 : ℕ) : ℤ) =
              ∑ t ∈ Finset.range (k + 1),
                ((2 : ℤ) + (if t = 1 then 1 else 0) - (if t = 0 then 1 else 0) -
                  (if t = k then 1 else 0)) :=
            Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> omega
          rw [hcongr, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.sum_ite_eq' (Finset.range (k + 1)) 1 (fun _ ↦ (1 : ℤ)),
            Finset.sum_ite_eq' (Finset.range (k + 1)) 0 (fun _ ↦ (1 : ℤ)),
            Finset.sum_ite_eq' (Finset.range (k + 1)) k (fun _ ↦ (1 : ℤ))]
          simp only [Finset.mem_range, show 1 < k + 1 by omega, show 0 < k + 1 by omega,
            lt_add_one k, ite_true]
          push_cast; omega
        rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦
          if t = 0 ∨ t = k then 1 else if t = 1 then 3 else 2) (k + 1)]
        exact Nat.cast_injective (R := ℤ) (by simpa [Nat.cast_sum] using hsum_z)
      omega

private lemma card_kSpectrum_three_ge_seven_of_ell_one {w : List Bool}
    (hw : isStrictlyBalanced w) (hlen : w.length = 6) (hhead : w = ta :: tb :: w.drop 2)
    (hne4 : ¬ EquivUpToRevFlip (taPow 2 ++ tbPow 3 ++ [ta]) w) :
    7 ≤ (w.kSpectrum 3).card := by
  have hy_len : (w.drop 2).length = 4 := by simp [hlen]
  rcases hdrop : w.drop 2 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
    try (simp [hdrop] at hy_len; done)
  have hw_eq : w = [ta, tb, a, b, c, d] := by rw [hhead, hdrop]
  rw [hw_eq] at hw hne4 ⊢; rw [equivUpToRevFlip_def] at hne4
  cases a <;> cases b <;> cases c <;> cases d <;>
    first
    | exact False.elim (by revert hw; decide)
    | exact False.elim (hne4 (Or.inr (Or.inl (by decide))))
    | decide

end FirstGapHelpers

section FirstGap

/-- The word $\mathtt{a}^{k-1}\mathtt{b}\mathtt{a}\mathtt{b}^{k-1}$ has $k$-spectrum of
cardinality $2k$ for $1 \le k$. -/
theorem card_kSpectrum_taPow_pred_tb_ta_tbPow_pred {k : ℕ} (hk : 1 ≤ k) :
    ((taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1)).kSpectrum k).card = 2 * k := by
  have heq : taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1) =
      taPow (k - 1) ++ tbPow 1 ++ [ta] ++ tbPow (k - 1) := by
    simp [tbPow_def, List.append_assoc]
  rw [heq, gensquares_helper_alt le_rfl hk]; omega

/-- The word $\mathtt{a}^{k-1}\mathtt{b}^k\mathtt{a}$ has $k$-spectrum of cardinality $2k$ for
$1 \le k$. -/
theorem card_kSpectrum_taPow_pred_tbPow_ta {k : ℕ} (hk : 1 ≤ k) :
    ((taPow (k - 1) ++ tbPow k ++ [ta]).kSpectrum k).card = 2 * k := by
  have heq : taPow (k - 1) ++ tbPow k ++ [ta] = taPow (k - 1) ++ tbPow k ++ taPow 1 := rfl
  rw [heq, gensquares_one hk]; omega

/-- If a strictly balanced word $w$ of length $2k$ ($k \ge 3$) is not equivalent up to reversal
and renaming to any of the four extremal words $\mathtt{a}^k\mathtt{b}^k$,
$\mathtt{b}^k\mathtt{a}^k$, $\mathtt{a}^{k-1}\mathtt{b}\mathtt{a}\mathtt{b}^{k-1}$, or
$\mathtt{a}^{k-1}\mathtt{b}^k\mathtt{a}$, then $|\mathrm{ScatFact}_k(w)| \ge 2k + 1$. -/
theorem card_kSpectrum_ge_two_mul_add_one {k : ℕ} {w : List Bool}
    (hk : 3 ≤ k) (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k)
    (hne1 : w ≠ taPow k ++ tbPow k) (hne2 : w ≠ tbPow k ++ taPow k)
    (hne3 : ¬ EquivUpToRevFlip (taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1)) w)
    (hne4 : ¬ EquivUpToRevFlip (taPow (k - 1) ++ tbPow k ++ [ta]) w) :
    2 * k + 1 ≤ (w.kSpectrum k).card := by
  have hwne : w ≠ [] := fun h ↦ by simp [h] at hlen; omega
  obtain ⟨w', heqv, hhead⟩ := equivUpToRevFlip_starts_ta hwne
  have hcard : (w.kSpectrum k).card = (w'.kSpectrum k).card :=
    card_kSpectrum_eq_of_equivUpToRevFlip heqv k
  have hw' : isStrictlyBalanced w' := (isStrictlyBalanced_of_equivUpToRevFlip heqv).mpr hw
  have hlen' : w'.length = 2 * k := (length_of_equivUpToRevFlip heqv).trans hlen
  have ⟨hca', hcb'⟩ := counts_of_isStrictlyBalanced_length hw' hlen'
  have hne1' : w' ≠ taPow k ++ tbPow k := fun h ↦ by
    rcases equivUpToRevFlip_twoBlock_iff.mp (equivUpToRevFlip_symm (h ▸ heqv)) with h0 | h0
    · exact hne1 h0
    · exact hne2 h0
  have hne3' : ¬ EquivUpToRevFlip (taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1)) w' :=
    fun h ↦ hne3 (equivUpToRevFlip_trans h (equivUpToRevFlip_symm heqv))
  have hne4' : ¬ EquivUpToRevFlip (taPow (k - 1) ++ tbPow k ++ [ta]) w' :=
    fun h ↦ hne4 (equivUpToRevFlip_trans h (equivUpToRevFlip_symm heqv))
  rw [hcard]
  obtain ⟨ℓ, x, hℓ1, hℓc, hw'_split⟩ := split_leading_ta w' hhead (by omega)
  have hxa : x.count ta = k - ℓ := by
    have hc := congrArg (List.count ta) hw'_split
    simp only [List.count_append, count_ta_taPow, List.count_cons_of_ne tb_ne_ta,
      List.count_nil, hca'] at hc; omega
  have hxb : x.count tb = k - 1 := by
    have hc := congrArg (List.count tb) hw'_split
    simp only [List.count_append, count_tb_taPow, List.count_cons_self, List.count_nil,
      hcb'] at hc; omega
  by_cases hℓk : ℓ = k
  · subst ℓ
    have hx0 : x = tbPow (k - 1) := List.eq_replicate_iff.mpr
      ⟨by rw [← count_ta_add_count_tb x, hxa, hxb]; omega, fun c hc ↦ by
        rcases eq_ta_or_tb c with rfl | rfl
        · have := List.count_pos_iff.mpr hc; omega
        · rfl⟩
    exfalso; apply hne1'; rw [hw'_split, hx0]
    have htb : [tb] ++ tbPow (k - 1) = tbPow k := by
      rw [show [tb] = tbPow 1 from rfl, ← tbPow_add]; congr 1; omega
    simpa [List.append_assoc] using congrArg (taPow k ++ ·) htb
  · by_cases hℓk1 : ℓ = k - 1
    · subst hℓk1
      obtain ⟨p, q, hpq, hx_split⟩ := split_single_ta x (by omega)
      let i := p + 1
      have hw'_eq : w' = taPow (k - 1) ++ tbPow i ++ [ta] ++ tbPow (k - i) := by
        rw [hw'_split, hx_split, show tbPow i = [tb] ++ tbPow p from by
          rw [show i = 1 + p by omega, tbPow_add]; rfl, show q = k - i by omega]
        simp [List.append_assoc]
      rw [hw'_eq, gensquares_helper_alt (by omega) (by omega)]
      by_cases hi_one : i = 1
      · exfalso; apply hne3'; rw [hw'_eq, hi_one]
        simp [tbPow_def, List.append_assoc, equivUpToRevFlip_refl]
      · by_cases hi_top : i = k
        · exfalso; apply hne4'; rw [hw'_eq, hi_top]
          simp [List.append_assoc, equivUpToRevFlip_refl]
        · have hmul : 2 * (k - 1) ≤ i * (k + 1 - i) := by
            have hpos : 0 ≤ ((i : ℤ) - 2) * ((k : ℤ) - 1 - i) :=
              mul_nonneg (by omega) (by omega)
            zify [show i ≤ k + 1 by omega, show 1 ≤ k by omega] at hpos ⊢; nlinarith
          omega
    · by_cases hℓ_one : ℓ = 1
      · have hhead2 : w' = ta :: tb :: w'.drop 2 := by
          rw [hw'_split, hℓ_one]; simp [taPow_def]
        by_cases hk3 : k = 3
        · subst hk3; exact card_kSpectrum_three_ge_seven_of_ell_one hw' hlen' hhead2 hne4'
        · exact card_kSpectrum_ge_of_ell_eq_one (by omega) hw' hlen' hhead2 hne4'
      · exact hw'_split ▸ card_kSpectrum_ge_of_mid_ell (by omega) (by omega) (by omega) hxa hxb

/-- Characterization of $2k$-element $k$-spectra: for $k \ge 3$ and a strictly balanced word $w$
of length $2k$, $|\mathrm{ScatFact}_k(w)| = 2k$ if and only if $w$ is equivalent under reversal
and letter renaming to $\mathtt{a}^{k-1}\mathtt{b}\mathtt{a}\mathtt{b}^{k-1}$ or
$\mathtt{a}^{k-1}\mathtt{b}^k\mathtt{a}$. -/
theorem lem2k_iff {k : ℕ} {w : List Bool}
    (hk : 3 ≤ k) (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k) :
    (w.kSpectrum k).card = 2 * k ↔
      EquivUpToRevFlip (taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1)) w ∨
        EquivUpToRevFlip (taPow (k - 1) ++ tbPow k ++ [ta]) w := by
  constructor
  · intro hcard; by_contra hno; push Not at hno
    have hne1 : w ≠ taPow k ++ tbPow k := fun h ↦ by
      subst h; rw [card_kSpectrum_taPow_append_tbPow le_rfl le_rfl] at hcard; omega
    have hne2 : w ≠ tbPow k ++ taPow k := fun h ↦ by
      subst h; rw [card_kSpectrum_tbPow_append_taPow le_rfl le_rfl] at hcard; omega
    have hge := card_kSpectrum_ge_two_mul_add_one hk hw hlen hne1 hne2 hno.1 hno.2; omega
  · rintro (heq | heq)
    · rw [← card_kSpectrum_eq_of_equivUpToRevFlip heq k,
        card_kSpectrum_taPow_pred_tb_ta_tbPow_pred (by omega)]
    · rw [← card_kSpectrum_eq_of_equivUpToRevFlip heq k,
        card_kSpectrum_taPow_pred_tbPow_ta (by omega)]

/-- First spectrum gap: for $k \ge 3$ and $1 \le i \le k - 2$, no strictly balanced word of length
$2k$ has $k$-spectrum cardinality $2k - i$. -/
theorem lem2k_first_gap {k i : ℕ} {w : List Bool}
    (hk : 3 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ k - 2)
    (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k) :
    (w.kSpectrum k).card ≠ 2 * k - i := by
  by_cases h1 : w = taPow k ++ tbPow k
  · subst h1; rw [card_kSpectrum_taPow_append_tbPow le_rfl le_rfl]; omega
  · by_cases h2 : w = tbPow k ++ taPow k
    · subst h2; rw [card_kSpectrum_tbPow_append_taPow le_rfl le_rfl]; omega
    · by_cases h3 : EquivUpToRevFlip (taPow (k - 1) ++ [tb, ta] ++ tbPow (k - 1)) w
      · rw [← card_kSpectrum_eq_of_equivUpToRevFlip h3 k,
          card_kSpectrum_taPow_pred_tb_ta_tbPow_pred (by omega)]; omega
      · by_cases h4 : EquivUpToRevFlip (taPow (k - 1) ++ tbPow k ++ [ta]) w
        · rw [← card_kSpectrum_eq_of_equivUpToRevFlip h4 k,
            card_kSpectrum_taPow_pred_tbPow_ta (by omega)]; omega
        · have hge := card_kSpectrum_ge_two_mul_add_one hk hw hlen h1 h2 h3 h4; omega

end FirstGap

section ThreeSpectrumSummary

/-- Any strictly balanced word $w$ of length $6$ has $3$-spectrum cardinality in $\{4, 6, 7, 8\}$.
-/
theorem card_kSpectrum_three_mem {w : List Bool}
    (hw : isStrictlyBalanced w) (hlen : w.length = 6) :
    (w.kSpectrum 3).card ∈ ({4, 6, 7, 8} : Finset ℕ) := by
  have ⟨hge, hne⟩ := smallestgap_strictlyBalanced (k := 3) le_rfl hw (by omega)
  have hle : (w.kSpectrum 3).card ≤ 8 := by
    have h2 : (Fintype.card Bool) ^ 3 = 8 := by decide
    simpa [h2] using List.card_kSpectrum_le_pow w 3
  have hmem : (w.kSpectrum 3).card = 4 ∨ (w.kSpectrum 3).card = 6 ∨
      (w.kSpectrum 3).card = 7 ∨ (w.kSpectrum 3).card = 8 := by omega
  rcases hmem with h | h | h | h <;> simp [h]

/-- Complete characterization of realizable $3$-spectrum cardinalities for strictly balanced
words of length $6$: a natural number $c$ occurs if and only if $c \in \{4, 6, 7, 8\}$. -/
theorem kSpectrum_three_card_mem_iff (c : ℕ) :
    (∃ w : List Bool, isStrictlyBalanced w ∧ w.length = 6 ∧ (w.kSpectrum 3).card = c) ↔
      c ∈ ({4, 6, 7, 8} : Finset ℕ) := by
  constructor
  · rintro ⟨w, hw, hlen, rfl⟩; exact card_kSpectrum_three_mem hw hlen
  · intro hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · refine ⟨taPow 3 ++ tbPow 3, ?_, by simp, card_kSpectrum_taPow_append_tbPow le_rfl le_rfl⟩
      simp [isStrictlyBalanced_def]
    · refine ⟨taPow 2 ++ [tb, ta] ++ tbPow 2, ?_, by simp, ?_⟩
      · simp [isStrictlyBalanced_def]
      · simpa using card_kSpectrum_taPow_pred_tb_ta_tbPow_pred (k := 3) (by omega)
    · refine ⟨[ta, ta, tb, tb, ta, tb], ?_, rfl, ?_⟩
      · decide
      · exact (card_kSpectrum_three_eq_seven_iff (by decide) rfl).mpr
          (Or.inl (equivUpToRevFlip_refl _))
    · refine ⟨altPow 3, isStrictlyBalanced_altPow 3, by simp, ?_⟩
      have hcard := (lemfull (k := 3) (w := altPow 3) (by simp)).mp (altPow_mem_altChoices 3)
      simpa using hcard

end ThreeSpectrumSummary

end Papers.arxiv_1904_09125

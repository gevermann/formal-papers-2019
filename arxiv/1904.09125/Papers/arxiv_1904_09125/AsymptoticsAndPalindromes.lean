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
public import Mathlib.Analysis.Asymptotics.Theta

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Asymptotic $k$-Spectra, Bounded Compositions, and $\theta$-Palindromes

This module formalizes the asymptotic $k$-spectrum bounds for weakly-$0$-balanced words of length
$2k$ ($\Sigma_{\mathrm{wzb}}^{2k}$, represented by `isStrictlyBalanced`), the bounded-composition
remark and positivity of its alternating leading coefficient, the near-$2^k$ conjecture, the
recursive characterization of even-length $\theta$-palindromes, and the $\theta$-palindrome
$k$-spectrum conjecture from Section 4 of `arXiv:1904.09125v2`. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_09125.nkWord1`, `Papers.arxiv_1904_09125.nkWord2`: the weakly-$0$-balanced
  words $\mathtt{a}^r\mathtt{b}^r(\mathtt{a}^d\mathtt{b}^d)^i$ and
  $\mathtt{a}^r\mathtt{b}^{r'}(\mathtt{a}^d\mathtt{b}^{d'})^{i-1}\mathtt{a}^d$ of length $2k$,
  with `nk_theta_odd` ($\Theta(k^{2i-1})$) and `nk_theta_even` ($\Theta(k^{2i-2})$).
- `Papers.arxiv_1904_09125.weakBoundedComps`, `Papers.arxiv_1904_09125.strictBoundedComps`:
  weak and strict bounded compositions of $n$ into $m$ parts bounded by $b$, together with
  `composition_remark_counterexample`, `card_kSpectrum_altPow_sublist_eq_strictBoundedComps`,
  `card_strictBoundedComps_eq_altSum`, `card_strictBoundedComps_mul_eq_altSum`, and
  `strictBoundedComps_leading_coeff_pos`.
- `Papers.arxiv_1904_09125.nearTwoPowConjecture`: the conjectured formula $2^k - 2 - i$ for
  $\mathtt{a}^2\mathtt{b}^2(\mathtt{a}\mathtt{b})^{k-3-i}\mathtt{b}\mathtt{a}
  (\mathtt{a}\mathtt{b})^i$, with concrete verifications at $k = 4$, $i = 0, 1$.
- `Papers.arxiv_1904_09125.thetaPalindrome_center_counterexample`,
  `Papers.arxiv_1904_09125.not_thetaPalindrome_halfPow`,
  `Papers.arxiv_1904_09125.thetaPalindrome_even_length_iff`: counterexample to the claimed
  central $\mathtt{a}^{k/2}\mathtt{b}^k\mathtt{a}^{k/2}$ exception and exact inductive
  characterization of even-length $\theta$-palindromes.
- `Papers.arxiv_1904_09125.thetaPalindromeSpectrumConjecture`: the conjectured recurrence for
  $\mathtt{a}\mathtt{b}^{k-1}\mathtt{a}^{k-1}\mathtt{b}$ and $\mathtt{a}w\mathtt{b}$
  (Conjecture 22), with concrete checks at $k = 4, 5$.

## Source correspondence

Corresponds to `strictly.tex:686-828` of `arXiv:1904.09125v2`:
- `strictly.tex:688-697` (Proposition 20): `nkWord1`, `nkWord2`, `nk_theta_odd`, `nk_theta_even`
- `strictly.tex:749-777` (Remark 21): `weakBoundedComps`, `strictBoundedComps`,
  `composition_remark_counterexample`, `card_kSpectrum_altPow_sublist_eq_strictBoundedComps`,
  `card_strictBoundedComps_eq_altSum`, `strictBoundedComps_leading_coeff_pos`
- `strictly.tex:785-786`: `nearTwoPowConjecture`, `nearTwoPow_four_zero`, `nearTwoPow_four_one`
- `strictly.tex:800-805`: `thetaPalindrome_center_counterexample`, `not_thetaPalindrome_halfPow`,
  `thetaPalindrome_even_length_iff`
- `strictly.tex:823-828` (Conjecture 22): `thetaPalindromeSpectrumConjecture`,
  `thetaPalindromeSpectrum_four`, `thetaPalindromeSpectrum_five`.

## Formalization notes

Four discrepancies in `strictly.tex:686-828` (`arXiv:1904.09125v2`) are recorded and handled
faithfully:
1. `strictly.tex:693, 695, 711, 715, 742` write "length $n$" / "$O(n^{2i-1})$" instead of
   length $k$ / $O(k^{2i-1})$, and `strictly.tex:755` writes "$\Theta(n^{2k-1})$" instead of
   "$\Theta(k^{2i-1})$"; the statements here use $k$ as in lines 712 and 739.
2. `strictly.tex:751-755` claims $|\mathrm{ScatFact}_k(w_k)| = C(k, 2i, k/i)$ for weak
   compositions, which fails already under $k \ge 3$ at $k = 4, i = 2$ ($13 \ne 19$,
   `composition_remark_counterexample`); the strict-composition identity (`strictly.tex:768-776`)
   for scattered factors containing $(\mathtt{a}\mathtt{b})^i$ holds
   (`card_kSpectrum_altPow_sublist_eq_strictBoundedComps`).
3. `strictly.tex:785-786` writes $i \in [k-2]_0$, which would make the exponent $k - 3 - i$
   negative at $i = k - 2$; `nearTwoPowConjecture` uses the well-defined range $i \le k - 3$.
4. `strictly.tex:804-805` claims that for even $k$, $\mathtt{a}^{k/2}\mathtt{b}^k\mathtt{a}^{k/2}$
   is an additional $\theta$-palindrome, whereas it is an ordinary palindrome and not a
   $\theta$-palindrome (`thetaPalindrome_center_counterexample`, `not_thetaPalindrome_halfPow`);
   removing this clause yields the exact equivalence (`thetaPalindrome_even_length_iff`).
-/

public section

namespace Papers.arxiv_1904_09125

open scoped List

section BlockWords

private def altBlocksWord : ℕ → Bool → (ℕ → ℕ) → List Bool
  | 0, _, _ => []
  | n + 1, b, f => List.replicate (f 0) b ++ altBlocksWord n (!b) (fun j ↦ f (j + 1))

private lemma altBlocksWord_zero (b : Bool) (f : ℕ → ℕ) : altBlocksWord 0 b f = [] := rfl

private lemma altBlocksWord_succ (n : ℕ) (b : Bool) (f : ℕ → ℕ) :
    altBlocksWord (n + 1) b f =
      List.replicate (f 0) b ++ altBlocksWord n (!b) (fun j ↦ f (j + 1)) := rfl

private lemma altBlocksWord_two_add (n : ℕ) (b : Bool) (f : ℕ → ℕ) :
    altBlocksWord (n + 2) b f =
      List.replicate (f 0) b ++ List.replicate (f 1) (!b) ++
        altBlocksWord n b (fun j ↦ f (j + 2)) := by
  rw [altBlocksWord_succ, altBlocksWord_succ]
  simp [Bool.not_not, List.append_assoc]

private lemma length_altBlocksWord (n : ℕ) (b : Bool) (f : ℕ → ℕ) :
    (altBlocksWord n b f).length = ∑ j ∈ Finset.range n, f j := by
  induction n generalizing b f with
  | zero => simp [altBlocksWord_zero]
  | succ n ih =>
    rw [altBlocksWord_succ, List.length_append, List.length_replicate,
      ih (!b) (fun j ↦ f (j + 1)), Finset.sum_range_succ', Nat.add_comm]

private lemma altBlocksWord_congr :
    ∀ {n : ℕ} {b : Bool} {f₁ f₂ : ℕ → ℕ},
      (∀ j < n, f₁ j = f₂ j) → altBlocksWord n b f₁ = altBlocksWord n b f₂
  | 0, _, _, _, _ => rfl
  | n + 1, b, f₁, f₂, h => by
    rw [altBlocksWord_succ, altBlocksWord_succ, h 0 (Nat.succ_pos n),
      altBlocksWord_congr fun j hj ↦ h (j + 1) (by omega)]

private lemma sublist_altBlocksWord_iff :
    ∀ {n : ℕ} {b : Bool} {g : ℕ → ℕ} {u : List Bool},
      u <+ altBlocksWord n b g ↔
        ∃ f : ℕ → ℕ, (∀ j < n, f j ≤ g j) ∧ u = altBlocksWord n b f
  | 0, b, g, u => by
    simp only [altBlocksWord_zero, List.sublist_nil]
    exact ⟨by rintro rfl; exact ⟨fun _ ↦ 0, fun _ h ↦ by omega, rfl⟩, by rintro ⟨_, _, rfl⟩; rfl⟩
  | n + 1, b, g, u => by
    rw [altBlocksWord_succ, List.sublist_append_iff]
    constructor
    · rintro ⟨u₁, u₂, rfl, hu₁, hu₂⟩
      obtain ⟨m, hm, rfl⟩ := List.sublist_replicate_iff.mp hu₁
      obtain ⟨f', hf', rfl⟩ := (sublist_altBlocksWord_iff (n := n)).mp hu₂
      let f : ℕ → ℕ := fun j ↦ match j with | 0 => m | k + 1 => f' k
      refine ⟨f, fun j hj ↦ ?_, ?_⟩
      · cases j with
        | zero => exact hm
        | succ k => exact hf' k (by omega)
      · rw [altBlocksWord_succ]
    · rintro ⟨f, hf, rfl⟩
      rw [altBlocksWord_succ]
      refine ⟨List.replicate (f 0) b, altBlocksWord n (!b) (fun j ↦ f (j + 1)), rfl,
        (List.replicate_sublist_replicate b).mpr (hf 0 (Nat.succ_pos n)), ?_⟩
      exact (sublist_altBlocksWord_iff (n := n)).mpr
        ⟨fun j ↦ f (j + 1), fun j hj ↦ hf (j + 1) (by omega), rfl⟩

private lemma card_kSpectrum_altBlocksWord_le (m : ℕ) (b : Bool) (g : ℕ → ℕ) (k : ℕ) :
    ((altBlocksWord (m + 1) b g).kSpectrum k).card ≤ ∏ j : Fin m, (g j.1 + 1) := by
  classical
  let S : Finset (Fin m → ℕ) := Fintype.piFinset fun j ↦ Finset.range (g j.1 + 1)
  let mkWord : (Fin m → ℕ) → List Bool := fun r ↦
    altBlocksWord (m + 1) b fun j ↦
      if h : j < m then r ⟨j, h⟩ else if j = m then k - ∑ t : Fin m, r t else 0
  have hsub : (altBlocksWord (m + 1) b g).kSpectrum k ⊆ S.image mkWord := by
    intro u hu
    rw [List.mem_kSpectrum_iff, sublist_altBlocksWord_iff] at hu
    rcases hu with ⟨⟨f, hf, rfl⟩, hlen⟩
    rw [length_altBlocksWord, Finset.sum_range_succ] at hlen
    let r : Fin m → ℕ := fun j ↦ f j.1
    have hrS : r ∈ S := by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact hf j.1 (by omega)
    have hsum_r : ∑ j : Fin m, r j = ∑ j ∈ Finset.range m, f j :=
      Fin.sum_univ_eq_sum_range f m
    have hm_val : f m = k - ∑ j : Fin m, r j := by omega
    have hmk : mkWord r = altBlocksWord (m + 1) b f := by
      refine altBlocksWord_congr fun j hj ↦ ?_
      by_cases hjm : j < m
      · simp [hjm, r]
      · have hjeq : j = m := by omega
        subst hjeq
        simp [hm_val]
    exact Finset.mem_image.mpr ⟨r, hrS, hmk⟩
  calc ((altBlocksWord (m + 1) b g).kSpectrum k).card
      ≤ (S.image mkWord).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = ∏ j : Fin m, (g j.1 + 1) := by simp [S, Fintype.piFinset, Finset.card_pi]

private lemma head?_altBlocksWord {n : ℕ} {b : Bool} {f : ℕ → ℕ}
    (hn : 0 < n) (hf : 0 < f 0) : (altBlocksWord n b f).head? = some b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hf)
  rw [altBlocksWord_succ, hr, List.replicate_succ, List.cons_append, List.head?_cons]

private lemma altBlocksWord_inj :
    ∀ {n : ℕ} {b : Bool} {f₁ f₂ : ℕ → ℕ},
      (∀ j < n, 1 ≤ f₁ j) → (∀ j < n, 1 ≤ f₂ j) →
      altBlocksWord n b f₁ = altBlocksWord n b f₂ →
      ∀ j < n, f₁ j = f₂ j
  | 0, _, _, _, _, _, _, _, hj => by omega
  | n + 1, b, f₁, f₂, hf₁, hf₂, heq, j, hj => by
    have h0_eq : f₁ 0 = f₂ 0 := by
      cases n with
      | zero =>
        simp only [altBlocksWord_succ, altBlocksWord_zero, List.append_nil] at heq
        simpa using congrArg List.length heq
      | succ m =>
        by_contra hne
        suffices hlt : ∀ g₁ g₂ : ℕ → ℕ, (∀ t < m + 2, 1 ≤ g₁ t) → (∀ t < m + 2, 1 ≤ g₂ t) →
            altBlocksWord (m + 2) b g₁ = altBlocksWord (m + 2) b g₂ → g₁ 0 < g₂ 0 → False by
          rcases lt_trichotomy (f₁ 0) (f₂ 0) with h | h | h
          · exact hlt f₁ f₂ hf₁ hf₂ heq h
          · exact hne h
          · exact hlt f₂ f₁ hf₂ hf₁ heq.symm h
        intro g₁ g₂ hg₁ _ heqg hlt'
        have hhead : (altBlocksWord (m + 1) (!b) (fun k ↦ g₁ (k + 1))).head? = some (!b) :=
          head?_altBlocksWord (Nat.succ_pos m) (hg₁ 1 (by omega))
        obtain ⟨y, hcons⟩ := List.head?_eq_some_iff.mp hhead
        have h1 : (altBlocksWord (m + 2) b g₁)[g₁ 0]? = some (!b) := by
          rw [altBlocksWord_succ, hcons]
          simp
        have h2 : (altBlocksWord (m + 2) b g₂)[g₁ 0]? = some b := by
          rw [altBlocksWord_succ, List.getElem?_append_left (by simp [hlt']),
            List.getElem?_replicate, ite_eq_left_iff.mpr (fun hn ↦ (hn hlt').elim)]
        have hget := congrArg (fun l : List Bool ↦ l[g₁ 0]?) heqg
        rw [h1, h2, Option.some.injEq] at hget
        cases b <;> simp at hget
    cases j with
    | zero => exact h0_eq
    | succ j' =>
      rw [altBlocksWord_succ, altBlocksWord_succ, h0_eq] at heq
      exact altBlocksWord_inj (fun k hk ↦ hf₁ (k + 1) (by omega))
        (fun k hk ↦ hf₂ (k + 1) (by omega)) (List.append_cancel_left heq) j' (by omega)

private lemma altBlocksWord_two_mul_sublist_wordPow {n d₁ d₂ : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < n, f (2 * j) ≤ d₁ ∧ f (2 * j + 1) ≤ d₂) :
    altBlocksWord (2 * n) ta f <+ wordPow (taPow d₁ ++ tbPow d₂) n := by
  induction n generalizing f with
  | zero => simp [altBlocksWord_zero]
  | succ n ih =>
    rw [Nat.mul_succ, altBlocksWord_two_add, wordPow_succ]
    have h01 := hf 0 (Nat.succ_pos n)
    have h1 : List.replicate (f 0) ta <+ taPow d₁ :=
      taPow_def d₁ ▸ (List.replicate_sublist_replicate ta).mpr (by simpa using h01.1)
    have h2 : List.replicate (f 1) (!ta) <+ tbPow d₂ := by
      rw [tbPow_def, show (!ta) = tb by decide]
      exact (List.replicate_sublist_replicate tb).mpr (by simpa using h01.2)
    have h3 := ih (f := fun j ↦ f (j + 2)) fun j hj ↦ by
      simpa [Nat.mul_add, Nat.add_assoc] using hf (j + 1) (by omega)
    simpa [List.append_assoc] using (h1.append h2).append h3

private lemma wordPow_eq_altBlocksWord (d₁ d₂ n : ℕ) :
    wordPow (taPow d₁ ++ tbPow d₂) n =
      altBlocksWord (2 * n) ta (fun j ↦ if j % 2 = 0 then d₁ else d₂) := by
  induction n with
  | zero => simp [altBlocksWord_zero]
  | succ n ih =>
    rw [wordPow_succ, ih, Nat.mul_succ, altBlocksWord_two_add, show (!ta) = tb by decide,
      taPow_def, tbPow_def]
    simp only [Nat.zero_mod, ↓reduceIte, Nat.one_mod, Nat.one_ne_zero]
    congr 1
    exact altBlocksWord_congr fun j _ ↦ by simp

private lemma altBlocksWord_two_mul_add_one_sublist {n d₁ d₂ : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < n, f (2 * j) ≤ d₁ ∧ f (2 * j + 1) ≤ d₂) (hlast : f (2 * n) ≤ d₁) :
    altBlocksWord (2 * n + 1) ta f <+ wordPow (taPow d₁ ++ tbPow d₂) n ++ taPow d₁ := by
  induction n generalizing f with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, altBlocksWord_succ, altBlocksWord_zero,
      List.append_nil, wordPow_zero, List.nil_append, taPow_def]
    exact (List.replicate_sublist_replicate ta).mpr hlast
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, altBlocksWord_two_add, wordPow_succ,
      List.append_assoc]
    have h01 := hf 0 (Nat.succ_pos n)
    have h1 : List.replicate (f 0) ta <+ taPow d₁ :=
      taPow_def d₁ ▸ (List.replicate_sublist_replicate ta).mpr (by simpa using h01.1)
    have h2 : List.replicate (f 1) (!ta) <+ tbPow d₂ := by
      rw [tbPow_def, show (!ta) = tb by decide]
      exact (List.replicate_sublist_replicate tb).mpr (by simpa using h01.2)
    have h3 := ih (f := fun j ↦ f (j + 2))
      (fun j hj ↦ by simpa [Nat.mul_add, Nat.add_assoc] using hf (j + 1) (by omega))
      (by simpa [Nat.mul_add, Nat.add_assoc] using hlast)
    simpa [List.append_assoc] using h1.append (h2.append h3)

private lemma altBlocksWord_two_mul_le_of_le {n : ℕ} {f g : ℕ → ℕ}
    (h : ∀ j < 2 * n, f j ≤ g j) :
    altBlocksWord (2 * n) ta f <+ altBlocksWord (2 * n) ta g := by
  induction n generalizing f g with
  | zero => simp [altBlocksWord_zero]
  | succ n ih =>
    rw [Nat.mul_succ, altBlocksWord_two_add, altBlocksWord_two_add]
    have h0 := (List.replicate_sublist_replicate ta).mpr (h 0 (by omega))
    have h1 := (List.replicate_sublist_replicate (!ta)).mpr (h 1 (by omega))
    have h2 := ih (f := fun j ↦ f (j + 2)) (g := fun j ↦ g (j + 2))
      fun j hj ↦ h (j + 2) (by omega)
    exact (h0.append h1).append h2

private lemma sublist_replicate_head_ne {a x : Bool} {v R : List Bool} {n : ℕ}
    (hne : x ≠ a) (hsub : x :: v <+ List.replicate n a ++ R) : x :: v <+ R := by
  rw [List.sublist_append_iff] at hsub
  obtain ⟨p, q, hpq, hp, hq⟩ := hsub
  have hp_nil : p = [] := by
    by_contra hpne
    have hpos : 0 < p.length := List.length_pos_of_ne_nil hpne
    have h0 := congrArg (fun l : List Bool ↦ l[0]?) hpq
    rw [List.getElem?_cons_zero, List.getElem?_eq_getElem (by simp; omega),
      List.getElem_append_left hpos, Option.some.injEq] at h0
    exact hne (h0.trans (List.eq_of_mem_replicate (hp.subset (List.getElem_mem hpos))))
  subst hp_nil
  simp only [List.nil_append] at hpq
  exact hpq ▸ hq

private lemma sublist_replicate_cons_cons_append {a b : Bool} {v R : List Bool} {n : ℕ}
    (hne : b ≠ a) (hsub : a :: b :: v <+ List.replicate n a ++ R) : b :: v <+ R := by
  rw [List.sublist_append_iff] at hsub
  obtain ⟨p, q, hpq, hp, hq⟩ := hsub
  have hp_le : p.length ≤ 1 := by
    by_contra hgt
    have h1 := congrArg (fun l : List Bool ↦ l[1]?) hpq
    have h1a : (a :: b :: v)[1]? = some b := rfl
    have h1b : (p ++ q)[1]? = some p[1] := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_append_left (by omega)]
    rw [h1a, h1b, Option.some.injEq] at h1
    exact hne (h1.trans (List.eq_of_mem_replicate (hp.subset (List.getElem_mem (by omega)))))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp_le with hp0 | hp1
  · have hnil : p = [] := List.length_eq_zero_iff.mp hp0
    subst hnil
    simp only [List.nil_append] at hpq
    exact (List.sublist_cons_self a (b :: v)).trans (hpq ▸ hq)
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hp1
    simp only [List.singleton_append, List.cons.injEq] at hpq
    exact hpq.2 ▸ hq

private lemma le_of_altPow_sublist_altBlocksWord :
    ∀ {m n : ℕ} {f : ℕ → ℕ}, altPow n <+ altBlocksWord (2 * m) ta f → n ≤ m
  | 0, 0, _, _ => Nat.zero_le 0
  | 0, _ + 1, _, h => by simp [altBlocksWord_zero, altPow_succ] at h
  | _ + 1, 0, _, _ => Nat.zero_le _
  | m + 1, n + 1, f, hsub => by
    rw [Nat.mul_succ, altBlocksWord_two_add, List.append_assoc] at hsub
    have h1 : tb :: altPow n <+ List.replicate (f 1) (!ta) ++
        altBlocksWord (2 * m) ta (fun j ↦ f (j + 2)) :=
      sublist_replicate_cons_cons_append tb_ne_ta (by simpa [altPow_succ] using hsub)
    have h2 : altPow n <+ altBlocksWord (2 * m) ta (fun j ↦ f (j + 2)) := by
      rw [show (!ta) = tb by decide] at h1
      cases n with
      | zero => simp
      | succ n' => exact sublist_replicate_cons_cons_append ta_ne_tb h1
    exact Nat.succ_le_succ (le_of_altPow_sublist_altBlocksWord h2)

private lemma pos_of_altPow_sublist_altBlocksWord :
    ∀ {n : ℕ} {f : ℕ → ℕ},
      altPow n <+ altBlocksWord (2 * n) ta f → ∀ j < 2 * n, 1 ≤ f j
  | 0, _, _, j, hj => by omega
  | m + 1, f, hsub, j, hj => by
    rw [Nat.mul_succ, altBlocksWord_two_add] at hsub
    have hf0 : 1 ≤ f 0 := by
      by_contra h0
      have hf00 : f 0 = 0 := by omega
      rw [hf00, List.replicate_zero, List.nil_append, show (!ta) = tb by decide] at hsub
      have h' := sublist_replicate_head_ne ta_ne_tb (by simpa [altPow_succ] using hsub)
      have h'' : altPow (m + 1) <+ altBlocksWord (2 * m) ta fun j ↦ f (j + 2) := by
        simpa [altPow_succ] using h'
      have hle := le_of_altPow_sublist_altBlocksWord h''
      omega
    have hf1 : 1 ≤ f 1 := by
      by_contra h0
      have hf10 : f 1 = 0 := by omega
      rw [hf10, List.replicate_zero, List.append_nil] at hsub
      cases m with
      | zero =>
        simp only [Nat.mul_zero, altBlocksWord_zero, List.append_nil] at hsub
        have htb := hsub.count_le tb
        simp [altPow_succ, List.count_replicate] at htb
      | succ m' =>
        let g : ℕ → ℕ := fun t ↦ if t = 0 then f 0 + f 2 else f (t + 2)
        have hmerge : List.replicate (f 0) ta ++
            altBlocksWord (2 * (m' + 1)) ta (fun t ↦ f (t + 2)) =
            altBlocksWord (2 * (m' + 1)) ta g := by
          rw [Nat.mul_succ, altBlocksWord_two_add, altBlocksWord_two_add]
          simp only [g, ↓reduceIte, List.replicate_add, List.append_assoc]
          congr 2
        rw [hmerge] at hsub
        have hle := le_of_altPow_sublist_altBlocksWord hsub
        omega
    have hrest : altPow m <+ altBlocksWord (2 * m) ta (fun t ↦ f (t + 2)) := by
      rw [List.append_assoc, show (!ta) = tb by decide] at hsub
      have h1 := sublist_replicate_cons_cons_append tb_ne_ta (by simpa [altPow_succ] using hsub)
      cases m with
      | zero => simp
      | succ m' => exact sublist_replicate_cons_cons_append ta_ne_tb h1
    have hih := pos_of_altPow_sublist_altBlocksWord hrest
    rcases j with _ | _ | j'
    · exact hf0
    · exact hf1
    · exact hih j' (by omega)

end BlockWords

section FastKSpectrumEval

private def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allWords k).map (false :: ·) ++ (allWords k).map (true :: ·)

private def isSublistBool : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then isSublistBool xs ys else isSublistBool (x :: xs) ys

private lemma mem_allWords_iff {k : ℕ} {u : List Bool} : u ∈ allWords k ↔ u.length = k := by
  induction k generalizing u with
  | zero => simp [allWords]
  | succ k ih =>
    simp only [allWords, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [hv]
    · intro hlen
      cases u with
      | nil => simp at hlen
      | cons b v =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases b
        · exact Or.inl ⟨v, hlen, rfl⟩
        · exact Or.inr ⟨v, hlen, rfl⟩

private lemma nodup_allWords (k : ℕ) : (allWords k).Nodup := by
  induction k with
  | zero => simp [allWords]
  | succ k ih =>
    rw [allWords, List.nodup_append]
    refine ⟨ih.map (List.cons_injective), ih.map (List.cons_injective), ?_⟩
    intro u hu₁ v hv heq
    rw [List.mem_map] at hu₁ hv
    rcases hu₁ with ⟨_, _, rfl⟩
    rcases hv with ⟨_, _, rfl⟩
    simp at heq

private lemma isSublistBool_eq_true_iff {u w : List Bool} :
    isSublistBool u w = true ↔ u <+ w := by
  induction w generalizing u with
  | nil => cases u <;> simp [isSublistBool]
  | cons y ys ih =>
    cases u with
    | nil => simp [isSublistBool]
    | cons x xs =>
      simp only [isSublistBool]
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte, ih]
        exact ⟨fun h ↦ h.cons_cons x, fun h ↦ by
          cases h with
          | cons _ h' => exact (List.sublist_cons_self x xs).trans h'
          | cons_cons _ h' => exact h'⟩
      · have hbeq : (x == y) = false := beq_false_of_ne hxy
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ih]
        exact ⟨fun h ↦ h.cons y, fun h ↦ by
          cases h with
          | cons _ h' => exact h'
          | cons_cons _ _ => exact absurd rfl hxy⟩

private lemma card_kSpectrum_eq_length_filter (w : List Bool) (k : ℕ) :
    (w.kSpectrum k).card = ((allWords k).filter (fun u ↦ isSublistBool u w)).length := by
  have heq : w.kSpectrum k = ((allWords k).filter (fun u ↦ isSublistBool u w)).toFinset := by
    ext u
    simp only [List.mem_kSpectrum_iff, List.mem_toFinset, List.mem_filter, mem_allWords_iff,
      isSublistBool_eq_true_iff, and_comm]
  rw [heq, List.toFinset_card_of_nodup ((nodup_allWords k).filter _)]

end FastKSpectrumEval

section AsymptoticsProp

/-- The first asymptotic family of length-$2k$ strictly balanced words:
$\mathtt{a}^{k \bmod i}\mathtt{b}^{k \bmod i}(\mathtt{a}^{\lfloor k/i\rfloor}
\mathtt{b}^{\lfloor k/i\rfloor})^i$. -/
@[expose] def nkWord1 (i k : ℕ) : List Bool :=
  taPow (k % i) ++ tbPow (k % i) ++ wordPow (taPow (k / i) ++ tbPow (k / i)) i

lemma nkWord1_def (i k : ℕ) :
    nkWord1 i k =
      taPow (k % i) ++ tbPow (k % i) ++ wordPow (taPow (k / i) ++ tbPow (k / i)) i := rfl

/-- The second asymptotic family of length-$2k$ strictly balanced words:
$\mathtt{a}^{k \bmod i}\mathtt{b}^{k \bmod (i-1)}(\mathtt{a}^{\lfloor k/i\rfloor}
\mathtt{b}^{\lfloor k/(i-1)\rfloor})^{i-1}\mathtt{a}^{\lfloor k/i\rfloor}$. -/
@[expose] def nkWord2 (i k : ℕ) : List Bool :=
  taPow (k % i) ++ tbPow (k % (i - 1)) ++
    wordPow (taPow (k / i) ++ tbPow (k / (i - 1))) (i - 1) ++ taPow (k / i)

lemma nkWord2_def (i k : ℕ) :
    nkWord2 i k =
      taPow (k % i) ++ tbPow (k % (i - 1)) ++
        wordPow (taPow (k / i) ++ tbPow (k / (i - 1))) (i - 1) ++ taPow (k / i) := rfl

/-- `nkWord1 i k` is strictly balanced for every `i` and `k`. -/
lemma isStrictlyBalanced_nkWord1 (i k : ℕ) : isStrictlyBalanced (nkWord1 i k) := by
  rw [isStrictlyBalanced_def, nkWord1_def]
  simp [List.count_append]

/-- `nkWord1 i k` has length `2 * k` for every `i` and `k`. -/
lemma length_nkWord1 (i k : ℕ) : (nkWord1 i k).length = 2 * k := by
  have h1 := length_of_isStrictlyBalanced (isStrictlyBalanced_nkWord1 i k)
  have hc : (nkWord1 i k).count ta = k := by
    rw [nkWord1_def]
    simp only [List.count_append, count_ta_taPow, count_ta_tbPow, Nat.add_zero, count_wordPow]
    exact Nat.mod_add_div k i
  omega

/-- `nkWord2 i k` is strictly balanced for every `i` and `k`. -/
lemma isStrictlyBalanced_nkWord2 (i k : ℕ) : isStrictlyBalanced (nkWord2 i k) := by
  rw [isStrictlyBalanced_def, nkWord2_def]
  simp only [List.count_append, count_ta_taPow, count_ta_tbPow, count_wordPow,
    count_tb_taPow, count_tb_tbPow, Nat.add_zero, Nat.zero_add]
  have hdiv1 : k % i + i * (k / i) = k := Nat.mod_add_div k i
  have hdiv2 : k % (i - 1) + (i - 1) * (k / (i - 1)) = k := Nat.mod_add_div k (i - 1)
  cases i with
  | zero => simp at hdiv1 ⊢
  | succ m =>
    simp only [Nat.add_sub_cancel] at hdiv2 ⊢
    have hmul : m * (k / (m + 1)) + k / (m + 1) = (m + 1) * (k / (m + 1)) := by ring
    omega

/-- `nkWord2 i k` has length `2 * k` for every `i` and `k`. -/
lemma length_nkWord2 (i k : ℕ) : (nkWord2 i k).length = 2 * k := by
  have h1 := length_of_isStrictlyBalanced (isStrictlyBalanced_nkWord2 i k)
  have hc : (nkWord2 i k).count ta = k := by
    rw [nkWord2_def]
    simp only [List.count_append, count_ta_taPow, count_ta_tbPow, count_wordPow, Nat.add_zero]
    have hdiv1 : k % i + i * (k / i) = k := Nat.mod_add_div k i
    cases i with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hmul : m * (k / (m + 1)) + k / (m + 1) = (m + 1) * (k / (m + 1)) := by ring
      omega
  omega

private lemma nkWord1_eq_altBlocksWord (i k : ℕ) :
    nkWord1 i k = altBlocksWord (2 * i + 2) ta
      (fun j ↦ if j < 2 then k % i else k / i) := by
  rw [nkWord1_def, wordPow_eq_altBlocksWord,
    show 2 * i + 2 = (2 * i) + 2 by omega, altBlocksWord_two_add, show (!ta) = tb by decide,
    taPow_def, tbPow_def]
  simp only [Nat.reduceLT, ↓reduceIte, Nat.one_lt_ofNat, List.append_assoc]
  congr 2
  exact altBlocksWord_congr fun j _ ↦ by simp

private lemma nkWord2_eq_altBlocksWord {i : ℕ} (hi : 2 ≤ i) (k : ℕ) :
    nkWord2 i k = altBlocksWord (2 * i + 1) ta
      (fun j ↦ if j = 0 then k % i else if j = 1 then k % (i - 1)
        else if j % 2 = 0 then k / i else k / (i - 1)) := by
  have htail : ∀ n,
      altBlocksWord (2 * n) ta (fun j ↦ if j % 2 = 0 then k / i else k / (i - 1)) ++
        taPow (k / i) =
      altBlocksWord (2 * n + 1) ta
        (fun j ↦ if (j + 2) % 2 = 0 then k / i else k / (i - 1)) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.mul_zero, altBlocksWord_zero, List.nil_append, Nat.zero_add,
        altBlocksWord_succ, taPow_def]
      simp
    | succ n ih =>
      have hcongr :
          altBlocksWord (2 * n) ta (fun j ↦ if (j + 2) % 2 = 0 then k / i else k / (i - 1)) =
          altBlocksWord (2 * n) ta (fun j ↦ if j % 2 = 0 then k / i else k / (i - 1)) :=
        altBlocksWord_congr fun j _ ↦ by simp
      rw [Nat.mul_succ, altBlocksWord_two_add,
        show 2 * n + 2 + 1 = (2 * n + 1) + 2 by omega, altBlocksWord_two_add,
        List.append_assoc, List.append_assoc, hcongr, ih]
      simp only [Nat.zero_mod, ↓reduceIte, Nat.one_mod, Nat.one_ne_zero, Nat.reduceAdd,
        Nat.reduceMod, List.append_assoc]
      congr 2
      exact altBlocksWord_congr fun j _ ↦ by simp
  rw [nkWord2_def, wordPow_eq_altBlocksWord,
    show 2 * i + 1 = (2 * (i - 1) + 1) + 2 by omega, altBlocksWord_two_add,
    show (!ta) = tb by decide, taPow_def, tbPow_def, List.append_assoc, List.append_assoc,
    htail (i - 1)]
  simp only [↓reduceIte, Nat.one_ne_zero, List.append_assoc]
  have hfn : altBlocksWord (2 * (i - 1) + 1) ta
        (fun j ↦ if (j + 2) % 2 = 0 then k / i else k / (i - 1)) =
      altBlocksWord (2 * (i - 1) + 1) ta
        (fun j ↦ if j + 2 = 0 then k % i else if j + 2 = 1 then k % (i - 1)
          else if (j + 2) % 2 = 0 then k / i else k / (i - 1)) :=
    altBlocksWord_congr fun j _ ↦ by simp [show j + 2 ≠ 1 by omega]
  rw [hfn]

private lemma card_kSpectrum_altBlocksWord_two_add_le {r i k : ℕ} (g : ℕ → ℕ)
    (h0 : g 0 + 1 ≤ i) (h1 : g 1 + 1 ≤ i)
    (hrest : ∀ j, 2 ≤ j → j < r + 2 → g j + 1 ≤ k + 1) (hk : 1 ≤ k) :
    ((altBlocksWord (r + 3) ta g).kSpectrum k).card ≤ i ^ 2 * 2 ^ r * k ^ r := by
  have hle := card_kSpectrum_altBlocksWord_le (r + 2) ta g k
  have hprod : ∏ j : Fin (r + 2), (g j.1 + 1) ≤ i ^ 2 * 2 ^ r * k ^ r := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hr : (∏ j : Fin r, (g (j.1 + 2) + 1)) ≤ (2 * k) ^ r := by
      calc (∏ j : Fin r, (g (j.1 + 2) + 1))
          ≤ ∏ _j : Fin r, (k + 1) :=
            Finset.prod_le_prod fun j _ ↦ hrest _ (by omega) (by omega)
        _ = (k + 1) ^ r := by simp
        _ ≤ (2 * k) ^ r := Nat.pow_le_pow_left (by omega) r
    calc (g 0 + 1) * ((g 1 + 1) * ∏ j : Fin r, (g (j.1 + 2) + 1))
        ≤ i * (i * (2 * k) ^ r) := Nat.mul_le_mul h0 (Nat.mul_le_mul h1 hr)
      _ = i ^ 2 * 2 ^ r * k ^ r := by rw [mul_pow]; ring
  exact hle.trans hprod

private lemma card_kSpectrum_nkWord1_le {i k : ℕ} (hi : 2 ≤ i) (hk : 1 ≤ k) :
    ((nkWord1 i k).kSpectrum k).card ≤ i ^ 2 * 2 ^ (2 * i - 1) * k ^ (2 * i - 1) := by
  let g : ℕ → ℕ := fun j ↦ if j < 2 then k % i else k / i
  rw [nkWord1_eq_altBlocksWord, show 2 * i + 2 = (2 * i - 1) + 3 by omega]
  have hmod : k % i < i := Nat.mod_lt k (by omega)
  have hdiv : k / i ≤ k := Nat.div_le_self k i
  refine card_kSpectrum_altBlocksWord_two_add_le g (by simp [g]; omega) (by simp [g]; omega)
    (fun j hj _ ↦ ?_) hk
  simp only [g, show ¬ j < 2 by omega, ↓reduceIte]; omega

private lemma card_kSpectrum_nkWord2_le {i k : ℕ} (hi : 2 ≤ i) (hk : 1 ≤ k) :
    ((nkWord2 i k).kSpectrum k).card ≤ i ^ 2 * 2 ^ (2 * i - 2) * k ^ (2 * i - 2) := by
  let g : ℕ → ℕ := fun j ↦
    if j = 0 then k % i else if j = 1 then k % (i - 1)
    else if j % 2 = 0 then k / i else k / (i - 1)
  rw [nkWord2_eq_altBlocksWord hi, show 2 * i + 1 = (2 * i - 2) + 3 by omega]
  have hm1 : k % i < i := Nat.mod_lt k (by omega)
  have hm2 : k % (i - 1) < i - 1 := Nat.mod_lt k (by omega)
  have hd1 : k / i ≤ k := Nat.div_le_self k i
  have hd2 : k / (i - 1) ≤ k := Nat.div_le_self k (i - 1)
  refine card_kSpectrum_altBlocksWord_two_add_le g (by simp [g]; omega) (by simp [g]; omega)
    (fun j hj _ ↦ ?_) hk
  simp only [g, show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]
  split_ifs <;> omega

private lemma nk_lower_interval_bounds {i m k : ℕ} (hi : 2 ≤ i) (hm : i ≤ m)
    (hk : 2 * i * m ≤ k) :
    let L := ((i - 1) * k) / (i * m) + 1
    let U := (k - 1) / m
    1 ≤ L ∧ U ≤ k / i ∧
      (∀ r : Fin m → ℕ, (∀ j, r j ∈ Finset.Icc L U) →
        1 ≤ k - ∑ j : Fin m, r j ∧ k - ∑ j : Fin m, r j ≤ k / i ∧
        ∑ j : Fin m, r j ≤ k) ∧
      ((U + 1 - L : ℕ) : ℝ) ≥ (k : ℝ) / (2 * ((i * m : ℕ) : ℝ)) := by
  intro L U
  have hD_pos : 0 < i * m := Nat.mul_pos (by omega) (by omega)
  have hm_pos : 0 < m := by omega
  have h1L : 1 ≤ L := Nat.le_add_left 1 _
  have hU_le : U ≤ k / i :=
    (Nat.div_le_div_right (Nat.sub_le k 1)).trans (Nat.div_le_div_left hm (by omega))
  have hDL_gt : (i - 1) * k < (i * m) * L := by
    dsimp only [L]; rw [Nat.mul_add, Nat.mul_one]
    have hdiv := Nat.div_add_mod ((i - 1) * k) (i * m)
    have hmod := Nat.mod_lt ((i - 1) * k) hD_pos
    omega
  have hDU1_ge : i * k ≤ (i * m) * (U + 1) := by
    have hk1 : k ≤ m * (U + 1) := by
      dsimp only [U]
      have hdiv := Nat.div_add_mod (k - 1) m
      have hmod := Nat.mod_lt (k - 1) hm_pos
      have hk_pos : 1 ≤ k := by nlinarith
      rw [Nat.mul_add, Nat.mul_one]; omega
    calc i * k ≤ i * (m * (U + 1)) := Nat.mul_le_mul_left i hk1
      _ = (i * m) * (U + 1) := by ring
  have hDL_le : (i * m) * L ≤ (i - 1) * k + i * m := by
    dsimp only [L]; rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hik : (i - 1) * k + k = i * k := by
    have : i = (i - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
  have hkD : i * m ≤ k := by nlinarith
  have hLU : L ≤ U + 1 := by
    by_contra hlt
    have : (i * m) * (U + 1) < (i * m) * L := Nat.mul_lt_mul_of_pos_left (by omega) hD_pos
    omega
  have hle_mul : (i * m) * L ≤ (i * m) * (U + 1) := Nat.mul_le_mul_left (i * m) hLU
  have hwidth : k - i * m ≤ (i * m) * (U + 1 - L) := by
    rw [Nat.mul_sub_left_distrib]; omega
  refine ⟨h1L, hU_le, fun r hr ↦ ?_, ?_⟩
  · have hr_bounds : ∀ j : Fin m, L ≤ r j ∧ r j ≤ U := fun j ↦ Finset.mem_Icc.mp (hr j)
    have hsum_le : ∑ j : Fin m, r j ≤ m * U :=
      (Finset.sum_le_sum fun j _ ↦ (hr_bounds j).2).trans (by simp)
    have hmU_lt : m * U < k := by
      have hk1 : 1 ≤ k := by nlinarith
      have h1 : m * U ≤ k - 1 := Nat.mul_div_le (k - 1) m
      omega
    have hsum_ge : m * L ≤ ∑ j : Fin m, r j :=
      (by simp : m * L = ∑ _j : Fin m, L).symm ▸ Finset.sum_le_sum fun j _ ↦ (hr_bounds j).1
    have hrem_lt : i * (k - ∑ j : Fin m, r j) < k := by
      have h1 : i * (m * L) ≤ i * ∑ j : Fin m, r j := Nat.mul_le_mul_left i hsum_ge
      have h2 : i * (m * L) = (i * m) * L := by ring
      have h3 : (i - 1) * k < i * ∑ j : Fin m, r j := by omega
      have h4 : i * ∑ j : Fin m, r j ≤ i * k := Nat.mul_le_mul_left i (by omega)
      rw [Nat.mul_sub_left_distrib]; omega
    have hrem_le : k - ∑ j : Fin m, r j ≤ k / i := by
      by_contra hgt
      have h1 : i * (k / i + 1) ≤ i * (k - ∑ j : Fin m, r j) :=
        Nat.mul_le_mul_left i (by omega)
      have h2 : k < i * (k / i + 1) := by
        have hdiv := Nat.div_add_mod k i
        have hmod := Nat.mod_lt k (by omega : 0 < i)
        rw [Nat.mul_add, Nat.mul_one]; omega
      omega
    exact ⟨by omega, hrem_le, by omega⟩
  · have hcast : (k : ℝ) - ((i * m : ℕ) : ℝ) ≤ ((i * m : ℕ) : ℝ) * ((U + 1 - L : ℕ) : ℝ) := by
      have h1 := (Nat.cast_le (α := ℝ)).mpr hwidth
      rw [Nat.cast_sub hkD, Nat.cast_mul (i * m)] at h1
      exact h1
    have hk2D : 2 * ((i * m : ℕ) : ℝ) ≤ (k : ℝ) := by
      have : 2 * (i * m) ≤ k := by linarith
      exact_mod_cast this
    rw [ge_iff_le, div_le_iff₀ (by have : 0 < i * m := hD_pos; positivity)]
    nlinarith

private lemma nk_lower_bound_of_family {i m : ℕ} (hi : 2 ≤ i) (hm : i ≤ m)
    (W : ℕ → List Bool)
    (hsub : ∀ k, ∀ f : ℕ → ℕ, (∀ j ≤ m, 1 ≤ f j ∧ f j ≤ k / i) →
      altBlocksWord (m + 1) ta f <+ W k) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ((k : ℝ) / (2 * ((i * m : ℕ) : ℝ))) ^ m ≤ (((W k).kSpectrum k).card : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨2 * i * m, fun k hk ↦ ?_⟩
  obtain ⟨h1L, hU_le, hrem, hwidth⟩ := nk_lower_interval_bounds hi hm hk
  let L := ((i - 1) * k) / (i * m) + 1
  let U := (k - 1) / m
  let T : Finset (Fin m → ℕ) := Fintype.piFinset fun _ ↦ Finset.Icc L U
  let mkF : (Fin m → ℕ) → (ℕ → ℕ) := fun r j ↦
    if j = 0 then k - ∑ t : Fin m, r t
    else if h : j - 1 < m then r ⟨j - 1, h⟩ else 0
  let φ : (Fin m → ℕ) → List Bool := fun r ↦ altBlocksWord (m + 1) ta (mkF r)
  have hφ_mem : ∀ r ∈ T, φ r ∈ (W k).kSpectrum k := by
    intro r hr
    rw [Fintype.mem_piFinset] at hr
    obtain ⟨hrem1, hrem_le, hsum_le⟩ := hrem r hr
    have hbounds : ∀ j ≤ m, 1 ≤ mkF r j ∧ mkF r j ≤ k / i := by
      intro j hj
      cases j with
      | zero => exact ⟨hrem1, hrem_le⟩
      | succ j' =>
        have hrj := Finset.mem_Icc.mp (hr ⟨j', by omega⟩)
        simpa [mkF, show j' < m by omega] using ⟨h1L.trans hrj.1, hrj.2.trans hU_le⟩
    have hlen : (φ r).length = k := by
      dsimp only [φ]
      rw [length_altBlocksWord, Finset.sum_range_succ']
      have htail : ∑ j ∈ Finset.range m, mkF r (j + 1) = ∑ j : Fin m, r j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ mkF r (j + 1))]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [mkF, j.2]
      simp only [mkF, ↓reduceIte, htail]
      omega
    exact List.mem_kSpectrum_iff.mpr ⟨hsub k (mkF r) hbounds, hlen⟩
  have hφ_inj : Set.InjOn φ T := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe] at hr₁ hr₂
    rw [Fintype.mem_piFinset] at hr₁ hr₂
    have hpos : ∀ r : Fin m → ℕ, (∀ j : Fin m, r j ∈ Finset.Icc L U) →
        ∀ j < m + 1, 1 ≤ mkF r j := by
      intro r hr j hj
      cases j with
      | zero => simpa [mkF] using (hrem r hr).1
      | succ j' =>
        have hrj := Finset.mem_Icc.mp (hr ⟨j', by omega⟩)
        simpa [mkF, show j' < m by omega] using h1L.trans hrj.1
    have hinj := altBlocksWord_inj (hpos r₁ hr₁) (hpos r₂ hr₂) heq
    funext ⟨j, hj⟩
    simpa [mkF, hj] using hinj (j + 1) (by omega)
  have hTcard : T.card = (U + 1 - L) ^ m := by
    simp [T, Fintype.piFinset, Finset.card_pi, Nat.card_Icc]
  have hnat_pow : (U + 1 - L) ^ m ≤ ((W k).kSpectrum k).card := by
    calc (U + 1 - L) ^ m = T.card := hTcard.symm
      _ = (T.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ ((W k).kSpectrum k).card := Finset.card_le_card (Finset.image_subset_iff.mpr hφ_mem)
  have hreal_pow : (((U + 1 - L : ℕ) : ℝ)) ^ m ≤ (((W k).kSpectrum k).card : ℝ) := by
    exact_mod_cast hnat_pow
  exact (pow_le_pow_left₀ (by positivity) hwidth m).trans hreal_pow

private lemma isTheta_pow_of_bounds (f : ℕ → ℕ) (e C₁ C₂ : ℕ) (hC₂ : 0 < C₂)
    (hup : ∀ k ≥ 1, f k ≤ C₁ * k ^ e)
    (hlo : ∀ᶠ k : ℕ in Filter.atTop, ((k : ℝ) / (C₂ : ℝ)) ^ e ≤ (f k : ℝ)) :
    (fun k : ℕ ↦ (f k : ℝ)) =Θ[Filter.atTop] fun k : ℕ ↦ (k : ℝ) ^ e := by
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨(C₁ : ℝ), Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩,
    Asymptotics.isBigO_iff.mpr ⟨(C₂ : ℝ) ^ e, ?_⟩⟩
  · have hreal : (f k : ℝ) ≤ (C₁ : ℝ) * (k : ℝ) ^ e := by exact_mod_cast hup k hk
    simpa [Real.norm_of_nonneg (by positivity : 0 ≤ (f k : ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ e)] using hreal
  · filter_upwards [hlo] with k hk
    have hC₂_pos : (0 : ℝ) < C₂ := by exact_mod_cast hC₂
    rw [div_pow, div_le_iff₀ (pow_pos hC₂_pos _)] at hk
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ e),
      Real.norm_of_nonneg (by positivity : 0 ≤ (f k : ℝ))]
    linarith

/-- For fixed `i ≥ 2`, the `k`-spectrum of `nkWord1 i k` has cardinality `Θ(k^(2i-1))`. -/
theorem nk_theta_odd {i : ℕ} (hi : 2 ≤ i) :
    (fun k : ℕ ↦ (((nkWord1 i k).kSpectrum k).card : ℝ)) =Θ[Filter.atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (2 * i - 1) := by
  refine isTheta_pow_of_bounds (fun k ↦ ((nkWord1 i k).kSpectrum k).card) (2 * i - 1)
    (i ^ 2 * 2 ^ (2 * i - 1)) (2 * (i * (2 * i - 1)))
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
    (fun k hk ↦ card_kSpectrum_nkWord1_le hi hk) ?_
  have hlow := nk_lower_bound_of_family (m := 2 * i - 1) hi (by omega) (nkWord1 i)
    fun k f hf ↦ by
      rw [show 2 * i - 1 + 1 = 2 * i by omega]
      have hsub1 : altBlocksWord (2 * i) ta f <+
          wordPow (taPow (k / i) ++ tbPow (k / i)) i :=
        altBlocksWord_two_mul_sublist_wordPow fun j hj ↦
          ⟨(hf (2 * j) (by omega)).2, (hf (2 * j + 1) (by omega)).2⟩
      rw [nkWord1_def]
      exact hsub1.trans (List.sublist_append_right _ _)
  simpa [Nat.cast_mul] using hlow

/-- For fixed `i ≥ 2`, the `k`-spectrum of `nkWord2 i k` has cardinality `Θ(k^(2i-2))`. -/
theorem nk_theta_even {i : ℕ} (hi : 2 ≤ i) :
    (fun k : ℕ ↦ (((nkWord2 i k).kSpectrum k).card : ℝ)) =Θ[Filter.atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (2 * i - 2) := by
  refine isTheta_pow_of_bounds (fun k ↦ ((nkWord2 i k).kSpectrum k).card) (2 * i - 2)
    (i ^ 2 * 2 ^ (2 * i - 2)) (2 * (i * (2 * i - 2))) (Nat.mul_pos (by omega)
      (Nat.mul_pos (by omega) (by omega)))
    (fun k hk ↦ card_kSpectrum_nkWord2_le hi hk) ?_
  have hlow := nk_lower_bound_of_family (m := 2 * i - 2) hi (by omega) (nkWord2 i)
    fun k f hf ↦ by
      rw [show 2 * i - 2 + 1 = 2 * (i - 1) + 1 by omega]
      have hdiv_le : k / i ≤ k / (i - 1) := Nat.div_le_div_left (by omega) (by omega)
      have hsub1 : altBlocksWord (2 * (i - 1) + 1) ta f <+
          wordPow (taPow (k / i) ++ tbPow (k / (i - 1))) (i - 1) ++ taPow (k / i) :=
        altBlocksWord_two_mul_add_one_sublist
          (fun j hj ↦ ⟨(hf (2 * j) (by omega)).2, (hf (2 * j + 1) (by omega)).2.trans hdiv_le⟩)
          (hf (2 * (i - 1)) (by omega)).2
      rw [nkWord2_def, List.append_assoc]
      exact hsub1.trans (List.sublist_append_right _ _)
  simpa [Nat.cast_mul] using hlow

end AsymptoticsProp

section BoundedCompositions

/-- Weak `m`-compositions of `n` whose parts lie in `{0, ..., b}`. -/
@[expose] def weakBoundedComps (n m b : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 0 b).filter fun f ↦ ∑ j, f j = n

lemma weakBoundedComps_def (n m b : ℕ) :
    weakBoundedComps n m b =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 0 b).filter fun f ↦ ∑ j, f j = n := rfl

lemma mem_weakBoundedComps {n m b : ℕ} {f : Fin m → ℕ} :
    f ∈ weakBoundedComps n m b ↔ (∀ j, f j ≤ b) ∧ ∑ j, f j = n := by
  simp [weakBoundedComps_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Strict `m`-compositions of `n` whose parts lie in `{1, ..., b}`. -/
@[expose] def strictBoundedComps (n m b : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 b).filter fun f ↦ ∑ j, f j = n

lemma strictBoundedComps_def (n m b : ℕ) :
    strictBoundedComps n m b =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 b).filter fun f ↦ ∑ j, f j = n := rfl

lemma mem_strictBoundedComps {n m b : ℕ} {f : Fin m → ℕ} :
    f ∈ strictBoundedComps n m b ↔ (∀ j, 1 ≤ f j ∧ f j ≤ b) ∧ ∑ j, f j = n := by
  simp [strictBoundedComps_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Counterexample to the literal weak-composition claim in the bounded-composition remark under
$k \ge 3$, $i \ge 2$, and $i \mid k$: for $k = 4, i = 2$, $w_4 = (\mathtt{a}^2\mathtt{b}^2)^2$ has
$4$-spectrum of size `13`, whereas `weakBoundedComps 4 4 2` has cardinality `19`. -/
theorem composition_remark_counterexample :
    let w₄ := wordPow (taPow (4 / 2) ++ tbPow (4 / 2)) 2
    (w₄.kSpectrum 4).card = 13 ∧
      (weakBoundedComps 4 (2 * 2) (4 / 2)).card = 19 ∧
      (w₄.kSpectrum 4).card ≠ (weakBoundedComps 4 (2 * 2) (4 / 2)).card := by
  dsimp only
  rw [card_kSpectrum_eq_length_filter]
  decide

/-- When `i ∣ k`, the word `(ta^{k/i} tb^{k/i})^i` is strictly balanced of length `2 * k`. -/
lemma length_wordPow_taPow_tbPow_of_dvd {i k : ℕ} (hik : i ∣ k) :
    let w := wordPow (taPow (k / i) ++ tbPow (k / i)) i
    isStrictlyBalanced w ∧ w.length = 2 * k := by
  have hmul : i * (k / i) = k := Nat.mul_div_cancel' hik
  have hbal : isStrictlyBalanced (wordPow (taPow (k / i) ++ tbPow (k / i)) i) := by
    simp [isStrictlyBalanced_def]
  refine ⟨hbal, ?_⟩
  simp only [length_wordPow, List.length_append, length_taPow, length_tbPow]
  rw [Nat.mul_add, hmul]; omega

/-- The scattered factors of length `k` of `(ta^{k/i} tb^{k/i})^i` that contain `(ab)^i` as a
scattered factor are in bijection with strict `2i`-compositions of `k` bounded by `k / i`. -/
theorem card_kSpectrum_altPow_sublist_eq_strictBoundedComps (i k : ℕ) :
    let w := wordPow (taPow (k / i) ++ tbPow (k / i)) i
    ((w.kSpectrum k).filter (fun u ↦ altPow i <+ u)).card =
      (strictBoundedComps k (2 * i) (k / i)).card := by
  intro w
  let extend : (Fin (2 * i) → ℕ) → ℕ → ℕ := fun f j ↦ if h : j < 2 * i then f ⟨j, h⟩ else 0
  let φ : (Fin (2 * i) → ℕ) → List Bool := fun f ↦ altBlocksWord (2 * i) ta (extend f)
  have hw_blocks : w = altBlocksWord (2 * i) ta (fun _ ↦ k / i) := by
    dsimp only [w]
    rw [wordPow_eq_altBlocksWord]
    exact altBlocksWord_congr fun j _ ↦ by split_ifs <;> rfl
  have hφ_mem : ∀ f ∈ strictBoundedComps k (2 * i) (k / i),
      φ f ∈ (w.kSpectrum k).filter (fun u ↦ altPow i <+ u) := by
    intro f hf
    rw [mem_strictBoundedComps] at hf
    rw [Finset.mem_filter, List.mem_kSpectrum_iff]
    have hsub_w : φ f <+ w := by
      refine altBlocksWord_two_mul_sublist_wordPow fun j hj ↦ ?_
      exact ⟨by simpa [extend, show 2 * j < 2 * i by omega] using (hf.1 ⟨2 * j, by omega⟩).2,
        by simpa [extend, show 2 * j + 1 < 2 * i by omega] using (hf.1 ⟨2 * j + 1, by omega⟩).2⟩
    have hlen : (φ f).length = k := by
      dsimp only [φ]
      rw [length_altBlocksWord, ← Fin.sum_univ_eq_sum_range]
      simpa [extend] using hf.2
    have halt : altPow i <+ φ f := by
      have halt_eq : altPow i = altBlocksWord (2 * i) ta (fun _ ↦ 1) := by
        rw [altPow_def, show [ta, tb] = taPow 1 ++ tbPow 1 from rfl, wordPow_eq_altBlocksWord]
        exact altBlocksWord_congr fun j _ ↦ by split_ifs <;> rfl
      rw [halt_eq]
      exact altBlocksWord_two_mul_le_of_le fun j hj ↦ by simpa [extend, hj] using (hf.1 ⟨j, hj⟩).1
    exact ⟨⟨hsub_w, hlen⟩, halt⟩
  have hφ_inj : Set.InjOn φ (strictBoundedComps k (2 * i) (k / i)) := by
    intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_coe, mem_strictBoundedComps] at hf₁ hf₂
    have hinj := altBlocksWord_inj
      (fun j hj ↦ by simpa [extend, hj] using (hf₁.1 ⟨j, hj⟩).1)
      (fun j hj ↦ by simpa [extend, hj] using (hf₂.1 ⟨j, hj⟩).1) heq
    funext ⟨j, hj⟩
    simpa [extend, hj] using hinj j hj
  have hφ_surj : ∀ u ∈ (w.kSpectrum k).filter (fun u ↦ altPow i <+ u),
      ∃ f ∈ strictBoundedComps k (2 * i) (k / i), φ f = u := by
    intro u hu
    rw [Finset.mem_filter, List.mem_kSpectrum_iff] at hu
    rcases hu with ⟨⟨hu_sub, hu_len⟩, hu_alt⟩
    rw [hw_blocks, sublist_altBlocksWord_iff] at hu_sub
    rcases hu_sub with ⟨g, hg, rfl⟩
    let f : Fin (2 * i) → ℕ := fun j ↦ g j.1
    have hpos := pos_of_altPow_sublist_altBlocksWord hu_alt
    have hf_sum : ∑ j : Fin (2 * i), f j = k := by
      rw [length_altBlocksWord] at hu_len
      rwa [Fin.sum_univ_eq_sum_range]
    exact ⟨f, mem_strictBoundedComps.mpr ⟨fun j ↦ ⟨hpos j.1 j.2, hg j.1 j.2⟩, hf_sum⟩,
      altBlocksWord_congr fun j hj ↦ by simp [extend, hj, f]⟩
  have himg : (w.kSpectrum k).filter (fun u ↦ altPow i <+ u) =
      (strictBoundedComps k (2 * i) (k / i)).image φ := by
    ext u
    rw [Finset.mem_image]
    exact ⟨hφ_surj u, by rintro ⟨f, hf, rfl⟩; exact hφ_mem f hf⟩
  rw [himg, Finset.card_image_of_injOn hφ_inj]

private def totalComps (s m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (s + 1)).filter fun g ↦ ∑ j, g j = s

private lemma mem_totalComps {s m : ℕ} {g : Fin m → ℕ} :
    g ∈ totalComps s m ↔ ∑ j, g j = s := by
  simp only [totalComps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro hsum j
  rw [← hsum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

private lemma card_totalComps :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (s : ℕ), (totalComps s m).card = Nat.choose (s + m - 1) (m - 1)
  | 0, hm, _ => by omega
  | 1, _, s => by
    have heq : totalComps s 1 = {fun _ : Fin 1 ↦ s} := by
      ext g; rw [mem_totalComps, Finset.mem_singleton, funext_iff]; simp [Fin.forall_fin_one]
    rw [heq, Finset.card_singleton, Nat.sub_self, Nat.choose_zero_right]
  | m + 2, _, s => by
    have ih := card_totalComps (m := m + 1) (by omega)
    let sig := (Finset.range (s + 1)).sigma fun t ↦ totalComps (s - t) (m + 1)
    have hbij : (totalComps s (m + 2)).card = sig.card := by
      refine Finset.card_bij (fun g _ ↦ ⟨g 0, Fin.tail g⟩) ?_ ?_ ?_
      · intro g hg
        rw [mem_totalComps, Fin.sum_univ_succ] at hg
        rw [Finset.mem_sigma, Finset.mem_range, mem_totalComps]
        refine ⟨?_, ?_⟩
        · dsimp only; omega
        · dsimp only [Fin.tail]; omega
      · intro g₁ _ g₂ _ heq
        have h0 : g₁ 0 = g₂ 0 := congrArg Sigma.fst heq
        have ht : Fin.tail g₁ = Fin.tail g₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
        funext i; exact Fin.cases h0 (fun j ↦ congrFun ht j) i
      · intro p hp
        rcases p with ⟨t, h⟩
        rw [Finset.mem_sigma, Finset.mem_range, mem_totalComps] at hp
        refine ⟨Fin.cons t h, ?_, rfl⟩
        rw [mem_totalComps, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        dsimp only at hp; omega
    rw [hbij, Finset.card_sigma]
    calc ∑ t ∈ Finset.range (s + 1), (totalComps (s - t) (m + 1)).card
        = ∑ t ∈ Finset.range (s + 1), Nat.choose ((s - t) + m) m := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [ih (s - t), show s - t + (m + 1) - 1 = s - t + m by omega, Nat.add_sub_cancel]
      _ = ∑ r ∈ Finset.range (s + 1), Nat.choose (r + m) m := by
          rw [← Finset.sum_range_reflect (fun r ↦ Nat.choose (r + m) m) (s + 1)]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht_le : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          rw [show s + 1 - 1 - t = s - t by omega]
      _ = Nat.choose (s + m + 1) (m + 1) := Nat.sum_range_add_choose s m
      _ = Nat.choose (s + (m + 2) - 1) ((m + 2) - 1) := by congr 1

/-- Inclusion-exclusion formula for the number of strict `m`-compositions of `n` bounded by `b`.
Every term with `j * b > n - m` vanishes cleanly via the `if j * b ≤ n - m` guard. -/
theorem card_strictBoundedComps_eq_altSum {n m b : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((strictBoundedComps n m b).card : ℤ) =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) *
        (if j * b ≤ n - m then (Nat.choose (n - 1 - j * b) (m - 1) : ℤ) else 0) := by
  classical
  let s := n - m
  let good : Finset (Fin m → ℕ) := (totalComps s m).filter fun g ↦ ∀ j, g j < b
  have hbij : (strictBoundedComps n m b).card = good.card := by
    refine Finset.card_bij (fun f _ j ↦ f j - 1) ?_ ?_ ?_
    · intro f hf
      rw [mem_strictBoundedComps] at hf
      rcases hf with ⟨hb, hsum_eq⟩
      rw [Finset.mem_filter, mem_totalComps]
      have hsum : (∑ j : Fin m, (f j - 1)) + m = ∑ j : Fin m, f j := by
        calc (∑ j : Fin m, (f j - 1)) + m
            = ∑ j : Fin m, ((f j - 1) + 1) := by rw [Finset.sum_add_distrib]; simp
          _ = ∑ j : Fin m, f j := Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hb j).1
      refine ⟨?_, fun j ↦ by have := hb j; dsimp only; omega⟩
      dsimp only [s]; omega
    · intro f₁ hf₁ f₂ hf₂ heq
      rw [mem_strictBoundedComps] at hf₁ hf₂
      funext j
      have hj := congrFun heq j
      have h1 := (hf₁.1 j).1; have h2 := (hf₂.1 j).1
      omega
    · intro g hg
      rw [Finset.mem_filter, mem_totalComps] at hg
      refine ⟨fun j ↦ g j + 1, mem_strictBoundedComps.mpr ⟨fun j ↦ ⟨by omega, hg.2 j⟩, ?_⟩,
        funext fun j ↦ by simp⟩
      rw [Finset.sum_add_distrib]
      simp [hg.1, s]; omega
  rw [hbij]
  have hgood_sum : (good.card : ℤ) =
      ∑ g ∈ totalComps s m, if (Finset.univ.filter fun j ↦ b ≤ g j) = ∅ then (1 : ℤ) else 0 := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases h : ∀ j, g j < b
    · have hemp : (Finset.univ.filter fun j ↦ b ≤ g j) = ∅ := by ext j; simp [h j]
      simp [h, hemp]
    · have hne : (Finset.univ.filter fun j ↦ b ≤ g j) ≠ ∅ := by
        push Not at h; obtain ⟨j, hj⟩ := h
        exact Finset.ne_empty_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      simp [h, hne]
  have hpowerset_step :
      (∑ g ∈ totalComps s m,
        if (Finset.univ.filter fun j ↦ b ≤ g j) = ∅ then (1 : ℤ) else 0) =
      ∑ g ∈ totalComps s m, ∑ J : Finset (Fin m),
        if ∀ j ∈ J, b ≤ g j then (-1 : ℤ) ^ J.card else 0 := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    let B := Finset.univ.filter fun j ↦ b ≤ g j
    rw [← Finset.sum_powerset_neg_one_pow_card (x := B),
      ← Finset.sum_filter (p := fun J : Finset (Fin m) ↦ ∀ j ∈ J, b ≤ g j)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext J; simp [B, Finset.subset_iff]
  rw [hgood_sum, hpowerset_step, Finset.sum_comm]
  have hterm : ∀ J : Finset (Fin m),
      (∑ g ∈ totalComps s m, if ∀ j ∈ J, b ≤ g j then (-1 : ℤ) ^ J.card else 0) =
      (-1 : ℤ) ^ J.card *
        (if J.card * b ≤ s then (Nat.choose (n - 1 - J.card * b) (m - 1) : ℤ) else 0) := by
    intro J
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    by_cases hJb : J.card * b ≤ s
    · have hcard_eq : ((totalComps s m).filter fun g ↦ ∀ j ∈ J, b ≤ g j).card =
          (totalComps (s - J.card * b) m).card := by
        refine Finset.card_bij (fun g _ j ↦ if j ∈ J then g j - b else g j) ?_ ?_ ?_
        · intro g hg
          rw [Finset.mem_filter, mem_totalComps] at hg
          rw [mem_totalComps]
          have h1 : ∑ j ∈ J, (if j ∈ J then g j - b else g j) = ∑ j ∈ J, (g j - b) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [hj]
          have h2 : ∑ j ∈ Finset.univ \ J, (if j ∈ J then g j - b else g j) =
              ∑ j ∈ Finset.univ \ J, g j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
          have hJb_sum : J.card * b = ∑ _j ∈ J, b := by simp
          have hJsum : (∑ j ∈ J, (g j - b)) + J.card * b = ∑ j ∈ J, g j := by
            rw [hJb_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (hg.2 j hj)
          have hsplit := (Finset.sum_sdiff (f := g) (Finset.subset_univ J)).symm
          change (∑ j : Fin m, if j ∈ J then g j - b else g j) = s - J.card * b
          rw [← Finset.sum_sdiff (Finset.subset_univ J), h1, h2]
          omega
        · intro g₁ hg₁ g₂ hg₂ heq
          rw [Finset.mem_filter] at hg₁ hg₂
          funext j
          have hj := congrFun heq j
          by_cases hjJ : j ∈ J
          · simp only [hjJ, ↓reduceIte] at hj
            have h1 := hg₁.2 j hjJ; have h2 := hg₂.2 j hjJ; omega
          · simpa [hjJ] using hj
        · intro h hh
          rw [mem_totalComps] at hh
          refine ⟨fun j ↦ if j ∈ J then h j + b else h j, ?_,
            funext fun j ↦ by by_cases hj : j ∈ J <;> simp [hj]⟩
          rw [Finset.mem_filter, mem_totalComps]
          refine ⟨?_, fun j hj ↦ by simp [hj]⟩
          have h1 : ∑ j ∈ J, (if j ∈ J then h j + b else h j) = (∑ j ∈ J, h j) + J.card * b := by
            rw [show (∑ j ∈ J, if j ∈ J then h j + b else h j) = ∑ j ∈ J, (h j + b) from
              Finset.sum_congr rfl fun j hj ↦ by simp [hj], Finset.sum_add_distrib,
              Finset.sum_const, smul_eq_mul]
          have h2 : ∑ j ∈ Finset.univ \ J, (if j ∈ J then h j + b else h j) =
              ∑ j ∈ Finset.univ \ J, h j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
          have hsplit : (∑ j ∈ Finset.univ \ J, h j) + ∑ j ∈ J, h j = s - J.card * b := by
            rwa [Finset.sum_sdiff (Finset.subset_univ J)]
          change (∑ j : Fin m, if j ∈ J then h j + b else h j) = s
          rw [← Finset.sum_sdiff (Finset.subset_univ J), h1, h2]
          omega
      rw [hcard_eq, card_totalComps hm (s - J.card * b),
        ite_eq_left_iff.mpr (fun hn ↦ (hn hJb).elim)]
      congr 2; omega
    · have hemp : ((totalComps s m).filter fun g ↦ ∀ j ∈ J, b ≤ g j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro g hg hall
        rw [mem_totalComps] at hg
        have hle : J.card * b ≤ ∑ j : Fin m, g j :=
          calc J.card * b = ∑ _j ∈ J, b := by simp
            _ ≤ ∑ j ∈ J, g j := Finset.sum_le_sum hall
            _ ≤ ∑ j : Fin m, g j := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        omega
      rw [hemp, Finset.card_empty, ite_eq_right_iff.mpr (fun h ↦ (hJb h).elim)]
      simp
  simp_rw [hterm]
  let f : ℕ → ℤ := fun j ↦
    (-1 : ℤ) ^ j * (if j * b ≤ s then (Nat.choose (n - 1 - j * b) (m - 1) : ℤ) else 0)
  have hpow := Finset.sum_powerset_apply_card (α := ℤ) f (x := (Finset.univ : Finset (Fin m)))
  simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpow
  calc ∑ J : Finset (Fin m),
          (-1 : ℤ) ^ J.card *
            (if J.card * b ≤ s then (Nat.choose (n - 1 - J.card * b) (m - 1) : ℤ) else 0)
      = ∑ J : Finset (Fin m), f J.card := rfl
    _ = ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℤ) * f j := hpow
    _ = ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) *
          (if j * b ≤ s then (Nat.choose (n - 1 - j * b) (m - 1) : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f]; ring

/-- Specialized inclusion-exclusion formula for `strictBoundedComps k (2 * i) (k / i)` when
`1 ≤ i`, `i ∣ k`, and `2 * i ≤ k`. -/
theorem card_strictBoundedComps_mul_eq_altSum {i k : ℕ} (hi : 1 ≤ i) (hik : i ∣ k)
    (h2i : 2 * i ≤ k) :
    ((strictBoundedComps k (2 * i) (k / i)).card : ℤ) =
      ∑ j ∈ Finset.range i, (-1 : ℤ) ^ j * (Nat.choose (2 * i) j : ℤ) *
        (Nat.choose (k - 1 - j * (k / i)) (2 * i - 1) : ℤ) := by
  rw [card_strictBoundedComps_eq_altSum (by omega) h2i]
  have hsplit : Finset.range (2 * i + 1) = Finset.range i ∪ Finset.Ico i (2 * i + 1) := by
    simp only [Finset.range_eq_Ico]
    exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at hj₁ hj₂; omega)]
  have hzero : ∑ j ∈ Finset.Ico i (2 * i + 1), (-1 : ℤ) ^ j * (Nat.choose (2 * i) j : ℤ) *
      (if j * (k / i) ≤ k - 2 * i then (Nat.choose (k - 1 - j * (k / i)) (2 * i - 1) : ℤ)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hik_mul : i * (k / i) = k := Nat.mul_div_cancel' hik
    have hj_ge : k ≤ j * (k / i) := hik_mul.symm.trans_le (Nat.mul_le_mul_right _ hj.1)
    simp [show ¬ (j * (k / i) ≤ k - 2 * i) by omega]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hcond : j * (k / i) ≤ k - 2 * i
  · simp [hcond]
  · simp [hcond, Nat.choose_eq_zero_of_lt (by omega : k - 1 - j * (k / i) < 2 * i - 1)]

private lemma descFactorial_eq_prod_range (n d : ℕ) :
    n.descFactorial d = ∏ r ∈ Finset.range d, (n - r) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

/-- For every `i ≥ 1`, the alternating leading coefficient
`∑ j ∈ Finset.range i, (-1)^j * C(2i, j) * (i - j)^(2i - 1)` is strictly positive. -/
theorem strictBoundedComps_leading_coeff_pos {i : ℕ} (hi : 1 ≤ i) :
    (0 : ℤ) < ∑ j ∈ Finset.range i, (-1 : ℤ) ^ j * (Nat.choose (2 * i) j : ℤ) *
      ((i : ℤ) - j) ^ (2 * i - 1) := by
  let d := 2 * i - 1
  let L : ℝ := ∑ j ∈ Finset.range i, (-1 : ℝ) ^ j * (Nat.choose (2 * i) j : ℝ) *
    ((i : ℝ) - j) ^ d
  let m : ℕ → ℕ := fun t ↦ 4 * i * (t + 1)
  let seq : ℕ → ℝ := fun t ↦
    ((strictBoundedComps (m t * i) (2 * i) (m t)).card : ℝ) *
      ((Nat.factorial d : ℕ) : ℝ) / ((m t : ℝ) ^ d)
  have hlower : ∀ t : ℕ, ((Nat.factorial d : ℕ) : ℝ) / ((4 * i : ℕ) : ℝ) ^ d ≤ seq t := by
    intro t
    let a := (2 * i - 1) * (t + 1)
    let b := (2 * i + 1) * (t + 1)
    let T : Finset (Fin d → ℕ) := Fintype.piFinset fun _ ↦ Finset.Icc a b
    let φ : (Fin d → ℕ) → (Fin (2 * i) → ℕ) := fun r j ↦
      if h0 : j.1 = 0 then m t * i - ∑ s : Fin d, r s else r ⟨j.1 - 1, by omega⟩
    have hφ_mem : ∀ r ∈ T, φ r ∈ strictBoundedComps (m t * i) (2 * i) (m t) := by
      intro r hr
      rw [Fintype.mem_piFinset] at hr
      have hr_bounds : ∀ s : Fin d, a ≤ r s ∧ r s ≤ b := fun s ↦ Finset.mem_Icc.mp (hr s)
      have hsum_lo : d * a ≤ ∑ s : Fin d, r s :=
        (by simp : d * a = ∑ _s : Fin d, a).symm ▸ Finset.sum_le_sum fun s _ ↦ (hr_bounds s).1
      have hsum_hi : ∑ s : Fin d, r s ≤ d * b :=
        (Finset.sum_le_sum fun s _ ↦ (hr_bounds s).2).trans (by simp)
      have ha_ge : 1 ≤ a := Nat.mul_pos (by omega) (Nat.succ_pos t)
      have hb_le : b ≤ m t := by dsimp only [b, m]; nlinarith
      have hm_eq : m t * i = 4 * i ^ 2 * (t + 1) := by dsimp only [m]; ring
      have hdb_eq : d * b + (t + 1) = m t * i := by
        dsimp only [d, b]; rw [hm_eq]; zify [show 1 ≤ 2 * i by omega]; ring
      have hda_eq : d * a + (4 * i - 1) * (t + 1) = m t * i := by
        dsimp only [d, a]; rw [hm_eq]
        zify [show 1 ≤ 2 * i by omega, show 1 ≤ 4 * i by omega]; ring
      have h4i_le : (4 * i - 1) * (t + 1) ≤ m t :=
        Nat.mul_le_mul_right (t + 1) (Nat.sub_le (4 * i) 1)
      have hrem_ge : t + 1 ≤ m t * i - ∑ s : Fin d, r s := by omega
      have hrem_le : m t * i - ∑ s : Fin d, r s ≤ m t := by omega
      rw [mem_strictBoundedComps]
      refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases h0 : j.1 = 0
        · simp only [φ, h0, ↓reduceDIte]; omega
        · simp only [φ, h0, ↓reduceDIte]; have := hr_bounds ⟨j.1 - 1, by omega⟩; omega
      · have hcongr : (∑ j : Fin (2 * i), φ r j) =
            ∑ j : Fin (d + 1), φ r (j.cast (by omega)) := (Fin.sum_congr' _ (by omega)).symm
        have h0 : φ r ((0 : Fin (d + 1)).cast (by omega)) = m t * i - ∑ s : Fin d, r s := by
          simp [φ]
        have htail : ∑ s : Fin d, φ r ((s.succ).cast (by omega)) = ∑ s : Fin d, r s :=
          Finset.sum_congr rfl fun s _ ↦ by simp [φ]
        rw [hcongr, Fin.sum_univ_succ, h0, htail]
        omega
    have hφ_inj : Set.InjOn φ T := by
      intro r₁ _ r₂ _ heq
      funext ⟨s, hs⟩
      simpa [φ] using congrFun heq ⟨s + 1, by omega⟩
    have hTcard : T.card = (2 * (t + 1) + 1) ^ d := by
      simp only [T, Fintype.piFinset, Finset.card_map, Finset.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
      have hab : (2 * i + 1) * (t + 1) = (2 * i - 1) * (t + 1) + 2 * (t + 1) := by
        rw [show 2 * i + 1 = (2 * i - 1) + 2 by omega, Nat.add_mul]
      congr 1; dsimp only [a, b]; rw [hab]; omega
    have hnat_le : (t + 1) ^ d ≤ (strictBoundedComps (m t * i) (2 * i) (m t)).card :=
      (Nat.pow_le_pow_left (by omega) d).trans <| hTcard.symm.trans_le <|
        (Finset.card_image_of_injOn hφ_inj).symm.trans_le
          (Finset.card_le_card (Finset.image_subset_iff.mpr hφ_mem))
    have hreal_le : ((t + 1 : ℕ) : ℝ) ^ d ≤
        ((strictBoundedComps (m t * i) (2 * i) (m t)).card : ℝ) := by exact_mod_cast hnat_le
    dsimp only [seq]
    have hm_eq : (m t : ℝ) = ((4 * i : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) := by
      dsimp only [m]; push_cast; ring
    rw [hm_eq, mul_pow, le_div_iff₀ (by positivity)]
    have hmul : (((Nat.factorial d : ℕ) : ℝ) / ((4 * i : ℕ) : ℝ) ^ d) *
        (((4 * i : ℕ) : ℝ) ^ d * ((t + 1 : ℕ) : ℝ) ^ d) =
        ((Nat.factorial d : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) ^ d := by
      have : ((4 * i : ℕ) : ℝ) ^ d ≠ 0 := by positivity
      field_simp
    rw [hmul, mul_comm ((strictBoundedComps (m t * i) (2 * i) (m t)).card : ℝ)]
    exact mul_le_mul_of_nonneg_left hreal_le (by positivity)
  have htend : Filter.Tendsto seq Filter.atTop (nhds L) := by
    have hseq_fn : seq = fun t : ℕ ↦
        ∑ j ∈ Finset.range i, (-1 : ℝ) ^ j * (Nat.choose (2 * i) j : ℝ) *
          ∏ r ∈ Finset.range d, (((i : ℝ) - j) - ((1 + r : ℕ) : ℝ) / (m t : ℝ)) := by
      ext t
      have hm_2i : 2 * i ≤ m t * i :=
        Nat.mul_le_mul_right i (by dsimp only [m]; nlinarith)
      have hcard := card_strictBoundedComps_mul_eq_altSum (i := i) (k := m t * i) hi
        (dvd_mul_left i (m t)) hm_2i
      rw [Nat.mul_div_cancel _ hi] at hcard
      have hcardR : ((strictBoundedComps (m t * i) (2 * i) (m t)).card : ℝ) =
          ∑ j ∈ Finset.range i, (-1 : ℝ) ^ j * (Nat.choose (2 * i) j : ℝ) *
            (Nat.choose (m t * i - 1 - j * m t) d : ℝ) := by exact_mod_cast hcard
      dsimp only [seq]
      rw [hcardR, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hN : m t * i - 1 - j * m t = (i - j) * m t - 1 := by
        have hle : j * m t ≤ m t * i := by nlinarith
        have hsub : m t * i - j * m t = (i - j) * m t := by
          zify [hle, show j ≤ i by omega]; ring
        omega
      have hdesc : ((Nat.choose ((i - j) * m t - 1) d : ℝ) * ((Nat.factorial d : ℕ) : ℝ)) =
          ∏ r ∈ Finset.range d, (((i : ℝ) - j) * (m t : ℝ) - ((1 + r : ℕ) : ℝ)) := by
        have hnat : Nat.choose ((i - j) * m t - 1) d * Nat.factorial d =
            ∏ r ∈ Finset.range d, ((i - j) * m t - 1 - r) := by
          rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
            descFactorial_eq_prod_range]
        have hcast : ((Nat.choose ((i - j) * m t - 1) d * Nat.factorial d : ℕ) : ℝ) =
            ((∏ r ∈ Finset.range d, ((i - j) * m t - 1 - r) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        rw [hcast]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        have hle1 : 1 + r ≤ (i - j) * m t := by
          have h1 : 1 ≤ i - j := by omega
          have h2 : 4 * i ≤ m t := by dsimp only [m]; nlinarith
          have h3 : 1 + r ≤ 4 * i := by dsimp only [d] at hr; omega
          nlinarith
        have hsub1 : (i - j) * m t - 1 - r = (i - j) * m t - (1 + r) := by omega
        rw [hsub1, Nat.cast_sub hle1, Nat.cast_mul, Nat.cast_sub (by omega)]
      have hm_ne : (m t : ℝ) ≠ 0 := by dsimp only [m]; positivity
      have hpow_prod : (m t : ℝ) ^ d = ∏ _r ∈ Finset.range d, (m t : ℝ) := by simp
      calc ((-1 : ℝ) ^ j * (Nat.choose (2 * i) j : ℝ) *
              (Nat.choose (m t * i - 1 - j * m t) d : ℝ)) *
            ((Nat.factorial d : ℕ) : ℝ) / (m t : ℝ) ^ d
          = (-1 : ℝ) ^ j * (Nat.choose (2 * i) j : ℝ) *
              (((Nat.choose ((i - j) * m t - 1) d : ℝ) * ((Nat.factorial d : ℕ) : ℝ)) /
                (m t : ℝ) ^ d) := by rw [hN]; ring
        _ = (-1 : ℝ) ^ j * (Nat.choose (2 * i) j : ℝ) *
              ∏ r ∈ Finset.range d, (((i : ℝ) - j) - ((1 + r : ℕ) : ℝ) / (m t : ℝ)) := by
            rw [hdesc, hpow_prod, ← Finset.prod_div_distrib]
            congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_; field_simp
    rw [hseq_fn]
    refine tendsto_finsetSum _ fun j _ ↦ Filter.Tendsto.mul tendsto_const_nhds ?_
    have hprod_lim : (((i : ℝ) - j) ^ d) = ∏ _r ∈ Finset.range d, ((i : ℝ) - j) := by simp
    rw [hprod_lim]
    refine tendsto_finsetProd _ fun r _ ↦ ?_
    have hm_tend : Filter.Tendsto (fun t : ℕ ↦ (m t : ℝ)) Filter.atTop Filter.atTop := by
      simpa [m, Nat.cast_mul, mul_assoc] using Filter.Tendsto.const_mul_atTop
        (by positivity : (0 : ℝ) < ((4 * i : ℕ) : ℝ))
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hm_tend)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity)
    (ge_of_tendsto htend (Filter.Eventually.of_forall hlower))
  have hcast : ((∑ j ∈ Finset.range i, (-1 : ℤ) ^ j * (Nat.choose (2 * i) j : ℤ) *
      ((i : ℤ) - j) ^ d : ℤ) : ℝ) = L := by dsimp only [L]; push_cast; rfl
  exact Int.cast_pos.mp (hcast.symm ▸ hL_pos)

end BoundedCompositions

section NearTwoPowConjecture

/-- Conjectured formula for the near-maximal $k$-spectrum sizes $2^k - 2 - i$ for $k \ge 4$ and
$0 \le i \le k - 3$, realized by
$\mathtt{a}^2\mathtt{b}^2(\mathtt{a}\mathtt{b})^{k-3-i}\mathtt{b}\mathtt{a}
(\mathtt{a}\mathtt{b})^i$. -/
@[expose] def nearTwoPowConjecture : Prop :=
  ∀ k ≥ 4, ∀ i ≤ k - 3,
    ((taPow 2 ++ tbPow 2 ++ altPow (k - 3 - i) ++ [tb, ta] ++ altPow i).kSpectrum k).card =
      2 ^ k - 2 - i

lemma nearTwoPowConjecture_def :
    nearTwoPowConjecture =
      (∀ k ≥ 4, ∀ i ≤ k - 3,
        ((taPow 2 ++ tbPow 2 ++ altPow (k - 3 - i) ++ [tb, ta] ++ altPow i).kSpectrum k).card =
          2 ^ k - 2 - i) := rfl

/-- The conjectural near-`2^k` witness word is strictly balanced and has length `2 * k` when
`k ≥ 4` and `i ≤ k - 3`. -/
lemma isStrictlyBalanced_nearTwoPowWord {k i : ℕ} (hk : 4 ≤ k) (hi : i ≤ k - 3) :
    let w := taPow 2 ++ tbPow 2 ++ altPow (k - 3 - i) ++ [tb, ta] ++ altPow i
    isStrictlyBalanced w ∧ w.length = 2 * k := by
  intro w
  have ha : w.count ta = k := by
    change (taPow 2 ++ tbPow 2 ++ altPow (k - 3 - i) ++ (tbPow 1 ++ taPow 1) ++ altPow i).count
      ta = k
    simp only [List.count_append, count_ta_taPow, count_ta_tbPow, count_ta_altPow]; omega
  have hb : w.count tb = k := by
    change (taPow 2 ++ tbPow 2 ++ altPow (k - 3 - i) ++ (tbPow 1 ++ taPow 1) ++ altPow i).count
      tb = k
    simp only [List.count_append, count_tb_taPow, count_tb_tbPow, count_tb_altPow]; omega
  have hbal : isStrictlyBalanced w := by rw [isStrictlyBalanced_def, ha, hb]
  exact ⟨hbal, by rw [length_of_isStrictlyBalanced hbal, ha]⟩

/-- Concrete verification of `nearTwoPowConjecture` at `k = 4, i = 0`. -/
theorem nearTwoPow_four_zero :
    ((taPow 2 ++ tbPow 2 ++ altPow (4 - 3 - 0) ++ [tb, ta] ++ altPow 0).kSpectrum 4).card =
      2 ^ 4 - 2 - 0 := by
  rw [card_kSpectrum_eq_length_filter]; decide

/-- Concrete verification of `nearTwoPowConjecture` at `k = 4, i = 1`. -/
theorem nearTwoPow_four_one :
    ((taPow 2 ++ tbPow 2 ++ altPow (4 - 3 - 1) ++ [tb, ta] ++ altPow 1).kSpectrum 4).card =
      2 ^ 4 - 2 - 1 := by
  rw [card_kSpectrum_eq_length_filter]; decide

end NearTwoPowConjecture

section ThetaPalindromes

/-- Concrete counterexample refuting the claimed additional central $\theta$-palindrome
$\mathtt{a}^{k/2}\mathtt{b}^k\mathtt{a}^{k/2}$ at $k = 4$ (even $k \ge 3$). -/
theorem thetaPalindrome_center_counterexample :
    ¬ thetaPalindrome (taPow (4 / 2) ++ tbPow 4 ++ taPow (4 / 2)) := by
  rw [thetaPalindrome_def]; decide

/-- For every `k ≥ 2`, the ordinary palindrome `taPow (k / 2) ++ tbPow k ++ taPow (k / 2)` is
not a `θ`-palindrome. -/
theorem not_thetaPalindrome_halfPow {k : ℕ} (hk : 2 ≤ k) :
    ¬ thetaPalindrome (taPow (k / 2) ++ tbPow k ++ taPow (k / 2)) := by
  intro h
  rw [thetaPalindrome_def] at h
  have hrev : (taPow (k / 2) ++ tbPow k ++ taPow (k / 2)).reverse =
      taPow (k / 2) ++ tbPow k ++ taPow (k / 2) := by simp [List.append_assoc]
  have hflip : flipWord (taPow (k / 2) ++ tbPow k ++ taPow (k / 2)) =
      tbPow (k / 2) ++ taPow k ++ tbPow (k / 2) := by simp
  rw [hrev, hflip] at h
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.div_pos hk (by decide)))
  have h0 := congrArg List.head? h
  rw [hm, taPow_succ, tbPow_succ, List.cons_append, List.cons_append, List.cons_append,
    List.cons_append, List.head?_cons, List.head?_cons, Option.some.injEq] at h0
  exact ta_ne_tb h0

/-- Exact inductive characterization of even-length `θ`-palindromes: for `1 ≤ k` and
`w.length = 2 * k`, `w` is a `θ`-palindrome iff `w = [ta] ++ w' ++ [tb]` or
`w = [tb] ++ w' ++ [ta]` for some `θ`-palindrome `w'` of length `2 * (k - 1)`. -/
theorem thetaPalindrome_even_length_iff {k : ℕ} {w : List Bool} (hk : 1 ≤ k)
    (hlen : w.length = 2 * k) :
    thetaPalindrome w ↔
      ∃ w' : List Bool, w'.length = 2 * (k - 1) ∧ thetaPalindrome w' ∧
        (w = [ta] ++ w' ++ [tb] ∨ w = [tb] ++ w' ++ [ta]) := by
  constructor
  · intro hw
    rw [thetaPalindrome_def] at hw
    cases w with
    | nil => simp at hlen; omega
    | cons x rest =>
      have hrest_ne : rest ≠ [] := by intro hnil; subst hnil; simp at hlen; omega
      let w' := rest.dropLast
      let y := rest.getLast hrest_ne
      have hrest_eq : w' ++ [y] = rest := List.dropLast_append_getLast hrest_ne
      have hw_eq : [x] ++ w' ++ [y] = x :: rest := by
        simpa [List.append_assoc] using congrArg (x :: ·) hrest_eq
      have hw'_len : w'.length = 2 * (k - 1) := by
        have hlen' := congrArg List.length hrest_eq
        simp only [List.length_append, List.length_singleton] at hlen'
        simp only [List.length_cons] at hlen; omega
      have hrev_eq : (x :: rest).reverse = [y] ++ w'.reverse ++ [x] := by rw [← hw_eq]; simp
      have hflip_eq : flipWord (x :: rest) = [!x] ++ flipWord w' ++ [!y] := by
        rw [← hw_eq]; simp
      rw [hrev_eq, hflip_eq] at hw
      have hhead : y = !x := by simpa using congrArg List.head? hw
      have hmid_rev : w'.reverse ++ [x] = flipWord w' ++ [!y] := (List.cons.inj hw).2
      have hlen_rev : w'.reverse.length = (flipWord w').length := by simp
      have hmid : w'.reverse = flipWord w' := by
        simpa [List.take_left', hlen_rev] using congrArg (List.take w'.length) hmid_rev
      have hnta : (!ta) = tb := rfl
      have hntb : (!tb) = ta := rfl
      refine ⟨w', hw'_len, hmid, ?_⟩
      rcases eq_ta_or_tb x with rfl | rfl
      · left; rw [← hw_eq, hhead, hnta]
      · right; rw [← hw_eq, hhead, hntb]
  · rintro ⟨w', _, hw', hcase⟩
    rw [thetaPalindrome_def] at hw' ⊢
    rcases hcase with rfl | rfl <;> simp [hw']

/-- Conjectured $k$-spectrum recurrence for the $\theta$-palindrome
$w = \mathtt{a}\mathtt{b}^{k-1}\mathtt{a}^{k-1}\mathtt{b}$: $|\mathrm{ScatFact}_k(w)| = 4(k - 1)$
for $k \ge 2$, and whenever $w^R$ has $k$-spectrum of cardinality $\ell \ge 12$,
$|\mathrm{ScatFact}_{k+1}(\mathtt{a}w\mathtt{b})| = \frac{9}{4}\ell - 5$. -/
@[expose] def thetaPalindromeSpectrumConjecture : Prop :=
  (∀ k ≥ 2,
    let w := ta :: tbPow (k - 1) ++ taPow (k - 1) ++ [tb]
    (w.kSpectrum k).card = 4 * (k - 1)) ∧
    ∀ k ≥ 4, ∀ ℓ : ℕ,
      let w := ta :: tbPow (k - 1) ++ taPow (k - 1) ++ [tb]
      12 ≤ ℓ → (w.reverse.kSpectrum k).card = ℓ →
        ((([ta] ++ w ++ [tb]).kSpectrum (k + 1)).card : ℚ) = (9 : ℚ) / 4 * (ℓ : ℚ) - 5

lemma thetaPalindromeSpectrumConjecture_def :
    thetaPalindromeSpectrumConjecture =
      ((∀ k ≥ 2,
        let w := ta :: tbPow (k - 1) ++ taPow (k - 1) ++ [tb]
        (w.kSpectrum k).card = 4 * (k - 1)) ∧
        ∀ k ≥ 4, ∀ ℓ : ℕ,
          let w := ta :: tbPow (k - 1) ++ taPow (k - 1) ++ [tb]
          12 ≤ ℓ → (w.reverse.kSpectrum k).card = ℓ →
            ((([ta] ++ w ++ [tb]).kSpectrum (k + 1)).card : ℚ) = (9 : ℚ) / 4 * (ℓ : ℚ) - 5) :=
  rfl

/-- Concrete verification of `thetaPalindromeSpectrumConjecture` at `k = 4` (`ℓ = 12`). -/
theorem thetaPalindromeSpectrum_four :
    let w := ta :: tbPow (4 - 1) ++ taPow (4 - 1) ++ [tb]
    (w.kSpectrum 4).card = 4 * (4 - 1) ∧
      (w.reverse.kSpectrum 4).card = 12 ∧
      ((([ta] ++ w ++ [tb]).kSpectrum 5).card : ℚ) = (9 : ℚ) / 4 * (12 : ℚ) - 5 := by
  refine ⟨by rw [card_kSpectrum_eq_length_filter]; decide,
    by rw [card_kSpectrum_eq_length_filter]; decide, ?_⟩
  rw [show (([ta] ++ (ta :: tbPow (4 - 1) ++ taPow (4 - 1) ++ [tb]) ++ [tb]).kSpectrum 5).card =
    22 from by rw [card_kSpectrum_eq_length_filter]; decide]
  norm_num

/-- Concrete verification of `thetaPalindromeSpectrumConjecture` at `k = 5` (`ℓ = 16`). -/
theorem thetaPalindromeSpectrum_five :
    let w := ta :: tbPow (5 - 1) ++ taPow (5 - 1) ++ [tb]
    (w.kSpectrum 5).card = 4 * (5 - 1) ∧
      (w.reverse.kSpectrum 5).card = 16 ∧
      ((([ta] ++ w ++ [tb]).kSpectrum 6).card : ℚ) = (9 : ℚ) / 4 * (16 : ℚ) - 5 := by
  refine ⟨by rw [card_kSpectrum_eq_length_filter]; decide,
    by rw [card_kSpectrum_eq_length_filter]; decide, ?_⟩
  rw [show (([ta] ++ (ta :: tbPow (5 - 1) ++ taPow (5 - 1) ++ [tb]) ++ [tb]).kSpectrum 6).card =
    31 from by rw [card_kSpectrum_eq_length_filter]; decide]
  norm_num

end ThetaPalindromes

end Papers.arxiv_1904_09125

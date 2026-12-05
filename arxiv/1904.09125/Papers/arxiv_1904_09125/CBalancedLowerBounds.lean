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

/-!
# Lower Bounds and Extremal Characterizations for $k$-Spectra of Weakly-$c$-Balanced Words

This module formalizes the unary and single-$\mathtt{b}$ spectrum preliminaries, the minimal
$k$-spectrum lower bound and extremal classification for weakly-$c$-balanced words, the
spectrum-size gap for weakly-$0$-balanced words ($\Sigma_{\mathrm{wzb}}$, represented by
`isStrictlyBalanced`), and the characterization of full $k$-spectra $\Sigma^k$ via alternating
scattered factors $\{\mathtt{a}\mathtt{b}, \mathtt{b}\mathtt{a}\}^k$ from Section 3 of
`arXiv:1904.09125v2`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_09125.kSpectrum_taPow`, `Papers.arxiv_1904_09125.card_kSpectrum_taPow`,
  `Papers.arxiv_1904_09125.kSpectrum_tbPow`, `Papers.arxiv_1904_09125.card_kSpectrum_tbPow`:
  unary words have singleton $k$-spectra for $k \le n$.
- `Papers.arxiv_1904_09125.not_exists_kSpectrum_two_eq_taTa_tbTb`: $\{\mathtt{aa}, \mathtt{bb}\}$
  is not the $2$-spectrum of any binary word.
- `Papers.arxiv_1904_09125.kSpectrum_taPow_append_tb`,
  `Papers.arxiv_1904_09125.card_kSpectrum_taPow_append_tb`: $k$-spectrum of
  $\mathtt{a}^n\mathtt{b}$.
- `Papers.arxiv_1904_09125.card_kSpectrum_ge_of_isCBalanced`,
  `Papers.arxiv_1904_09125.card_kSpectrum_eq_of_mem_extremalCBalanced`,
  `Papers.arxiv_1904_09125.card_kSpectrum_eq_iff_of_isCBalanced`,
  `Papers.arxiv_1904_09125.card_kSpectrum_ge_add_three_of_strictlyBalanced`:
  minimal $(k - i)$-spectrum bound $k - c + 1$, literal counterexamples and sharp repairs.
- `Papers.arxiv_1904_09125.smallestgap_strictlyBalanced`,
  `Papers.arxiv_1904_09125.not_exists_kSpectrum_lt_or_add_two`: forbidden spectrum sizes
  $< k + 1$ and $k + 2$ for weakly-$0$-balanced words of length $2k$ ($k \ge 3$).
- `Papers.arxiv_1904_09125.arbitraryw`,
  `Papers.arxiv_1904_09125.kSpectrum_eq_univ_iff_altChoices`,
  `Papers.arxiv_1904_09125.lemfull`, `Papers.arxiv_1904_09125.lemfull_eq_univ`,
  `Papers.arxiv_1904_09125.corCmax1`: characterization of full $k$-spectra via
  $\{\mathtt{ab}, \mathtt{ba}\}^k$.

## Source correspondence

Corresponds to Section 3 (`card_c_balanced.tex:1-297`) of `arXiv:1904.09125v2`:
- `card_c_balanced.tex:4-15`: unary spectra, `not_exists_kSpectrum_two_eq_taTa_tbTb`,
  `kSpectrum_taPow_append_tb`
- `card_c_balanced.tex:21-28` (Theorem 2):
  `card_kSpectrum_ge_of_isCBalanced`, `card_kSpectrum_eq_of_mem_extremalCBalanced`,
  `lemsmallest_iff_counterexample`, `lemsmallest_moreover_counterexample`,
  `card_kSpectrum_ge_add_three_of_strictlyBalanced`, `card_kSpectrum_eq_iff_of_isCBalanced`
- `card_c_balanced.tex:182-185` (Remark 3):
  `smallestgap_strictlyBalanced`, `not_exists_kSpectrum_lt_or_add_two`
- `card_c_balanced.tex:195-201` (Theorem 4):
  `arbitraryw`, `kSpectrum_eq_univ_iff_altChoices`
- `card_c_balanced.tex:250-254` (Proposition 5):
  `lemfull`, `lemfull_eq_univ`
- `card_c_balanced.tex:287-292` (Corollary 6): `corCmax1`

## Formalization notes

Two minor literal discrepancies in Theorem 2 (`card_c_balanced.tex:21-28`) are refuted by
concrete examples and repaired sharply:
1. When $c = k - 1$ and $i = c$ (so $k - i = 1$), any word of length $k + 1$ with both letters
   has $1$-spectrum of size $2 = k - c + 1$ (`lemsmallest_iff_counterexample`); adding
   $2 \le k - i$ makes the equality characterization hold (`card_kSpectrum_eq_iff_of_isCBalanced`).
2. The "Moreover" sentence omits $\mathtt{b}^k\mathtt{a}^k$ alongside $\mathtt{a}^k\mathtt{b}^k$
   (`lemsmallest_moreover_counterexample`); excluding both extremal words yields
   $|\mathrm{ScatFact}_k(w)| \ge k + 3$ (`card_kSpectrum_ge_add_three_of_strictlyBalanced`).
-/

public section

namespace Papers.arxiv_1904_09125

open scoped List

section UnaryPreliminaries

/-- For `k ≤ n`, the `k`-spectrum of `taPow n` is the singleton `{taPow k}`. -/
theorem kSpectrum_taPow {n k : ℕ} (hk : k ≤ n) :
    (taPow n).kSpectrum k = {taPow k} := by
  rw [taPow_def, taPow_def]
  exact List.kSpectrum_replicate ta hk

/-- For `k ≤ n`, the `k`-spectrum of `taPow n` has cardinality `1`. -/
theorem card_kSpectrum_taPow {n k : ℕ} (hk : k ≤ n) :
    ((taPow n).kSpectrum k).card = 1 := by
  rw [kSpectrum_taPow hk, Finset.card_singleton]

/-- For `k ≤ n`, the `k`-spectrum of `tbPow n` is the singleton `{tbPow k}`. -/
theorem kSpectrum_tbPow {n k : ℕ} (hk : k ≤ n) :
    (tbPow n).kSpectrum k = {tbPow k} := by
  rw [tbPow_def, tbPow_def]
  exact List.kSpectrum_replicate tb hk

/-- For `k ≤ n`, the `k`-spectrum of `tbPow n` has cardinality `1`. -/
theorem card_kSpectrum_tbPow {n k : ℕ} (hk : k ≤ n) :
    ((tbPow n).kSpectrum k).card = 1 := by
  rw [kSpectrum_tbPow hk, Finset.card_singleton]

/-- No binary word has `2`-spectrum equal to `{taPow 2, tbPow 2}`. -/
theorem not_exists_kSpectrum_two_eq_taTa_tbTb :
    ¬ ∃ w : List Bool, w.kSpectrum 2 = {taPow 2, tbPow 2} := by
  rintro ⟨w, hw⟩
  have ha : taPow 2 ∈ w.kSpectrum 2 := by rw [hw]; simp
  have hb : tbPow 2 ∈ w.kSpectrum 2 := by rw [hw]; simp
  have hca : 2 ≤ w.count ta := taPow_mem_kSpectrum_iff.mp ha
  have hcb : 2 ≤ w.count tb := tbPow_mem_kSpectrum_iff.mp hb
  have hma : ta ∈ w := List.count_pos_iff.mp (by omega)
  have hmb : tb ∈ w := List.count_pos_iff.mp (by omega)
  obtain ⟨l₁, l₂, hw_eq⟩ := List.append_of_mem hma
  rw [hw_eq] at hmb
  simp only [List.mem_append, List.mem_cons] at hmb
  have htwo : [ta, tb] ∈ w.kSpectrum 2 ∨ [tb, ta] ∈ w.kSpectrum 2 := by
    rw [hw_eq]
    rcases hmb with hb1 | hEq | hb2
    · right
      rw [List.mem_kSpectrum_iff]
      refine ⟨?_, rfl⟩
      have hs1 : [tb] <+ l₁ := List.singleton_sublist.mpr hb1
      have hs2 : [ta] <+ ta :: l₂ := List.singleton_sublist.mpr (by simp)
      simpa using hs1.append hs2
    · exact (ta_ne_tb hEq.symm).elim
    · left
      rw [List.mem_kSpectrum_iff]
      refine ⟨?_, rfl⟩
      have hs1 : [ta] <+ l₁ ++ [ta] := List.singleton_sublist.mpr (by simp)
      have hs2 : [tb] <+ l₂ := List.singleton_sublist.mpr hb2
      simpa [List.append_assoc] using hs1.append hs2
  rw [hw] at htwo
  simp only [Finset.mem_insert, Finset.mem_singleton] at htwo
  revert htwo
  decide

/-- For `1 ≤ k ≤ n`, `(taPow n ++ [tb]).kSpectrum k = {taPow k, taPow (k - 1) ++ [tb]}`. -/
theorem kSpectrum_taPow_append_tb {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (taPow n ++ [tb]).kSpectrum k = {taPow k, taPow (k - 1) ++ [tb]} := by
  have htb1 : [tb] = tbPow 1 := by simp
  rw [htb1]
  ext u
  rw [mem_kSpectrum_taPow_append_tbPow_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r, s, _, hs, hrs, rfl⟩
    have hs01 : s = 0 ∨ s = 1 := by omega
    rcases hs01 with rfl | rfl
    · left
      have hrk : r = k := by omega
      subst hrk
      simp
    · right
      have hrk : r = k - 1 := by omega
      subst hrk
      simp
  · rintro (rfl | rfl)
    · exact ⟨k, 0, hkn, by omega, by omega, by simp⟩
    · exact ⟨k - 1, 1, by omega, by omega, by omega, by simp⟩

/-- For `1 ≤ k ≤ n`, `(taPow n ++ [tb]).kSpectrum k` has cardinality `2`. -/
theorem card_kSpectrum_taPow_append_tb {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((taPow n ++ [tb]).kSpectrum k).card = 2 := by
  rw [kSpectrum_taPow_append_tb hk1 hkn]
  have hne : taPow k ≠ taPow (k - 1) ++ [tb] := by
    intro h
    have hc := congrArg (List.count tb) h
    have h1 : (taPow k).count tb = 0 := count_tb_taPow k
    have h2 : (taPow (k - 1) ++ [tb]).count tb = 1 := by
      rw [List.count_append, count_tb_taPow, List.count_singleton_self]
    omega
  exact Finset.card_pair hne

end UnaryPreliminaries

section MinimalSpectrumHelpers

private lemma exists_sublist_counts :
    ∀ (w : List Bool) (a b : ℕ), a ≤ w.count ta → b ≤ w.count tb →
      ∃ u : List Bool, u <+ w ∧ u.count ta = a ∧ u.count tb = b
  | [], a, b, ha, hb => by
    simp only [List.count_nil] at ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    exact ⟨[], List.Sublist.refl [], rfl, rfl⟩
  | false :: xs, a, b, ha, hb => by
    have ha' : a ≤ xs.count ta + 1 := by
      rwa [show (false :: xs).count ta = xs.count ta + 1 from List.count_cons_self] at ha
    have hb' : b ≤ xs.count tb := by
      rwa [show (false :: xs).count tb = xs.count tb from List.count_cons_of_ne ta_ne_tb] at hb
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨u, husub, hua, hub⟩ := exists_sublist_counts xs 0 b (Nat.zero_le _) hb'
      exact ⟨u, husub.cons false, hua, hub⟩
    · obtain ⟨u, husub, hua, hub⟩ := exists_sublist_counts xs (a - 1) b (by omega) hb'
      refine ⟨ta :: u, husub.cons_cons false, ?_, ?_⟩
      · rw [List.count_cons_self, hua]
        omega
      · rwa [List.count_cons_of_ne ta_ne_tb]
  | true :: xs, a, b, ha, hb => by
    have ha' : a ≤ xs.count ta := by
      rwa [show (true :: xs).count ta = xs.count ta from List.count_cons_of_ne tb_ne_ta] at ha
    have hb' : b ≤ xs.count tb + 1 := by
      rwa [show (true :: xs).count tb = xs.count tb + 1 from List.count_cons_self] at hb
    by_cases hb0 : b = 0
    · subst hb0
      obtain ⟨u, husub, hua, hub⟩ := exists_sublist_counts xs a 0 ha' (Nat.zero_le _)
      exact ⟨u, husub.cons true, hua, hub⟩
    · obtain ⟨u, husub, hua, hub⟩ := exists_sublist_counts xs a (b - 1) ha' (by omega)
      refine ⟨tb :: u, husub.cons_cons true, ?_, ?_⟩
      · rwa [List.count_cons_of_ne tb_ne_ta]
      · rw [List.count_cons_self, hub]
        omega

private lemma exists_mem_kSpectrum_count_tb {w : List Bool} {L s : ℕ}
    (hs : s ≤ L) (hsb : s ≤ w.count tb) (hsa : L - s ≤ w.count ta) :
    ∃ u ∈ w.kSpectrum L, u.count tb = s := by
  obtain ⟨u, husub, hua, hub⟩ := exists_sublist_counts w (L - s) s hsa hsb
  have hlen : u.length = L := by
    have := count_ta_add_count_tb u
    omega
  exact ⟨u, List.mem_kSpectrum_iff.mpr ⟨husub, hlen⟩, hub⟩

private lemma exists_finset_kSpectrum_count_tb (w : List Bool) (L : ℕ) (T : Finset ℕ)
    (hT : ∀ s ∈ T, s ≤ w.count tb ∧ s ≤ L ∧ L - s ≤ w.count ta) :
    ∃ S : Finset (List Bool), S ⊆ w.kSpectrum L ∧ S.card = T.card ∧
      ∀ u ∈ S, u.count tb ∈ T := by
  classical
  have hEx : ∀ s : ℕ, ∃ u : List Bool,
      s ∈ T → u ∈ w.kSpectrum L ∧ u.count tb = s := by
    intro s
    by_cases hs : s ∈ T
    · obtain ⟨h1, h2, h3⟩ := hT s hs
      obtain ⟨u, hum, huc⟩ := exists_mem_kSpectrum_count_tb h2 h1 h3
      exact ⟨u, fun _ ↦ ⟨hum, huc⟩⟩
    · exact ⟨[], fun h ↦ (hs h).elim⟩
  let g : ℕ → List Bool := fun s ↦ (hEx s).choose
  have hg : ∀ s ∈ T, g s ∈ w.kSpectrum L ∧ (g s).count tb = s :=
    fun s hs ↦ (hEx s).choose_spec hs
  have hinj : Set.InjOn g T := by
    intro s₁ hs₁ s₂ hs₂ hgs
    have h1 := (hg s₁ hs₁).2
    have h2 := (hg s₂ hs₂).2
    rw [hgs] at h1
    exact h1.symm.trans h2
  refine ⟨T.image g, ?_, Finset.card_image_of_injOn hinj, ?_⟩
  · intro u hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    exact (hg s hs).1
  · intro u hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    rwa [(hg s hs).2]

private lemma eq_tbPow_taPow_tbPow_of_no_ta_tb_ta :
    ∀ w : List Bool,
      (¬ ∃ x y : List Bool, w = x ++ tb :: y ∧ 1 ≤ x.count ta ∧ 1 ≤ y.count ta) →
      ∃ m₁ m₂ : ℕ, w = tbPow m₁ ++ taPow (w.count ta) ++ tbPow m₂
  | [], _ => ⟨0, 0, by simp⟩
  | false :: xs, hno => by
    have hno' : ¬ ∃ x y : List Bool, xs = x ++ tb :: y ∧ 1 ≤ x.count ta ∧ 1 ≤ y.count ta := by
      rintro ⟨x, y, rfl, hx, hy⟩
      refine hno ⟨false :: x, y, rfl, ?_, hy⟩
      rw [show (false :: x).count ta = x.count ta + 1 from List.count_cons_self]
      omega
    obtain ⟨m₁, m₂, hxs⟩ := eq_tbPow_taPow_tbPow_of_no_ta_tb_ta xs hno'
    by_cases hm₁ : m₁ = 0
    · subst hm₁
      refine ⟨0, m₂, ?_⟩
      simp only [tbPow_zero, List.nil_append] at hxs ⊢
      have hct : (false :: xs).count ta = xs.count ta + 1 := List.count_cons_self
      rw [hct, taPow_succ]
      exact congrArg (false :: ·) hxs
    · have hxsc : xs.count ta = 0 := by
        by_contra hpos
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm₁
        have hxs' : xs = tb :: (tbPow m' ++ taPow (xs.count ta) ++ tbPow m₂) := by
          rw [hxs, hm', tbPow_succ]
          simp [List.append_assoc]
        have hca1 : ([ta] : List Bool).count ta = 1 := by decide
        refine hno ⟨[ta], tbPow m' ++ taPow (xs.count ta) ++ tbPow m₂, ?_, by omega, ?_⟩
        · simpa using congrArg (false :: ·) hxs'
        · simp only [List.count_append, count_ta_tbPow, count_ta_taPow, Nat.zero_add,
            Nat.add_zero]
          omega
      refine ⟨0, m₁ + m₂, ?_⟩
      have hct : (false :: xs).count ta = 1 := by
        rw [show (false :: xs).count ta = xs.count ta + 1 from List.count_cons_self, hxsc]
      have hxs' : xs = tbPow (m₁ + m₂) := by
        rw [hxs, hxsc, taPow_zero, List.append_nil, ← tbPow_add]
      rw [hct, tbPow_zero, List.nil_append, taPow_succ, taPow_zero, List.singleton_append, hxs']
  | true :: xs, hno => by
    have hno' : ¬ ∃ x y : List Bool, xs = x ++ tb :: y ∧ 1 ≤ x.count ta ∧ 1 ≤ y.count ta := by
      rintro ⟨x, y, rfl, hx, hy⟩
      refine hno ⟨true :: x, y, rfl, ?_, hy⟩
      rwa [show (true :: x).count ta = x.count ta from List.count_cons_of_ne tb_ne_ta]
    obtain ⟨m₁, m₂, hxs⟩ := eq_tbPow_taPow_tbPow_of_no_ta_tb_ta xs hno'
    refine ⟨m₁ + 1, m₂, ?_⟩
    have hct : (true :: xs).count ta = xs.count ta := List.count_cons_of_ne tb_ne_ta
    rw [hct, tbPow_succ, List.cons_append, List.cons_append]
    exact congrArg (tb :: ·) hxs

private lemma two_count_tb_one_mem_kSpectrum {w : List Bool} {k L : ℕ}
    (hL2 : 2 ≤ L) (hLk : L ≤ k) (hca : w.count ta = k)
    (hne1 : w ≠ taPow k ++ tbPow (w.count tb))
    (hne2 : w ≠ tbPow (w.count tb) ++ taPow k) :
    ∃ u₁ u₂ : List Bool, u₁ ∈ w.kSpectrum L ∧ u₂ ∈ w.kSpectrum L ∧
      u₁.count tb = 1 ∧ u₂.count tb = 1 ∧ u₁ ≠ u₂ := by
  by_cases hsplit : ∃ x y : List Bool, w = x ++ tb :: y ∧ 1 ≤ x.count ta ∧ 1 ≤ y.count ta
  · obtain ⟨x, y, hw_eq, hx, hy⟩ := hsplit
    have hxy_ta : x.count ta + y.count ta = k := by
      rw [hw_eq, List.count_append, List.count_cons_of_ne tb_ne_ta] at hca
      exact hca
    let mkU : ℕ → List Bool := fun r ↦ taPow r ++ tb :: taPow (L - 1 - r)
    have hmkU_mem : ∀ r, r ≤ L - 1 → r ≤ x.count ta → L - 1 - r ≤ y.count ta →
        mkU r ∈ w.kSpectrum L ∧ (mkU r).count tb = 1 := by
      intro r hrL hrx hry
      have hsub1 : taPow r <+ x := taPow_sublist_iff.mpr hrx
      have hsub2 : taPow (L - 1 - r) <+ y := taPow_sublist_iff.mpr hry
      have hsub : mkU r <+ w := by
        rw [hw_eq]
        exact hsub1.append (hsub2.cons_cons tb)
      have hlen : (mkU r).length = L := by
        simp [mkU]
        omega
      have htb : (mkU r).count tb = 1 := by
        rw [show mkU r = taPow r ++ tb :: taPow (L - 1 - r) from rfl, List.count_append,
          count_tb_taPow, List.count_cons_self, count_tb_taPow]
      exact ⟨List.mem_kSpectrum_iff.mpr ⟨hsub, hlen⟩, htb⟩
    have hmkU_ne : ∀ r₁ r₂, r₁ < r₂ → mkU r₁ ≠ mkU r₂ := by
      intro r₁ r₂ hlt heq
      have hget := congrArg (fun l : List Bool ↦ l[r₁]?) heq
      have h1 : (mkU r₁)[r₁]? = some tb := by
        simp [mkU]
      have h2 : (mkU r₂)[r₁]? = some ta := by
        have hr₁_lt : r₁ < (taPow r₂).length := by simpa using hlt
        rw [List.getElem?_append_left hr₁_lt, taPow_def, List.getElem?_replicate,
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hlt))]
      rw [h1, h2, Option.some.injEq] at hget
      exact tb_ne_ta hget
    by_cases hLy : L - 1 ≤ y.count ta
    · obtain ⟨hm1, hb1⟩ := hmkU_mem 0 (Nat.zero_le _) (Nat.zero_le _) hLy
      obtain ⟨hm2, hb2⟩ := hmkU_mem 1 (by omega) hx (by omega)
      exact ⟨mkU 0, mkU 1, hm1, hm2, hb1, hb2, hmkU_ne 0 1 Nat.zero_lt_one⟩
    · have hy_lt : y.count ta < L - 1 := by omega
      let r₁ := L - 1 - y.count ta
      let r₂ := L - y.count ta
      obtain ⟨hm1, hb1⟩ := hmkU_mem r₁ (by omega) (by omega) (by omega)
      obtain ⟨hm2, hb2⟩ := hmkU_mem r₂ (by omega) (by omega) (by omega)
      exact ⟨mkU r₁, mkU r₂, hm1, hm2, hb1, hb2, hmkU_ne r₁ r₂ (by omega)⟩
  · obtain ⟨m₁, m₂, hw⟩ := eq_tbPow_taPow_tbPow_of_no_ta_tb_ta w hsplit
    rw [hca] at hw
    have hm₁_pos : 1 ≤ m₁ := by
      by_contra h0
      have hm₁0 : m₁ = 0 := by omega
      apply hne1
      simp only [hw, hm₁0, tbPow_zero, List.nil_append, List.count_append,
        count_tb_taPow, count_tb_tbPow, Nat.zero_add]
    have hm₂_pos : 1 ≤ m₂ := by
      by_contra h0
      have hm₂0 : m₂ = 0 := by omega
      apply hne2
      simp only [hw, hm₂0, tbPow_zero, List.append_nil, List.count_append,
        count_tb_tbPow, count_tb_taPow, Nat.add_zero]
    let u₁ : List Bool := tb :: taPow (L - 1)
    let u₂ : List Bool := taPow (L - 1) ++ [tb]
    have hu₁_sub : u₁ <+ w := by
      rw [hw]
      have h1 : tbPow 1 <+ tbPow m₁ := by
        rw [tbPow_def, tbPow_def]
        exact (List.replicate_sublist_replicate tb).mpr hm₁_pos
      have h2 : taPow (L - 1) <+ taPow k := by
        rw [taPow_def, taPow_def]
        exact (List.replicate_sublist_replicate ta).mpr (by omega)
      have h12 : [tb] ++ taPow (L - 1) <+ tbPow m₁ ++ taPow k := by
        simpa using h1.append h2
      exact h12.trans (List.sublist_append_left _ _)
    have hu₂_sub : u₂ <+ w := by
      rw [hw]
      have h1 : taPow (L - 1) <+ taPow k := by
        rw [taPow_def, taPow_def]
        exact (List.replicate_sublist_replicate ta).mpr (by omega)
      have h2 : [tb] <+ tbPow m₂ := by
        rw [tbPow_def]
        simpa using (List.replicate_sublist_replicate tb).mpr hm₂_pos
      have h12 : u₂ <+ taPow k ++ tbPow m₂ := h1.append h2
      simpa [List.append_assoc] using h12.trans (List.sublist_append_right (tbPow m₁) _)
    have hu₁_len : u₁.length = L := by simp [u₁]; omega
    have hu₂_len : u₂.length = L := by simp [u₂]; omega
    have hu₁_tb : u₁.count tb = 1 := by
      rw [show u₁ = tb :: taPow (L - 1) from rfl, List.count_cons_self, count_tb_taPow]
    have hu₂_tb : u₂.count tb = 1 := by
      rw [show u₂ = taPow (L - 1) ++ [tb] from rfl, List.count_append, count_tb_taPow,
        List.count_singleton_self]
    have hu_ne : u₁ ≠ u₂ := by
      intro heq
      obtain ⟨m, hm⟩ : ∃ m, L - 1 = m + 1 := ⟨L - 2, by omega⟩
      have heq' := congrArg List.head? heq
      rw [show u₁ = tb :: taPow (L - 1) from rfl,
        show u₂ = taPow (m + 1) ++ [tb] by simp [u₂, hm], taPow_succ, List.cons_append] at heq'
      simp only [List.head?_cons, Option.some.injEq] at heq'
      exact tb_ne_ta heq'
    exact ⟨u₁, u₂, List.mem_kSpectrum_iff.mpr ⟨hu₁_sub, hu₁_len⟩,
      List.mem_kSpectrum_iff.mpr ⟨hu₂_sub, hu₂_len⟩, hu₁_tb, hu₂_tb, hu_ne⟩

private lemma card_kSpectrum_ge_of_counts {w : List Bool} {k c L : ℕ}
    (hcL : k - c ≤ L) (hLk : L ≤ k)
    (hca : w.count ta = k) (hcb : w.count tb = k - c) :
    k - c + 1 ≤ (w.kSpectrum L).card := by
  let T := Finset.range (k - c + 1)
  obtain ⟨S, hsub, hScard, _⟩ := exists_finset_kSpectrum_count_tb w L T fun s hs ↦ by
    have hs_le : s ≤ k - c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    exact ⟨by omega, by omega, by omega⟩
  calc k - c + 1
      = T.card := (Finset.card_range _).symm
    _ = S.card := hScard.symm
    _ ≤ (w.kSpectrum L).card := Finset.card_le_card hsub

private lemma card_kSpectrum_ge_add_two_of_counts {w : List Bool} {k c L : ℕ}
    (hL2 : 2 ≤ L) (hc : c ≤ k - 1) (hcL : k - c ≤ L) (hLk : L ≤ k)
    (hca : w.count ta = k) (hcb : w.count tb = k - c)
    (hne1 : w ≠ taPow k ++ tbPow (k - c)) (hne2 : w ≠ tbPow (k - c) ++ taPow k) :
    k - c + 2 ≤ (w.kSpectrum L).card := by
  obtain ⟨u₁, u₂, hm1, hm2, hb1, hb2, hne⟩ :=
    two_count_tb_one_mem_kSpectrum hL2 hLk hca (hcb ▸ hne1) (hcb ▸ hne2)
  let T := (Finset.range (k - c + 1)).erase 1
  obtain ⟨S, hsubS, hScard, hSct⟩ := exists_finset_kSpectrum_count_tb w L T fun s hs ↦ by
    have hs_le : s ≤ k - c := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hs))
    exact ⟨by omega, by omega, by omega⟩
  have hdisj : Disjoint {u₁, u₂} S := by
    rw [Finset.disjoint_left]
    intro u hu huS
    have hct := hSct u huS
    simp only [T, Finset.mem_erase] at hct
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega
  have hsub_all : {u₁, u₂} ∪ S ⊆ w.kSpectrum L := by
    refine Finset.union_subset ?_ hsubS
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have h1mem : 1 ∈ Finset.range (k - c + 1) := Finset.mem_range.mpr (by omega)
  have hTcard : T.card = k - c := by
    rw [Finset.card_erase_of_mem h1mem, Finset.card_range]
    omega
  have hle := Finset.card_le_card hsub_all
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne, hScard, hTcard] at hle
  omega

private lemma card_kSpectrum_taPow_append_tbPow_of_le {p q ℓ : ℕ} (hq : q ≤ ℓ) (hℓp : ℓ ≤ p) :
    ((taPow p ++ tbPow q).kSpectrum ℓ).card = q + 1 := by
  let f : Fin (q + 1) → List Bool := fun s ↦ taPow (ℓ - s.1) ++ tbPow s.1
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ h
    ext
    exact (taPow_append_tbPow_inj h).2
  have himg : (taPow p ++ tbPow q).kSpectrum ℓ = Finset.univ.image f := by
    ext u
    rw [mem_kSpectrum_taPow_append_tbPow_iff, Finset.mem_image]
    constructor
    · rintro ⟨r, s, _, hs, hrs, rfl⟩
      refine ⟨⟨s, by omega⟩, Finset.mem_univ _, ?_⟩
      simp [f, show r = ℓ - s by omega]
    · rintro ⟨s, _, rfl⟩
      exact ⟨ℓ - s.1, s.1, by omega, by omega, by omega, rfl⟩
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma card_kSpectrum_taPow_append_tbPow_of_le' {p q ℓ : ℕ} (hp : p ≤ ℓ) (hℓq : ℓ ≤ q) :
    ((taPow p ++ tbPow q).kSpectrum ℓ).card = p + 1 := by
  have hrev : (taPow p ++ tbPow q).reverse = tbPow q ++ taPow p := by simp
  have hflip : flipWord (tbPow q ++ taPow p) = taPow q ++ tbPow p := by simp
  rw [← List.card_kSpectrum_reverse, hrev, ← card_kSpectrum_flipWord, hflip]
  exact card_kSpectrum_taPow_append_tbPow_of_le hp hℓq

end MinimalSpectrumHelpers

section MinimalSpectrum

/-- Lower bound `|(w.kSpectrum (k - i))| ≥ k - c + 1` for a `c`-balanced word `w` of length
`2 * k - c` when `c ≤ k - 1` and `i ≤ c`. -/
theorem card_kSpectrum_ge_of_isCBalanced {k c i : ℕ} {w : List Bool}
    (hc : c ≤ k - 1) (hi : i ≤ c)
    (hw : isCBalanced c w) (hlen : w.length = 2 * k - c) :
    k - c + 1 ≤ (w.kSpectrum (k - i)).card := by
  rcases counts_of_isCBalanced_length (by omega) hw hlen with ⟨hca, hcb⟩ | ⟨hca, hcb⟩
  · exact card_kSpectrum_ge_of_counts (by omega) (by omega) hca hcb
  · rw [← card_kSpectrum_flipWord]
    exact card_kSpectrum_ge_of_counts (by omega) (by omega)
      (by simpa [count_ta_flipWord] using hcb) (by simpa [count_tb_flipWord] using hca)

/-- Each of the four extremal `c`-balanced words of length `2 * k - c` has `(k - i)`-spectrum of
cardinality `k - c + 1` whenever `i ≤ c`. -/
theorem card_kSpectrum_eq_of_mem_extremalCBalanced {k c i : ℕ} {w : List Bool}
    (hi : i ≤ c)
    (hw : w ∈ ({taPow k ++ tbPow (k - c), taPow (k - c) ++ tbPow k,
        tbPow k ++ taPow (k - c), tbPow (k - c) ++ taPow k} : Finset (List Bool))) :
    (w.kSpectrum (k - i)).card = k - c + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  have h1 : k - c ≤ k - i := by omega
  have h2 : k - i ≤ k := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · exact card_kSpectrum_taPow_append_tbPow_of_le h1 h2
  · exact card_kSpectrum_taPow_append_tbPow_of_le' h1 h2
  · have hrev : (tbPow k ++ taPow (k - c)).reverse = taPow (k - c) ++ tbPow k := by simp
    rw [← List.card_kSpectrum_reverse, hrev]
    exact card_kSpectrum_taPow_append_tbPow_of_le' h1 h2
  · have hrev : (tbPow (k - c) ++ taPow k).reverse = taPow k ++ tbPow (k - c) := by simp
    rw [← List.card_kSpectrum_reverse, hrev]
    exact card_kSpectrum_taPow_append_tbPow_of_le h1 h2

/-- Counterexample showing the equality characterization of `lemsmallest` fails when `c = k - 1`
and `i = c` (so `k - i = 1`): `[ta, tb, ta, ta]` is `2`-balanced of length `2 * 3 - 2` with
`1`-spectrum of size `2 = 3 - 2 + 1`, yet is not one of the four extremal words. -/
theorem lemsmallest_iff_counterexample :
    isCBalanced 2 [ta, tb, ta, ta] ∧ ([ta, tb, ta, ta] : List Bool).length = 2 * 3 - 2 ∧
      (([ta, tb, ta, ta] : List Bool).kSpectrum (3 - 2)).card = 3 - 2 + 1 ∧
      ([ta, tb, ta, ta] : List Bool) ∉
        ({taPow 3 ++ tbPow 1, taPow 1 ++ tbPow 3, tbPow 3 ++ taPow 1,
          tbPow 1 ++ taPow 3} : Finset (List Bool)) := by
  decide

/-- Counterexample showing the literal "Moreover" clause of `lemsmallest` omits
`tbPow k ++ taPow k`: for `k = 3`, `tbPow 3 ++ taPow 3` is strictly balanced of length `6`,
distinct from `taPow 3 ++ tbPow 3`, and has `3`-spectrum of cardinality `4 < 6`. -/
theorem lemsmallest_moreover_counterexample :
    isStrictlyBalanced (tbPow 3 ++ taPow 3) ∧ (tbPow 3 ++ taPow 3).length = 2 * 3 ∧
      tbPow 3 ++ taPow 3 ≠ taPow 3 ++ tbPow 3 ∧
      ((tbPow 3 ++ taPow 3).kSpectrum 3).card < 3 + 3 := by
  decide

/-- Repaired "Moreover" lower bound: any strictly balanced word `w` of length `2 * k` (`3 ≤ k`)
other than `taPow k ++ tbPow k` and `tbPow k ++ taPow k` satisfies `k + 3 ≤ (w.kSpectrum k).card`.
-/
theorem card_kSpectrum_ge_add_three_of_strictlyBalanced {k : ℕ} {w : List Bool}
    (hk : 3 ≤ k) (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k)
    (hne1 : w ≠ taPow k ++ tbPow k) (hne2 : w ≠ tbPow k ++ taPow k) :
    k + 3 ≤ (w.kSpectrum k).card := by
  obtain ⟨hca, hcb⟩ := counts_of_isStrictlyBalanced_length hw hlen
  have hflip_ne1 : flipWord w ≠ taPow k ++ tbPow k := by
    intro h
    apply hne2
    have h' := congrArg flipWord h
    simpa using h'
  have hflip_ne2 : flipWord w ≠ tbPow k ++ taPow k := by
    intro h
    apply hne1
    have h' := congrArg flipWord h
    simpa using h'
  obtain ⟨u₁, u₂, hu1m, hu2m, hu1b, hu2b, hu_ne⟩ :=
    two_count_tb_one_mem_kSpectrum (k := k) (L := k) (by omega) le_rfl hca
      (by simpa [hcb] using hne1) (by simpa [hcb] using hne2)
  obtain ⟨v₁', v₂', hv1m', hv2m', hv1b', hv2b', hv_ne'⟩ :=
    two_count_tb_one_mem_kSpectrum (w := flipWord w) (k := k) (L := k) (by omega) le_rfl
      (by simpa [count_ta_flipWord] using hcb)
      (by simpa [count_tb_flipWord, hca] using hflip_ne1)
      (by simpa [count_tb_flipWord, hca] using hflip_ne2)
  let v₁ := flipWord v₁'
  let v₂ := flipWord v₂'
  have hv1m : v₁ ∈ w.kSpectrum k := by
    have hmem : flipWord v₁ ∈ (flipWord w).kSpectrum k := by simpa [v₁] using hv1m'
    rw [kSpectrum_flipWord] at hmem
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
    exact flipWord_inj.mp heq ▸ hu
  have hv2m : v₂ ∈ w.kSpectrum k := by
    have hmem : flipWord v₂ ∈ (flipWord w).kSpectrum k := by simpa [v₂] using hv2m'
    rw [kSpectrum_flipWord] at hmem
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
    exact flipWord_inj.mp heq ▸ hu
  have hv1b : v₁.count tb = k - 1 := by
    have hlen' : v₁'.length = k := List.length_of_mem_kSpectrum hv1m'
    have hsum := count_ta_add_count_tb v₁'
    simp only [v₁, count_tb_flipWord]
    omega
  have hv2b : v₂.count tb = k - 1 := by
    have hlen' : v₂'.length = k := List.length_of_mem_kSpectrum hv2m'
    have hsum := count_ta_add_count_tb v₂'
    simp only [v₂, count_tb_flipWord]
    omega
  have hv_ne : v₁ ≠ v₂ := fun h ↦ hv_ne' (flipWord_inj.mp h)
  let T := ((Finset.range (k + 1)).erase 1).erase (k - 1)
  obtain ⟨S, hsubS, hScard, hSct⟩ := exists_finset_kSpectrum_count_tb w k T fun s hs ↦ by
    have hsT : s ∈ Finset.range (k + 1) :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
    have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsT)
    exact ⟨by omega, hs_le, by omega⟩
  have hne_uv : ∀ u ∈ ({u₁, u₂} : Finset (List Bool)), ∀ v ∈ ({v₁, v₂} : Finset (List Bool)),
      u ≠ v := by
    intro u hu v hv heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    have hub : u.count tb = 1 := by rcases hu with rfl | rfl <;> assumption
    have hvb : v.count tb = k - 1 := by rcases hv with rfl | rfl <;> assumption
    rw [heq, hvb] at hub
    omega
  have hdisj_uv : Disjoint ({u₁, u₂} : Finset (List Bool)) {v₁, v₂} := by
    rw [Finset.disjoint_left]
    intro u hu hv
    exact hne_uv u hu u hv rfl
  let B : Finset (List Bool) := {u₁, u₂} ∪ {v₁, v₂}
  have hBcard : B.card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj_uv, Finset.card_pair hu_ne, Finset.card_pair hv_ne]
  have hdisj_B : Disjoint B S := by
    rw [Finset.disjoint_left]
    intro u huB huS
    have hct := hSct u huS
    simp only [T, Finset.mem_erase] at hct
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at huB
    rcases huB with (h | h) | (h | h) <;> rw [h] at hct <;> omega
  have hsub_all : B ∪ S ⊆ w.kSpectrum k := by
    refine Finset.union_subset ?_ hsubS
    intro u hu
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with (h | h) | (h | h) <;> rw [h] <;> assumption
  have h1mem : 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hk1mem : k - 1 ∈ (Finset.range (k + 1)).erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hTcard : T.card = k - 1 := by
    rw [Finset.card_erase_of_mem hk1mem, Finset.card_erase_of_mem h1mem, Finset.card_range]
    omega
  have hle := Finset.card_le_card hsub_all
  rw [Finset.card_union_of_disjoint hdisj_B, hBcard, hScard, hTcard] at hle
  omega

/-- Repaired equality characterization for `lemsmallest`: assuming `2 ≤ k - i`, a `c`-balanced
word `w` of length `2 * k - c` (`c ≤ k - 1`, `i ≤ c`) has `(k - i)`-spectrum of size `k - c + 1`
iff `w` is one of the four extremal words. -/
theorem card_kSpectrum_eq_iff_of_isCBalanced {k c i : ℕ} {w : List Bool}
    (hc : c ≤ k - 1) (hi : i ≤ c) (hki : 2 ≤ k - i)
    (hw : isCBalanced c w) (hlen : w.length = 2 * k - c) :
    (w.kSpectrum (k - i)).card = k - c + 1 ↔
      w ∈ ({taPow k ++ tbPow (k - c), taPow (k - c) ++ tbPow k,
        tbPow k ++ taPow (k - c), tbPow (k - c) ++ taPow k} : Finset (List Bool)) := by
  constructor
  · intro hcard
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases counts_of_isCBalanced_length (by omega) hw hlen with ⟨hca, hcb⟩ | ⟨hca, hcb⟩
    · by_cases h1 : w = taPow k ++ tbPow (k - c)
      · exact Or.inl h1
      · by_cases h2 : w = tbPow (k - c) ++ taPow k
        · exact Or.inr (Or.inr (Or.inr h2))
        · have hge := card_kSpectrum_ge_add_two_of_counts hki hc (by omega) (by omega) hca hcb h1 h2
          omega
    · by_cases h1 : w = taPow (k - c) ++ tbPow k
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : w = tbPow k ++ taPow (k - c)
        · exact Or.inr (Or.inr (Or.inl h2))
        · have hf1 : flipWord w ≠ taPow k ++ tbPow (k - c) := by
            intro h
            apply h2
            have h' := congrArg flipWord h
            simpa using h'
          have hf2 : flipWord w ≠ tbPow (k - c) ++ taPow k := by
            intro h
            apply h1
            have h' := congrArg flipWord h
            simpa using h'
          have hge := card_kSpectrum_ge_add_two_of_counts hki hc (by omega) (by omega)
            (by simpa [count_ta_flipWord] using hcb)
            (by simpa [count_tb_flipWord] using hca) hf1 hf2
          rw [card_kSpectrum_flipWord] at hge
          omega
  · exact card_kSpectrum_eq_of_mem_extremalCBalanced hi

end MinimalSpectrum

section SmallestGap

/-- For `3 ≤ k`, a strictly balanced word `w` of length `2 * k` has `k`-spectrum of cardinality
at least `k + 1` and never equal to `k + 2`. -/
theorem smallestgap_strictlyBalanced {k : ℕ} {w : List Bool}
    (hk : 3 ≤ k) (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k) :
    (w.kSpectrum k).card ≥ k + 1 ∧ (w.kSpectrum k).card ≠ k + 2 := by
  have hge : k + 1 ≤ (w.kSpectrum k).card := by
    have hcb : isCBalanced 0 w := isCBalanced_zero_iff_isStrictlyBalanced.mpr hw
    simpa using card_kSpectrum_ge_of_isCBalanced (by omega) le_rfl hcb (by simpa using hlen)
  refine ⟨hge, ?_⟩
  by_cases h1 : w = taPow k ++ tbPow k
  · subst h1
    rw [card_kSpectrum_taPow_append_tbPow le_rfl le_rfl]
    omega
  · by_cases h2 : w = tbPow k ++ taPow k
    · subst h2
      rw [card_kSpectrum_tbPow_append_taPow le_rfl le_rfl]
      omega
    · have hge3 := card_kSpectrum_ge_add_three_of_strictlyBalanced hk hw hlen h1 h2
      omega

/-- No set `S` of cardinality `< k + 1` or `k + 2` is the `k`-spectrum of a strictly balanced
word of length `2 * k` (`3 ≤ k`). -/
theorem not_exists_kSpectrum_lt_or_add_two {k : ℕ} (hk : 3 ≤ k) {S : Finset (List Bool)}
    (hS : S.card < k + 1 ∨ S.card = k + 2) :
    ¬ ∃ w : List Bool, isStrictlyBalanced w ∧ w.length = 2 * k ∧ w.kSpectrum k = S := by
  rintro ⟨w, hw, hlen, rfl⟩
  have ⟨hge, hne⟩ := smallestgap_strictlyBalanced hk hw hlen
  omega

end SmallestGap

section FullSpectrum

private lemma exists_last_split {α : Type*} :
    ∀ {l : List α} {a : α}, a ∈ l → ∃ x y : List α, l = x ++ a :: y ∧ a ∉ y
  | [], _, ha => by simp at ha
  | b :: bs, a, ha => by
    classical
    by_cases hmem : a ∈ bs
    · obtain ⟨x, y, hbs, hay⟩ := exists_last_split hmem
      exact ⟨b :: x, y, by simp [hbs], hay⟩
    · have hba : b = a := by
        simp only [List.mem_cons] at ha
        rcases ha with rfl | h
        · rfl
        · exact (hmem h).elim
      subst hba
      exact ⟨[], bs, rfl, hmem⟩

private lemma sublist_of_append_singleton_sublist {α : Type*} {u v : List α} {a : α}
    (h : u ++ [a] <+ v ++ [a]) : u <+ v := by
  have hrev := h.reverse
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
  cases hrev with
  | cons _ hsub =>
    have hsub' := (List.sublist_cons_self a _).trans hsub
    simpa using hsub'.reverse
  | cons_cons _ hsub =>
    simpa using hsub.reverse

private lemma sublist_alt_pair (c : Bool) : [c] <+ [ta, tb] ∧ [c] <+ [tb, ta] := by
  cases c <;> constructor <;> decide

private lemma pair_alt_flip (c : Bool) : [!c, c] = [ta, tb] ∨ [!c, c] = [tb, ta] := by
  cases c <;> decide

/-- A binary word `w` contains every word of length `k` in its `k`-spectrum iff it contains some
element of `altChoices k` as a scattered factor. -/
theorem kSpectrum_eq_univ_iff_altChoices (w : List Bool) (k : ℕ) :
    (∀ u : List Bool, u.length = k → u ∈ w.kSpectrum k) ↔ ∃ u ∈ altChoices k, u <+ w := by
  induction k generalizing w with
  | zero =>
    constructor
    · intro _
      exact ⟨[], mem_altChoices_zero.mpr rfl, List.nil_sublist w⟩
    · intro _ u hu
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
      subst hu0
      simp
  | succ k ih =>
    constructor
    · intro hall
      have hne : w ≠ [] := by
        intro hnil
        subst hnil
        have hmem := hall (taPow (k + 1)) (length_taPow (k + 1))
        have hlen := (List.mem_kSpectrum_iff.mp hmem).1.length_le
        simp at hlen
      let c : Bool := w.getLast hne
      let c' : Bool := !c
      have hc'_ne : c' ≠ c := Bool.not_ne_self c
      have hw_split : w.dropLast ++ [c] = w := List.dropLast_append_getLast hne
      have hc'_mem_w : c' ∈ w := by
        have hmem := hall (List.replicate (k + 1) c') (List.length_replicate)
        have hsub := (List.mem_kSpectrum_iff.mp hmem).1
        exact hsub.subset (List.mem_replicate.mpr ⟨Nat.succ_ne_zero k, rfl⟩)
      have hc'_mem_drop : c' ∈ w.dropLast := by
        have hmem' : c' ∈ w.dropLast ++ [c] := by rwa [hw_split]
        simp only [List.mem_append, List.mem_singleton] at hmem'
        rcases hmem' with h | h
        · exact h
        · exact (hc'_ne h).elim
      obtain ⟨x, y₀, hx_eq, hc'_ny0⟩ := exists_last_split hc'_mem_drop
      let y : List Bool := y₀ ++ [c]
      have hw_eq : w = x ++ c' :: y := by
        calc w = w.dropLast ++ [c] := hw_split.symm
          _ = (x ++ c' :: y₀) ++ [c] := by rw [hx_eq]
          _ = x ++ c' :: y := by simp [y]
      have hc'_ny : c' ∉ y := by
        simp only [y, List.mem_append, List.mem_singleton]
        rintro (h | h)
        · exact hc'_ny0 h
        · exact hc'_ne h
      have hx_all : ∀ u : List Bool, u.length = k → u ∈ x.kSpectrum k := by
        intro u hu
        have hmem := hall (u ++ [c']) (by simp [hu])
        rw [List.mem_kSpectrum_iff] at hmem
        have hsub' : u ++ [c'] <+ (x ++ [c']) ++ y := by
          simpa [hw_eq, List.append_assoc] using hmem.1
        rw [List.sublist_append_iff] at hsub'
        obtain ⟨r₁, r₂, hr_eq, hr₁, hr₂⟩ := hsub'
        have hr₂_nil : r₂ = [] := by
          by_contra hr₂_ne
          have hlast := List.getLast_mem hr₂_ne
          have heq_last :
              (u ++ [c']).getLast (by simp) = (r₁ ++ r₂).getLast (by simp [hr₂_ne]) := by
            simp only [hr_eq]
          rw [List.getLast_append_right (by simp), List.getLast_singleton,
            List.getLast_append_right hr₂_ne] at heq_last
          exact hc'_ny (hr₂.subset (heq_last ▸ hlast))
        subst hr₂_nil
        rw [List.append_nil] at hr_eq
        rw [← hr_eq] at hr₁
        exact List.mem_kSpectrum_iff.mpr ⟨sublist_of_append_singleton_sublist hr₁, hu⟩
      obtain ⟨v, hv_mem, hv_sub⟩ := (ih x).mp hx_all
      have hcc : v ++ [c', c] ∈ altChoices (k + 1) := by
        rw [mem_altChoices_succ_right]
        refine ⟨v, hv_mem, ?_⟩
        rcases pair_alt_flip c with h | h
        · left; exact congrArg (v ++ ·) h
        · right; exact congrArg (v ++ ·) h
      refine ⟨v ++ [c', c], hcc, ?_⟩
      rw [hw_eq]
      have hcy : [c] <+ y := List.singleton_sublist.mpr (by simp [y])
      have hsub_pair : [c', c] <+ c' :: y := hcy.cons_cons c'
      exact hv_sub.append hsub_pair
    · rintro ⟨u, hu_mem, hu_sub⟩ x hxlen
      rw [mem_altChoices_succ_right] at hu_mem
      obtain ⟨v, hv_mem, hpair⟩ := hu_mem
      have hne : x ≠ [] := by
        intro h
        subst h
        simp at hxlen
      have hx_split : x.dropLast ++ [x.getLast hne] = x := List.dropLast_append_getLast hne
      have hdrop_len : x.dropLast.length = k := by
        have := congrArg List.length hx_split
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hv_all : ∀ z : List Bool, z.length = k → z ∈ v.kSpectrum k :=
        (ih v).mpr ⟨v, hv_mem, List.Sublist.refl v⟩
      have hx_drop_sub : x.dropLast <+ v :=
        (List.mem_kSpectrum_iff.mp (hv_all x.dropLast hdrop_len)).1
      have hlast_sub := sublist_alt_pair (x.getLast hne)
      rcases hpair with rfl | rfl
      · have hx_sub : x <+ v ++ [ta, tb] := hx_split ▸ hx_drop_sub.append hlast_sub.1
        exact List.mem_kSpectrum_iff.mpr ⟨hx_sub.trans hu_sub, hxlen⟩
      · have hx_sub : x <+ v ++ [tb, ta] := hx_split ▸ hx_drop_sub.append hlast_sub.2
        exact List.mem_kSpectrum_iff.mpr ⟨hx_sub.trans hu_sub, hxlen⟩

/-- A binary word `w` has `k`-spectrum of maximum size `2 ^ k` iff it contains some word in
`altChoices k` as a scattered factor. -/
theorem arbitraryw (w : List Bool) (k : ℕ) :
    (w.kSpectrum k).card = 2 ^ k ↔ ∃ u ∈ altChoices k, u <+ w := by
  have h2 : (2 : ℕ) ^ k = (Fintype.card Bool) ^ k := by simp
  rw [h2, List.card_kSpectrum_eq_pow_iff, kSpectrum_eq_univ_iff_altChoices]

/-- For a word `w` of length `2 * k`, `w ∈ altChoices k` iff its `k`-spectrum has cardinality
`2 ^ k`. -/
theorem lemfull {k : ℕ} {w : List Bool} (hlen : w.length = 2 * k) :
    w ∈ altChoices k ↔ (w.kSpectrum k).card = 2 ^ k := by
  rw [arbitraryw]
  constructor
  · intro h
    exact ⟨w, h, List.Sublist.refl w⟩
  · rintro ⟨u, hu_mem, hu_sub⟩
    have hulen : u.length = w.length := by rw [length_of_mem_altChoices hu_mem, hlen]
    rwa [← hu_sub.eq_of_length hulen]

/-- For a word `w` of length `2 * k`, `w ∈ altChoices k` iff its `k`-spectrum contains every
binary word of length `k`. -/
theorem lemfull_eq_univ {k : ℕ} {w : List Bool} (hlen : w.length = 2 * k) :
    w ∈ altChoices k ↔ ∀ u : List Bool, u.length = k → u ∈ w.kSpectrum k := by
  rw [kSpectrum_eq_univ_iff_altChoices]
  constructor
  · intro h
    exact ⟨w, h, List.Sublist.refl w⟩
  · rintro ⟨u, hu_mem, hu_sub⟩
    have hulen : u.length = w.length := by rw [length_of_mem_altChoices hu_mem, hlen]
    rwa [← hu_sub.eq_of_length hulen]

/-- The `(k - c)`-spectrum of a binary word `w` has size `2 ^ (k - c)` iff
`w.kSpectrum (2 * (k - c))` intersects `altChoices (k - c)`. -/
theorem corCmax1 (k c : ℕ) (w : List Bool) :
    (w.kSpectrum (k - c)).card = 2 ^ (k - c) ↔
      ∃ u ∈ altChoices (k - c), u ∈ w.kSpectrum (2 * (k - c)) := by
  rw [arbitraryw]
  constructor
  · rintro ⟨u, hu_mem, hu_sub⟩
    exact ⟨u, hu_mem, List.mem_kSpectrum_iff.mpr ⟨hu_sub, length_of_mem_altChoices hu_mem⟩⟩
  · rintro ⟨u, hu_mem, hu_spec⟩
    exact ⟨u, hu_mem, List.sublist_of_mem_kSpectrum hu_spec⟩

end FullSpectrum

end Papers.arxiv_1904_09125

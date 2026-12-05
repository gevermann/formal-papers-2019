module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitsuru Funakoshi, Yuto Nakashima, Shunsuke
   Inenaga, Hideo Bannai, Masayuki Takeda, "Computing longest palindromic substring after
   single-character or block-wise edits", arXiv:1901.10722, https://arxiv.org/abs/1901.10722.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1901_10722.Defs
import CslibFrontier.Foundations.Data.List.Palindrome
import Mathlib.Data.Nat.Fib.Basic

/-!
# Periodic Structure of Maximal Palindromes and Block-Edit Extensions

This module proves the foundational combinatorial lemmas of Sections 2 and 3 of
Funakoshi, Nakashima, Inenaga, Bannai, and Takeda (`arXiv:1901.10722`, `main.tex`):

- **Lemma 1** (`lem:pal_border`, `main.tex:254-256`): `palindrome_of_isBorder`.
- **Lemma 2** (`lem:maximal_palindromes`, `main.tex:278-289`):
  - `(i)` `maxPalEnd_diff_mono`: $d_{j+1} \ge d_j$.
  - `(ii)` `maxPalEnd_diff_fib`: $d_{j+1} \ne d_j \implies d_{j+1} \ge d_j + d_{j-1}$.
  - `(iii)` `palGroups_length_le_log`: $|\text{palGroups } T\, i| \le 2 \log_2 i + 3$.
  - `(iv)` `palGroup_isPeriod`: every group difference $d > 0$ (in particular when $t \ge 2$)
    is a period of every maximal palindrome in the group.
- **Palindromic factorization** (Lemma 4 part 1, `lem:batched_extension`, `main.tex:449-454`):
  `palGroup_uv_factorization` showing $S_r = (uv)^p u$, $L_r = (uv)^{t+p-1} u$ with palindromes
  $u, v$, $|uv| = d$, $1 \le |u| \le d$, $p \in \{1, 2\}$, and both $u, uvu \in \MaxPalE_T(i)$.
- **Observation 1** (`obs:extended_maximal_pals_block`, `main.tex:349-355`):
  `extended_maxPalEnd_iff`, `extended_maxPalBeg_iff`, `extended_maxPalBeg_iff_sameLen`, and
  `obs1_right_literal_counterexample`.
-/

public section

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean.KMP
open Cslib.Algorithms.Lean.Palindrome

private theorem getElem_idx_eq {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(h ▸ hi) := by
  subst h; rfl

/-! ## Lemma 1 (`lem:pal_border`, `main.tex:254-256`) and period helpers -/

/-- **Lemma 1** (`lem:pal_border`, `main.tex:254-256`): any border `B` of a palindrome `P` is also
a palindrome. -/
theorem palindrome_of_isBorder {α : Type*} {B P : List α}
    (hP : P.Palindrome) (hB : IsBorder B P) : B.Palindrome := by
  rw [isBorder_iff] at hB
  obtain ⟨hlt, hpref, hsuf⟩ := hB
  have htake : B = P.take B.length := List.prefix_iff_eq_take.mp hpref
  have hdrop : B = P.drop (P.length - B.length) := List.suffix_iff_eq_drop.mp hsuf
  rw [List.Palindrome.iff_getElem?] at hP ⊢
  intro k hk
  have h1 : B[k]? = P[k]? := by
    conv_lhs => rw [htake]
    exact List.getElem?_take_of_lt hk
  have h2 : B[B.length - 1 - k]? = P[P.length - 1 - k]? := by
    have hEq : B[B.length - 1 - k]? = (P.drop (P.length - B.length))[B.length - 1 - k]? := by
      rw [← hdrop]
    rw [hEq, List.getElem?_drop]
    congr 1
    omega
  rw [h1, h2]
  exact hP k (by omega)

/-- A proper suffix palindrome of a palindrome `P` is a border of `P`, and `|P| - |Q|` is a
period of `P`. -/
theorem isPeriod_of_suffix_palindrome {α : Type*} {P Q : List α}
    (hP : P.Palindrome) (hQ : Q.Palindrome) (hsuf : Q <:+ P) (hlt : Q.length < P.length) :
    IsBorder Q P ∧ IsPeriod P (P.length - Q.length) := by
  have hdrop : Q = P.drop (P.length - Q.length) := List.suffix_iff_eq_drop.mp hsuf
  have hpref : Q <+: P := by
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem?
    intro k
    by_cases hk : k < Q.length
    · rw [List.getElem?_take_of_lt hk]
      have h1 := List.Palindrome.iff_getElem?.mp hQ k hk
      have h2 := List.Palindrome.iff_getElem?.mp hP k (by omega)
      rw [h1, h2]
      have hEq : Q[Q.length - 1 - k]? = (P.drop (P.length - Q.length))[Q.length - 1 - k]? := by
        rw [← hdrop]
      rw [hEq, List.getElem?_drop]
      congr 1
      omega
    · rw [List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by rw [List.length_take]; omega)]
  have hbord : IsBorder Q P := isBorder_iff.mpr ⟨hlt, hpref, hsuf⟩
  have hprop : IsProperBorderLen P Q.length :=
    isProperBorderLen_iff_exists_border.mpr ⟨Q, rfl, hlt, hpref, hsuf⟩
  exact ⟨hbord, (isProperBorderLen_iff_isPeriod.mp hprop).2⟩

/-- Conversely, if `P` is a palindrome with period `d` (`0 < d < |P|`), then its suffix of length
`|P| - d` is a border of `P` and hence a palindrome. -/
theorem palindrome_drop_of_isPeriod {α : Type*} {P : List α} {d : ℕ}
    (hP : P.Palindrome) (hd0 : 0 < d) (hd : d < P.length) (hper : IsPeriod P d) :
    (P.drop d).Palindrome := by
  have hprop : IsProperBorderLen P (P.length - d) := by
    rw [isProperBorderLen_iff_isPeriod]
    refine ⟨by omega, ?_⟩
    rwa [Nat.sub_sub_self (by omega)]
  have htake : P.take (P.length - d) = P.drop d := by
    have h := (isProperBorderLen_iff_take_eq_drop.mp hprop).2
    rwa [Nat.sub_sub_self (by omega)] at h
  rw [← htake]
  exact palindrome_of_isBorder hP (isBorder_iff.mpr
    ⟨by rw [List.length_take]; omega, List.take_prefix _ _, hprop.2⟩)

/-- A period of a list restricts to any contiguous extracted substring. -/
theorem IsPeriod.extract {α : Type*} {w : List α} {d a b : ℕ}
    (hper : IsPeriod w d) (hb : b ≤ w.length) :
    IsPeriod (w.extract a b) d := by
  intro k hk
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop] at hk
  have h1 : a + k + d < w.length := by omega
  have heq : w[a + k]'(by omega) = w[a + k + d]'h1 := hper (a + k) h1
  have hget : ∀ j (hj : j < (w.extract a b).length),
      (w.extract a b)[j]'hj = w[a + j]'(by
        simp only [List.extract_eq_take_drop, List.length_take, List.length_drop] at hj
        omega) := by
    intro j hj
    simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
  rw [hget k (by simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega),
    hget (k + d) (by simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
                     omega)]
  exact heq.trans (getElem_idx_eq (by omega) _)

/-- Helper: extracting a suffix of an extracted substring `T.extract (i - c) i`. -/
theorem extract_suffix_eq {α : Type*} (T : List α) {i b c : ℕ}
    (hbc : b ≤ c) (hci : c ≤ i) (_hi : i ≤ T.length) :
    (T.extract (i - c) i).drop (c - b) = T.extract (i - b) i := by
  apply List.ext_getElem?
  intro k
  simp only [List.extract_eq_take_drop]
  by_cases hk : k < b
  · rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    congr 1
    omega
  · rw [List.getElem?_eq_none (by simp only [List.length_drop, List.length_take]; omega),
      List.getElem?_eq_none (by simp only [List.length_take, List.length_drop]; omega)]

/-- Key maximality-transfer lemma for Lemma 2: if `b < c` are lengths of maximal palindromes
ending at `i` with `d = c - b` and `d < b`, then `b - d` is ALSO the length of a maximal
palindrome ending at `i`. -/
theorem isMaxPalEnd_sub_of_lt {α : Type*} {T : List α} {i b c : ℕ}
    (hb : IsMaxPalEnd T i b) (hc : IsMaxPalEnd T i c) (hbc : b < c) (hdb : c - b < b) :
    IsMaxPalEnd T i (b - (c - b)) := by
  set d := c - b
  have hci : c ≤ i := hc.2.1
  have hi : i ≤ T.length := hc.2.2.1
  have hPb : (T.extract (i - b) i).Palindrome := hb.2.2.2.1
  have hPc : (T.extract (i - c) i).Palindrome := hc.2.2.2.1
  have hsuf : T.extract (i - b) i <:+ T.extract (i - c) i := by
    rw [← extract_suffix_eq T (by omega) hci hi]
    exact List.drop_suffix _ _
  have hlen_c : (T.extract (i - c) i).length = c := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hlen_b : (T.extract (i - b) i).length = b := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hper_c : IsPeriod (T.extract (i - c) i) d := by
    have h := (isPeriod_of_suffix_palindrome hPc hPb hsuf (by omega)).2
    rwa [hlen_c, hlen_b] at h
  have hper_b : IsPeriod (T.extract (i - b) i) d := by
    intro k hk
    have h1 : (c - b) + k + d < (T.extract (i - c) i).length := by omega
    have hstep := hper_c ((c - b) + k) h1
    have hget : ∀ m (hm : m < (T.extract (i - b) i).length),
        (T.extract (i - b) i)[m]'hm = (T.extract (i - c) i)[(c - b) + m]'(by omega) := by
      intro m hm
      simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
      exact getElem_idx_eq (by omega) _
    rw [hget k (by omega), hget (k + d) hk]
    exact hstep.trans (getElem_idx_eq (by omega) _)
  have hpal_x : (T.extract (i - (b - d)) i).Palindrome := by
    rw [← extract_suffix_eq T (b := b - d) (c := b) (by omega) (by omega) hi]
    rw [show b - (b - d) = d by omega]
    exact palindrome_drop_of_isPeriod hPb (by omega) (by omega) hper_b
  refine ⟨by omega, by omega, hi, hpal_x, ?_⟩
  by_cases hiT : i = T.length
  · exact Or.inr (Or.inl hiT)
  refine Or.inr (Or.inr ?_)
  have hmax_b : T[i - b - 1]? ≠ T[i]? := by
    rcases hb.2.2.2.2 with h1 | h2 | h3
    · omega
    · exact absurd h2 hiT
    · exact h3
  have hchar_eq : T[i - (b - d) - 1]? = T[i - b - 1]? := by
    have hidx : (c - b - 1) + d < (T.extract (i - c) i).length := by omega
    have hstep := hper_c (c - b - 1) hidx
    simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop] at hstep
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    congr 1
    exact (getElem_idx_eq (by omega) _).trans (hstep.symm.trans (getElem_idx_eq (by omega) _))
  rwa [hchar_eq]

/-- Helper: in a strictly increasing list `S`, no element of `S` lies strictly between `S[j]` and
`S[j + 1]`. -/
private theorem not_mem_between_adj {S : List ℕ} (hinc : S.Pairwise (· < ·))
    {j x : ℕ} (hj : j + 1 < S.length) (hx : x ∈ S) :
    ¬ (S[j]'(by omega) < x ∧ x < S[j + 1]'hj) := by
  rintro ⟨h1, h2⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hpw := List.pairwise_iff_getElem.mp hinc
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · have := hpw k j hk (by omega) hkj; omega
  · omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with rfl | hj1k
    · have heq : S[j.succ]'hk = S[j + 1]'hj := getElem_idx_eq (Nat.succ_eq_add_one j) hk
      omega
    · have := hpw (j + 1) k hj hk hj1k; omega

private theorem le_sum_of_mem_nat {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact Nat.le_add_right _ _
    · exact (ih htl).trans (Nat.le_add_left _ _)

private theorem mem_of_mem_group {S : List ℕ} (hinc : S.Pairwise (· < ·)) {G : PalGroup}
    (hG : G ∈ palGroupsOfList S) {x : ℕ} (hx : x ∈ G.elems) : x ∈ S := by
  rw [← palGroupsOfList_flatMap_elems hinc, List.mem_flatMap]
  exact ⟨G, hG, hx⟩

/-! ## Lemma 2 (`lem:maximal_palindromes`, `main.tex:278-289`) -/

/-- **Lemma 2(i)** (`lem:maximal_palindromes`, `main.tex:282`):
the consecutive differences $d_j$ of $\MaxPalE_T(i)$ are non-decreasing ($d_j \le d_{j+1}$). -/
theorem maxPalEnd_diff_mono {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ)
    (hj : j + 1 < (maxPalEnd T i).length) :
    seqDiff (maxPalEnd T i) j ≤ seqDiff (maxPalEnd T i) (j + 1) := by
  set S := maxPalEnd T i
  have hinc : S.Pairwise (· < ·) := pairwise_lt_maxPalEnd T i
  cases j with
  | zero =>
    rw [seqDiff_zero]
    exact Nat.zero_le _
  | succ j' =>
    rw [seqDiff_of_pos S (by omega), seqDiff_of_pos S (by omega)]
    simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j' < S.length),
      List.getElem?_eq_getElem (by omega : j' + 1 < S.length),
      List.getElem?_eq_getElem hj, Option.getD_some]
    set a := S[j']'(by omega)
    set b := S[j' + 1]'(by omega)
    set c := S[j' + 2]'hj
    have hpw := List.pairwise_iff_getElem.mp hinc
    have hab : a < b := hpw j' (j' + 1) (by omega) (by omega) (by omega)
    have hbc : b < c := hpw (j' + 1) (j' + 2) (by omega) hj (by omega)
    by_contra hlt
    have hcb_lt : c - b < b - a := by omega
    have hb_mem : IsMaxPalEnd T i b := mem_maxPalEnd_iff.mp (List.getElem_mem _)
    have hc_mem : IsMaxPalEnd T i c := mem_maxPalEnd_iff.mp (List.getElem_mem _)
    have hx : IsMaxPalEnd T i (b - (c - b)) := isMaxPalEnd_sub_of_lt hb_mem hc_mem hbc (by omega)
    exact not_mem_between_adj hinc (j := j') (by omega) (mem_maxPalEnd_iff.mpr hx)
      ⟨by omega, by omega⟩

/-- **Lemma 2(ii)** (`lem:maximal_palindromes`, `main.tex:283`):
for $1 \le j < g - 1$ (corresponding to $1 < j + 1 < g$ in 1-based indexing), whenever
$d_{j+1} \ne d_j$, we have $d_{j+1} \ge d_j + d_{j-1}$. -/
theorem maxPalEnd_diff_fib {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ)
    (hj1 : 1 ≤ j) (hj : j + 1 < (maxPalEnd T i).length)
    (hne : seqDiff (maxPalEnd T i) (j + 1) ≠ seqDiff (maxPalEnd T i) j) :
    seqDiff (maxPalEnd T i) j + seqDiff (maxPalEnd T i) (j - 1) ≤
      seqDiff (maxPalEnd T i) (j + 1) := by
  set S := maxPalEnd T i
  have hmono : seqDiff S j ≤ seqDiff S (j + 1) := maxPalEnd_diff_mono T i j hj
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · rw [show (1 : ℕ) - 1 = 0 by omega, seqDiff_zero, Nat.add_zero]
    exact hmono
  · have hinc : S.Pairwise (· < ·) := pairwise_lt_maxPalEnd T i
    have hpw := List.pairwise_iff_getElem.mp hinc
    rw [seqDiff_of_pos S (by omega), seqDiff_of_pos S (by omega), seqDiff_of_pos S (by omega)]
    rw [show j - 1 - 1 = j - 2 by omega]
    simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j - 2 < S.length),
      List.getElem?_eq_getElem (by omega : j - 1 < S.length),
      List.getElem?_eq_getElem (by omega : j < S.length),
      List.getElem?_eq_getElem hj, Option.getD_some]
    set w := S[j - 2]'(by omega)
    set a := S[j - 1]'(by omega)
    set b := S[j]'(by omega)
    set c := S[j + 1]'hj
    have hwa : w < a := hpw (j - 2) (j - 1) (by omega) (by omega) (by omega)
    have hab : a < b := hpw (j - 1) j (by omega) (by omega) (by omega)
    have hbc : b < c := hpw j (j + 1) (by omega) hj (by omega)
    have hw_mem : IsMaxPalEnd T i w := mem_maxPalEnd_iff.mp (List.getElem_mem _)
    have hb_mem : IsMaxPalEnd T i b := mem_maxPalEnd_iff.mp (List.getElem_mem _)
    have hc_mem : IsMaxPalEnd T i c := mem_maxPalEnd_iff.mp (List.getElem_mem _)
    have hlt_d : b - a < c - b := by
      rw [seqDiff_of_pos S (by omega), seqDiff_of_pos S (by omega)] at hmono hne
      simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : j - 1 < S.length),
        List.getElem?_eq_getElem (by omega : j < S.length),
        List.getElem?_eq_getElem hj, Option.getD_some] at hmono hne
      omega
    by_contra hlt
    have hcb_lt : c - b < (b - a) + (a - w) := by omega
    have hw1 : 1 ≤ w := hw_mem.1
    have hx : IsMaxPalEnd T i (b - (c - b)) := isMaxPalEnd_sub_of_lt hb_mem hc_mem hbc (by omega)
    have hstep := not_mem_between_adj hinc (j := j - 2) (by omega) (mem_maxPalEnd_iff.mpr hx)
    have ha_eq : S[j - 2 + 1]'(by omega) = a := getElem_idx_eq (by omega) _
    exact hstep ⟨by omega, by rw [ha_eq]; omega⟩

/-- Helper relating group indices to flat list indices in `S = (palGroupsOfList S).flatMap elems`:
every element `gs[r].elem j` sits at a known position in `S`, and its predecessor in `S` (when
`r ≥ 1` or `j ≥ 1`) is at distance `gs[r].diff`. -/
private theorem group_elem_index_in_flatMap {S : List ℕ} (hinc : S.Pairwise (· < ·))
    (r : ℕ) (hr : r < (palGroupsOfList S).length)
    (j : ℕ) (hj : j < (palGroupsOfList S)[r].count) :
    ∃ (idx : ℕ) (hidx : idx < S.length),
      S[idx]'hidx = (palGroupsOfList S)[r].elem j ∧
      ((r = 0 ∧ j = 0 ∧ idx = 0) ∨
       (0 < idx ∧ S[idx]'hidx - S[idx - 1]'(by omega) = (palGroupsOfList S)[r].diff ∧
        (j = 0 → 0 < r ∧ S[idx - 1]'(by omega) = ((palGroupsOfList S)[r - 1]'(by omega)).last) ∧
        (0 < j → S[idx - 1]'(by omega) = (palGroupsOfList S)[r].elem (j - 1)))) := by
  have hflat : (palGroupsOfList S).flatMap PalGroup.elems = S := palGroupsOfList_flatMap_elems hinc
  have hcnt : ∀ G ∈ palGroupsOfList S, 1 ≤ G.count := palGroupsOfList_count_pos hinc
  have hS : S ≠ [] := by
    intro h0
    rw [h0, palGroupsOfList_nil] at hr
    simp at hr
  obtain ⟨hne, h0diff, h0cnt, _, hadj⟩ := palGroupsOfList_head_and_adj hS hinc
  set pfx := (((palGroupsOfList S).take r).map PalGroup.count).sum with hpfx_def
  have htake_len : (((palGroupsOfList S).take r).flatMap PalGroup.elems).length = pfx := by
    rw [List.length_flatMap, hpfx_def]
    congr 1
    apply List.map_congr_left
    intro G _
    exact G.length_elems
  have hsplit_gs : (palGroupsOfList S).flatMap PalGroup.elems =
      ((palGroupsOfList S).take r).flatMap PalGroup.elems ++ (palGroupsOfList S)[r].elems ++
      ((palGroupsOfList S).drop (r + 1)).flatMap PalGroup.elems := by
    conv_lhs => rw [← List.take_append_drop r (palGroupsOfList S)]
    rw [List.flatMap_append, List.drop_eq_getElem_cons hr, List.flatMap_cons, List.append_assoc]
  have hidx_lt : pfx + j < S.length := by
    rw [← hflat, hsplit_gs]
    simp only [List.length_append, htake_len, PalGroup.length_elems]
    omega
  have hval : S[pfx + j]'hidx_lt = (palGroupsOfList S)[r].elem j := by
    have hopt : ((palGroupsOfList S).flatMap PalGroup.elems)[pfx + j]? =
        some ((palGroupsOfList S)[r].elem j) := by
      rw [hsplit_gs, List.append_assoc, List.getElem?_append_right (by omega), htake_len,
        Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [PalGroup.length_elems]; exact hj),
        List.getElem?_eq_getElem (by rw [PalGroup.length_elems]; exact hj)]
      simp only [PalGroup.elems_eq, List.getElem_map, List.getElem_range]
    rw [hflat, List.getElem?_eq_getElem hidx_lt] at hopt
    exact Option.some.inj hopt
  refine ⟨pfx + j, hidx_lt, hval, ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    have hj0 : j = 0 := by
      have h0c : (palGroupsOfList S)[0].count = 1 := by rwa [← List.head_eq_getElem_zero]
      omega
    subst hj0
    left
    refine ⟨rfl, rfl, ?_⟩
    simp only [hpfx_def, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
  · right
    have hr_pos : 0 < r := by omega
    have hpfx_pos : 0 < pfx := by
      have hmem : (palGroupsOfList S)[0]'(by omega) ∈ (palGroupsOfList S).take r := by
        rw [List.mem_iff_getElem]
        exact ⟨0, by rw [List.length_take]; omega, by simp⟩
      have h1 : 1 ≤ (palGroupsOfList S)[0].count := hcnt _ (List.getElem_mem _)
      have hle : (palGroupsOfList S)[0].count ≤ pfx :=
        le_sum_of_mem_nat (List.mem_map_of_mem hmem)
      omega
    by_cases hj0 : j = 0
    · subst hj0
      have hprev_eq : S[pfx + 0 - 1]'(by omega) =
          ((palGroupsOfList S)[r - 1]'(by omega)).last := by
        have htake_split : (palGroupsOfList S).take r =
            (palGroupsOfList S).take (r - 1) ++ [(palGroupsOfList S)[r - 1]'(by omega)] := by
          have hr_eq : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hr_eq]
          exact List.take_succ_eq_append_getElem (by omega)
        have hpfx_eq : pfx = (((palGroupsOfList S).take (r - 1)).map PalGroup.count).sum +
            ((palGroupsOfList S)[r - 1]'(by omega)).count := by
          rw [hpfx_def, htake_split, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton]
        have hcnt_prev : 1 ≤ ((palGroupsOfList S)[r - 1]'(by omega)).count :=
          hcnt _ (List.getElem_mem _)
        have hsplit'_gs : (palGroupsOfList S).flatMap PalGroup.elems =
            ((palGroupsOfList S).take (r - 1)).flatMap PalGroup.elems ++
            ((palGroupsOfList S)[r - 1]'(by omega)).elems ++
            ((palGroupsOfList S).drop r).flatMap PalGroup.elems := by
          conv_lhs => rw [← List.take_append_drop (r - 1) (palGroupsOfList S)]
          rw [List.flatMap_append, List.drop_eq_getElem_cons (by omega), List.flatMap_cons,
            show r - 1 + 1 = r by omega, List.append_assoc]
        have hlen_p1 : (((palGroupsOfList S).take (r - 1)).flatMap PalGroup.elems).length =
            (((palGroupsOfList S).take (r - 1)).map PalGroup.count).sum := by
          rw [List.length_flatMap]
          congr 1; apply List.map_congr_left; intro G _; exact G.length_elems
        have hopt : ((palGroupsOfList S).flatMap PalGroup.elems)[pfx + 0 - 1]? =
            some ((palGroupsOfList S)[r - 1]'(by omega)).last := by
          rw [hsplit'_gs, List.append_assoc, List.getElem?_append_right (by omega), hlen_p1,
            List.getElem?_append_left (by rw [PalGroup.length_elems]; omega),
            List.getElem?_eq_getElem (by rw [PalGroup.length_elems]; omega)]
          simp only [PalGroup.elems_eq, List.getElem_map, List.getElem_range, PalGroup.elem_eq,
            PalGroup.last_eq]
          congr 3; omega
        rw [hflat, List.getElem?_eq_getElem (by omega)] at hopt
        exact Option.some.inj hopt
      have hadj_r := hadj (r - 1) (by omega)
      have hdiff_r : (palGroupsOfList S)[r].diff =
          (palGroupsOfList S)[r].start - ((palGroupsOfList S)[r - 1]'(by omega)).last := by
        have h1 := hadj_r.1
        have heq_r : (palGroupsOfList S)[r - 1 + 1]'(by omega) = (palGroupsOfList S)[r]'hr :=
          getElem_idx_eq (by omega) _
        rwa [heq_r] at h1
      refine ⟨by omega, ?_, fun _ => ⟨hr_pos, hprev_eq⟩, fun h => absurd h (by omega)⟩
      rw [hval, hprev_eq, PalGroup.elem_zero]
      exact hdiff_r.symm
    · have hprev_eq : S[pfx + j - 1]'(by omega) = (palGroupsOfList S)[r].elem (j - 1) := by
        have hopt : ((palGroupsOfList S).flatMap PalGroup.elems)[pfx + j - 1]? =
            some ((palGroupsOfList S)[r].elem (j - 1)) := by
          rw [hsplit_gs, List.append_assoc, List.getElem?_append_right (by omega), htake_len,
            show pfx + j - 1 - pfx = j - 1 by omega,
            List.getElem?_append_left (by rw [PalGroup.length_elems]; omega),
            List.getElem?_eq_getElem (by rw [PalGroup.length_elems]; omega)]
          simp only [PalGroup.elems_eq, List.getElem_map, List.getElem_range]
        rw [hflat, List.getElem?_eq_getElem (by omega)] at hopt
        exact Option.some.inj hopt
      refine ⟨by omega, ?_, fun h => absurd h hj0, fun _ => hprev_eq⟩
      rw [hval, hprev_eq, PalGroup.elem_eq, PalGroup.elem_eq]
      have hj_eq : j = (j - 1) + 1 := by omega
      have hmul : j * (palGroupsOfList S)[r].diff =
          (j - 1) * (palGroupsOfList S)[r].diff + (palGroupsOfList S)[r].diff := by
        conv_lhs => rw [hj_eq]
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Strictly increasing group differences and Fibonacci growth for `palGroups T i`. -/
theorem palGroups_diff_strict_and_fib {α : Type*} [DecidableEq α] (T : List α) (i : ℕ) :
    let gs := palGroups T i
    (∀ r (hr : r + 1 < gs.length), gs[r].diff < gs[r + 1].diff) ∧
    (∀ r (hr : r + 2 < gs.length), gs[r].diff + gs[r + 1].diff ≤ gs[r + 2].diff) := by
  dsimp only
  simp only [palGroups_eq]
  have hinc : (maxPalEnd T i).Pairwise (· < ·) := pairwise_lt_maxPalEnd T i
  have hcnt : ∀ G ∈ palGroupsOfList (maxPalEnd T i), 1 ≤ G.count := palGroupsOfList_count_pos hinc
  have hS_ne : (palGroupsOfList (maxPalEnd T i)).length > 0 → maxPalEnd T i ≠ [] := by
    intro hpos h0
    rw [h0, palGroupsOfList_nil] at hpos; simp at hpos
  have hmono_diff : ∀ r (hr : r + 1 < (palGroupsOfList (maxPalEnd T i)).length),
      (palGroupsOfList (maxPalEnd T i))[r].diff <
        (palGroupsOfList (maxPalEnd T i))[r + 1].diff := by
    intro r hr
    obtain ⟨hne, h0d, _, _, hadj⟩ := palGroupsOfList_head_and_adj (hS_ne (by omega)) hinc
    have hne_d : (palGroupsOfList (maxPalEnd T i))[r + 1].diff ≠
        (palGroupsOfList (maxPalEnd T i))[r].diff := (hadj r hr).2.2
    by_cases hr0 : r = 0
    · subst hr0
      have hd0 : (palGroupsOfList (maxPalEnd T i))[0].diff = 0 := by
        rwa [← List.head_eq_getElem_zero]
      omega
    · have hcnt_r : 1 ≤ ((palGroupsOfList (maxPalEnd T i))[r]'(by omega)).count :=
        hcnt _ (List.getElem_mem (by omega))
      have hcnt_r1 : 1 ≤ ((palGroupsOfList (maxPalEnd T i))[r + 1]'hr).count :=
        hcnt _ (List.getElem_mem hr)
      obtain ⟨idx1, hlt1, hS1, hcase1⟩ := group_elem_index_in_flatMap hinc r (by omega)
        (((palGroupsOfList (maxPalEnd T i))[r]'(by omega)).count - 1) (by omega)
      obtain ⟨idx2, hlt2, hS2, hcase2⟩ := group_elem_index_in_flatMap hinc (r + 1) hr 0 (by omega)
      rcases hcase1 with ⟨h0, _, _⟩ | ⟨hpos1, hdiff1, _, _⟩
      · exact absurd h0 hr0
      rcases hcase2 with ⟨h0, _, _⟩ | ⟨hpos2, hdiff2, hprev2, _⟩
      · omega
      have hidx_eq : idx2 - 1 = idx1 := by
        have hlast_eq : (maxPalEnd T i)[idx2 - 1]'(by omega) = (maxPalEnd T i)[idx1]'hlt1 := by
          have hp := (hprev2 rfl).2
          have hgr : (palGroupsOfList (maxPalEnd T i))[r + 1 - 1]'(by omega) =
              (palGroupsOfList (maxPalEnd T i))[r]'(by omega) := getElem_idx_eq (by omega) _
          rw [hp, hgr, hS1, PalGroup.last_eq, PalGroup.elem_eq]
        exact (List.Nodup.getElem_inj_iff (hinc.imp ne_of_lt)).mp hlast_eq
      have hmono := maxPalEnd_diff_mono T i idx1 (by omega)
      rw [seqDiff_of_pos _ hpos1, seqDiff_of_pos _ (by omega)] at hmono
      simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : idx1 - 1 < (maxPalEnd T i).length),
        List.getElem?_eq_getElem hlt1,
        List.getElem?_eq_getElem (by omega : idx1 + 1 < (maxPalEnd T i).length),
        Option.getD_some] at hmono
      have hS2' : (maxPalEnd T i)[idx1 + 1]'(by omega) = (maxPalEnd T i)[idx2]'hlt2 :=
        getElem_idx_eq (by omega) _
      have hS1' : (maxPalEnd T i)[idx1]'hlt1 = (maxPalEnd T i)[idx2 - 1]'(by omega) :=
        getElem_idx_eq (by omega) _
      have hdiff1' : (maxPalEnd T i)[idx2 - 1]'(by omega) -
          (maxPalEnd T i)[idx1 - 1]'(by omega) = (palGroupsOfList (maxPalEnd T i))[r].diff := by
        rw [← hS1']; exact hdiff1
      rw [hS2', hS1', hdiff2, hdiff1'] at hmono
      omega
  refine ⟨hmono_diff, ?_⟩
  intro r hr
  have h1 := hmono_diff r (by omega)
  have h2 : (palGroupsOfList (maxPalEnd T i))[r + 1].diff <
      (palGroupsOfList (maxPalEnd T i))[r + 2].diff := hmono_diff (r + 1) hr
  have hcnt2 : 1 ≤ ((palGroupsOfList (maxPalEnd T i))[r + 2]'hr).count :=
    hcnt _ (List.getElem_mem hr)
  have hcnt1 : 1 ≤ ((palGroupsOfList (maxPalEnd T i))[r + 1]'(by omega)).count :=
    hcnt _ (List.getElem_mem (by omega))
  obtain ⟨idx2, hlt2, hS2, hcase2⟩ := group_elem_index_in_flatMap hinc (r + 2) hr 0 (by omega)
  rcases hcase2 with ⟨h0, _, _⟩ | ⟨hpos2, hdiff2, hprev2, _⟩
  · omega
  obtain ⟨idx1, hlt1, hS1, hcase1⟩ := group_elem_index_in_flatMap hinc (r + 1) (by omega)
    (((palGroupsOfList (maxPalEnd T i))[r + 1]'(by omega)).count - 1) (by omega)
  rcases hcase1 with ⟨h0, _, _⟩ | ⟨hpos1, hdiff1, hprev1, hprev1'⟩
  · omega
  have hidx_eq : idx2 - 1 = idx1 := by
    have hlast_eq : (maxPalEnd T i)[idx2 - 1]'(by omega) = (maxPalEnd T i)[idx1]'hlt1 := by
      have hp := (hprev2 rfl).2
      have hgr : (palGroupsOfList (maxPalEnd T i))[r + 2 - 1]'(by omega) =
          (palGroupsOfList (maxPalEnd T i))[r + 1]'(by omega) := getElem_idx_eq (by omega) _
      rw [hp, hgr, hS1, PalGroup.last_eq, PalGroup.elem_eq]
    exact (List.Nodup.getElem_inj_iff (hinc.imp ne_of_lt)).mp hlast_eq
  have hS2' : (maxPalEnd T i)[idx1 + 1]'(by omega) = (maxPalEnd T i)[idx2]'hlt2 :=
    getElem_idx_eq (by omega) _
  have hS1' : (maxPalEnd T i)[idx1]'hlt1 = (maxPalEnd T i)[idx2 - 1]'(by omega) :=
    getElem_idx_eq (by omega) _
  have hdiff1' : (maxPalEnd T i)[idx2 - 1]'(by omega) -
      (maxPalEnd T i)[idx1 - 1]'(by omega) = (palGroupsOfList (maxPalEnd T i))[r + 1].diff := by
    rw [← hS1']; exact hdiff1
  have hfib := maxPalEnd_diff_fib T i idx1 hpos1 (by omega) (by
    rw [seqDiff_of_pos (j := idx1) _ hpos1, seqDiff_of_pos (j := idx1 + 1) _ (by omega)]
    simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : idx1 - 1 < (maxPalEnd T i).length),
      List.getElem?_eq_getElem hlt1,
      List.getElem?_eq_getElem (by omega : idx1 + 1 < (maxPalEnd T i).length), Option.getD_some]
    rw [hS2', hS1', hdiff2, hdiff1']
    omega)
  rw [seqDiff_of_pos (j := idx1) _ hpos1, seqDiff_of_pos (j := idx1 + 1) _ (by omega)] at hfib
  simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : idx1 - 1 < (maxPalEnd T i).length),
    List.getElem?_eq_getElem hlt1,
    List.getElem?_eq_getElem (by omega : idx1 + 1 < (maxPalEnd T i).length),
    Option.getD_some] at hfib
  rw [hS2', hS1', hdiff2, hdiff1'] at hfib
  have hprev_diff : (palGroupsOfList (maxPalEnd T i))[r].diff ≤
      seqDiff (maxPalEnd T i) (idx1 - 1) := by
    by_cases hr0 : r = 0
    · subst hr0
      obtain ⟨hne, h0d, _, _, _⟩ := palGroupsOfList_head_and_adj (hS_ne (by omega)) hinc
      have hd0 : (palGroupsOfList (maxPalEnd T i))[0].diff = 0 := by
        rwa [← List.head_eq_getElem_zero]
      rw [hd0]
      exact Nat.zero_le _
    · by_cases hcnt1_eq : ((palGroupsOfList (maxPalEnd T i))[r + 1]'(by omega)).count = 1
      · have hcnt_r : 1 ≤ ((palGroupsOfList (maxPalEnd T i))[r]'(by omega)).count :=
          hcnt _ (List.getElem_mem (by omega))
        obtain ⟨idx0, hlt0, hS0, hcase0⟩ := group_elem_index_in_flatMap hinc r (by omega)
          (((palGroupsOfList (maxPalEnd T i))[r]'(by omega)).count - 1) (by omega)
        rcases hcase0 with ⟨h0, _, _⟩ | ⟨hpos0, hdiff0, _, _⟩
        · exact absurd h0 hr0
        have hidx0_eq : idx1 - 1 = idx0 := by
          have hlast0 : (maxPalEnd T i)[idx1 - 1]'(by omega) = (maxPalEnd T i)[idx0]'hlt0 := by
            have hp := (hprev1 (by omega)).2
            have hgr : (palGroupsOfList (maxPalEnd T i))[r + 1 - 1]'(by omega) =
                (palGroupsOfList (maxPalEnd T i))[r]'(by omega) := getElem_idx_eq (by omega) _
            rw [hp, hgr, hS0, PalGroup.last_eq, PalGroup.elem_eq]
          exact (List.Nodup.getElem_inj_iff (hinc.imp ne_of_lt)).mp hlast0
        rw [hidx0_eq, seqDiff_of_pos _ hpos0]
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : idx0 - 1 < (maxPalEnd T i).length),
          List.getElem?_eq_getElem hlt0, Option.getD_some]
        rw [hdiff0]
      · obtain ⟨idx0, hlt0, hS0, hcase0⟩ := group_elem_index_in_flatMap hinc (r + 1) (by omega)
          (((palGroupsOfList (maxPalEnd T i))[r + 1]'(by omega)).count - 2) (by omega)
        rcases hcase0 with ⟨h0, _, _⟩ | ⟨hpos0, hdiff0, _, _⟩
        · omega
        have hidx0_eq : idx1 - 1 = idx0 := by
          have heq0 : (maxPalEnd T i)[idx1 - 1]'(by omega) = (maxPalEnd T i)[idx0]'hlt0 := by
            rw [hprev1' (by omega), hS0]
            exact congrArg _ (by omega)
          exact (List.Nodup.getElem_inj_iff (hinc.imp ne_of_lt)).mp heq0
        rw [hidx0_eq, seqDiff_of_pos _ hpos0]
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : idx0 - 1 < (maxPalEnd T i).length),
          List.getElem?_eq_getElem hlt0, Option.getD_some]
        rw [hdiff0]
        omega
  omega

/-- Elementary Fibonacci lower bound `2 ^ (k / 2) ≤ Nat.fib (k + 1)`. -/
private theorem two_pow_half_le_fib (k : ℕ) : 2 ^ (k / 2) ≤ Nat.fib (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [Nat.fib]
    | 1 => simp [Nat.fib]
    | n + 2 =>
      have h1 : 2 ^ (n / 2) ≤ Nat.fib (n + 1) := ih n (by omega)
      have h2 : 2 ^ ((n + 1) / 2) ≤ Nat.fib (n + 2) := ih (n + 1) (by omega)
      have hmono : 2 ^ (n / 2) ≤ 2 ^ ((n + 1) / 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hfib : Nat.fib (n + 2 + 1) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
        rw [Nat.fib_add_two]
      rw [show (n + 2) / 2 = n / 2 + 1 by omega, Nat.pow_succ, Nat.mul_two, hfib]
      omega

/-- **Lemma 2(iii)** (`lem:maximal_palindromes`, `main.tex:284-285`):
the number of arithmetic-progression groups representing $\MaxPalE_T(i)$ is $O(\log i)$,
explicitly bounded by `2 * Nat.log 2 i + 3`. -/
theorem palGroups_length_le_log {α : Type*} [DecidableEq α] (T : List α) (i : ℕ) :
    (palGroups T i).length ≤ 2 * Nat.log 2 i + 3 := by
  have hsf := palGroups_diff_strict_and_fib T i
  dsimp only at hsf
  simp only [palGroups_eq] at hsf ⊢
  by_cases hm : (palGroupsOfList (maxPalEnd T i)).length ≤ 2
  · omega
  have hS_ne : maxPalEnd T i ≠ [] := by
    intro h0
    rw [h0, palGroupsOfList_nil] at hm; simp at hm
  have hinc : (maxPalEnd T i).Pairwise (· < ·) := pairwise_lt_maxPalEnd T i
  obtain ⟨hne, h0d, _, _, hadj⟩ := palGroupsOfList_head_and_adj hS_ne hinc
  obtain ⟨hstrict, hfib_step⟩ := hsf
  have hfib_le : ∀ r (hr : r < (palGroupsOfList (maxPalEnd T i)).length),
      Nat.fib r ≤ (palGroupsOfList (maxPalEnd T i))[r].diff := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr
      match r with
      | 0 => simp [Nat.fib]
      | 1 =>
        have hd0 : (palGroupsOfList (maxPalEnd T i))[0].diff = 0 := by
          rwa [← List.head_eq_getElem_zero]
        have h01 : (palGroupsOfList (maxPalEnd T i))[0].diff <
            (palGroupsOfList (maxPalEnd T i))[1].diff := hstrict 0 hr
        simp only [Nat.fib_one]
        omega
      | n + 2 =>
        have h1 := ih n (by omega) (by omega)
        have h2 := ih (n + 1) (by omega) (by omega)
        have h3 := hfib_step n hr
        rw [Nat.fib_add_two]
        omega
  have hlast_lt : ((palGroupsOfList (maxPalEnd T i))[
      (palGroupsOfList (maxPalEnd T i)).length - 1]'(by omega)).diff < i := by
    have hadj_last := hadj ((palGroupsOfList (maxPalEnd T i)).length - 2) (by omega)
    have hgr : (palGroupsOfList (maxPalEnd T i))[
        (palGroupsOfList (maxPalEnd T i)).length - 2 + 1]'(by omega) =
        (palGroupsOfList (maxPalEnd T i))[
          (palGroupsOfList (maxPalEnd T i)).length - 1]'(by omega) :=
      getElem_idx_eq (by omega) _
    have hdiff_last : ((palGroupsOfList (maxPalEnd T i))[
        (palGroupsOfList (maxPalEnd T i)).length - 1]'(by omega)).diff =
        ((palGroupsOfList (maxPalEnd T i))[
          (palGroupsOfList (maxPalEnd T i)).length - 1]'(by omega)).start -
        ((palGroupsOfList (maxPalEnd T i))[
          (palGroupsOfList (maxPalEnd T i)).length - 2]'(by omega)).last := by
      have h1 := hadj_last.1; rwa [hgr] at h1
    have hlt_last : ((palGroupsOfList (maxPalEnd T i))[
        (palGroupsOfList (maxPalEnd T i)).length - 2]'(by omega)).last <
        ((palGroupsOfList (maxPalEnd T i))[
          (palGroupsOfList (maxPalEnd T i)).length - 1]'(by omega)).start := by
      have h1 := hadj_last.2.1; rwa [hgr] at h1
    have hcnt := palGroupsOfList_count_pos hinc
    have hmem_prev := mem_of_mem_group hinc
      (List.getElem_mem (n := (palGroupsOfList (maxPalEnd T i)).length - 2) (by omega))
      (PalGroup.last_mem_elems (hcnt _ (List.getElem_mem (by omega))))
    have hmem_last := mem_of_mem_group hinc
      (List.getElem_mem (n := (palGroupsOfList (maxPalEnd T i)).length - 1) (by omega))
      (PalGroup.start_mem_elems (hcnt _ (List.getElem_mem (by omega))))
    have h1 := (mem_maxPalEnd_iff.mp hmem_prev).1
    have h2 := (mem_maxPalEnd_iff.mp hmem_last).2.1
    omega
  have hfib_lt : Nat.fib ((palGroupsOfList (maxPalEnd T i)).length - 1) < i :=
    lt_of_le_of_lt (hfib_le ((palGroupsOfList (maxPalEnd T i)).length - 1) (by omega)) hlast_lt
  have hpow_lt : 2 ^ (((palGroupsOfList (maxPalEnd T i)).length - 2) / 2) < i :=
    lt_of_le_of_lt (by
      have := two_pow_half_le_fib ((palGroupsOfList (maxPalEnd T i)).length - 2)
      rwa [show (palGroupsOfList (maxPalEnd T i)).length - 2 + 1 =
        (palGroupsOfList (maxPalEnd T i)).length - 1 by omega] at this) hfib_lt
  have hlog : ((palGroupsOfList (maxPalEnd T i)).length - 2) / 2 ≤ Nat.log 2 i :=
    Nat.le_log_of_pow_le (by omega) (Nat.le_of_lt hpow_lt)
  omega

/-- **Lemma 2(iv)** (`lem:maximal_palindromes`, `main.tex:286-287`):
for every group $G = \langle s, d, t \rangle$ in `palGroups T i` with `0 < d` (in particular
whenever $t \ge 2$), the common difference $d$ is a period of every maximal palindrome ending at
$i$ whose length belongs to $G$. -/
theorem palGroup_isPeriod {α : Type*} [DecidableEq α] (T : List α) (i r : ℕ)
    (hr : r < (palGroups T i).length) (hd : 0 < (palGroups T i)[r].diff)
    {s : ℕ} (hs : s ∈ (palGroups T i)[r].elems) :
    IsPeriod (T.extract (i - s) i) (palGroups T i)[r].diff := by
  simp only [palGroups_eq] at hr hd hs ⊢
  have hinc : (maxPalEnd T i).Pairwise (· < ·) := pairwise_lt_maxPalEnd T i
  obtain ⟨j, hj, rfl⟩ := (PalGroup.mem_elems_iff _ _).mp hs
  obtain ⟨idx, hlt, hSidx, hcase⟩ := group_elem_index_in_flatMap hinc r hr j hj
  rcases hcase with ⟨rfl, _, _⟩ | ⟨hpos, hdiff, _, _⟩
  · have hS_ne : maxPalEnd T i ≠ [] := by
      intro h0; rw [h0, palGroupsOfList_nil] at hr; simp at hr
    obtain ⟨hne, h0d, _, _, _⟩ := palGroupsOfList_head_and_adj hS_ne hinc
    have hd0 : (palGroupsOfList (maxPalEnd T i))[0].diff = 0 := by
      rwa [← List.head_eq_getElem_zero]
    omega
  set a := (maxPalEnd T i)[idx - 1]'(by omega)
  set b := (palGroupsOfList (maxPalEnd T i))[r].elem j
  have ha_mem : IsMaxPalEnd T i a := mem_maxPalEnd_iff.mp (List.getElem_mem _)
  have hb_mem : IsMaxPalEnd T i b := mem_maxPalEnd_iff.mp (hSidx ▸ List.getElem_mem _)
  have hab : a < b := by
    rw [← hSidx]
    exact (List.pairwise_iff_getElem.mp hinc) (idx - 1) idx (by omega) hlt (by omega)
  have hsuf : T.extract (i - a) i <:+ T.extract (i - b) i := by
    rw [← extract_suffix_eq T (by omega) hb_mem.2.1 hb_mem.2.2.1]
    exact List.drop_suffix _ _
  have hlen_a : (T.extract (i - a) i).length = a := by
    have := ha_mem.2.1; have := ha_mem.2.2.1
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hlen_b : (T.extract (i - b) i).length = b := by
    have := hb_mem.2.1; have := hb_mem.2.2.1
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hper := (isPeriod_of_suffix_palindrome hb_mem.2.2.2.1 ha_mem.2.2.2.1 hsuf
    (by omega)).2
  have hsub : b - a = (palGroupsOfList (maxPalEnd T i))[r].diff := by
    rw [← hSidx]; exact hdiff
  rw [hlen_b, hlen_a, hsub] at hper
  exact hper

/-- Corollary of Lemma 2(iv) matching the literal condition $t \ge 2$ (`main.tex:286`). -/
theorem palGroup_isPeriod_of_count_ge_two {α : Type*} [DecidableEq α] (T : List α) (i r : ℕ)
    (hr : r < (palGroups T i).length) (ht : 2 ≤ (palGroups T i)[r].count)
    {s : ℕ} (hs : s ∈ (palGroups T i)[r].elems) :
    IsPeriod (T.extract (i - s) i) (palGroups T i)[r].diff := by
  have hd_pos : 0 < (palGroups T i)[r].diff := by
    have hsf := palGroups_diff_strict_and_fib T i
    dsimp only at hsf
    simp only [palGroups_eq] at hr ht hsf ⊢
    have hS_ne : maxPalEnd T i ≠ [] := by
      intro h0; rw [h0, palGroupsOfList_nil] at hr; simp at hr
    have hinc : (maxPalEnd T i).Pairwise (· < ·) := pairwise_lt_maxPalEnd T i
    obtain ⟨hne, _, h0c, _, _⟩ := palGroupsOfList_head_and_adj hS_ne hinc
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      have hc1 : (palGroupsOfList (maxPalEnd T i))[0].count = 1 := by
        rwa [← List.head_eq_getElem_zero]
      omega
    have hstrict := hsf.1
    have hle : ∀ q (hq : q < (palGroupsOfList (maxPalEnd T i)).length),
        0 < q → 0 < (palGroupsOfList (maxPalEnd T i))[q].diff := by
      intro q hq hq0
      induction q with
      | zero => omega
      | succ q' ih =>
        by_cases hq' : q' = 0
        · subst hq'; exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hstrict 0 hq)
        · exact Nat.lt_trans (ih (by omega) (by omega)) (hstrict q' hq)
    exact hle r hr hr_pos
  exact palGroup_isPeriod T i r hr hd_pos hs

/-! ## Palindromic $(uv)^p u$ factorization (`lem:batched_extension`, `main.tex:449-454`) -/

/-- Indexed access into a list with period `d > 0` depends only on `m % d`. -/
private theorem getElem_eq_mod_of_isPeriod {α : Type*} {w : List α} {d : ℕ}
    (hd : 0 < d) (hper : IsPeriod w d) (m : ℕ) (hm : m < w.length) :
    w[m]'hm = w[m % d]'(Nat.lt_of_le_of_lt (Nat.mod_le m d) hm) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hmd : m < d
    · exact getElem_idx_eq (Nat.mod_eq_of_lt hmd).symm hm
    · have hstep := hper (m - d) (by omega)
      have heq1 : w[m]'hm = w[m - d + d]'(by omega) := getElem_idx_eq (by omega) hm
      rw [heq1, ← hstep, ih (m - d) (by omega) (by omega)]
      exact getElem_idx_eq (Nat.mod_eq_sub_mod (by omega)).symm _

/-- Indexed access into `(List.replicate m v).flatten`. -/
theorem getElem?_flatten_replicate {α : Type*} {v : List α} (m p : ℕ)
    (hp : p < m * v.length) :
    ((List.replicate m v).flatten)[p]? = v[p % v.length]? := by
  induction m generalizing p with
  | zero => simp at hp
  | succ m' ih =>
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hpd : p < v.length
    · rw [List.getElem?_append_left hpd, Nat.mod_eq_of_lt hpd]
    · rw [List.getElem?_append_right (by omega),
        ih (p - v.length) (by rw [Nat.succ_mul] at hp; omega)]
      congr 1; exact (Nat.mod_eq_sub_mod (by omega)).symm

/-- Helper: a list `w` of length `k * d + uLen` (`uLen ≤ d`) with period `d` equals
`(List.replicate k (w.take d)).flatten ++ w.take uLen`. -/
theorem eq_replicate_append_of_isPeriod {α : Type*} {w : List α} {d k uLen : ℕ}
    (hd : 0 < d) (hu : uLen ≤ d) (hlen : w.length = k * d + uLen) (hper : IsPeriod w d) :
    w = (List.replicate k (w.take d)).flatten ++ w.take uLen := by
  apply List.ext_getElem?
  intro j
  have hrep_len : ((List.replicate k (w.take d)).flatten).length = k * d := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    by_cases hk : k = 0
    · simp [hk]
    · have hdw : d ≤ w.length :=
        calc d = 1 * d := (Nat.one_mul d).symm
          _ ≤ k * d := Nat.mul_le_mul_right d (by omega)
          _ ≤ w.length := by omega
      rw [List.length_take_of_le hdw]
  have htake_u_len : (w.take uLen).length = uLen := List.length_take_of_le (by omega)
  by_cases hj : j < w.length
  · rw [List.getElem?_eq_getElem hj]
    by_cases hjk : j < k * d
    · rw [List.getElem?_append_left (by omega)]
      have hk1 : 1 ≤ k := by cases k with | zero => simp at hjk | succ => omega
      have hdw : d ≤ w.length :=
        calc d = 1 * d := (Nat.one_mul d).symm
          _ ≤ k * d := Nat.mul_le_mul_right d hk1
          _ ≤ w.length := by omega
      have htd : (w.take d).length = d := List.length_take_of_le hdw
      rw [getElem?_flatten_replicate k j (by rw [htd]; exact hjk), htd,
        List.getElem?_take_of_lt (Nat.mod_lt j hd),
        List.getElem?_eq_getElem (by have := Nat.mod_lt j hd; omega)]
      exact congrArg some (getElem_eq_mod_of_isPeriod hd hper j hj)
    · rw [List.getElem?_append_right (by omega), hrep_len,
        List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)]
      have hmod_eq : j % d = j - k * d := by
        have hlt : j - k * d < d := by omega
        have hcomm : d * k = k * d := Nat.mul_comm d k
        have hj_eq : j = (j - k * d) + d * k := by omega
        conv_lhs => rw [hj_eq]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      exact congrArg some
        ((getElem_eq_mod_of_isPeriod hd hper j hj).trans (getElem_idx_eq hmod_eq _))
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by rw [List.length_append, hrep_len, htake_u_len]; omega)]

/-- Helper: if `w` is a palindrome of length `p * d + uLen` with `p ≥ 1`, `1 ≤ uLen ≤ d`, and
period `d`, then `u = w.take uLen` and `v = w.extract uLen d` are both palindromes. -/
theorem uv_palindromes_of_isPeriod {α : Type*} {w : List α} {d p uLen : ℕ}
    (hpal : w.Palindrome) (hp : 1 ≤ p) (hu1 : 1 ≤ uLen) (hud : uLen ≤ d)
    (hlen : w.length = p * d + uLen) (hper : IsPeriod w d) :
    (w.take uLen).Palindrome ∧ (w.extract uLen d).Palindrome := by
  have hd : 0 < d := by omega
  have hdw : d ≤ w.length :=
    calc d = 1 * d := (Nat.one_mul d).symm
      _ ≤ p * d := Nat.mul_le_mul_right d hp
      _ ≤ w.length := by omega
  have hw_sym := List.Palindrome.iff_getElem?.mp hpal
  constructor
  · rw [List.Palindrome.iff_getElem?]
    intro k hk
    rw [List.length_take_of_le (by omega)] at hk
    rw [List.length_take_of_le (by omega), List.getElem?_take_of_lt hk,
      List.getElem?_take_of_lt (by omega), hw_sym k (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    congr 1
    rw [getElem_eq_mod_of_isPeriod hd hper (w.length - 1 - k) (by omega),
      getElem_eq_mod_of_isPeriod hd hper (uLen - 1 - k) (by omega)]
    apply getElem_idx_eq
    have hlen_sub : w.length - 1 - k = (uLen - 1 - k) + d * p := by
      rw [hlen, Nat.mul_comm]; omega
    rw [hlen_sub, Nat.add_mul_mod_self_left]
  · rw [List.Palindrome.iff_getElem?]
    intro k hk
    have hlen_v : (w.extract uLen d).length = d - uLen := by
      simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
    rw [hlen_v] at hk ⊢
    simp only [List.extract_eq_take_drop]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      List.getElem?_take_of_lt (by omega), List.getElem?_drop, hw_sym (uLen + k) (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    congr 1
    rw [getElem_eq_mod_of_isPeriod hd hper (w.length - 1 - (uLen + k)) (by omega),
      getElem_eq_mod_of_isPeriod hd hper (uLen + (d - uLen - 1 - k)) (by omega)]
    apply getElem_idx_eq
    have hmul_split : p * d = d + d * (p - 1) := by
      have hp_eq : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp_eq]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, Nat.add_comm]
    have hlen_sub : w.length - 1 - (uLen + k) =
        (uLen + (d - uLen - 1 - k)) + d * (p - 1) := by
      rw [hlen, hmul_split]; omega
    rw [hlen_sub, Nat.add_mul_mod_self_left]

/-- Exact upper bound `G.start ≤ 3 * G.diff` (so `p = (G.start - 1) / G.diff ∈ {1, 2}`) for every
non-initial group `G = (palGroups T i)[r]` (`1 ≤ r`). -/
theorem palGroup_start_le_three_mul_diff {α : Type*} [DecidableEq α] (T : List α) (i r : ℕ)
    (hr0 : 0 < r) (hr : r < (palGroups T i).length) :
    (palGroups T i)[r].start ≤ 3 * (palGroups T i)[r].diff := by
  have hsf := palGroups_diff_strict_and_fib T i
  dsimp only at hsf
  simp only [palGroups_eq] at hr hsf ⊢
  have hinc : (maxPalEnd T i).Pairwise (· < ·) := pairwise_lt_maxPalEnd T i
  have hcnt : ∀ G ∈ palGroupsOfList (maxPalEnd T i), 1 ≤ G.count := palGroupsOfList_count_pos hinc
  have hS_ne : maxPalEnd T i ≠ [] := by
    intro h0; rw [h0, palGroupsOfList_nil] at hr; simp at hr
  obtain ⟨hne, h0d, h0c, _, hadj⟩ := palGroupsOfList_head_and_adj hS_ne hinc
  have hstrict := hsf.1
  set d := (palGroupsOfList (maxPalEnd T i))[r].diff
  set s := (palGroupsOfList (maxPalEnd T i))[r].start
  set Lprev := ((palGroupsOfList (maxPalEnd T i))[r - 1]'(by omega)).last
  have hadj_r := hadj (r - 1) (by omega)
  have hgr : (palGroupsOfList (maxPalEnd T i))[r - 1 + 1]'(by omega) =
      (palGroupsOfList (maxPalEnd T i))[r]'hr := getElem_idx_eq (by omega) _
  have hd_eq : d = s - Lprev := by have h := hadj_r.1; rwa [hgr] at h
  have hLs : Lprev < s := by have h := hadj_r.2.1; rwa [hgr] at h
  have hd_pos : 0 < d := by omega
  by_contra hgt
  have hs_ge : 3 * d + 1 ≤ s := by omega
  have hLprev_ge : 2 * d + 1 ≤ Lprev := by omega
  have hs_mem : IsMaxPalEnd T i s := mem_maxPalEnd_iff.mp (mem_of_mem_group hinc
    (List.getElem_mem hr) (PalGroup.start_mem_elems (hcnt _ (List.getElem_mem hr))))
  have hL_mem : IsMaxPalEnd T i Lprev := mem_maxPalEnd_iff.mp (mem_of_mem_group hinc
    (List.getElem_mem (n := r - 1) (by omega))
    (PalGroup.last_mem_elems (hcnt _ (List.getElem_mem (n := r - 1) (by omega)))))
  have hsub_mem : IsMaxPalEnd T i (Lprev - d) := by
    rw [hd_eq]; exact isMaxPalEnd_sub_of_lt hL_mem hs_mem hLs (by omega)
  have hr1_pos : 0 < r - 1 := by
    by_contra h0
    have hr1 : r - 1 = 0 := by omega
    have hcnt0 : 1 ≤ ((palGroupsOfList (maxPalEnd T i))[0]'(by omega)).count :=
      hcnt _ (List.getElem_mem (n := 0) (by omega))
    obtain ⟨idx0, hlt0, hS0, hcase0⟩ := group_elem_index_in_flatMap hinc 0 (by omega) 0 (by omega)
    rcases hcase0 with ⟨_, _, rfl⟩ | ⟨hpos0, _, _, _⟩
    · have hc1 : (palGroupsOfList (maxPalEnd T i))[0].count = 1 := by
        rwa [← List.head_eq_getElem_zero]
      have hL_eq : Lprev = (maxPalEnd T i)[0]'hlt0 := by
        have hgr0 : (palGroupsOfList (maxPalEnd T i))[r - 1]'(by omega) =
            (palGroupsOfList (maxPalEnd T i))[0]'(by omega) := getElem_idx_eq hr1 _
        dsimp only [Lprev]
        rw [hgr0, hS0, PalGroup.elem_zero, PalGroup.last_eq, hc1]
        simp
      have hmem_sub : Lprev - d ∈ maxPalEnd T i := mem_maxPalEnd_iff.mpr hsub_mem
      obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hmem_sub
      by_cases hk0 : k = 0
      · subst hk0; omega
      · have := (List.pairwise_iff_getElem.mp hinc) 0 k hlt0 hk (by omega)
        omega
    · omega
  have hcnt_r1 : 1 ≤ ((palGroupsOfList (maxPalEnd T i))[r - 1]'(by omega)).count :=
    hcnt _ (List.getElem_mem (n := r - 1) (by omega))
  obtain ⟨idxL, hltL, hSL, hcaseL⟩ := group_elem_index_in_flatMap hinc (r - 1) (by omega)
    (((palGroupsOfList (maxPalEnd T i))[r - 1]'(by omega)).count - 1) (by omega)
  rcases hcaseL with ⟨h0, _, _⟩ | ⟨hposL, hdiffL, _, _⟩
  · omega
  set a := (maxPalEnd T i)[idxL - 1]'(by omega)
  set q := ((palGroupsOfList (maxPalEnd T i))[r - 1]'(by omega)).diff
  have ha_mem : IsMaxPalEnd T i a := mem_maxPalEnd_iff.mp (List.getElem_mem _)
  have hSL_eq : (maxPalEnd T i)[idxL]'hltL = Lprev := by
    dsimp only [Lprev]; rw [hSL, PalGroup.elem_eq, PalGroup.last_eq]
  have ha_lt_L : a < Lprev := by
    rw [← hSL_eq]
    exact (List.pairwise_iff_getElem.mp hinc) (idxL - 1) idxL (by omega) hltL (by omega)
  have hq_eq : Lprev - a = q := by rw [← hSL_eq]; exact hdiffL
  have hq_lt_d : q < d := by
    have h := hstrict (r - 1) (by omega)
    rwa [hgr] at h
  have hq_pos : 0 < q := by omega
  have hper_s_d : IsPeriod (T.extract (i - s) i) d := by
    have h := palGroup_isPeriod T i r (by rw [palGroups_eq]; exact hr)
      (by simp only [palGroups_eq]; exact hd_pos)
      (by simp only [palGroups_eq]; exact PalGroup.start_mem_elems (hcnt _ (List.getElem_mem hr)))
    simpa only [palGroups_eq] using h
  have hper_L_q : IsPeriod (T.extract (i - Lprev) i) q := by
    have h := palGroup_isPeriod T i (r - 1) (by rw [palGroups_eq]; omega)
      (by simp only [palGroups_eq]; exact hq_pos)
      (by simp only [palGroups_eq]; exact PalGroup.last_mem_elems hcnt_r1)
    simpa only [palGroups_eq] using h
  have hsi : s ≤ i := hs_mem.2.1
  have hiT : i ≤ T.length := hs_mem.2.2.1
  have hLi : Lprev ≤ i := hL_mem.2.1
  have hai : a ≤ i := ha_mem.2.1
  have hlen_s : (T.extract (i - s) i).length = s := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hlen_L : (T.extract (i - Lprev) i).length = Lprev := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hper_s_q : IsPeriod (T.extract (i - s) i) q := by
    intro k hk
    have hk_s : k + q < s := by omega
    have hget_L : ∀ m (hm : m < Lprev),
        (T.extract (i - s) i)[d + m]'(by omega) = (T.extract (i - Lprev) i)[m]'(by omega) := by
      intro m hm
      simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
      exact getElem_idx_eq (by omega) _
    by_cases hkd : d ≤ k
    · have h1 := hper_L_q (k - d) (by omega)
      have ha1 : (T.extract (i - s) i)[k]'(by omega) =
          (T.extract (i - Lprev) i)[k - d]'(by omega) :=
        (getElem_idx_eq (by omega) _).trans (hget_L (k - d) (by omega))
      have ha2 : (T.extract (i - s) i)[k + q]'hk =
          (T.extract (i - Lprev) i)[k - d + q]'(by omega) :=
        (getElem_idx_eq (by omega) _).trans (hget_L (k - d + q) (by omega))
      rw [ha1, h1, ← ha2]
    · have hstep1 := hper_s_d k (by omega)
      have hstep2 := hper_L_q k (by omega)
      have hstep3 := hper_s_d (k + q) (by omega)
      have ha1 : (T.extract (i - s) i)[k + d]'(by omega) =
          (T.extract (i - Lprev) i)[k]'(by omega) :=
        (getElem_idx_eq (by omega) _).trans (hget_L k (by omega))
      have ha2 : (T.extract (i - s) i)[k + q + d]'(by omega) =
          (T.extract (i - Lprev) i)[k + q]'(by omega) :=
        (getElem_idx_eq (by omega) _).trans (hget_L (k + q) (by omega))
      exact hstep1.trans (ha1.trans (hstep2.trans (ha2.symm.trans hstep3.symm)))
  set y := s - q
  have hy_pal : (T.extract (i - y) i).Palindrome := by
    rw [← extract_suffix_eq T (b := y) (c := s) (by omega) hsi hiT]
    rw [show s - y = q by omega]
    exact palindrome_drop_of_isPeriod hs_mem.2.2.2.1 hq_pos (by omega) hper_s_q
  have hy_max : IsMaxPalEnd T i y := by
    refine ⟨by omega, by omega, hiT, hy_pal, ?_⟩
    by_cases hiT_eq : i = T.length
    · exact Or.inr (Or.inl hiT_eq)
    refine Or.inr (Or.inr ?_)
    have hmax_a : T[i - a - 1]? ≠ T[i]? := by
      rcases ha_mem.2.2.2.2 with h1 | h2 | h3
      · omega
      · exact absurd h2 hiT_eq
      · exact h3
    have hchar_eq : T[i - y - 1]? = T[i - a - 1]? := by
      have hstep := hper_s_d (q - 1) (by omega)
      simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop] at hstep
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      congr 1
      exact (getElem_idx_eq (by omega) _).trans (hstep.trans (getElem_idx_eq (by omega) _))
    rwa [hchar_eq]
  have hcnt_r : 1 ≤ ((palGroupsOfList (maxPalEnd T i))[r]'hr).count :=
    hcnt _ (List.getElem_mem hr)
  obtain ⟨idxS, hltS, hSS, hcaseS⟩ := group_elem_index_in_flatMap hinc r hr 0 (by omega)
  rcases hcaseS with ⟨h0, _, _⟩ | ⟨hposS, _, hprevS, _⟩
  · omega
  have hidx_eq : idxS - 1 = idxL := by
    have heq : (maxPalEnd T i)[idxS - 1]'(by omega) = (maxPalEnd T i)[idxL]'hltL := by
      rw [(hprevS rfl).2, hSL_eq]
    exact (List.Nodup.getElem_inj_iff (hinc.imp ne_of_lt)).mp heq
  have hbet := not_mem_between_adj hinc (j := idxL) (by omega) (mem_maxPalEnd_iff.mpr hy_max)
  have hS_next : (maxPalEnd T i)[idxL + 1]'(by omega) = s := by
    have := getElem_idx_eq (l := maxPalEnd T i) (show idxL + 1 = idxS by omega) (by omega)
    rw [this, hSS, PalGroup.elem_zero]
  rw [hSL_eq, hS_next] at hbet
  exact hbet ⟨by omega, by omega⟩

/-- **Palindromic factorization of a group** (part 1 of Lemma 4, `lem:batched_extension`,
`main.tex:449-454`): for every group `G = (palGroups T i)[r]` with `1 ≤ r` (so `d = G.diff > 0`),
there exist palindromes `u, v` with `1 ≤ |u| ≤ d`, `|u| + |v| = d`, and `p ∈ {1, 2}` such that:
- every element `G.elem j` corresponds to `(u ++ v)^{p + j} ++ u`,
- both `|u|` (`u`) and `d + |u|` (`u ++ v ++ u`) belong to `maxPalEnd T i`, and
- every element of `extendedGroup G` belongs to `maxPalEnd T i` and equals `(u ++ v)^q ++ u`. -/
theorem palGroup_uv_factorization {α : Type*} [DecidableEq α] (T : List α) (i r : ℕ)
    (hr0 : 0 < r) (hr : r < (palGroups T i).length) :
    let G := (palGroups T i)[r]
    let d := G.diff
    let uLen := (G.start - 1) % d + 1
    let p := (G.start - 1) / d
    ∃ u v : List α,
      u.Palindrome ∧ v.Palindrome ∧
      u.length = uLen ∧ (u ++ v).length = d ∧
      (p = 1 ∨ p = 2) ∧
      (∀ q < (extendedGroup G).count,
        (extendedGroup G).elem q ∈ maxPalEnd T i ∧
        T.extract (i - (extendedGroup G).elem q) i =
          (List.replicate q (u ++ v)).flatten ++ u) ∧
      (∀ j < G.count,
        G.elem j = (extendedGroup G).elem (p + j) ∧
        T.extract (i - G.elem j) i =
          (List.replicate (p + j) (u ++ v)).flatten ++ u) := by
  dsimp only
  simp only [palGroups_eq] at hr ⊢
  have hinc : (maxPalEnd T i).Pairwise (· < ·) := pairwise_lt_maxPalEnd T i
  have hcnt : ∀ G ∈ palGroupsOfList (maxPalEnd T i), 1 ≤ G.count := palGroupsOfList_count_pos hinc
  have hS_ne : maxPalEnd T i ≠ [] := by
    intro h0; rw [h0, palGroupsOfList_nil] at hr; simp at hr
  obtain ⟨hne, h0d, _, _, hadj⟩ := palGroupsOfList_head_and_adj hS_ne hinc
  set G := (palGroupsOfList (maxPalEnd T i))[r]
  have hadj_r := hadj (r - 1) (by omega)
  have hgr : (palGroupsOfList (maxPalEnd T i))[r - 1 + 1]'(by omega) = G :=
    getElem_idx_eq (by omega) _
  have hd_eq : G.diff = G.start - ((palGroupsOfList (maxPalEnd T i))[r - 1]'(by omega)).last := by
    have h := hadj_r.1; rwa [hgr] at h
  have hLs : ((palGroupsOfList (maxPalEnd T i))[r - 1]'(by omega)).last < G.start := by
    have h := hadj_r.2.1; rwa [hgr] at h
  have hd_pos : 0 < G.diff := by omega
  have hG_cnt : 1 ≤ G.count := hcnt G (List.getElem_mem hr)
  have hLprev_mem : IsMaxPalEnd T i ((palGroupsOfList (maxPalEnd T i))[r - 1]'(by omega)).last :=
    mem_maxPalEnd_iff.mp (mem_of_mem_group hinc (List.getElem_mem (n := r - 1) (by omega))
      (PalGroup.last_mem_elems (hcnt _ (List.getElem_mem (n := r - 1) (by omega)))))
  have hs_gt_d : G.diff < G.start := by have := hLprev_mem.1; omega
  have hs_le_3d : G.start ≤ 3 * G.diff := by
    have h := palGroup_start_le_three_mul_diff T i r hr0 (by rw [palGroups_eq]; exact hr)
    simpa only [palGroups_eq] using h
  set uLen := (G.start - 1) % G.diff + 1
  set p := (G.start - 1) / G.diff
  have hdiv : G.diff * p + (G.start - 1) % G.diff = G.start - 1 :=
    Nat.div_add_mod (G.start - 1) G.diff
  have hmod_lt : (G.start - 1) % G.diff < G.diff := Nat.mod_lt (G.start - 1) hd_pos
  have hp_ge1 : 1 ≤ p := by
    by_contra h0
    have hp0 : p = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hp0, Nat.mul_zero, Nat.zero_add] at hdiv
    omega
  have hp_le2 : p ≤ 2 := by
    by_contra h3
    have hmul3 : 3 * G.diff ≤ p * G.diff := Nat.mul_le_mul_right G.diff (by omega)
    rw [Nat.mul_comm] at hdiv
    omega
  have hp_cases : p = 1 ∨ p = 2 := by omega
  have hstart_eq : G.start = p * G.diff + uLen := by
    rw [Nat.mul_comm] at hdiv
    dsimp only [uLen]; omega
  have hu1 : 1 ≤ uLen := by dsimp only [uLen]; omega
  have hud : uLen ≤ G.diff := by dsimp only [uLen]; omega
  have hlast_mem : IsMaxPalEnd T i G.last := mem_maxPalEnd_iff.mp (mem_of_mem_group hinc
    (List.getElem_mem hr) (PalGroup.last_mem_elems hG_cnt))
  have hstart_mem : IsMaxPalEnd T i G.start := mem_maxPalEnd_iff.mp (mem_of_mem_group hinc
    (List.getElem_mem hr) (PalGroup.start_mem_elems hG_cnt))
  have hlast_val : G.last = (p + G.count - 1) * G.diff + uLen := by
    rw [PalGroup.last_eq, hstart_eq]
    have : (p + G.count - 1) * G.diff = p * G.diff + (G.count - 1) * G.diff := by
      rw [show p + G.count - 1 = p + (G.count - 1) by omega, Nat.add_mul]
    omega
  set W := T.extract (i - G.last) i
  have hW_len : W.length = (p + G.count - 1) * G.diff + uLen := by
    simp only [W, List.extract_eq_take_drop, List.length_take, List.length_drop]
    have := hlast_mem.2.1; have := hlast_mem.2.2.1; omega
  have hW_per : IsPeriod W G.diff := by
    have h := palGroup_isPeriod T i r (by rw [palGroups_eq]; exact hr)
      (by simp only [palGroups_eq]; exact hd_pos)
      (by simp only [palGroups_eq]; exact PalGroup.last_mem_elems hG_cnt)
    simpa only [palGroups_eq] using h
  set u := W.take uLen
  set v := W.extract uLen G.diff
  have ⟨hu_pal, hv_pal⟩ := uv_palindromes_of_isPeriod hlast_mem.2.2.2.1 (by omega) hu1 hud
    hW_len hW_per
  have hd_le_W : G.diff ≤ W.length := by
    have : 1 ≤ p + G.count - 1 := by omega
    calc G.diff = 1 * G.diff := (Nat.one_mul G.diff).symm
      _ ≤ (p + G.count - 1) * G.diff := Nat.mul_le_mul_right G.diff this
      _ ≤ (p + G.count - 1) * G.diff + uLen := Nat.le_add_right _ _
      _ = W.length := hW_len.symm
  have huv_eq : u ++ v = W.take G.diff := by
    have h1 : (W.take G.diff).take uLen = u := by
      dsimp only [u]; rw [List.take_take, Nat.min_eq_left hud]
    have h2 : (W.take G.diff).drop uLen = v := by
      dsimp only [v]; rw [List.extract_eq_take_drop, List.drop_take]
    rw [← h1, ← h2, List.take_append_drop]
  have hu_len : u.length = uLen := List.length_take_of_le (by omega)
  have huv_len : (u ++ v).length = G.diff := by
    rw [huv_eq, List.length_take_of_le hd_le_W]
  have hext_eq : extendedGroup G = ⟨uLen, G.diff, G.count + p⟩ :=
    extendedGroup_of_diff_pos hd_pos
  have hW_rep : W = (List.replicate (p + G.count - 1) (u ++ v)).flatten ++ u := by
    rw [huv_eq]
    exact eq_replicate_append_of_isPeriod hd_pos hud hW_len hW_per
  have hrep_suffix : ∀ q < G.count + p,
      T.extract (i - (uLen + q * G.diff)) i = (List.replicate q (u ++ v)).flatten ++ u := by
    intro q hq
    have hle_last : uLen + q * G.diff ≤ G.last := by
      have hqm : q * G.diff ≤ (p + G.count - 1) * G.diff := Nat.mul_le_mul_right G.diff (by omega)
      omega
    rw [← extract_suffix_eq T hle_last hlast_mem.2.1 hlast_mem.2.2.1]
    change W.drop (G.last - (uLen + q * G.diff)) = _
    have hdrop_eq : G.last - (uLen + q * G.diff) = (p + G.count - 1 - q) * G.diff := by
      rw [hlast_val, Nat.sub_mul (p + G.count - 1) q G.diff]; omega
    rw [hdrop_eq, hW_rep]
    have hsplit_rep : List.replicate (p + G.count - 1) (u ++ v) =
        List.replicate (p + G.count - 1 - q) (u ++ v) ++ List.replicate q (u ++ v) := by
      rw [← List.replicate_add]
      congr 1; omega
    rw [hsplit_rep, List.flatten_append, List.append_assoc, List.drop_left']
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, huv_len]
  have hmem_ext : ∀ q < G.count + p, uLen + q * G.diff ∈ maxPalEnd T i := by
    intro q hq
    by_cases hqp : p ≤ q
    · refine mem_of_mem_group hinc (List.getElem_mem hr)
        ((PalGroup.mem_elems_iff G _).mpr ⟨q - p, by omega, ?_⟩)
      rw [PalGroup.elem_eq, hstart_eq]
      have : (q - p) * G.diff + p * G.diff = q * G.diff := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    · rcases hp_cases with hp1 | hp2
      · have hq0 : q = 0 := by omega
        subst hq0
        rw [hp1, Nat.one_mul] at hstart_eq
        have heq_L : uLen + 0 * G.diff =
            ((palGroupsOfList (maxPalEnd T i))[r - 1]'(by omega)).last := by omega
        rw [heq_L]
        exact mem_maxPalEnd_iff.mpr hLprev_mem
      · rw [hp2] at hstart_eq
        rcases eq_or_lt_of_le (show q ≤ 1 by omega) with hq1 | hq0
        · subst hq1
          have heq_L : uLen + 1 * G.diff =
              ((palGroupsOfList (maxPalEnd T i))[r - 1]'(by omega)).last := by omega
          rw [heq_L]
          exact mem_maxPalEnd_iff.mpr hLprev_mem
        · have hq0' : q = 0 := by omega
          subst hq0'
          have hsub : IsMaxPalEnd T i
              (((palGroupsOfList (maxPalEnd T i))[r - 1]'(by omega)).last - G.diff) := by
            rw [hd_eq]; exact isMaxPalEnd_sub_of_lt hLprev_mem hstart_mem hLs (by omega)
          have heq_u : uLen + 0 * G.diff =
              ((palGroupsOfList (maxPalEnd T i))[r - 1]'(by omega)).last - G.diff := by omega
          rw [heq_u]
          exact mem_maxPalEnd_iff.mpr hsub
  refine ⟨u, v, hu_pal, hv_pal, hu_len, huv_len, hp_cases, ?_, ?_⟩
  · intro q hq
    rw [hext_eq] at hq ⊢
    dsimp only at hq
    rw [PalGroup.elem_eq]
    exact ⟨hmem_ext q hq, hrep_suffix q hq⟩
  · intro j hj
    have heq_elem : G.elem j = (extendedGroup G).elem (p + j) := by
      rw [hext_eq, PalGroup.elem_eq, PalGroup.elem_eq, hstart_eq, Nat.add_mul]
      dsimp only; omega
    refine ⟨heq_elem, ?_⟩
    rw [heq_elem, hext_eq, PalGroup.elem_eq]
    exact hrep_suffix (p + j) (by omega)

/-! ## Observation 1 (`obs:extended_maximal_pals_block`, `main.tex:349-355`) -/

/-- Exact radius and length in `T' = editedString T q` for `s ∈ MaxPalEnd T q.left`:
the maximal palindrome in `T'` about center `2 * q.left - s` has radius
`s / 2 + outLCE T' (q.left - s) q.left` and length
`extLen (T.take q.left) (q.block ++ T.drop q.right) s`. -/
theorem radius_editedString_of_maxPalEnd {α : Type*} [DecidableEq α]
    {T : List α} {q : BlockEdit α} (hq : q.Valid T) {s : ℕ}
    (hs : IsMaxPalEnd T q.left s) :
    let T' := editedString T q
    radius T' (2 * q.left - s) = s / 2 + outLCE T' (q.left - s) q.left ∧
    2 * radius T' (2 * q.left - s) + (2 * q.left - s) % 2 =
      extLen (T.take q.left) (q.block ++ T.drop q.right) s := by
  have hqv := blockEdit_valid_iff.mp hq
  set a := q.left
  set T' := editedString T q
  have hT'_eq : T' = T.take a ++ (q.block ++ T.drop q.right) := by
    change editedString T q = _
    rw [editedString_eq, List.append_assoc]
  have ha_le_T : a ≤ T.length := hqv.1.trans hqv.2
  have hlen_take : (T.take a).length = a := List.length_take_of_le ha_le_T
  have hT'_len : a ≤ T'.length := by rw [hT'_eq, List.length_append, hlen_take]; omega
  have hT'_take : T'.take a = T.take a := by
    rw [hT'_eq, List.take_left' hlen_take]
  have hT'_take_as : T'.take (a - s) = T.take (a - s) := by
    have hmin : min (a - s) a = a - s := Nat.min_eq_left (Nat.sub_le a s)
    calc T'.take (a - s) = (T'.take a).take (a - s) := by rw [List.take_take, hmin]
      _ = (T.take a).take (a - s) := by rw [hT'_take]
      _ = T.take (a - s) := by rw [List.take_take, hmin]
  have hT'_drop_a : T'.drop a = q.block ++ T.drop q.right := by
    rw [hT'_eq, List.drop_left' hlen_take]
  have hout_eq : outLCE T' (a - s) a = extLcp (T.take a) (q.block ++ T.drop q.right) s := by
    rw [outLCE_eq, extLcp_eq, hlen_take, hT'_take_as, hT'_drop_a,
      List.take_take, Nat.min_eq_left (Nat.sub_le a s)]
  set e := outLCE T' (a - s) a
  have he_lcp : e = List.lcpLen (T'.take (a - s)).reverse (T'.drop a) := outLCE_eq T' (a - s) a
  have hs1 : 1 ≤ s := hs.1
  have hsa : s ≤ a := hs.2.1
  have hc_le : 2 * a - s ≤ 2 * T'.length := by omega
  have he_left : e ≤ a - s := by
    have := outLCE_le_left T' (a - s) a
    omega
  have he_right : e ≤ T'.length - a := outLCE_le_right T' (a - s) a
  have hpal_base : (T'.extract (a - s) a).Palindrome := by
    have heq_ext : T'.extract (a - s) a = T.extract (a - s) a := by
      simp only [List.extract_eq_take_drop]
      rw [← List.drop_take, hT'_take, List.drop_take]
    rw [heq_ext]
    exact hs.2.2.2.1
  have hlcp_take : ((T'.take (a - s)).reverse).take e = (T'.drop a).take e :=
    (List.le_lcpLen_iff.mp (le_of_eq he_lcp)).2.2
  have hrad_ge : s / 2 + e ≤ radius T' (2 * a - s) := by
    rw [← isPalRadius_iff_le_radius hc_le]
    refine ⟨by omega, by omega, ?_⟩
    have hL : (2 * a - s) / 2 - (s / 2 + e) = a - s - e := by omega
    have hR : (2 * a - s + 1) / 2 + (s / 2 + e) = a + e := by omega
    rw [hL, hR, List.palindrome_extract_iff (by omega)]
    intro k hk1 hk2
    by_cases hmid : a - s ≤ k ∧ k < a
    · have hbase := (List.palindrome_extract_iff (by omega)).mp hpal_base k hmid.1 hmid.2
      rw [show a - s - e + (a + e) - 1 - k = a - s + a - 1 - k by omega]
      exact hbase
    · by_cases hleft : k < a - s
      · set t := a - s - 1 - k
        have ht : t < e := by omega
        have hcomp := congrArg (fun l => l[t]?) hlcp_take
        rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht,
          List.getElem?_reverse (by rw [List.length_take]; omega),
          List.length_take_of_le (by omega),
          List.getElem?_take_of_lt (by omega), List.getElem?_drop] at hcomp
        rw [show a - s - e + (a + e) - 1 - k = a + t by omega]
        rw [show a - s - 1 - t = k by omega] at hcomp
        exact hcomp
      · set t := k - a
        have ht : t < e := by omega
        have hcomp := congrArg (fun l => l[t]?) hlcp_take
        rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht,
          List.getElem?_reverse (by rw [List.length_take]; omega),
          List.length_take_of_le (by omega),
          List.getElem?_take_of_lt (by omega), List.getElem?_drop] at hcomp
        rw [show a - s - e + (a + e) - 1 - k = a - s - 1 - t by omega,
          show k = a + t by omega]
        exact hcomp.symm
  have hrad_le : radius T' (2 * a - s) ≤ s / 2 + e := by
    by_contra hgt
    have hsucc : IsPalRadius T' (2 * a - s) (s / 2 + e + 1) :=
      isPalRadius_succ_of_lt_radius (by omega)
    have hprev : IsPalRadius T' (2 * a - s) (s / 2 + e) :=
      (isPalRadius_iff_le_radius hc_le).mpr hrad_ge
    have hl : s / 2 + e < (2 * a - s) / 2 := by have := hsucc.1; omega
    have hr : (2 * a - s + 1) / 2 + (s / 2 + e) < T'.length := by have := hsucc.2.1; omega
    have hmatch := (isPalRadius_succ_iff hprev hl hr).mp hsucc
    rw [show (2 * a - s) / 2 - (s / 2 + e) - 1 = a - s - 1 - e by omega,
      show (2 * a - s + 1) / 2 + (s / 2 + e) = a + e by omega] at hmatch
    have hge1 : e + 1 ≤ outLCE T' (a - s) a := by
      rw [outLCE_eq, List.le_lcpLen_iff]
      refine ⟨by rw [List.length_reverse, List.length_take]; omega,
        by rw [List.length_drop]; omega, ?_⟩
      apply List.ext_getElem?
      intro t
      by_cases ht : t < e
      · have hcomp := congrArg (fun l => l[t]?) hlcp_take
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
        rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht] at hcomp
        exact hcomp
      · by_cases hte : t = e
        · subst hte
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
            List.getElem?_reverse (by rw [List.length_take]; omega),
            List.length_take_of_le (by omega), List.getElem?_take_of_lt (by omega),
            List.getElem?_drop]
          exact hmatch
        · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
            List.getElem?_eq_none (by rw [List.length_take]; omega)]
    omega
  have hrad_eq : radius T' (2 * a - s) = s / 2 + e := Nat.le_antisymm hrad_le hrad_ge
  refine ⟨hrad_eq, ?_⟩
  rw [hrad_eq, hout_eq, extLen_eq]
  omega

/-- **Observation 1 (left part)** (`obs:extended_maximal_pals_block`, `main.tex:351-352`):
for any `s ∈ MaxPalEnd T (i_b - 1)`, the corresponding maximal palindrome `T[i_b - s..i_b - 1]`
centered at `2 * q.left - s` gets extended in `T'` iff `outLCE T' (q.left - s) q.left ≥ 1`. -/
theorem extended_maxPalEnd_iff {α : Type*} [DecidableEq α]
    {T : List α} {q : BlockEdit α} (hq : q.Valid T) {s : ℕ}
    (hs : s ∈ maxPalEnd T q.left) :
    radius T (2 * q.left - s) < radius (editedString T q) (2 * q.left - s) ↔
      1 ≤ outLCE (editedString T q) (q.left - s) q.left := by
  have hmax : IsMaxPalEnd T q.left s := mem_maxPalEnd_iff.mp hs
  have hradT : radius T (2 * q.left - s) = s / 2 :=
    ((isMaxPalEnd_iff_radius hmax.1 hmax.2.1 hmax.2.2.1).mp hmax).2
  have hradT' := (radius_editedString_of_maxPalEnd hq hmax).1
  rw [hradT, hradT']
  omega

/-- **Observation 1 (right part, general block length $\ell$)**
(`obs:extended_maximal_pals_block`, `main.tex:353-354`):
for any `s ∈ MaxPalBeg T q.right`, the corresponding maximal palindrome sits at
`[q.left + q.block.length, q.left + q.block.length + s)` in `T'` (centered at
`2 * (q.left + q.block.length) + s`) and gets extended in `T'` iff
`1 ≤ outLCE T' (q.left + q.block.length) (q.left + q.block.length + s)`. -/
theorem extended_maxPalBeg_iff {α : Type*} [DecidableEq α]
    {T : List α} {q : BlockEdit α} (hq : q.Valid T) {s : ℕ}
    (hs : s ∈ maxPalBeg T q.right) :
    radius T (2 * q.right + s) <
        radius (editedString T q) (2 * (q.left + q.block.length) + s) ↔
      1 ≤ outLCE (editedString T q) (q.left + q.block.length)
        (q.left + q.block.length + s) := by
  have hqv := blockEdit_valid_iff.mp hq
  set qR : BlockEdit α := ⟨T.length - q.right, T.length - q.left, q.block.reverse⟩
  have hqR : qR.Valid T.reverse := by
    rw [blockEdit_valid_iff, List.length_reverse]
    dsimp only [qR]; omega
  have hrev_edit : editedString T.reverse qR = (editedString T q).reverse := by
    rw [editedString_eq, editedString_eq]
    dsimp only [qR]
    rw [List.reverse_append, List.reverse_append, List.append_assoc]
    congr 1
    · rw [List.take_reverse]
      congr 2; omega
    · congr 1
      rw [List.drop_reverse]
      congr 2; omega
  have hsR : s ∈ maxPalEnd T.reverse qR.left := by
    rw [← maxPalBeg_eq_maxPalEnd_reverse]
    exact hs
  have hmain := extended_maxPalEnd_iff hqR hsR
  have hrad_rev : ∀ (w : List α) (c : ℕ), c ≤ 2 * w.length →
      radius w.reverse (2 * w.length - c) = radius w c := by
    intro w c hc
    have hiff : ∀ k, IsPalRadius w.reverse (2 * w.length - c) k ↔ IsPalRadius w c k := by
      intro k
      unfold IsPalRadius
      rw [List.length_reverse]
      have h1 : (2 * w.length - c) / 2 = w.length - (c + 1) / 2 := by omega
      have h2 : (2 * w.length - c + 1) / 2 = w.length - c / 2 := by omega
      rw [h1, h2]
      constructor
      · rintro ⟨hk1, hk2, hpal⟩
        refine ⟨by omega, by omega, ?_⟩
        have hlen_sub : w.length - (c + 1) / 2 - k = w.length - ((c + 1) / 2 + k) := by omega
        have hlen_add : w.length - c / 2 + k = w.length - (c / 2 - k) := by omega
        rw [hlen_sub, hlen_add] at hpal
        rw [List.palindrome_extract_iff (by rw [List.length_reverse]; omega)] at hpal
        rw [List.palindrome_extract_iff (by omega)]
        intro idx hi1 hi2
        have hsym := hpal (w.length - 1 - idx) (by omega) (by omega)
        rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)] at hsym
        rw [show w.length - 1 - (w.length - 1 - idx) = idx by omega,
          show w.length - 1 - (w.length - ((c + 1) / 2 + k) + (w.length - (c / 2 - k)) - 1 -
            (w.length - 1 - idx)) = c / 2 - k + ((c + 1) / 2 + k) - 1 - idx by omega] at hsym
        exact hsym
      · rintro ⟨hk1, hk2, hpal⟩
        refine ⟨by omega, by omega, ?_⟩
        have hlen_sub : w.length - (c + 1) / 2 - k = w.length - ((c + 1) / 2 + k) := by omega
        have hlen_add : w.length - c / 2 + k = w.length - (c / 2 - k) := by omega
        rw [hlen_sub, hlen_add, List.palindrome_extract_iff (by rw [List.length_reverse]; omega)]
        rw [List.palindrome_extract_iff (by omega)] at hpal
        intro idx hi1 hi2
        rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)]
        have hsym := hpal (w.length - 1 - idx) (by omega) (by omega)
        rw [show w.length - 1 - (w.length - ((c + 1) / 2 + k) +
            (w.length - (c / 2 - k)) - 1 - idx) =
          c / 2 - k + ((c + 1) / 2 + k) - 1 - (w.length - 1 - idx) by omega]
        exact hsym
    have hle1 : radius w.reverse (2 * w.length - c) ≤ radius w c := by
      rw [← isPalRadius_iff_le_radius hc, ← hiff]
      exact (isPalRadius_iff_le_radius (by rw [List.length_reverse]; omega)).mpr le_rfl
    have hle2 : radius w c ≤ radius w.reverse (2 * w.length - c) := by
      rw [← isPalRadius_iff_le_radius (by rw [List.length_reverse]; omega), hiff]
      exact (isPalRadius_iff_le_radius hc).mpr le_rfl
    exact Nat.le_antisymm hle1 hle2
  have hs_beg : IsMaxPalBeg T q.right s := mem_maxPalBeg_iff.mp hs
  have hT'_len : (editedString T q).length = q.left + q.block.length + (T.length - q.right) :=
    editedString_length hq
  have hcenter1 : 2 * qR.left - s = 2 * T.length - (2 * q.right + s) := by
    dsimp only [qR]; have := hs_beg.2.1; omega
  have hcenter2 : 2 * qR.left - s =
      2 * (editedString T q).length - (2 * (q.left + q.block.length) + s) := by
    dsimp only [qR]; have := hs_beg.2.1; omega
  have hout_rev : outLCE (editedString T q).reverse (qR.left - s) qR.left =
      outLCE (editedString T q) (q.left + q.block.length) (q.left + q.block.length + s) := by
    rw [outLCE_eq, outLCE_eq, List.lcpLen_comm]
    congr 1
    · rw [List.drop_reverse]
      congr 2; dsimp only [qR]; have := hs_beg.2.1; omega
    · rw [List.take_reverse, List.reverse_reverse]
      congr 1; dsimp only [qR]; have := hs_beg.2.1; omega
  have hrad1 : radius T.reverse (2 * qR.left - s) = radius T (2 * q.right + s) := by
    rw [hcenter1]
    exact hrad_rev T (2 * q.right + s) (by have := hs_beg.2.1; omega)
  have hrad2 : radius (editedString T q).reverse (2 * qR.left - s) =
      radius (editedString T q) (2 * (q.left + q.block.length) + s) := by
    rw [hcenter2]
    exact hrad_rev (editedString T q) (2 * (q.left + q.block.length) + s)
      (by have := hs_beg.2.1; omega)
  rw [hrev_edit, hout_rev, hrad1, hrad2] at hmain
  exact hmain

/-- Specialization of `extended_maxPalBeg_iff` when the replacement block has the same length as
the replaced substring (`q.block.length = q.right - q.left`), matching the literal indices in
Observation 1 (`main.tex:353-354`). -/
theorem extended_maxPalBeg_iff_sameLen {α : Type*} [DecidableEq α]
    {T : List α} {q : BlockEdit α} (hq : q.Valid T) (hlen : q.block.length = q.right - q.left)
    {s : ℕ} (hs : s ∈ maxPalBeg T q.right) :
    radius T (2 * q.right + s) < radius (editedString T q) (2 * q.right + s) ↔
      1 ≤ outLCE (editedString T q) q.right (q.right + s) := by
  have heq : q.left + q.block.length = q.right := by
    have := (blockEdit_valid_iff.mp hq).1; omega
  simpa only [heq] using extended_maxPalBeg_iff hq hs

/-- Counterexample for `## Formalization Notes` (Observation 1 right-hand indices when
$\ell \ne \ell'$, `main.tex:353-354`): on $T = \mathtt{abcb}$ ($n = 4$), deleting $T[1..1]$
($a = 0, b = 1, X = []$, so $\ell = 0 \ne 1 = \ell'$ and $T' = \mathtt{bcb}$), the maximal
palindrome $s = 1 \in \MaxPalB_T(2)$ (`T[2..2] = b`) does NOT extend in $T'$ (it sits at index 0
of $T'$), yet the unshifted index expression `outLCE T' q.right (q.right + s) = 1 ≥ 1`. -/
theorem obs1_right_literal_counterexample :
    ∃ (T : List Char) (q : BlockEdit Char) (s : ℕ),
      q.Valid T ∧ s ∈ maxPalBeg T q.right ∧
      ¬ (radius T (2 * q.right + s) <
          radius (editedString T q) (2 * (q.left + q.block.length) + s)) ∧
      1 ≤ outLCE (editedString T q) q.right (q.right + s) := by
  refine ⟨['a', 'b', 'c', 'b'], ⟨0, 1, []⟩, 1, ?_, ?_, ?_, ?_⟩
  · rw [blockEdit_valid_iff]; decide
  · rw [mem_maxPalBeg_iff]; decide
  · have hiff := extended_maxPalBeg_iff (T := ['a', 'b', 'c', 'b']) (q := ⟨0, 1, []⟩)
      (by rw [blockEdit_valid_iff]; decide) (s := 1) (by rw [mem_maxPalBeg_iff]; decide)
    rw [hiff, outLCE_eq, editedString_eq]
    simp
  · rw [outLCE_eq, editedString_eq]
    simp

end Papers.arxiv_1901_10722

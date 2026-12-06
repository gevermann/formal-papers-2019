module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitsuru Funakoshi, Yuto Nakashima, Shunsuke
   Inenaga, Hideo Bannai, Masayuki Takeda, "Faster queries for longest substring palindrome after
   block edit", arXiv:1901.10722v1, https://arxiv.org/abs/1901.10722v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Palindrome.Basic
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import Mathlib.Data.List.Palindrome
import CslibFrontier.Foundations.Data.List.Palindrome
import Mathlib.Data.List.Range

/-!
# Core Definitions for Longest Substring Palindrome After Block Edit ($\ell$-ELSPal)

This module defines the mathematical objects of Section 2 and Section 3 of
Funakoshi, Nakashima, Inenaga, Bannai, and Takeda,
*Faster queries for longest substring palindrome after block edit*
(`arXiv:1901.10722v1`, `main.tex`).

## Indexing convention

The source paper indexes a string $T$ of length $n$ from $1$ to $n$ and specifies a block edit by
replacing $T[i_b..i_e]$ with $X$ of length $\ell$ to form $T' = T[1..i_b-1] X T[i_e+1..n]$.
In Lean (`List α`), we represent the replaced interval as the `0`-indexed half-open interval
`[a, b)` with `0 ≤ a ≤ b ≤ T.length`, corresponding 1-to-1 to $i_b = a + 1$ and $i_e = b$:
- $T[1..i_b - 1]$ is `T.take a` (length `a`),
- $T[i_b..i_e]$ is `T.extract a b` (length `b - a = ℓ'`),
- $T[i_e + 1..n]$ is `T.drop b` (length `T.length - b`),
- $T'$ is `T.take a ++ X ++ T.drop b`.

Under this half-open convention:
- a non-empty substring of length `s` ending at `1`-based position `i` (`1 ≤ s ≤ i ≤ T.length`)
  is `T.extract (i - s) i`, so `MaxPalEnd T i` uses the exact same position parameter `i`;
- a non-empty substring of length `s` beginning at `0`-based index `b` (`b + s ≤ T.length`)
  is `T.extract b (b + s)`, corresponding to `1`-based starting position `b + 1`.

## Main definitions

- `BlockEdit`, `editedString`, `elspalLen`: Definition 1 (`main.tex:228-234`), the $\ell$-ELSPal
  problem, connected directly to `Cslib.Algorithms.Lean.Palindrome.longestPalindrome`.
- `IsBorder`: proper prefix and proper suffix (`main.tex:175-176`).
- `rightLCE`, `leftLCE`, `outLCE`: rightward, leftward, and outward LCE queries
  (`main.tex:192-205`) on top of `List.lcpLen`.
- `IsMaxPalEnd`, `maxPalEnd`, `IsMaxPalBeg`, `maxPalBeg`: maximal palindromes ending/beginning at
  a position (`main.tex:266-294`).
- `PalGroup`, `palGroups`: arithmetic-progression groups $\langle s, d, t \rangle$
  (`main.tex:268-292`).
- `extLcp`, `extLen`, `groupAlpha`, `groupBeta`, `IsType1`, `IsType2`, `maxType2Idx`,
  `extendedGroup`, `groupW`: extension lengths, group types, largest type-2 group $G_k$,
  extended group $G'_k$, and prefix strings $W_r$ (`main.tex:440-664`).
- `TimeM`-charged array primitives and `nestedArraySpace` for verified time and space bounds.
-/

public section

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Palindrome

/-! ## Block edits and the $\ell$-ELSPal problem (Definition 1, `main.tex:228-234`) -/

/-- A block-wise edit query specifying a half-open interval `[a, b)` in a string `T`
(corresponding to 1-based `[i_b, i_e] = [a + 1, b]`, with `a = b` for pure insertion and
`block = []` for pure deletion) and the replacement string `block` of length `ℓ = block.length`. -/
@[ext]
structure BlockEdit (α : Type*) where
  /-- Zero-based left endpoint of the replaced interval (`i_b - 1`). -/
  left : ℕ
  /-- Zero-based right endpoint (exclusive) of the replaced interval (`i_e`). -/
  right : ℕ
  /-- Replacement string `X` of length `ℓ`. -/
  block : List α
  deriving DecidableEq, Repr

/-- Validity of a block edit query for a string `T`: `[q.left, q.right) ⊆ [0, T.length)`. -/
def BlockEdit.Valid {α : Type*} (T : List α) (q : BlockEdit α) : Prop :=
  q.left ≤ q.right ∧ q.right ≤ T.length

/-- The edited string `T' = T[1..i_b-1] X T[i_e+1..n]` (`main.tex:232`). -/
def editedString {α : Type*} (T : List α) (q : BlockEdit α) : List α :=
  T.take q.left ++ q.block ++ T.drop q.right

/-- The exact $\ell$-ELSPal query output: the length of a longest substring palindrome in the
edited string `editedString T q` (Definition 1, `main.tex:228-234`). -/
def elspalLen {α : Type*} [DecidableEq α] (T : List α) (q : BlockEdit α) : ℕ :=
  (longestPalindrome (editedString T q)).length

theorem editedString_length {α : Type*} {T : List α} {q : BlockEdit α} (hq : q.Valid T) :
    (editedString T q).length = q.left + q.block.length + (T.length - q.right) := by
  have h1 : q.left ≤ T.length := hq.1.trans hq.2
  simp only [editedString, List.length_append, List.length_take_of_le h1, List.length_drop]

theorem elspalLen_spec {α : Type*} [DecidableEq α] (T : List α) (q : BlockEdit α) :
    (∃ P : List α, P <:+: editedString T q ∧ P.Palindrome ∧ P.length = elspalLen T q) ∧
    (∀ P : List α, P <:+: editedString T q → P.Palindrome → P.length ≤ elspalLen T q) :=
  ⟨⟨longestPalindrome (editedString T q), longestPalindrome_isInfix _,
    palindrome_longestPalindrome _, rfl⟩,
   fun _ hinf hpal => length_le_longestPalindrome hinf hpal⟩

theorem length_longestPalindrome_eq_iff {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) :
    (longestPalindrome w).length = k ↔
      (∃ P : List α, P <:+: w ∧ P.Palindrome ∧ P.length = k) ∧
      (∀ P : List α, P <:+: w → P.Palindrome → P.length ≤ k) := by
  constructor
  · rintro rfl
    exact ⟨⟨longestPalindrome w, longestPalindrome_isInfix w,
      palindrome_longestPalindrome w, rfl⟩,
      fun _ hinf hpal => length_le_longestPalindrome hinf hpal⟩
  · rintro ⟨⟨P, hinf, hpal, rfl⟩, hmax⟩
    exact Nat.le_antisymm (hmax _ (longestPalindrome_isInfix w) (palindrome_longestPalindrome w))
      (length_le_longestPalindrome hinf hpal)

/-! ## Borders and LCE queries (`main.tex:175-205`) -/

/-- `B` is a border of `P` if `B` is both a proper prefix and a proper suffix of `P`
(`main.tex:175-176`). -/
def IsBorder {α : Type*} (B P : List α) : Prop :=
  B.length < P.length ∧ B <+: P ∧ B <:+ P

/-- Rightward longest common extension: `lcp(T[i..n), T[j..n))` (`main.tex:192-195`). -/
def rightLCE {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) : ℕ :=
  List.lcpLen (T.drop i) (T.drop j)

/-- Leftward longest common extension: `lcp(rev(T[0..i)), rev(T[0..j)))` (`main.tex:196-197`). -/
def leftLCE {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) : ℕ :=
  List.lcpLen (T.take i).reverse (T.take j).reverse

/-- Outward longest common extension: `lcp(rev(T[0..i)), T[j..n))` (`main.tex:201-205`). -/
def outLCE {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) : ℕ :=
  List.lcpLen (T.take i).reverse (T.drop j)

theorem rightLCE_comm {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) :
    rightLCE T i j = rightLCE T j i :=
  List.lcpLen_comm _ _

theorem leftLCE_comm {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) :
    leftLCE T i j = leftLCE T j i :=
  List.lcpLen_comm _ _

theorem rightLCE_le_left {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) :
    rightLCE T i j ≤ T.length - i := by
  simpa only [rightLCE, List.length_drop] using List.lcpLen_le_length_left (T.drop i) (T.drop j)

theorem leftLCE_le_left {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) :
    leftLCE T i j ≤ min i T.length := by
  simpa only [leftLCE, List.length_reverse, List.length_take] using
    List.lcpLen_le_length_left (T.take i).reverse (T.take j).reverse

theorem outLCE_le_left {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) :
    outLCE T i j ≤ min i T.length := by
  simpa only [outLCE, List.length_reverse, List.length_take] using
    List.lcpLen_le_length_left (T.take i).reverse (T.drop j)

theorem outLCE_le_right {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) :
    outLCE T i j ≤ T.length - j := by
  simpa only [outLCE, List.length_drop] using
    List.lcpLen_le_length_right (T.take i).reverse (T.drop j)

/-! ## Maximal palindromes ending or beginning at a position (`main.tex:180-190, 266-294`) -/

/-- `s` is the length of a non-empty maximal palindrome in `T` ending at 1-based position `i`
(half-open right endpoint `i`, i.e., substring `T.extract (i - s) i`). -/
@[expose] def IsMaxPalEnd {α : Type*} (T : List α) (i s : ℕ) : Prop :=
  1 ≤ s ∧ s ≤ i ∧ i ≤ T.length ∧
    (T.extract (i - s) i).Palindrome ∧
    (s = i ∨ i = T.length ∨ T[i - s - 1]? ≠ T[i]?)

/-- `s` is the length of a non-empty maximal palindrome in `T` beginning at 0-based index `b`
(1-based starting position `b + 1`, i.e., substring `T.extract b (b + s)`). -/
@[expose] def IsMaxPalBeg {α : Type*} (T : List α) (b s : ℕ) : Prop :=
  1 ≤ s ∧ b + s ≤ T.length ∧
    (T.extract b (b + s)).Palindrome ∧
    (b = 0 ∨ b + s = T.length ∨ T[b - 1]? ≠ T[b + s]?)

instance instDecidableIsMaxPalEnd {α : Type*} [DecidableEq α] (T : List α) (i s : ℕ) :
    Decidable (IsMaxPalEnd T i s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

instance instDecidableIsMaxPalBeg {α : Type*} [DecidableEq α] (T : List α) (b s : ℕ) :
    Decidable (IsMaxPalBeg T b s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The strictly increasing list $\mathbf{S}_i$ of lengths of all non-empty maximal palindromes
in `T` ending at position `i` (`\MaxPalE_T(i)`, `main.tex:266-270`). -/
def maxPalEnd {α : Type*} [DecidableEq α] (T : List α) (i : ℕ) : List ℕ :=
  (List.range' 1 i).filter (fun s => decide (IsMaxPalEnd T i s))

/-- The strictly increasing list of lengths of all non-empty maximal palindromes in `T`
beginning at 0-based index `b` (`\MaxPalB_T(b + 1)`, `main.tex:293-294`). -/
def maxPalBeg {α : Type*} [DecidableEq α] (T : List α) (b : ℕ) : List ℕ :=
  (List.range' 1 (T.length - b)).filter (fun s => decide (IsMaxPalBeg T b s))

theorem mem_maxPalEnd_iff {α : Type*} [DecidableEq α] {T : List α} {i s : ℕ} :
    s ∈ maxPalEnd T i ↔ IsMaxPalEnd T i s := by
  simp only [maxPalEnd, List.mem_filter, List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    refine ⟨⟨s - 1, by have := h.1; have := h.2.1; omega, by have := h.1; omega⟩, h⟩

theorem mem_maxPalBeg_iff {α : Type*} [DecidableEq α] {T : List α} {b s : ℕ} :
    s ∈ maxPalBeg T b ↔ IsMaxPalBeg T b s := by
  simp only [maxPalBeg, List.mem_filter, List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    refine ⟨⟨s - 1, by have := h.1; have := h.2.1; omega, by have := h.1; omega⟩, h⟩

theorem pairwise_lt_maxPalEnd {α : Type*} [DecidableEq α] (T : List α) (i : ℕ) :
    (maxPalEnd T i).Pairwise (· < ·) := by
  unfold maxPalEnd
  exact (List.pairwise_lt_range' (s := 1) (n := i)).filter _

theorem pairwise_lt_maxPalBeg {α : Type*} [DecidableEq α] (T : List α) (b : ℕ) :
    (maxPalBeg T b).Pairwise (· < ·) := by
  unfold maxPalBeg
  exact (List.pairwise_lt_range' (s := 1) (n := T.length - b)).filter _

/-- Characterization of `IsMaxPalEnd` in terms of `Cslib.Algorithms.Lean.Palindrome.radius`:
a non-empty substring `T.extract (i - s) i` is a maximal palindrome iff `radius T (2 * i - s)`
equals `s / 2` and `T.extract (i - s) i` is a palindrome. -/
theorem isMaxPalEnd_iff_radius {α : Type*} [DecidableEq α] {T : List α} {i s : ℕ}
    (hs1 : 1 ≤ s) (hsi : s ≤ i) (hi : i ≤ T.length) :
    IsMaxPalEnd T i s ↔
      (T.extract (i - s) i).Palindrome ∧ radius T (2 * i - s) = s / 2 := by
  have hlen : 2 * i - s ≤ 2 * T.length := by omega
  have hhalf : (2 * i - s) / 2 - s / 2 = i - s := by omega
  have hhalf2 : (2 * i - s + 1) / 2 + s / 2 = i := by omega
  have hpal_iff : (T.extract (i - s) i).Palindrome ↔ s / 2 ≤ radius T (2 * i - s) := by
    have h := palindrome_extract_iff_le_radius (w := T) (a := i - s) (b := i) (by omega) hi
    rw [show i - s + i = 2 * i - s by omega] at h
    rw [h]
    omega
  constructor
  · rintro ⟨_, _, _, hpal, hmax⟩
    refine ⟨hpal, ?_⟩
    have hge : s / 2 ≤ radius T (2 * i - s) := hpal_iff.mp hpal
    by_contra hne
    have hlt : s / 2 < radius T (2 * i - s) := by omega
    have hsucc : IsPalRadius T (2 * i - s) (s / 2 + 1) := isPalRadius_succ_of_lt_radius hlt
    have hl : s / 2 < (2 * i - s) / 2 := by have := hsucc.1; omega
    have hr : (2 * i - s + 1) / 2 + s / 2 < T.length := by have := hsucc.2.1; omega
    have hprev : IsPalRadius T (2 * i - s) (s / 2) := (isPalRadius_iff_le_radius hlen).mpr hge
    have heq := (isPalRadius_succ_iff hprev hl hr).mp hsucc
    rw [show (2 * i - s) / 2 - s / 2 - 1 = i - s - 1 by omega, hhalf2] at heq
    rcases hmax with rfl | rfl | hne_char
    · omega
    · omega
    · exact hne_char heq
  · rintro ⟨hpal, hrad⟩
    refine ⟨hs1, hsi, hi, hpal, ?_⟩
    by_cases h1 : s = i
    · exact Or.inl h1
    by_cases h2 : i = T.length
    · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ?_)
    intro heq
    have hprev : IsPalRadius T (2 * i - s) (s / 2) :=
      (isPalRadius_iff_le_radius hlen).mpr (by omega)
    have hsucc : IsPalRadius T (2 * i - s) (s / 2 + 1) := by
      refine (isPalRadius_succ_iff hprev (by omega) (by omega)).mpr ?_
      rw [show (2 * i - s) / 2 - s / 2 - 1 = i - s - 1 by omega, hhalf2]
      exact heq
    have hle := (isPalRadius_iff_le_radius hlen).mp hsucc
    omega

/-- Reversal symmetry between `IsMaxPalBeg` and `IsMaxPalEnd`: maximal palindromes beginning at
`b` in `T` correspond 1-to-1 to maximal palindromes ending at `T.length - b` in `T.reverse`. -/
theorem isMaxPalBeg_iff_isMaxPalEnd_reverse {α : Type*} {T : List α} {b s : ℕ} :
    IsMaxPalBeg T b s ↔ IsMaxPalEnd T.reverse (T.length - b) s := by
  have extract_rev : ∀ (hb : b + s ≤ T.length),
      T.reverse.extract (T.length - b - s) (T.length - b) = (T.extract b (b + s)).reverse := by
    intro hb
    apply List.ext_getElem?
    intro k
    have hlen1 : (T.extract b (b + s)).length = s := by
      simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
      omega
    by_cases hk : k < s
    · rw [List.getElem?_reverse (by omega), hlen1]
      simp only [List.extract_eq_take_drop]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        List.getElem?_reverse (by omega), List.getElem?_take_of_lt (by omega),
        List.getElem?_drop]
      congr 1
      omega
    · rw [List.getElem?_eq_none (by
        simp only [List.extract_eq_take_drop, List.length_take, List.length_drop,
          List.length_reverse]
        omega)]
      rw [List.getElem?_eq_none (by rw [List.length_reverse, hlen1]; omega)]
  constructor
  · rintro ⟨hs1, hbs, hpal, hmax⟩
    refine ⟨hs1, by omega, by rw [List.length_reverse]; omega, ?_, ?_⟩
    · rw [extract_rev hbs, List.Palindrome.reverse_eq hpal]
      exact hpal
    · rcases hmax with rfl | hlen | hne
      · right; left; rw [List.length_reverse]; omega
      · left; omega
      · by_cases hb0 : b = 0
        · right; left; rw [List.length_reverse]; omega
        · by_cases hbs_eq : b + s = T.length
          · left; omega
          · right; right
            rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)]
            rw [show T.length - 1 - (T.length - b - s - 1) = b + s by omega,
              show T.length - 1 - (T.length - b) = b - 1 by omega]
            exact Ne.symm hne
  · rintro ⟨hs1, hsi, hi, hpal, hmax⟩
    rw [List.length_reverse] at hi
    have hbs : b + s ≤ T.length := by omega
    refine ⟨hs1, hbs, ?_, ?_⟩
    · rw [extract_rev hbs] at hpal
      have hrev := List.Palindrome.reverse_eq hpal
      rw [List.reverse_reverse] at hrev
      exact List.Palindrome.of_reverse_eq hrev.symm
    · rcases hmax with h1 | h2 | hne
      · right; left; omega
      · left; rw [List.length_reverse] at h2; omega
      · by_cases hb0 : b = 0
        · exact Or.inl hb0
        · by_cases hbs_eq : b + s = T.length
          · exact Or.inr (Or.inl hbs_eq)
          · right; right
            rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)] at hne
            rw [show T.length - 1 - (T.length - b - s - 1) = b + s by omega,
              show T.length - 1 - (T.length - b) = b - 1 by omega] at hne
            exact Ne.symm hne

/-- Reversal symmetry on the sorted lists `maxPalBeg` and `maxPalEnd`. -/
theorem maxPalBeg_eq_maxPalEnd_reverse {α : Type*} [DecidableEq α] (T : List α) (b : ℕ) :
    maxPalBeg T b = maxPalEnd T.reverse (T.length - b) := by
  unfold maxPalBeg maxPalEnd
  congr 1
  funext s
  exact decide_eq_decide.mpr isMaxPalBeg_iff_isMaxPalEnd_reverse

/-! ## Arithmetic-progression groups $\langle s, d, t \rangle$ (`main.tex:268-292`) -/

/-- The progression difference $d_j$ for the sorted sequence `S` of maximal palindrome lengths:
`d_0 = 0` and `d_j = S[j] - S[j - 1]` for `1 ≤ j < S.length` (`main.tex:271-273`). -/
def seqDiff (S : List ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else S.getD j 0 - S.getD (j - 1) 0

/-- An arithmetic-progression group $\langle s, d, t \rangle$ representing
`s, s + d, ..., s + (t - 1) * d` (`main.tex:284-285`). -/
@[ext]
structure PalGroup where
  /-- Shortest palindrome length `s` in the group (`s(1)` in 1-based notation). -/
  start : ℕ
  /-- Common difference `d` (`0` for the singleton first group $G_1$, positive otherwise). -/
  diff : ℕ
  /-- Number `t ≥ 1` of elements in the group. -/
  count : ℕ
  deriving DecidableEq, Repr

/-- The `j`-th element (`0 ≤ j < G.count`) of group `G`, equal to `G.start + j * G.diff`. -/
def PalGroup.elem (G : PalGroup) (j : ℕ) : ℕ :=
  G.start + j * G.diff

/-- The longest element `G.start + (G.count - 1) * G.diff` in group `G` (`|L_r|`). -/
def PalGroup.last (G : PalGroup) : ℕ :=
  G.start + (G.count - 1) * G.diff

/-- The list of palindrome lengths represented by group `G`. -/
def PalGroup.elems (G : PalGroup) : List ℕ :=
  (List.range G.count).map G.elem

theorem PalGroup.elem_zero (G : PalGroup) : G.elem 0 = G.start := by
  change G.start + 0 * G.diff = G.start
  simp only [Nat.zero_mul, Nat.add_zero]

theorem PalGroup.length_elems (G : PalGroup) : G.elems.length = G.count := by
  change ((List.range G.count).map G.elem).length = G.count
  simp only [List.length_map, List.length_range]

theorem PalGroup.mem_elems_iff (G : PalGroup) (x : ℕ) :
    x ∈ G.elems ↔ ∃ j < G.count, G.elem j = x := by
  change x ∈ (List.range G.count).map G.elem ↔ ∃ j < G.count, G.elem j = x
  simp only [List.mem_map, List.mem_range]

theorem PalGroup.start_mem_elems {G : PalGroup} (hc : 1 ≤ G.count) : G.start ∈ G.elems :=
  (G.mem_elems_iff G.start).mpr ⟨0, by omega, G.elem_zero⟩

theorem PalGroup.last_mem_elems {G : PalGroup} (hc : 1 ≤ G.count) : G.last ∈ G.elems :=
  (G.mem_elems_iff G.last).mpr ⟨G.count - 1, by omega, rfl⟩

/-- Auxiliary recursion partitioning the tail `xs` of a strictly increasing list (with predecessor
`prev` and current open group `cur`) into consecutive equal-difference `PalGroup`s. -/
def palGroupsAux (prev : ℕ) (cur : PalGroup) : List ℕ → List PalGroup
  | [] => [cur]
  | x :: xs =>
    let d := x - prev
    if d = cur.diff then
      palGroupsAux x ⟨cur.start, cur.diff, cur.count + 1⟩ xs
    else
      cur :: palGroupsAux x ⟨x, d, 1⟩ xs

/-- Partition a sorted list `S` of lengths into arithmetic-progression groups matching
`main.tex:271-292`: the first element forms a singleton group with `diff = 0`, and subsequent
elements with equal consecutive difference `s_j - s_{j-1}` are grouped together. -/
def palGroupsOfList : List ℕ → List PalGroup
  | [] => []
  | s0 :: rest => palGroupsAux s0 ⟨s0, 0, 1⟩ rest

/-- The list of arithmetic-progression groups $G_1, \dots, G_m$ partitioning $\MaxPalE_T(i)$
(`main.tex:497-499`). -/
def palGroups {α : Type*} [DecidableEq α] (T : List α) (i : ℕ) : List PalGroup :=
  palGroupsOfList (maxPalEnd T i)

theorem palGroupsOfList_nil : palGroupsOfList [] = [] := by
  simp only [palGroupsOfList]

theorem palGroupsAux_nonempty (prev : ℕ) (cur : PalGroup) (xs : List ℕ) :
    palGroupsAux prev cur xs ≠ [] := by
  induction xs generalizing prev cur with
  | nil => simp [palGroupsAux]
  | cons x xs ih =>
    unfold palGroupsAux
    dsimp only
    split_ifs
    · exact ih _ _
    · simp

theorem palGroupsOfList_ne_nil_iff {S : List ℕ} :
    palGroupsOfList S ≠ [] ↔ S ≠ [] := by
  cases S with
  | nil => simp [palGroupsOfList]
  | cons s0 rest =>
    exact ⟨fun _ => List.cons_ne_nil _ _, fun _ => palGroupsAux_nonempty s0 ⟨s0, 0, 1⟩ rest⟩

/-- Every group produced by `palGroupsAux` has positive `count`, and flattening `elems` recovers
the input list when `cur` matches `prev` and `xs` is strictly increasing above `prev`. -/
theorem palGroupsAux_spec (prev : ℕ) (cur : PalGroup) (xs : List ℕ)
    (hc : 1 ≤ cur.count) (hlast : cur.last = prev)
    (hinc : (prev :: xs).Pairwise (· < ·)) :
    (∀ G ∈ palGroupsAux prev cur xs, 1 ≤ G.count) ∧
    (palGroupsAux prev cur xs).flatMap PalGroup.elems = cur.elems ++ xs := by
  induction xs generalizing prev cur with
  | nil =>
    simp only [palGroupsAux, List.mem_singleton, forall_eq, hc, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, and_self]
  | cons x xs ih =>
    have hpx : prev < x := (List.pairwise_cons.mp hinc).1 x List.mem_cons_self
    have hxs : (x :: xs).Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
    unfold palGroupsAux
    dsimp only
    split_ifs with hd
    · have hstep : cur.start + cur.count * cur.diff = x := by
        have h1 : cur.start + (cur.count - 1) * cur.diff = prev := hlast
        have h2 : cur.count = (cur.count - 1) + 1 := by omega
        rw [h2, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, h1]
        omega
      have hlast' : (PalGroup.mk cur.start cur.diff (cur.count + 1)).last = x := by
        simpa only [PalGroup.last, Nat.add_sub_cancel] using hstep
      have ⟨hcnt, hflat⟩ := ih x ⟨cur.start, cur.diff, cur.count + 1⟩
        (by dsimp only; omega) hlast' hxs
      refine ⟨hcnt, ?_⟩
      rw [hflat]
      have hel : (PalGroup.mk cur.start cur.diff (cur.count + 1)).elems = cur.elems ++ [x] := by
        simp only [PalGroup.elems, List.range_succ, List.map_append, List.map_singleton]
        congr 1
        exact congrArg List.singleton hstep
      rw [hel, List.append_assoc, List.singleton_append]
    · have hlast' : (PalGroup.mk x (x - prev) 1).last = x := by
        simp only [PalGroup.last, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      have ⟨hcnt, hflat⟩ := ih x ⟨x, x - prev, 1⟩ le_rfl hlast' hxs
      refine ⟨?_, ?_⟩
      · intro G hG
        rcases List.mem_cons.mp hG with rfl | hG'
        · exact hc
        · exact hcnt G hG'
      · rw [List.flatMap_cons, hflat]
        simp only [PalGroup.elems, List.range_one, List.map_singleton, PalGroup.elem,
          Nat.zero_mul, Nat.add_zero, List.singleton_append]

theorem palGroupsOfList_count_pos {S : List ℕ} (hinc : S.Pairwise (· < ·)) :
    ∀ G ∈ palGroupsOfList S, 1 ≤ G.count := by
  cases S with
  | nil => simp [palGroupsOfList]
  | cons s0 rest =>
    exact (palGroupsAux_spec s0 ⟨s0, 0, 1⟩ rest le_rfl (by simp [PalGroup.last]) hinc).1

theorem palGroupsOfList_flatMap_elems {S : List ℕ} (hinc : S.Pairwise (· < ·)) :
    (palGroupsOfList S).flatMap PalGroup.elems = S := by
  cases S with
  | nil => rfl
  | cons s0 rest =>
    have h := (palGroupsAux_spec s0 ⟨s0, 0, 1⟩ rest le_rfl (by simp [PalGroup.last]) hinc).2
    simpa only [palGroupsOfList, PalGroup.elems, List.range_one, List.map_singleton,
      PalGroup.elem, Nat.zero_mul, Nat.add_zero, List.singleton_append] using h

/-- Semantic equations exposing definitions for downstream modules without unfolding. -/
theorem editedString_eq {α : Type*} (T : List α) (q : BlockEdit α) :
    editedString T q = T.take q.left ++ q.block ++ T.drop q.right := by
  cases q
  simp only [editedString]

theorem elspalLen_eq {α : Type*} [DecidableEq α] (T : List α) (q : BlockEdit α) :
    elspalLen T q = (longestPalindrome (editedString T q)).length := by
  cases q
  simp only [elspalLen]

theorem blockEdit_valid_iff {α : Type*} {T : List α} {q : BlockEdit α} :
    q.Valid T ↔ q.left ≤ q.right ∧ q.right ≤ T.length := by
  simp only [BlockEdit.Valid]

theorem isBorder_iff {α : Type*} {B P : List α} :
    IsBorder B P ↔ B.length < P.length ∧ B <+: P ∧ B <:+ P := by
  simp only [IsBorder]

theorem rightLCE_eq {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) :
    rightLCE T i j = List.lcpLen (T.drop i) (T.drop j) := by
  simp only [rightLCE]

theorem leftLCE_eq {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) :
    leftLCE T i j = List.lcpLen (T.take i).reverse (T.take j).reverse := by
  simp only [leftLCE]

theorem outLCE_eq {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) :
    outLCE T i j = List.lcpLen (T.take i).reverse (T.drop j) := by
  simp only [outLCE]

theorem seqDiff_zero (S : List ℕ) : seqDiff S 0 = 0 := by
  simp only [seqDiff, ↓reduceIte]

theorem seqDiff_of_pos (S : List ℕ) {j : ℕ} (hj : 0 < j) :
    seqDiff S j = S.getD j 0 - S.getD (j - 1) 0 := by
  simp only [seqDiff, Nat.ne_of_gt hj, ↓reduceIte]

theorem PalGroup.elem_eq (G : PalGroup) (j : ℕ) : G.elem j = G.start + j * G.diff := by
  cases G
  simp only [PalGroup.elem]

theorem PalGroup.last_eq (G : PalGroup) : G.last = G.start + (G.count - 1) * G.diff := by
  cases G
  simp only [PalGroup.last]

theorem PalGroup.elems_eq (G : PalGroup) : G.elems = (List.range G.count).map G.elem := by
  cases G
  simp only [PalGroup.elems]

theorem palGroups_eq {α : Type*} [DecidableEq α] (T : List α) (i : ℕ) :
    palGroups T i = palGroupsOfList (maxPalEnd T i) := by
  simp only [palGroups]

/-- Structural invariant of `palGroupsAux`: adjacent groups have distinct diffs equal to the gap
`G_{r+1}.start - G_r.last`, and every group's `diff` matches the consecutive differences in
`cur.elems ++ xs`. -/
theorem palGroupsAux_adj (prev : ℕ) (cur : PalGroup) (xs : List ℕ)
    (hc : 1 ≤ cur.count) (hlast : cur.last = prev)
    (hinc : (prev :: xs).Pairwise (· < ·)) :
    let gs := palGroupsAux prev cur xs
    (∀ r (hr : r + 1 < gs.length),
      gs[r + 1].diff = gs[r + 1].start - gs[r].last ∧
      gs[r].last < gs[r + 1].start ∧
      gs[r + 1].diff ≠ gs[r].diff) ∧
    (gs.head (palGroupsAux_nonempty prev cur xs)).diff = cur.diff ∧
    (gs.head (palGroupsAux_nonempty prev cur xs)).start = cur.start ∧
    (cur.diff = 0 → (gs.head (palGroupsAux_nonempty prev cur xs)).count = cur.count) := by
  induction xs generalizing prev cur with
  | nil =>
    simp only [palGroupsAux, List.length_singleton, List.head_cons, true_and]
    exact ⟨fun r hr => by omega, fun _ => trivial⟩
  | cons x xs ih =>
    have hpx : prev < x := (List.pairwise_cons.mp hinc).1 x List.mem_cons_self
    have hxs : (x :: xs).Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
    have hstep : cur.start + cur.count * cur.diff = x →
        (PalGroup.mk cur.start cur.diff (cur.count + 1)).last = x := by
      intro h; simpa only [PalGroup.last, Nat.add_sub_cancel] using h
    dsimp only
    unfold palGroupsAux
    dsimp only
    split_ifs with hd
    · have hcur_last : cur.start + cur.count * cur.diff = x := by
        have h1 : cur.start + (cur.count - 1) * cur.diff = prev := hlast
        have h2 : cur.count = (cur.count - 1) + 1 := by omega
        rw [h2, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, h1]
        omega
      have hsub := ih x ⟨cur.start, cur.diff, cur.count + 1⟩
        (by dsimp only; omega) (hstep hcur_last) hxs
      refine ⟨hsub.1, hsub.2.1, hsub.2.2.1, ?_⟩
      intro h0
      omega
    · have hlast' : (PalGroup.mk x (x - prev) 1).last = x := by
        simp only [PalGroup.last, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      have hsub := ih x ⟨x, x - prev, 1⟩ le_rfl hlast' hxs
      refine ⟨?_, rfl, rfl, fun _ => rfl⟩
      intro r hr
      cases r with
      | zero =>
        have hne := palGroupsAux_nonempty x ⟨x, x - prev, 1⟩ xs
        have hget : (cur :: palGroupsAux x ⟨x, x - prev, 1⟩ xs)[1] =
            (palGroupsAux x ⟨x, x - prev, 1⟩ xs).head hne := by
          rw [List.getElem_cons_succ, List.head_eq_getElem_zero]
        simp only [List.getElem_cons_zero]
        rw [hget, hsub.2.1, hsub.2.2.1, hlast]
        exact ⟨rfl, hpx, hd⟩
      | succ r' =>
        exact hsub.1 r' (by simp only [List.length_cons] at hr; omega)

/-- For any non-empty strictly increasing `S`, the first group in `palGroupsOfList S` is a
singleton with `diff = 0`, and every subsequent group `r + 1` has
`diff = start - prev.last > 0` and `diff ≠ prev.diff`. -/
theorem palGroupsOfList_head_and_adj {S : List ℕ} (hS : S ≠ []) (hinc : S.Pairwise (· < ·)) :
    let gs := palGroupsOfList S
    ∃ (hne : gs ≠ []),
      (gs.head hne).diff = 0 ∧
      (gs.head hne).count = 1 ∧
      (gs.head hne).start = S.head hS ∧
      ∀ r (hr : r + 1 < gs.length),
        gs[r + 1].diff = gs[r + 1].start - gs[r].last ∧
        gs[r].last < gs[r + 1].start ∧
        gs[r + 1].diff ≠ gs[r].diff := by
  cases S with
  | nil => exact absurd rfl hS
  | cons s0 rest =>
    have h := palGroupsAux_adj s0 ⟨s0, 0, 1⟩ rest le_rfl (by simp [PalGroup.last]) hinc
    refine ⟨palGroupsAux_nonempty s0 ⟨s0, 0, 1⟩ rest, h.2.1, h.2.2.2 rfl, h.2.2.1, h.1⟩

/-! ## Extensions, group types, $G_k$, $G'_k$, and $W_r$ (`main.tex:445-664`) -/

/-- Outward extension match length of a palindrome of length `s` ending at the end of `Y`
inside `Y ++ Z`: `lcp(rev(Y[0..|Y|-s)), Z)`. -/
def extLcp {α : Type*} [DecidableEq α] (Y Z : List α) (s : ℕ) : ℕ :=
  List.lcpLen (Y.take (Y.length - s)).reverse Z

/-- Total length `Ext(s) = s + 2 * extLcp Y Z s` of the maximal palindrome in `Y ++ Z`
obtained by extending the length-`s` suffix palindrome of `Y` (`main.tex:446-447`). -/
def extLen {α : Type*} [DecidableEq α] (Y Z : List α) (s : ℕ) : ℕ :=
  s + 2 * extLcp Y Z s

/-- The string $W_r$ associated with group index `r` (`main.tex:653-654`):
`W_0 = rev(Y)` and `W_r = rev(Y[0..|Y| - |L_{r-1}|))` for `r ≥ 1`. -/
def groupW {α : Type*} (Y : List α) (gs : List PalGroup) (r : ℕ) : List α :=
  if r = 0 then Y.reverse
  else (Y.take (Y.length - (gs.getD (r - 1) ⟨0, 0, 0⟩).last)).reverse

/-- The extension $\beta_r$ of the longest palindrome $L_r$ in group $G_r$ (`main.tex:456, 508`). -/
def groupBeta {α : Type*} [DecidableEq α] (Y Z : List α) (gs : List PalGroup) (r : ℕ) : ℕ :=
  extLcp Y Z (gs.getD r ⟨0, 0, 0⟩).last

/-- The parameter $\alpha_r$ for group $G_r$ (`main.tex:455, 506-508`):
when `|G_r| ≥ 2`, $\alpha_r = \lcp(\rev(Y[1..|Y|-s_1]), Z)$;
when `|G_r| = 1`, $\alpha_r = \beta_{r-1}$ (for `r ≥ 1`), and $\alpha_0 = \lcp(\rev(Y), Z)$
for `r = 0` (`d_0 = 0`). -/
def groupAlpha {α : Type*} [DecidableEq α] (Y Z : List α) (gs : List PalGroup) (r : ℕ) : ℕ :=
  let G := gs.getD r ⟨0, 0, 0⟩
  if 2 ≤ G.count then extLcp Y Z G.start
  else List.lcpLen (groupW Y gs r) Z

/-- Group `r` is of type-1 if $\alpha_r < d_r$ (`main.tex:514-515`). -/
@[expose] def IsType1 {α : Type*} [DecidableEq α] (Y Z : List α)
    (gs : List PalGroup) (r : ℕ) : Prop :=
  groupAlpha Y Z gs r < (gs.getD r ⟨0, 0, 0⟩).diff

/-- Group `r` is of type-2 if $\alpha_r \ge d_r$ (`main.tex:514-515`). -/
@[expose] def IsType2 {α : Type*} [DecidableEq α] (Y Z : List α)
    (gs : List PalGroup) (r : ℕ) : Prop :=
  (gs.getD r ⟨0, 0, 0⟩).diff ≤ groupAlpha Y Z gs r

instance instDecidableIsType1 {α : Type*} [DecidableEq α] (Y Z : List α)
    (gs : List PalGroup) (r : ℕ) : Decidable (IsType1 Y Z gs r) :=
  inferInstanceAs (Decidable (_ < _))

instance instDecidableIsType2 {α : Type*} [DecidableEq α] (Y Z : List α)
    (gs : List PalGroup) (r : ℕ) : Decidable (IsType2 Y Z gs r) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The index `k` of the type-2 group with the largest common difference `d_k`
(`main.tex:517-519`); defaults to `0` if `gs = []`. -/
def maxType2Idx {α : Type*} [DecidableEq α] (Y Z : List α) (gs : List PalGroup) : ℕ :=
  ((List.range gs.length).filter (fun r => decide (IsType2 Y Z gs r))).getLastD 0

/-- The extended group $G'_k = G_k \cup \{u_k v_k u_k, u_k\}$ represented as a single arithmetic
progression with the same common difference `G.diff` (`main.tex:520-528`).
When `G.diff = 0` (i.e. `k = 0`), `extendedGroup G = G`. -/
def extendedGroup (G : PalGroup) : PalGroup :=
  if G.diff = 0 then G
  else
    let uLen := (G.start - 1) % G.diff + 1
    let p := (G.start - 1) / G.diff
    ⟨uLen, G.diff, G.count + p⟩

theorem extLcp_eq {α : Type*} [DecidableEq α] (Y Z : List α) (s : ℕ) :
    extLcp Y Z s = List.lcpLen (Y.take (Y.length - s)).reverse Z := by
  simp only [extLcp]

theorem extLen_eq {α : Type*} [DecidableEq α] (Y Z : List α) (s : ℕ) :
    extLen Y Z s = s + 2 * extLcp Y Z s := by
  simp only [extLen]

theorem groupW_zero {α : Type*} (Y : List α) (gs : List PalGroup) :
    groupW Y gs 0 = Y.reverse := by
  simp only [groupW, ↓reduceIte]

theorem groupW_of_pos {α : Type*} (Y : List α) (gs : List PalGroup) {r : ℕ} (hr : 0 < r) :
    groupW Y gs r = (Y.take (Y.length - (gs.getD (r - 1) ⟨0, 0, 0⟩).last)).reverse := by
  simp only [groupW, Nat.ne_of_gt hr, ↓reduceIte]

theorem groupBeta_eq {α : Type*} [DecidableEq α] (Y Z : List α) (gs : List PalGroup) (r : ℕ) :
    groupBeta Y Z gs r = extLcp Y Z (gs.getD r ⟨0, 0, 0⟩).last := by
  simp only [groupBeta]

theorem groupAlpha_of_ge_two {α : Type*} [DecidableEq α] (Y Z : List α) (gs : List PalGroup)
    {r : ℕ} (h : 2 ≤ (gs.getD r ⟨0, 0, 0⟩).count) :
    groupAlpha Y Z gs r = extLcp Y Z (gs.getD r ⟨0, 0, 0⟩).start := by
  simp only [groupAlpha, h, ↓reduceIte]

theorem groupAlpha_of_lt_two {α : Type*} [DecidableEq α] (Y Z : List α) (gs : List PalGroup)
    {r : ℕ} (h : (gs.getD r ⟨0, 0, 0⟩).count < 2) :
    groupAlpha Y Z gs r = List.lcpLen (groupW Y gs r) Z := by
  simp only [groupAlpha, Nat.not_le.mpr h, ↓reduceIte]

theorem extendedGroup_of_diff_zero {G : PalGroup} (h : G.diff = 0) :
    extendedGroup G = G := by
  simp only [extendedGroup, h, ↓reduceIte]

theorem extendedGroup_of_diff_pos {G : PalGroup} (h : 0 < G.diff) :
    extendedGroup G =
      ⟨(G.start - 1) % G.diff + 1, G.diff, G.count + (G.start - 1) / G.diff⟩ := by
  simp only [extendedGroup, Nat.ne_of_gt h, ↓reduceIte]

theorem maxType2Idx_spec {α : Type*} [DecidableEq α] {Y Z : List α} {gs : List PalGroup}
    (hne : gs ≠ []) (h0 : (gs.head hne).diff = 0) :
    let k := maxType2Idx Y Z gs
    k < gs.length ∧ IsType2 Y Z gs k ∧
      ∀ r < gs.length, IsType2 Y Z gs r → r ≤ k := by
  set L := (List.range gs.length).filter (fun r => decide (IsType2 Y Z gs r)) with hL_def
  have h0_mem : 0 ∈ L := by
    rw [hL_def, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨List.length_pos_of_ne_nil hne, ?_⟩
    change (gs.getD 0 ⟨0, 0, 0⟩).diff ≤ groupAlpha Y Z gs 0
    have hget : gs.getD 0 ⟨0, 0, 0⟩ = gs.head hne := by
      cases gs with
      | nil => exact absurd rfl hne
      | cons g rest => simp
    rw [hget, h0]
    exact Nat.zero_le _
  have hL_ne : L ≠ [] := List.ne_nil_of_mem h0_mem
  have hk_eq : maxType2Idx Y Z gs = L.getLast hL_ne := by
    have haux : ∀ (xs : List ℕ) (h : xs ≠ []), xs.getLastD 0 = xs.getLast h := by
      intro xs h
      cases xs with
      | nil => exact absurd rfl h
      | cons a tl => simp [List.getLastD]
    simpa only [maxType2Idx, ← hL_def] using haux L hL_ne
  have hk_mem : maxType2Idx Y Z gs ∈ L := hk_eq ▸ List.getLast_mem hL_ne
  rw [hL_def, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk_mem
  refine ⟨hk_mem.1, hk_mem.2, ?_⟩
  intro r hr htype2
  have hr_mem : r ∈ L := by
    rw [hL_def, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hr, htype2⟩
  have hpair : L.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  rw [hk_eq]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr_mem
  rw [List.getLast_eq_getElem]
  by_cases heq : i = L.length - 1
  · subst heq; exact le_rfl
  · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp hpair) i (L.length - 1) hi (by omega)
      (by omega))

/-! ## `TimeM`-charged array and space accounting primitives -/

/-- Charge `1` unit of time to return a value in `TimeM ℕ`. -/
def tick1 {α : Type*} (a : α) : TimeM ℕ α :=
  ⟨a, 1⟩

/-- Charged array lookup (`1` unit of time). -/
def arrGetT {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) : TimeM ℕ α :=
  ⟨a.getD i default, 1⟩

/-- Charged array update (`1` unit of time). -/
def arrSetT {α : Type*} (a : Array α) (i : ℕ) (v : α) : TimeM ℕ (Array α) :=
  ⟨a.setIfInBounds i v, 1⟩

/-- Charged array append (`1` unit of time, amortized). -/
def arrPushT {α : Type*} (a : Array α) (v : α) : TimeM ℕ (Array α) :=
  ⟨a.push v, 1⟩

/-- Charged array allocation of size `n` (`n + 1` units of time). -/
def arrMkT {α : Type*} (n : ℕ) (v : α) : TimeM ℕ (Array α) :=
  ⟨Array.replicate n v, n + 1⟩

/-- Word-space of a ragged 2D array: outer header array size plus sum of inner array sizes. -/
def nestedArraySpace {α : Type*} (aa : Array (Array α)) : ℕ :=
  aa.size + (aa.toList.map Array.size).sum

theorem tick1_ret {α : Type*} (a : α) : (tick1 a).ret = a := by
  simp only [tick1]

theorem tick1_time {α : Type*} (a : α) : (tick1 a).time = 1 := by
  simp only [tick1]

theorem arrGetT_ret {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) :
    (arrGetT a i).ret = a.getD i default := by
  simp only [arrGetT]

theorem arrGetT_time {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) :
    (arrGetT a i).time = 1 := by
  simp only [arrGetT]

theorem arrSetT_ret {α : Type*} (a : Array α) (i : ℕ) (v : α) :
    (arrSetT a i v).ret = a.setIfInBounds i v := by
  simp only [arrSetT]

theorem arrSetT_time {α : Type*} (a : Array α) (i : ℕ) (v : α) :
    (arrSetT a i v).time = 1 := by
  simp only [arrSetT]

theorem arrPushT_ret {α : Type*} (a : Array α) (v : α) :
    (arrPushT a v).ret = a.push v := by
  simp only [arrPushT]

theorem arrPushT_time {α : Type*} (a : Array α) (v : α) :
    (arrPushT a v).time = 1 := by
  simp only [arrPushT]

theorem arrMkT_ret {α : Type*} (n : ℕ) (v : α) :
    (arrMkT n v).ret = Array.replicate n v := by
  simp only [arrMkT]

theorem arrMkT_time {α : Type*} (n : ℕ) (v : α) :
    (arrMkT n v).time = n + 1 := by
  simp only [arrMkT]

theorem nestedArraySpace_eq {α : Type*} (aa : Array (Array α)) :
    nestedArraySpace aa = aa.size + (aa.toList.map Array.size).sum := by
  simp only [nestedArraySpace]

end Papers.arxiv_1901_10722

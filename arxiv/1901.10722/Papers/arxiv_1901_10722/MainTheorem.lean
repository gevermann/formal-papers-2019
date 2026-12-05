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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_1901_10722.Defs
public import Papers.arxiv_1901_10722.SideQuery
public import Papers.arxiv_1901_10722.BlockCenterMatch
import CslibFrontier.Algorithms.Lean.Palindrome.Basic
import CslibFrontier.Algorithms.Lean.Palindrome.Manacher
import Papers.arxiv_1901_10722.PalGroups
import Papers.arxiv_1901_10722.BatchedExtension

/-!
# Main Theorem: $O(n)$ Preprocessing and $O(\ell + \log \log n)$ $\ell$-ELSPal Queries (Theorem 1)

This module establishes **Theorem 1** (`main.tex:824-828`) of Funakoshi, Nakashima, Inenaga,
Bannai, and Takeda:

* `preprocessELSPal T d` constructs `ELSPalIndex` for an integer string `T` of length `n` over an
  integer alphabet of size polynomial in `n` (`∀ i < n, T[i] < (n + 1) ^ d`) in
  `≤ (28 * d + 4082) * (n + 1)` time ($O(n)$ for fixed constant $d$) and `≤ 562 * (n + 1)`
  machine words of space ($O(n)$), by building `SideIndex` on both `T` and `T.reverse`.
* `queryELSPal idx q` answers any valid block-wise edit query `q : BlockEdit ℕ` (arbitrary original
  block length `q.right - q.left` and arbitrary replacement block length `ℓ = q.block.length`,
  covering substitutions, insertions, deletions, and general block replacements) in
  `≤ 146 * q.block.length + 150 * Nat.log 2 (2 * Nat.log 2 n + 3) + 1290` time
  ($O(\ell + \log \log n)$), returning the exact length `elspalLen T.toList q` of a longest
  substring palindrome in `editedString T.toList q`.
* `elspal_main_theorem` bundles the full preprocessing time, preprocessing space, exact query
  correctness, and query time bounds.
* `elspal_main_theorem_witness` gives an unconditional non-degenerate joint-hypothesis witness on
  a concrete multi-group string where a block edit genuinely extends a palindrome across the edit.
-/

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Palindrome

public section

/-! ## Complete $\ell$-ELSPal Data Structure, Preprocessing, and Query -/

/-- Complete $O(n)$-space $\ell$-ELSPal data structure supporting $O(\ell + \log \log n)$-time
block-edit queries (`main.tex:824-828`). -/
structure ELSPalIndex where
  /-- Original string `T`. -/
  text : Array ℕ
  /-- Reversed string `T.reverse`. -/
  textRev : Array ℕ
  /-- Forward one-sided index on `T` (covers centers `c' < 2 * q.left`). -/
  fwdSide : SideIndex
  /-- Reversed one-sided index on `T.reverse` (covers centers `c' > 2 * (q.left + |X|)`). -/
  revSide : SideIndex

/-- Total machine-word space of `ELSPalIndex`. -/
@[expose] def ELSPalIndex.wordSpace (idx : ELSPalIndex) : ℕ :=
  idx.text.size + idx.textRev.size + idx.fwdSide.wordSpace + idx.revSide.wordSpace

private def revArrAux (a : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | k, fuel + 1, acc => do
    let v ← arrGetT a (a.size - 1 - k)
    let acc' ← arrPushT acc v
    revArrAux a (k + 1) fuel acc'

private def reverseArrayT (a : Array ℕ) : TimeM ℕ (Array ℕ) :=
  revArrAux a 0 a.size #[]

private def listToArrAux : List ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | [], acc => pure acc
  | x :: xs, acc => do
    let acc' ← arrPushT acc x
    listToArrAux xs acc'

private def listToArrayT (xs : List ℕ) : TimeM ℕ (Array ℕ) :=
  listToArrAux xs #[]

/-- Preprocess `T` over `[0, (|T| + 1)^d)` in $O(|T|)$ time and space (`main.tex:824-828`). -/
def preprocessELSPal (T : Array ℕ) (d : ℕ) : TimeM ℕ ELSPalIndex := do
  let tRev ← reverseArrayT T
  let fwd ← buildSideIndexT T d
  let rev ← buildSideIndexT tRev d
  pure ⟨T, tRev, fwd, rev⟩

/-- Answer an $\ell$-ELSPal query `q` on `idx` in $O(\ell + \log \log |T|)$ time
(`main.tex:824-828`). -/
def queryELSPal (idx : ELSPalIndex) (q : BlockEdit ℕ) : TimeM ℕ ℕ := do
  let n := idx.text.size
  let xArr ← listToArrayT q.block
  let xRev ← reverseArrayT xArr
  let ansL ← leftSideQueryT idx.text idx.fwdSide q.left q.right xArr
  let ansR ← leftSideQueryT idx.textRev idx.revSide (n - q.right) (n - q.left) xRev
  let ansMid ← blockCenteredMaxPalT idx.text idx.fwdSide.lce q.left q.right xArr
  pure (max (max ansL ansR) ansMid)

/-! ## Array Conversion and Reversal Symmetry Lemmas -/

private theorem revArrAux_spec (a : Array ℕ) :
    ∀ fuel k (acc : Array ℕ), k + fuel = a.size →
      acc.toList = a.toList.reverse.take k →
      (revArrAux a k fuel acc).ret.toList = a.toList.reverse ∧
      (revArrAux a k fuel acc).time = 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc hkf hacc
    have hk : k = a.size := by omega
    subst hk
    simp only [revArrAux, TimeM.ret_pure, TimeM.time_pure]
    rw [List.take_of_length_le (by rw [List.length_reverse, Array.length_toList])] at hacc
    exact ⟨hacc, rfl⟩
  | succ fuel ih =>
    intro k acc hkf hacc
    simp only [revArrAux, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
    have hacc' : (acc.push (a.getD (a.size - 1 - k) 0)).toList =
        a.toList.reverse.take (k + 1) := by
      rw [Array.toList_push, hacc,
        List.take_succ_eq_append_getElem (by rw [List.length_reverse, Array.length_toList]; omega)]
      congr 1; congr 1
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem_reverse, Array.getElem_toList]
      congr 1
    have hsub := ih (k + 1) (acc.push (a.getD (a.size - 1 - k) 0)) (by omega) hacc'
    exact ⟨hsub.1, by omega⟩

private theorem reverseArrayT_spec (a : Array ℕ) :
    (reverseArrayT a).ret.toList = a.toList.reverse ∧
    (reverseArrayT a).ret.size = a.size ∧
    (reverseArrayT a).time = 2 * a.size := by
  have h := revArrAux_spec a a.size 0 #[] (by omega) (by simp)
  unfold reverseArrayT
  refine ⟨h.1, ?_, h.2⟩
  rw [← Array.length_toList, h.1, List.length_reverse, Array.length_toList]

private theorem listToArrAux_spec :
    ∀ (xs : List ℕ) (acc : Array ℕ),
      (listToArrAux xs acc).ret.toList = acc.toList ++ xs ∧
      (listToArrAux xs acc).time = xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro acc
    simp only [listToArrAux, TimeM.ret_pure, TimeM.time_pure, List.append_nil, List.length_nil]
    exact ⟨trivial, trivial⟩
  | cons x xs ih =>
    intro acc
    simp only [listToArrAux, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
    have hsub := ih (acc.push x)
    rw [Array.toList_push, List.append_assoc, List.singleton_append] at hsub
    exact ⟨hsub.1, by simp [hsub.2]; omega⟩

private theorem listToArrayT_spec (xs : List ℕ) :
    (listToArrayT xs).ret.toList = xs ∧
    (listToArrayT xs).ret.size = xs.length ∧
    (listToArrayT xs).time = xs.length := by
  have h := listToArrAux_spec xs #[]
  unfold listToArrayT
  rw [Array.toList_empty, List.nil_append] at h
  exact ⟨h.1, by rw [← Array.length_toList, h.1], h.2⟩

private theorem editedString_reverse_eq {α : Type*} (T : List α) {q : BlockEdit α} (hq : q.Valid T)
    :
    T.reverse.take (T.length - q.right) ++ q.block.reverse ++ T.reverse.drop (T.length - q.left) =
      (editedString T q).reverse := by
  have hqv := blockEdit_valid_iff.mp hq
  rw [editedString_eq, List.reverse_append, List.reverse_append, List.append_assoc]
  congr 1
  · rw [List.take_reverse]; congr 2; omega
  · congr 1; rw [List.drop_reverse]; congr 2; omega

private theorem length_longestPalindrome_reverse {α : Type*} [DecidableEq α] (w : List α) :
    (longestPalindrome w.reverse).length = (longestPalindrome w).length := by
  have hle : ∀ (u : List α), (longestPalindrome u.reverse).length ≤ (longestPalindrome u).length :=
    fun u => by
      set p := longestPalindrome u.reverse
      have hinf : p.reverse <:+: u := by
        rcases longestPalindrome_isInfix u.reverse with ⟨a, b, hab⟩
        have hrev := congrArg List.reverse hab
        simp only [List.reverse_append, List.reverse_reverse, List.append_assoc] at hrev
        exact ⟨b.reverse, a.reverse, by simpa [List.append_assoc] using hrev⟩
      have hpal : p.reverse.Palindrome :=
        (palindrome_longestPalindrome u.reverse).reverse_eq.symm ▸
          palindrome_longestPalindrome u.reverse
      have hlen : p.reverse.length = p.length := List.length_reverse
      rw [← hlen]
      exact length_le_longestPalindrome hinf hpal
  exact Nat.le_antisymm (hle w) (by simpa [List.reverse_reverse] using hle w.reverse)

private theorem radius_reverse_eq {α : Type*} [DecidableEq α] (w : List α) {c : ℕ}
    (hc : c ≤ 2 * w.length) :
    radius w.reverse (2 * w.length - c) = radius w c := by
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
      have hsub : w.length - (c + 1) / 2 - k = w.length - ((c + 1) / 2 + k) := by omega
      have hadd : w.length - c / 2 + k = w.length - (c / 2 - k) := by omega
      rw [hsub, hadd, List.palindrome_extract_iff (by rw [List.length_reverse]; omega)] at hpal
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
      have hsub : w.length - (c + 1) / 2 - k = w.length - ((c + 1) / 2 + k) := by omega
      have hadd : w.length - c / 2 + k = w.length - (c / 2 - k) := by omega
      rw [hsub, hadd, List.palindrome_extract_iff (by rw [List.length_reverse]; omega)]
      rw [List.palindrome_extract_iff (by omega)] at hpal
      intro idx hi1 hi2
      rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)]
      have hsym := hpal (w.length - 1 - idx) (by omega) (by omega)
      rw [show w.length - 1 - (w.length - ((c + 1) / 2 + k) + (w.length - (c / 2 - k)) - 1 - idx) =
        c / 2 - k + ((c + 1) / 2 + k) - 1 - (w.length - 1 - idx) by omega]
      exact hsym
  have hle1 : radius w.reverse (2 * w.length - c) ≤ radius w c := by
    rw [← isPalRadius_iff_le_radius hc, ← hiff]
    exact (isPalRadius_iff_le_radius (by rw [List.length_reverse]; omega)).mpr le_rfl
  have hle2 : radius w c ≤ radius w.reverse (2 * w.length - c) := by
    rw [← isPalRadius_iff_le_radius (by rw [List.length_reverse]; omega), hiff]
    exact (isPalRadius_iff_le_radius hc).mpr le_rfl
  exact Nat.le_antisymm hle1 hle2

private theorem pal_center_len_le_longest {α : Type*} [DecidableEq α] (w : List α) {c : ℕ}
    (hc : c ≤ 2 * w.length) :
    2 * radius w c + c % 2 ≤ (longestPalindrome w).length := by
  have hrad_le := radius_le_half w c
  have hadd_le := add_radius_le_length w (c := c) hc
  set L := c / 2 - radius w c
  set R := (c + 1) / 2 + radius w c
  have hpal : (w.extract L R).Palindrome := by
    rw [palindrome_extract_iff_le_radius (by omega) hadd_le, show L + R = c by omega]
    omega
  have hinf : w.extract L R <:+: w := by
    rw [List.extract_eq_take_drop]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have hlen : (w.extract L R).length = 2 * radius w c + c % 2 := by
    rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  rw [← hlen]
  exact length_le_longestPalindrome hinf hpal

/-! ## Theorem 1 (`main.tex:824-828`) -/

private theorem preprocess_time_arith (n d t0 t1 t2 : ℕ)
    (h0 : t0 = 2 * n)
    (h1 : t1 ≤ (14 * d + 2040) * (n + 1))
    (h2 : t2 ≤ (14 * d + 2040) * (n + 1)) :
    t0 + (t1 + (t2 + 0)) ≤ (28 * d + 4082) * (n + 1) := by
  have hmul : (28 * d + 4082) * (n + 1) =
      (14 * d + 2040) * (n + 1) + (14 * d + 2040) * (n + 1) + 2 * (n + 1) := by
    rw [Nat.add_mul, Nat.add_mul, show 28 * d = 14 * d + 14 * d by omega, Nat.add_mul]; omega
  omega

/-- **Theorem 1** (`main.tex:824-828`): for any string `T` of length `n` over an integer alphabet
of size polynomial in `n` (`∀ i < n, T[i] < (n + 1) ^ d`):
1. `preprocessELSPal T d` runs in `≤ (28 * d + 4082) * (n + 1)` time ($O(n)$ for fixed constant
   $d$) and produces an index `idx` of `≤ 562 * (n + 1)` machine words ($O(n)$ space).
2. For every valid block-wise edit query `q : BlockEdit ℕ` (`q.Valid T.toList`, with arbitrary
   deleted length `q.right - q.left` and arbitrary replacement length `ℓ = q.block.length`),
   `queryELSPal idx q` returns the exact longest substring palindrome length `elspalLen T.toList q`
   in `≤ 146 * q.block.length + 150 * Nat.log 2 (2 * Nat.log 2 n + 3) + 1290` time
   ($O(\ell + \log \log n)$). -/
theorem elspal_main_theorem (T : Array ℕ) (d : ℕ)
    (hbound : ∀ i < T.size, T.getD i 0 < (T.size + 1) ^ d) :
    let idx := (preprocessELSPal T d).ret
    (preprocessELSPal T d).time ≤ (28 * d + 4082) * (T.size + 1) ∧
    idx.wordSpace ≤ 562 * (T.size + 1) ∧
    ∀ q : BlockEdit ℕ, q.Valid T.toList →
      (queryELSPal idx q).ret = elspalLen T.toList q ∧
      (queryELSPal idx q).time ≤
        146 * q.block.length + 150 * Nat.log 2 (2 * Nat.log 2 T.size + 3) + 1290 := by
  dsimp only
  set n := T.size
  have hrev := reverseArrayT_spec T
  set tRev := (reverseArrayT T).ret
  have hbound_rev : ∀ i < tRev.size, tRev.getD i 0 < (tRev.size + 1) ^ d := by
    intro i hi
    rw [hrev.2.1] at hi ⊢
    have hget : tRev.getD i 0 = T.getD (n - 1 - i) 0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        ← Array.getElem_toList]
      have h1 : tRev.toList[i]'(by rw [Array.length_toList]; omega) =
          T.toList.reverse[i]'(by rw [List.length_reverse, Array.length_toList]; omega) := by
        simp only [hrev.1]
      rw [h1, List.getElem_reverse, Array.getElem_toList, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Option.getD_some]
      congr 1
    rw [hget]
    exact hbound (n - 1 - i) (by omega)
  have hfwd := buildSideIndexT_spec T d hbound
  dsimp only at hfwd
  set fwd := (buildSideIndexT T d).ret
  have hrevS := buildSideIndexT_spec tRev d hbound_rev
  dsimp only at hrevS
  set rev := (buildSideIndexT tRev d).ret
  have hidx_eq : (preprocessELSPal T d).ret = ⟨T, tRev, fwd, rev⟩ := by
    unfold preprocessELSPal
    simp only [TimeM.ret_bind, TimeM.ret_pure]; rfl
  have htime_eq : (preprocessELSPal T d).time =
      (reverseArrayT T).time + ((buildSideIndexT T d).time + ((buildSideIndexT tRev d).time + 0)) :=
    by unfold preprocessELSPal; simp only [TimeM.time_bind, TimeM.time_pure]; rfl
  rw [hidx_eq, htime_eq]
  refine ⟨?_, ?_, ?_⟩
  · exact preprocess_time_arith n d _ _ _ hrev.2.2 hfwd.2.1
      (by rw [hrev.2.1] at hrevS; exact hrevS.2.1)
  · unfold ELSPalIndex.wordSpace
    have hs1 := hfwd.2.2; have hs2 := hrevS.2.2; rw [hrev.2.1] at hs2
    have hsz := hrev.2.1
    dsimp only [fwd, rev, tRev, n] at hs1 hs2 hsz ⊢; omega
  · intro q hq
    have hqv := blockEdit_valid_iff.mp hq
    rw [Array.length_toList] at hqv
    set T' := editedString T.toList q
    have hT'_eq : T' = T.toList.take q.left ++ q.block ++ T.toList.drop q.right :=
      editedString_eq T.toList q
    have hT'_len : T'.length = q.left + q.block.length + (n - q.right) := by
      have := editedString_length hq; simpa only [Array.length_toList] using this
    have hxArr := listToArrayT_spec q.block
    set xArr := (listToArrayT q.block).ret
    have hxRev := reverseArrayT_spec xArr
    set xRev := (reverseArrayT xArr).ret
    have hqL := leftSideQueryT_spec hfwd.1 hqv.1 hqv.2 xArr
    dsimp only at hqL
    rw [hxArr.1, ← hT'_eq] at hqL
    have hqR := leftSideQueryT_spec hrevS.1 (by omega : n - q.right ≤ n - q.left)
      (by rw [hrev.2.1]; omega : n - q.left ≤ tRev.size) xRev
    dsimp only at hqR
    have hT'_rev_eq : tRev.toList.take (n - q.right) ++ xRev.toList ++
        tRev.toList.drop (n - q.left) = T'.reverse := by
      rw [hrev.1, hxRev.1, hxArr.1]
      simpa only [Array.length_toList] using editedString_reverse_eq T.toList hq
    rw [hT'_rev_eq] at hqR
    have hqM := blockCenteredMaxPalT_spec hfwd.1.2.1 hqv.1 hqv.2 xArr
    dsimp only at hqM
    rw [hxArr.1, ← hT'_eq] at hqM
    unfold queryELSPal
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure]
    set ansL := (leftSideQueryT T fwd q.left q.right xArr).ret
    set ansR := (leftSideQueryT tRev rev (n - q.right) (n - q.left) xRev).ret
    set ansMid := (blockCenteredMaxPalT T fwd.lce q.left q.right xArr).ret
    refine ⟨?_, ?_⟩
    · -- Exactness: `max (max ansL ansR) ansMid = elspalLen T.toList q`
      rw [elspalLen_eq]
      change max (max ansL ansR) ansMid = (longestPalindrome T').length
      apply Nat.le_antisymm
      · apply max_le
        · apply max_le
          · exact hqL.1
          · rw [← length_longestPalindrome_reverse T']; exact hqR.1
        · obtain ⟨c0, hc0_1, hc0_2, hEq⟩ := hqM.2.1
          rw [hEq]
          exact pal_center_len_le_longest T' (by rw [hxArr.2.1] at hc0_2; omega)
      · set u := longestPalindrome T'
        by_cases hu0 : u.length = 0
        · rw [hu0]; exact Nat.zero_le _
        · rcases longestPalindrome_isInfix T' with ⟨s1, s2, hs12⟩
          set l := s1.length
          set r := s1.length + u.length
          have hlr : l ≤ r := by omega
          have hr_le : r ≤ T'.length := by
            have := congrArg List.length hs12
            simp only [List.length_append] at this
            change s1.length + u.length + s2.length = T'.length at this; omega
          have hu_eq : T'.extract l r = u := by
            rw [List.extract_eq_take_drop, ← hs12, List.append_assoc,
              List.drop_left' (show s1.length = l from rfl),
              List.take_left' (show (longestPalindrome T').length = r - l by
                change u.length = r - l; omega)]
          have hpal_ex : (T'.extract l r).Palindrome :=
            hu_eq.symm ▸ palindrome_longestPalindrome T'
          set c' := l + r
          have hc'_le : c' ≤ 2 * T'.length := by omega
          have hu_le_c' : u.length ≤ 2 * radius T' c' + c' % 2 := by
            have h := (palindrome_extract_iff_le_radius hlr hr_le).mp hpal_ex
            dsimp only [c', l, r] at h ⊢; omega
          by_cases h1 : c' < 2 * q.left
          · exact (hu_le_c'.trans (hqL.2.1 c' h1)).trans
              ((le_max_left _ _).trans (le_max_left _ _))
          · by_cases h2 : c' ≤ 2 * (q.left + q.block.length)
            · have h2' : c' ≤ 2 * (q.left + xArr.size) := by rw [hxArr.2.1]; exact h2
              exact (hu_le_c'.trans (hqM.1 c' (by omega) h2')).trans (le_max_right _ _)
            · set cRev := 2 * T'.length - c'
              have hcRev_lt : cRev < 2 * (n - q.right) := by omega
              have hrad_rev : radius T'.reverse cRev = radius T' c' := radius_reverse_eq T' hc'_le
              have hmod_rev : cRev % 2 = c' % 2 := by omega
              have hle_R : 2 * radius T' c' + c' % 2 ≤ ansR := by
                rw [← hrad_rev, ← hmod_rev]; exact hqR.2.1 cRev hcRev_lt
              exact (hu_le_c'.trans hle_R).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have ht1 := hxArr.2.2; have ht2 := hxRev.2.2; rw [hxArr.2.1] at ht2
      have ht3 := hqL.2.2; rw [hxArr.2.1] at ht3
      have ht4 := hqR.2.2; rw [hxRev.2.1, hxArr.2.1, hrev.2.1] at ht4
      have ht5 := hqM.2.2; rw [hxArr.2.1] at ht5
      dsimp only [xArr, xRev, tRev, fwd, rev, n] at ht1 ht2 ht3 ht4 ht5 ⊢
      omega

/-! ## Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate intended-domain witness for **Theorem 1** (`elspal_main_theorem`):
on the 10-character string `T = #[1, 2, 1, 2, 1, 2, 1, 3, 2, 1]` over `[0, 11^1)` (`d = 1`),
`palGroups T.toList 7` has `≥ 2` distinct arithmetic-progression groups (`[1]` and `[3, 5, 7]`),
and the block edit `q = ⟨7, 8, [2, 1]⟩` (replacing `[3]` with `[2, 1]`, changing block length
`1 → 2`) extends the prefix palindrome across the edit so that `elspalLen T.toList q = 11`
strictly exceeds `(longestPalindrome T.toList).length = 7`, with all preprocessing and query
hypotheses satisfied unconditionally. -/
theorem elspal_main_theorem_witness :
    ∃ (T : Array ℕ) (d : ℕ) (q : BlockEdit ℕ),
      (∀ i < T.size, T.getD i 0 < (T.size + 1) ^ d) ∧
      q.Valid T.toList ∧
      2 ≤ (palGroups T.toList q.left).length ∧
      (longestPalindrome T.toList).length < elspalLen T.toList q ∧
      (queryELSPal (preprocessELSPal T d).ret q).ret = elspalLen T.toList q := by
  have hbd : ∀ i < (#[1, 2, 1, 2, 1, 2, 1, 3, 2, 1] : Array ℕ).size,
      (#[1, 2, 1, 2, 1, 2, 1, 3, 2, 1] : Array ℕ).getD i 0 <
        ((#[1, 2, 1, 2, 1, 2, 1, 3, 2, 1] : Array ℕ).size + 1) ^ 1 := by
    have hfin : ∀ i : Fin 10,
        (#[1, 2, 1, 2, 1, 2, 1, 3, 2, 1] : Array ℕ).getD i.1 0 < 11 := by decide
    intro i hi
    exact hfin ⟨i, by simpa using hi⟩
  refine ⟨#[1, 2, 1, 2, 1, 2, 1, 3, 2, 1], 1, ⟨7, 8, [2, 1]⟩, hbd, ?_, ?_, ?_, ?_⟩
  · rw [blockEdit_valid_iff]; decide
  · change 2 ≤ (palGroups [1, 2, 1, 2, 1, 2, 1, 3, 2, 1] 7).length
    have hm1 : 1 ∈ maxPalEnd [1, 2, 1, 2, 1, 2, 1, 3, 2, 1] 7 :=
      mem_maxPalEnd_iff.mpr (by decide)
    have hm3 : 3 ∈ maxPalEnd [1, 2, 1, 2, 1, 2, 1, 3, 2, 1] 7 :=
      mem_maxPalEnd_iff.mpr (by decide)
    have hflat := palGroups_flatMap_elems [1, 2, 1, 2, 1, 2, 1, 3, 2, 1] 7
    by_contra hlt
    have hne : palGroups [1, 2, 1, 2, 1, 2, 1, 3, 2, 1] 7 ≠ [] := by
      intro hnil
      rw [hnil, List.flatMap_nil] at hflat
      rw [← hflat] at hm1; simp at hm1
    match hgs : palGroups [1, 2, 1, 2, 1, 2, 1, 3, 2, 1] 7 with
    | [] => exact hne hgs
    | [G] =>
      have hd0 : G.diff = 0 := by
        have h := (palGroups_head_and_adj [1, 2, 1, 2, 1, 2, 1, 3, 2, 1] 7 hne).1
        simp only [hgs, List.head_cons] at h; exact h
      rw [hgs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hflat
      rw [← hflat] at hm1 hm3
      obtain ⟨j1, _, h1⟩ := (PalGroup.mem_elems_iff G 1).mp hm1
      obtain ⟨j2, _, h3⟩ := (PalGroup.mem_elems_iff G 3).mp hm3
      rw [PalGroup.elem_eq, hd0, Nat.mul_zero, Nat.add_zero] at h1 h3
      omega
    | _ :: _ :: _ =>
      rw [hgs] at hlt; simp at hlt
  · have hT_le : (longestPalindrome [1, 2, 1, 2, 1, 2, 1, 3, 2, 1]).length ≤ 7 := by
      have hspec := (length_longestPalindrome_eq_iff [1, 2, 1, 2, 1, 2, 1, 3, 2, 1] 7).mpr ?_
      · omega
      · refine ⟨⟨[1, 2, 1, 2, 1, 2, 1], ⟨[], [3, 2, 1], rfl⟩, by decide, rfl⟩, ?_⟩
        intro P hinf hpal
        rcases hinf with ⟨a, b, hab⟩
        have hlen := congrArg List.length hab
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have ha : a.length ≤ 10 := by omega
        have hp : P.length ≤ 10 - a.length := by omega
        have hPeq : P = [1, 2, 1, 2, 1, 2, 1, 3, 2, 1].extract a.length (a.length + P.length) := by
          rw [List.extract_eq_take_drop, ← hab, List.append_assoc, List.drop_left,
            show a.length + P.length - a.length = P.length by omega, List.take_left]
        set al := a.length
        set pl := P.length
        have hpal' : ([1, 2, 1, 2, 1, 2, 1, 3, 2, 1].extract al (al + pl)).Palindrome :=
          hPeq ▸ hpal
        by_contra hgt
        have hfin : ∀ (x : Fin 3) (p : Fin 4),
            x.1 + (p.1 + 8) ≤ 10 →
              ¬([1, 2, 1, 2, 1, 2, 1, 3, 2, 1].extract x.1 (x.1 + (p.1 + 8))).Palindrome := by
          decide
        exact hfin ⟨al, by omega⟩ ⟨pl - 8, by omega⟩ (by dsimp only; omega)
          (by rw [show pl - 8 + 8 = pl by omega]; exact hpal')
    have hT'_ge : 11 ≤ elspalLen [1, 2, 1, 2, 1, 2, 1, 3, 2, 1] ⟨7, 8, [2, 1]⟩ := by
      have hed : editedString [1, 2, 1, 2, 1, 2, 1, 3, 2, 1] ⟨7, 8, [2, 1]⟩ =
          [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] := by
        rw [editedString_eq]; rfl
      have hle := (elspalLen_spec [1, 2, 1, 2, 1, 2, 1, 3, 2, 1] ⟨7, 8, [2, 1]⟩).2
        [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] (by rw [hed]) (by decide)
      exact hle
    change (longestPalindrome [1, 2, 1, 2, 1, 2, 1, 3, 2, 1]).length <
      elspalLen [1, 2, 1, 2, 1, 2, 1, 3, 2, 1] ⟨7, 8, [2, 1]⟩
    exact Nat.lt_of_le_of_lt hT_le (by omega)
  · exact ((elspal_main_theorem #[1, 2, 1, 2, 1, 2, 1, 3, 2, 1] 1 hbd).2.2
      ⟨7, 8, [2, 1]⟩ (by rw [blockEdit_valid_iff]; decide)).1

end

end Papers.arxiv_1901_10722

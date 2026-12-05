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
public import CslibFrontier.Algorithms.Lean.Palindrome.Basic
public import Papers.arxiv_1901_10722.Defs
public import Papers.arxiv_1901_10722.LCEIndex
public import Papers.arxiv_1901_10722.BatchedExtTime
import CslibFrontier.Algorithms.Lean.ZFunction.Basic
import CslibFrontier.Foundations.Data.List.CommonPrefix
import Papers.arxiv_1901_10722.ManacherTime

/-!
# Linear-Time Z-Algorithm and $O(\ell)$ Block-Centered Palindromes

This module provides two $O(\ell)$-time query subroutines used by Theorem 1 (`MainTheorem.lean`):
1. `computeZArrayT`: `TimeM`-charged Z-algorithm (`≤ 6 * |s| + 2` time) proved exact against
   `Cslib.Algorithms.Lean.ZFunction.zFunction` via `min_lcpLen_zBox`.
2. `blockCenteredMaxPalT`: computes the exact maximum length of all palindromes in
   `T' = T[0..p_b) ++ X ++ T[p_e..n)` whose center `c'` lies in `[2 * p_b, 2 * (p_b + |X|)]`
   in `≤ 120 * |X| + 60` time (`O(|X|)`), using `manacherT X`, two $O(|X|)$ Z-arrays, and at most
   one $O(1)$ `outLCET` query per center (`main.tex:205-234`, `main.tex:824-828`).
-/

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Palindrome
open Cslib.Algorithms.Lean.ZFunction

public section

/-! ## `TimeM`-charged linear-time Z-algorithm (`computeZArrayT`) -/

private def zExtendT (s : Array ℕ) (i : ℕ) : ℕ → ℕ → TimeM ℕ ℕ
  | 0, h => pure h
  | fuel + 1, h => do
    if i + h < s.size then
      let a ← arrGetT s h
      let b ← arrGetT s (i + h)
      if a = b then zExtendT s i fuel (h + 1)
      else pure h
    else
      pure h

private def zLoopT (s : Array ℕ) : ℕ → ℕ → ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, _, _, z => pure z
  | i, fuel + 1, l, r, z => do
    let zv ← arrGetT z (i - l)
    if zv < r - i then
      let z' ← arrPushT z zv
      zLoopT s (i + 1) fuel l r z'
    else do
      let h0 := r - i
      let k ← zExtendT s i (s.size - (i + h0)) h0
      let z' ← arrPushT z k
      zLoopT s (i + 1) fuel i (i + k) z'

/-- `TimeM`-charged Z-algorithm computing `z[i] = List.lcpLen s (s.drop i)` in $O(|s|)$ time. -/
def computeZArrayT (s : Array ℕ) : TimeM ℕ (Array ℕ) := do
  if s.size = 0 then
    pure #[]
  else do
    let z0 ← arrPushT #[] s.size
    zLoopT s 1 (s.size - 1) 0 0 z0

private theorem zExtendT_spec (s : Array ℕ) (i : ℕ) :
    ∀ fuel h, i + h + fuel = s.size → h ≤ List.lcpLen s.toList (s.toList.drop i) →
      (zExtendT s i fuel h).ret = List.lcpLen s.toList (s.toList.drop i) ∧
      (zExtendT s i fuel h).time ≤ 2 * (List.lcpLen s.toList (s.toList.drop i) - h) + 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro h hsum hle
    simp only [zExtendT, TimeM.ret_pure, TimeM.time_pure]
    have hbd := List.lcpLen_le_length_right s.toList (s.toList.drop i)
    simp only [List.length_drop, Array.length_toList] at hbd
    exact ⟨by omega, by omega⟩
  | succ fuel ih =>
    intro h hsum hle
    have hih : i + h < s.size := by omega
    have hh : h < s.size := by omega
    simp only [zExtendT, hih, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
      arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
    have ha : s.getD h 0 = s.toList[h]'(by rw [Array.length_toList]; exact hh) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hh, Option.getD_some,
        Array.getElem_toList]
    have hb : s.getD (i + h) 0 =
        (s.toList.drop i)[h]'(by rw [List.length_drop, Array.length_toList]; omega) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hih, Option.getD_some,
        List.getElem_drop, Array.getElem_toList]
    have hstep := List.lcpLen_eq_add_lcpLen_drop (u := s.toList) (v := s.toList.drop i) hle
    rw [List.drop_eq_getElem_cons (i := h) (l := s.toList) (by rw [Array.length_toList]; exact hh),
      List.drop_eq_getElem_cons (i := h) (l := s.toList.drop i)
        (by rw [List.length_drop, Array.length_toList]; omega),
      List.lcpLen_cons_cons] at hstep
    by_cases heq : s.getD h 0 = s.getD (i + h) 0
    · simp only [heq, ↓reduceIte]
      rw [ha, hb] at heq
      simp only [heq, ↓reduceIte] at hstep
      have hsub := ih (h + 1) (by omega) (by omega)
      exact ⟨hsub.1, by omega⟩
    · simp only [heq, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      rw [ha, hb] at heq
      simp only [heq, ↓reduceIte, Nat.add_zero] at hstep
      exact ⟨hstep.symm, by omega⟩

private theorem zLoopT_spec (s : Array ℕ) :
    ∀ fuel i l r (z : Array ℕ),
      1 ≤ i → i + fuel = s.size → z.size = i →
      (∀ j < i, z.getD j 0 = List.lcpLen s.toList (s.toList.drop j)) →
      l < i → (r = 0 ∨ 0 < l) →
      r ≤ l + List.lcpLen s.toList (s.toList.drop l) → r ≤ s.size →
      let res := (zLoopT s i fuel l r z).ret
      res.size = s.size ∧
      (∀ j < s.size, res.getD j 0 = List.lcpLen s.toList (s.toList.drop j)) ∧
      (zLoopT s i fuel l r z).time ≤ 4 * fuel + 2 * (s.size - r) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i l r z _ hif hz hzs _ _ _ _
    have hi : i = s.size := by omega
    subst hi
    simp only [zLoopT, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hz, hzs, Nat.zero_le _⟩
  | succ fuel ih =>
    intro i l r z hi1 hif hz hzs hl hl0 hrl hr
    have hi_lt : i < s.size := by omega
    have hpush_inv : ∀ v, v = List.lcpLen s.toList (s.toList.drop i) →
        ∀ j < i + 1, (z.push v).getD j 0 = List.lcpLen s.toList (s.toList.drop j) := by
      intro v hv j hj
      by_cases hji : j = i
      · subst hji
        rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by rw [Array.size_push, hz]; omega), Option.getD_some]
        simpa only [hz] using (Array.getElem_push_eq (xs := z) (x := v)).trans hv
      · rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by rw [Array.size_push, hz]; omega), Option.getD_some,
          Array.getElem_push_lt (by omega)]
        have := hzs j (by omega)
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at this
        exact this
    simp only [zLoopT, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    by_cases hlt : z.getD (i - l) 0 < r - i
    · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      have hir : i < r := by omega
      have hil : i - l < i := by rcases hl0 with rfl | hlp <;> omega
      have hzl : z.getD (i - l) 0 = List.lcpLen s.toList (s.toList.drop (i - l)) := hzs (i - l) hil
      have hbox := min_lcpLen_zBox s.toList (by omega : l ≤ i) (by omega : i ≤ r) hrl
      have hval : z.getD (i - l) 0 = List.lcpLen s.toList (s.toList.drop i) := by omega
      have hsub := ih (i + 1) l r (z.push (z.getD (i - l) 0)) (by omega) (by omega)
        (by rw [Array.size_push, hz]) (hpush_inv _ hval) (by omega) hl0 hrl hr
      exact ⟨hsub.1, hsub.2.1, by have := hsub.2.2; omega⟩
    · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      have hge_lcp : r - i ≤ List.lcpLen s.toList (s.toList.drop i) := by
        by_cases hir : i < r
        · have hil : i - l < i := by rcases hl0 with rfl | hlp <;> omega
          have hzl : z.getD (i - l) 0 = List.lcpLen s.toList (s.toList.drop (i - l)) :=
            hzs (i - l) hil
          have hbox := min_lcpLen_zBox s.toList (by omega : l ≤ i) (by omega : i ≤ r) hrl
          omega
        · have : r - i = 0 := by omega
          omega
      have hext := zExtendT_spec s i (s.size - (i + (r - i))) (r - i) (by omega) hge_lcp
      set k := (zExtendT s i (s.size - (i + (r - i))) (r - i)).ret
      have hk_bd : i + k ≤ s.size := by
        have := List.lcpLen_le_length_right s.toList (s.toList.drop i)
        simp only [List.length_drop, Array.length_toList] at this
        omega
      have hsub := ih (i + 1) i (i + k) (z.push k) (by omega) (by omega)
        (by rw [Array.size_push, hz]) (hpush_inv k hext.1) (by omega) (Or.inr hi1)
        (by omega) hk_bd
      exact ⟨hsub.1, hsub.2.1, by have := hext.2; have := hsub.2.2; omega⟩

/-- **Linear-Time Z-Algorithm Specification**: `computeZArrayT s` computes exact
`List.lcpLen s.toList (s.toList.drop i)` for all `i < s.size` in `≤ 6 * s.size + 2` time. -/
theorem computeZArrayT_spec (s : Array ℕ) :
    let z := (computeZArrayT s).ret
    z.size = s.size ∧
    (∀ i < s.size, z.getD i 0 = List.lcpLen s.toList (s.toList.drop i)) ∧
    (computeZArrayT s).time ≤ 6 * s.size + 2 := by
  dsimp only
  unfold computeZArrayT
  by_cases hs0 : s.size = 0
  · simp only [hs0, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by simp, fun _ h => by omega, by omega⟩
  · simp only [hs0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
    have h0 : (#[] : Array ℕ).push s.size = #[s.size] := rfl
    rw [h0]
    have hsub := zLoopT_spec s (s.size - 1) 1 0 0 #[s.size] le_rfl (by omega) rfl
      (fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; simp [List.lcpLen_self])
      Nat.zero_lt_one (Or.inl rfl) (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hsub.1, hsub.2.1, by have := hsub.2.2; omega⟩

/-! ## Palindrome radius as reversed-prefix / suffix LCP -/

/-- Exact identity `radius w c = List.lcpLen (w.take (c / 2)).reverse (w.drop ((c + 1) / 2))`
for every center `c ≤ 2 * w.length`. -/
theorem radius_eq_lcpLen {α : Type*} [DecidableEq α] (w : List α) {c : ℕ}
    (hc : c ≤ 2 * w.length) :
    radius w c = List.lcpLen (w.take (c / 2)).reverse (w.drop ((c + 1) / 2)) := by
  have hlenL : (w.take (c / 2)).reverse.length = c / 2 := by
    rw [List.length_reverse, List.length_take]; omega
  have hlenR : (w.drop ((c + 1) / 2)).length = w.length - (c + 1) / 2 := List.length_drop
  have hiff : ∀ k, k ≤ radius w c ↔
      k ≤ List.lcpLen (w.take (c / 2)).reverse (w.drop ((c + 1) / 2)) := by
    intro k
    rw [← isPalRadius_iff_le_radius hc, List.le_lcpLen_iff]
    constructor
    · intro h
      have h1 := h.1; have h2 := h.2.1
      refine ⟨by omega, by omega, ?_⟩
      apply List.ext_getElem
      · simp [hlenL, hlenR]; omega
      · intro j hj1 hj2
        rw [List.length_take] at hj1
        have hjk : j < k := by omega
        have hsucc := isPalRadius_succ_of_lt_radius (c := c) (k := j)
          (Nat.lt_of_lt_of_le hjk ((isPalRadius_iff_le_radius hc).mp h))
        have hprev := h.mono (Nat.le_of_lt hjk)
        have heq := (isPalRadius_succ_iff hprev (by omega) (by omega)).mp hsucc
        rw [List.getElem_take, List.getElem_take, List.getElem_reverse, List.getElem_take,
          List.getElem_drop]
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
        have hval := Option.some.inj heq
        convert hval using 2
        rw [List.length_take]; omega
    · rintro ⟨hkL, hkR, htake⟩
      induction k with
      | zero => exact isPalRadius_zero hc
      | succ k ih =>
        have hprev := ih (by omega) (by omega) (by
          have := congrArg (List.take k) htake
          simpa [List.take_take, Nat.min_eq_left (Nat.le_succ k)] using this)
        rw [isPalRadius_succ_iff hprev (by omega) (by omega)]
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        congr 1
        have hj : k < ((w.take (c / 2)).reverse.take (k + 1)).length := by
          rw [List.length_take, hlenL]; omega
        have hget := congrArg (fun l => l[k]?) htake
        rw [List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem (by rw [← htake]; exact hj)] at hget
        have hval := Option.some.inj hget
        rw [List.getElem_take, List.getElem_take, List.getElem_reverse, List.getElem_take,
          List.getElem_drop] at hval
        convert hval using 2
        rw [List.length_take]; omega
  exact Nat.le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-! ## $O(\ell)$ Case-C block-centered palindromes (`blockCenteredMaxPalT`) -/

private def pushRevSliceAux (T : Array ℕ) (p_b : ℕ) :
    ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | k, fuel + 1, acc => do
    let c ← arrGetT T (p_b - 1 - k)
    let acc' ← arrPushT acc c
    pushRevSliceAux T p_b (k + 1) fuel acc'

private def pushFwdSliceAux (T : Array ℕ) (p_e : ℕ) :
    ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | k, fuel + 1, acc => do
    let c ← arrGetT T (p_e + k)
    let acc' ← arrPushT acc c
    pushFwdSliceAux T p_e (k + 1) fuel acc'

private def pushArrFwdAux (X : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | k, fuel + 1, acc => do
    let c ← arrGetT X k
    let acc' ← arrPushT acc c
    pushArrFwdAux X (k + 1) fuel acc'

private def pushArrRevAux (X : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | k, fuel + 1, acc => do
    let c ← arrGetT X (X.size - 1 - k)
    let acc' ← arrPushT acc c
    pushArrRevAux X (k + 1) fuel acc'

private def centerRadiusT (lce : LCEIndex) (p_b p_e ell pL pR : ℕ)
    (radX zL zR : Array ℕ) (c : ℕ) : TimeM ℕ ℕ := do
  let aX := c / 2
  let bX := (c + 1) / 2
  let hX ← arrGetT radX c
  if hX < aX ∧ hX < ell - bX then
    pure hX
  else if hX = aX ∧ hX = ell - bX then do
    let e ← outLCET lce p_b p_e
    pure (hX + e)
  else if hX = aX then do
    let u := bX + aX
    let rem := ell - u
    let zv ← arrGetT zL (pL + u)
    let l1 := min zv (min pL rem)
    if l1 < rem then
      pure (aX + l1)
    else do
      let e ← outLCET lce (p_b - rem) p_e
      pure (aX + rem + e)
  else do
    let rem := aX - hX
    let v := ell - rem
    let zv ← arrGetT zR (pR + v)
    let l2 := min zv (min pR rem)
    if l2 < rem then
      pure (hX + l2)
    else do
      let e ← outLCET lce p_b (p_e + rem)
      pure (hX + rem + e)

private def blockCenterLoopAux (lce : LCEIndex) (p_b p_e ell pL pR : ℕ)
    (radX zL zR : Array ℕ) : ℕ → ℕ → ℕ → TimeM ℕ ℕ
  | _, 0, best => pure best
  | c, fuel + 1, best => do
    let h ← centerRadiusT lce p_b p_e ell pL pR radX zL zR c
    let len := 2 * h + c % 2
    blockCenterLoopAux lce p_b p_e ell pL pR radX zL zR (c + 1) fuel (max best len)

/-- Compute in $O(|X|)$ time the exact maximum length of all palindromes in
`T' = T[0..p_b) ++ X ++ T[p_e..n)` whose center `c'` satisfies `2 * p_b ≤ c' ≤ 2 * (p_b + |X|)`. -/
def blockCenteredMaxPalT (T : Array ℕ) (lce : LCEIndex) (p_b p_e : ℕ) (X : Array ℕ) :
    TimeM ℕ ℕ := do
  let ell := X.size
  let radX ← manacherT X
  let pL := min p_b ell
  let sL0 ← pushRevSliceAux T p_b 0 pL #[]
  let sL ← pushArrFwdAux X 0 ell sL0
  let zL ← computeZArrayT sL
  let pR := min (T.size - p_e) ell
  let sR0 ← pushFwdSliceAux T p_e 0 pR #[]
  let sR ← pushArrRevAux X 0 ell sR0
  let zR ← computeZArrayT sR
  blockCenterLoopAux lce p_b p_e ell pL pR radX zL zR 0 (2 * ell + 1) 0

/-! ## Slice-building helper specs -/

private theorem pushRevSliceAux_spec (T : Array ℕ) (p_b pL : ℕ)
    (hpL : pL ≤ p_b) (hpb : p_b ≤ T.size) :
    ∀ fuel k (acc : Array ℕ),
      k + fuel = pL → acc.toList = ((T.toList.take p_b).reverse).take k →
      (pushRevSliceAux T p_b k fuel acc).ret.toList = ((T.toList.take p_b).reverse).take pL ∧
      (pushRevSliceAux T p_b k fuel acc).time = 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc hkf hacc
    have hk : k = pL := by omega
    subst hk; simp only [pushRevSliceAux, TimeM.ret_pure, TimeM.time_pure]; exact ⟨hacc, rfl⟩
  | succ fuel ih =>
    intro k acc hkf hacc
    simp only [pushRevSliceAux, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
    have hacc' : (acc.push (T.getD (p_b - 1 - k) 0)).toList =
        ((T.toList.take p_b).reverse).take (k + 1) := by
      rw [Array.toList_push, hacc]
      have hlen : (T.toList.take p_b).reverse.length = p_b := by
        rw [List.length_reverse, List.length_take, Array.length_toList]; omega
      rw [List.take_succ_eq_append_getElem (by omega)]
      congr 1; congr 1
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem_reverse, List.getElem_take, Array.getElem_toList]
      congr 1; rw [List.length_take, Array.length_toList]; omega
    have hsub := ih (k + 1) (acc.push (T.getD (p_b - 1 - k) 0)) (by omega) hacc'
    exact ⟨hsub.1, by omega⟩

private theorem pushFwdSliceAux_spec (T : Array ℕ) (p_e pR : ℕ)
    (hpR : p_e + pR ≤ T.size) :
    ∀ fuel k (acc : Array ℕ),
      k + fuel = pR → acc.toList = (T.toList.drop p_e).take k →
      (pushFwdSliceAux T p_e k fuel acc).ret.toList = (T.toList.drop p_e).take pR ∧
      (pushFwdSliceAux T p_e k fuel acc).time = 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc hkf hacc
    have hk : k = pR := by omega
    subst hk; simp only [pushFwdSliceAux, TimeM.ret_pure, TimeM.time_pure]; exact ⟨hacc, rfl⟩
  | succ fuel ih =>
    intro k acc hkf hacc
    simp only [pushFwdSliceAux, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
    have hacc' : (acc.push (T.getD (p_e + k) 0)).toList = (T.toList.drop p_e).take (k + 1) := by
      rw [Array.toList_push, hacc]
      have hlen : (T.toList.drop p_e).length = T.size - p_e := by
        rw [List.length_drop, Array.length_toList]
      rw [List.take_succ_eq_append_getElem (by omega)]
      congr 1; congr 1
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem_drop, Array.getElem_toList]
    have hsub := ih (k + 1) (acc.push (T.getD (p_e + k) 0)) (by omega) hacc'
    exact ⟨hsub.1, by omega⟩

private theorem pushArrFwdAux_spec (X : Array ℕ) (pref : List ℕ) :
    ∀ fuel k (acc : Array ℕ),
      k + fuel = X.size → acc.toList = pref ++ X.toList.take k →
      (pushArrFwdAux X k fuel acc).ret.toList = pref ++ X.toList ∧
      (pushArrFwdAux X k fuel acc).time = 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc hkf hacc
    have hk : k = X.size := by omega
    subst hk
    simp only [pushArrFwdAux, TimeM.ret_pure, TimeM.time_pure]
    rw [List.take_of_length_le (by rw [Array.length_toList])] at hacc
    exact ⟨hacc, rfl⟩
  | succ fuel ih =>
    intro k acc hkf hacc
    simp only [pushArrFwdAux, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
    have hacc' : (acc.push (X.getD k 0)).toList = pref ++ X.toList.take (k + 1) := by
      rw [Array.toList_push, hacc, List.append_assoc,
        List.take_succ_eq_append_getElem (by rw [Array.length_toList]; omega)]
      congr 2; congr 1
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        Array.getElem_toList]
    have hsub := ih (k + 1) (acc.push (X.getD k 0)) (by omega) hacc'
    exact ⟨hsub.1, by omega⟩

private theorem pushArrRevAux_spec (X : Array ℕ) (pref : List ℕ) :
    ∀ fuel k (acc : Array ℕ),
      k + fuel = X.size → acc.toList = pref ++ X.toList.reverse.take k →
      (pushArrRevAux X k fuel acc).ret.toList = pref ++ X.toList.reverse ∧
      (pushArrRevAux X k fuel acc).time = 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc hkf hacc
    have hk : k = X.size := by omega
    subst hk
    simp only [pushArrRevAux, TimeM.ret_pure, TimeM.time_pure]
    rw [List.take_of_length_le (by rw [List.length_reverse, Array.length_toList])] at hacc
    exact ⟨hacc, rfl⟩
  | succ fuel ih =>
    intro k acc hkf hacc
    simp only [pushArrRevAux, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
    have hacc' : (acc.push (X.getD (X.size - 1 - k) 0)).toList =
        pref ++ X.toList.reverse.take (k + 1) := by
      rw [Array.toList_push, hacc, List.append_assoc,
        List.take_succ_eq_append_getElem (by rw [List.length_reverse, Array.length_toList]; omega)]
      congr 2; congr 1
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem_reverse, Array.getElem_toList]
      congr 1
    have hsub := ih (k + 1) (acc.push (X.getD (X.size - 1 - k) 0)) (by omega) hacc'
    exact ⟨hsub.1, by omega⟩

/-! ## LCP composition lemmas and `centerRadiusT_spec` -/

private theorem lcpLen_append_left_eq_of_lt {u1 u2 v : List ℕ}
    (hlt : List.lcpLen u1 v < u1.length) :
    List.lcpLen (u1 ++ u2) v = List.lcpLen u1 v := by
  have h1 : List.lcpLen u1 v ≤ List.lcpLen (u1 ++ u2) v := by
    have h := List.le_lcpLen_iff.mp (le_rfl : List.lcpLen u1 v ≤ List.lcpLen u1 v)
    rw [List.le_lcpLen_iff]
    exact ⟨by simp; omega, h.2.1, by rw [List.take_append_of_le_length h.1]; exact h.2.2⟩
  have h2 : List.lcpLen (u1 ++ u2) v ≤ List.lcpLen u1 v := by
    by_contra hgt
    have hle : List.lcpLen u1 v + 1 ≤ List.lcpLen (u1 ++ u2) v := by omega
    have h := List.le_lcpLen_iff.mp hle
    have hlt_u1 : List.lcpLen u1 v + 1 ≤ u1.length := by omega
    rw [List.take_append_of_le_length hlt_u1] at h
    have := List.le_lcpLen_iff.mpr ⟨hlt_u1, h.2.1, h.2.2⟩
    omega
  exact Nat.le_antisymm h2 h1

private theorem lcpLen_append_left_eq_add {u1 u2 v : List ℕ}
    (hfull : List.lcpLen u1 v = u1.length) :
    List.lcpLen (u1 ++ u2) v = u1.length + List.lcpLen u2 (v.drop u1.length) := by
  have hle : u1.length ≤ List.lcpLen (u1 ++ u2) v := by
    have h := List.le_lcpLen_iff.mp (hfull.symm.le : u1.length ≤ List.lcpLen u1 v)
    rw [List.le_lcpLen_iff]
    exact ⟨by simp, h.2.1, by rw [List.take_append_of_le_length le_rfl]; exact h.2.2⟩
  have hstep := List.lcpLen_eq_add_lcpLen_drop (u := u1 ++ u2) (v := v) hle
  rwa [List.drop_left] at hstep

private theorem lcpLen_min_prefix_eq {a b c : List ℕ} {m : ℕ}
    (hm_a : m ≤ a.length) :
    min (List.lcpLen (a ++ b) c) m = min (List.lcpLen a c) m := by
  apply Nat.le_antisymm
  · rw [Nat.le_min]
    refine ⟨?_, Nat.min_le_right _ _⟩
    have h := List.le_lcpLen_iff.mp (Nat.min_le_left (List.lcpLen (a ++ b) c) m)
    rw [List.le_lcpLen_iff]
    refine ⟨by omega, h.2.1, ?_⟩
    have := h.2.2
    rw [List.take_append_of_le_length (by omega)] at this
    exact this
  · rw [Nat.le_min]
    refine ⟨?_, Nat.min_le_right _ _⟩
    have h := List.le_lcpLen_iff.mp (Nat.min_le_left (List.lcpLen a c) m)
    rw [List.le_lcpLen_iff]
    refine ⟨by simp; omega, h.2.1, ?_⟩
    rw [List.take_append_of_le_length (by omega)]
    exact h.2.2

private theorem lcpLen_take_left_eq {u v : List ℕ} {m : ℕ} (hm : v.length ≤ m) :
    List.lcpLen (u.take m) v = List.lcpLen u v := by
  have h1 : ∀ k, k ≤ List.lcpLen (u.take m) v ↔ k ≤ List.lcpLen u v := by
    intro k
    rw [List.le_lcpLen_iff, List.le_lcpLen_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [List.length_take] at h1
      rw [List.take_take, Nat.min_eq_left (by omega)] at h3
      exact ⟨by omega, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hkm : k ≤ m := by omega
      rw [List.length_take, List.take_take, Nat.min_eq_left hkm]
      exact ⟨by omega, h2, h3⟩
  exact Nat.le_antisymm ((h1 _).mp le_rfl) ((h1 _).mpr le_rfl)

private theorem centerRadiusT_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    {p_b p_e : ℕ} (hpb : p_b ≤ p_e) (hpe : p_e ≤ T.size) (X : Array ℕ)
    {radX zL zR : Array ℕ}
    (hrad : radX = manacher X)
    (hzL : ∀ j < min p_b X.size + X.size,
      zL.getD j 0 = List.lcpLen
        (((T.toList.take p_b).reverse.take (min p_b X.size)) ++ X.toList)
        ((((T.toList.take p_b).reverse.take (min p_b X.size)) ++ X.toList).drop j))
    (hzR : ∀ j < min (T.size - p_e) X.size + X.size,
      zR.getD j 0 = List.lcpLen
        (((T.toList.drop p_e).take (min (T.size - p_e) X.size)) ++ X.toList.reverse)
        ((((T.toList.drop p_e).take (min (T.size - p_e) X.size)) ++ X.toList.reverse).drop j))
    {c : ℕ} (hc : c ≤ 2 * X.size) :
    let T' := T.toList.take p_b ++ X.toList ++ T.toList.drop p_e
    (centerRadiusT lce p_b p_e X.size (min p_b X.size) (min (T.size - p_e) X.size)
        radX zL zR c).ret = radius T' (2 * p_b + c) ∧
    (centerRadiusT lce p_b p_e X.size (min p_b X.size) (min (T.size - p_e) X.size)
        radX zL zR c).time ≤ 24 := by
  dsimp only
  set T' := T.toList.take p_b ++ X.toList ++ T.toList.drop p_e
  set ell := X.size
  set pL := min p_b ell
  set pR := min (T.size - p_e) ell
  set aX := c / 2
  set bX := (c + 1) / 2
  have hT'_len : T'.length = p_b + ell + (T.size - p_e) := by
    dsimp only [T']
    rw [List.length_append, List.length_append, List.length_take, List.length_drop,
      Array.length_toList, Array.length_toList]; omega
  have hrad_c : radius T' (2 * p_b + c) =
      List.lcpLen ((X.toList.take aX).reverse ++ (T.toList.take p_b).reverse)
        (X.toList.drop bX ++ T.toList.drop p_e) := by
    rw [radius_eq_lcpLen T' (by omega)]
    have hdiv1 : (2 * p_b + c) / 2 = p_b + aX := by omega
    have hdiv2 : (2 * p_b + c + 1) / 2 = p_b + bX := by omega
    rw [hdiv1, hdiv2]
    have hlen_pb : (T.toList.take p_b).length = p_b := by
      rw [List.length_take, Array.length_toList]; omega
    have htake : (T'.take (p_b + aX)).reverse =
        (X.toList.take aX).reverse ++ (T.toList.take p_b).reverse := by
      dsimp only [T']
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by rw [hlen_pb]; omega),
        hlen_pb, show p_b + aX - p_b = aX by omega,
        List.take_append_of_le_length (by rw [Array.length_toList]; omega), List.reverse_append]
    have hdrop : T'.drop (p_b + bX) = X.toList.drop bX ++ T.toList.drop p_e := by
      dsimp only [T']
      rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by rw [hlen_pb]; omega),
        List.nil_append, hlen_pb, show p_b + bX - p_b = bX by omega,
        List.drop_append_of_le_length (by rw [Array.length_toList]; omega)]
    rw [htake, hdrop]
  have hhX_val : radX.getD c 0 = List.lcpLen (X.toList.take aX).reverse (X.toList.drop bX) := by
    rw [hrad, getD_manacher, radius_eq_lcpLen X.toList (by rw [Array.length_toList]; exact hc)]
  set hX := radX.getD c 0
  have hhX_le_a : hX ≤ aX := by
    rw [hhX_val]
    have := List.lcpLen_le_length_left (X.toList.take aX).reverse (X.toList.drop bX)
    rw [List.length_reverse, List.length_take, Array.length_toList] at this; omega
  have hhX_le_b : hX ≤ ell - bX := by
    rw [hhX_val]
    have := List.lcpLen_le_length_right (X.toList.take aX).reverse (X.toList.drop bX)
    rw [List.length_drop, Array.length_toList] at this; omega
  have hlen_aX : (X.toList.take aX).reverse.length = aX := by
    rw [List.length_reverse, List.length_take, Array.length_toList]; omega
  have hlen_bX : (X.toList.drop bX).length = ell - bX := by
    rw [List.length_drop, Array.length_toList]
  have hstepX : List.lcpLen ((X.toList.take aX).reverse ++ (T.toList.take p_b).reverse)
      (X.toList.drop bX ++ T.toList.drop p_e) =
      hX + List.lcpLen (((X.toList.take aX).reverse ++ (T.toList.take p_b).reverse).drop hX)
        ((X.toList.drop bX ++ T.toList.drop p_e).drop hX) := by
    have hle : hX ≤ List.lcpLen ((X.toList.take aX).reverse ++ (T.toList.take p_b).reverse)
        (X.toList.drop bX ++ T.toList.drop p_e) := by
      have h := List.le_lcpLen_iff.mp (hhX_val.le : hX ≤
        List.lcpLen (X.toList.take aX).reverse (X.toList.drop bX))
      rw [List.le_lcpLen_iff]
      exact ⟨by simp [hlen_aX]; omega, by simp [hlen_bX]; omega, by
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        exact h.2.2⟩
    exact List.lcpLen_eq_add_lcpLen_drop hle
  unfold centerRadiusT
  simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
    show (default : ℕ) = 0 from rfl]
  rw [show c / 2 = aX from rfl, show (c + 1) / 2 = bX from rfl,
    show radX.getD c 0 = hX from rfl]
  rw [hrad_c, hstepX]
  by_cases hc1 : hX < aX ∧ hX < ell - bX
  · simp only [hc1.1, hc1.2, and_self, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨?_, by omega⟩
    have hlt1 : List.lcpLen (X.toList.take aX).reverse (X.toList.drop bX) <
        (X.toList.take aX).reverse.length := by omega
    have hlt2 : List.lcpLen (X.toList.take aX).reverse (X.toList.drop bX) <
        (X.toList.drop bX).length := by omega
    have h1 := lcpLen_append_left_eq_of_lt (u2 := (T.toList.take p_b).reverse) hlt1
    have h2 := lcpLen_append_left_eq_of_lt (u2 := T.toList.drop p_e)
      (by rw [List.lcpLen_comm, h1]; exact hlt2)
    rw [List.lcpLen_comm] at h2
    rw [← hstepX, h2, List.lcpLen_comm, h1, ← hhX_val]
  · simp only [hc1, ↓reduceIte]
    by_cases hc2 : hX = aX ∧ hX = ell - bX
    · simp only [show (hX = aX ∧ hX = ell - bX) ↔ True from iff_true_intro hc2, ↓reduceIte,
        TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure]
      have hout := hlce.2.2.2.2.2 p_b p_e
      rw [hout.1, outLCE_eq,
        List.drop_left' (by omega : (X.toList.take aX).reverse.length = hX),
        List.drop_left' (by omega : (X.toList.drop bX).length = hX)]
      exact ⟨rfl, by have := hout.2; omega⟩
    · simp only [hc2, ↓reduceIte]
      by_cases hc3 : hX = aX
      · simp only [hc3, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
          show (default : ℕ) = 0 from rfl]
        have hdropL : ((X.toList.take aX).reverse ++ (T.toList.take p_b).reverse).drop aX =
            (T.toList.take p_b).reverse := List.drop_left' hlen_aX
        have hdropR : (X.toList.drop bX ++ T.toList.drop p_e).drop aX =
            X.toList.drop (bX + aX) ++ T.toList.drop p_e := by
          rw [List.drop_append_of_le_length (by omega), List.drop_drop]
        rw [hdropL, hdropR]
        set u := bX + aX
        set rem := ell - u
        have hu_lt : u < ell := by omega
        have hrem_pos : 1 ≤ rem := by omega
        have hlen_pL : ((T.toList.take p_b).reverse.take pL).length = pL := by
          rw [List.length_take, List.length_reverse, List.length_take, Array.length_toList]; omega
        have hz_eq := hzL (pL + u) (by omega)
        rw [List.drop_append, hlen_pL, List.drop_of_length_le (by rw [hlen_pL]; omega),
          List.nil_append, show pL + u - pL = u by omega] at hz_eq
        have hmin_eq : min (zL.getD (pL + u) 0) (min pL rem) =
            List.lcpLen (T.toList.take p_b).reverse (X.toList.drop u) := by
          rw [hz_eq]
          have hlen_Xu : (X.toList.drop u).length = rem := by
            rw [List.length_drop, Array.length_toList]
          have h1 := lcpLen_min_prefix_eq (a := (T.toList.take p_b).reverse.take pL) (b := X.toList)
            (c := X.toList.drop u) (m := min pL rem) (by rw [hlen_pL]; exact Nat.min_le_left _ _)
          rw [h1]
          have h2 : List.lcpLen ((T.toList.take p_b).reverse.take pL) (X.toList.drop u) ≤
              min pL rem := by
            have ha := List.lcpLen_le_length_left
              ((T.toList.take p_b).reverse.take pL) (X.toList.drop u)
            have hb := List.lcpLen_le_length_right
              ((T.toList.take p_b).reverse.take pL) (X.toList.drop u)
            rw [hlen_pL] at ha; rw [hlen_Xu] at hb; omega
          rw [Nat.min_eq_left h2]
          by_cases hpb_ell : p_b ≤ ell
          · have hpL_eq : pL = p_b := Nat.min_eq_left hpb_ell
            have hrev_len : (T.toList.take p_b).reverse.length ≤ p_b := by
              rw [List.length_reverse, List.length_take, Array.length_toList]; omega
            rw [hpL_eq, List.take_of_length_le hrev_len]
          · have hpL_eq : pL = ell := Nat.min_eq_right (by omega)
            rw [hpL_eq]
            exact lcpLen_take_left_eq (by rw [hlen_Xu]; omega)
        set l1 := min (zL.getD (pL + u) 0) (min pL rem)
        by_cases hl1_lt : l1 < rem
        · simp only [hl1_lt, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
          refine ⟨?_, by omega⟩
          have hl1_lt' : List.lcpLen (X.toList.drop u) (T.toList.take p_b).reverse <
              (X.toList.drop u).length := by
            rw [List.lcpLen_comm, ← hmin_eq, List.length_drop, Array.length_toList]
            exact hl1_lt
          rw [List.lcpLen_comm (T.toList.take p_b).reverse,
            lcpLen_append_left_eq_of_lt hl1_lt', List.lcpLen_comm, ← hmin_eq]
        · simp only [hl1_lt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
            TimeM.ret_pure, TimeM.time_pure]
          have hl1_eq : List.lcpLen (X.toList.drop u) (T.toList.take p_b).reverse =
              (X.toList.drop u).length := by
            rw [List.lcpLen_comm, ← hmin_eq, List.length_drop, Array.length_toList]
            have : l1 ≤ rem := by dsimp only [l1]; omega
            omega
          have hout := hlce.2.2.2.2.2 (p_b - rem) p_e
          rw [hout.1, outLCE_eq]
          rw [List.lcpLen_comm (T.toList.take p_b).reverse, lcpLen_append_left_eq_add hl1_eq,
            List.length_drop, Array.length_toList, List.lcpLen_comm]
          have hrev_drop : (T.toList.take p_b).reverse.drop rem =
              (T.toList.take (p_b - rem)).reverse := by
            rw [List.drop_reverse, List.length_take, Array.length_toList,
              Nat.min_eq_left (by omega : p_b ≤ T.size), List.take_take,
              Nat.min_eq_left (by omega)]
          rw [hrev_drop, Nat.add_assoc]
          exact ⟨rfl, by have := hout.2; omega⟩
      · simp only [hc3, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
          show (default : ℕ) = 0 from rfl]
        have hhX_eq_b : hX = ell - bX := by omega
        have hdropR : (X.toList.drop bX ++ T.toList.drop p_e).drop hX = T.toList.drop p_e := by
          rw [hhX_eq_b]; exact List.drop_left' hlen_bX
        set rem := aX - hX
        set v := ell - rem
        have hrem_pos : 1 ≤ rem := by omega
        have hdropL : ((X.toList.take aX).reverse ++ (T.toList.take p_b).reverse).drop hX =
            X.toList.reverse.drop v ++ (T.toList.take p_b).reverse := by
          rw [List.drop_append_of_le_length (by omega)]
          congr 1
          rw [List.drop_reverse, List.drop_reverse, List.length_take, Array.length_toList,
            Nat.min_eq_left (by omega : aX ≤ ell),
            List.take_take, Nat.min_eq_left (by omega : aX - hX ≤ aX),
            show ell - v = aX - hX by omega]
        rw [hdropL, hdropR]
        have hlen_pR : ((T.toList.drop p_e).take pR).length = pR := by
          rw [List.length_take, List.length_drop, Array.length_toList]; omega
        have hz_eq := hzR (pR + v) (by omega)
        rw [List.drop_append, hlen_pR,
          List.drop_of_length_le (l := (T.toList.drop p_e).take pR) (by rw [hlen_pR]; omega),
          List.nil_append, show pR + v - pR = v by omega] at hz_eq
        have hlen_Xv : (X.toList.reverse.drop v).length = rem := by
          rw [List.length_drop, List.length_reverse, Array.length_toList]; omega
        have hmin_eq : min (zR.getD (pR + v) 0) (min pR rem) =
            List.lcpLen (T.toList.drop p_e) (X.toList.reverse.drop v) := by
          rw [hz_eq]
          have h1 := lcpLen_min_prefix_eq (a := (T.toList.drop p_e).take pR)
            (b := X.toList.reverse) (c := X.toList.reverse.drop v) (m := min pR rem)
            (by rw [hlen_pR]; exact Nat.min_le_left _ _)
          rw [h1]
          have h2 : List.lcpLen ((T.toList.drop p_e).take pR) (X.toList.reverse.drop v) ≤
              min pR rem := by
            have ha := List.lcpLen_le_length_left
              ((T.toList.drop p_e).take pR) (X.toList.reverse.drop v)
            have hb := List.lcpLen_le_length_right
              ((T.toList.drop p_e).take pR) (X.toList.reverse.drop v)
            rw [hlen_pR] at ha; rw [hlen_Xv] at hb; omega
          rw [Nat.min_eq_left h2]
          by_cases hrem_T : T.size - p_e ≤ ell
          · have hpR_eq : pR = T.size - p_e := Nat.min_eq_left hrem_T
            rw [hpR_eq, List.take_of_length_le (by rw [List.length_drop, Array.length_toList])]
          · have hpR_eq : pR = ell := Nat.min_eq_right (by omega)
            rw [hpR_eq]
            exact lcpLen_take_left_eq (by rw [hlen_Xv]; omega)
        set l2 := min (zR.getD (pR + v) 0) (min pR rem)
        by_cases hl2_lt : l2 < rem
        · simp only [hl2_lt, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
          refine ⟨?_, by omega⟩
          have hl2_lt' : List.lcpLen (X.toList.reverse.drop v) (T.toList.drop p_e) <
              (X.toList.reverse.drop v).length := by
            rw [List.lcpLen_comm, ← hmin_eq, hlen_Xv]
            exact hl2_lt
          rw [lcpLen_append_left_eq_of_lt hl2_lt', List.lcpLen_comm, ← hmin_eq]
        · simp only [hl2_lt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
            TimeM.ret_pure, TimeM.time_pure]
          have hl2_eq : List.lcpLen (X.toList.reverse.drop v) (T.toList.drop p_e) =
              (X.toList.reverse.drop v).length := by
            rw [List.lcpLen_comm, ← hmin_eq, hlen_Xv]
            have : l2 ≤ rem := by dsimp only [l2]; omega
            omega
          have hout := hlce.2.2.2.2.2 p_b (p_e + rem)
          rw [hout.1, outLCE_eq]
          rw [lcpLen_append_left_eq_add hl2_eq, hlen_Xv, List.drop_drop, Nat.add_assoc]
          exact ⟨rfl, by have := hout.2; omega⟩

private theorem blockCenterLoopAux_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    {p_b p_e : ℕ} (hpb : p_b ≤ p_e) (hpe : p_e ≤ T.size) (X : Array ℕ)
    {radX zL zR : Array ℕ}
    (hrad : radX = manacher X)
    (hzL : ∀ j < min p_b X.size + X.size,
      zL.getD j 0 = List.lcpLen
        (((T.toList.take p_b).reverse.take (min p_b X.size)) ++ X.toList)
        ((((T.toList.take p_b).reverse.take (min p_b X.size)) ++ X.toList).drop j))
    (hzR : ∀ j < min (T.size - p_e) X.size + X.size,
      zR.getD j 0 = List.lcpLen
        (((T.toList.drop p_e).take (min (T.size - p_e) X.size)) ++ X.toList.reverse)
        ((((T.toList.drop p_e).take (min (T.size - p_e) X.size)) ++ X.toList.reverse).drop j)) :
    let T' := T.toList.take p_b ++ X.toList ++ T.toList.drop p_e
    ∀ fuel c best,
      c + fuel = 2 * X.size + 1 →
      (∀ t < c, 2 * radius T' (2 * p_b + t) + t % 2 ≤ best) →
      (best = 0 ∨ ∃ t < c, best = 2 * radius T' (2 * p_b + t) + t % 2) →
      let res := (blockCenterLoopAux lce p_b p_e X.size (min p_b X.size)
        (min (T.size - p_e) X.size) radX zL zR c fuel best).ret
      (∀ t ≤ 2 * X.size, 2 * radius T' (2 * p_b + t) + t % 2 ≤ res) ∧
      (∃ t ≤ 2 * X.size, res = 2 * radius T' (2 * p_b + t) + t % 2) ∧
      (blockCenterLoopAux lce p_b p_e X.size (min p_b X.size)
        (min (T.size - p_e) X.size) radX zL zR c fuel best).time ≤ 24 * fuel := by
  dsimp only
  set T' := T.toList.take p_b ++ X.toList ++ T.toList.drop p_e
  intro fuel
  induction fuel with
  | zero =>
    intro c best hcf hge hex
    have hc : c = 2 * X.size + 1 := by omega
    subst hc
    simp only [blockCenterLoopAux, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨fun t ht => hge t (by omega), ?_, Nat.zero_le _⟩
    rcases hex with rfl | ⟨t, ht, hbe⟩
    · exact ⟨0, Nat.zero_le _, by have := hge 0 (by omega); omega⟩
    · exact ⟨t, by omega, hbe⟩
  | succ fuel ih =>
    intro c best hcf hge hex
    have hc_le : c ≤ 2 * X.size := by omega
    have hcr := centerRadiusT_spec hlce hpb hpe X hrad hzL hzR hc_le
    dsimp only at hcr
    simp only [blockCenterLoopAux, TimeM.ret_bind, TimeM.time_bind]
    rw [hcr.1]
    set cur := 2 * radius T' (2 * p_b + c) + c % 2
    have hge' : ∀ t < c + 1, 2 * radius T' (2 * p_b + t) + t % 2 ≤ max best cur := by
      intro t ht
      by_cases htc : t = c
      · subst htc; exact Nat.le_max_right _ _
      · exact (hge t (by omega)).trans (Nat.le_max_left _ _)
    have hex' : max best cur = 0 ∨
      ∃ t < c + 1, max best cur = 2 * radius T' (2 * p_b + t) + t % 2 := by
      by_cases hbc : best ≤ cur
      · rw [Nat.max_eq_right hbc]; exact Or.inr ⟨c, by omega, rfl⟩
      · rw [Nat.max_eq_left (by omega)]
        rcases hex with h0 | ⟨t, ht, hbe⟩
        · exact Or.inl h0
        · exact Or.inr ⟨t, by omega, hbe⟩
    have hsub := ih (c + 1) (max best cur) (by omega) hge' hex'
    exact ⟨hsub.1, hsub.2.1, by have := hcr.2; have := hsub.2.2; omega⟩

/-- **Case-C Block-Centered Palindromes Specification**: `blockCenteredMaxPalT T lce p_b p_e X`
returns the exact maximum length of all palindromes in `T' = T[0..p_b) ++ X ++ T[p_e..n)` whose
center `c'` satisfies `2 * p_b ≤ c' ≤ 2 * (p_b + |X|)` in `≤ 95 * |X| + 40` time (`O(|X|)`). -/
theorem blockCenteredMaxPalT_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    {p_b p_e : ℕ} (hpb : p_b ≤ p_e) (hpe : p_e ≤ T.size) (X : Array ℕ) :
    let T' := T.toList.take p_b ++ X.toList ++ T.toList.drop p_e
    let res := (blockCenteredMaxPalT T lce p_b p_e X).ret
    (∀ c', 2 * p_b ≤ c' → c' ≤ 2 * (p_b + X.size) → 2 * radius T' c' + c' % 2 ≤ res) ∧
    (∃ c', 2 * p_b ≤ c' ∧ c' ≤ 2 * (p_b + X.size) ∧ res = 2 * radius T' c' + c' % 2) ∧
    (blockCenteredMaxPalT T lce p_b p_e X).time ≤ 95 * X.size + 40 := by
  dsimp only
  set T' := T.toList.take p_b ++ X.toList ++ T.toList.drop p_e
  set ell := X.size
  set pL := min p_b ell
  set pR := min (T.size - p_e) ell
  have hman := manacherT_spec X
  have hsL0 := pushRevSliceAux_spec T p_b pL (Nat.min_le_left _ _) (by omega) pL 0 #[]
    (by omega) (by simp)
  have hsL := pushArrFwdAux_spec X ((T.toList.take p_b).reverse.take pL) ell 0
    (pushRevSliceAux T p_b 0 pL #[]).ret (by omega) (by rw [hsL0.1]; simp)
  set sL := (pushArrFwdAux X 0 ell (pushRevSliceAux T p_b 0 pL #[]).ret).ret
  have hsL_sz : sL.size = pL + ell := by
    rw [← Array.length_toList, hsL.1, List.length_append, List.length_take, List.length_reverse,
      List.length_take, Array.length_toList, Array.length_toList]; omega
  have hzL := computeZArrayT_spec sL
  dsimp only at hzL
  have hsR0 := pushFwdSliceAux_spec T p_e pR (by omega) pR 0 #[] (by omega) (by simp)
  have hsR := pushArrRevAux_spec X ((T.toList.drop p_e).take pR) ell 0
    (pushFwdSliceAux T p_e 0 pR #[]).ret (by omega) (by rw [hsR0.1]; simp)
  set sR := (pushArrRevAux X 0 ell (pushFwdSliceAux T p_e 0 pR #[]).ret).ret
  have hsR_sz : sR.size = pR + ell := by
    rw [← Array.length_toList, hsR.1, List.length_append, List.length_take, List.length_drop,
      List.length_reverse, Array.length_toList, Array.length_toList]; omega
  have hzR := computeZArrayT_spec sR
  dsimp only at hzR
  have hzL_prop : ∀ j < pL + ell,
      (computeZArrayT sL).ret.getD j 0 = List.lcpLen
        (((T.toList.take p_b).reverse.take pL) ++ X.toList)
        ((((T.toList.take p_b).reverse.take pL) ++ X.toList).drop j) := by
    intro j hj; rw [← hsL.1]; exact hzL.2.1 j (by rw [hsL_sz]; exact hj)
  have hzR_prop : ∀ j < pR + ell,
      (computeZArrayT sR).ret.getD j 0 = List.lcpLen
        (((T.toList.drop p_e).take pR) ++ X.toList.reverse)
        ((((T.toList.drop p_e).take pR) ++ X.toList.reverse).drop j) := by
    intro j hj; rw [← hsR.1]; exact hzR.2.1 j (by rw [hsR_sz]; exact hj)
  have hloop := blockCenterLoopAux_spec hlce hpb hpe X hman.1 hzL_prop hzR_prop
    (2 * ell + 1) 0 0 (by omega) (fun _ ht => by omega) (Or.inl rfl)
  dsimp only at hloop
  unfold blockCenteredMaxPalT
  simp only [TimeM.ret_bind, TimeM.time_bind]
  refine ⟨?_, ?_, ?_⟩
  · intro c' h1 h2
    have hmod : (2 * p_b + (c' - 2 * p_b)) % 2 = (c' - 2 * p_b) % 2 := by omega
    have h3 := hloop.1 (c' - 2 * p_b) (by omega)
    rw [show 2 * p_b + (c' - 2 * p_b) = c' by omega] at h3 hmod
    rw [hmod]; exact h3
  · obtain ⟨t, ht, hteq⟩ := hloop.2.1
    refine ⟨2 * p_b + t, by omega, by omega, ?_⟩
    rw [show (2 * p_b + t) % 2 = t % 2 by omega]; exact hteq
  · have ht1 := hman.2
    have ht2 := hsL0.2; have ht3 := hsL.2; have ht4 := hzL.2.2
    have ht5 := hsR0.2; have ht6 := hsR.2; have ht7 := hzR.2.2
    have ht8 := hloop.2.2
    rw [hsL_sz] at ht4; rw [hsR_sz] at ht7
    have hpL_le : pL ≤ ell := Nat.min_le_right _ _
    have hpR_le : pR ≤ ell := Nat.min_le_right _ _
    dsimp only [sL, sR, pL, pR, ell] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 hpL_le hpR_le ⊢
    omega

end

end Papers.arxiv_1901_10722

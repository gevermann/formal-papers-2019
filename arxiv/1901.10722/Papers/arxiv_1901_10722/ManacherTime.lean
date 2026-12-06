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

public import Papers.arxiv_1901_10722.Defs
public import CslibFrontier.Algorithms.Lean.Palindrome.Manacher
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

/-!
# Linear-Time Manacher, Endpoint Grouping, and $O(1)$ Unchanged/Shortened Palindrome Table

Provides `TimeM`-charged linear-time implementations of:
1. `manacherT`: Manacher's all-centers maximal palindrome radius algorithm (`≤ 10 * n + 4` time),
   proven identical to `Cslib.Algorithms.Lean.Palindrome.manacher`.
2. `buildMaxPalEndsT` and `buildAllPalGroupsT`: single-pass $O(n)$-time construction of
   `maxPalEnd T i` and `palGroups T i` for all `0 ≤ i ≤ |T|`.
3. `UnchangedPalTable` / `buildUnchangedPalTableT` / `longestPalPrefT`: $O(n)$-time and space
   table answering `(longestPalindrome (T.take p)).length` in $O(1)$ (`≤ 2`) time for any `p ≤ |T|`.

## Main definitions

- `manacherT`: `TimeM`-charged Manacher's algorithm.
- `buildMaxPalEndsT`, `buildAllPalGroupsT`: linear-time maximal palindrome grouping across all end
  positions.
- `UnchangedPalTable`, `buildUnchangedPalTableT`, `longestPalPrefT`: $O(1)$-query prefix longest
  palindrome table.

## Main results

- `manacherT_spec`: exactness and `≤ 10 * w.size + 4` time bound.
- `buildMaxPalEndsT_spec`, `buildAllPalGroupsT_spec`: exactness and linear time/space bounds.
- `buildUnchangedPalTableT_spec`: exact `(longestPalindrome (T.toList.take p)).length` in `≤ 2`
  time.
-/

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Palindrome

public section

private theorem manArrGetD_set_eq {α : Type*} (a : Array α) (i : ℕ) (v d : α)
    (hi : i < a.size) : (a.setIfInBounds i v).getD i d = v := by
  simp [Array.getD, Array.size_setIfInBounds, hi, Array.getElem_setIfInBounds_self]

private theorem manArrGetD_set_ne {α : Type*} (a : Array α) (i j : ℕ) (v d : α)
    (hne : j ≠ i) : (a.setIfInBounds i v).getD j d = a.getD j d := by
  by_cases hj : j < a.size
  · simp [Array.getD, Array.size_setIfInBounds, hj,
      Array.getElem_setIfInBounds_ne (h := Ne.symm hne)]
  · simp [Array.getD, Array.size_setIfInBounds, hj]

private theorem extract_isInfix_of_le {α : Type*} (L : List α) {a b : ℕ} (hab : a ≤ b) :
    L.extract a b <:+: L := by
  rw [List.extract_eq_take_drop]
  refine ⟨L.take a, L.drop b, ?_⟩
  have h1 : L.take a ++ (L.drop a).take (b - a) = L.take b := by
    rw [← List.take_add, Nat.add_sub_of_le hab]
  rw [h1, List.take_append_drop]

private theorem length_extract_eq {α : Type*} (L : List α) (a b : ℕ) :
    (L.extract a b).length = min b L.length - a := by
  rw [List.extract_eq_take_drop, List.length_take, List.length_drop]
  omega

/-! ## `TimeM`-charged Manacher's Algorithm -/

private def extendT (w : Array ℕ) : ℕ → ℕ → TimeM ℕ ℕ
  | 0, _ => pure 0
  | l + 1, r =>
    if r < w.size && l < w.size then do
      let a ← arrGetT w l
      let b ← arrGetT w r
      if a = b then do
        let e ← extendT w l (r + 1)
        pure (e + 1)
      else pure 0
    else pure 0

private theorem extendT_spec (w : Array ℕ) :
    ∀ l r, (extendT w l r).ret = extend w l r ∧ (extendT w l r).time ≤ 2 * extend w l r + 2 := by
  intro l
  induction l with
  | zero =>
    intro r
    simp [extendT, extend]
  | succ l ih =>
    intro r
    unfold extendT extend
    by_cases hbd : r < w.size ∧ l < w.size
    · simp only [hbd.1, hbd.2, decide_true, Bool.and_self, ↓reduceIte, and_self,
        TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        show (default : ℕ) = 0 from rfl]
      have ha : w.getD l 0 = w[l]'hbd.2 := by simp [Array.getD, hbd.2]
      have hb : w.getD r 0 = w[r]'hbd.1 := by simp [Array.getD, hbd.1]
      rw [ha, hb]
      by_cases heq : w[l]'hbd.2 = w[r]'hbd.1
      · simp only [heq, ↓reduceIte, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind,
          TimeM.ret_pure, TimeM.time_pure]
        have hsub := ih (r + 1)
        exact ⟨by rw [hsub.1], by omega⟩
      · simp only [heq, ↓reduceIte, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
        exact ⟨trivial, by omega⟩
    · have hcond : (decide (r < w.size) && decide (l < w.size)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hbd, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨rfl, by omega⟩

private def manacherStepT (w : Array ℕ) (c C R : ℕ) (rad : Array ℕ) :
    TimeM ℕ (ℕ × ℕ × Array ℕ) := do
  let m ← arrGetT rad (2 * C - c)
  let b := R - (c + 1) / 2
  if m < b then do
    let rad' ← arrPushT rad m
    pure (C, R, rad')
  else do
    let e ← extendT w (c / 2 - b) ((c + 1) / 2 + b)
    let rad' ← arrPushT rad (b + e)
    pure (c, (c + 1) / 2 + b + e, rad')

private def manacherLoopT (w : Array ℕ) :
    ℕ → ℕ → ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, _, _, _, rad => pure rad
  | fuel + 1, c, C, R, rad => do
    let (C', R', rad') ← manacherStepT w c C R rad
    manacherLoopT w fuel (c + 1) C' R' rad'

/-- **Linear-Time Manacher's Algorithm in `TimeM`**: computes all `2 * w.size + 1` maximal
palindromic radii in `≤ 10 * w.size + 4` time. -/
def manacherT (w : Array ℕ) : TimeM ℕ (Array ℕ) := do
  let rad0 ← arrPushT #[] 0
  manacherLoopT w (2 * w.size) 1 0 0 rad0

private theorem manacherLoopT_spec (w : Array ℕ) :
    ∀ fuel c C R (rad : Array ℕ),
      c + fuel = 2 * w.size + 1 →
      rad.size = c →
      (∀ i (hi : i < rad.size), rad[i] = radius w.toList i) →
      C < c →
      R = (C + 1) / 2 + radius w.toList C →
      (manacherLoopT w fuel c C R rad).ret =
        Array.ofFn (n := 2 * w.size + 1) (radius w.toList ·) ∧
      (manacherLoopT w fuel c C R rad).time + 2 * R ≤ 4 * fuel + 2 * w.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro c C R rad hc hsize hrad hCc hR
    simp only [manacherLoopT, TimeM.ret_pure, TimeM.time_pure]
    have hRn : R ≤ w.size := by
      rw [hR]
      have := add_radius_le_length w.toList (c := C) (by simp only [Array.length_toList]; omega)
      simpa only [Array.length_toList] using this
    refine ⟨?_, by omega⟩
    apply Array.ext (by simp only [Array.size_ofFn]; omega)
    intro i h1 h2
    rw [hrad i h1, Array.getElem_ofFn]
  | succ fuel ih =>
    intro c C R rad hc hsize hrad hCc hR
    have hRn : R ≤ w.toList.length := by
      rw [hR]; exact add_radius_le_length _ (by simp only [Array.length_toList]; omega)
    have hmirror := min_radius_mirror (w := w.toList) (c := c) (by omega) hR hRn
    have hm : rad.getD (2 * C - c) 0 = radius w.toList (2 * C - c) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        hrad]
    have hpush {v : ℕ} (hv : v = radius w.toList c) :
        ∀ i (hi : i < (rad.push v).size), (rad.push v)[i] = radius w.toList i := by
      intro i hi
      rw [Array.getElem_push]
      split_ifs with hi'
      · exact hrad i hi'
      · simp only [Array.size_push] at hi
        rw [show i = c by omega, hv]
    unfold manacherLoopT manacherStepT
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    by_cases hlt : rad.getD (2 * C - c) 0 < R - (c + 1) / 2
    · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time,
        TimeM.ret_pure, TimeM.time_pure]
      rw [hm] at hlt ⊢
      have hsub := ih (c + 1) C R (rad.push (radius w.toList (2 * C - c))) (by omega)
        (by simp only [Array.size_push]; omega) (hpush (by omega)) (by omega) hR
      exact ⟨hsub.1, by omega⟩
    · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time,
        TimeM.ret_pure, TimeM.time_pure]
      rw [hm] at hlt
      have hext_s := extendT_spec w (c / 2 - (R - (c + 1) / 2)) ((c + 1) / 2 + (R - (c + 1) / 2))
      rw [hext_s.1]
      have hext := add_extend (w := w) (c := c) (by omega : R - (c + 1) / 2 ≤ radius w.toList c)
      set e := extend w (c / 2 - (R - (c + 1) / 2)) ((c + 1) / 2 + (R - (c + 1) / 2))
      have hsub := ih (c + 1) c ((c + 1) / 2 + (R - (c + 1) / 2) + e)
        (rad.push ((R - (c + 1) / 2) + e)) (by omega)
        (by simp only [Array.size_push]; omega) (hpush hext) (by omega) (by omega)
      refine ⟨hsub.1, ?_⟩
      have ht1 := hext_s.2; have ht2 := hsub.2; omega

/-- **Linear-Time Manacher Specification**: `(manacherT w).ret = manacher w` and runs in
`≤ 10 * w.size + 4` time. -/
theorem manacherT_spec (w : Array ℕ) :
    (manacherT w).ret = manacher w ∧ (manacherT w).time ≤ 10 * w.size + 4 := by
  unfold manacherT
  simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
  have h0 : radius w.toList 0 = 0 := Nat.eq_zero_of_le_zero (radius_le_half w.toList 0)
  have hp : (#[] : Array ℕ).push 0 = #[0] := rfl
  rw [hp]
  have h := manacherLoopT_spec w (2 * w.size) 1 0 0 #[0] (by omega) rfl
    (fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using h0.symm)
    Nat.zero_lt_one (by omega)
  exact ⟨by rw [h.1, manacher_eq], by omega⟩

/-! ## Single-pass $O(n)$ construction of `maxPalEnd` and `palGroups` for all endpoints -/

private def isCenterEnd (T : List ℕ) (i c : ℕ) : Prop :=
  1 ≤ c ∧ c < 2 * T.length ∧ 0 < 2 * radius T c + c % 2 ∧
    (c + 1) / 2 + radius T c = i

private instance instDecidableIsCenterEnd (T : List ℕ) (i c : ℕ) :
    Decidable (isCenterEnd T i c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem isMaxPalEnd_iff_exists_center (T : List ℕ) {i s : ℕ} (hi : i ≤ T.length) :
    IsMaxPalEnd T i s ↔ ∃ c, isCenterEnd T i c ∧ s = 2 * i - c := by
  constructor
  · intro h
    have hs1 := h.1; have hsi := h.2.1
    obtain ⟨_, hrad⟩ := (isMaxPalEnd_iff_radius hs1 hsi hi).mp h
    refine ⟨2 * i - s, ⟨by omega, by omega, ?_, ?_⟩, by omega⟩
    · rw [hrad]; omega
    · rw [hrad]; omega
  · rintro ⟨c, ⟨hc1, hc2, hspos, hrend⟩, rfl⟩
    have hr := radius_le_half T c
    have hsi : 2 * i - c ≤ i := by omega
    have hs1 : 1 ≤ 2 * i - c := by omega
    rw [isMaxPalEnd_iff_radius hs1 hsi hi]
    have hcenter : 2 * i - (2 * i - c) = c := by omega
    have hhalf : (2 * i - c) / 2 = radius T c := by omega
    rw [hcenter, hhalf]
    refine ⟨?_, rfl⟩
    rw [palindrome_extract_iff_le_radius (by omega) hi,
      show i - (2 * i - c) + i = c by omega]
    omega

private def pushEndIfPos (ends : Array (Array ℕ)) (c r : ℕ) : TimeM ℕ (Array (Array ℕ)) :=
  let s := 2 * r + c % 2
  if 0 < s then do
    let i := (c + 1) / 2 + r
    let cur ← arrGetT ends i
    let cur' ← arrPushT cur s
    arrSetT ends i cur'
  else pure ends

private def buildEndsAux (rad : Array ℕ) : ℕ → Array (Array ℕ) → TimeM ℕ (Array (Array ℕ))
  | 0, ends => pure ends
  | c + 1, ends =>
    if c = 0 then pure ends
    else do
      let r ← arrGetT rad c
      let ends' ← pushEndIfPos ends c r
      buildEndsAux rad c ends'

/-- Single-pass $O(n)$ construction of `maxPalEnd T.toList i` for all `0 ≤ i ≤ T.size`. -/
def buildMaxPalEndsT (T rad : Array ℕ) : TimeM ℕ (Array (Array ℕ)) := do
  let ends0 ← arrMkT (T.size + 1) (#[] : Array ℕ)
  buildEndsAux rad (2 * T.size) ends0

private theorem nestedArraySpace_set_push (a : Array (Array ℕ)) (i v : ℕ) (hi : i < a.size) :
    nestedArraySpace (a.setIfInBounds i ((a.getD i #[]).push v)) = nestedArraySpace a + 1 := by
  rw [nestedArraySpace_eq, nestedArraySpace_eq, Array.size_setIfInBounds]
  have hsum : ((a.setIfInBounds i ((a.getD i #[]).push v)).toList.map Array.size).sum =
      (a.toList.map Array.size).sum + 1 := by
    have hlist : (a.setIfInBounds i ((a.getD i #[]).push v)).toList =
        a.toList.set i ((a.getD i #[]).push v) := Array.toList_setIfInBounds
    rw [hlist, List.map_set]
    have hi' : i < (a.toList.map Array.size).length := by simp [hi]
    have hget : (a.toList.map Array.size)[i]'hi' = (a.getD i #[]).size := by
      simp [Array.getD, hi]
    have hsplit := List.take_append_drop i (a.toList.map Array.size)
    have hdrop : (a.toList.map Array.size).drop i =
        (a.getD i #[]).size :: (a.toList.map Array.size).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi', hget]
    have hsum_orig : (a.toList.map Array.size).sum =
        ((a.toList.map Array.size).take i).sum + (a.getD i #[]).size +
          ((a.toList.map Array.size).drop (i + 1)).sum := by
      conv_lhs => rw [← hsplit, hdrop]
      simp only [List.sum_append, List.sum_cons]; omega
    have hset_eq : (a.toList.map Array.size).set i ((a.getD i #[]).push v).size =
        (a.toList.map Array.size).take i ++
          (((a.getD i #[]).size + 1) :: (a.toList.map Array.size).drop (i + 1)) := by
      simp only [List.set_eq_take_append_cons_drop, hi', ↓reduceIte, Array.size_push]
    rw [hset_eq]
    simp only [List.sum_append, List.sum_cons]
    omega
  omega

private theorem buildEndsAux_spec (T rad : Array ℕ) (hrad : rad = manacher T) :
    ∀ k (ends : Array (Array ℕ)), k ≤ 2 * T.size → ends.size = T.size + 1 →
      (∀ i ≤ T.size, (ends.getD i #[]).toList =
        ((List.range' (max 1 k) (2 * T.size - max 1 k)).reverse.filter
          (fun c => decide (isCenterEnd T.toList i c))).map (fun c => 2 * i - c)) →
      let res := (buildEndsAux rad k ends).ret
      res.size = T.size + 1 ∧
      nestedArraySpace res ≤ nestedArraySpace ends + k ∧
      (buildEndsAux rad k ends).time ≤ 4 * k ∧
      ∀ i ≤ T.size, (res.getD i #[]).toList =
        ((List.range' 1 (2 * T.size - 1)).reverse.filter
          (fun c => decide (isCenterEnd T.toList i c))).map (fun c => 2 * i - c) := by
  intro k
  induction k with
  | zero =>
    intro ends _ hsz hinv
    simp only [buildEndsAux, TimeM.ret_pure, TimeM.time_pure,
      Nat.max_eq_left (Nat.zero_le 1)] at hinv ⊢
    exact ⟨hsz, by omega, Nat.zero_le _, hinv⟩
  | succ k ih =>
    intro ends hk hsz hinv
    unfold buildEndsAux
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      have hmax : max 1 1 = 1 := rfl
      rw [hmax] at hinv
      exact ⟨hsz, by omega, Nat.zero_le _, hinv⟩
    · simp only [hk0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
        arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
      have hr_eq : rad.getD k 0 = radius T.toList k := by rw [hrad, getD_manacher]
      rw [hr_eq]
      set r := radius T.toList k
      set s := 2 * r + k % 2
      have hk_lt : k < 2 * T.size := by omega
      have hmax1 : max 1 (k + 1) = k + 1 := by omega
      have hmax2 : max 1 k = k := by omega
      have hrange_step : List.range' k (2 * T.size - k) =
          k :: List.range' (k + 1) (2 * T.size - (k + 1)) := by
        have : 2 * T.size - k = (2 * T.size - (k + 1)) + 1 := by omega
        rw [this, List.range'_succ]
      have hstep_spec : (pushEndIfPos ends k r).ret.size = T.size + 1 ∧
          nestedArraySpace (pushEndIfPos ends k r).ret ≤ nestedArraySpace ends + 1 ∧
          (pushEndIfPos ends k r).time ≤ 3 ∧
          ∀ i ≤ T.size, ((pushEndIfPos ends k r).ret.getD i #[]).toList =
            ((List.range' (max 1 k) (2 * T.size - max 1 k)).reverse.filter
              (fun c => decide (isCenterEnd T.toList i c))).map (fun c => 2 * i - c) := by
        unfold pushEndIfPos
        by_cases hspos : 0 < s
        · have hi_le : (k + 1) / 2 + r ≤ T.size := by
            have := add_radius_le_length T.toList (c := k) (by simp; omega)
            simpa only [Array.length_toList] using this
          simp only [show 0 < 2 * r + k % 2 from hspos, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
            arrGetT_ret, arrGetT_time, arrPushT_ret, arrPushT_time, arrSetT_ret, arrSetT_time,
            show (default : Array ℕ) = #[] from rfl]
          refine ⟨by rw [Array.size_setIfInBounds, hsz], ?_, by omega, ?_⟩
          · rw [nestedArraySpace_set_push ends ((k + 1) / 2 + r) s (by omega)]
          · intro i hi
            rw [hmax2, hrange_step, List.reverse_cons, List.filter_append, List.map_append]
            have hprev := hinv i hi
            rw [hmax1] at hprev
            rw [← hprev]
            by_cases hieq : i = (k + 1) / 2 + r
            · subst hieq
              have hce : isCenterEnd T.toList ((k + 1) / 2 + r) k :=
                ⟨by omega, by simp [hk_lt], hspos, rfl⟩
              have hval : 2 * ((k + 1) / 2 + r) - k = 2 * r + k % 2 := by omega
              rw [manArrGetD_set_eq ends ((k + 1) / 2 + r) _ #[] (by omega), Array.toList_push]
              simp only [List.filter_cons, decide_eq_true hce, ↓reduceIte, List.filter_nil,
                List.map_cons, List.map_nil, hval]
            · have hnce : ¬ isCenterEnd T.toList i k := fun h => hieq h.2.2.2.symm
              rw [manArrGetD_set_ne ends ((k + 1) / 2 + r) i _ #[] hieq]
              simp only [List.filter_cons, decide_eq_false hnce, Bool.false_eq_true, ↓reduceIte,
                List.filter_nil, List.map_nil, List.append_nil]
        · simp only [show ¬ 0 < 2 * r + k % 2 from hspos, ↓reduceIte,
            TimeM.ret_pure, TimeM.time_pure]
          refine ⟨hsz, by omega, Nat.zero_le _, fun i hi => ?_⟩
          rw [hmax2, hrange_step, List.reverse_cons, List.filter_append, List.map_append]
          have hprev := hinv i hi
          rw [hmax1] at hprev
          have hnce : ¬ isCenterEnd T.toList i k := fun h => hspos h.2.2.1
          rw [← hprev]
          simp only [List.filter_cons, decide_eq_false hnce, Bool.false_eq_true, ↓reduceIte,
            List.filter_nil, List.map_nil, List.append_nil]
      have hsub := ih (pushEndIfPos ends k r).ret (by omega) hstep_spec.1 hstep_spec.2.2.2
      dsimp only at hsub
      exact ⟨hsub.1, by omega, by omega, hsub.2.2.2⟩

/-- **Exact Linear-Time Endpoint Extraction Specification**: `buildMaxPalEndsT T (manacher T)`
produces `maxPalEnd T.toList i` for every `i ≤ T.size` in `≤ 9 * T.size + 2` time and
`≤ 3 * T.size + 1` word space. -/
theorem buildMaxPalEndsT_spec (T rad : Array ℕ) (hrad : rad = manacher T) :
    let ends := (buildMaxPalEndsT T rad).ret
    ends.size = T.size + 1 ∧
    nestedArraySpace ends ≤ 3 * T.size + 1 ∧
    (buildMaxPalEndsT T rad).time ≤ 9 * T.size + 2 ∧
    ∀ i ≤ T.size, (ends.getD i #[]).toList = maxPalEnd T.toList i := by
  unfold buildMaxPalEndsT
  simp only [TimeM.ret_bind, TimeM.time_bind, arrMkT_ret, arrMkT_time]
  have hinit_space :
      nestedArraySpace (Array.replicate (T.size + 1) (#[] : Array ℕ)) = T.size + 1 := by
    rw [nestedArraySpace_eq]; simp
  have h := buildEndsAux_spec T rad hrad (2 * T.size)
    (Array.replicate (T.size + 1) (#[] : Array ℕ)) le_rfl Array.size_replicate (fun i hi => by
      have : 2 * T.size - max 1 (2 * T.size) = 0 := by omega
      simp [Array.getD, this])
  dsimp only at h
  refine ⟨h.1, by omega, by omega, fun i hi => ?_⟩
  rw [h.2.2.2 i hi]
  set L := ((List.range' 1 (2 * T.size - 1)).reverse.filter
    (fun c => decide (isCenterEnd T.toList i c))).map (fun c => 2 * i - c)
  have hpw_L : L.Pairwise (· < ·) := by
    dsimp only [L]
    rw [List.pairwise_map]
    have hdec : (List.range' 1 (2 * T.size - 1)).reverse.Pairwise (· > ·) :=
      List.pairwise_reverse.mpr (List.pairwise_lt_range' (s := 1) (n := 2 * T.size - 1))
    refine (hdec.filter _).imp_of_mem (fun {a b} ha hb hgt => ?_)
    rw [List.mem_filter, decide_eq_true_eq] at ha hb
    have ha_le : a < 2 * i := by
      have := ha.2.2.2.1; have := ha.2.2.2.2; omega
    omega
  have hnd_L : L.Nodup := hpw_L.imp (fun h => Nat.ne_of_lt h)
  have hpw_R : (maxPalEnd T.toList i).Pairwise (· < ·) := pairwise_lt_maxPalEnd T.toList i
  have hnd_R : (maxPalEnd T.toList i).Nodup := hpw_R.imp (fun h => Nat.ne_of_lt h)
  have hperm : L.Perm (maxPalEnd T.toList i) := by
    rw [List.perm_ext_iff_of_nodup hnd_L hnd_R]
    intro s
    rw [mem_maxPalEnd_iff, isMaxPalEnd_iff_exists_center T.toList (by simpa using hi)]
    dsimp only [L]
    rw [List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [List.mem_filter, decide_eq_true_eq] at hc
      exact ⟨c, hc.2, rfl⟩
    · rintro ⟨c, hce, rfl⟩
      refine ⟨c, List.mem_filter.mpr ⟨List.mem_reverse.mpr ?_, decide_eq_true hce⟩, rfl⟩
      rw [List.mem_range']
      have h1 := hce.1; have h2 := hce.2.1; simp only [Array.length_toList] at h2
      exact ⟨c - 1, by omega, by omega⟩
  exact List.Perm.eq_of_pairwise
    (fun _ _ _ _ h1 h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _))
    hpw_L hpw_R hperm

/-! ## Linear-time arithmetic-progression grouping `palGroups` -/

private def groupOneAux (arr : Array ℕ) :
    ℕ → ℕ → ℕ → PalGroup → Array PalGroup → TimeM ℕ (Array PalGroup)
  | _, 0, _, cur, acc => arrPushT acc cur
  | j, fuel + 1, prev, cur, acc => do
    let x ← arrGetT arr j
    let d := x - prev
    if d = cur.diff then
      groupOneAux arr (j + 1) fuel x ⟨cur.start, cur.diff, cur.count + 1⟩ acc
    else do
      let acc' ← arrPushT acc cur
      groupOneAux arr (j + 1) fuel x ⟨x, d, 1⟩ acc'

private def groupOneT (arr : Array ℕ) : TimeM ℕ (Array PalGroup) :=
  if arr.size = 0 then pure #[]
  else do
    let s0 ← arrGetT arr 0
    groupOneAux arr 1 (arr.size - 1) s0 ⟨s0, 0, 1⟩ #[]

private theorem palGroups_tail_unique :
    ∀ (gs1 gs2 : List PalGroup),
      (∀ G ∈ gs1, 1 ≤ G.count) → (∀ G ∈ gs2, 1 ≤ G.count) →
      gs1.flatMap PalGroup.elems = gs2.flatMap PalGroup.elems →
      (∀ r (hr : r + 1 < gs1.length),
        gs1[r + 1].diff = gs1[r + 1].start - gs1[r].last ∧
        gs1[r].last < gs1[r + 1].start ∧ gs1[r + 1].diff ≠ gs1[r].diff) →
      (∀ r (hr : r + 1 < gs2.length),
        gs2[r + 1].diff = gs2[r + 1].start - gs2[r].last ∧
        gs2[r].last < gs2[r + 1].start ∧ gs2[r + 1].diff ≠ gs2[r].diff) →
      (∀ (h1 : gs1 ≠ []) (h2 : gs2 ≠ []), (gs1.head h1).diff = (gs2.head h2).diff) →
      gs1 = gs2 := by
  intro gs1
  induction gs1 with
  | nil =>
    intro gs2 _ hc2 hflat _ _ _
    cases gs2 with
    | nil => rfl
    | cons g2 t2 =>
      exfalso
      have hlen := congrArg List.length hflat
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        PalGroup.length_elems] at hlen
      have := hc2 g2 List.mem_cons_self; omega
  | cons g1 t1 ih =>
    intro gs2 hc1 hc2 hflat ha1 ha2 hhd
    cases gs2 with
    | nil =>
      exfalso
      have hlen := congrArg List.length hflat
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        PalGroup.length_elems] at hlen
      have := hc1 g1 List.mem_cons_self; omega
    | cons g2 t2 =>
      have hg1c : 1 ≤ g1.count := hc1 g1 List.mem_cons_self
      have hg2c : 1 ≤ g2.count := hc2 g2 List.mem_cons_self
      have hdiff : g1.diff = g2.diff := hhd (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      have hflat' : g1.elems ++ t1.flatMap PalGroup.elems =
          g2.elems ++ t2.flatMap PalGroup.elems := by
        simpa only [List.flatMap_cons] using hflat
      have hstart : g1.start = g2.start := by
        have h0 := congrArg (·[0]?) hflat'
        rw [List.getElem?_append_left (by rw [PalGroup.length_elems]; omega),
          List.getElem?_append_left (by rw [PalGroup.length_elems]; omega),
          PalGroup.elems_eq, PalGroup.elems_eq,
          List.getElem?_map, List.getElem?_map,
          List.getElem?_range (by omega), List.getElem?_range (by omega)] at h0
        simpa [PalGroup.elem_eq] using h0
      have hcnt : g1.count = g2.count := by
        by_contra hne
        have hstep : ∀ (a b : PalGroup) (ta tb : List PalGroup),
            1 ≤ a.count → a.start = b.start → a.diff = b.diff → a.count < b.count →
            a.elems ++ ta.flatMap PalGroup.elems = b.elems ++ tb.flatMap PalGroup.elems →
            (∀ G ∈ ta, 1 ≤ G.count) →
            (∀ r (hr : r + 1 < (a :: ta).length),
              (a :: ta)[r + 1].diff = (a :: ta)[r + 1].start - (a :: ta)[r].last ∧
              (a :: ta)[r].last < (a :: ta)[r + 1].start ∧
              (a :: ta)[r + 1].diff ≠ (a :: ta)[r].diff) → False := by
          intro a b ta tb hac hst hdf hlt hfeq hcta hata
          have hk := congrArg (·[a.count]?) hfeq
          rw [List.getElem?_append_right (by rw [PalGroup.length_elems]),
            PalGroup.length_elems, Nat.sub_self,
            List.getElem?_append_left (by rw [PalGroup.length_elems]; omega),
            PalGroup.elems_eq, List.getElem?_map, List.getElem?_range hlt] at hk
          cases ta with
          | nil => simp at hk
          | cons ha1' ta' =>
            have hha1c : 1 ≤ ha1'.count := hcta ha1' List.mem_cons_self
            rw [List.flatMap_cons, List.getElem?_append_left (by rw [PalGroup.length_elems]; omega),
              PalGroup.elems_eq, List.getElem?_map, List.getElem?_range (by omega)] at hk
            simp only [Option.map_some, Option.some.injEq, PalGroup.elem_eq, Nat.zero_mul,
              Nat.add_zero] at hk
            have hadj := hata 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hadj
            have hlast_a : a.last = a.start + (a.count - 1) * a.diff := a.last_eq
            have hmul : a.count * a.diff = (a.count - 1) * a.diff + a.diff := by
              cases hc : a.count with
              | zero => omega
              | succ m => simp [Nat.add_mul]
            rw [← hst, ← hdf, hmul] at hk
            omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hstep g1 g2 t1 t2 hg1c hstart hdiff hlt hflat'
            (fun G hG => hc1 G (List.mem_cons_of_mem _ hG)) ha1
        · exact hstep g2 g1 t2 t1 hg2c hstart.symm hdiff.symm hgt hflat'.symm
            (fun G hG => hc2 G (List.mem_cons_of_mem _ hG)) ha2
      have hg_eq : g1 = g2 := PalGroup.ext hstart hdiff hcnt
      subst hg_eq
      have ht_flat : t1.flatMap PalGroup.elems = t2.flatMap PalGroup.elems :=
        List.append_cancel_left hflat'
      have ht_eq : t1 = t2 := ih t2 (fun G hG => hc1 G (List.mem_cons_of_mem _ hG))
        (fun G hG => hc2 G (List.mem_cons_of_mem _ hG)) ht_flat
        (fun r hr => ha1 (r + 1) (by simp; omega))
        (fun r hr => ha2 (r + 1) (by simp; omega))
        (fun h1 h2 => by
          have ha10 := ha1 0 (by cases t1 with | nil => exact absurd rfl h1 | cons _ _ => simp)
          have ha20 := ha2 0 (by cases t2 with | nil => exact absurd rfl h2 | cons _ _ => simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at ha10 ha20
          have hs1 : (t1.head h1).start = (t2.head h2).start := by
            cases t1 with
            | nil => exact absurd rfl h1
            | cons x1 xs1 =>
              cases t2 with
              | nil => exact absurd rfl h2
              | cons x2 xs2 =>
                have hx1c : 1 ≤ x1.count := hc1 x1 (List.mem_cons_of_mem _ List.mem_cons_self)
                have hx2c : 1 ≤ x2.count := hc2 x2 (List.mem_cons_of_mem _ List.mem_cons_self)
                have h0 := congrArg (·[0]?) ht_flat
                simp only [List.flatMap_cons] at h0
                rw [List.getElem?_append_left (by rw [PalGroup.length_elems]; omega),
                  List.getElem?_append_left (by rw [PalGroup.length_elems]; omega),
                  PalGroup.elems_eq, PalGroup.elems_eq, List.getElem?_map, List.getElem?_map,
                  List.getElem?_range (by omega), List.getElem?_range (by omega)] at h0
                simpa [PalGroup.elem_eq] using h0
          rw [← List.head_eq_getElem_zero (hl := h1)] at ha10
          rw [← List.head_eq_getElem_zero (hl := h2)] at ha20
          rw [ha10.1, ha20.1, hs1])
      rw [ht_eq]

private theorem groupOneAux_spec (arr : Array ℕ) :
    ∀ fuel j prev cur (acc : Array PalGroup), j + fuel = arr.size →
      1 ≤ cur.count → cur.last = prev →
      (prev :: arr.toList.drop j).Pairwise (· < ·) →
      (∀ G ∈ acc.toList, 1 ≤ G.count) →
      (∀ r (hr : r + 1 < (acc.toList ++ [cur]).length),
        (acc.toList ++ [cur])[r + 1].diff =
          (acc.toList ++ [cur])[r + 1].start - (acc.toList ++ [cur])[r].last ∧
        (acc.toList ++ [cur])[r].last < (acc.toList ++ [cur])[r + 1].start ∧
        (acc.toList ++ [cur])[r + 1].diff ≠ (acc.toList ++ [cur])[r].diff) →
      let res := (groupOneAux arr j fuel prev cur acc).ret
      res.size ≤ acc.size + fuel + 1 ∧
      (groupOneAux arr j fuel prev cur acc).time ≤ 2 * fuel + 1 ∧
      (∀ G ∈ res.toList, 1 ≤ G.count) ∧
      res.toList.flatMap PalGroup.elems =
        acc.toList.flatMap PalGroup.elems ++ cur.elems ++ arr.toList.drop j ∧
      (∃ (hne : res.toList ≠ []),
        (res.toList.head hne).diff =
          ((acc.toList ++ [cur]).head
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).diff) ∧
      (∀ r (hr : r + 1 < res.toList.length),
        res.toList[r + 1].diff = res.toList[r + 1].start - res.toList[r].last ∧
        res.toList[r].last < res.toList[r + 1].start ∧
        res.toList[r + 1].diff ≠ res.toList[r].diff) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j prev cur acc hjf hc _ _ hacc hadj
    have hj : j = arr.size := by omega
    subst hj
    simp only [groupOneAux, arrPushT_ret, arrPushT_time, Array.toList_push, Array.size_push]
    rw [List.drop_eq_nil_of_le (by simp), List.append_nil, List.flatMap_append,
      List.flatMap_singleton]
    refine ⟨by omega, by omega, fun G hG => ?_, rfl,
      ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), trivial⟩, hadj⟩
    rw [List.mem_append, List.mem_singleton] at hG
    rcases hG with hG | rfl
    · exact hacc G hG
    · exact hc
  | succ fuel ih =>
    intro j prev cur acc hjf hc hlast hinc hacc hadj
    have hj : j < arr.size := by omega
    have hdrop : arr.toList.drop j = arr.getD j 0 :: arr.toList.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hj)]; simp [Array.getD, hj]
    rw [hdrop] at hinc ⊢
    have hpx : prev < arr.getD j 0 := (List.pairwise_cons.mp hinc).1 _ List.mem_cons_self
    have hxs : (arr.getD j 0 :: arr.toList.drop (j + 1)).Pairwise (· < ·) :=
      (List.pairwise_cons.mp hinc).2
    simp only [groupOneAux, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    by_cases hdeq : arr.getD j 0 - prev = cur.diff
    · simp only [hdeq, ↓reduceIte]
      have hstep : cur.start + cur.count * cur.diff = arr.getD j 0 := by
        have h1 : cur.start + (cur.count - 1) * cur.diff = prev := by rw [← cur.last_eq, hlast]
        have h2 : cur.count = (cur.count - 1) + 1 := by omega
        rw [h2, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, h1]; omega
      set cur1 : PalGroup := ⟨cur.start, cur.diff, cur.count + 1⟩
      have hcur' : cur1.last = arr.getD j 0 := by
        rw [PalGroup.last_eq]; simpa only [cur1, Nat.add_sub_cancel] using hstep
      have hadj' : ∀ r (hr : r + 1 < (acc.toList ++ [cur1]).length),
          (acc.toList ++ [cur1])[r + 1].diff =
            (acc.toList ++ [cur1])[r + 1].start - (acc.toList ++ [cur1])[r].last ∧
          (acc.toList ++ [cur1])[r].last < (acc.toList ++ [cur1])[r + 1].start ∧
          (acc.toList ++ [cur1])[r + 1].diff ≠ (acc.toList ++ [cur1])[r].diff := by
        intro r hr
        have hr' : r + 1 < (acc.toList ++ [cur]).length := by simpa using hr
        have hprev := hadj r hr'
        have hr_lt : r < acc.toList.length := by simp at hr; omega
        rw [List.getElem_append_left hr_lt] at hprev ⊢
        by_cases hr1 : r + 1 < acc.toList.length
        · rw [List.getElem_append_left hr1] at hprev ⊢; exact hprev
        · have h0 : r + 1 - acc.toList.length = 0 := by simp at hr; omega
          rw [List.getElem_append_right (by omega)] at hprev ⊢
          simp only [h0, List.getElem_cons_zero] at hprev ⊢
          exact hprev
      have hsub := ih (j + 1) (arr.getD j 0) cur1 acc (by omega)
        (by dsimp only [cur1]; omega) hcur' hxs hacc hadj'
      dsimp only at hsub
      have hel : cur1.elems = cur.elems ++ [arr.getD j 0] := by
        rw [PalGroup.elems_eq, PalGroup.elems_eq]
        dsimp only [cur1]
        rw [List.range_succ, List.map_append, List.map_singleton]
        congr 1
        · apply List.map_congr_left; intro k _; rw [PalGroup.elem_eq, PalGroup.elem_eq]
        · exact congrArg List.singleton (by rw [PalGroup.elem_eq]; exact hstep)
      have hhd_eq : ((acc.toList ++ [cur1]).head
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).diff =
          ((acc.toList ++ [cur]).head
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).diff := by
        cases acc.toList <;> rfl
      have hs1 := hsub.1; have hs2 := hsub.2.1; dsimp only [cur1] at hs1 hs2
      refine ⟨by omega, by omega, hsub.2.2.1, ?_,
        ⟨hsub.2.2.2.2.1.1, by rw [hsub.2.2.2.2.1.2, hhd_eq]⟩, hsub.2.2.2.2.2⟩
      rw [hsub.2.2.2.1, hel, List.append_assoc, List.append_assoc, List.singleton_append,
        ← List.append_assoc]
    · simp only [hdeq, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      set cur' : PalGroup := ⟨arr.getD j 0, arr.getD j 0 - prev, 1⟩
      have hcur'_last : cur'.last = arr.getD j 0 := by rw [PalGroup.last_eq]; simp [cur']
      have hacc' : ∀ G ∈ (acc.push cur).toList, 1 ≤ G.count := by
        intro G hG; rw [Array.toList_push, List.mem_append, List.mem_singleton] at hG
        rcases hG with hG | rfl
        · exact hacc G hG
        · exact hc
      have hadj' : ∀ r (hr : r + 1 < ((acc.push cur).toList ++ [cur']).length),
          ((acc.push cur).toList ++ [cur'])[r + 1].diff =
            ((acc.push cur).toList ++ [cur'])[r + 1].start -
              ((acc.push cur).toList ++ [cur'])[r].last ∧
          ((acc.push cur).toList ++ [cur'])[r].last <
            ((acc.push cur).toList ++ [cur'])[r + 1].start ∧
          ((acc.push cur).toList ++ [cur'])[r + 1].diff ≠
            ((acc.push cur).toList ++ [cur'])[r].diff := by
        intro r hr
        simp only [Array.toList_push] at hr ⊢
        set L := acc.toList ++ [cur]
        by_cases hr1 : r + 1 < L.length
        · rw [List.getElem_append_left (by omega : r < L.length), List.getElem_append_left hr1]
          exact hadj r hr1
        · have hr_eq : r = acc.toList.length := by
            have hLlen : L.length = acc.toList.length + 1 := by simp [L]
            have hrlen : (L ++ [cur']).length = L.length + 1 := by simp
            omega
          have hLlen : L.length = acc.toList.length + 1 := by simp [L]
          have hget_r : (L ++ [cur'])[r]'(by omega) = cur := by
            rw [List.getElem_append_left (by omega : r < L.length)]
            dsimp only [L]
            rw [List.getElem_append_right (by omega : acc.toList.length ≤ r)]
            simp only [hr_eq, Nat.sub_self, List.getElem_cons_zero]
          have hget_r1 : (L ++ [cur'])[r + 1]'hr = cur' := by
            rw [List.getElem_append_right (by omega : L.length ≤ r + 1)]
            have h0 : r + 1 - L.length = 0 := by omega
            simp only [h0, List.getElem_cons_zero]
          rw [hget_r, hget_r1, hlast]; exact ⟨rfl, hpx, hdeq⟩
      have hsub := ih (j + 1) (arr.getD j 0) cur' (acc.push cur) (by omega) le_rfl hcur'_last
        hxs hacc' hadj'
      dsimp only at hsub
      have hhd_eq : (((acc.push cur).toList ++ [cur']).head
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).diff =
          ((acc.toList ++ [cur]).head
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).diff := by
        rw [Array.toList_push]; cases acc.toList <;> rfl
      have hs1 := hsub.1; have hs2 := hsub.2.1
      simp only [Array.size_push] at hs1; dsimp only [cur'] at hs1 hs2
      refine ⟨by omega, by omega, hsub.2.2.1,
        ?_, ⟨hsub.2.2.2.2.1.1, by rw [hsub.2.2.2.2.1.2, hhd_eq]⟩, hsub.2.2.2.2.2⟩
      rw [hsub.2.2.2.1, Array.toList_push, List.flatMap_append, List.flatMap_singleton]
      have hel : cur'.elems = [arr.getD j 0] := by
        rw [PalGroup.elems_eq]; simp [cur', PalGroup.elem_eq]
      rw [hel, List.append_assoc, List.append_assoc, List.singleton_append, ← List.append_assoc]

private theorem groupOneT_spec (arr : Array ℕ) (hinc : arr.toList.Pairwise (· < ·)) :
    (groupOneT arr).ret.toList = palGroupsOfList arr.toList ∧
    (groupOneT arr).ret.size ≤ arr.size ∧
    (groupOneT arr).time ≤ 2 * arr.size + 1 := by
  unfold groupOneT
  by_cases h0 : arr.size = 0
  · simp only [h0, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    have hnil : arr.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    rw [hnil, palGroupsOfList_nil]
    exact ⟨rfl, by simp, Nat.zero_le _⟩
  · simp only [h0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    have hpos : 0 < arr.size := by omega
    have hcons : arr.toList = arr.getD 0 0 :: arr.toList.drop 1 := by
      have := List.drop_eq_getElem_cons (l := arr.toList) (i := 0) (by simpa using hpos)
      simpa [Array.getD, hpos] using this
    have hinc' : (arr.getD 0 0 :: arr.toList.drop 1).Pairwise (· < ·) := hcons ▸ hinc
    have h := groupOneAux_spec arr (arr.size - 1) 1 (arr.getD 0 0) ⟨arr.getD 0 0, 0, 1⟩ #[]
      (by omega) le_rfl (by rw [PalGroup.last_eq]; simp) hinc' (by simp) (by intro r hr; simp at hr)
    dsimp only at h
    refine ⟨?_, by have := h.1; simp only [Array.size_empty] at this; omega, by omega⟩
    have hneS : arr.toList ≠ [] := by rw [hcons]; exact List.cons_ne_nil _ _
    obtain ⟨hne2, hd2, _, _, hadj2⟩ := palGroupsOfList_head_and_adj hneS hinc
    apply palGroups_tail_unique _ _ h.2.2.1 (palGroupsOfList_count_pos hinc) _ h.2.2.2.2.2 hadj2
    · intro h1 h2
      rw [h.2.2.2.2.1.2, hd2]; rfl
    · rw [h.2.2.2.1, palGroupsOfList_flatMap_elems hinc, hcons]
      have hel : (PalGroup.mk (arr.getD 0 0) 0 1).elems = [arr.getD 0 0] := by
        rw [PalGroup.elems_eq]; simp [PalGroup.elem_eq]
      rw [hel]; simp

/-- Machine-word space of an array of `PalGroup` arrays (3 words per `PalGroup`). -/
@[expose] def palGroupsSpace (gs : Array (Array PalGroup)) : ℕ :=
  gs.size + 3 * (gs.toList.map Array.size).sum

/-- Lower bound relating `palGroupsSpace` to the outer size and total group count. -/
theorem palGroupsSpace_ge_sum (gs : Array (Array PalGroup)) :
    gs.size + 3 * (gs.toList.map Array.size).sum ≤ palGroupsSpace gs := le_rfl

private def buildAllGroupsAux (ends : Array (Array ℕ)) :
    ℕ → ℕ → Array (Array PalGroup) → TimeM ℕ (Array (Array PalGroup))
  | _, 0, acc => pure acc
  | i, fuel + 1, acc => do
    let e ← arrGetT ends i
    let g ← groupOneT e
    let acc' ← arrPushT acc g
    buildAllGroupsAux ends (i + 1) fuel acc'

/-- Build `palGroups T i` for all `0 ≤ i ≤ |T|` in $O(|T|)$ total time and space. -/
def buildAllPalGroupsT (ends : Array (Array ℕ)) : TimeM ℕ (Array (Array PalGroup)) :=
  buildAllGroupsAux ends 0 ends.size #[]

private theorem buildAllGroupsAux_spec (ends : Array (Array ℕ))
    (hinc : ∀ t < ends.size, (ends.getD t #[]).toList.Pairwise (· < ·)) :
    ∀ fuel i (acc : Array (Array PalGroup)), i + fuel = ends.size →
      acc.size = i →
      (∀ t < i, (acc.getD t #[]).toList = palGroupsOfList (ends.getD t #[]).toList) →
      (acc.toList.map Array.size).sum ≤ ((ends.toList.take i).map Array.size).sum →
      let res := (buildAllGroupsAux ends i fuel acc).ret
      res.size = ends.size ∧
      (res.toList.map Array.size).sum ≤ (ends.toList.map Array.size).sum ∧
      (buildAllGroupsAux ends i fuel acc).time ≤
        3 * fuel + 2 * ((ends.toList.drop i).map Array.size).sum ∧
      ∀ t < ends.size, (res.getD t #[]).toList = palGroupsOfList (ends.getD t #[]).toList := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc hif hsz hinv hsum
    have hi : i = ends.size := by omega
    subst hi
    simp only [buildAllGroupsAux, TimeM.ret_pure, TimeM.time_pure]
    rw [List.take_of_length_le (by simp)] at hsum
    exact ⟨hsz, hsum, Nat.zero_le _, hinv⟩
  | succ fuel ih =>
    intro i acc hif hsz hinv hsum
    have hi : i < ends.size := by omega
    unfold buildAllGroupsAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : Array ℕ) = #[] from rfl]
    have hg := groupOneT_spec (ends.getD i #[]) (hinc i hi)
    set g := (groupOneT (ends.getD i #[])).ret
    have hinv' : ∀ t < i + 1,
        ((acc.push g).getD t #[]).toList =
          palGroupsOfList (ends.getD t #[]).toList := by
      intro t ht
      by_cases hti : t = i
      · subst hti
        have : (acc.push g).getD t #[] = g := by
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega), Option.getD_some]
          simpa only [hsz] using (Array.getElem_push_eq (xs := acc) (x := g))
        rw [this]; exact hg.1
      · have hlt : t < i := by omega
        have : (acc.push g).getD t #[] = acc.getD t #[] := by
          simp only [Array.getD, Array.size_push, hsz, hlt, Nat.lt_succ_of_lt hlt, ↓reduceDIte]
          exact Array.getElem_push_lt (by omega)
        rw [this]; exact hinv t hlt
    have hsum' : ((acc.push g).toList.map Array.size).sum ≤
        ((ends.toList.take (i + 1)).map Array.size).sum := by
      rw [Array.toList_push, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, List.take_add_one, List.getElem?_eq_getElem (by simpa using hi),
        Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      have hge : ends.toList[i]'(by simpa using hi) = ends.getD i #[] := by simp [Array.getD, hi]
      rw [hge]; have := hg.2.1; omega
    have hsub := ih (i + 1) (acc.push g) (by omega) (by rw [Array.size_push, hsz]) hinv' hsum'
    dsimp only at hsub
    refine ⟨hsub.1, hsub.2.1, ?_, hsub.2.2.2⟩
    have hdrop : ends.toList.drop i = ends.getD i #[] :: ends.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp [Array.getD, hi]
    rw [hdrop, List.map_cons, List.sum_cons]
    have ht1 := hg.2.2; have ht2 := hsub.2.2.1; omega

/-- **Exact Linear-Time Grouping Specification**: given `ends` from
`buildMaxPalEndsT T (manacher T)`, `buildAllPalGroupsT ends` computes `palGroups T.toList i` for
all `i ≤ T.size` in `≤ 7 * T.size + 3` time and `≤ 7 * T.size + 1` words of space. -/
theorem buildAllPalGroupsT_spec (T : Array ℕ) (ends : Array (Array ℕ))
    (hsz : ends.size = T.size + 1)
    (hsp : nestedArraySpace ends ≤ 3 * T.size + 1)
    (hinv : ∀ i ≤ T.size, (ends.getD i #[]).toList = maxPalEnd T.toList i) :
    let gs := (buildAllPalGroupsT ends).ret
    gs.size = T.size + 1 ∧
    palGroupsSpace gs ≤ 7 * T.size + 1 ∧
    (buildAllPalGroupsT ends).time ≤ 7 * T.size + 3 ∧
    ∀ i ≤ T.size, (gs.getD i #[]).toList = palGroups T.toList i := by
  unfold buildAllPalGroupsT
  have hsum_le : (ends.toList.map Array.size).sum ≤ 2 * T.size := by
    rw [nestedArraySpace_eq] at hsp; omega
  have h := buildAllGroupsAux_spec ends
    (fun t ht => by rw [hinv t (by omega)]; exact pairwise_lt_maxPalEnd T.toList t)
    ends.size 0 #[] (by omega) rfl (fun _ h => by omega) (by simp)
  dsimp only at h
  refine ⟨by rw [h.1, hsz], ?_, ?_, fun i hi => ?_⟩
  · unfold palGroupsSpace; have h1 := h.1; have h2 := h.2.1; omega
  · have h3 := h.2.2.1; rw [List.drop_zero] at h3; omega
  · rw [h.2.2.2 i (by omega), hinv i hi, palGroups_eq]

/-! ## $O(n)$-time/space, $O(1)$-query Prefix Longest Palindrome Table -/

/-- $O(n)$-space table answering `(longestPalindrome (T.take p)).length` in $O(1)$ time for any
prefix length `p ≤ |T|`. -/
structure UnchangedPalTable where
  /-- Length `|T|`. -/
  len : ℕ
  /-- `maxPrefPal[p]` = max length of a maximal palindrome of `T` ending at `≤ p`. -/
  maxPrefPal : Array ℕ
  /-- `minCrossLeft[p]` = min center `c ∈ [1, 2*n)` whose maximal palindrome ends at `> p`
  (or `2 * n` if none). -/
  minCrossLeft : Array ℕ

/-- Machine-word space of `UnchangedPalTable`. -/
@[expose] def UnchangedPalTable.wordSpace (tbl : UnchangedPalTable) : ℕ :=
  tbl.maxPrefPal.size + tbl.minCrossLeft.size

private def fillTableCentersAux (rad : Array ℕ) :
    ℕ → ℕ → Array ℕ → Array ℕ → TimeM ℕ (Array ℕ × Array ℕ)
  | _, 0, mp, mc => pure (mp, mc)
  | c, fuel + 1, mp, mc => do
    let r ← arrGetT rad c
    let s := 2 * r + c % 2
    let R := (c + 1) / 2 + r
    let curM ← arrGetT mp R
    let mp' ← arrSetT mp R (max curM s)
    let curC ← arrGetT mc R
    let mc' ← arrSetT mc R (min curC c)
    fillTableCentersAux rad (c + 1) fuel mp' mc'

private def prefixMaxAux : ℕ → ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, _, a => pure a
  | i, fuel + 1, cur, a => do
    let v ← arrGetT a i
    let cur' := max cur v
    let a' ← arrSetT a i cur'
    prefixMaxAux (i + 1) fuel cur' a'

private def suffixMinAux : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, _, a => pure a
  | p + 1, cur, a => do
    let a' ← arrSetT a p cur
    let v ← arrGetT a p
    suffixMinAux p (min cur v) a'

/-- Build `UnchangedPalTable` for `T` from `rad = manacher T` in $O(|T|)$ time and space. -/
def buildUnchangedPalTableT (T rad : Array ℕ) : TimeM ℕ UnchangedPalTable := do
  let n := T.size
  let mp0 ← arrMkT (n + 1) 0
  let mc0 ← arrMkT (n + 1) (2 * n)
  let (mp1, mc1) ← fillTableCentersAux rad 1 (2 * n - 1) mp0 mc0
  let mp ← prefixMaxAux 0 (n + 1) 0 mp1
  let lastC ← arrGetT mc1 n
  let mc1' ← arrSetT mc1 n (2 * n)
  let mc ← suffixMinAux n lastC mc1'
  pure ⟨n, mp, mc⟩

/-- $O(1)$-time query for `(longestPalindrome (T.take p)).length` (`p ≤ T.size`). -/
def longestPalPrefT (tbl : UnchangedPalTable) (p : ℕ) : TimeM ℕ ℕ := do
  let a ← arrGetT tbl.maxPrefPal p
  let c ← arrGetT tbl.minCrossLeft p
  let b := if c < 2 * p then 2 * p - c else 0
  pure (max a b)

private theorem fillTableCentersAux_spec (T rad : Array ℕ) (hrad : rad = manacher T) :
    ∀ fuel c (mp mc : Array ℕ),
      1 ≤ c → c + fuel = 2 * T.size → mp.size = T.size + 1 → mc.size = T.size + 1 →
      (∀ R ≤ T.size,
        (∀ x, 1 ≤ x → x < c → (x + 1) / 2 + radius T.toList x = R →
          2 * radius T.toList x + x % 2 ≤ mp.getD R 0 ∧ mc.getD R 0 ≤ x) ∧
        (mp.getD R 0 = 0 ∨ ∃ x, 1 ≤ x ∧ x < c ∧ (x + 1) / 2 + radius T.toList x = R ∧
          mp.getD R 0 = 2 * radius T.toList x + x % 2) ∧
        (mc.getD R 0 = 2 * T.size ∨ ∃ x, 1 ≤ x ∧ x < c ∧ (x + 1) / 2 + radius T.toList x = R ∧
          mc.getD R 0 = x)) →
      let res := (fillTableCentersAux rad c fuel mp mc).ret
      res.1.size = T.size + 1 ∧ res.2.size = T.size + 1 ∧
      (fillTableCentersAux rad c fuel mp mc).time ≤ 5 * fuel ∧
      ∀ R ≤ T.size,
        (∀ x, 1 ≤ x → x < 2 * T.size → (x + 1) / 2 + radius T.toList x = R →
          2 * radius T.toList x + x % 2 ≤ res.1.getD R 0 ∧ res.2.getD R 0 ≤ x) ∧
        (res.1.getD R 0 = 0 ∨ ∃ x, 1 ≤ x ∧ x < 2 * T.size ∧ (x + 1) / 2 + radius T.toList x = R ∧
          res.1.getD R 0 = 2 * radius T.toList x + x % 2) ∧
        (res.2.getD R 0 = 2 * T.size ∨ ∃ x, 1 ≤ x ∧ x < 2 * T.size ∧
          (x + 1) / 2 + radius T.toList x = R ∧ res.2.getD R 0 = x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c mp mc _ hcf hmp hmc hinv
    have hc : c = 2 * T.size := by omega
    subst hc
    simp only [fillTableCentersAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hmp, hmc, Nat.zero_le _, hinv⟩
  | succ fuel ih =>
    intro c mp mc hc1 hcf hmp hmc hinv
    unfold fillTableCentersAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
    have hr_eq : rad.getD c 0 = radius T.toList c := by rw [hrad, getD_manacher]
    rw [hr_eq]
    set r := radius T.toList c
    set s := 2 * r + c % 2
    set Rc := (c + 1) / 2 + r
    have hRc_le : Rc ≤ T.size := by
      have := add_radius_le_length T.toList (c := c) (by simp; omega)
      simpa only [Array.length_toList] using this
    have hinv' : ∀ R ≤ T.size,
        (∀ x, 1 ≤ x → x < c + 1 → (x + 1) / 2 + radius T.toList x = R →
          2 * radius T.toList x + x % 2 ≤ (mp.setIfInBounds Rc (max (mp.getD Rc 0) s)).getD R 0 ∧
          (mc.setIfInBounds Rc (min (mc.getD Rc 0) c)).getD R 0 ≤ x) ∧
        ((mp.setIfInBounds Rc (max (mp.getD Rc 0) s)).getD R 0 = 0 ∨
          ∃ x, 1 ≤ x ∧ x < c + 1 ∧ (x + 1) / 2 + radius T.toList x = R ∧
            (mp.setIfInBounds Rc (max (mp.getD Rc 0) s)).getD R 0 = 2 * radius T.toList x + x % 2) ∧
        ((mc.setIfInBounds Rc (min (mc.getD Rc 0) c)).getD R 0 = 2 * T.size ∨
          ∃ x, 1 ≤ x ∧ x < c + 1 ∧ (x + 1) / 2 + radius T.toList x = R ∧
            (mc.setIfInBounds Rc (min (mc.getD Rc 0) c)).getD R 0 = x) := by
      intro R hR
      obtain ⟨h1, h2, h3⟩ := hinv R hR
      by_cases hRR : R = Rc
      · subst hRR
        rw [manArrGetD_set_eq mp Rc _ 0 (by omega), manArrGetD_set_eq mc Rc _ 0 (by omega)]
        refine ⟨fun x hx1 hx2 hxR => ?_, ?_, ?_⟩
        · by_cases hxc : x = c
          · subst hxc; exact ⟨le_max_right _ _, min_le_right _ _⟩
          · have hp := h1 x hx1 (by omega) hxR
            exact ⟨hp.1.trans (le_max_left _ _), (min_le_left _ _).trans hp.2⟩
        · by_cases hle : mp.getD Rc 0 ≤ s
          · right; exact ⟨c, hc1, by omega, rfl, Nat.max_eq_right hle⟩
          · rw [Nat.max_eq_left (by omega)]
            rcases h2 with hz | ⟨x, hx1, hx2, hxR, hxe⟩
            · exact Or.inl hz
            · exact Or.inr ⟨x, hx1, by omega, hxR, hxe⟩
        · by_cases hle : c ≤ mc.getD Rc 0
          · right; exact ⟨c, hc1, by omega, rfl, Nat.min_eq_right hle⟩
          · rw [Nat.min_eq_left (by omega)]
            rcases h3 with hz | ⟨x, hx1, hx2, hxR, hxe⟩
            · exact Or.inl hz
            · exact Or.inr ⟨x, hx1, by omega, hxR, hxe⟩
      · rw [manArrGetD_set_ne mp Rc R _ 0 hRR, manArrGetD_set_ne mc Rc R _ 0 hRR]
        refine ⟨fun x hx1 hx2 hxR => ?_, ?_, ?_⟩
        · have hxc : x ≠ c := fun h => hRR (by subst h; exact hxR.symm)
          exact h1 x hx1 (by omega) hxR
        · rcases h2 with hz | ⟨x, hx1, hx2, hxR, hxe⟩
          · exact Or.inl hz
          · exact Or.inr ⟨x, hx1, by omega, hxR, hxe⟩
        · rcases h3 with hz | ⟨x, hx1, hx2, hxR, hxe⟩
          · exact Or.inl hz
          · exact Or.inr ⟨x, hx1, by omega, hxR, hxe⟩
    have hsub := ih (c + 1) (mp.setIfInBounds Rc (max (mp.getD Rc 0) s))
      (mc.setIfInBounds Rc (min (mc.getD Rc 0) c)) (by omega) (by omega)
      (by rw [Array.size_setIfInBounds, hmp]) (by rw [Array.size_setIfInBounds, hmc]) hinv'
    dsimp only at hsub
    exact ⟨hsub.1, hsub.2.1, by omega, hsub.2.2.2⟩

private theorem prefixMaxAux_spec (a0 : Array ℕ) :
    ∀ fuel i cur (a : Array ℕ), i + fuel = a0.size → a.size = a0.size →
      (∀ t, i ≤ t → t < a0.size → a.getD t 0 = a0.getD t 0) →
      (∀ t < i, a0.getD t 0 ≤ cur) →
      (cur = 0 ∨ ∃ t < i, cur = a0.getD t 0) →
      (∀ p < i, (∀ t ≤ p, a0.getD t 0 ≤ a.getD p 0) ∧
        (a.getD p 0 = 0 ∨ ∃ t ≤ p, a.getD p 0 = a0.getD t 0)) →
      let res := (prefixMaxAux i fuel cur a).ret
      res.size = a0.size ∧
      (prefixMaxAux i fuel cur a).time ≤ 2 * fuel ∧
      ∀ p < a0.size, (∀ t ≤ p, a0.getD t 0 ≤ res.getD p 0) ∧
        (res.getD p 0 = 0 ∨ ∃ t ≤ p, res.getD p 0 = a0.getD t 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i cur a hif hsz _ _ _ hdone
    have hi : i = a0.size := by omega
    subst hi
    simp only [prefixMaxAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, Nat.zero_le _, hdone⟩
  | succ fuel ih =>
    intro i cur a hif hsz hrem hle hwit hdone
    have hi : i < a0.size := by omega
    unfold prefixMaxAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
    rw [hrem i le_rfl hi]
    set cur' := max cur (a0.getD i 0)
    have hle' : ∀ t < i + 1, a0.getD t 0 ≤ cur' := by
      intro t ht
      by_cases hti : t = i
      · subst hti; exact le_max_right _ _
      · exact (hle t (by omega)).trans (le_max_left _ _)
    have hwit' : cur' = 0 ∨ ∃ t < i + 1, cur' = a0.getD t 0 := by
      by_cases h : cur ≤ a0.getD i 0
      · right; exact ⟨i, by omega, Nat.max_eq_right h⟩
      · rw [show cur' = cur from Nat.max_eq_left (by omega)]
        rcases hwit with hz | ⟨t, ht, hte⟩
        · exact Or.inl hz
        · exact Or.inr ⟨t, by omega, hte⟩
    have hdone' : ∀ p < i + 1,
        (∀ t ≤ p, a0.getD t 0 ≤ (a.setIfInBounds i cur').getD p 0) ∧
        ((a.setIfInBounds i cur').getD p 0 = 0 ∨
          ∃ t ≤ p, (a.setIfInBounds i cur').getD p 0 = a0.getD t 0) := by
      intro p hp
      by_cases hpi : p = i
      · subst hpi
        rw [manArrGetD_set_eq a p cur' 0 (by omega)]
        refine ⟨fun t ht => hle' t (by omega), ?_⟩
        rcases hwit' with hz | ⟨t, ht, hte⟩
        · exact Or.inl hz
        · exact Or.inr ⟨t, by omega, hte⟩
      · rw [manArrGetD_set_ne a i p cur' 0 hpi]
        exact hdone p (by omega)
    have hsub := ih (i + 1) cur' (a.setIfInBounds i cur') (by omega)
      (by rw [Array.size_setIfInBounds, hsz])
      (fun t ht1 ht2 => by
        rw [manArrGetD_set_ne a i t cur' 0 (by omega)]; exact hrem t (by omega) ht2)
      hle' hwit' hdone'
    dsimp only at hsub
    exact ⟨hsub.1, by omega, hsub.2.2⟩

private theorem suffixMinAux_spec (a0 : Array ℕ) (inf : ℕ) (n : ℕ) :
    ∀ p cur (a : Array ℕ), p ≤ n → a.size = n + 1 →
      (∀ t < p, a.getD t 0 = a0.getD t 0) →
      (∀ t, p ≤ t → t ≤ n → cur ≤ a0.getD t 0) →
      (cur = inf ∨ ∃ t, p ≤ t ∧ t ≤ n ∧ cur = a0.getD t 0) →
      (∀ q, p ≤ q → q ≤ n →
        (∀ t, q < t → t ≤ n → a.getD q 0 ≤ a0.getD t 0) ∧
        (a.getD q 0 = inf ∨ ∃ t, q < t ∧ t ≤ n ∧ a.getD q 0 = a0.getD t 0)) →
      let res := (suffixMinAux p cur a).ret
      res.size = n + 1 ∧
      (suffixMinAux p cur a).time ≤ 2 * p ∧
      ∀ q ≤ n,
        (∀ t, q < t → t ≤ n → res.getD q 0 ≤ a0.getD t 0) ∧
        (res.getD q 0 = inf ∨ ∃ t, q < t ∧ t ≤ n ∧ res.getD q 0 = a0.getD t 0) := by
  intro p
  induction p with
  | zero =>
    intro cur a _ hsz _ _ _ hdone
    simp only [suffixMinAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, Nat.zero_le _, fun q hq => hdone q (Nat.zero_le _) hq⟩
  | succ p ih =>
    intro cur a hp hsz hrem hle hwit hdone
    unfold suffixMinAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrSetT_ret, arrSetT_time,
      arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
    have hget_p : a.getD p 0 = a0.getD p 0 := hrem p (by omega)
    rw [hget_p]
    set cur' := min cur (a0.getD p 0)
    have hle' : ∀ t, p ≤ t → t ≤ n → cur' ≤ a0.getD t 0 := by
      intro t ht1 ht2
      by_cases htp : t = p
      · subst htp; exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle t (by omega) ht2)
    have hwit' : cur' = inf ∨ ∃ t, p ≤ t ∧ t ≤ n ∧ cur' = a0.getD t 0 := by
      by_cases h : a0.getD p 0 ≤ cur
      · right; exact ⟨p, le_rfl, by omega, Nat.min_eq_right h⟩
      · rw [show cur' = cur from Nat.min_eq_left (by omega)]
        rcases hwit with hinf | ⟨t, ht1, ht2, hte⟩
        · exact Or.inl hinf
        · exact Or.inr ⟨t, by omega, ht2, hte⟩
    have hdone' : ∀ q, p ≤ q → q ≤ n →
        (∀ t, q < t → t ≤ n → (a.setIfInBounds p cur).getD q 0 ≤ a0.getD t 0) ∧
        ((a.setIfInBounds p cur).getD q 0 = inf ∨
          ∃ t, q < t ∧ t ≤ n ∧ (a.setIfInBounds p cur).getD q 0 = a0.getD t 0) := by
      intro q hq1 hq2
      by_cases hqp : q = p
      · subst hqp
        rw [manArrGetD_set_eq a q cur 0 (by omega)]
        exact ⟨fun t ht1 ht2 => hle t (by omega) ht2,
          hwit.elim Or.inl (fun ⟨t, ht1, ht2, hte⟩ => Or.inr ⟨t, by omega, ht2, hte⟩)⟩
      · rw [manArrGetD_set_ne a p q cur 0 hqp]
        exact hdone q (by omega) hq2
    have hsub := ih cur' (a.setIfInBounds p cur) (by omega)
      (by rw [Array.size_setIfInBounds, hsz])
      (fun t ht => by rw [manArrGetD_set_ne a p t cur 0 (by omega)]; exact hrem t (by omega))
      hle' hwit' hdone'
    dsimp only at hsub
    exact ⟨hsub.1, by omega, hsub.2.2⟩

/-- **Exact $O(1)$ Prefix Longest-Palindrome Table Specification**:
`buildUnchangedPalTableT T (manacher T)` runs in `≤ 17 * |T| + 8` time and `≤ 2 * (|T| + 1)`
words of space, and `longestPalPrefT` returns `(longestPalindrome (T.toList.take p)).length` in
`≤ 2` time for every `p ≤ |T|`. -/
theorem buildUnchangedPalTableT_spec (T rad : Array ℕ) (hrad : rad = manacher T) :
    let tbl := (buildUnchangedPalTableT T rad).ret
    (buildUnchangedPalTableT T rad).time ≤ 17 * T.size + 8 ∧
    tbl.wordSpace ≤ 2 * (T.size + 1) ∧
    ∀ p ≤ T.size,
      (longestPalPrefT tbl p).ret = (longestPalindrome (T.toList.take p)).length ∧
      (longestPalPrefT tbl p).time ≤ 2 := by
  set n := T.size
  unfold buildUnchangedPalTableT
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
    arrMkT_ret, arrMkT_time, arrGetT_ret, arrGetT_time, arrSetT_ret, arrSetT_time,
    show (default : ℕ) = 0 from rfl]
  by_cases hn0 : T.size = 0
  · have hTnil : T.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hn0)
    simp only [hn0, Nat.mul_zero, Nat.zero_sub, fillTableCentersAux, prefixMaxAux, suffixMinAux,
      TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
      arrGetT_ret, arrGetT_time, arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
    refine ⟨by omega, by unfold UnchangedPalTable.wordSpace; dsimp only [n]; simp; omega,
      fun p hp => ?_⟩
    have hp0 : p = 0 := by omega
    subst hp0
    have hlp0 : (longestPalindrome ([] : List ℕ)).length = 0 := by
      rcases longestPalindrome_isInfix ([] : List ℕ) with ⟨a, b, hab⟩
      have := congrArg List.length hab
      simp only [List.length_append, List.length_nil] at this; omega
    unfold longestPalPrefT
    simp [arrGetT_ret, arrGetT_time, hTnil, hlp0]
  · have hn_pos : 1 ≤ n := by omega
    have hfc := fillTableCentersAux_spec T rad hrad (2 * n - 1) 1
      (Array.replicate (n + 1) 0) (Array.replicate (n + 1) (2 * n)) le_rfl (by omega)
      Array.size_replicate Array.size_replicate (fun R hR =>
        ⟨fun _ hx1 hx2 _ => by omega, Or.inl (by simp [Array.getD]),
          Or.inl (by simp [Array.getD, show R < n + 1 by omega]; rfl)⟩)
    dsimp only at hfc
    set mp1 := (fillTableCentersAux rad 1 (2 * n - 1) (Array.replicate (n + 1) 0)
      (Array.replicate (n + 1) (2 * n))).ret.1
    set mc1 := (fillTableCentersAux rad 1 (2 * n - 1) (Array.replicate (n + 1) 0)
      (Array.replicate (n + 1) (2 * n))).ret.2
    have hpm := prefixMaxAux_spec mp1 (n + 1) 0 0 mp1 (by omega) rfl (fun _ _ _ => rfl)
      (fun _ h => by omega) (Or.inl rfl) (fun _ h => by omega)
    dsimp only at hpm
    set mp := (prefixMaxAux 0 (n + 1) 0 mp1).ret
    have hsm := suffixMinAux_spec mc1 (2 * n) n n (mc1.getD n 0) (mc1.setIfInBounds n (2 * n))
      le_rfl (by rw [Array.size_setIfInBounds, hfc.2.1])
      (fun t ht => manArrGetD_set_ne mc1 n t (2 * n) 0 (by omega))
      (fun t ht1 ht2 => by rw [show t = n by omega])
      (Or.inr ⟨n, le_rfl, le_rfl, rfl⟩)
      (fun q hq1 hq2 => by
        have hqn : q = n := by omega
        subst hqn
        rw [manArrGetD_set_eq mc1 n (2 * n) 0 (by omega)]
        exact ⟨fun _ ht1 ht2 => by omega, Or.inl rfl⟩)
    dsimp only at hsm
    set mc := (suffixMinAux n (mc1.getD n 0) (mc1.setIfInBounds n (2 * n))).ret
    refine ⟨?_, ?_, ?_⟩
    · have ht1 := hfc.2.2.1; have ht2 := hpm.2.1; have ht3 := hsm.2.1
      dsimp only [n] at ht1 ht2 ht3 ⊢; omega
    · unfold UnchangedPalTable.wordSpace
      have hs1 := hpm.1; rw [hfc.1] at hs1; have hs2 := hsm.1
      dsimp only [n] at hs1 hs2 ⊢; omega
    · intro p hp
      unfold longestPalPrefT
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
        arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
      refine ⟨?_, by omega⟩
      set a := mp.getD p 0
      set c := mc.getD p 0
      set b := if c < 2 * p then 2 * p - c else 0
      have hle_lp : max a b ≤ (longestPalindrome (T.toList.take p)).length := by
        apply max_le
        · have hpm_p := (hpm.2.2 p (by omega)).2
          rcases hpm_p with ha0 | ⟨R, hRp, haR⟩
          · rw [show a = 0 from ha0]; exact Nat.zero_le _
          · rcases (hfc.2.2.2 R (by omega)).2.1 with hR0 | ⟨x, hx1, hx2, hxR, hxs⟩
            · rw [show a = 0 by dsimp only [a]; rw [haR, hR0]]; exact Nat.zero_le _
            · have hrad_le := radius_le_half T.toList x
              have hpal_T : (T.toList.extract (x / 2 - radius T.toList x)
                  ((x + 1) / 2 + radius T.toList x)).Palindrome :=
                (palindrome_extract_iff_le_radius (by omega) (by simp; omega)).mpr
                  (by rw [show x / 2 - radius T.toList x + ((x + 1) / 2 + radius T.toList x) =
                    x by omega]; omega)
              have hex_eq : (T.toList.take p).extract (x / 2 - radius T.toList x)
                  ((x + 1) / 2 + radius T.toList x) =
                  T.toList.extract (x / 2 - radius T.toList x) ((x + 1) / 2 +
                    radius T.toList x) := by
                rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.drop_take,
                  List.take_take]
                congr 2; omega
              have hinf : T.toList.extract (x / 2 - radius T.toList x)
                  ((x + 1) / 2 + radius T.toList x) <:+: T.toList.take p := by
                rw [← hex_eq]; exact extract_isInfix_of_le _ (by omega)
              have hlen_ex : (T.toList.extract (x / 2 - radius T.toList x)
                  ((x + 1) / 2 + radius T.toList x)).length = a := by
                dsimp only [a]; rw [length_extract_eq, haR, hxs]; simp; omega
              rw [← hlen_ex]
              exact length_le_longestPalindrome hinf hpal_T
        · dsimp only [b]
          by_cases hcp : c < 2 * p
          · simp only [hcp, ↓reduceIte]
            rcases (hsm.2.2 p hp).2 with hinf | ⟨R, hRp, hRn, hcR⟩
            · omega
            · rcases (hfc.2.2.2 R hRn).2.2 with hRinf | ⟨x, hx1, hx2, hxR, hcx⟩
              · have : c = 2 * T.size := by dsimp only [c]; rw [hcR, hRinf]
                omega
              · have hcx' : c = x := by dsimp only [c]; rw [hcR, hcx]
                subst hcx'
                have hrad_le := radius_le_half T.toList c
                have hpal_T : (T.toList.extract (c - p) p).Palindrome := by
                  rw [palindrome_extract_iff_le_radius (by omega) (by simp; omega),
                    show c - p + p = c by omega]
                  omega
                have hex_eq : (T.toList.take p).extract (c - p) p = T.toList.extract (c - p) p := by
                  rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.drop_take,
                    List.take_take]
                  congr 2; omega
                have hinf : T.toList.extract (c - p) p <:+: T.toList.take p := by
                  rw [← hex_eq]; exact extract_isInfix_of_le _ (by omega)
                have hlen_ex : (T.toList.extract (c - p) p).length = 2 * p - c := by
                  rw [length_extract_eq]; simp; omega
                rw [← hlen_ex]
                exact length_le_longestPalindrome hinf hpal_T
          · simp only [hcp, ↓reduceIte]; exact Nat.zero_le _
      have hge_lp : (longestPalindrome (T.toList.take p)).length ≤ max a b := by
        set u := longestPalindrome (T.toList.take p)
        by_cases hu0 : u.length = 0
        · rw [hu0]; exact Nat.zero_le _
        · have hinf := longestPalindrome_isInfix (T.toList.take p)
          have hpal := palindrome_longestPalindrome (T.toList.take p)
          rcases hinf with ⟨s1, s2, hs12⟩
          set l := s1.length
          set r := s1.length + u.length
          have hlr : l ≤ r := by omega
          have hr_le : r ≤ p := by
            have := congrArg List.length hs12
            simp only [List.length_append, List.length_take, Array.length_toList] at this
            have hu_len : (longestPalindrome (T.toList.take p)).length = u.length := rfl
            rw [hu_len] at this; omega
          have hu_eq : T.toList.extract l r = u := by
            have h1 : (T.toList.take p).extract l r = u := by
              rw [List.extract_eq_take_drop, ← hs12, List.append_assoc,
                List.drop_left' (show s1.length = l from rfl),
                List.take_left' (show (longestPalindrome (T.toList.take p)).length = r - l by
                  change u.length = r - l; omega)]
            rw [← h1, List.extract_eq_take_drop, List.extract_eq_take_drop, List.drop_take,
              List.take_take]
            congr 2; omega
          have hpal_T : (T.toList.extract l r).Palindrome := hu_eq.symm ▸ hpal
          set x := l + r
          have hx1 : 1 ≤ x := by omega
          have hx2 : x < 2 * n := by omega
          have hrad_ge : (r - l) / 2 ≤ radius T.toList x := by
            have h_rad := (palindrome_extract_iff_le_radius (w := T.toList) (a := l) (b := r)
              hlr (by simp; omega)).mp hpal_T
            have hlx : l + r = x := rfl
            rw [hlx] at h_rad; omega
          set Rx := (x + 1) / 2 + radius T.toList x
          have hRx_le : Rx ≤ n := by
            have := add_radius_le_length T.toList (c := x) (by simp; omega)
            simpa only [Array.length_toList] using this
          have hx_spec := (hfc.2.2.2 Rx hRx_le).1 x hx1 hx2 rfl
          by_cases hRxp : Rx ≤ p
          · have hle_a : 2 * radius T.toList x + x % 2 ≤ a :=
              hx_spec.1.trans ((hpm.2.2 p (by omega)).1 Rx hRxp)
            have : u.length ≤ a := by omega
            exact this.trans (le_max_left _ _)
          · have hc_le_x : c ≤ x := (hsm.2.2 p hp).1 Rx (by omega) hRx_le |>.trans hx_spec.2
            have hcp : c < 2 * p := by omega
            have hb_eq : b = 2 * p - c := by dsimp only [b]; simp [hcp]
            have : u.length ≤ b := by omega
            exact this.trans (le_max_right _ _)
      exact Nat.le_antisymm hle_lp hge_lp

end

end Papers.arxiv_1901_10722


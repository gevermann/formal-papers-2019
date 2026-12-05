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
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import Papers.arxiv_1901_10722.Defs
public import Papers.arxiv_1901_10722.LCEIndex
import CslibFrontier.Foundations.Data.List.CommonPrefix
import Papers.arxiv_1901_10722.PalGroups

/-!
# Efficient Batched Extension (Lemma 3)

This module formalizes the two query-side suffix/LCE algorithms of Funakoshi et al.:

* **Lemma 3** (`lem:efficient_batched_extension`, `main.tex:364-372`): given any list of `f`
  palindrome lengths `s ≤ i_b` in arbitrary order, `efficientBatchedExtensionT` computes all `f`
  extension lengths `extLcp (T[0..i_b)) (X ++ T[i_e..n)) s` in `O(f + |X|)` total time using
  `O(1)` leftward and outward LCE queries (`LCEIndex`).
* **Lemma 7** (`lem:find_W`, `main.tex:669-672`): `buildSparseSAT` constructs in `O(n)` total time
  and space the sparse suffix arrays `A_i` and sparse LCP arrays `L_i` of the group-prefix strings
  `W_r` for all `0 ≤ i ≤ n` by one bucketed scan over `lce.saRev`, and `findWT` locates an argmax
  `jStar` maximizing `lcp(W_{A_i[j]}, X ++ T[i_e..n))` in `O(|X| + log log n)` time via
  Manber–Myers binary search accelerated by `leftLCET` and `outLCET`.
* Also exports the shared array-update helper `arrGetD_set_eq_s` used across `SparseSuffixSearch`,
  `BitmaskTable`, and `GroupTreeBuild`.
-/

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray

public section

/-! ## Validity Bundles for Upstream Indices -/

/-- Semantic validity predicate for an `LCEIndex` built on `T : Array ℕ`. -/
@[expose] def LCEValid (T : Array ℕ) (lce : LCEIndex) : Prop :=
  lce.len = T.size ∧
  lce.text = T ∧
  IsSuffixArray T.toList.reverse lce.saRev.toList ∧
  (∀ i j, (rightLCET lce i j).ret = rightLCE T.toList i j ∧ (rightLCET lce i j).time ≤ 20) ∧
  (∀ i j, (leftLCET lce i j).ret = leftLCE T.toList i j ∧ (leftLCET lce i j).time ≤ 20) ∧
  (∀ i j, (outLCET lce i j).ret = outLCE T.toList i j ∧ (outLCET lce i j).time ≤ 20)

/-! ## Elementary LCP Ultrametric and Lexicographic Order Lemmas -/

theorem lcpLen_ultrametric_le {α : Type*} [DecidableEq α] (a b c : List α) :
    min (List.lcpLen a b) (List.lcpLen b c) ≤ List.lcpLen a c := by
  have h1 := List.le_lcpLen_iff.mp (Nat.min_le_left (List.lcpLen a b) (List.lcpLen b c))
  have h2 := List.le_lcpLen_iff.mp (Nat.min_le_right (List.lcpLen a b) (List.lcpLen b c))
  exact List.le_lcpLen_iff.mpr ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

theorem lcpLen_eq_of_lt_left {α : Type*} [DecidableEq α] {a b c : List α}
    (h : List.lcpLen a b < List.lcpLen b c) : List.lcpLen a c = List.lcpLen a b := by
  have h1 : List.lcpLen a b ≤ List.lcpLen a c := by
    have := lcpLen_ultrametric_le a b c
    omega
  have h2 : List.lcpLen a c ≤ List.lcpLen a b := by
    by_contra hgt
    have hle : List.lcpLen a b + 1 ≤ min (List.lcpLen a c) (List.lcpLen c b) := by
      rw [List.lcpLen_comm c b]; omega
    have := lcpLen_ultrametric_le a c b
    omega
  omega

theorem getElem_eq_of_lt_lcpLen {α : Type*} [DecidableEq α] {u v : List α} {k : ℕ}
    (hk : k < List.lcpLen u v) :
    ∃ (hu : k < u.length) (hv : k < v.length), u[k]'hu = v[k]'hv := by
  obtain ⟨h1, h2, htake⟩ := List.le_lcpLen_iff.mp (show k + 1 ≤ List.lcpLen u v by omega)
  have hu : k < u.length := by omega
  have hv : k < v.length := by omega
  have hg := congrArg (·[k]?) htake
  simp only [List.getElem?_take_of_lt (by omega : k < k + 1),
    List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv, Option.some.injEq] at hg
  exact ⟨hu, hv, hg⟩

private theorem getElem_ne_of_eq_lcpLen {α : Type*} [DecidableEq α] {u v : List α}
    (hu : List.lcpLen u v < u.length) (hv : List.lcpLen u v < v.length) :
    u[List.lcpLen u v]'hu ≠ v[List.lcpLen u v]'hv := by
  intro heq
  set k := List.lcpLen u v
  have htake : u.take (k + 1) = v.take (k + 1) := by
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hu,
      List.getElem?_eq_getElem hv, Option.toList_some, Option.toList_some, heq]
    congr 1
    exact (List.le_lcpLen_iff.mp (le_refl k)).2.2
  have hle : k + 1 ≤ List.lcpLen u v := List.le_lcpLen_iff.mpr ⟨by omega, by omega, htake⟩
  omega

theorem lex_lt_iff_of_lcpLen : ∀ (u v : List ℕ),
    u < v ↔
      (List.lcpLen u v = u.length ∧ u.length < v.length) ∨
      (∃ (hu : List.lcpLen u v < u.length) (hv : List.lcpLen u v < v.length),
        u[List.lcpLen u v]'hu < v[List.lcpLen u v]'hv) := by
  intro u
  induction u with
  | nil =>
    intro v
    cases v with
    | nil => simp
    | cons b v =>
      simp only [List.lcpLen_nil_left, List.length_nil, List.length_cons, Nat.zero_lt_succ,
        and_self, true_or, iff_true]
      exact List.Lex.nil
  | cons a u ih =>
    intro v
    cases v with
    | nil =>
      constructor
      · intro h; cases h
      · rintro (⟨_, h⟩ | ⟨_, h, _⟩) <;> simp at h
    | cons b v =>
      have hcons : a :: u < b :: v ↔ a < b ∨ (a = b ∧ u < v) := by
        constructor
        · intro h; cases h with | rel h1 => exact Or.inl h1 | cons h2 => exact Or.inr ⟨rfl, h2⟩
        · rintro (h1 | ⟨rfl, h2⟩)
          · exact List.Lex.rel h1
          · exact List.Lex.cons h2
      rw [hcons]
      by_cases hab : a = b
      · subst hab
        have hlcp : List.lcpLen (a :: u) (a :: v) = List.lcpLen u v + 1 := by
          have h1 : List.lcpLen u v + 1 ≤ List.lcpLen (a :: u) (a :: v) := by
            obtain ⟨hu, hv, ht⟩ := List.le_lcpLen_iff.mp (le_refl (List.lcpLen u v))
            exact List.le_lcpLen_iff.mpr ⟨by simp; omega, by simp; omega, by simp [ht]⟩
          have h2 : List.lcpLen (a :: u) (a :: v) ≤ List.lcpLen u v + 1 := by
            by_contra hgt
            obtain ⟨hu, hv, ht⟩ := List.le_lcpLen_iff.mp
              (show (List.lcpLen u v + 1) + 1 ≤ List.lcpLen (a :: u) (a :: v) by omega)
            simp only [List.length_cons, List.take_succ_cons, List.cons.injEq, true_and] at hu hv ht
            have := List.le_lcpLen_iff.mpr ⟨by omega, by omega, ht⟩
            omega
          omega
        rw [hlcp]
        simp only [Nat.lt_irrefl, false_or, true_and, List.length_cons, Nat.add_right_cancel_iff,
          Nat.add_lt_add_iff_right]
        rw [ih v]
        constructor
        · rintro (h1 | ⟨hu, hv, hlt⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨by omega, by omega, by simpa using hlt⟩
        · rintro (h1 | ⟨hu, hv, hlt⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨by omega, by omega, by simpa using hlt⟩
      · have hlcp : List.lcpLen (a :: u) (b :: v) = 0 := by
          by_contra hne
          obtain ⟨_, _, ht⟩ := List.le_lcpLen_iff.mp
            (show 1 ≤ List.lcpLen (a :: u) (b :: v) by omega)
          simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at ht
          exact hab ht
        rw [hlcp]
        simp only [hab, false_and, or_false, List.length_cons, Nat.zero_lt_succ, exists_true_left]
        constructor
        · intro hlt; exact Or.inr hlt
        · rintro (⟨h0, _⟩ | hlt)
          · omega
          · exact hlt

private theorem take_rev_drop_eq {α : Type*} (L : List α) {pos k : ℕ}
    (hk : k ≤ pos) (hpos : pos ≤ L.length) :
    (L.take pos).reverse.drop k = (L.take (pos - k)).reverse := by
  have hsplit : L.take pos = L.take (pos - k) ++ (L.drop (pos - k)).take k := by
    rw [← List.take_add, Nat.sub_add_cancel hk]
  have hlen : ((L.drop (pos - k)).take k).length = k := by
    rw [List.length_take, List.length_drop]; omega
  rw [hsplit, List.reverse_append, List.drop_left' (by rw [List.length_reverse]; exact hlen)]

private theorem getElem_take_rev {α : Type*} (L : List α) {pos k : ℕ}
    (hk : k < pos) (hpos : pos ≤ L.length) :
    (L.take pos).reverse[k]'(by simp; omega) = L[pos - 1 - k]'(by omega) := by
  rw [List.getElem_reverse, List.getElem_take]
  congr 1; simp; omega

theorem arrGetD_set_eq_s {α : Type*} (a : Array α) (i : ℕ) (v d : α) (hi : i < a.size) :
    (a.setIfInBounds i v).getD i d = v := by
  simp [Array.getD, Array.size_setIfInBounds, hi]

theorem arrGetD_set_ne_s {α : Type*} (a : Array α) (i j : ℕ) (v d : α) (hne : j ≠ i) :
    (a.setIfInBounds i v).getD j d = a.getD j d := by
  by_cases hj : j < a.size
  · simp [Array.getD, Array.size_setIfInBounds, hj,
      Array.getElem_setIfInBounds_ne (h := Ne.symm hne)]
  · simp [Array.getD, Array.size_setIfInBounds, hj]

theorem nestedArraySpace_set_push_s {α : Type*} (a : Array (Array α)) (i : ℕ) (v : α)
    (hi : i < a.size) :
    nestedArraySpace (a.setIfInBounds i ((a.getD i #[]).push v)) = nestedArraySpace a + 1 := by
  rw [nestedArraySpace_eq, nestedArraySpace_eq, Array.size_setIfInBounds]
  have hsum : ((a.setIfInBounds i ((a.getD i #[]).push v)).toList.map Array.size).sum =
      (a.toList.map Array.size).sum + 1 := by
    rw [Array.toList_setIfInBounds, List.map_set]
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

/-! ## Fast LCP and Lexicographic Comparison against `Z = X ++ T.drop i_e` -/

private def scanRevWithX (T : Array ℕ) (pos : ℕ) (X : Array ℕ) : ℕ → ℕ → TimeM ℕ ℕ
  | k, 0 => pure k
  | k, fuel + 1 =>
    if k < pos && k < X.size then do
      let a ← arrGetT T (pos - 1 - k)
      let b ← arrGetT X k
      if a = b then scanRevWithX T pos X (k + 1) fuel
      else pure k
    else pure k

private theorem scanRevWithX_spec (T : Array ℕ) (pos i_e : ℕ) (X : Array ℕ)
    (hpos : pos ≤ T.size) :
    let L := List.lcpLen (T.toList.take pos).reverse (X.toList ++ T.toList.drop i_e)
    ∀ fuel k, k + fuel = X.size → k ≤ L →
      (scanRevWithX T pos X k fuel).ret = min L X.size ∧
      (scanRevWithX T pos X k fuel).time ≤ 2 * (min L X.size - k) + 2 := by
  dsimp only
  set u := (T.toList.take pos).reverse
  set Z := X.toList ++ T.toList.drop i_e
  set L := List.lcpLen u Z
  have hu_len : u.length = pos := by simp [u, hpos]
  intro fuel
  induction fuel with
  | zero =>
    intro k hkf hkL
    have hk : k = X.size := by omega
    subst hk
    simp only [scanRevWithX, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, Nat.zero_le _⟩
  | succ fuel ih =>
    intro k hkf hkL
    have hkX : k < X.size := by omega
    unfold scanRevWithX
    by_cases hkp : k < pos
    · simp only [hkp, hkX, decide_true, Bool.and_self, ↓reduceIte,
        TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        show (default : ℕ) = 0 from rfl]
      have ha : T.getD (pos - 1 - k) 0 = u[k]'(by omega) := by
        dsimp only [u]
        rw [getElem_take_rev T.toList hkp (by simpa using hpos)]
        simp [Array.getD, show pos - 1 - k < T.size by omega]
      have hb : X.getD k 0 = Z[k]'(by simp [Z]; omega) := by
        dsimp only [Z]
        rw [List.getElem_append_left (by simpa using hkX)]
        simp [Array.getD, hkX]
      by_cases heq : T.getD (pos - 1 - k) 0 = X.getD k 0
      · simp only [heq, ↓reduceIte]
        have hk1 : k + 1 ≤ L := by
          obtain ⟨_, _, htk⟩ := List.le_lcpLen_iff.mp hkL
          apply List.le_lcpLen_iff.mpr
          refine ⟨by omega, by simp [Z]; omega, ?_⟩
          rw [List.take_add_one, List.take_add_one,
            List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp [Z]; omega),
            Option.toList_some, Option.toList_some, htk, ← ha, ← hb, heq]
        have hsub := ih (k + 1) (by omega) hk1
        exact ⟨hsub.1, by omega⟩
      · simp only [heq, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        have hLeq : L = k := by
          by_contra hne
          have hk1 : k < L := by omega
          obtain ⟨_, _, heq'⟩ := getElem_eq_of_lt_lcpLen hk1
          exact heq (by rw [ha, hb]; exact heq')
        exact ⟨by omega, by omega⟩
    · have hcond : (decide (k < pos) && decide (k < X.size)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      have hLle : L ≤ pos := by
        have := List.lcpLen_le_length_left u Z; omega
      exact ⟨by omega, by omega⟩

/-- Compute `lcp((T.take pos).reverse, X ++ T.drop i_e)` starting from a known lower bound `h0`,
using `scanRevWithX` inside `X` and a single `outLCET` call beyond `X`. -/
def lcpRevWithZT (lce : LCEIndex) (pos i_e : ℕ) (X : Array ℕ) (h0 : ℕ) : TimeM ℕ ℕ :=
  if h0 < X.size then do
    let k ← scanRevWithX lce.text pos X h0 (X.size - h0)
    if k < X.size then pure k
    else do
      let e ← outLCET lce (pos - X.size) i_e
      pure (X.size + e)
  else do
    let e ← outLCET lce (pos - X.size) i_e
    pure (X.size + e)

/-- Exactness and amortized time bound for `lcpRevWithZT`: charges at most
`2 * (min L |X| - min h0 |X|) + 22` ticks. -/
theorem lcpRevWithZT_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    {pos i_e h0 : ℕ} (X : Array ℕ) (hpos : pos ≤ T.size)
    (hh0 : h0 ≤ List.lcpLen (T.toList.take pos).reverse (X.toList ++ T.toList.drop i_e)) :
    let L := List.lcpLen (T.toList.take pos).reverse (X.toList ++ T.toList.drop i_e)
    (lcpRevWithZT lce pos i_e X h0).ret = L ∧
    (lcpRevWithZT lce pos i_e X h0).time ≤ 2 * (min L X.size - min h0 X.size) + 22 := by
  dsimp only
  set u := (T.toList.take pos).reverse
  set Z := X.toList ++ T.toList.drop i_e
  set L := List.lcpLen u Z
  have hge_X : X.size ≤ L → X.size + outLCE T.toList (pos - X.size) i_e = L := by
    intro hXL
    have hXp : X.size ≤ pos := by
      have h1 := List.lcpLen_le_length_left u Z
      have h2 : u.length = pos := by simp [u, hpos]
      change X.size ≤ u.lcpLen Z at hXL; omega
    have hsplit := List.lcpLen_eq_add_lcpLen_drop (u := u) (v := Z) (h := X.size) hXL
    rw [outLCE_eq, ← take_rev_drop_eq T.toList hXp (by simpa using hpos)]
    have hZd : Z.drop X.size = T.toList.drop i_e := by
      dsimp only [Z]; exact List.drop_left' Array.length_toList
    rw [← hZd]; exact hsplit.symm
  unfold lcpRevWithZT
  rw [hlce.2.1]
  by_cases hhX : h0 < X.size
  · simp only [hhX, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
    have hsc := scanRevWithX_spec T pos i_e X hpos (X.size - h0) h0 (by omega) hh0
    have hL_eq : (T.toList.take pos).reverse.lcpLen (X.toList ++ T.toList.drop i_e) = L := rfl
    rw [hL_eq] at hsc
    set k := (scanRevWithX T pos X h0 (X.size - h0)).ret
    by_cases hkX : k < X.size
    · simp only [hkX, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨by omega, by omega⟩
    · simp only [hkX, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
        TimeM.ret_pure, TimeM.time_pure]
      have hout := hlce.2.2.2.2.2 (pos - X.size) i_e
      rw [hout.1]
      exact ⟨hge_X (by omega), by omega⟩
  · simp only [hhX, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
      TimeM.ret_pure, TimeM.time_pure]
    have hout := hlce.2.2.2.2.2 (pos - X.size) i_e
    rw [hout.1]
    exact ⟨hge_X (by omega), by omega⟩

/-- Decide `(T.take pos).reverse < X ++ T.drop i_e` in `O(1)` (`≤ 3`) time given their exact LCP
length `L`. -/
def lexLtRevWithZT (lce : LCEIndex) (pos i_e : ℕ) (X : Array ℕ) (L : ℕ) : TimeM ℕ Bool :=
  let lenZ := X.size + (lce.len - i_e)
  if L = pos then tick1 (decide (pos < lenZ))
  else if L = lenZ then tick1 false
  else do
    let a ← arrGetT lce.text (pos - 1 - L)
    let b ← if L < X.size then arrGetT X L else arrGetT lce.text (i_e + (L - X.size))
    tick1 (decide (a < b))

theorem lexLtRevWithZT_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    {pos i_e : ℕ} (X : Array ℕ) (hpos : pos ≤ T.size) (hie : i_e ≤ T.size) :
    let u := (T.toList.take pos).reverse
    let Z := X.toList ++ T.toList.drop i_e
    let L := List.lcpLen u Z
    ((lexLtRevWithZT lce pos i_e X L).ret = true ↔ u < Z) ∧
    (lexLtRevWithZT lce pos i_e X L).time ≤ 3 := by
  dsimp only
  set u := (T.toList.take pos).reverse
  set Z := X.toList ++ T.toList.drop i_e
  set L := List.lcpLen u Z
  have hu_len : u.length = pos := by simp [u, hpos]
  have hZ_len : Z.length = X.size + (T.size - i_e) := by simp [Z]
  have hLu : L ≤ pos := by have := List.lcpLen_le_length_left u Z; omega
  have hLZ : L ≤ X.size + (T.size - i_e) := by have := List.lcpLen_le_length_right u Z; omega
  unfold lexLtRevWithZT
  rw [hlce.1, hlce.2.1]
  by_cases h1 : L = pos
  · simp only [h1, ↓reduceIte, tick1_ret, tick1_time, decide_eq_true_eq]
    refine ⟨?_, by omega⟩
    rw [lex_lt_iff_of_lcpLen u Z]
    constructor
    · intro hlt; exact Or.inl ⟨by change L = u.length; omega, by omega⟩
    · rintro (⟨_, hlt⟩ | ⟨hu, _, _⟩)
      · omega
      · change L < u.length at hu; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : L = X.size + (T.size - i_e)
    · simp only [h2, ↓reduceIte, tick1_ret, tick1_time, Bool.false_eq_true, false_iff]
      refine ⟨?_, by omega⟩
      rw [lex_lt_iff_of_lcpLen u Z]
      rintro (⟨h1', _⟩ | ⟨_, hv, _⟩)
      · change L = u.length at h1'; omega
      · change L < Z.length at hv; omega
    · simp only [h2, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        show (default : ℕ) = 0 from rfl]
      have hL_lt_u : L < u.length := by omega
      have hL_lt_Z : L < Z.length := by omega
      have ha : T.getD (pos - 1 - L) 0 = u[L]'hL_lt_u := by
        dsimp only [u]
        rw [getElem_take_rev T.toList (by omega) (by simpa using hpos)]
        simp [Array.getD, show pos - 1 - L < T.size by omega]
      have hiff_char : u[L]'hL_lt_u < Z[L]'hL_lt_Z ↔ u < Z := by
        rw [lex_lt_iff_of_lcpLen u Z]
        constructor
        · intro hlt; exact Or.inr ⟨hL_lt_u, hL_lt_Z, hlt⟩
        · rintro (⟨heq, _⟩ | ⟨_, _, hlt⟩)
          · change L = u.length at heq; omega
          · exact hlt
      by_cases hLX : L < X.size
      · simp only [hLX, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
          tick1_ret, tick1_time, decide_eq_true_eq, show (default : ℕ) = 0 from rfl]
        have hb : X.getD L 0 = Z[L]'hL_lt_Z := by
          dsimp only [Z]
          rw [List.getElem_append_left (by simpa using hLX)]
          simp [Array.getD, hLX]
        rw [ha, hb]; exact ⟨hiff_char, by omega⟩
      · simp only [hLX, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
          tick1_ret, tick1_time, decide_eq_true_eq, show (default : ℕ) = 0 from rfl]
        have hb : T.getD (i_e + (L - X.size)) 0 = Z[L]'hL_lt_Z := by
          dsimp only [Z]
          rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hLX), List.getElem_drop]
          simp [Array.getD, show i_e + (L - X.size) < T.size by omega]
        rw [ha, hb]; exact ⟨hiff_char, by omega⟩

/-! ## Lemma 3: Amortized $O(f + \ell)$ Batched Extension (`main.tex:364-372`) -/

private def batchExtAux (lce : LCEIndex) (i_b i_e : ℕ) (X S : Array ℕ) :
    ℕ → ℕ → ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, _, _, acc => pure acc
  | idx, fuel + 1, bestPos, bestTau, acc => do
    let s ← arrGetT S idx
    let pos := i_b - s
    if bestTau = 0 then do
      let lam ← lcpRevWithZT lce pos i_e X 0
      let acc' ← arrPushT acc lam
      batchExtAux lce i_b i_e X S (idx + 1) fuel pos lam acc'
    else do
      let delta ← leftLCET lce pos bestPos
      if delta < bestTau then do
        let acc' ← arrPushT acc delta
        batchExtAux lce i_b i_e X S (idx + 1) fuel bestPos bestTau acc'
      else do
        let lam ← lcpRevWithZT lce pos i_e X bestTau
        let acc' ← arrPushT acc lam
        batchExtAux lce i_b i_e X S (idx + 1) fuel pos lam acc'

/-- **Lemma 3** (`lem:efficient_batched_extension`, `main.tex:364-372`): compute the extension
radii `extLcp (T[0..i_b)) (X ++ T[i_e..n)) s` for an arbitrary array `S` of `f` palindrome lengths
`s ≤ i_b` in `O(f + |X|)` time. -/
def efficientBatchedExtensionT (lce : LCEIndex) (i_b i_e : ℕ) (X S : Array ℕ) :
    TimeM ℕ (Array ℕ) :=
  batchExtAux lce i_b i_e X S 0 S.size 0 0 #[]

private theorem extLcp_take_eq {α : Type*} [DecidableEq α] (T Z : List α) {i_b s : ℕ}
    (hib : i_b ≤ T.length) :
    extLcp (T.take i_b) Z s = List.lcpLen (T.take (i_b - s)).reverse Z := by
  rw [extLcp_eq, List.length_take_of_le hib, List.take_take, Nat.min_eq_left (Nat.sub_le i_b s)]

private theorem batchExtAux_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    (i_b i_e : ℕ) (X S : Array ℕ) (hib : i_b ≤ T.size)
    (hS : ∀ k < S.size, S.getD k 0 ≤ i_b) :
    let Y := T.toList.take i_b
    let Z := X.toList ++ T.toList.drop i_e
    ∀ fuel idx bestPos bestTau (acc : Array ℕ),
      idx + fuel = S.size →
      acc.size = idx →
      bestPos ≤ T.size →
      bestTau = List.lcpLen (T.toList.take bestPos).reverse Z →
      (∀ k < idx, acc.getD k 0 = extLcp Y Z (S.getD k 0)) →
      let res := (batchExtAux lce i_b i_e X S idx fuel bestPos bestTau acc).ret
      res.size = S.size ∧
      (batchExtAux lce i_b i_e X S idx fuel bestPos bestTau acc).time +
          2 * min bestTau X.size ≤ 46 * fuel + 2 * X.size ∧
      ∀ k < S.size, res.getD k 0 = extLcp Y Z (S.getD k 0) := by
  dsimp only
  set Y := T.toList.take i_b
  set Z := X.toList ++ T.toList.drop i_e
  intro fuel
  induction fuel with
  | zero =>
    intro idx bestPos bestTau acc hif hsz _ _ hinv
    have hidx : idx = S.size := by omega
    subst hidx
    simp only [batchExtAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, by omega, hinv⟩
  | succ fuel ih =>
    intro idx bestPos bestTau acc hif hsz hbp hbtau hinv
    have hidx : idx < S.size := by omega
    set s := S.getD idx 0
    have hs_le : s ≤ i_b := hS idx hidx
    set pos := i_b - s
    have hpos_le : pos ≤ T.size := by omega
    have hext_eq : extLcp Y Z s = List.lcpLen (T.toList.take pos).reverse Z :=
      extLcp_take_eq T.toList Z (by simpa using hib)
    have hpush_inv : ∀ (v : ℕ), v = extLcp Y Z s →
        ∀ k < idx + 1, (acc.push v).getD k 0 = extLcp Y Z (S.getD k 0) := by
      intro v hv k hk
      by_cases hki : k = idx
      · subst hki
        have : (acc.push v).getD k 0 = v := by
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega), Option.getD_some]
          simpa only [hsz] using Array.getElem_push_eq (xs := acc) (x := v)
        rw [this]; exact hv
      · have hlt : k < idx := by omega
        have : (acc.push v).getD k 0 = acc.getD k 0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega),
            Array.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some]
          exact Array.getElem_push_lt (by omega)
        rw [this]; exact hinv k hlt
    unfold batchExtAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    by_cases hbt0 : bestTau = 0
    · simp only [hbt0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      have hlcp := lcpRevWithZT_spec hlce (i_e := i_e) (h0 := 0) X hpos_le (Nat.zero_le _)
      set lam := (lcpRevWithZT lce pos i_e X 0).ret
      have hsub := ih (idx + 1) pos lam (acc.push lam) (by omega) (by rw [Array.size_push, hsz])
        hpos_le hlcp.1 (hpush_inv lam (by rw [hlcp.1, hext_eq]))
      have ht1 := hlcp.2; have ht2 := hsub.2.1
      rw [← hlcp.1] at ht1
      dsimp only [pos, s] at ht1 ht2 ⊢
      exact ⟨hsub.1, by omega, hsub.2.2⟩
    · simp only [hbt0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
      have hdel := hlce.2.2.2.2.1 pos bestPos
      set delta := (leftLCET lce pos bestPos).ret
      have hdel_eq : delta = List.lcpLen (T.toList.take pos).reverse
          (T.toList.take bestPos).reverse := by
        rw [hdel.1, leftLCE_eq]
      by_cases hlt : delta < bestTau
      · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
        have hlam_eq : delta = extLcp Y Z s := by
          rw [hext_eq, hdel_eq]
          exact (lcpLen_eq_of_lt_left (by rw [← hdel_eq, ← hbtau]; exact hlt)).symm
        have hsub := ih (idx + 1) bestPos bestTau (acc.push delta) (by omega)
          (by rw [Array.size_push, hsz]) hbp hbtau (hpush_inv delta hlam_eq)
        have ht1 := hdel.2; have ht2 := hsub.2.1; dsimp only [pos, s] at ht1 ht2 ⊢
        exact ⟨hsub.1, by omega, hsub.2.2⟩
      · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
        have hbt_le : bestTau ≤ List.lcpLen (T.toList.take pos).reverse Z := by
          have := lcpLen_ultrametric_le (T.toList.take pos).reverse
            (T.toList.take bestPos).reverse Z
          omega
        have hlcp := lcpRevWithZT_spec hlce (i_e := i_e) (h0 := bestTau) X hpos_le hbt_le
        set lam := (lcpRevWithZT lce pos i_e X bestTau).ret
        have hsub := ih (idx + 1) pos lam (acc.push lam) (by omega) (by rw [Array.size_push, hsz])
          hpos_le hlcp.1 (hpush_inv lam (by rw [hlcp.1, hext_eq]))
        have hbt_lam : bestTau ≤ lam := by rw [hlcp.1]; exact hbt_le
        have ht0 := hdel.2; have ht1 := hlcp.2; have ht2 := hsub.2.1
        rw [← hlcp.1] at ht1
        dsimp only [pos, s] at ht0 ht1 ht2 ⊢
        exact ⟨hsub.1, by omega, hsub.2.2⟩

/-- **Lemma 3** (`lem:efficient_batched_extension`, `main.tex:364-372`):
given any `S` of `f` palindrome lengths `≤ i_b` in arbitrary order, `efficientBatchedExtensionT`
computes `extLcp (T[0..i_b)) (X ++ T[i_e..n)) (S[k])` for every `k < f` in
`≤ 46 * f + 2 * |X|` time. -/
theorem efficientBatchedExtensionT_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    (i_b i_e : ℕ) (X S : Array ℕ) (hib : i_b ≤ T.size)
    (hS : ∀ k < S.size, S.getD k 0 ≤ i_b) :
    let Y := T.toList.take i_b
    let Z := X.toList ++ T.toList.drop i_e
    let res := (efficientBatchedExtensionT lce i_b i_e X S).ret
    res.size = S.size ∧
    (efficientBatchedExtensionT lce i_b i_e X S).time ≤ 46 * S.size + 2 * X.size ∧
    ∀ k < S.size, res.getD k 0 = extLcp Y Z (S.getD k 0) := by
  unfold efficientBatchedExtensionT
  have h := batchExtAux_spec hlce i_b i_e X S hib hS S.size 0 0 0 #[] (by omega) rfl
    (Nat.zero_le _) (by simp) (fun _ h => by omega)
  dsimp only at h
  exact ⟨h.1, by omega, h.2.2⟩

end

end Papers.arxiv_1901_10722

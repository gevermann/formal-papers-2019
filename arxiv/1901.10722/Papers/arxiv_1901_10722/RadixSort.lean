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

public import Papers.arxiv_1901_10722.Defs
import CslibFrontier.Algorithms.Sorting.Counting
import Mathlib.Data.Fintype.Card

/-!
# Linear-Time Stable Counting Sort and Polynomial-Alphabet Radix Reduction

Provides verified $O(n + K)$-time stable counting sort (`countingSortT`) and $O(d \cdot n)$-time
polynomial-alphabet reduction (`compressAlphabetT`) on `TimeM ℕ`, built on top of
`Cslib.Algorithms.CountingSort`.

## Main definitions

- `countingSortT`: stable $O(m + K)$-time counting sort of an index array `idxs` by `TimeM`-charged
  keys in `[0, K)`.
- `compressAlphabetT`: $d$-pass base-`(n + 1)` radix sort reducing any integer string `T` over
  `[0, (n + 1)^d)` to an order-isomorphic string over `[1, n]` in $O(d \cdot n)$ time and $O(n)$
  space.

## Main results

- `countingSortT_spec`: exact permutation, stability, sortedness, and $O(m + K)$ time bound.
- `compressAlphabetT_spec`: exact order-isomorphism, `[1, n]` range, and $O(d \cdot n)$ time bound.
-/

public section

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean
open Cslib.Algorithms.CountingSort

/-! ## Array & counting helpers -/

private theorem arrGetD_set_eq (a : Array ℕ) (i v : ℕ) (hi : i < a.size) :
    (a.setIfInBounds i v).getD i 0 = v := by
  simp [Array.getD, Array.size_setIfInBounds, hi]

private theorem arrGetD_set_ne (a : Array ℕ) (i j v : ℕ) (hne : j ≠ i) :
    (a.setIfInBounds i v).getD j 0 = a.getD j 0 := by
  simp only [Array.getD, Array.size_setIfInBounds]
  by_cases hj : j < a.size
  · simp [hj, Ne.symm hne]
  · simp only [hj, ↓reduceDIte]

private theorem arrGetD_push_lt (a : Array ℕ) (v i : ℕ) (hi : i < a.size) :
    (a.push v).getD i 0 = a.getD i 0 := by
  simp only [Array.getD, Array.size_push, hi, Nat.lt_succ_of_lt hi, ↓reduceDIte]
  exact Array.getElem_push_lt hi

private theorem arrGetD_push_eq (a : Array ℕ) (v : ℕ) :
    (a.push v).getD a.size 0 = v := by
  simp [Array.getD, Array.size_push]

private theorem list_count_eq_finset_card {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    a.toList.count x = (Finset.univ.filter fun i : Fin a.size => a[i.val] = x).card := by
  have h1 : a.toList = List.ofFn (fun i : Fin a.size => a[i.val]) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [h1, List.count_eq_countP]
  have hgen : ∀ (n : ℕ) (f : Fin n → α),
      (List.ofFn f).countP (fun y => y == x) =
      (Finset.univ.filter fun i : Fin n => f i = x).card := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [List.ofFn_succ, List.countP_cons, ih (fun i => f i.succ)]
      have hcard : (Finset.univ.filter fun i : Fin (n + 1) => f i = x).card =
          (if f 0 = x then 1 else 0) +
          (Finset.univ.filter fun i : Fin n => f i.succ = x).card := by
        have hpart : (Finset.univ.filter fun i : Fin (n + 1) => f i = x) =
            (if f 0 = x then {(0 : Fin (n + 1))} else ∅) ∪
            (Finset.univ.filter fun i : Fin n => f i.succ = x).map
              ⟨Fin.succ, Fin.succ_injective n⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          refine Fin.cases ?_ ?_ i
          · split_ifs with h0
            · simp [h0]
            · simp [h0]
          · intro j
            split_ifs with h0
            · simp [Fin.succ_ne_zero]
            · simp
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_map]
        · split_ifs <;> simp
        · rw [Finset.disjoint_left]
          intro z hz1 hz2
          split_ifs at hz1 with h0
          · simp only [Finset.mem_singleton] at hz1
            subst hz1
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk] at hz2
            obtain ⟨j, _, hj⟩ := hz2
            exact Fin.succ_ne_zero j hj
          · simp at hz1
      rw [hcard]
      by_cases h0 : f 0 = x
      · simp [h0]; omega
      · simp [h0]
  simpa using hgen a.size (fun i : Fin a.size => a[i.val])

private theorem array_perm_of_bijective {α : Type*} {a b : Array α}
    (hsz : b.size = a.size) (e : Fin a.size ≃ Fin a.size)
    (he : ∀ i : Fin a.size, b[(e i).val]'(by omega) = a[i.val]) :
    b.toList.Perm a.toList := by
  classical
  rw [List.perm_iff_count]
  intro x
  rw [list_count_eq_finset_card, list_count_eq_finset_card]
  refine Finset.card_bij (fun j _ => e.symm ⟨j.val, by omega⟩) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have h1 := he (e.symm ⟨j.val, by omega⟩)
    simp only [Equiv.apply_symm_apply] at h1
    rw [← h1, hj]
  · intro j1 _ j2 _ h
    have h1 := congrArg (fun z => (e z).val) h
    simp only [Equiv.apply_symm_apply] at h1
    exact Fin.ext h1
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨(e i).val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [he i, hi]
    · simp

/-! ## Stable $O(m + K)$-time counting sort -/

/-- Pass 1 of counting sort: count frequencies of keys in `idxs[i .. idxs.size)`. -/
private def countKeysAux (idxs : Array ℕ) (keyT : ℕ → TimeM ℕ ℕ) :
    ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, cnt => pure cnt
  | i, fuel + 1, cnt => do
    let x ← arrGetT idxs i
    let k ← keyT x
    let c ← arrGetT cnt k
    let cnt' ← arrSetT cnt k (c + 1)
    countKeysAux idxs keyT (i + 1) fuel cnt'

/-- Pass 2 of counting sort: exclusive prefix sums of `cnt[b .. K)`. -/
private def prefixSumAux (cnt : Array ℕ) :
    ℕ → ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, _, pos => pure pos
  | b, fuel + 1, acc, pos => do
    let pos' ← arrSetT pos b acc
    let cb ← arrGetT cnt b
    prefixSumAux cnt (b + 1) fuel (acc + cb) pos'

/-- Pass 3 of counting sort: stable scatter of `idxs[i .. idxs.size)` into `out`. -/
private def scatterAux (idxs : Array ℕ) (keyT : ℕ → TimeM ℕ ℕ) :
    ℕ → ℕ → Array ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, _, out => pure out
  | i, fuel + 1, pos, out => do
    let x ← arrGetT idxs i
    let k ← keyT x
    let p ← arrGetT pos k
    let out' ← arrSetT out p x
    let pos' ← arrSetT pos k (p + 1)
    scatterAux idxs keyT (i + 1) fuel pos' out'

/-- Stable counting sort of `idxs` by `TimeM`-charged keys in `[0, K)` in $O(|idxs| + K)$ time. -/
def countingSortT (idxs : Array ℕ) (keyT : ℕ → TimeM ℕ ℕ) (K : ℕ) : TimeM ℕ (Array ℕ) := do
  let m := idxs.size
  let cnt0 ← arrMkT K 0
  let cnt ← countKeysAux idxs keyT 0 m cnt0
  let pos0 ← arrMkT K 0
  let pos ← prefixSumAux cnt 0 K 0 pos0
  let out0 ← arrMkT m 0
  scatterAux idxs keyT 0 m pos out0

private theorem countKeysAux_spec (idxs : Array ℕ) (keyT : ℕ → TimeM ℕ ℕ) (key : ℕ → ℕ)
    (K cK : ℕ)
    (hkey : ∀ i < idxs.size,
      (keyT (idxs.getD i 0)).ret = key (idxs.getD i 0) ∧
      (keyT (idxs.getD i 0)).time ≤ cK ∧ key (idxs.getD i 0) < K) :
    ∀ fuel i (cnt : Array ℕ), i + fuel = idxs.size → cnt.size = K →
      (∀ b < K, cnt.getD b 0 = Nat.count (fun j => key (idxs.getD j 0) = b) i) →
      let res := (countKeysAux idxs keyT i fuel cnt).ret
      res.size = K ∧
      (countKeysAux idxs keyT i fuel cnt).time ≤ (3 + cK) * fuel ∧
      ∀ b < K, res.getD b 0 = Nat.count (fun j => key (idxs.getD j 0) = b) idxs.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro i cnt hif hsz hcnt
    have hi : i = idxs.size := by omega
    subst hi
    simp only [countKeysAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, Nat.zero_le _, hcnt⟩
  | succ fuel ih =>
    intro i cnt hif hsz hcnt
    unfold countKeysAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
    have hi : i < idxs.size := by omega
    obtain ⟨hk_ret, hk_time, hk_lt⟩ := hkey i hi
    rw [hk_ret]
    set k := key (idxs.getD i 0)
    have hcnt' : ∀ b < K, (cnt.setIfInBounds k (cnt.getD k 0 + 1)).getD b 0 =
        Nat.count (fun j => key (idxs.getD j 0) = b) (i + 1) := by
      intro b hb
      rw [Nat.count_succ]
      by_cases hbk : b = k
      · subst b
        rw [arrGetD_set_eq cnt k _ (by omega), hcnt k hb]
        simp only [k, ↓reduceIte]
      · rw [arrGetD_set_ne cnt k b _ hbk, hcnt b hb]
        have hne : ¬ key (idxs.getD i 0) = b := fun h => hbk h.symm
        simp only [hne, ↓reduceIte, Nat.add_zero]
    have hsub := ih (i + 1) (cnt.setIfInBounds k (cnt.getD k 0 + 1)) (by omega)
      (by rw [Array.size_setIfInBounds, hsz]) hcnt'
    dsimp only at hsub
    have hmul : (3 + cK) * (fuel + 1) = (3 + cK) * fuel + (3 + cK) := Nat.mul_succ _ _
    exact ⟨hsub.1, by omega, hsub.2.2⟩

private theorem prefixSumAux_spec (key' : ℕ → ℕ) (m K : ℕ) (cnt : Array ℕ)
    (hcnt : ∀ b < K, cnt.getD b 0 = Nat.count (fun j => key' j = b) m) :
    ∀ fuel b acc (pos : Array ℕ), b + fuel = K → pos.size = K →
      acc = Nat.count (fun j => key' j < b) m →
      (∀ t < b, pos.getD t 0 = Nat.count (fun j => key' j < t) m) →
      let res := (prefixSumAux cnt b fuel acc pos).ret
      res.size = K ∧
      (prefixSumAux cnt b fuel acc pos).time ≤ 2 * fuel ∧
      ∀ t < K, res.getD t 0 = Nat.count (fun j => key' j < t) m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b acc pos hbf hsz _ hpos
    have hb : b = K := by omega
    subst hb
    simp only [prefixSumAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, Nat.zero_le _, hpos⟩
  | succ fuel ih =>
    intro b acc pos hbf hsz hacc hpos
    unfold prefixSumAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrSetT_ret, arrSetT_time,
      arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
    have hb : b < K := by omega
    have hacc' : acc + cnt.getD b 0 = Nat.count (fun j => key' j < b + 1) m := by
      rw [hacc, hcnt b hb, count_lt_succ]
    have hpos' : ∀ t < b + 1, (pos.setIfInBounds b acc).getD t 0 =
        Nat.count (fun j => key' j < t) m := by
      intro t ht
      by_cases htb : t = b
      · subst htb
        rw [arrGetD_set_eq pos t acc (by omega), hacc]
      · rw [arrGetD_set_ne pos b t acc htb]
        exact hpos t (by omega)
    have hsub := ih (b + 1) (acc + cnt.getD b 0) (pos.setIfInBounds b acc) (by omega)
      (by rw [Array.size_setIfInBounds, hsz]) hacc' hpos'
    dsimp only at hsub
    exact ⟨hsub.1, by omega, hsub.2.2⟩

private theorem scatterAux_spec (idxs : Array ℕ) (keyT : ℕ → TimeM ℕ ℕ) (key : ℕ → ℕ)
    (K cK : ℕ)
    (hkey : ∀ i < idxs.size,
      (keyT (idxs.getD i 0)).ret = key (idxs.getD i 0) ∧
      (keyT (idxs.getD i 0)).time ≤ cK ∧ key (idxs.getD i 0) < K) :
    ∀ fuel i (pos out : Array ℕ), i + fuel = idxs.size → pos.size = K → out.size = idxs.size →
      (∀ b < K, pos.getD b 0 =
        Nat.count (fun j => key (idxs.getD j 0) < b) idxs.size +
        Nat.count (fun j => key (idxs.getD j 0) = b) i) →
      (∀ j < i, out.getD (position (fun t => key (idxs.getD t 0)) idxs.size j) 0 =
        idxs.getD j 0) →
      let res := (scatterAux idxs keyT i fuel pos out).ret
      res.size = idxs.size ∧
      (scatterAux idxs keyT i fuel pos out).time ≤ (4 + cK) * fuel ∧
      ∀ j < idxs.size, res.getD (position (fun t => key (idxs.getD t 0)) idxs.size j) 0 =
        idxs.getD j 0 := by
  set m := idxs.size
  set key' : ℕ → ℕ := fun j => key (idxs.getD j 0)
  intro fuel
  induction fuel with
  | zero =>
    intro i pos out hif _ hout _ hdone
    have hi : i = m := by omega
    subst hi
    simp only [scatterAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hout, Nat.zero_le _, hdone⟩
  | succ fuel ih =>
    intro i pos out hif hpsz hosz hpos hdone
    unfold scatterAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
    have hi : i < m := by omega
    obtain ⟨hk_ret, hk_time, hk_lt⟩ := hkey i hi
    rw [hk_ret]
    set k := key' i
    have hp_eq : pos.getD k 0 = position key' m i := by
      rw [hpos k hk_lt]; rfl
    have hp_lt : pos.getD k 0 < m := by
      rw [hp_eq]; exact position_lt key' hi
    have hpos' : ∀ b < K, (pos.setIfInBounds k (pos.getD k 0 + 1)).getD b 0 =
        Nat.count (fun j => key' j < b) m + Nat.count (fun j => key' j = b) (i + 1) := by
      intro b hb
      rw [Nat.count_succ]
      by_cases hbk : b = k
      · subst b
        rw [arrGetD_set_eq pos k _ (by omega), hpos k hb]
        have heq_k : key' i = k := rfl
        simp only [heq_k, ↓reduceIte]
        change Nat.count (fun j => key' j < k) m + Nat.count (fun j => key' j = k) i + 1 = _
        omega
      · rw [arrGetD_set_ne pos k b _ hbk, hpos b hb]
        have hne : ¬ key' i = b := fun h => hbk h.symm
        simp only [hne, ↓reduceIte, Nat.add_zero]
        rfl
    have hdone' : ∀ j < i + 1,
        (out.setIfInBounds (pos.getD k 0) (idxs.getD i 0)).getD (position key' m j) 0 =
          idxs.getD j 0 := by
      intro j hj
      by_cases hji : j = i
      · subst hji
        rw [← hp_eq, arrGetD_set_eq out (pos.getD k 0) _ (by omega)]
      · have hne_pos : position key' m j ≠ pos.getD k 0 := by
          rw [hp_eq]
          intro heq
          have hinj := position_injective key' m (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i, hi⟩) heq
          exact hji (congrArg Fin.val hinj)
        rw [arrGetD_set_ne out (pos.getD k 0) (position key' m j) _ hne_pos]
        exact hdone j (by omega)
    have hsub := ih (i + 1) (pos.setIfInBounds k (pos.getD k 0 + 1))
      (out.setIfInBounds (pos.getD k 0) (idxs.getD i 0)) (by omega)
      (by rw [Array.size_setIfInBounds, hpsz]) (by rw [Array.size_setIfInBounds, hosz]) hpos' hdone'
    dsimp only at hsub
    have hmul : (4 + cK) * (fuel + 1) = (4 + cK) * fuel + (4 + cK) := Nat.mul_succ _ _
    have ht_sub := hsub.2.1
    dsimp only [key', k] at ht_sub
    exact ⟨hsub.1, by omega, hsub.2.2⟩

/-- **Stable Counting Sort Specification**: `countingSortT` runs in $O(m + K)$ time, outputs a
permutation of `idxs` sorted by `key`, and stably preserves any pairwise order `R` on equal keys. -/
theorem countingSortT_spec (idxs : Array ℕ) (keyT : ℕ → TimeM ℕ ℕ) (key : ℕ → ℕ) (K cK : ℕ)
    (hkey : ∀ i < idxs.size,
      (keyT (idxs.getD i 0)).ret = key (idxs.getD i 0) ∧
      (keyT (idxs.getD i 0)).time ≤ cK ∧ key (idxs.getD i 0) < K) :
    let res := (countingSortT idxs keyT K).ret
    res.size = idxs.size ∧
    (countingSortT idxs keyT K).time ≤ (8 + 2 * cK) * idxs.size + 4 * K + 3 ∧
    res.toList.Perm idxs.toList ∧
    res.toList.Pairwise (fun a b => key a ≤ key b) ∧
    (∀ R : ℕ → ℕ → Prop, idxs.toList.Pairwise R →
      res.toList.Pairwise (fun a b => key a < key b ∨ (key a = key b ∧ R a b))) := by
  set m := idxs.size
  set key' : ℕ → ℕ := fun j => key (idxs.getD j 0)
  unfold countingSortT
  simp only [TimeM.ret_bind, TimeM.time_bind, arrMkT_ret, arrMkT_time]
  have h1 := countKeysAux_spec idxs keyT key K cK hkey m 0 (Array.replicate K 0)
    (by omega) Array.size_replicate (fun b hb => by simp [Array.getD, hb])
  dsimp only at h1
  set cnt := (countKeysAux idxs keyT 0 m (Array.replicate K 0)).ret
  have h2 := prefixSumAux_spec key' m K cnt h1.2.2 K 0 0 (Array.replicate K 0)
    (by omega) Array.size_replicate (by simp) (fun _ h => by omega)
  dsimp only at h2
  set pos := (prefixSumAux cnt 0 K 0 (Array.replicate K 0)).ret
  have h3 := scatterAux_spec idxs keyT key K cK hkey m 0 pos (Array.replicate m 0)
    (by omega) h2.1 Array.size_replicate
    (fun b hb => by rw [h2.2.2 b hb, Nat.count_zero, Nat.add_zero]) (fun _ h => by omega)
  dsimp only at h3
  set out := (scatterAux idxs keyT 0 m pos (Array.replicate m 0)).ret
  let e : Fin m ≃ Fin m :=
    Equiv.ofBijective (fun i : Fin m => ⟨position key' m i.val, position_lt key' i.isLt⟩)
      (position_bijective key' m)
  have he_get : ∀ i : Fin m, out[(e i).val]'(by omega) = idxs[i.val] := by
    intro i
    have h : out.getD (e i).val 0 = idxs.getD i.val 0 := h3.2.2 i.val i.isLt
    have hlt1 : (e i).val < out.size := by have := (e i).isLt; omega
    have hlt2 : i.val < idxs.size := i.isLt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt1, Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt2, Option.getD_some] at h
    exact h
  have hperm : out.toList.Perm idxs.toList := array_perm_of_bijective h3.1 e he_get
  have hstab : ∀ R : ℕ → ℕ → Prop, idxs.toList.Pairwise R →
      out.toList.Pairwise (fun a b => key a < key b ∨ (key a = key b ∧ R a b)) := by
    intro R hR
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    simp only [Array.length_toList] at hp hq
    have hp_m : p < m := by omega
    have hq_m : q < m := by omega
    set i := e.symm ⟨p, hp_m⟩
    set j := e.symm ⟨q, hq_m⟩
    have hi_e : (e i).val = p := by simp [i]
    have hj_e : (e j).val = q := by simp [j]
    have hgp : out.toList[p]'hp = idxs[i.val] := by
      have h := he_get i; simp only [Array.getElem_toList]; simpa [hi_e] using h
    have hgq : out.toList[q]'hq = idxs[j.val] := by
      have h := he_get j; simp only [Array.getElem_toList]; simpa [hj_e] using h
    rw [hgp, hgq]
    have hki : key idxs[i.val] = key' i.val := by
      dsimp only [key']
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem i.isLt, Option.getD_some]
    have hkj : key idxs[j.val] = key' j.val := by
      dsimp only [key']
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem j.isLt, Option.getD_some]
    rw [hki, hkj]
    rcases lt_trichotomy (key' i.val) (key' j.val) with hlt | heq | hgt
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      have hij : i.val < j.val := by
        rcases lt_trichotomy i.val j.val with h1 | h2 | h3'
        · exact h1
        · have : i = j := Fin.ext h2
          have : p = q := by rw [← hi_e, ← hj_e, this]
          omega
        · have hpos_lt : position key' m j.val < position key' m i.val :=
            position_lt_same key' m h3' heq.symm
          change (e j).val < (e i).val at hpos_lt
          rw [hi_e, hj_e] at hpos_lt; omega
      have hpw := List.pairwise_iff_getElem.mp hR i.val j.val
        (by rw [Array.length_toList]; exact i.isLt)
        (by rw [Array.length_toList]; exact j.isLt) hij
      simpa using hpw
    · have hpos_lt : position key' m j.val < position key' m i.val :=
        position_lt_key key' j.isLt hgt
      change (e j).val < (e i).val at hpos_lt
      rw [hi_e, hj_e] at hpos_lt; omega
  have hsorted : out.toList.Pairwise (fun a b => key a ≤ key b) := by
    have h := hstab (fun _ _ => True) (List.pairwise_of_forall (fun _ _ => trivial))
    exact h.imp (fun h' => by rcases h' with hlt | ⟨heq, _⟩ <;> omega)
  have ht1 := h1.2.1; have ht2 := h2.2.1; have ht3 := h3.2.1
  have hmul : (8 + 2 * cK) * m = m + (3 + cK) * m + (4 + cK) * m := by
    have h34 : (3 + cK) * m + (4 + cK) * m = (7 + 2 * cK) * m := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [Nat.add_assoc, h34, show 8 + 2 * cK = 1 + (7 + 2 * cK) by omega, Nat.add_mul, Nat.one_mul]
  dsimp only [m, cnt, pos] at ht1 ht2 ht3 hmul ⊢
  exact ⟨h3.1, by omega, hperm, hsorted, hstab⟩

/-! ## Polynomial-alphabet $O(d \cdot n)$ radix compression -/

/-- Build `#[0, 1, ..., n - 1]` in `n` time steps. -/
private def rangeArrAux : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | i, fuel + 1, acc => do
    let acc' ← arrPushT acc i
    rangeArrAux (i + 1) fuel acc'

private theorem rangeArrAux_spec :
    ∀ fuel i (acc : Array ℕ), acc.size = i →
      (∀ k < i, acc.getD k 0 = k) →
      let res := (rangeArrAux i fuel acc).ret
      res.size = i + fuel ∧
      (rangeArrAux i fuel acc).time = fuel ∧
      res.toList = List.range (i + fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc hsz hget
    simp only [rangeArrAux, TimeM.ret_pure, TimeM.time_pure, Nat.add_zero]
    refine ⟨hsz, trivial, ?_⟩
    apply List.ext_getElem
    · simp [hsz]
    · intro k hk1 hk2
      have h := hget k (by simp at hk1; omega)
      simpa [Array.getD, hsz, show k < i by simp at hk1; omega] using h
  | succ fuel ih =>
    intro i acc hsz hget
    unfold rangeArrAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
    have hget' : ∀ k < i + 1, (acc.push i).getD k 0 = k := by
      intro k hk
      by_cases hki : k < i
      · rw [arrGetD_push_lt acc i k (by omega), hget k hki]
      · have heq : k = i := by omega
        subst heq; rw [← hsz, arrGetD_push_eq]
    have hsub := ih (i + 1) (acc.push i) (by rw [Array.size_push, hsz]) hget'
    dsimp only at hsub
    rw [show i + 1 + fuel = i + (fuel + 1) by omega] at hsub
    exact ⟨hsub.1, by omega, hsub.2.2⟩

/-- Perform `rem` LSD radix-sort passes on `idxs` with base `base = T.size + 1` starting at
divisor `divPow = base ^ p`. -/
private def radixPassesAux (T : Array ℕ) (base : ℕ) :
    ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, _, idxs => pure idxs
  | rem + 1, divPow, idxs => do
    let idxs' ← countingSortT idxs (fun i => do
      let v ← arrGetT T i
      pure ((v / divPow) % base)) base
    radixPassesAux T base rem (divPow * base) idxs'

private theorem radixPassesAux_spec (T : Array ℕ) :
    ∀ rem p (idxs : Array ℕ),
      idxs.toList.Perm (List.range T.size) →
      idxs.toList.Pairwise
        (fun a b => T.getD a 0 % (T.size + 1) ^ p ≤ T.getD b 0 % (T.size + 1) ^ p) →
      let res := (radixPassesAux T (T.size + 1) rem ((T.size + 1) ^ p) idxs).ret
      res.toList.Perm (List.range T.size) ∧
      (radixPassesAux T (T.size + 1) rem ((T.size + 1) ^ p) idxs).time ≤
        14 * rem * (T.size + 1) ∧
      res.toList.Pairwise
        (fun a b => T.getD a 0 % (T.size + 1) ^ (p + rem) ≤
          T.getD b 0 % (T.size + 1) ^ (p + rem)) := by
  set base := T.size + 1
  have hbase_pos : 0 < base := Nat.succ_pos _
  intro rem
  induction rem with
  | zero =>
    intro p idxs hperm hpw
    simp only [radixPassesAux, TimeM.ret_pure, TimeM.time_pure, Nat.add_zero]
    exact ⟨hperm, Nat.zero_le _, hpw⟩
  | succ rem ih =>
    intro p idxs hperm hpw
    unfold radixPassesAux
    simp only [TimeM.ret_bind, TimeM.time_bind]
    have hsz : idxs.size = T.size := by
      have := hperm.length_eq; simpa using this
    let keyT : ℕ → TimeM ℕ ℕ := fun i => do
      let v ← arrGetT T i
      pure ((v / base ^ p) % base)
    let key : ℕ → ℕ := fun i => (T.getD i 0 / base ^ p) % base
    have hkey : ∀ i < idxs.size,
        (keyT (idxs.getD i 0)).ret = key (idxs.getD i 0) ∧
        (keyT (idxs.getD i 0)).time ≤ 1 ∧ key (idxs.getD i 0) < base := by
      intro i _
      refine ⟨?_, ?_, Nat.mod_lt _ hbase_pos⟩
      · simp only [keyT, key, TimeM.ret_bind, TimeM.ret_pure, arrGetT_ret,
          show (default : ℕ) = 0 from rfl]
      · simp only [keyT, TimeM.time_bind, TimeM.time_pure, arrGetT_time]; omega
    have hcs := countingSortT_spec idxs keyT key base 1 hkey
    dsimp only at hcs
    set idxs' := (countingSortT idxs keyT base).ret
    have hperm' : idxs'.toList.Perm (List.range T.size) := hcs.2.2.1.trans hperm
    have hpw' : idxs'.toList.Pairwise
        (fun a b => T.getD a 0 % base ^ (p + 1) ≤ T.getD b 0 % base ^ (p + 1)) := by
      have hst := hcs.2.2.2.2 _ hpw
      refine hst.imp (fun {a b} h => ?_)
      have hdecomp : ∀ x,
          x % base ^ (p + 1) = x % base ^ p + base ^ p * ((x / base ^ p) % base) := by
        intro x
        rw [Nat.pow_succ, Nat.mod_mul]
      rw [hdecomp (T.getD a 0), hdecomp (T.getD b 0)]
      have hpow_pos : 0 < base ^ p := Nat.pow_pos hbase_pos
      have hmod_lt : T.getD a 0 % base ^ p < base ^ p := Nat.mod_lt _ hpow_pos
      rcases h with hlt | ⟨heq, hle⟩
      · calc T.getD a 0 % base ^ p + base ^ p * (T.getD a 0 / base ^ p % base)
            ≤ base ^ p + base ^ p * key a := Nat.add_le_add_right hmod_lt.le _
          _ = base ^ p * (key a + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ base ^ p * key b := Nat.mul_le_mul_left _ hlt
          _ ≤ T.getD b 0 % base ^ p + base ^ p * key b := Nat.le_add_left _ _
      · dsimp only [key] at heq; rw [heq]; omega
    have hpow_eq : base ^ p * base = base ^ (p + 1) := (Nat.pow_succ base p).symm
    rw [hpow_eq]
    have hsub := ih (p + 1) idxs' hperm' hpw'
    dsimp only at hsub
    rw [show p + 1 + rem = p + (rem + 1) by omega] at hsub
    refine ⟨hsub.1, ?_, hsub.2.2⟩
    have ht1 := hcs.2.1; have ht2 := hsub.2.1
    have hmul : 14 * (rem + 1) * base = 14 * rem * base + 14 * base := by
      rw [show 14 * (rem + 1) = 14 * rem + 14 by omega, Nat.add_mul]
    dsimp only [base, keyT, idxs'] at ht1 ht2 hmul ⊢
    omega

/-- Assign 1-based dense ranks `1 .. n` along sorted indices `idxs`. -/
private def assignDenseRanksAux (T idxs : Array ℕ) :
    ℕ → ℕ → ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, _, _, out => pure out
  | r, fuel + 1, prevVal, curRank, out => do
    let idx ← arrGetT idxs r
    let v ← arrGetT T idx
    let rk := if v = prevVal then curRank else curRank + 1
    let out' ← arrSetT out idx rk
    assignDenseRanksAux T idxs (r + 1) fuel v rk out'

private theorem assignDenseRanksAux_spec (T idxs : Array ℕ)
    (hperm : idxs.toList.Perm (List.range T.size))
    (hsort : idxs.toList.Pairwise (fun a b => T.getD a 0 ≤ T.getD b 0)) :
    ∀ fuel r prevVal curRank (out : Array ℕ),
      r + fuel = T.size → out.size = T.size → 1 ≤ curRank → curRank ≤ r →
      prevVal = T.getD (idxs.getD (r - 1) 0) 0 →
      (∀ t < r, 1 ≤ out.getD (idxs.getD t 0) 0 ∧ out.getD (idxs.getD t 0) 0 ≤ curRank) →
      (∀ t < r, T.getD (idxs.getD t 0) 0 = prevVal ↔ out.getD (idxs.getD t 0) 0 = curRank) →
      (∀ t1 t2, t1 < r → t2 < r →
        (out.getD (idxs.getD t1 0) 0 < out.getD (idxs.getD t2 0) 0 ↔
          T.getD (idxs.getD t1 0) 0 < T.getD (idxs.getD t2 0) 0) ∧
        (out.getD (idxs.getD t1 0) 0 = out.getD (idxs.getD t2 0) 0 ↔
          T.getD (idxs.getD t1 0) 0 = T.getD (idxs.getD t2 0) 0)) →
      let res := (assignDenseRanksAux T idxs r fuel prevVal curRank out).ret
      res.size = T.size ∧
      (assignDenseRanksAux T idxs r fuel prevVal curRank out).time ≤ 3 * fuel ∧
      (∀ t < T.size, 1 ≤ res.getD (idxs.getD t 0) 0 ∧ res.getD (idxs.getD t 0) 0 ≤ T.size) ∧
      (∀ t1 t2, t1 < T.size → t2 < T.size →
        (res.getD (idxs.getD t1 0) 0 < res.getD (idxs.getD t2 0) 0 ↔
          T.getD (idxs.getD t1 0) 0 < T.getD (idxs.getD t2 0) 0) ∧
        (res.getD (idxs.getD t1 0) 0 = res.getD (idxs.getD t2 0) 0 ↔
          T.getD (idxs.getD t1 0) 0 = T.getD (idxs.getD t2 0) 0)) := by
  have hsz : idxs.size = T.size := by have := hperm.length_eq; simpa using this
  have hnd : idxs.toList.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hinj : ∀ t1 t2, t1 < T.size → t2 < T.size → idxs.getD t1 0 = idxs.getD t2 0 → t1 = t2 := by
    intro t1 t2 h1 h2 heq
    have h1' : t1 < idxs.toList.length := by simp [hsz, h1]
    have h2' : t2 < idxs.toList.length := by simp [hsz, h2]
    have hg : idxs.toList[t1]'h1' = idxs.toList[t2]'h2' := by
      simpa [Array.getD, hsz, h1, h2] using heq
    exact (hnd.getElem_inj_iff.mp hg)
  have hlt_T : ∀ t < T.size, idxs.getD t 0 < T.size := by
    intro t ht
    have hmem : idxs[t]'(by omega) ∈ idxs.toList := Array.getElem_mem_toList (by omega)
    have hr := List.mem_range.mp (hperm.mem_iff.mp hmem)
    simpa [Array.getD, hsz, ht] using hr
  have hmono : ∀ t1 t2, t1 < t2 → t2 < T.size →
      T.getD (idxs.getD t1 0) 0 ≤ T.getD (idxs.getD t2 0) 0 := by
    intro t1 t2 h12 h2
    have h := List.pairwise_iff_getElem.mp hsort t1 t2
      (by simp [hsz]; omega) (by simp [hsz, h2]) h12
    simpa [Array.getD, hsz, show t1 < T.size by omega, h2] using h
  intro fuel
  induction fuel with
  | zero =>
    intro r prevVal curRank out hrf hosz hcr1 hcr_le _ hbound _ hiso
    have hr : r = T.size := by omega
    subst hr
    simp only [assignDenseRanksAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hosz, Nat.zero_le _, fun t ht => ⟨(hbound t ht).1, (hbound t ht).2.trans hcr_le⟩, hiso⟩
  | succ fuel ih =>
    intro r prevVal curRank out hrf hosz hcr1 hcr_le hprev hbound htop hiso
    unfold assignDenseRanksAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
    have hr : r < T.size := by omega
    have hr_pos : 0 < r := by omega
    set idx := idxs.getD r 0
    set v := T.getD idx 0
    set rk := if v = prevVal then curRank else curRank + 1
    set out' := out.setIfInBounds idx rk
    have hprev_le_v : prevVal ≤ v := by
      rw [hprev]; exact hmono (r - 1) r (by omega) hr
    have hle_prev : ∀ t < r, T.getD (idxs.getD t 0) 0 ≤ prevVal := by
      intro t ht
      rw [hprev]
      by_cases hteq : t = r - 1
      · rw [hteq]
      · exact hmono t (r - 1) (by omega) (by omega)
    have hget_r : out'.getD idx 0 = rk := arrGetD_set_eq out idx rk (by rw [hosz]; exact hlt_T r hr)
    have hget_lt : ∀ t < r, out'.getD (idxs.getD t 0) 0 = out.getD (idxs.getD t 0) 0 := by
      intro t ht
      refine arrGetD_set_ne out idx (idxs.getD t 0) rk ?_
      intro heq; have := hinj t r (by omega) hr heq; omega
    have hrk1 : 1 ≤ rk := by dsimp only [rk]; split_ifs <;> omega
    have hrk_le : rk ≤ r + 1 := by dsimp only [rk]; split_ifs <;> omega
    have hbound' : ∀ t < r + 1, 1 ≤ out'.getD (idxs.getD t 0) 0 ∧
        out'.getD (idxs.getD t 0) 0 ≤ rk := by
      intro t ht
      by_cases htr : t = r
      · subst t; rw [hget_r]; exact ⟨hrk1, le_rfl⟩
      · rw [hget_lt t (by omega)]
        have hb := hbound t (by omega)
        exact ⟨hb.1, by dsimp only [rk]; split_ifs <;> omega⟩
    have htop' : ∀ t < r + 1, T.getD (idxs.getD t 0) 0 = v ↔ out'.getD (idxs.getD t 0) 0 = rk := by
      intro t ht
      by_cases htr : t = r
      · subst t; rw [hget_r]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [hget_lt t (by omega)]
        have hlt_r : t < r := by omega
        have htp := htop t hlt_r
        have hlp := hle_prev t hlt_r
        have hbd := hbound t hlt_r
        by_cases hveq : v = prevVal
        · simp only [rk, hveq, ↓reduceIte]; exact htp
        · simp only [rk, hveq, ↓reduceIte]
          constructor
          · intro heq; omega
          · intro heq; omega
    have hiso' : ∀ t1 t2, t1 < r + 1 → t2 < r + 1 →
        (out'.getD (idxs.getD t1 0) 0 < out'.getD (idxs.getD t2 0) 0 ↔
          T.getD (idxs.getD t1 0) 0 < T.getD (idxs.getD t2 0) 0) ∧
        (out'.getD (idxs.getD t1 0) 0 = out'.getD (idxs.getD t2 0) 0 ↔
          T.getD (idxs.getD t1 0) 0 = T.getD (idxs.getD t2 0) 0) := by
      intro t1 t2 h1 h2
      by_cases ht1 : t1 = r <;> by_cases ht2 : t2 = r
      · subst t1; subst t2; simp
      · subst t1
        have ht2' : t2 < r := by omega
        rw [hget_r, hget_lt t2 ht2']
        have hlp := hle_prev t2 ht2'
        have hbd := hbound t2 ht2'
        have htp := htop t2 ht2'
        have hv_def : T.getD (idxs.getD r 0) 0 = v := rfl
        rw [hv_def]
        by_cases hveq : v = prevVal
        · simp only [rk, hveq, ↓reduceIte]
          constructor
          · constructor <;> intro h <;> omega
          · constructor <;> intro h
            · exact (htp.mpr h.symm).symm
            · exact (htp.mp h.symm).symm
        · simp only [rk, hveq, ↓reduceIte]
          constructor <;> constructor <;> intro h <;> omega
      · subst t2
        have ht1' : t1 < r := by omega
        rw [hget_lt t1 ht1', hget_r]
        have hlp := hle_prev t1 ht1'
        have hbd := hbound t1 ht1'
        have htp := htop t1 ht1'
        have hv_def : T.getD (idxs.getD r 0) 0 = v := rfl
        rw [hv_def]
        by_cases hveq : v = prevVal
        · simp only [rk, hveq, ↓reduceIte]
          constructor
          · constructor <;> intro h
            · have hne : T.getD (idxs.getD t1 0) 0 ≠ prevVal := fun he => by
                have := htp.mp he; omega
              omega
            · have hne : out.getD (idxs.getD t1 0) 0 ≠ curRank := fun he => by
                have := htp.mpr he; omega
              omega
          · exact htp.symm
        · simp only [rk, hveq, ↓reduceIte]
          constructor
          · constructor <;> intro _ <;> omega
          · constructor <;> intro h <;> omega
      · rw [hget_lt t1 (by omega), hget_lt t2 (by omega)]
        exact hiso t1 t2 (by omega) (by omega)
    have hsub := ih (r + 1) v rk out' (by omega) (by rw [Array.size_setIfInBounds, hosz])
      hrk1 hrk_le (by simp [v, idx]) hbound' htop' hiso'
    dsimp only at hsub
    exact ⟨hsub.1, by omega, hsub.2.2.1, hsub.2.2.2⟩

/-- Compress an array `T` with entries `< (T.size + 1) ^ d` to an order-isomorphic array over
`[1, T.size]` in $O(d \cdot |T|)$ time and $O(|T|)$ space. -/
def compressAlphabetT (T : Array ℕ) (d : ℕ) : TimeM ℕ (Array ℕ) := do
  let n := T.size
  if n = 0 then
    pure #[]
  else
    let idxs0 ← rangeArrAux 0 n #[]
    let idxs ← radixPassesAux T (n + 1) d 1 idxs0
    let out0 ← arrMkT n 0
    let i0 ← arrGetT idxs 0
    let v0 ← arrGetT T i0
    let out1 ← arrSetT out0 i0 1
    assignDenseRanksAux T idxs 1 (n - 1) v0 1 out1

/-- **Polynomial-Alphabet Reduction Theorem**: for any array `T` whose entries are `< (|T| + 1)^d`,
`compressAlphabetT T d` runs in $O(d \cdot |T|)$ time (`≤ (14 * d + 6) * (|T| + 1)`) and returns an
order-isomorphic array of the same length over `[1, |T|]`. -/
theorem compressAlphabetT_spec (T : Array ℕ) (d : ℕ)
    (hbound : ∀ i < T.size, T.getD i 0 < (T.size + 1) ^ d) :
    let res := (compressAlphabetT T d).ret
    res.size = T.size ∧
    (compressAlphabetT T d).time ≤ (14 * d + 6) * (T.size + 1) ∧
    (∀ i < T.size, 1 ≤ res.getD i 0 ∧ res.getD i 0 ≤ T.size) ∧
    (∀ i < T.size, ∀ j < T.size,
      (res.getD i 0 < res.getD j 0 ↔ T.getD i 0 < T.getD j 0) ∧
      (res.getD i 0 = res.getD j 0 ↔ T.getD i 0 = T.getD j 0)) := by
  unfold compressAlphabetT
  by_cases hn0 : T.size = 0
  · simp only [hn0, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by simp, Nat.zero_le _, fun _ h => by omega, fun _ h => by omega⟩
  · simp only [hn0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrMkT_ret, arrMkT_time,
      arrGetT_ret, arrGetT_time, arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
    set n := T.size
    have hn_pos : 0 < n := by omega
    have hrange := rangeArrAux_spec n 0 #[] rfl (fun _ h => by omega)
    dsimp only at hrange
    rw [Nat.zero_add] at hrange
    set idxs0 := (rangeArrAux 0 n #[]).ret
    have hrad := radixPassesAux_spec T d 0 idxs0 (hrange.2.2 ▸ List.Perm.refl _)
      (by simp only [Nat.pow_zero, Nat.mod_one]; exact List.pairwise_of_forall (fun _ _ => le_rfl))
    dsimp only at hrad
    rw [Nat.pow_zero, Nat.zero_add] at hrad
    set idxs := (radixPassesAux T (n + 1) d 1 idxs0).ret
    have hperm : idxs.toList.Perm (List.range n) := hrad.1
    have hsz : idxs.size = n := by have := hperm.length_eq; simpa using this
    have hsort : idxs.toList.Pairwise (fun a b => T.getD a 0 ≤ T.getD b 0) := by
      refine hrad.2.2.imp_of_mem (fun {a b} ha hb hle => ?_)
      have ha_lt : a < n := List.mem_range.mp (hperm.mem_iff.mp ha)
      have hb_lt : b < n := List.mem_range.mp (hperm.mem_iff.mp hb)
      rwa [Nat.mod_eq_of_lt (hbound a ha_lt), Nat.mod_eq_of_lt (hbound b hb_lt)] at hle
    have hi0_lt : idxs.getD 0 0 < n := by
      have hmem : idxs[0]'(by omega) ∈ idxs.toList := Array.getElem_mem_toList (by omega)
      have hr := List.mem_range.mp (hperm.mem_iff.mp hmem)
      simpa [Array.getD, hsz, hn_pos] using hr
    set out1 := (Array.replicate n 0).setIfInBounds (idxs.getD 0 0) 1
    have hout1_sz : out1.size = n := by rw [Array.size_setIfInBounds, Array.size_replicate]
    have hout1_0 : out1.getD (idxs.getD 0 0) 0 = 1 :=
      arrGetD_set_eq (Array.replicate n 0) (idxs.getD 0 0) 1
        (by rw [Array.size_replicate]; exact hi0_lt)
    have hassign := assignDenseRanksAux_spec T idxs hperm hsort (n - 1) 1 (T.getD (idxs.getD 0 0) 0)
      1 out1 (by omega) hout1_sz le_rfl le_rfl rfl
      (fun t ht => by
        have ht0 : t = 0 := by omega
        subst ht0; rw [hout1_0]; exact ⟨le_rfl, le_rfl⟩)
      (fun t ht => by
        have ht0 : t = 0 := by omega
        subst ht0; rw [hout1_0]; simp)
      (fun t1 t2 h1 h2 => by
        have ht1 : t1 = 0 := by omega
        have ht2 : t2 = 0 := by omega
        subst ht1; subst ht2; simp)
    dsimp only at hassign
    have hsurj : ∀ i < n, ∃ t < n, idxs.getD t 0 = i := by
      intro i hi
      have hmem : i ∈ idxs.toList := hperm.mem_iff.mpr (List.mem_range.mpr hi)
      obtain ⟨t, ht, hti⟩ := List.getElem_of_mem hmem
      refine ⟨t, by simpa [hsz] using ht, ?_⟩
      simpa [Array.getD, hsz, show t < n by simpa [hsz] using ht] using hti
    refine ⟨hassign.1, ?_, ?_, ?_⟩
    · have ht0 := hrange.2.1; have ht1 := hrad.2.1; have ht2 := hassign.2.1
      have hmul : (14 * d + 6) * (n + 1) = 14 * d * (n + 1) + 6 * (n + 1) := Nat.add_mul _ _ _
      dsimp only [n] at ht0 ht1 ht2 hmul ⊢
      omega
    · intro i hi
      obtain ⟨t, ht, rfl⟩ := hsurj i hi
      exact hassign.2.2.1 t ht
    · intro i hi j hj
      obtain ⟨t1, ht1, rfl⟩ := hsurj i hi
      obtain ⟨t2, ht2, rfl⟩ := hsurj j hj
      exact hassign.2.2.2 t1 t2 ht1 ht2

end Papers.arxiv_1901_10722

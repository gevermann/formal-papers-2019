module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Baier, Thomas Büchler, Enno Ohlebusch,
   Pascal Weber, "Edge minimization in de Bruijn graphs", arXiv:1911.00044,
   https://arxiv.org/abs/1911.00044. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_00044.Defs
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Count
import Mathlib.Data.List.Rotate

/-!
# Rotation-Trie Geometry, Weiner Links, and Lemma 1 (`arXiv:1911.00044`)

This module establishes the structural properties of the rotation-trie `RT(S)` and proves Lemma 1
(`lem-edgeWL`, `main.tex:277-304`):

* `bwtMatrix_nodup`, `pairwise_lt_bwtMatrix`: all `|S|` rotations of a null-terminated string are
  distinct and strictly sorted (`main.tex:249-251`).
* `kmerSet_eq_rtLevel`: `𝒦_k(S) = RT_k(S)` (`main.tex:269-275`).
* Interval containment, disjointness, child partitioning, sibling order, and strict level growth
  (`card_rtLevel_succ_eq_add_hasRightSibling`, `card_rtLevel_lt_succ_of_lt_length`).
* `mem_weinerChars_iff_exists_leaf`, `mem_weinerChars_iff_exists_bwtLast`,
  `hasUniqueWeinerLink_of_length_eq`.
* `lem_edgeWL`: Lemma 1 (`main.tex:277-304`).
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler List

variable {α : Type*} [LinearOrder α]

/-! ## Uniqueness of rotations and `k`-mer bijection -/

/-- For a null-terminated string `S`, `r ∈ bwtMatrix S` iff `r = S.rotate i` for some `i < |S|`. -/
theorem mem_bwtMatrix_iff_exists_rotate {S : List α} (hS : IsNullTerminated S) {r : List α} :
    r ∈ bwtMatrix S ↔ ∃ i < S.length, S.rotate i = r := by
  rw [(bwtMatrix_perm S).mem_iff, cyclicPermutations_eq_map_rotate hS.ne_nil, List.mem_map]
  simp only [List.mem_range]

/-- Every cyclic rotation `S.rotate i` lies in `bwtMatrix S` when `S` is null-terminated. -/
theorem rotate_mem_bwtMatrix {S : List α} (hS : IsNullTerminated S) (i : ℕ) :
    S.rotate i ∈ bwtMatrix S := by
  rw [mem_bwtMatrix_iff_exists_rotate hS]
  exact ⟨i % S.length, Nat.mod_lt i hS.length_pos, List.rotate_mod S i⟩

/-- Rotating a row of `bwtMatrix S` by any shift stays in `bwtMatrix S`. -/
theorem rotate_mem_bwtMatrix_of_mem {S : List α} (hS : IsNullTerminated S) {r : List α}
    (hr : r ∈ bwtMatrix S) (s : ℕ) :
    r.rotate s ∈ bwtMatrix S := by
  obtain ⟨i, _, rfl⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
  rw [List.rotate_rotate]
  exact rotate_mem_bwtMatrix hS (i + s)

/-- All rotations in `bwtMatrix S` are pairwise distinct when `S` is null-terminated
(`main.tex:249-251`). -/
theorem bwtMatrix_nodup {S : List α} (hS : IsNullTerminated S) :
    (bwtMatrix S).Nodup := by
  rw [(bwtMatrix_perm S).nodup_iff, cyclicPermutations_eq_map_rotate hS.ne_nil,
    List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  exact hS.rotate_injective hi hj heq

/-- For a null-terminated string `S`, `bwtMatrix S` is strictly lexicographically sorted. -/
theorem pairwise_lt_bwtMatrix {S : List α} (hS : IsNullTerminated S) :
    (bwtMatrix S).Pairwise (· < ·) :=
  ((pairwise_bwtMatrix S).and (bwtMatrix_nodup hS)).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

/-- A null-terminated string of length `≥ 2` has at least two nodes at level 1
(`main.tex:750-751`). -/
theorem two_le_card_rtLevel_one {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length) :
    2 ≤ (rtLevel S 1).card := by
  have h0 : [S[0]'(by omega)] ∈ rtLevel S 1 := by
    refine mem_rtLevel_iff.mpr ⟨S, mem_bwtMatrix_self S, ?_⟩
    cases S with
    | nil => exact absurd rfl hS.ne_nil
    | cons a t => rfl
  have hlast : [S.getLast hS.ne_nil] ∈ rtLevel S 1 := by
    refine mem_rtLevel_iff.mpr ⟨S.rotate (S.length - 1), rotate_mem_bwtMatrix hS _, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_take, List.length_rotate, List.length_singleton]; omega
    · intro j hj _
      have hj0 : j = 0 := by simp only [List.length_take, List.length_rotate] at hj; omega
      subst hj0
      rw [List.getElem_take, List.getElem_rotate, List.getElem_singleton, List.getLast_eq_getElem]
      congr 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hne : [S[0]'(by omega)] ≠ [S.getLast hS.ne_nil] := fun h =>
    hS.getElem_ne_getLast (by omega) (List.cons.inj h).1
  have hsub : ({[S[0]'(by omega)], [S.getLast hS.ne_nil]} : Finset (List α)) ⊆ rtLevel S 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({[S[0]'(by omega)], [S.getLast hS.ne_nil]} : Finset (List α)).card :=
        (Finset.card_pair hne).symm
    _ ≤ (rtLevel S 1).card := Finset.card_le_card hsub

/-- **Fact (`main.tex:269-275`)**: For `k ≤ |S|`, the `k`-mers `𝒦` of `G_k(S)` coincide identically
with the level-`k` nodes `RT_k(S)` of the rotation-trie `RT(S)`. -/
theorem kmerSet_eq_rtLevel {S : List α} (hS : IsNullTerminated S) {k : ℕ} (hk : k ≤ S.length) :
    kmerSet S k = rtLevel S k := by
  ext u
  rw [mem_kmerSet_iff, mem_rtLevel_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨S.rotate i, rotate_mem_bwtMatrix hS i,
      (cyclicSlice_eq_take_rotate hi hk (by omega) hk).symm⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
    exact ⟨i, hi, cyclicSlice_eq_take_rotate hi hk (by omega) hk⟩

/-! ## Rotation-trie level partitions, intervals, and sibling geometry -/

/-- Every node in `RT_k(S)` (`k ≤ |S|`) belongs to `RT(S)`. -/
theorem mem_rtNodes_of_mem_rtLevel {S : List α} {k : ℕ} {u : List α}
    (hk : k ≤ S.length) (hu : u ∈ rtLevel S k) :
    u ∈ rtNodes S :=
  mem_rtNodes_iff.mpr ⟨k, hk, hu⟩

/-- Any prefix of a node in `RT(S)` is also in `RT(S)`. -/
theorem mem_rtNodes_of_prefix {S : List α} {u v : List α}
    (hv : v ∈ rtNodes S) (huv : u <+: v) :
    u ∈ rtNodes S := by
  obtain ⟨r, hr, hvr⟩ := mem_rtNodes_iff_isPrefix.mp hv
  exact mem_rtNodes_iff_isPrefix.mpr ⟨r, hr, huv.trans hvr⟩

/-- Two distinct nodes at the same level have disjoint intervals ordered consistently with
lexicographic order. -/
theorem rtRb_lt_rtLb_of_lt {S : List α} {k : ℕ} {u v : List α}
    (hk : k ≤ S.length) (hu : u ∈ rtLevel S k) (hv : v ∈ rtLevel S k) (huv : u < v) :
    rtRb S u < rtLb S v := by
  have huN := mem_rtNodes_of_mem_rtLevel hk hu
  have hvN := mem_rtNodes_of_mem_rtLevel hk hv
  have hlu : u.length = k := length_of_mem_rtLevel hk hu
  have hlv : v.length = k := length_of_mem_rtLevel hk hv
  have hrb_lt : rtRb S u < (bwtMatrix S).length := rtRb_lt_length_bwtMatrix huN
  have hlb_lt : rtLb S v < (bwtMatrix S).length :=
    lt_of_le_of_lt (rtLb_le_rtRb hvN) (rtRb_lt_length_bwtMatrix hvN)
  have hrow_u : (bwtMatrix S)[rtRb S u].take u.length = u :=
    (take_getElem_bwtMatrix_eq_iff huN hrb_lt).mpr ⟨rtLb_le_rtRb huN, le_rfl⟩
  have hrow_v : (bwtMatrix S)[rtLb S v].take v.length = v :=
    (take_getElem_bwtMatrix_eq_iff hvN hlb_lt).mpr ⟨le_rfl, rtLb_le_rtRb hvN⟩
  by_contra hge
  have hle : rtLb S v ≤ rtRb S u := by omega
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hvu : v = u := by
      rw [← hrow_v, hlv, ← hlu, ← hrow_u]
      congr 2
    exact huv.ne' hvu
  · have hpw := List.pairwise_iff_getElem.mp (pairwise_bwtMatrix S)
      (rtLb S v) (rtRb S u) hlb_lt hrb_lt hlt
    have htake := List.take_le_take_of_le hpw k
    rw [← hlv, hrow_v, hlv, ← hlu, hrow_u] at htake
    exact not_le_of_gt huv htake

/-- A child's interval is contained in its parent's interval. -/
theorem rtInterval_subset_of_prefix {S : List α} {u v : List α}
    (hv : v ∈ rtNodes S) (huv : u <+: v) :
    rtLb S u ≤ rtLb S v ∧ rtRb S v ≤ rtRb S u := by
  have hu : u ∈ rtNodes S := mem_rtNodes_of_prefix hv huv
  have hlv_lt : rtLb S v < (bwtMatrix S).length :=
    lt_of_le_of_lt (rtLb_le_rtRb hv) (rtRb_lt_length_bwtMatrix hv)
  have hrv_lt : rtRb S v < (bwtMatrix S).length := rtRb_lt_length_bwtMatrix hv
  have hrow_lb : (bwtMatrix S)[rtLb S v].take v.length = v :=
    (take_getElem_bwtMatrix_eq_iff hv hlv_lt).mpr ⟨le_rfl, rtLb_le_rtRb hv⟩
  have hrow_rb : (bwtMatrix S)[rtRb S v].take v.length = v :=
    (take_getElem_bwtMatrix_eq_iff hv hrv_lt).mpr ⟨rtLb_le_rtRb hv, le_rfl⟩
  have htake_u_of_v : ∀ r : List α, r.take v.length = v → r.take u.length = u := by
    intro r hr
    obtain ⟨t, rfl⟩ := huv
    have h1 : (r.take (u ++ t).length).take u.length = (u ++ t).take u.length :=
      congrArg (·.take u.length) hr
    rw [List.take_take, Nat.min_eq_left (by simp), List.take_left] at h1
    exact h1
  have h1 := (take_getElem_bwtMatrix_eq_iff hu hlv_lt).mp (htake_u_of_v _ hrow_lb)
  have h2 := (take_getElem_bwtMatrix_eq_iff hu hrv_lt).mp (htake_u_of_v _ hrow_rb)
  exact ⟨h1.1, h2.2⟩

/-- `rtSize S u` equals the cardinality of rows in `bwtMatrix S` with prefix `u`, expressed as a
`Finset` cardinality over `Fin (bwtMatrix S).length`. -/
theorem rtSize_eq_card_finset {S : List α} {u : List α} (hu : u ∈ rtNodes S) :
    rtSize S u =
      ((Finset.univ : Finset (Fin (bwtMatrix S).length)).filter
        fun r => (bwtMatrix S)[r.val].take u.length = u).card := by
  have hfilt : ((Finset.univ : Finset (Fin (bwtMatrix S).length)).filter
      fun r => (bwtMatrix S)[r.val].take u.length = u) =
      (Finset.univ : Finset (Fin (bwtMatrix S).length)).filter
        fun r => rtLb S u ≤ r.val ∧ r.val ≤ rtRb S u := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact take_getElem_bwtMatrix_eq_iff hu r.isLt
  rw [hfilt]
  have hcard : ((Finset.univ : Finset (Fin (bwtMatrix S).length)).filter
      fun r => rtLb S u ≤ r.val ∧ r.val ≤ rtRb S u).card =
      (Finset.Icc (rtLb S u) (rtRb S u)).card := by
    refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ h
      exact Fin.ext h
    · intro b hb
      rw [Finset.mem_Icc] at hb
      have hblt : b < (bwtMatrix S).length := lt_of_le_of_lt hb.2 (rtRb_lt_length_bwtMatrix hu)
      refine ⟨⟨b, hblt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hb
  rw [hcard, Nat.card_Icc, rtRb_add_one hu]
  omega

/-- The sum of `rtSize` over all nodes at level `k` equals `|S|`. -/
theorem sum_rtSize_rtLevel {S : List α} (hS : IsNullTerminated S) {k : ℕ} (hk : k ≤ S.length) :
    ∑ u ∈ rtLevel S k, rtSize S u = S.length := by
  have hlen : (bwtMatrix S).length = S.length := length_bwtMatrix hS.ne_nil
  have hsum : ∑ u ∈ rtLevel S k, rtSize S u =
      ∑ u ∈ rtLevel S k,
        ((Finset.univ : Finset (Fin (bwtMatrix S).length)).filter
          fun r => (bwtMatrix S)[r.val].take k = u).card := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [rtSize_eq_card_finset (mem_rtNodes_of_mem_rtLevel hk hu), length_of_mem_rtLevel hk hu]
  rw [hsum, ← Finset.card_biUnion]
  · have huniv : (rtLevel S k).biUnion (fun u =>
        (Finset.univ : Finset (Fin (bwtMatrix S).length)).filter
          fun r => (bwtMatrix S)[r.val].take k = u) = Finset.univ := by
      ext r
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨(bwtMatrix S)[r.val].take k,
        mem_rtLevel_iff.mpr ⟨(bwtMatrix S)[r.val], List.getElem_mem r.isLt, rfl⟩, rfl⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin, hlen]
  · intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    exact hne (hr₁.symm.trans hr₂)

/-- Every node at level `k < |S|` has at least one child at level `k + 1`. -/
theorem rtChildren_nonempty {S : List α} {k : ℕ} {u : List α}
    (hk : k < S.length) (hu : u ∈ rtLevel S k) :
    (rtChildren S u).Nonempty := by
  obtain ⟨r, hr, rfl⟩ := mem_rtLevel_iff.mp hu
  have hlen : r.length = S.length := length_of_mem_bwtMatrix hr
  have hlen_u : (r.take k).length = k := by rw [List.length_take]; omega
  refine ⟨r.take (k + 1), mem_rtChildren_iff.mpr ⟨?_, ?_⟩⟩
  · rw [hlen_u]; exact mem_rtLevel_iff.mpr ⟨r, hr, rfl⟩
  · exact List.take_prefix_take_left (Nat.le_succ k)

/-- If `v ∈ rtLevel S (k + 1)` with `k + 1 ≤ |S|`, then `v ∈ rtChildren S (rtParent v)`. -/
theorem mem_rtChildren_rtParent {S : List α} {k : ℕ} {v : List α}
    (hk : k + 1 ≤ S.length) (hv : v ∈ rtLevel S (k + 1)) :
    v ∈ rtChildren S (rtParent v) := by
  have hlen : v.length = k + 1 := length_of_mem_rtLevel hk hv
  rw [mem_rtChildren_iff, length_rtParent, hlen, Nat.add_sub_cancel]
  exact ⟨hv, rtParent_prefix v⟩

/-- Every child `v ∈ rtChildren S u` has `rtParent v = u` (for `|u| < |S|`). -/
theorem rtParent_of_mem_rtChildren {S : List α} {u v : List α}
    (hu : u.length < S.length) (hv : v ∈ rtChildren S u) :
    rtParent v = u := by
  rw [mem_rtChildren_iff] at hv
  have hlen : v.length = u.length + 1 := length_of_mem_rtLevel (by omega) hv.1
  obtain ⟨t, rfl⟩ := hv.2
  have ht : t.length = 1 := by simp only [List.length_append] at hlen; omega
  match t, ht with
  | [a], _ => exact rtParent_append_singleton u a

/-- `rtLevel S (k + 1)` is the disjoint union of `rtChildren S z` over `z ∈ rtLevel S k`. -/
theorem rtLevel_succ_eq_biUnion_rtChildren {S : List α} {k : ℕ} (hk : k < S.length) :
    rtLevel S (k + 1) = (rtLevel S k).biUnion (rtChildren S) := by
  ext v
  rw [Finset.mem_biUnion]
  constructor
  · intro hv
    exact ⟨rtParent v, rtParent_mem_rtLevel (by omega) hv, mem_rtChildren_rtParent (by omega) hv⟩
  · rintro ⟨z, hz, hv⟩
    rw [mem_rtChildren_iff, length_of_mem_rtLevel (by omega) hz] at hv
    exact hv.1

/-- Distinct nodes at level `k` have disjoint child sets. -/
theorem disjoint_rtChildren {S : List α} {k : ℕ} {z₁ z₂ : List α}
    (hk : k < S.length) (hz₁ : z₁ ∈ rtLevel S k) (hz₂ : z₂ ∈ rtLevel S k) (hne : z₁ ≠ z₂) :
    Disjoint (rtChildren S z₁) (rtChildren S z₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have h1 := rtParent_of_mem_rtChildren (by rw [length_of_mem_rtLevel (by omega) hz₁]; omega) hv₁
  have h2 := rtParent_of_mem_rtChildren (by rw [length_of_mem_rtLevel (by omega) hz₂]; omega) hv₂
  exact hne (h1.symm.trans h2)

/-- The sum of subtree sizes of the children of `u` equals the subtree size of `u`. -/
theorem sum_rtSize_rtChildren {S : List α} {k : ℕ} {u : List α}
    (hk : k < S.length) (hu : u ∈ rtLevel S k) :
    ∑ v ∈ rtChildren S u, rtSize S v = rtSize S u := by
  have huN := mem_rtNodes_of_mem_rtLevel (by omega) hu
  have hlu : u.length = k := length_of_mem_rtLevel (by omega) hu
  have hsum : ∑ v ∈ rtChildren S u, rtSize S v =
      ∑ v ∈ rtChildren S u,
        ((Finset.univ : Finset (Fin (bwtMatrix S).length)).filter
          fun r => (bwtMatrix S)[r.val].take (k + 1) = v).card := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [mem_rtChildren_iff, hlu] at hv
    rw [rtSize_eq_card_finset (mem_rtNodes_of_mem_rtLevel (by omega) hv.1),
      length_of_mem_rtLevel (by omega) hv.1]
  rw [hsum, ← Finset.card_biUnion]
  · rw [rtSize_eq_card_finset huN, hlu]
    congr 1
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, hr⟩
      rw [mem_rtChildren_iff, hlu] at hv
      have h1 : ((bwtMatrix S)[r.val].take (k + 1)).take k = v.take k := congrArg (·.take k) hr
      rw [List.take_take, Nat.min_eq_left (Nat.le_succ k)] at h1
      obtain ⟨t, rfl⟩ := hv.2
      rw [h1, ← hlu, List.take_left]
    · intro hr
      refine ⟨(bwtMatrix S)[r.val].take (k + 1), ?_, rfl⟩
      rw [mem_rtChildren_iff, hlu]
      refine ⟨mem_rtLevel_iff.mpr ⟨(bwtMatrix S)[r.val], List.getElem_mem r.isLt, rfl⟩, ?_⟩
      rw [← hr]
      exact List.take_prefix_take_left (Nat.le_succ k)
  · intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    exact hne (hr₁.symm.trans hr₂)

/-- A node `v ∈ rtLevel S (k + 1)` is the rightmost child of its parent iff
`rb(v) = rb(parent v)`. -/
theorem rtIsRightmostSibling_iff_rtRb_eq {S : List α} {k : ℕ} {v : List α}
    (hk : k + 1 ≤ S.length) (hv : v ∈ rtLevel S (k + 1)) :
    rtIsRightmostSibling S v ↔ rtRb S v = rtRb S (rtParent v) := by
  have hvN := mem_rtNodes_of_mem_rtLevel hk hv
  have hp := rtParent_mem_rtLevel hk hv
  have hpN := mem_rtNodes_of_mem_rtLevel (by omega) hp
  have hlp : (rtParent v).length = k := length_of_mem_rtLevel (by omega) hp
  have hsub := rtInterval_subset_of_prefix hvN (rtParent_prefix v)
  constructor
  · intro hrm
    have hrm' := (rtIsRightmostSibling_iff S v).mp hrm
    have hrb_lt : rtRb S (rtParent v) < (bwtMatrix S).length := rtRb_lt_length_bwtMatrix hpN
    have hrow : (bwtMatrix S)[rtRb S (rtParent v)].take k = rtParent v := by
      rw [← hlp]
      exact (take_getElem_bwtMatrix_eq_iff hpN hrb_lt).mpr ⟨rtLb_le_rtRb hpN, le_rfl⟩
    let w := (bwtMatrix S)[rtRb S (rtParent v)].take (k + 1)
    have hw_lvl : w ∈ rtLevel S (k + 1) := mem_rtLevel_iff.mpr ⟨_, List.getElem_mem hrb_lt, rfl⟩
    have hw_mem : w ∈ rtChildren S (rtParent v) := by
      rw [mem_rtChildren_iff, hlp]
      refine ⟨hw_lvl, ?_⟩
      rw [← hrow]
      exact List.take_prefix_take_left (Nat.le_succ k)
    have hw_le : w ≤ v := hrm' w hw_mem
    have hwN := mem_rtNodes_of_mem_rtLevel hk hw_lvl
    have hlw : w.length = k + 1 := length_of_mem_rtLevel hk hw_lvl
    have hrb_in_w : rtLb S w ≤ rtRb S (rtParent v) ∧ rtRb S (rtParent v) ≤ rtRb S w :=
      (take_getElem_bwtMatrix_eq_iff hwN hrb_lt).mp (by rw [hlw])
    rcases eq_or_lt_of_le hw_le with heq | hlt
    · rw [heq] at hrb_in_w
      omega
    · have := rtRb_lt_rtLb_of_lt hk hw_lvl hv hlt
      have := rtLb_le_rtRb hvN
      omega
  · intro heq
    rw [rtIsRightmostSibling_iff]
    intro w hw
    by_contra hgt
    push Not at hgt
    have hw_lvl : w ∈ rtLevel S (k + 1) := by
      rw [mem_rtChildren_iff, hlp] at hw; exact hw.1
    have hlt := rtRb_lt_rtLb_of_lt hk hv hw_lvl hgt
    have hw_sub := rtInterval_subset_of_prefix (mem_rtNodes_of_mem_rtLevel hk hw_lvl)
      (mem_rtChildren_iff.mp hw).2
    have := rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel hk hw_lvl)
    omega

/-- A node `v ∈ rtLevel S (k + 1)` is the leftmost child of its parent iff
`lb(v) = lb(parent v)`. -/
theorem rtIsLeftmostSibling_iff_rtLb_eq {S : List α} {k : ℕ} {v : List α}
    (hk : k + 1 ≤ S.length) (hv : v ∈ rtLevel S (k + 1)) :
    (∀ w ∈ rtChildren S (rtParent v), v ≤ w) ↔ rtLb S v = rtLb S (rtParent v) := by
  have hvN := mem_rtNodes_of_mem_rtLevel hk hv
  have hp := rtParent_mem_rtLevel hk hv
  have hpN := mem_rtNodes_of_mem_rtLevel (by omega) hp
  have hlp : (rtParent v).length = k := length_of_mem_rtLevel (by omega) hp
  have hsub := rtInterval_subset_of_prefix hvN (rtParent_prefix v)
  constructor
  · intro hlm
    have hlb_lt : rtLb S (rtParent v) < (bwtMatrix S).length :=
      lt_of_le_of_lt (rtLb_le_rtRb hpN) (rtRb_lt_length_bwtMatrix hpN)
    have hrow : (bwtMatrix S)[rtLb S (rtParent v)].take k = rtParent v := by
      rw [← hlp]
      exact (take_getElem_bwtMatrix_eq_iff hpN hlb_lt).mpr ⟨le_rfl, rtLb_le_rtRb hpN⟩
    let w := (bwtMatrix S)[rtLb S (rtParent v)].take (k + 1)
    have hw_lvl : w ∈ rtLevel S (k + 1) := mem_rtLevel_iff.mpr ⟨_, List.getElem_mem hlb_lt, rfl⟩
    have hw_mem : w ∈ rtChildren S (rtParent v) := by
      rw [mem_rtChildren_iff, hlp]
      refine ⟨hw_lvl, ?_⟩
      rw [← hrow]
      exact List.take_prefix_take_left (Nat.le_succ k)
    have hv_le : v ≤ w := hlm w hw_mem
    have hwN := mem_rtNodes_of_mem_rtLevel hk hw_lvl
    have hlw : w.length = k + 1 := length_of_mem_rtLevel hk hw_lvl
    have hlb_in_w : rtLb S w ≤ rtLb S (rtParent v) ∧ rtLb S (rtParent v) ≤ rtRb S w :=
      (take_getElem_bwtMatrix_eq_iff hwN hlb_lt).mp (by rw [hlw])
    rcases eq_or_lt_of_le hv_le with heq | hlt
    · rw [← heq] at hlb_in_w
      omega
    · have := rtRb_lt_rtLb_of_lt hk hv hw_lvl hlt
      have := rtLb_le_rtRb hvN
      omega
  · intro heq w hw
    by_contra hlt
    push Not at hlt
    have hw_lvl : w ∈ rtLevel S (k + 1) := by
      rw [mem_rtChildren_iff, hlp] at hw; exact hw.1
    have hrb_lt := rtRb_lt_rtLb_of_lt hk hw_lvl hv hlt
    have hw_sub := rtInterval_subset_of_prefix (mem_rtNodes_of_mem_rtLevel hk hw_lvl)
      (mem_rtChildren_iff.mp hw).2
    have := rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel hk hw_lvl)
    omega

/-- A node `v ∈ rtLevel S (k + 1)` has no siblings iff its interval equals its parent's interval. -/
theorem not_rtHasSiblings_iff_interval_eq {S : List α} {k : ℕ} {v : List α}
    (hk : k + 1 ≤ S.length) (hv : v ∈ rtLevel S (k + 1)) :
    ¬ rtHasSiblings S v ↔ rtLb S v = rtLb S (rtParent v) ∧ rtRb S v = rtRb S (rtParent v) := by
  have hmem := mem_rtChildren_rtParent hk hv
  rw [← rtIsLeftmostSibling_iff_rtLb_eq hk hv, ← rtIsRightmostSibling_iff_rtRb_eq hk hv,
    rtHasSiblings_iff, rtIsRightmostSibling_iff]
  constructor
  · intro h
    have hcard : (rtChildren S (rtParent v)).card = 1 := by
      have hpos : 0 < (rtChildren S (rtParent v)).card := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hvw : v = w := Finset.mem_singleton.mp (hw ▸ hmem)
    subst hvw
    simp [hw]
  · rintro ⟨hlm, hrm⟩ hgt
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne hgt v
    exact hne (le_antisymm (hrm w hw) (hlm w hw))

/-- A node `v` has a right sibling iff it is not the rightmost sibling. -/
theorem rtHasRightSibling_iff_not_rightmost {S : List α} {v : List α} :
    rtHasRightSibling S v ↔ ¬ rtIsRightmostSibling S v := by
  rw [rtHasRightSibling_iff, rtIsRightmostSibling_iff]
  push Not
  rfl

/-- Every node at level `k < |S|` has a unique rightmost child, so
`|RT_{k+1}(S)| = |RT_k(S)| + |{v ∈ RT_{k+1}(S) | v has a right sibling}|`
(Theorem 1, Invariant 3, `main.tex:820-828`). -/
theorem card_rtLevel_succ_eq_add_hasRightSibling {S : List α} {k : ℕ} (hk : k < S.length) :
    (rtLevel S (k + 1)).card =
      (rtLevel S k).card + ((rtLevel S (k + 1)).filter fun v => rtHasRightSibling S v).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := rtLevel S (k + 1))
    (p := fun v => rtHasRightSibling S v)
  have hrm_eq : ((rtLevel S (k + 1)).filter fun v => ¬ rtHasRightSibling S v).card =
      (rtLevel S k).card := by
    refine Finset.card_bij (fun v _ => rtParent v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter] at hv
      exact rtParent_mem_rtLevel (by omega) hv.1
    · intro v₁ hv₁ v₂ hv₂ hp
      simp only [Finset.mem_filter] at hv₁ hv₂
      have h1 := (rtIsRightmostSibling_iff S v₁).mp
        (rtHasRightSibling_iff_not_rightmost.not_left.mp hv₁.2)
      have h2 := (rtIsRightmostSibling_iff S v₂).mp
        (rtHasRightSibling_iff_not_rightmost.not_left.mp hv₂.2)
      have hm1 := mem_rtChildren_rtParent (by omega) hv₁.1
      have hm2 := mem_rtChildren_rtParent (by omega) hv₂.1
      rw [← hp] at hm2
      exact le_antisymm (h2 v₁ (by rwa [← hp])) (h1 v₂ hm2)
    · intro z hz
      have hne := rtChildren_nonempty hk hz
      let v := (rtChildren S z).max' hne
      have hv_mem : v ∈ rtChildren S z := Finset.max'_mem _ hne
      have hpar : rtParent v = z :=
        rtParent_of_mem_rtChildren (by rw [length_of_mem_rtLevel (by omega) hz]; omega) hv_mem
      have hv_lvl : v ∈ rtLevel S (k + 1) := by
        rw [mem_rtChildren_iff, length_of_mem_rtLevel (by omega) hz] at hv_mem
        exact hv_mem.1
      refine ⟨v, ?_, hpar⟩
      rw [Finset.mem_filter]
      refine ⟨hv_lvl, ?_⟩
      rw [rtHasRightSibling_iff_not_rightmost, not_not, rtIsRightmostSibling_iff, hpar]
      intro w hw
      exact Finset.le_max' (rtChildren S z) w hw
  omega

/-- Level sizes are nondecreasing: `|RT_k(S)| ≤ |RT_{k+1}(S)|` for `k < |S|`
(`main.tex:835-836`). -/
theorem card_rtLevel_mono {S : List α} {k : ℕ} (hk : k < S.length) :
    (rtLevel S k).card ≤ (rtLevel S (k + 1)).card := by
  rw [card_rtLevel_succ_eq_add_hasRightSibling hk]
  omega

/-- For `k ≤ l ≤ |S|`, `|RT_k(S)| ≤ |RT_l(S)|`. -/
theorem card_rtLevel_le_of_le {S : List α} {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ S.length) :
    (rtLevel S k).card ≤ (rtLevel S l).card := by
  induction l with
  | zero =>
    have : k = 0 := by omega
    subst this; exact le_rfl
  | succ l ih =>
    rcases eq_or_lt_of_le hkl with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (card_rtLevel_mono (by omega))

/-- Every level `k ≤ |S|` has at most `|S|` nodes. -/
theorem card_rtLevel_le_length {S : List α} (hS : IsNullTerminated S) {k : ℕ} (hk : k ≤ S.length) :
    (rtLevel S k).card ≤ S.length := by
  calc (rtLevel S k).card = ∑ _u ∈ rtLevel S k, 1 := by simp
    _ ≤ ∑ u ∈ rtLevel S k, rtSize S u := Finset.sum_le_sum fun u hu =>
          rtSize_pos (mem_rtNodes_of_mem_rtLevel hk hu)
    _ = S.length := sum_rtSize_rtLevel hS hk

/-- **Strict growth until all leaves are separated**: if `k < |S|` and `|RT_k(S)| < |S|`,
then `|RT_k(S)| < |RT_{k+1}(S)|` (some node at level `k` has at least two children). -/
theorem card_rtLevel_lt_succ_of_lt_length {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k < S.length) (hlt : (rtLevel S k).card < S.length) :
    (rtLevel S k).card < (rtLevel S (k + 1)).card := by
  have hex : ∃ u ∈ rtLevel S k, 2 ≤ rtSize S u := by
    by_contra hall
    push Not at hall
    have hsum : ∑ u ∈ rtLevel S k, rtSize S u ≤ ∑ _u ∈ rtLevel S k, 1 :=
      Finset.sum_le_sum fun u hu => by have := hall u hu; omega
    rw [sum_rtSize_rtLevel hS (by omega), Finset.sum_const_nat (fun _ _ => rfl), mul_one] at hsum
    omega
  obtain ⟨u, hu, hsize⟩ := hex
  have huN := mem_rtNodes_of_mem_rtLevel (by omega) hu
  have hlu : u.length = k := length_of_mem_rtLevel (by omega) hu
  have hlb_lt : rtLb S u < (bwtMatrix S).length :=
    lt_of_le_of_lt (rtLb_le_rtRb huN) (rtRb_lt_length_bwtMatrix huN)
  have hlb1_lt : rtLb S u + 1 < (bwtMatrix S).length := by
    have := rtRb_add_one huN
    have := rtRb_lt_length_bwtMatrix huN
    omega
  let r₁ := (bwtMatrix S)[rtLb S u]
  let r₂ := (bwtMatrix S)[rtLb S u + 1]
  have hr₁_mem : r₁ ∈ bwtMatrix S := List.getElem_mem hlb_lt
  have hr₂_mem : r₂ ∈ bwtMatrix S := List.getElem_mem hlb1_lt
  have hr₁_len : r₁.length = S.length := length_of_mem_bwtMatrix hr₁_mem
  have hr₂_len : r₂.length = S.length := length_of_mem_bwtMatrix hr₂_mem
  have hr₁_ne_r₂ : r₁ ≠ r₂ :=
    (List.pairwise_iff_getElem.mp (pairwise_lt_bwtMatrix hS) _ _ hlb_lt hlb1_lt (by omega)).ne
  have htake_eq : r₁.take k = r₂.take k := by
    have h1 := (take_getElem_bwtMatrix_eq_iff huN hlb_lt).mpr ⟨le_rfl, rtLb_le_rtRb huN⟩
    have h2 := (take_getElem_bwtMatrix_eq_iff huN hlb1_lt).mpr
      ⟨Nat.le_succ _, by have := rtRb_add_one huN; omega⟩
    rw [hlu] at h1 h2
    exact h1.trans h2.symm
  have hex_diff : ∃ d, d < S.length ∧ r₁[d]? ≠ r₂[d]? := by
    by_contra h
    push Not at h
    apply hr₁_ne_r₂
    apply List.ext_getElem?
    intro j
    by_cases hj : j < S.length
    · exact h j hj
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  classical
  let d := Nat.find hex_diff
  have hd_spec : d < S.length ∧ r₁[d]? ≠ r₂[d]? := Nat.find_spec hex_diff
  have hd_min : ∀ j < d, r₁[j]? = r₂[j]? := fun j hj => by
    have := Nat.find_min hex_diff hj
    push Not at this
    exact this (by omega)
  have hd_ge_k : k ≤ d := by
    by_contra hlt_d
    have h1 : (r₁.take k)[d]? = (r₂.take k)[d]? := congrArg (·[d]?) htake_eq
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at h1
    exact hd_spec.2 h1
  let q₁ := r₁.rotate (d - k)
  let q₂ := r₂.rotate (d - k)
  have hq₁_mem : q₁ ∈ bwtMatrix S := rotate_mem_bwtMatrix_of_mem hS hr₁_mem (d - k)
  have hq₂_mem : q₂ ∈ bwtMatrix S := rotate_mem_bwtMatrix_of_mem hS hr₂_mem (d - k)
  have hq_take_k : q₁.take k = q₂.take k := by
    apply List.ext_getElem
    · simp only [List.length_take, q₁, q₂, List.length_rotate, hr₁_len, hr₂_len]
    · intro j hj1 _
      have hj : j < k := by
        simp only [List.length_take, q₁, List.length_rotate, hr₁_len] at hj1; omega
      simp only [q₁, q₂, List.getElem_take, List.getElem_rotate]
      have hidx1 : (j + (d - k)) % r₁.length = j + (d - k) := Nat.mod_eq_of_lt (by omega)
      have hidx2 : (j + (d - k)) % r₂.length = j + (d - k) := Nat.mod_eq_of_lt (by omega)
      have hjj := hd_min (j + (d - k)) (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hjj
      simpa only [hidx1, hidx2] using Option.some.inj hjj
  have hq_take_ne : q₁.take (k + 1) ≠ q₂.take (k + 1) := by
    intro heq
    have hget := congrArg (·[k]?) heq
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by simp only [q₁, List.length_rotate, hr₁_len]; omega),
      List.getElem?_eq_getElem (by simp only [q₂, List.length_rotate, hr₂_len]; omega)] at hget
    have hval := Option.some.inj hget
    simp only [q₁, q₂, List.getElem_rotate] at hval
    have hidx1 : (k + (d - k)) % r₁.length = d := by
      rw [show k + (d - k) = d by omega, Nat.mod_eq_of_lt (by omega)]
    have hidx2 : (k + (d - k)) % r₂.length = d := by
      rw [show k + (d - k) = d by omega, Nat.mod_eq_of_lt (by omega)]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hd_spec
    apply hd_spec.2
    congr 1
    simpa only [hidx1, hidx2] using hval
  have hv₁_mem : q₁.take (k + 1) ∈ rtLevel S (k + 1) := mem_rtLevel_iff.mpr ⟨q₁, hq₁_mem, rfl⟩
  have hv₂_mem : q₂.take (k + 1) ∈ rtLevel S (k + 1) := mem_rtLevel_iff.mpr ⟨q₂, hq₂_mem, rfl⟩
  have hpar_eq : rtParent (q₁.take (k + 1)) = rtParent (q₂.take (k + 1)) := by
    rw [rtParent_take_succ (by simp only [q₁, List.length_rotate, hr₁_len]; omega),
      rtParent_take_succ (by simp only [q₂, List.length_rotate, hr₂_len]; omega), hq_take_k]
  have hchild₁ := mem_rtChildren_rtParent (by omega) hv₁_mem
  have hchild₂ := mem_rtChildren_rtParent (by omega) hv₂_mem
  rw [card_rtLevel_succ_eq_add_hasRightSibling hkn]
  have hpos : 0 < ((rtLevel S (k + 1)).filter fun v => rtHasRightSibling S v).card := by
    rw [Finset.card_pos]
    rcases lt_or_gt_of_ne hq_take_ne with hlt' | hgt'
    · refine ⟨q₁.take (k + 1), Finset.mem_filter.mpr ⟨hv₁_mem, ?_⟩⟩
      rw [rtHasRightSibling_iff]
      exact ⟨q₂.take (k + 1), by rwa [hpar_eq], hlt'⟩
    · refine ⟨q₂.take (k + 1), Finset.mem_filter.mpr ⟨hv₂_mem, ?_⟩⟩
      rw [rtHasRightSibling_iff]
      exact ⟨q₁.take (k + 1), by rwa [← hpar_eq], hgt'⟩
  omega

/-! ## Weiner links, BWT last column, and Lemma 1 (`lem-edgeWL`) -/

/-- The number of leaves `ϑ` in the subtree of node `u` whose last character is `c`
(Lemma 1(c), `main.tex:282-284`). -/
def leafCountWithLastChar (S : List α) (u : List α) (c : α) : ℕ :=
  (bwtMatrix S).countP fun r => decide (r.take u.length = u ∧ r.getLast? = some c)

omit [LinearOrder α] in
/-- Rotating a row `r` left by `1` moves its first character `c` to its last position and shifts
its length-`(|u|+1)` prefix `c :: u` to the length-`|u|` prefix `u`. -/
theorem take_rotate_one_cons {r u : List α} {c : α} (hlen : u.length + 1 ≤ r.length) :
    r.take (u.length + 1) = c :: u ↔
      (r.rotate 1).take u.length = u ∧ (r.rotate 1).getLast? = some c := by
  cases r with
  | nil => simp at hlen
  | cons a t =>
    simp only [List.length_cons] at hlen
    simp only [List.take_succ_cons, List.rotate_cons_succ, List.rotate_zero,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      List.cons.injEq, Option.some.injEq]
    have hlt : u.length ≤ t.length := by omega
    rw [List.take_append_of_le_length hlt]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩

/-- For `|u| < |S|`, the number of leaves in `u`'s subtree ending in `c` equals
`rtSize S (c :: u)`. -/
theorem leafCountWithLastChar_eq_rtSize_cons {S : List α} {u : List α}
    (hu : u.length < S.length) (c : α) :
    leafCountWithLastChar S u c = rtSize S (c :: u) := by
  rw [leafCountWithLastChar, rtSize_eq_countP_bwtMatrix]
  have hperm := map_rotate_one_bwtMatrix_perm S
  rw [← hperm.countP_eq, List.countP_map]
  refine List.countP_congr fun r hr => ?_
  have hlen : r.length = S.length := length_of_mem_bwtMatrix hr
  simp only [Function.comp_def, List.length_cons, decide_eq_true_eq]
  exact (take_rotate_one_cons (by omega)).symm

/-- For `|u| < |S|`, `c :: u` is in `RT(S)` iff some leaf in `u`'s subtree ends in `c`. -/
theorem cons_mem_rtNodes_iff_exists_leaf {S : List α} {u : List α}
    (hu : u.length < S.length) (c : α) :
    c :: u ∈ rtNodes S ↔
      ∃ r ∈ bwtMatrix S, r.take u.length = u ∧ r.getLast? = some c := by
  constructor
  · intro hmem
    have hpos : 0 < rtSize S (c :: u) := rtSize_pos hmem
    rw [← leafCountWithLastChar_eq_rtSize_cons hu c, leafCountWithLastChar,
      List.countP_pos_iff] at hpos
    obtain ⟨r, hr, hdec⟩ := hpos
    exact ⟨r, hr, of_decide_eq_true hdec⟩
  · rintro ⟨r, hr, htake, hlast⟩
    have hpos : 0 < leafCountWithLastChar S u c := by
      rw [leafCountWithLastChar, List.countP_pos_iff]
      exact ⟨r, hr, decide_eq_true ⟨htake, hlast⟩⟩
    rw [leafCountWithLastChar_eq_rtSize_cons hu c, rtSize_eq_countP_bwtMatrix,
      List.countP_pos_iff] at hpos
    obtain ⟨r', hr', hdec⟩ := hpos
    have hteq : r'.take (c :: u).length = c :: u := of_decide_eq_true hdec
    exact mem_rtNodes_iff.mpr ⟨(c :: u).length, by simp; omega,
      mem_rtLevel_iff.mpr ⟨r', hr', hteq⟩⟩

/-- For a leaf `u ∈ rtLevel S |S|`, `c :: u.dropLast ∈ RT(S)` iff `u.getLast? = some c`. -/
theorem cons_dropLast_mem_rtNodes_iff {S : List α} (hS : IsNullTerminated S) {u : List α}
    (hu : u ∈ rtLevel S S.length) (c : α) :
    c :: u.dropLast ∈ rtNodes S ↔ u.getLast? = some c := by
  obtain ⟨r, hr, rfl⟩ := mem_rtLevel_iff.mp hu
  have hlen : r.length = S.length := length_of_mem_bwtMatrix hr
  rw [List.take_of_length_le hlen.le]
  have hr_ne : r ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact hS.length_pos)
  constructor
  · intro hmem
    obtain ⟨r', hr', hpre⟩ := mem_rtNodes_iff_isPrefix.mp hmem
    have hlen' : r'.length = S.length := length_of_mem_bwtMatrix hr'
    have hlen_cd : (c :: r.dropLast).length = S.length := by
      simp only [List.length_cons, List.length_dropLast, hlen]
      have := hS.length_pos
      omega
    have heq : c :: r.dropLast = r' := hpre.eq_of_length (hlen_cd.trans hlen'.symm)
    have hr_perm : r ~ S := by
      obtain ⟨i, _, rfl⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
      exact List.rotate_perm S i
    have hr'_perm : r' ~ S := by
      obtain ⟨i, _, rfl⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr'
      exact List.rotate_perm S i
    have hperm : c :: r.dropLast ~ r.getLast hr_ne :: r.dropLast := by
      calc c :: r.dropLast = r' := heq
        _ ~ S := hr'_perm
        _ ~ r := hr_perm.symm
        _ = r.dropLast ++ [r.getLast hr_ne] := (List.dropLast_append_getLast hr_ne).symm
        _ ~ r.getLast hr_ne :: r.dropLast := by
            have := List.perm_append_comm (l₁ := r.dropLast) (l₂ := [r.getLast hr_ne])
            simp only [List.singleton_append] at this
            exact this
    have hc_eq : c = r.getLast hr_ne := by
      have hcount := hperm.count_eq c
      simp only [List.count_cons_self] at hcount
      by_contra hne
      rw [List.count_cons_of_ne (Ne.symm hne)] at hcount
      omega
    rw [List.getLast?_eq_some_getLast hr_ne, hc_eq]
  · intro hlast
    have hrot_mem : r.rotate (S.length - 1) ∈ bwtMatrix S :=
      rotate_mem_bwtMatrix_of_mem hS hr (S.length - 1)
    have hrot_eq : r.rotate (S.length - 1) = c :: r.dropLast := by
      have hsp := List.dropLast_append_getLast hr_ne
      have hc : r.getLast hr_ne = c := Option.some.inj (by rwa [← List.getLast?_eq_some_getLast])
      rw [hc] at hsp
      have hlen_dl : r.dropLast.length = S.length - 1 := by rw [List.length_dropLast, hlen]
      conv_lhs => rw [← hsp, ← hlen_dl, List.rotate_append_length_eq]
      rfl
    exact mem_rtNodes_iff_isPrefix.mpr ⟨_, hrot_mem, hrot_eq ▸ List.prefix_refl _⟩

/-- Characterization of Weiner link characters `weinerChars S u`: `c ∈ weinerChars S u` iff some
leaf in `u`'s subtree ends in `c`. -/
theorem mem_weinerChars_iff_exists_leaf {S : List α} (hS : IsNullTerminated S) {u : List α}
    (hu : u ∈ rtNodes S) (c : α) :
    c ∈ weinerChars S u ↔
      ∃ r ∈ bwtMatrix S, r.take u.length = u ∧ r.getLast? = some c := by
  have hle := length_le_of_mem_rtNodes hu
  rw [mem_weinerChars_iff]
  constructor
  · rintro ⟨_, hmem⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [weinerTarget_of_lt hlt] at hmem
      exact (cons_mem_rtNodes_iff_exists_leaf hlt c).mp hmem
    · rw [weinerTarget_of_eq heq] at hmem
      have hu_lvl : u ∈ rtLevel S S.length := heq ▸ mem_rtLevel_of_mem_rtNodes hu
      have hlast := (cons_dropLast_mem_rtNodes_iff hS hu_lvl c).mp hmem
      obtain ⟨r, hr, hr_eq⟩ := mem_rtLevel_iff.mp hu_lvl
      have hlen : r.length = S.length := length_of_mem_bwtMatrix hr
      rw [List.take_of_length_le hlen.le] at hr_eq
      subst hr_eq
      exact ⟨r, hr, by rw [List.take_of_length_le le_rfl], hlast⟩
  · rintro ⟨r, hr, htake, hlast⟩
    have hc_bwt : c ∈ bwtLast S := by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
      have hget := getElem?_bwtLast S idx
      rw [List.getElem?_eq_getElem hidx, Option.bind_some, hlast] at hget
      exact List.mem_of_getElem? hget
    refine ⟨hc_bwt, ?_⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [weinerTarget_of_lt hlt]
      exact (cons_mem_rtNodes_iff_exists_leaf hlt c).mpr ⟨r, hr, htake, hlast⟩
    · rw [weinerTarget_of_eq heq]
      have hu_lvl : u ∈ rtLevel S S.length := heq ▸ mem_rtLevel_of_mem_rtNodes hu
      have hlen : r.length = S.length := length_of_mem_bwtMatrix hr
      rw [heq, List.take_of_length_le hlen.le] at htake
      subst htake
      exact (cons_dropLast_mem_rtNodes_iff hS hu_lvl c).mpr hlast

/-- Every node `u ∈ rtNodes S` has at least one outgoing Weiner link. -/
theorem weinerChars_nonempty {S : List α} (hS : IsNullTerminated S) {u : List α}
    (hu : u ∈ rtNodes S) :
    (weinerChars S u).Nonempty := by
  obtain ⟨r, hr, hpre⟩ := mem_rtNodes_iff_isPrefix.mp hu
  have hr_ne : r ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_of_mem_bwtMatrix hr]; exact hS.length_pos)
  refine ⟨r.getLast hr_ne, (mem_weinerChars_iff_exists_leaf hS hu _).mpr ⟨r, hr, ?_, ?_⟩⟩
  · obtain ⟨t, rfl⟩ := hpre; simp
  · exact List.getLast?_eq_some_getLast hr_ne

/-- `weinerChars S u` equals the image of `bwtLast S` over the interval `[rtLb S u, rtRb S u]`. -/
theorem mem_weinerChars_iff_exists_bwtLast {S : List α} (hS : IsNullTerminated S) {u : List α}
    (hu : u ∈ rtNodes S) (c : α) :
    c ∈ weinerChars S u ↔
      ∃ r : ℕ, rtLb S u ≤ r ∧ r ≤ rtRb S u ∧ (bwtLast S)[r]? = some c := by
  rw [mem_weinerChars_iff_exists_leaf hS hu c]
  constructor
  · rintro ⟨row, hmem, htake, hlast⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hint := (take_getElem_bwtMatrix_eq_iff hu hr).mp htake
    refine ⟨r, hint.1, hint.2, ?_⟩
    rw [getElem?_bwtLast, List.getElem?_eq_getElem hr, Option.bind_some, hlast]
  · rintro ⟨r, hlb, hrb, hL⟩
    have hr : r < (bwtMatrix S).length := lt_of_le_of_lt hrb (rtRb_lt_length_bwtMatrix hu)
    refine ⟨(bwtMatrix S)[r], List.getElem_mem hr,
      (take_getElem_bwtMatrix_eq_iff hu hr).mpr ⟨hlb, hrb⟩, ?_⟩
    rw [getElem?_bwtLast, List.getElem?_eq_getElem hr, Option.bind_some] at hL
    exact hL

/-- If `u` is a prefix of `v`, then `weinerChars S v ⊆ weinerChars S u`. -/
theorem weinerChars_subset_of_prefix {S : List α} (hS : IsNullTerminated S) {u v : List α}
    (hv : v ∈ rtNodes S) (huv : u <+: v) :
    weinerChars S v ⊆ weinerChars S u := by
  have hu := mem_rtNodes_of_prefix hv huv
  intro c hc
  rw [mem_weinerChars_iff_exists_leaf hS hv] at hc
  rw [mem_weinerChars_iff_exists_leaf hS hu]
  obtain ⟨r, hr, htake, hlast⟩ := hc
  obtain ⟨t, rfl⟩ := huv
  refine ⟨r, hr, ?_, hlast⟩
  have := congrArg (·.take u.length) htake
  rw [List.take_take, Nat.min_eq_left (by simp), List.take_left] at this
  exact this

/-- Every leaf of `RT(S)` has a unique Weiner link (`main.tex:560`). -/
theorem hasUniqueWeinerLink_of_length_eq {S : List α} (hS : IsNullTerminated S) {u : List α}
    (hu : u ∈ rtLevel S S.length) :
    HasUniqueWeinerLink S u := by
  have huN := mem_rtNodes_of_mem_rtLevel le_rfl hu
  obtain ⟨r, hr, rfl⟩ := mem_rtLevel_iff.mp hu
  have hlen : r.length = S.length := length_of_mem_bwtMatrix hr
  have hr_ne : r ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact hS.length_pos)
  rw [hasUniqueWeinerLink_iff, Finset.card_eq_one]
  refine ⟨r.getLast hr_ne, ?_⟩
  ext c
  rw [mem_weinerChars_iff_exists_leaf hS huN, Finset.mem_singleton]
  constructor
  · rintro ⟨r', hr', htake, hlast⟩
    have hlen' : r'.length = S.length := length_of_mem_bwtMatrix hr'
    rw [List.take_of_length_le hlen.le, hlen, List.take_of_length_le hlen'.le] at htake
    subst htake
    rw [List.getLast?_eq_some_getLast hr_ne] at hlast
    exact (Option.some.inj hlast).symm
  · rintro rfl
    exact ⟨r, hr, by rw [List.take_of_length_le hlen.le, hlen, List.take_of_length_le hlen.le],
      List.getLast?_eq_some_getLast hr_ne⟩

/-- **Lemma 1 (`lem-edgeWL`, `main.tex:277-304`)**:
Let `1 ≤ k < |S|`, `m > 0`, and `x, y` be length-`k` strings with `x.head? = some c`.
Then `(x, y)` is an edge of multiplicity `m` in `G_k(S)` if and only if there is a Weiner link
`(y, v, c)` in `RT(S)` with `v = c :: y`, `x = rtParent v`, and
`m = leafCountWithLastChar S y c`. -/
theorem lem_edgeWL {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < S.length) {x y : List α}
    (hx : x.length = k) (hy : y.length = k) {c : α} (hxc : x.head? = some c)
    {m : ℕ} (hm : 0 < m) :
    (dbgEdges S k).count (x, y) = m ↔
      ∃ v, IsWeinerLink S y v c ∧ v = c :: y ∧ x = rtParent v ∧
        m = leafCountWithLastChar S y c := by
  have hy_lt : y.length < S.length := by omega
  have hcy_len : (c :: y).length = k + 1 := by simp [hy]
  have hcy_drop : (c :: y).drop 1 = y := rfl
  have hcy_take : (c :: y).take k = rtParent (c :: y) :=
    take_eq_rtParent_of_length_succ hcy_len
  constructor
  · intro hcnt
    have hmem : (x, y) ∈ dbgEdges S k := Multiset.count_pos.mp (by omega)
    obtain ⟨i, hi, heq⟩ := mem_dbgEdges_iff.mp hmem
    let z := cyclicSlice S k i (k + 1)
    have hz_len : z.length = k + 1 := length_cyclicSlice (by omega) (by omega)
    have hxt : z.take k = x := (Prod.mk.inj heq).1
    have hyd : z.drop 1 = y := (Prod.mk.inj heq).2
    have hz_eq : z = c :: y := by
      cases hz_c : z with
      | nil => simp [hz_c] at hz_len
      | cons a t =>
        have ht : t = y := by simpa [hz_c] using hyd
        have ha : a = c := by
          have hx_c : (a :: t).take k = x := by rwa [← hz_c]
          cases k with
          | zero => omega
          | succ k' =>
            rw [List.take_succ_cons] at hx_c
            rw [← hx_c, List.head?_cons] at hxc
            exact Option.some.inj hxc
        rw [ha, ht]
    have hx_eq : x = rtParent (c :: y) := by rw [← hxt, hz_eq, hcy_take]
    have hcount_eq : (dbgEdges S k).count (x, y) = rtSize S (c :: y) := by
      have h1 := count_dbgEdges_eq_count_kPlusOneMers (S := S) hk1 (by omega) (c :: y) hcy_len
      rw [hcy_take, hcy_drop] at h1
      rw [hx_eq, h1, count_cyclicKPlusOneMers_eq_rtSize hS hkn hcy_len]
    have hsz_pos : 0 < rtSize S (c :: y) := by omega
    have hcy_mem : c :: y ∈ rtNodes S := by
      rw [← leafCountWithLastChar_eq_rtSize_cons hy_lt c, leafCountWithLastChar,
        List.countP_pos_iff] at hsz_pos
      obtain ⟨r, hr, hdec⟩ := hsz_pos
      exact (cons_mem_rtNodes_iff_exists_leaf hy_lt c).mpr ⟨r, hr, of_decide_eq_true hdec⟩
    have hy_mem : y ∈ rtNodes S := by
      obtain ⟨r, hr, htake, _⟩ := (cons_mem_rtNodes_iff_exists_leaf hy_lt c).mp hcy_mem
      exact mem_rtNodes_iff.mpr ⟨k, by omega, mem_rtLevel_iff.mpr ⟨r, hr, by rwa [← hy]⟩⟩
    refine ⟨c :: y, ?_, rfl, hx_eq, ?_⟩
    · exact isWeinerLink_iff.mpr ⟨hy_mem, hcy_mem, (weinerTarget_of_lt hy_lt c).symm⟩
    · rw [leafCountWithLastChar_eq_rtSize_cons hy_lt c, ← hcount_eq, hcnt]
  · rintro ⟨v, hwl, rfl, rfl, rfl⟩
    have h1 := count_dbgEdges_eq_count_kPlusOneMers (S := S) hk1 (by omega) (c :: y) hcy_len
    rw [hcy_take, hcy_drop] at h1
    rw [h1, count_cyclicKPlusOneMers_eq_rtSize hS hkn hcy_len,
      leafCountWithLastChar_eq_rtSize_cons hy_lt c]

end Papers.arxiv_1911_00044

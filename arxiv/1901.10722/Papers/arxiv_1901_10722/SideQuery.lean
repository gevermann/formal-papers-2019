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
public import Papers.arxiv_1901_10722.LCEIndex
public import Papers.arxiv_1901_10722.ManacherTime
public import Papers.arxiv_1901_10722.BatchedExtTime
public import Papers.arxiv_1901_10722.SparseSuffixSearch
public import Papers.arxiv_1901_10722.GroupTreeQuery
import CslibFrontier.Algorithms.Lean.Palindrome.Basic
import CslibFrontier.Algorithms.Lean.Palindrome.Manacher
import CslibFrontier.Foundations.Data.List.CommonPrefix
import Papers.arxiv_1901_10722.PalGroups
import Papers.arxiv_1901_10722.BatchedExtension
import Papers.arxiv_1901_10722.GroupReduction

/-!
# One-Sided Index and Left-Side Block-Edit Query (`SideQuery`)

This module combines the linear-time/space preprocessing indices (`LCEIndex`, `ManacherTime`,
`SparseSuffixSearch`, `GroupTreeQuery`) into a single one-sided index `SideIndex` and proves the
complete left-side query algorithm for Section 3 of Funakoshi et al. (`main.tex:319-828`):

* `buildSideIndexT T d` preprocesses a string `T` over `[0, (|T| + 1)^d)` in
  `≤ (14 * d + 2040) * (|T| + 1)` time and `≤ 280 * (|T| + 1)` machine-word space.
* `evalOneGroupT` evaluates any arithmetic-progression group `G` (or extended group `G'_k`) via
  **Lemma 3** (`efficientBatchedExtensionT`) and **Lemma 4** (`batched_extension_palGroup` /
  `batched_extension_extendedGroup`) in `≤ 4 * |X| + 141` time.
* `sideExtendedMaxT` combines **Lemma 5** (`group_relationship`), **Lemma 6** (`findWT`),
  **Lemma 7** (`findGkT`), and `evalOneGroupT` to compute the exact maximum extended length over
  all `s ∈ maxPalEnd T i_b` in `≤ 18 * |X| + 75 * Nat.log 2 (2 * Nat.log 2 |T| + 3) + 591` time.
* `leftSideQueryT` left-normalizes an arbitrary block edit `[p_b, p_e) ↦ X` in `O(|X|)` time and
  returns the exact maximum palindrome length covering all centers `c' < 2 * p_b` (never exceeding
  `(longestPalindrome T').length`), in `≤ 24 * |X| + 75 * Nat.log 2 (2 * Nat.log 2 |T| + 3) + 625`
  time (`O(|X| + log log |T|)`).
-/

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Palindrome

public section

/-! ## One-Sided Preprocessing Index -/

/-- Complete one-sided index for a single string orientation `T` (`main.tex:790-828`). -/
structure SideIndex where
  /-- Length `n = |T|`. -/
  len : ℕ
  /-- $O(1)$ LCE index and reversed suffix array `saRev`. -/
  lce : LCEIndex
  /-- Arithmetic-progression groups `palGroups T i` for all `0 ≤ i ≤ n`. -/
  gs : Array (Array PalGroup)
  /-- $O(1)$ prefix longest-palindrome table for unchanged prefixes `T[0..p)`. -/
  unchanged : UnchangedPalTable
  /-- Sparse suffix and LCP arrays `A_i, L_i` of group-prefix strings `W_r` (Lemma 6). -/
  sparse : SparseSAIndex
  /-- Forest of $\mathcal{R}_i$-trees with $O(1)$ level-ancestor queries (Lemma 7). -/
  gtree : GroupTreeIndex

/-- Machine-word space of `SideIndex`. -/
@[expose] def SideIndex.wordSpace (side : SideIndex) : ℕ :=
  side.lce.wordSpace + palGroupsSpace side.gs + side.unchanged.wordSpace +
    side.sparse.wordSpace + side.gtree.wordSpace

/-- Semantic validity predicate for `SideIndex` with respect to `T : Array ℕ`. -/
@[expose] def SideValid (T : Array ℕ) (side : SideIndex) : Prop :=
  side.len = T.size ∧
  LCEValid T side.lce ∧
  side.gs.size = T.size + 1 ∧
  (∀ i ≤ T.size, (side.gs.getD i #[]).toList = palGroups T.toList i) ∧
  (∀ p ≤ T.size,
    (longestPalPrefT side.unchanged p).ret = (longestPalindrome (T.toList.take p)).length ∧
    (longestPalPrefT side.unchanged p).time ≤ 2) ∧
  SparseSAValid T side.sparse ∧
  GroupTreeValid T side.sparse side.gtree

/-- Build the complete one-sided index `SideIndex` for `T` over `[0, (|T| + 1)^d)`. -/
def buildSideIndexT (T : Array ℕ) (d : ℕ) : TimeM ℕ SideIndex := do
  let lce ← buildLCEIndex T d
  let rad ← manacherT T
  let ends ← buildMaxPalEndsT T rad
  let gs ← buildAllPalGroupsT ends
  let unchanged ← buildUnchangedPalTableT T rad
  let sparse ← buildSparseSAT gs lce
  let gtree ← buildGroupTreeT gs sparse
  pure ⟨T.size, lce, gs, unchanged, sparse, gtree⟩

private theorem buildSideIndex_time_arith (n d t1 t2 t3 t4 t5 t6 t7 : ℕ)
    (h1 : t1 ≤ (14 * d + 1110) * (n + 1))
    (h2 : t2 ≤ 10 * n + 4)
    (h3 : t3 ≤ 9 * n + 2)
    (h4 : t4 ≤ 7 * n + 3)
    (h5 : t5 ≤ 17 * n + 8)
    (h6 : t6 ≤ 80 * (n + 1))
    (h7 : t7 ≤ 800 * (n + 1)) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + 0)))))) ≤ (14 * d + 2040) * (n + 1) := by
  have hmul : (14 * d + 2040) * (n + 1) = (14 * d + 1110) * (n + 1) + 930 * (n + 1) := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  omega

/-- Exact specification for `buildSideIndexT`: runs in `≤ (14 * d + 2040) * (|T| + 1)` time and
`≤ 280 * (|T| + 1)` words of space and produces `SideValid T side`. -/
theorem buildSideIndexT_spec (T : Array ℕ) (d : ℕ)
    (hbound : ∀ i < T.size, T.getD i 0 < (T.size + 1) ^ d) :
    let side := (buildSideIndexT T d).ret
    SideValid T side ∧
    (buildSideIndexT T d).time ≤ (14 * d + 2040) * (T.size + 1) ∧
    side.wordSpace ≤ 280 * (T.size + 1) := by
  set n := T.size
  have hlce_all := buildLCEIndex_and_query_spec T d hbound
  dsimp only at hlce_all
  set lce := (buildLCEIndex T d).ret
  have hlce : LCEValid T lce :=
    ⟨hlce_all.2.2.1, hlce_all.2.2.2.1, hlce_all.2.2.2.2.1, hlce_all.2.2.2.2.2.1,
      hlce_all.2.2.2.2.2.2.1, hlce_all.2.2.2.2.2.2.2⟩
  have hman := manacherT_spec T
  set rad := (manacherT T).ret
  have hends := buildMaxPalEndsT_spec T rad hman.1
  dsimp only at hends
  set ends := (buildMaxPalEndsT T rad).ret
  have hgs := buildAllPalGroupsT_spec T ends hends.1 hends.2.1 hends.2.2.2
  dsimp only at hgs
  set gs := (buildAllPalGroupsT ends).ret
  have hgs_sum : (gs.toList.map Array.size).sum ≤ 2 * n := by
    have hsp := (palGroupsSpace_ge_sum gs).trans hgs.2.1
    have hsz := hgs.1
    dsimp only [n] at hsp hsz ⊢; omega
  have hunch := buildUnchangedPalTableT_spec T rad hman.1
  dsimp only at hunch
  set unchanged := (buildUnchangedPalTableT T rad).ret
  have hsp := buildSparseSAT_spec hlce gs hgs.1 hgs_sum hgs.2.2.2
  dsimp only at hsp
  set sparse := (buildSparseSAT gs lce).ret
  have hgti := buildGroupTreeT_spec hgs.1 hgs_sum hgs.2.2.2 hsp.2.2
  dsimp only at hgti
  set gtree := (buildGroupTreeT gs sparse).ret
  have hret_eq : (buildSideIndexT T d).ret = ⟨n, lce, gs, unchanged, sparse, gtree⟩ := by
    unfold buildSideIndexT
    simp only [TimeM.ret_bind, TimeM.ret_pure]; rfl
  have htime_eq : (buildSideIndexT T d).time =
      (buildLCEIndex T d).time + ((manacherT T).time + ((buildMaxPalEndsT T rad).time +
      ((buildAllPalGroupsT ends).time + ((buildUnchangedPalTableT T rad).time +
      ((buildSparseSAT gs lce).time + ((buildGroupTreeT gs sparse).time + 0)))))) := by
    unfold buildSideIndexT
    simp only [TimeM.time_bind, TimeM.time_pure]; rfl
  rw [hret_eq, htime_eq]
  refine ⟨⟨rfl, hlce, hgs.1, hgs.2.2.2, hunch.2.2, hsp.2.2, hgti.1⟩, ?_, ?_⟩
  · exact buildSideIndex_time_arith n d _ _ _ _ _ _ _ hlce_all.1 hman.2 hends.2.2.1
      hgs.2.2.1 hunch.1 hsp.1 hgti.2.1
  · unfold SideIndex.wordSpace
    have hs1 := hlce_all.2.1; have hs2 := hgs.2.1; have hs3 := hunch.2.1
    have hs4 := hsp.2.1; have hs5 := hgti.2.2
    dsimp only [lce, gs, unchanged, sparse, gtree, n] at hs1 hs2 hs3 hs4 hs5 ⊢
    omega

/-! ## Single-Group Evaluation via Lemmas 3 & 4 (`evalOneGroupT`) -/

/-- Evaluate a single arithmetic-progression group `G` (or extended group `G'_k`) via Lemma 3
(`efficientBatchedExtensionT`) and Lemma 4 (`batchedGroupMaxVal`) in `O(|X|)` time. -/
def evalOneGroupT (lce : LCEIndex) (i_b i_e : ℕ) (X : Array ℕ) (G : PalGroup) : TimeM ℕ ℕ := do
  let E1 ← efficientBatchedExtensionT lce i_b i_e X #[G.start, G.last]
  let α0 ← arrGetT E1 0
  let β0 ← arrGetT E1 1
  let sγ := G.elem (G.count - 1 - (α0 - β0) / G.diff)
  let E2 ← efficientBatchedExtensionT lce i_b i_e X #[sγ]
  let γ0 ← arrGetT E2 0
  pure (batchedGroupMaxVal G α0 β0 γ0)

private theorem evalOneGroupT_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    {i_b i_e : ℕ} (X : Array ℕ) (hib : i_b ≤ T.size) {G : PalGroup}
    (hlast_le : G.last ≤ i_b) :
    let Y := T.toList.take i_b
    let Z := X.toList ++ T.toList.drop i_e
    let α0 := extLcp Y Z G.start
    let β0 := extLcp Y Z G.last
    let γ0 := extLcp Y Z (G.elem (G.count - 1 - (α0 - β0) / G.diff))
    (evalOneGroupT lce i_b i_e X G).ret = batchedGroupMaxVal G α0 β0 γ0 ∧
    (evalOneGroupT lce i_b i_e X G).time ≤ 4 * X.size + 141 := by
  dsimp only
  have hstart_le : G.start ≤ i_b := by
    have : G.start ≤ G.last := by rw [PalGroup.last_eq]; exact Nat.le_add_right _ _
    omega
  have hS1_le : ∀ k < (#[G.start, G.last] : Array ℕ).size,
      (#[G.start, G.last] : Array ℕ).getD k 0 ≤ i_b := by
    intro k hk
    have hk2 : k < 2 := by simpa using hk
    rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
    · simpa [Array.getD] using hstart_le
    · have hk1 : k = 1 := by omega
      subst hk1; simpa [Array.getD] using hlast_le
  have hE1 := efficientBatchedExtensionT_spec hlce i_b i_e X #[G.start, G.last] hib hS1_le
  dsimp only at hE1
  set E1 := (efficientBatchedExtensionT lce i_b i_e X #[G.start, G.last]).ret
  have hα : E1.getD 0 0 = extLcp (T.toList.take i_b) (X.toList ++ T.toList.drop i_e) G.start := by
    simpa [Array.getD] using hE1.2.2 0 (by simp)
  have hβ : E1.getD 1 0 = extLcp (T.toList.take i_b) (X.toList ++ T.toList.drop i_e) G.last := by
    simpa [Array.getD] using hE1.2.2 1 (by simp)
  set α0 := extLcp (T.toList.take i_b) (X.toList ++ T.toList.drop i_e) G.start
  set β0 := extLcp (T.toList.take i_b) (X.toList ++ T.toList.drop i_e) G.last
  set sγ := G.elem (G.count - 1 - (α0 - β0) / G.diff)
  have hsγ_le : sγ ≤ i_b := by
    have hle : sγ ≤ G.last := by
      dsimp only [sγ]
      rw [PalGroup.elem_eq, PalGroup.last_eq]
      have := Nat.mul_le_mul_right G.diff (Nat.sub_le (G.count - 1) ((α0 - β0) / G.diff))
      omega
    omega
  have hS2_le : ∀ k < (#[sγ] : Array ℕ).size, (#[sγ] : Array ℕ).getD k 0 ≤ i_b := by
    intro k hk
    have hk1 : k = 0 := by simp at hk; omega
    subst hk1; simpa [Array.getD] using hsγ_le
  have hE2 := efficientBatchedExtensionT_spec hlce i_b i_e X #[sγ] hib hS2_le
  dsimp only at hE2
  set E2 := (efficientBatchedExtensionT lce i_b i_e X #[sγ]).ret
  have hγ : E2.getD 0 0 = extLcp (T.toList.take i_b) (X.toList ++ T.toList.drop i_e) sγ := by
    simpa [Array.getD] using hE2.2.2 0 (by simp)
  unfold evalOneGroupT
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
    arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
  have hα' : (efficientBatchedExtensionT lce i_b i_e X #[G.start, G.last]).ret.getD 0 0 = α0 := hα
  have hβ' : (efficientBatchedExtensionT lce i_b i_e X #[G.start, G.last]).ret.getD 1 0 = β0 := hβ
  rw [hα', hβ']
  have hγ' : (efficientBatchedExtensionT lce i_b i_e X #[sγ]).ret.getD 0 0 =
      extLcp (T.toList.take i_b) (X.toList ++ T.toList.drop i_e) sγ := hγ
  rw [hγ']
  have ht1 := hE1.2.1; have ht2 := hE2.2.1
  have hsz1 : (#[G.start, G.last] : Array ℕ).size = 2 := rfl
  have hsz2 : (#[sγ] : Array ℕ).size = 1 := rfl
  rw [hsz1] at ht1; rw [hsz2] at ht2
  dsimp only [sγ] at ht2
  exact ⟨rfl, by omega⟩

private theorem extendedGroup_last_eq {G : PalGroup} (hstart : 1 ≤ G.start) (hcnt : 1 ≤ G.count) :
    (extendedGroup G).last = G.last := by
  by_cases hd0 : G.diff = 0
  · rw [extendedGroup_of_diff_zero hd0]
  · have hd_pos : 0 < G.diff := Nat.pos_of_ne_zero hd0
    rw [extendedGroup_of_diff_pos hd_pos, PalGroup.last_eq, PalGroup.last_eq]
    dsimp only
    have hdiv := Nat.div_add_mod (G.start - 1) G.diff
    have hmul : (G.count + (G.start - 1) / G.diff - 1) * G.diff =
        (G.count - 1) * G.diff + G.diff * ((G.start - 1) / G.diff) := by
      rw [Nat.sub_add_comm hcnt, Nat.add_mul, Nat.mul_comm ((G.start - 1) / G.diff) G.diff]
    omega

private theorem mem_maxPalEnd_of_mem_extendedGroup {T : List ℕ} {i r s : ℕ}
    (hr : r < (palGroups T i).length)
    (hs : s ∈ (extendedGroup ((palGroups T i)[r]'hr)).elems) :
    s ∈ maxPalEnd T i := by
  have hne : palGroups T i ≠ [] := List.ne_nil_of_length_pos (by omega)
  by_cases hr0 : r = 0
  · subst hr0
    obtain ⟨hd0, _, _⟩ := palGroups_head_and_adj T i hne
    have h0 : ((palGroups T i)[0]'hr).diff = 0 := by rwa [← List.head_eq_getElem_zero]
    rw [extendedGroup_of_diff_zero h0] at hs
    exact mem_maxPalEnd_of_mem_palGroup hr hs
  · have hfact := palGroup_uv_factorization T i r (by omega) hr
    dsimp only at hfact
    obtain ⟨_, _, _, _, _, _, _, hEq, _⟩ := hfact
    obtain ⟨q, hq, rfl⟩ := (PalGroup.mem_elems_iff _ s).mp hs
    exact (hEq q hq).1

/-! ## Maximum Extended Palindrome Length Over All Groups at `i_b` (`sideExtendedMaxT`) -/

private def arrGetPalGroupT (a : Array PalGroup) (i : ℕ) : TimeM ℕ PalGroup :=
  ⟨a.getD i ⟨0, 0, 0⟩, 1⟩

private theorem arrGetPalGroupT_ret (a : Array PalGroup) (i : ℕ) :
    (arrGetPalGroupT a i).ret = a.getD i ⟨0, 0, 0⟩ := rfl

private theorem arrGetPalGroupT_time (a : Array PalGroup) (i : ℕ) :
    (arrGetPalGroupT a i).time = 1 := rfl

private def evalPrevGroupT (lce : LCEIndex) (i_b i_e : ℕ) (X : Array ℕ)
    (gsRow : Array PalGroup) : TimeM ℕ ℕ :=
  if 2 ≤ gsRow.size then do
    let gPrev ← arrGetPalGroupT gsRow (gsRow.size - 2)
    evalOneGroupT lce i_b i_e X gPrev
  else
    pure 0

/-- Compute the maximum extended palindrome length `max_{s ∈ maxPalEnd T i_b} extLen Y Z s`
using Lemmas 3, 4, 5, 6, and 7 in `O(|X| + log log |T|)` time (`main.tex:790-828`). -/
def sideExtendedMaxT (side : SideIndex) (i_b i_e : ℕ) (X : Array ℕ) : TimeM ℕ ℕ := do
  let gsRow ← arrGetT side.gs i_b
  let m := gsRow.size
  if m = 0 then
    pure 0
  else do
    let (jStar, lcpStar) ← findWT side.lce side.sparse i_b i_e X
    let k ← findGkT side.gtree i_b jStar lcpStar
    let gLast ← arrGetPalGroupT gsRow (m - 1)
    let vLast ← evalOneGroupT side.lce i_b i_e X gLast
    let vPrev ← evalPrevGroupT side.lce i_b i_e X gsRow
    let gK ← arrGetPalGroupT gsRow k
    let vK ← evalOneGroupT side.lce i_b i_e X (extendedGroup gK)
    pure (max (max vLast vPrev) vK)

private theorem sideExtendedMaxT_spec {T : Array ℕ} {side : SideIndex} (hside : SideValid T side)
    {i_b i_e : ℕ} (X : Array ℕ) (hib : i_b ≤ T.size) (hie : i_e ≤ T.size) :
    let Y := T.toList.take i_b
    let Z := X.toList ++ T.toList.drop i_e
    let res := (sideExtendedMaxT side i_b i_e X).ret
    (∀ s ∈ maxPalEnd T.toList i_b, extLen Y Z s ≤ res) ∧
    (res = 0 ∨ ∃ s ∈ maxPalEnd T.toList i_b, res = extLen Y Z s) ∧
    (sideExtendedMaxT side i_b i_e X).time ≤
      18 * X.size + 75 * Nat.log 2 (2 * Nat.log 2 T.size + 3) + 591 := by
  dsimp only
  set Y := T.toList.take i_b
  set Z := X.toList ++ T.toList.drop i_e
  set g := palGroups T.toList i_b
  set gsRow := side.gs.getD i_b #[]
  have hgs_eq : gsRow.toList = g := hside.2.2.2.1 i_b hib
  have hm_eq : gsRow.size = g.length := by rw [← Array.length_toList, hgs_eq]
  unfold sideExtendedMaxT
  simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
    show (default : Array PalGroup) = #[] from rfl]
  have hrow_eq : side.gs.getD i_b #[] = gsRow := rfl
  rw [hrow_eq]
  by_cases hm0 : gsRow.size = 0
  · simp only [hm0, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨fun s hs => ?_, Or.inl trivial, by omega⟩
    exfalso
    have hgnil : g = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hflat := palGroups_flatMap_elems T.toList i_b
    rw [show palGroups T.toList i_b = g from rfl, hgnil, List.flatMap_nil] at hflat
    rw [← hflat] at hs; simp at hs
  · simp only [hm0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
    have hm_pos : 0 < g.length := by omega
    have hget_g : ∀ r (hr : r < g.length),
        gsRow.getD r ⟨0, 0, 0⟩ = g[r]'hr := by
      intro r hr
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        ← Array.getElem_toList]
      simp only [hgs_eq]
    have hgetD_g : ∀ r (hr : r < g.length), g.getD r ⟨0, 0, 0⟩ = g[r]'hr := by
      intro r hr
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    have hgroup_bd : ∀ r (hr : r < g.length),
        1 ≤ (g[r]'hr).start ∧ 1 ≤ (g[r]'hr).count ∧ (g[r]'hr).last ≤ i_b := by
      intro r hr
      have hcnt : 1 ≤ (g[r]'hr).count := palGroups_count_pos T.toList i_b _ (List.getElem_mem hr)
      have hs_m := mem_maxPalEnd_iff.mp
        (mem_maxPalEnd_of_mem_palGroup hr (PalGroup.start_mem_elems hcnt))
      have hl_m := mem_maxPalEnd_iff.mp
        (mem_maxPalEnd_of_mem_palGroup hr (PalGroup.last_mem_elems hcnt))
      exact ⟨hs_m.1, hcnt, hl_m.2.1⟩
    have hfw := findWT_spec hside.2.1 hside.2.2.2.2.2.1 i_b i_e X hib hie hm_pos
    dsimp only at hfw
    set fw := (findWT side.lce side.sparse i_b i_e X).ret
    have hgk := findGkT_spec hside.2.2.2.2.2.1 hside.2.2.2.2.2.2 Z hib hm_pos hfw.1
      hfw.2.2.1 hfw.2.2.2.1
    set k := (findGkT side.gtree i_b fw.1 fw.2).ret
    have hk_eq : k = maxType2Idx Y Z g := hgk.1
    have hne : g ≠ [] := List.ne_nil_of_length_pos hm_pos
    have hk_lt : k < g.length := by
      rw [hk_eq]
      exact (maxType2Idx_spec hne (palGroups_head_and_adj T.toList i_b hne).1).1
    -- Evaluate `gLast`
    have hrL : g.length - 1 < g.length := by omega
    have hgLast_eq : gsRow.getD (gsRow.size - 1) ⟨0, 0, 0⟩ = g[g.length - 1]'hrL := by
      rw [hm_eq]; exact hget_g (g.length - 1) hrL
    have hevL := evalOneGroupT_spec (i_e := i_e) hside.2.1 X hib (hgroup_bd (g.length - 1) hrL).2.2
    have hbeL := batched_extension_palGroup T.toList i_b (by simpa using hib) Z (g.length - 1) hrL
    dsimp only at hevL hbeL
    -- Evaluate `gK` (extended group)
    have hgK_eq : gsRow.getD k ⟨0, 0, 0⟩ = g[k]'hk_lt := hget_g k hk_lt
    have hbdK := hgroup_bd k hk_lt
    have hlast_extK : (extendedGroup (g[k]'hk_lt)).last ≤ i_b := by
      rw [extendedGroup_last_eq hbdK.1 hbdK.2.1]; exact hbdK.2.2
    have hevK := evalOneGroupT_spec (i_e := i_e) hside.2.1 X hib hlast_extK
    have hbeK := batched_extension_extendedGroup T.toList i_b (by simpa using hib) Z k hk_lt
    dsimp only at hevK hbeK
    -- Evaluate `gPrev` (if `2 ≤ m`)
    set vPrevM : TimeM ℕ ℕ := evalPrevGroupT side.lce i_b i_e X gsRow
    have hvPrev_spec :
        (∀ (h2 : 2 ≤ g.length),
          (∀ s ∈ (g[g.length - 2]'(by omega)).elems, extLen Y Z s ≤ vPrevM.ret) ∧
          (∃ s ∈ (g[g.length - 2]'(by omega)).elems, vPrevM.ret = extLen Y Z s)) ∧
        (vPrevM.ret = 0 ∨ ∃ s ∈ maxPalEnd T.toList i_b, vPrevM.ret = extLen Y Z s) ∧
        vPrevM.time ≤ 4 * X.size + 142 := by
      dsimp only [vPrevM]; unfold evalPrevGroupT
      by_cases h2 : 2 ≤ gsRow.size
      · simp only [h2, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          arrGetPalGroupT_ret, arrGetPalGroupT_time]
        have hrP : g.length - 2 < g.length := by omega
        have hgP_eq : gsRow.getD (gsRow.size - 2) ⟨0, 0, 0⟩ = g[g.length - 2]'hrP := by
          rw [hm_eq]; exact hget_g (g.length - 2) hrP
        rw [hgP_eq]
        have hevP := evalOneGroupT_spec (i_e := i_e) hside.2.1 X hib
          (hgroup_bd (g.length - 2) hrP).2.2
        have hbeP := batched_extension_palGroup T.toList i_b (by simpa using hib) Z
          (g.length - 2) hrP
        dsimp only at hevP hbeP
        rw [hevP.1]
        obtain ⟨sP, hsP_mem, hsP_eq⟩ := hbeP.2.1
        exact ⟨fun _ => ⟨hbeP.2.2, ⟨sP, hsP_mem, hsP_eq.symm⟩⟩,
          Or.inr ⟨sP, mem_maxPalEnd_of_mem_palGroup hrP hsP_mem, hsP_eq.symm⟩,
          by have := hevP.2; omega⟩
      · simp only [h2, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        exact ⟨fun h2' => by omega, Or.inl trivial, by omega⟩
    simp only [arrGetPalGroupT_ret, arrGetPalGroupT_time, TimeM.ret_pure, TimeM.time_pure]
    rw [hgLast_eq, hgK_eq]
    set vLast := (evalOneGroupT side.lce i_b i_e X (g[g.length - 1]'hrL)).ret
    set vK := (evalOneGroupT side.lce i_b i_e X (extendedGroup (g[k]'hk_lt))).ret
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      have hrel := group_relationship T.toList i_b (by simpa using hib) Z hs
      dsimp only at hrel
      obtain ⟨s', _, hcase, hle_s'⟩ := hrel
      rcases hcase with hL | ⟨h2, hP⟩ | hK
      · rw [hgetD_g (g.length - 1) hrL] at hL
        have h1 : extLen Y Z s' ≤ vLast := by rw [show vLast = _ from hevL.1]; exact hbeL.2.2 s' hL
        exact (hle_s'.trans h1).trans ((le_max_left _ _).trans (le_max_left _ _))
      · rw [hgetD_g (g.length - 2) (by omega)] at hP
        have h1 : extLen Y Z s' ≤ vPrevM.ret := (hvPrev_spec.1 h2).1 s' hP
        exact (hle_s'.trans h1).trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [← hk_eq, hgetD_g k hk_lt] at hK
        have h1 : extLen Y Z s' ≤ vK := by rw [show vK = _ from hevK.1]; exact hbeK.2 s' hK
        exact (hle_s'.trans h1).trans (le_max_right _ _)
    · obtain ⟨sL, hsL_mem, hsL_eq⟩ := hbeL.2.1
      obtain ⟨sK, hsK_mem, hsK_eq⟩ := hbeK.1
      have hwL : ∃ s ∈ maxPalEnd T.toList i_b, vLast = extLen Y Z s :=
        ⟨sL, mem_maxPalEnd_of_mem_palGroup hrL hsL_mem, by rw [show vLast = _ from hevL.1, hsL_eq]⟩
      have hwK : ∃ s ∈ maxPalEnd T.toList i_b, vK = extLen Y Z s :=
        ⟨sK, mem_maxPalEnd_of_mem_extendedGroup hk_lt hsK_mem,
          by rw [show vK = _ from hevK.1, hsK_eq]⟩
      by_cases h1 : max vLast vPrevM.ret ≤ vK
      · rw [Nat.max_eq_right h1]; exact Or.inr hwK
      · rw [Nat.max_eq_left (by omega)]
        by_cases h2 : vLast ≤ vPrevM.ret
        · rw [Nat.max_eq_right h2]; exact hvPrev_spec.2.1
        · rw [Nat.max_eq_left (by omega)]; exact Or.inr hwL
    · have ht1 := hfw.2.2.2.2; have ht2 := hgk.2
      have ht3 := hevL.2; have ht4 := hvPrev_spec.2.2; have ht5 := hevK.2
      change 1 + ((findWT side.lce side.sparse i_b i_e X).time +
        ((findGkT side.gtree i_b fw.1 fw.2).time +
        (1 + ((evalOneGroupT side.lce i_b i_e X (g[g.length - 1]'hrL)).time +
        (vPrevM.time + (1 + ((evalOneGroupT side.lce i_b i_e X
          (extendedGroup (g[k]'hk_lt))).time + 0))))))) ≤ _
      omega

/-! ## Left Normalization and Complete Left-Side Query (`leftSideQueryT`) -/

private def scanLcpArrAux (T : Array ℕ) (p_b : ℕ) (X : Array ℕ) : ℕ → ℕ → TimeM ℕ ℕ
  | k, 0 => pure k
  | k, fuel + 1 =>
    if p_b + k < T.size then do
      let a ← arrGetT T (p_b + k)
      let b ← arrGetT X k
      if a = b then scanLcpArrAux T p_b X (k + 1) fuel
      else pure k
    else pure k

private def copySliceAux (X : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | k, fuel + 1, acc => do
    let v ← arrGetT X k
    let acc' ← arrPushT acc v
    copySliceAux X (k + 1) fuel acc'

/-- Left-normalize `(p_b, p_e, X)` in `O(|X|)` time to `(i_b, i_e_L, X_L)` such that
`T[0..p_b) ++ X ++ T[p_e..n) = T[0..i_b) ++ X_L ++ T[i_e_L..n)`, `p_b ≤ i_b ≤ n`, `i_e_L ≤ n`,
`X_L.size ≤ X.size`, and `i_b < n → T[i_b]? ≠ (X_L ++ T[i_e_L..n))[0]?`. -/
def leftNormalizeT (T : Array ℕ) (lce : LCEIndex) (p_b p_e : ℕ) (X : Array ℕ) :
    TimeM ℕ (ℕ × ℕ × Array ℕ) := do
  let k0 ← scanLcpArrAux T p_b X 0 X.size
  if k0 < X.size then do
    let X_L ← copySliceAux X k0 (X.size - k0) #[]
    pure (p_b + k0, p_e, X_L)
  else do
    let r0 ← rightLCET lce (p_b + X.size) p_e
    pure (p_b + X.size + r0, p_e + r0, #[])

/-- Complete left-side block-edit query: returns the exact maximum length of all palindromes in
`T' = T[0..p_b) ++ X ++ T[p_e..n)` whose center satisfies `c' < 2 * p_b` (without ever exceeding
`(longestPalindrome T').length`), in `O(|X| + log log |T|)` time. -/
def leftSideQueryT (T : Array ℕ) (side : SideIndex) (p_b p_e : ℕ) (X : Array ℕ) : TimeM ℕ ℕ := do
  let (i_b, i_e_L, X_L) ← leftNormalizeT T side.lce p_b p_e X
  let ansUnch ← longestPalPrefT side.unchanged i_b
  let ansExt ← sideExtendedMaxT side i_b i_e_L X_L
  pure (max ansUnch ansExt)

private theorem scanLcpArrAux_spec (T : Array ℕ) (p_b : ℕ) (X : Array ℕ) :
    ∀ fuel k, k + fuel = X.size →
      k ≤ List.lcpLen (T.toList.drop p_b) X.toList →
      (scanLcpArrAux T p_b X k fuel).ret = List.lcpLen (T.toList.drop p_b) X.toList ∧
      (scanLcpArrAux T p_b X k fuel).time ≤ 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hkf hle
    have hk : k = X.size := by omega
    simp only [scanLcpArrAux, TimeM.ret_pure, TimeM.time_pure]
    have hle2 := List.lcpLen_le_length_right (T.toList.drop p_b) X.toList
    rw [Array.length_toList] at hle2
    exact ⟨by omega, Nat.zero_le _⟩
  | succ fuel ih =>
    intro k hkf hle
    simp only [scanLcpArrAux]
    by_cases hlt : p_b + k < T.size
    · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        show (default : ℕ) = 0 from rfl]
      have ha : T.getD (p_b + k) 0 = (T.toList.drop p_b)[k]'(by
          rw [List.length_drop, Array.length_toList]; omega) := by
        rw [List.getElem_drop, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt,
          Option.getD_some]; rfl
      have hb : X.getD k 0 = X.toList[k]'(by rw [Array.length_toList]; omega) := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some]; rfl
      by_cases heq : T.getD (p_b + k) 0 = X.getD k 0
      · simp only [heq, ↓reduceIte]
        have hle' : k + 1 ≤ List.lcpLen (T.toList.drop p_b) X.toList := by
          obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp hle
          have hk_drop : k < (T.toList.drop p_b).length := by
            rw [List.length_drop, Array.length_toList]; omega
          have hk_X : k < X.toList.length := by rw [Array.length_toList]; omega
          rw [List.le_lcpLen_iff]
          refine ⟨by omega, by omega, ?_⟩
          rw [List.take_succ_eq_append_getElem hk_drop,
            List.take_succ_eq_append_getElem hk_X, htake, ← ha, ← hb, heq]
        have hsub := ih (k + 1) (by omega) hle'
        exact ⟨hsub.1, by have := hsub.2; omega⟩
      · simp only [heq, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        have hle_k : List.lcpLen (T.toList.drop p_b) X.toList ≤ k := by
          by_contra hgt
          obtain ⟨_, _, hce⟩ := getElem_eq_of_lt_lcpLen
            (by omega : k < List.lcpLen (T.toList.drop p_b) X.toList)
          rw [← ha, ← hb] at hce; exact heq hce
        exact ⟨by omega, by omega⟩
    · simp only [hlt, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      have hle2 := List.lcpLen_le_length_left (T.toList.drop p_b) X.toList
      rw [List.length_drop, Array.length_toList] at hle2
      exact ⟨by omega, Nat.zero_le _⟩

private theorem copySliceAux_spec (X : Array ℕ) :
    ∀ fuel k (acc : Array ℕ), k + fuel = X.size →
      (copySliceAux X k fuel acc).ret.toList = acc.toList ++ X.toList.drop k ∧
      (copySliceAux X k fuel acc).time = 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc hkf
    have hk : k = X.size := by omega
    simp only [copySliceAux, TimeM.ret_pure, TimeM.time_pure, hk]
    rw [List.drop_of_length_le (by rw [Array.length_toList]), List.append_nil]
    exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    intro k acc hkf
    simp only [copySliceAux, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
    have hsub := ih (k + 1) (acc.push (X.getD k 0)) (by omega)
    refine ⟨?_, by omega⟩
    rw [hsub.1, Array.toList_push, List.append_assoc, List.singleton_append]
    congr 1
    rw [List.drop_eq_getElem_cons (i := k) (l := X.toList) (by rw [Array.length_toList]; omega)]
    congr 1
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]; rfl

private theorem leftNormalizeT_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    {p_b p_e : ℕ} (hpb : p_b ≤ p_e) (hpe : p_e ≤ T.size) (X : Array ℕ) :
    let res := (leftNormalizeT T lce p_b p_e X).ret
    p_b ≤ res.1 ∧ res.1 ≤ T.size ∧ res.2.1 ≤ T.size ∧ res.2.2.size ≤ X.size ∧
    T.toList.take res.1 ++ res.2.2.toList ++ T.toList.drop res.2.1 =
      T.toList.take p_b ++ X.toList ++ T.toList.drop p_e ∧
    (res.1 < T.size →
      T.toList[res.1]? ≠ (res.2.2.toList ++ T.toList.drop res.2.1)[0]?) ∧
    (leftNormalizeT T lce p_b p_e X).time ≤ 4 * X.size + 20 := by
  have hsc := scanLcpArrAux_spec T p_b X X.size 0 (by omega) (Nat.zero_le _)
  set k0 := (scanLcpArrAux T p_b X 0 X.size).ret
  have hk0_eq : k0 = List.lcpLen (T.toList.drop p_b) X.toList := hsc.1
  have hk0_le_T : k0 ≤ T.size - p_b := by
    rw [hk0_eq]
    simpa [List.length_drop] using List.lcpLen_le_length_left (T.toList.drop p_b) X.toList
  have hk0_le_X : k0 ≤ X.size := by
    rw [hk0_eq]; simpa using List.lcpLen_le_length_right (T.toList.drop p_b) X.toList
  have htake_k0 : (T.toList.drop p_b).take k0 = X.toList.take k0 :=
    (List.le_lcpLen_iff.mp (le_of_eq hk0_eq)).2.2
  have htake_pb_k0 : T.toList.take (p_b + k0) = T.toList.take p_b ++ X.toList.take k0 := by
    rw [List.take_add, htake_k0]
  unfold leftNormalizeT
  simp only [TimeM.ret_bind, TimeM.time_bind]
  have hk0_def : (scanLcpArrAux T p_b X 0 X.size).ret = k0 := rfl
  rw [hk0_def]
  by_cases hlt : k0 < X.size
  · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure]
    have hcp := copySliceAux_spec X (X.size - k0) k0 #[] (by omega)
    dsimp only at hcp
    rw [List.nil_append] at hcp
    refine ⟨by omega, by omega, hpe,
      by rw [← Array.length_toList, hcp.1, List.length_drop, Array.length_toList]; omega, ?_, ?_,
        ?_⟩
    · rw [hcp.1, htake_pb_k0, List.append_assoc, List.append_assoc,
        ← List.append_assoc (X.toList.take k0), List.take_append_drop, ← List.append_assoc]
    · intro hltT heq
      have h1 : T.toList[p_b + k0]? = some (T.toList[p_b + k0]'(by simpa using hltT)) :=
        List.getElem?_eq_getElem (by simpa using hltT)
      have h2 : ((copySliceAux X k0 (X.size - k0) #[]).ret.toList ++ T.toList.drop p_e)[0]? =
          some (X.toList[k0]'(by rw [Array.length_toList]; omega)) := by
        rw [hcp.1, List.getElem?_append_left (by rw [List.length_drop, Array.length_toList]; omega),
          List.getElem?_drop, Nat.add_zero,
          List.getElem?_eq_getElem (by rw [Array.length_toList]; omega)]
      rw [h1, h2, Option.some.injEq] at heq
      have hge : k0 + 1 ≤ List.lcpLen (T.toList.drop p_b) X.toList := by
        rw [List.le_lcpLen_iff]
        refine ⟨by rw [List.length_drop, Array.length_toList]; omega,
          by rw [Array.length_toList]; omega, ?_⟩
        rw [List.take_succ_eq_append_getElem (by rw [List.length_drop, Array.length_toList]; omega),
          List.take_succ_eq_append_getElem (by rw [Array.length_toList]; omega), htake_k0,
          List.getElem_drop, heq]
      omega
    · have := hsc.2; have := hcp.2; omega
  · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure]
    have hk0_X : k0 = X.size := by omega
    have hr := hlce.2.2.2.1 (p_b + X.size) p_e
    set r0 := (rightLCET lce (p_b + X.size) p_e).ret
    have hr0_eq : r0 = List.lcpLen (T.toList.drop (p_b + X.size)) (T.toList.drop p_e) := by
      rw [hr.1, rightLCE_eq]
    have hr0_le_L : r0 ≤ T.size - (p_b + X.size) := by
      rw [hr0_eq]
      simpa [List.length_drop] using
        List.lcpLen_le_length_left (T.toList.drop (p_b + X.size)) (T.toList.drop p_e)
    have hr0_le_R : r0 ≤ T.size - p_e := by
      rw [hr0_eq]
      simpa [List.length_drop] using
        List.lcpLen_le_length_right (T.toList.drop (p_b + X.size)) (T.toList.drop p_e)
    have htake_r0 : (T.toList.drop (p_b + X.size)).take r0 = (T.toList.drop p_e).take r0 :=
      (List.le_lcpLen_iff.mp (le_of_eq hr0_eq)).2.2
    refine ⟨by omega, by omega, by omega, by simp, ?_, ?_, by have := hsc.2; have := hr.2; omega⟩
    · rw [List.append_nil, List.take_add, htake_r0, ← hk0_X, htake_pb_k0,
        hk0_X, List.take_of_length_le (l := X.toList) (by rw [Array.length_toList]),
        List.append_assoc, ← List.drop_drop, List.take_append_drop]
    · intro hltT heq
      rw [List.nil_append, List.getElem?_drop, Nat.add_zero] at heq
      by_cases hltR : p_e + r0 < T.size
      · rw [List.getElem?_eq_getElem (by simpa using hltT),
          List.getElem?_eq_getElem (by simpa using hltR), Option.some.injEq] at heq
        have hge : r0 + 1 ≤ List.lcpLen (T.toList.drop (p_b + X.size)) (T.toList.drop p_e) := by
          rw [List.le_lcpLen_iff]
          refine ⟨by rw [List.length_drop, Array.length_toList]; omega,
            by rw [List.length_drop, Array.length_toList]; omega, ?_⟩
          rw [List.take_succ_eq_append_getElem
              (by rw [List.length_drop, Array.length_toList]; omega),
            List.take_succ_eq_append_getElem
              (by rw [List.length_drop, Array.length_toList]; omega),
            htake_r0, List.getElem_drop, List.getElem_drop, heq]
        omega
      · rw [List.getElem?_eq_getElem (by simpa using hltT),
          List.getElem?_eq_none (by rw [Array.length_toList]; omega)] at heq
        cases heq

/-- **Complete Left-Side Query Specification**: for any `p_b ≤ p_e ≤ |T|` and block `X`,
`leftSideQueryT T side p_b p_e X` runs in
`≤ 24 * |X| + 75 * Nat.log 2 (2 * Nat.log 2 |T| + 3) + 625` time (`O(|X| + log log |T|)`)
and returns `res` such that:
1. `res ≤ (longestPalindrome T').length` (soundness: `res` is realized by a palindrome infix
   of `T'`);
2. for every center `c' < 2 * p_b`, `2 * radius T' c' + c' % 2 ≤ res` (completeness on the left
   side). -/
theorem leftSideQueryT_spec {T : Array ℕ} {side : SideIndex} (hside : SideValid T side)
    {p_b p_e : ℕ} (hpb : p_b ≤ p_e) (hpe : p_e ≤ T.size) (X : Array ℕ) :
    let T' := T.toList.take p_b ++ X.toList ++ T.toList.drop p_e
    let res := (leftSideQueryT T side p_b p_e X).ret
    res ≤ (longestPalindrome T').length ∧
    (∀ c', c' < 2 * p_b → 2 * radius T' c' + c' % 2 ≤ res) ∧
    (leftSideQueryT T side p_b p_e X).time ≤
      24 * X.size + 75 * Nat.log 2 (2 * Nat.log 2 T.size + 3) + 625 := by
  dsimp only
  set T' := T.toList.take p_b ++ X.toList ++ T.toList.drop p_e
  have hnorm := leftNormalizeT_spec hside.2.1 hpb hpe X
  dsimp only at hnorm
  set i_b := (leftNormalizeT T side.lce p_b p_e X).ret.1
  set i_e_L := (leftNormalizeT T side.lce p_b p_e X).ret.2.1
  set X_L := (leftNormalizeT T side.lce p_b p_e X).ret.2.2
  set Z := X_L.toList ++ T.toList.drop i_e_L
  have hT'_eq : T.toList.take i_b ++ Z = T' := by
    dsimp only [Z, T']; rw [← List.append_assoc]; exact hnorm.2.2.2.2.1
  set qZ : BlockEdit ℕ := ⟨i_b, T.size, Z⟩
  have hqZ : qZ.Valid T.toList := by
    rw [blockEdit_valid_iff, Array.length_toList]; exact ⟨hnorm.2.1, le_rfl⟩
  have hedit_qZ : editedString T.toList qZ = T' := by
    rw [editedString_eq]; dsimp only [qZ]
    rw [List.drop_of_length_le (by rw [Array.length_toList]), List.append_nil]; exact hT'_eq
  have hZ_qZ : qZ.block ++ T.toList.drop qZ.right = Z := by
    dsimp only [qZ]; rw [List.drop_of_length_le (by rw [Array.length_toList]), List.append_nil]
  have hunch := hside.2.2.2.2.1 i_b hnorm.2.1
  have hext := sideExtendedMaxT_spec hside X_L hnorm.2.1 hnorm.2.2.1
  dsimp only at hext
  unfold leftSideQueryT
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure]
  set ansUnch := (longestPalPrefT side.unchanged i_b).ret
  set ansExt := (sideExtendedMaxT side i_b i_e_L X_L).ret
  refine ⟨?_, ?_, ?_⟩
  · -- Soundness: `max ansUnch ansExt ≤ (longestPalindrome T').length`
    apply max_le
    · rw [hunch.1]
      have hinf : longestPalindrome (T.toList.take i_b) <:+: T' :=
        (longestPalindrome_isInfix (T.toList.take i_b)).trans
          ⟨[], Z, by rw [List.nil_append, hT'_eq]⟩
      exact length_le_longestPalindrome hinf (palindrome_longestPalindrome _)
    · rcases hext.2.1 with h0 | ⟨s, hs, hEq⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [hEq]
        have hmax := mem_maxPalEnd_iff.mp hs
        have hrad := (radius_editedString_of_maxPalEnd hqZ hmax).2
        rw [hedit_qZ, hZ_qZ] at hrad
        rw [← hrad]
        have hlen_take : (T.toList.take i_b).length = i_b :=
          List.length_take_of_le (by rw [Array.length_toList]; exact hnorm.2.1)
        have hlen_T' : i_b ≤ T'.length := by
          rw [← hT'_eq, List.length_append, hlen_take]; omega
        have hrad_le := radius_le_half T' (2 * i_b - s)
        have hadd_le := add_radius_le_length T' (c := 2 * i_b - s) (by omega)
        set L := (2 * i_b - s) / 2 - radius T' (2 * i_b - s)
        set R := (2 * i_b - s + 1) / 2 + radius T' (2 * i_b - s)
        have hpal : (T'.extract L R).Palindrome := by
          rw [palindrome_extract_iff_le_radius (by omega) hadd_le,
            show L + R = 2 * i_b - s by omega]
          omega
        have hinf : T'.extract L R <:+: T' := by
          rw [List.extract_eq_take_drop]
          exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
        have hlen_ex : (T'.extract L R).length =
            2 * radius T' (2 * i_b - s) + (2 * i_b - s) % 2 := by
          rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
        rw [← hlen_ex]
        exact length_le_longestPalindrome hinf hpal
  · -- Completeness for all centers `c' < 2 * p_b`
    intro c' hc'
    have hc'_ib : c' < 2 * i_b := by omega
    have hlen_take : (T.toList.take i_b).length = i_b :=
      List.length_take_of_le (by rw [Array.length_toList]; exact hnorm.2.1)
    have hT'_take : T'.take i_b = T.toList.take i_b := by
      rw [← hT'_eq, List.take_left' hlen_take]
    have hT'_drop : T'.drop i_b = Z := by
      rw [← hT'_eq, List.drop_left' hlen_take]
    have hlen_T' : i_b ≤ T'.length := by
      rw [← hT'_eq, List.length_append, hlen_take]; omega
    set r := radius T' c'
    set L := c' / 2 - r
    set R := (c' + 1) / 2 + r
    have hrad_le := radius_le_half T' c'
    have hadd_le := add_radius_le_length T' (c := c') (by omega)
    have hpal_LR : (T'.extract L R).Palindrome := by
      rw [palindrome_extract_iff_le_radius (by omega) hadd_le, show L + R = c' by omega]
      omega
    by_cases hR_le : R ≤ i_b
    · have hex_eq : (T.toList.take i_b).extract L R = T'.extract L R := by
        rw [← hT'_take, List.extract_eq_take_drop, List.extract_eq_take_drop, List.drop_take,
          List.take_take, Nat.min_eq_left (by omega)]
      have hinf : T'.extract L R <:+: T.toList.take i_b := by
        rw [← hex_eq, List.extract_eq_take_drop]
        exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
      have hlen_ex : (T'.extract L R).length = 2 * r + c' % 2 := by
        rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
      have hle_u : 2 * r + c' % 2 ≤ ansUnch := by
        rw [hunch.1, ← hlen_ex]; exact length_le_longestPalindrome hinf hpal_LR
      exact hle_u.trans (le_max_left _ _)
    · set s := 2 * i_b - c'
      have hs1 : 1 ≤ s := by omega
      have hsi : s ≤ i_b := by omega
      have hmax : IsMaxPalEnd T.toList i_b s := by
        refine ⟨hs1, hsi, by rw [Array.length_toList]; exact hnorm.2.1, ?_, ?_⟩
        · have hex_sub : T.toList.extract (i_b - s) i_b = T'.extract (i_b - s) i_b := by
            rw [List.extract_eq_take_drop, List.extract_eq_take_drop, ← List.drop_take,
              ← List.drop_take, ← hT'_take]
          rw [hex_sub, List.palindrome_extract_iff (by omega)]
          have hpal_iff := (List.palindrome_extract_iff hadd_le).mp hpal_LR
          intro k hk1 hk2
          have hsym := hpal_iff k (by omega) (by omega)
          rw [show L + R - 1 - k = i_b - s + i_b - 1 - k by omega] at hsym
          exact hsym
        · by_cases hi_end : i_b = T.size
          · exact Or.inr (Or.inl (by rw [Array.length_toList]; exact hi_end))
          · right; right
            have hhi : i_b < T.size := by omega
            have hsym := (List.palindrome_extract_iff hadd_le).mp hpal_LR (i_b - s - 1)
              (by omega) (by omega)
            rw [show L + R - 1 - (i_b - s - 1) = i_b by omega] at hsym
            have hleft_eq : T.toList[i_b - s - 1]? = T'[i_b - s - 1]? := by
              have h1 := congrArg (·[i_b - s - 1]?) hT'_take
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at h1
              exact h1.symm
            have hright_eq : T'[i_b]? = Z[0]? := by
              rw [← hT'_drop, List.getElem?_drop, Nat.add_zero]
            rw [hleft_eq, hsym, hright_eq]
            exact Ne.symm (hnorm.2.2.2.2.2.1 hhi)
      have hrad := (radius_editedString_of_maxPalEnd hqZ hmax).2
      rw [hedit_qZ, hZ_qZ, show 2 * i_b - s = c' by omega] at hrad
      have hle_ext : 2 * r + c' % 2 ≤ ansExt := by
        rw [hrad]; exact hext.1 s (mem_maxPalEnd_iff.mpr hmax)
      exact hle_ext.trans (le_max_right _ _)
  · have ht1 := hnorm.2.2.2.2.2.2; have ht2 := hunch.2; have ht3 := hext.2.2
    have hX_le := hnorm.2.2.2.1
    change (leftNormalizeT T side.lce p_b p_e X).time +
      ((longestPalPrefT side.unchanged i_b).time +
      ((sideExtendedMaxT side i_b i_e_L X_L).time + 0)) ≤ _
    omega

end

end Papers.arxiv_1901_10722

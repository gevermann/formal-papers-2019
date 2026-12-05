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
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import Papers.arxiv_1901_10722.Defs
public import Papers.arxiv_1901_10722.LCEIndex
public import Papers.arxiv_1901_10722.BatchedExtTime
import CslibFrontier.Foundations.Data.List.CommonPrefix
import Papers.arxiv_1901_10722.PalGroups

/-!
# Sparse Suffix Array Construction and Search (Lemma 6)

This module formalizes **Lemma 6** (`lem:find_W`, `main.tex:669-705`): `buildSparseSAT` builds
in `O(n)` total time and space the sparse suffix arrays `A_i` and sparse LCP arrays `L_i` of the
group-prefix strings `W_r` for all `0 ≤ i ≤ n`, and `findWT` locates an argmax `jStar` maximizing
`lcp(W_{A_i[j]}, X ++ T[i_e..n))` in `O(|X| + log log n)` time via Manber–Myers binary search.
-/

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray

public section

/-! ## Lemma 6: $O(n)$ Sparse Suffix Array Construction (`main.tex:669-690`) -/

/-- Sparse suffix array and sparse LCP array data structure for all text positions `0 ≤ i ≤ n`
(`main.tex:676-690`). -/
structure SparseSAIndex where
  /-- Length `n = |T|`. -/
  len : ℕ
  /-- For each `i ≤ n` and group index `r < m`, `endPos[i][r]` is the prefix end in `T`
  corresponding to `W_r` (`i` for `r = 0`, `i - L_{r-1}` for `r ≥ 1`). -/
  endPos : Array (Array ℕ)
  /-- Sparse suffix array `A_i`: group indices `r ∈ [0, m)` sorted by `W_r`. -/
  saSparse : Array (Array ℕ)
  /-- Sparse LCP array `L_i` of `A_i`. -/
  lcpSparse : Array (Array ℕ)

/-- Machine-word space of `SparseSAIndex`. -/
@[expose] def SparseSAIndex.wordSpace (sp : SparseSAIndex) : ℕ :=
  nestedArraySpace sp.endPos + nestedArraySpace sp.saSparse + nestedArraySpace sp.lcpSparse

/-- Semantic validity of `SparseSAIndex` for text `T`. -/
@[expose] def SparseSAValid (T : Array ℕ) (sp : SparseSAIndex) : Prop :=
  sp.len = T.size ∧
  sp.endPos.size = T.size + 1 ∧
  sp.saSparse.size = T.size + 1 ∧
  sp.lcpSparse.size = T.size + 1 ∧
  ∀ i ≤ T.size,
    let Y := T.toList.take i
    let g := palGroups T.toList i
    let m := g.length
    (sp.endPos.getD i #[]).size = m ∧
    (sp.saSparse.getD i #[]).size = m ∧
    (sp.lcpSparse.getD i #[]).size = m ∧
    (∀ r < m,
      1 ≤ (sp.endPos.getD i #[]).getD r 0 ∧
      (sp.endPos.getD i #[]).getD r 0 ≤ i ∧
      (T.toList.take ((sp.endPos.getD i #[]).getD r 0)).reverse = groupW Y g r) ∧
    (sp.saSparse.getD i #[]).toList.Perm (List.range m) ∧
    (∀ a b, a < b → b < m →
      groupW Y g ((sp.saSparse.getD i #[]).getD a 0) <
        groupW Y g ((sp.saSparse.getD i #[]).getD b 0)) ∧
    (∀ j, 1 ≤ j → j < m →
      (sp.lcpSparse.getD i #[]).getD j 0 =
        List.lcpLen (groupW Y g ((sp.saSparse.getD i #[]).getD (j - 1) 0))
          (groupW Y g ((sp.saSparse.getD i #[]).getD j 0)))

private def groupEndPosVal (i : ℕ) (g : List PalGroup) (r : ℕ) : ℕ :=
  if r = 0 then i else i - (g.getD (r - 1) ⟨0, 0, 0⟩).last

private theorem groupEndPosVal_spec (T : List ℕ) {i : ℕ} (hi : i ≤ T.length) :
    let Y := T.take i
    let g := palGroups T i
    (∀ r < g.length, 1 ≤ groupEndPosVal i g r ∧ groupEndPosVal i g r ≤ i ∧
      (T.take (groupEndPosVal i g r)).reverse = groupW Y g r) ∧
    (∀ r1 r2, r1 < r2 → r2 < g.length → groupEndPosVal i g r2 < groupEndPosVal i g r1) := by
  dsimp only
  set Y := T.take i
  set g := palGroups T i
  have hY_len : Y.length = i := List.length_take_of_le hi
  have hlast_pos : ∀ r < g.length, 1 ≤ (g.getD r ⟨0, 0, 0⟩).last ∧
      (g.getD r ⟨0, 0, 0⟩).last ≤ i := by
    intro r hr
    have hge : g.getD r ⟨0, 0, 0⟩ = g[r]'hr := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    rw [hge]
    have hpw := pairwise_lt_maxPalEnd T i
    have hc : 1 ≤ (g[r]'hr).count := by
      have hgmem : g[r]'hr ∈ palGroupsOfList (maxPalEnd T i) := by
        rw [← palGroups_eq]; exact List.getElem_mem hr
      exact palGroupsOfList_count_pos hpw _ hgmem
    have hmem : IsMaxPalEnd T i (g[r]'hr).last := by
      apply mem_maxPalEnd_iff.mp
      rw [← palGroupsOfList_flatMap_elems hpw, List.mem_flatMap]
      exact ⟨g[r]'hr, by rw [← palGroups_eq]; exact List.getElem_mem hr, PalGroup.last_mem_elems hc⟩
    exact ⟨hmem.1, hmem.2.1⟩
  have hlast_strict : ∀ r1 r2, r1 < r2 → r2 < g.length →
      (g.getD r1 ⟨0, 0, 0⟩).last < (g.getD r2 ⟨0, 0, 0⟩).last := by
    intro r1 r2 h12 hr2
    have hge1 : g.getD r1 ⟨0, 0, 0⟩ = g[r1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hge2 : g.getD r2 ⟨0, 0, 0⟩ = g[r2]'hr2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2, Option.getD_some]
    rw [hge1, hge2]
    have hne : g ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hSne : maxPalEnd T i ≠ [] := by
      rw [← palGroupsOfList_ne_nil_iff, ← palGroups_eq]; exact hne
    obtain ⟨_, _, _, _, hadj⟩ := palGroupsOfList_head_and_adj hSne (pairwise_lt_maxPalEnd T i)
    simp only [← palGroups_eq] at hadj
    have hstep : ∀ d, ∀ a b (hab : a < b) (hb : b < g.length), b - a ≤ d →
        (g[a]'(Nat.lt_trans hab hb)).last < (g[b]'hb).last := by
      intro d
      induction d with
      | zero => intro a b hab _ hle; omega
      | succ d ih =>
        intro a b hab hb hd
        have hlast_ge : (g[b - 1]'(by omega)).last < (g[b]'hb).last := by
          have ha := hadj (b - 1) (by dsimp only [g] at hb; omega)
          have hbe : b - 1 + 1 = b := by omega
          have hget : g[b - 1 + 1]'(by omega) = g[b]'hb := by congr 1
          rw [hget] at ha
          have hsl : (g[b]'hb).start ≤ (g[b]'hb).last := by
            rw [PalGroup.last_eq]; exact Nat.le_add_right _ _
          dsimp only [g] at *; omega
        by_cases h1 : b = a + 1
        · have : b - 1 = a := by omega
          simpa [this] using hlast_ge
        · exact Nat.lt_trans (ih a (b - 1) (by omega) (by omega) (by omega)) hlast_ge
    exact hstep (r2 - r1) r1 r2 h12 hr2 le_rfl
  constructor
  · intro r hr
    unfold groupEndPosVal
    by_cases hr0 : r = 0
    · subst hr0
      simp only [↓reduceIte, groupW_zero]
      have h1 := hlast_pos 0 hr
      exact ⟨by omega, le_rfl, rfl⟩
    · simp only [hr0, ↓reduceIte]
      have hlt : (g.getD (r - 1) ⟨0, 0, 0⟩).last < (g.getD r ⟨0, 0, 0⟩).last :=
        hlast_strict (r - 1) r (by omega) hr
      have h2 := hlast_pos r hr
      refine ⟨by omega, Nat.sub_le _ _, ?_⟩
      rw [groupW_of_pos Y g (by omega), hY_len, List.take_take, Nat.min_eq_left (Nat.sub_le _ _)]
  · intro r1 r2 h12 hr2
    unfold groupEndPosVal
    by_cases h1 : r1 = 0
    · subst h1
      have h2 : r2 ≠ 0 := by omega
      simp only [↓reduceIte, h2]
      have := hlast_pos (r2 - 1) (by omega)
      omega
    · have h2 : r2 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      have hlt := hlast_strict (r1 - 1) (r2 - 1) (by omega) (by omega)
      have := hlast_pos (r2 - 1) (by omega)
      omega

private def getGroupEndPosT (i r : ℕ) (gr : Array PalGroup) : TimeM ℕ ℕ :=
  if r = 0 then tick1 i
  else do
    let prev ← tick1 (gr.getD (r - 1) ⟨0, 0, 0⟩)
    tick1 (i - prev.last)

private theorem getGroupEndPosT_spec (i r : ℕ) (gr : Array PalGroup) (hr : r < gr.size) :
    (getGroupEndPosT i r gr).ret = groupEndPosVal i gr.toList r ∧
    (getGroupEndPosT i r gr).time ≤ 2 := by
  unfold getGroupEndPosT groupEndPosVal
  by_cases hr0 : r = 0
  · simp [hr0, tick1_ret, tick1_time]
  · simp only [hr0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, tick1_ret, tick1_time]
    refine ⟨?_, by omega⟩
    have hg : gr.getD (r - 1) ⟨0, 0, 0⟩ = gr.toList.getD (r - 1) ⟨0, 0, 0⟩ := by
      have hlt : r - 1 < gr.size := by omega
      rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
        Array.getElem?_eq_getElem hlt,
        List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hlt),
        Option.getD_some, Option.getD_some]; rfl
    rw [hg]

private def fillRowBucketsAux (n i : ℕ) (gr : Array PalGroup) :
    ℕ → ℕ → Array ℕ → Array (Array (ℕ × ℕ)) → TimeM ℕ (Array ℕ × Array (Array (ℕ × ℕ)))
  | _, 0, epRow, bkts => pure (epRow, bkts)
  | r, fuel + 1, epRow, bkts => do
    let ep ← getGroupEndPosT i r gr
    let epRow' ← arrPushT epRow ep
    let p := n - ep
    let bkt ← arrGetT bkts p
    let bkt' ← arrPushT bkt (i, r)
    let bkts' ← arrSetT bkts p bkt'
    fillRowBucketsAux n i gr (r + 1) fuel epRow' bkts'

private def buildEndPosBucketsAux (n : ℕ) (gs : Array (Array PalGroup)) :
    ℕ → ℕ → Array (Array ℕ) → Array (Array (ℕ × ℕ)) →
      TimeM ℕ (Array (Array ℕ) × Array (Array (ℕ × ℕ)))
  | _, 0, epAll, bkts => pure (epAll, bkts)
  | i, fuel + 1, epAll, bkts => do
    let gr ← arrGetT gs i
    let (epRow, bkts') ← fillRowBucketsAux n i gr 0 gr.size #[] bkts
    let epAll' ← arrPushT epAll epRow
    buildEndPosBucketsAux n gs (i + 1) fuel epAll' bkts'

private def scatterBucketAux (bkt : Array (ℕ × ℕ)) :
    ℕ → ℕ → Array (Array ℕ) → TimeM ℕ (Array (Array ℕ))
  | _, 0, saSp => pure saSp
  | t, fuel + 1, saSp => do
    let pair ← arrGetT bkt t
    let row ← arrGetT saSp pair.1
    let row' ← arrPushT row pair.2
    let saSp' ← arrSetT saSp pair.1 row'
    scatterBucketAux bkt (t + 1) fuel saSp'

private def scatterSaAux (saRev : Array ℕ) (bkts : Array (Array (ℕ × ℕ))) :
    ℕ → ℕ → Array (Array ℕ) → TimeM ℕ (Array (Array ℕ))
  | _, 0, saSp => pure saSp
  | k, fuel + 1, saSp => do
    let p ← arrGetT saRev k
    let bkt ← arrGetT bkts p
    let saSp' ← scatterBucketAux bkt 0 bkt.size saSp
    scatterSaAux saRev bkts (k + 1) fuel saSp'

private def buildLcpRowAux (lce : LCEIndex) (epRow saRow : Array ℕ) :
    ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | j, fuel + 1, acc => do
    let r1 ← arrGetT saRow (j - 1)
    let r2 ← arrGetT saRow j
    let p1 ← arrGetT epRow r1
    let p2 ← arrGetT epRow r2
    let l ← leftLCET lce p1 p2
    let acc' ← arrPushT acc l
    buildLcpRowAux lce epRow saRow (j + 1) fuel acc'

private def buildLcpRowOrEmptyT (lce : LCEIndex) (epRow saRow : Array ℕ) : TimeM ℕ (Array ℕ) :=
  if saRow.size = 0 then pure #[]
  else do
    let row0 ← arrPushT #[] 0
    buildLcpRowAux lce epRow saRow 1 (saRow.size - 1) row0

private def buildAllLcpAux (lce : LCEIndex) (epAll saAll : Array (Array ℕ)) :
    ℕ → ℕ → Array (Array ℕ) → TimeM ℕ (Array (Array ℕ))
  | _, 0, acc => pure acc
  | i, fuel + 1, acc => do
    let epRow ← arrGetT epAll i
    let saRow ← arrGetT saAll i
    let lcpRow ← buildLcpRowOrEmptyT lce epRow saRow
    let acc' ← arrPushT acc lcpRow
    buildAllLcpAux lce epAll saAll (i + 1) fuel acc'

/-- Build `SparseSAIndex` for all positions `0 ≤ i ≤ |T|` in $O(|T|)$ total time and space
(`main.tex:676-690`). -/
def buildSparseSAT (gs : Array (Array PalGroup)) (lce : LCEIndex) : TimeM ℕ SparseSAIndex := do
  let n := lce.len
  let bkts0 ← arrMkT n (#[] : Array (ℕ × ℕ))
  let (epAll, bkts) ← buildEndPosBucketsAux n gs 0 (n + 1) #[] bkts0
  let sa0 ← arrMkT (n + 1) (#[] : Array ℕ)
  let saAll ← scatterSaAux lce.saRev bkts 0 n sa0
  let lcpAll ← buildAllLcpAux lce epAll saAll 0 (n + 1) #[]
  pure ⟨n, epAll, saAll, lcpAll⟩

private theorem fillRowBucketsAux_spec (n i : ℕ) (gr : Array PalGroup)
    (hgr : ∀ r < gr.size, 1 ≤ groupEndPosVal i gr.toList r ∧ groupEndPosVal i gr.toList r ≤ n) :
    ∀ fuel r (epRow : Array ℕ) (bkts : Array (Array (ℕ × ℕ))),
      r + fuel = gr.size → epRow.size = r → bkts.size = n →
      (∀ t < r, epRow.getD t 0 = groupEndPosVal i gr.toList t) →
      let res := (fillRowBucketsAux n i gr r fuel epRow bkts).ret
      res.1.size = gr.size ∧
      res.2.size = n ∧
      (fillRowBucketsAux n i gr r fuel epRow bkts).time ≤ 6 * fuel ∧
      (∀ t < gr.size, res.1.getD t 0 = groupEndPosVal i gr.toList t) ∧
      (∀ p < n, (res.2.getD p #[]).toList =
        (bkts.getD p #[]).toList ++
          ((List.range' r fuel).filter (fun q => decide (n - groupEndPosVal i gr.toList q = p))).map
            (fun q => (i, q))) ∧
      nestedArraySpace res.2 = nestedArraySpace bkts + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro r epRow bkts hrf hsz hbn hep
    have hr : r = gr.size := by omega
    subst hr
    simp only [fillRowBucketsAux, TimeM.ret_pure, TimeM.time_pure, List.range'_zero,
      List.filter_nil, List.map_nil, List.append_nil]
    exact ⟨hsz, hbn, Nat.zero_le _, hep, fun _ _ => trivial, by omega⟩
  | succ fuel ih =>
    intro r epRow bkts hrf hsz hbn hep
    have hr : r < gr.size := by omega
    set ep := groupEndPosVal i gr.toList r
    have hep_bd := hgr r hr
    have hp_lt : n - ep < n := by omega
    have hstep_ep := getGroupEndPosT_spec i r gr hr
    unfold fillRowBucketsAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time,
      arrGetT_ret, arrGetT_time, arrSetT_ret, arrSetT_time,
      show (default : Array (ℕ × ℕ)) = #[] from rfl]
    rw [hstep_ep.1]
    set epRow' := epRow.push ep
    set bkts' := bkts.setIfInBounds (n - ep) ((bkts.getD (n - ep) #[]).push (i, r))
    have hep' : ∀ t < r + 1, epRow'.getD t 0 = groupEndPosVal i gr.toList t := by
      intro t ht
      by_cases htr : t = r
      · subst htr
        have : epRow'.getD t 0 = ep := by
          dsimp only [epRow']
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega), Option.getD_some]
          simpa only [hsz] using Array.getElem_push_eq (xs := epRow) (x := ep)
        rw [this]
      · have hlt : t < r := by omega
        have : epRow'.getD t 0 = epRow.getD t 0 := by
          dsimp only [epRow']
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega),
            Array.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some]
          exact Array.getElem_push_lt (by omega)
        rw [this]; exact hep t hlt
    have hsub := ih (r + 1) epRow' bkts' (by omega) (by rw [Array.size_push, hsz])
      (by rw [Array.size_setIfInBounds, hbn]) hep'
    dsimp only at hsub
    refine ⟨hsub.1, hsub.2.1, by have := hstep_ep.2; omega, hsub.2.2.2.1, ?_, ?_⟩
    · intro p hp
      rw [hsub.2.2.2.2.1 p hp, List.range'_succ, List.filter_cons]
      by_cases hpeq : n - ep = p
      · have hdec : decide (n - groupEndPosVal i gr.toList r = p) = true :=
          decide_eq_true hpeq
        simp only [hdec, ↓reduceIte, List.map_cons]
        have hget : (bkts'.getD p #[]).toList = (bkts.getD p #[]).toList ++ [(i, r)] := by
          dsimp only [bkts']; rw [← hpeq, arrGetD_set_eq_s _ _ _ _ (by omega), Array.toList_push]
        rw [hget, List.append_assoc, List.singleton_append]
      · have hdec : decide (n - groupEndPosVal i gr.toList r = p) = false :=
          decide_eq_false hpeq
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        have hget : (bkts'.getD p #[]).toList = (bkts.getD p #[]).toList := by
          dsimp only [bkts']; rw [arrGetD_set_ne_s _ _ _ _ _ (Ne.symm hpeq)]
        rw [hget]
    · rw [hsub.2.2.2.2.2]
      have hsp := nestedArraySpace_set_push_s bkts (n - ep) (i, r) (by omega)
      dsimp only [bkts']; omega

private theorem buildEndPosBucketsAux_spec (n : ℕ) (gs : Array (Array PalGroup))
    (hgs_sz : gs.size = n + 1)
    (hgr : ∀ i ≤ n, ∀ r < (gs.getD i #[]).size,
      1 ≤ groupEndPosVal i (gs.getD i #[]).toList r ∧
      groupEndPosVal i (gs.getD i #[]).toList r ≤ n) :
    ∀ fuel i (epAll : Array (Array ℕ)) (bkts : Array (Array (ℕ × ℕ))),
      i + fuel = n + 1 → epAll.size = i → bkts.size = n →
      (∀ t < i, (epAll.getD t #[]).size = (gs.getD t #[]).size ∧
        ∀ r < (gs.getD t #[]).size,
          (epAll.getD t #[]).getD r 0 = groupEndPosVal t (gs.getD t #[]).toList r) →
      let res := (buildEndPosBucketsAux n gs i fuel epAll bkts).ret
      let rem := ((gs.toList.drop i).map Array.size).sum
      res.1.size = n + 1 ∧
      res.2.size = n ∧
      (buildEndPosBucketsAux n gs i fuel epAll bkts).time ≤ 2 * fuel + 6 * rem ∧
      nestedArraySpace res.1 = nestedArraySpace epAll + fuel + rem ∧
      nestedArraySpace res.2 = nestedArraySpace bkts + rem ∧
      (∀ t ≤ n, (res.1.getD t #[]).size = (gs.getD t #[]).size ∧
        ∀ r < (gs.getD t #[]).size,
          (res.1.getD t #[]).getD r 0 = groupEndPosVal t (gs.getD t #[]).toList r) ∧
      (∀ p < n, (res.2.getD p #[]).toList =
        (bkts.getD p #[]).toList ++
          (List.range' i fuel).flatMap (fun t =>
            ((List.range (gs.getD t #[]).size).filter
              (fun q => decide (n - groupEndPosVal t (gs.getD t #[]).toList q = p))).map
              (fun q => (t, q)))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i epAll bkts hif hsz hbn hep
    have hi : i = n + 1 := by omega
    subst hi
    simp only [buildEndPosBucketsAux, TimeM.ret_pure, TimeM.time_pure,
      List.drop_eq_nil_of_le (by rw [Array.length_toList, hgs_sz]), List.map_nil, List.sum_nil,
      List.range'_zero, List.flatMap_nil, List.append_nil]
    exact ⟨hsz, hbn, Nat.zero_le _, by omega, by omega, fun t ht => hep t (by omega),
      fun _ _ => trivial⟩
  | succ fuel ih =>
    intro i epAll bkts hif hsz hbn hep
    have hi_le : i ≤ n := by omega
    have hi_lt : i < gs.size := by omega
    unfold buildEndPosBucketsAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : Array PalGroup) = #[] from rfl]
    set gr := gs.getD i #[]
    have hrow := fillRowBucketsAux_spec n i gr (hgr i hi_le) gr.size 0 #[] bkts (by omega)
      rfl hbn (fun _ h => by omega)
    dsimp only at hrow
    set epRow := (fillRowBucketsAux n i gr 0 gr.size #[] bkts).ret.1
    set bkts' := (fillRowBucketsAux n i gr 0 gr.size #[] bkts).ret.2
    have hep' : ∀ t < i + 1, ((epAll.push epRow).getD t #[]).size = (gs.getD t #[]).size ∧
        ∀ r < (gs.getD t #[]).size,
          ((epAll.push epRow).getD t #[]).getD r 0 = groupEndPosVal t (gs.getD t #[]).toList r := by
      intro t ht
      by_cases hti : t = i
      · subst hti
        have hg : (epAll.push epRow).getD t #[] = epRow := by
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega), Option.getD_some]
          simpa only [hsz] using Array.getElem_push_eq (xs := epAll) (x := epRow)
        rw [hg]; exact ⟨hrow.1, hrow.2.2.2.1⟩
      · have hlt : t < i := by omega
        have hg : (epAll.push epRow).getD t #[] = epAll.getD t #[] := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega),
            Array.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some]
          exact Array.getElem_push_lt (by omega)
        rw [hg]; exact hep t hlt
    have hsub := ih (i + 1) (epAll.push epRow) bkts' (by omega)
      (by rw [Array.size_push, hsz]) hrow.2.1 hep'
    dsimp only at hsub
    have hdrop : gs.toList.drop i = gr :: gs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi_lt)]
      dsimp only [gr]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi_lt, Option.getD_some]
      rfl
    have hrem : ((gs.toList.drop i).map Array.size).sum =
        gr.size + ((gs.toList.drop (i + 1)).map Array.size).sum := by
      rw [hdrop, List.map_cons, List.sum_cons]
    have hsp_ep : nestedArraySpace (epAll.push epRow) = nestedArraySpace epAll + 1 + gr.size := by
      rw [nestedArraySpace_eq, nestedArraySpace_eq, Array.size_push, Array.toList_push,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hrow.1]
      omega
    refine ⟨hsub.1, hsub.2.1, ?_, ?_, ?_, hsub.2.2.2.2.2.1, ?_⟩
    · have := hrow.2.2.1; have := hsub.2.2.1; omega
    · have := hsub.2.2.2.1; omega
    · have := hrow.2.2.2.2.2; have := hsub.2.2.2.2.1; omega
    · intro p hp
      rw [hsub.2.2.2.2.2.2 p hp, hrow.2.2.2.2.1 p hp, List.range'_succ, List.flatMap_cons,
        List.append_assoc, List.range'_eq_map_range]
      simp [gr]

private theorem scatterBucketAux_spec (n : ℕ) (bkt : Array (ℕ × ℕ))
    (hbkt : ∀ t < bkt.size, (bkt.getD t (0, 0)).1 ≤ n) :
    ∀ fuel t (saSp : Array (Array ℕ)),
      t + fuel = bkt.size → saSp.size = n + 1 →
      let res := (scatterBucketAux bkt t fuel saSp).ret
      res.size = n + 1 ∧
      (scatterBucketAux bkt t fuel saSp).time ≤ 4 * fuel ∧
      nestedArraySpace res = nestedArraySpace saSp + fuel ∧
      ∀ i ≤ n, (res.getD i #[]).toList =
        (saSp.getD i #[]).toList ++
          (bkt.toList.drop t).filterMap (fun pr => if pr.1 = i then some pr.2 else none) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t saSp htf hsz
    have ht : t = bkt.size := by omega
    subst ht
    have hnil : bkt.toList.drop bkt.size = [] :=
      List.drop_eq_nil_of_le (by rw [Array.length_toList])
    simp only [scatterBucketAux, TimeM.ret_pure, TimeM.time_pure, hnil, List.filterMap_nil,
      List.append_nil]
    exact ⟨hsz, Nat.zero_le _, by omega, fun _ _ => trivial⟩
  | succ fuel ih =>
    intro t saSp htf hsz
    have ht : t < bkt.size := by omega
    unfold scatterBucketAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, arrSetT_ret, arrSetT_time,
      show (default : ℕ × ℕ) = (0, 0) from rfl, show (default : Array ℕ) = #[] from rfl]
    set pr := bkt.getD t (0, 0)
    have hpr1 : pr.1 ≤ n := hbkt t ht
    set saSp' := saSp.setIfInBounds pr.1 ((saSp.getD pr.1 #[]).push pr.2)
    have hsub := ih (t + 1) saSp' (by omega) (by rw [Array.size_setIfInBounds, hsz])
    dsimp only at hsub
    have hsp := nestedArraySpace_set_push_s saSp pr.1 pr.2 (by omega)
    have hsp' : nestedArraySpace saSp' = nestedArraySpace saSp + 1 := hsp
    refine ⟨hsub.1, by omega, by have := hsub.2.2.1; omega, fun i hi => ?_⟩
    rw [hsub.2.2.2 i hi]
    have hdrop : bkt.toList.drop t = pr :: bkt.toList.drop (t + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact ht)]
      dsimp only [pr]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
      rfl
    rw [hdrop, List.filterMap_cons]
    by_cases heq : pr.1 = i
    · simp only [heq, ↓reduceIte]
      have hget : (saSp'.getD i #[]).toList = (saSp.getD i #[]).toList ++ [pr.2] := by
        dsimp only [saSp']; rw [← heq, arrGetD_set_eq_s _ _ _ _ (by omega), Array.toList_push]
      rw [hget, List.append_assoc, List.singleton_append]
    · simp only [heq, ↓reduceIte]
      have hget : (saSp'.getD i #[]).toList = (saSp.getD i #[]).toList := by
        dsimp only [saSp']; rw [arrGetD_set_ne_s _ _ _ _ _ (Ne.symm heq)]
      rw [hget]

private theorem scatterSaAux_spec (n : ℕ) (saRev : Array ℕ) (bkts : Array (Array (ℕ × ℕ)))
    (hsa_sz : saRev.size = n)
    (hbkt_bd : ∀ p < n, ∀ t < (bkts.getD p #[]).size, ((bkts.getD p #[]).getD t (0, 0)).1 ≤ n)
    (hsa_lt : ∀ k < n, saRev.getD k 0 < n) :
    ∀ fuel k (saSp : Array (Array ℕ)),
      k + fuel = n → saSp.size = n + 1 →
      let res := (scatterSaAux saRev bkts k fuel saSp).ret
      let rem := ((saRev.toList.drop k).map (fun p => (bkts.getD p #[]).size)).sum
      res.size = n + 1 ∧
      (scatterSaAux saRev bkts k fuel saSp).time ≤ 2 * fuel + 4 * rem ∧
      nestedArraySpace res = nestedArraySpace saSp + rem ∧
      ∀ i ≤ n, (res.getD i #[]).toList =
        (saSp.getD i #[]).toList ++
          ((saRev.toList.drop k).flatMap (fun p => (bkts.getD p #[]).toList)).filterMap
            (fun pr => if pr.1 = i then some pr.2 else none) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k saSp hkf hsz
    have hk : k = n := by omega
    subst hk
    simp only [scatterSaAux, TimeM.ret_pure, TimeM.time_pure,
      List.drop_eq_nil_of_le (by rw [Array.length_toList, hsa_sz]), List.map_nil, List.sum_nil,
      List.flatMap_nil, List.filterMap_nil, List.append_nil]
    exact ⟨hsz, Nat.zero_le _, by omega, fun _ _ => trivial⟩
  | succ fuel ih =>
    intro k saSp hkf hsz
    have hk : k < n := by omega
    unfold scatterSaAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl, show (default : Array (ℕ × ℕ)) = #[] from rfl]
    set p := saRev.getD k 0
    have hp : p < n := hsa_lt k hk
    have hsc := scatterBucketAux_spec n (bkts.getD p #[]) (hbkt_bd p hp)
      (bkts.getD p #[]).size 0 saSp (by omega) hsz
    dsimp only at hsc
    set saSp' := (scatterBucketAux (bkts.getD p #[]) 0 (bkts.getD p #[]).size saSp).ret
    have hsub := ih (k + 1) saSp' (by omega) hsc.1
    dsimp only at hsub
    have hdrop : saRev.toList.drop k = p :: saRev.toList.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [Array.length_toList, hsa_sz]; exact hk)]
      dsimp only [p]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      rfl
    have hrem : ((saRev.toList.drop k).map (fun q => (bkts.getD q #[]).size)).sum =
        (bkts.getD p #[]).size +
          ((saRev.toList.drop (k + 1)).map (fun q => (bkts.getD q #[]).size)).sum := by
      rw [hdrop, List.map_cons, List.sum_cons]
    refine ⟨hsub.1, by have := hsc.2.1; have := hsub.2.1; omega,
      by have := hsc.2.2.1; have := hsub.2.2.1; omega, fun i hi => ?_⟩
    rw [hsub.2.2.2 i hi, hsc.2.2.2 i hi, List.drop_zero, hdrop, List.flatMap_cons,
      List.filterMap_append, List.append_assoc]

private theorem buildLcpRowAux_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    (epRow saRow : Array ℕ) :
    ∀ fuel j (acc : Array ℕ),
      1 ≤ j → j + fuel = saRow.size → acc.size = j →
      (∀ t, 1 ≤ t → t < j →
        acc.getD t 0 = leftLCE T.toList (epRow.getD (saRow.getD (t - 1) 0) 0)
          (epRow.getD (saRow.getD t 0) 0)) →
      let res := (buildLcpRowAux lce epRow saRow j fuel acc).ret
      res.size = saRow.size ∧
      (buildLcpRowAux lce epRow saRow j fuel acc).time ≤ 25 * fuel ∧
      ∀ t, 1 ≤ t → t < saRow.size →
        res.getD t 0 = leftLCE T.toList (epRow.getD (saRow.getD (t - 1) 0) 0)
          (epRow.getD (saRow.getD t 0) 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j acc _ hjf hsz hinv
    have hj : j = saRow.size := by omega
    subst hj
    simp only [buildLcpRowAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, Nat.zero_le _, hinv⟩
  | succ fuel ih =>
    intro j acc hj1 hjf hsz hinv
    unfold buildLcpRowAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
    have hl := hlce.2.2.2.2.1 (epRow.getD (saRow.getD (j - 1) 0) 0)
      (epRow.getD (saRow.getD j 0) 0)
    set v := (leftLCET lce (epRow.getD (saRow.getD (j - 1) 0) 0)
      (epRow.getD (saRow.getD j 0) 0)).ret
    have hinv' : ∀ t, 1 ≤ t → t < j + 1 →
        (acc.push v).getD t 0 = leftLCE T.toList (epRow.getD (saRow.getD (t - 1) 0) 0)
          (epRow.getD (saRow.getD t 0) 0) := by
      intro t ht1 ht2
      by_cases htj : t = j
      · subst htj
        have : (acc.push v).getD t 0 = v := by
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega), Option.getD_some]
          simpa only [hsz] using Array.getElem_push_eq (xs := acc) (x := v)
        rw [this]; exact hl.1
      · have hlt : t < j := by omega
        have : (acc.push v).getD t 0 = acc.getD t 0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega),
            Array.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some]
          exact Array.getElem_push_lt (by omega)
        rw [this]; exact hinv t ht1 hlt
    have hsub := ih (j + 1) (acc.push v) (by omega) (by omega) (by rw [Array.size_push, hsz]) hinv'
    dsimp only at hsub
    exact ⟨hsub.1, by have := hl.2; omega, hsub.2.2⟩

private theorem buildAllLcpAux_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    (epAll saAll : Array (Array ℕ)) (hsa_sz : saAll.size = T.size + 1) :
    ∀ fuel i (acc : Array (Array ℕ)),
      i + fuel = T.size + 1 → acc.size = i →
      (∀ t < i, (acc.getD t #[]).size = (saAll.getD t #[]).size ∧
        ∀ j, 1 ≤ j → j < (saAll.getD t #[]).size →
          (acc.getD t #[]).getD j 0 =
            leftLCE T.toList ((epAll.getD t #[]).getD ((saAll.getD t #[]).getD (j - 1) 0) 0)
              ((epAll.getD t #[]).getD ((saAll.getD t #[]).getD j 0) 0)) →
      let res := (buildAllLcpAux lce epAll saAll i fuel acc).ret
      let rem := ((saAll.toList.drop i).map Array.size).sum
      res.size = T.size + 1 ∧
      (buildAllLcpAux lce epAll saAll i fuel acc).time ≤ 4 * fuel + 25 * rem ∧
      nestedArraySpace res = nestedArraySpace acc + fuel + rem ∧
      ∀ t ≤ T.size, (res.getD t #[]).size = (saAll.getD t #[]).size ∧
        ∀ j, 1 ≤ j → j < (saAll.getD t #[]).size →
          (res.getD t #[]).getD j 0 =
            leftLCE T.toList ((epAll.getD t #[]).getD ((saAll.getD t #[]).getD (j - 1) 0) 0)
              ((epAll.getD t #[]).getD ((saAll.getD t #[]).getD j 0) 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc hif hsz hinv
    have hi : i = T.size + 1 := by omega
    subst hi
    simp only [buildAllLcpAux, TimeM.ret_pure, TimeM.time_pure,
      List.drop_eq_nil_of_le (by rw [Array.length_toList, hsa_sz]), List.map_nil, List.sum_nil]
    exact ⟨hsz, Nat.zero_le _, by omega, fun t ht => hinv t (by omega)⟩
  | succ fuel ih =>
    intro i acc hif hsz hinv
    have hi : i < saAll.size := by omega
    unfold buildAllLcpAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : Array ℕ) = #[] from rfl]
    set epRow := epAll.getD i #[]
    set saRow := saAll.getD i #[]
    have hrow : (buildLcpRowOrEmptyT lce epRow saRow).ret.size = saRow.size ∧
      (buildLcpRowOrEmptyT lce epRow saRow).time ≤ 1 + 25 * saRow.size ∧
      ∀ j, 1 ≤ j → j < saRow.size →
        (buildLcpRowOrEmptyT lce epRow saRow).ret.getD j 0 =
          leftLCE T.toList (epRow.getD (saRow.getD (j - 1) 0) 0)
            (epRow.getD (saRow.getD j 0) 0) := by
      unfold buildLcpRowOrEmptyT
      by_cases h0 : saRow.size = 0
      · simp only [h0, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        exact ⟨rfl, by omega, fun _ _ h => by omega⟩
      · simp only [h0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
        have hr := buildLcpRowAux_spec hlce epRow saRow (saRow.size - 1) 1 (#[].push 0)
          le_rfl (by omega) rfl (fun _ h1 h2 => by omega)
        dsimp only at hr
        exact ⟨hr.1, by omega, hr.2.2⟩
    set lcpRow := (buildLcpRowOrEmptyT lce epRow saRow).ret
    have hinv' : ∀ t < i + 1, ((acc.push lcpRow).getD t #[]).size = (saAll.getD t #[]).size ∧
        ∀ j, 1 ≤ j → j < (saAll.getD t #[]).size →
          ((acc.push lcpRow).getD t #[]).getD j 0 =
            leftLCE T.toList ((epAll.getD t #[]).getD ((saAll.getD t #[]).getD (j - 1) 0) 0)
              ((epAll.getD t #[]).getD ((saAll.getD t #[]).getD j 0) 0) := by
      intro t ht
      by_cases hti : t = i
      · subst hti
        have hg : (acc.push lcpRow).getD t #[] = lcpRow := by
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega), Option.getD_some]
          simpa only [hsz] using Array.getElem_push_eq (xs := acc) (x := lcpRow)
        rw [hg]; exact ⟨hrow.1, hrow.2.2⟩
      · have hlt : t < i := by omega
        have hg : (acc.push lcpRow).getD t #[] = acc.getD t #[] := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega),
            Array.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some]
          exact Array.getElem_push_lt (by omega)
        rw [hg]; exact hinv t hlt
    have hsub := ih (i + 1) (acc.push lcpRow) (by omega) (by rw [Array.size_push, hsz]) hinv'
    dsimp only at hsub
    have hdrop : saAll.toList.drop i = saRow :: saAll.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi)]
      dsimp only [saRow]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
      rfl
    have hrem : ((saAll.toList.drop i).map Array.size).sum =
        saRow.size + ((saAll.toList.drop (i + 1)).map Array.size).sum := by
      rw [hdrop, List.map_cons, List.sum_cons]
    have hsp : nestedArraySpace (acc.push lcpRow) = nestedArraySpace acc + 1 + saRow.size := by
      rw [nestedArraySpace_eq, nestedArraySpace_eq, Array.size_push, Array.toList_push,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hrow.1]
      omega
    have ht1 := hrow.2.1; have ht2 := hsub.2.1; have hsp2 := hsub.2.2.1
    dsimp only [lcpRow, saRow, epRow] at ht1 ht2 hsp2 hrem hsp ⊢
    exact ⟨hsub.1, by omega, by omega, hsub.2.2.2⟩

private theorem perm_sum_eq {l1 l2 : List ℕ} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sparse_sa_perm_and_sorted (T : Array ℕ) (saRev : Array ℕ)
    (hsaRev : IsSuffixArray T.toList.reverse saRev.toList)
    (i : ℕ) (hi : i ≤ T.size) :
    let n := T.size
    let Y := T.toList.take i
    let g := palGroups T.toList i
    let m := g.length
    let A := saRev.toList.flatMap (fun p =>
      ((List.range m).filter (fun q => decide (n - groupEndPosVal i g q = p))))
    A.Perm (List.range m) ∧
    ∀ a b (hab : a < b) (hb : b < A.length),
      groupW Y g (A[a]'(Nat.lt_trans hab hb)) < groupW Y g (A[b]'hb) := by
  dsimp only
  set n := T.size
  set Y := T.toList.take i
  set g := palGroups T.toList i
  set m := g.length
  have hT_len : T.toList.length = n := Array.length_toList
  have hep := groupEndPosVal_spec T.toList (by omega : i ≤ T.toList.length)
  dsimp only at hep
  have hinj : ∀ q1 < m, ∀ q2 < m,
      n - groupEndPosVal i g q1 = n - groupEndPosVal i g q2 → q1 = q2 := by
    intro q1 h1 q2 h2 heq
    rcases lt_trichotomy q1 q2 with hlt | rfl | hgt
    · have ha := hep.2 q1 q2 hlt h2
      have hb := (hep.1 q1 h1).2.1; have hc := (hep.1 q2 h2).2.1
      dsimp only [n, g] at *; omega
    · rfl
    · have ha := hep.2 q2 q1 hgt h1
      have hb := (hep.1 q1 h1).2.1; have hc := (hep.1 q2 h2).2.1
      dsimp only [n, g] at *; omega
  have hsingle : ∀ p, ((List.range m).filter (fun q => decide (n - groupEndPosVal i g q =
    p))).Pairwise
      (fun _ _ => False) := by
    intro p
    refine (List.pairwise_lt_range (n := m)).filter _ |>.imp_of_mem (fun {a b} ha hb hlt => ?_)
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha hb
    exact absurd (hinj a ha.1 b hb.1 (ha.2.trans hb.2.symm)) (Nat.ne_of_lt hlt)
  have hpw : (saRev.toList.flatMap (fun p =>
      (List.range m).filter (fun q => decide (n - groupEndPosVal i g q = p)))).Pairwise
        (fun q1 q2 => groupW Y g q1 < groupW Y g q2) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun p _ => (hsingle p).imp (fun h => False.elim h), ?_⟩
    refine hsaRev.sorted.imp_of_mem (fun {p1 p2} _ _ hlt q1 hq1 q2 hq2 => ?_)
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hq1 hq2
    have hrev_drop : ∀ q < m,
        groupW Y g q = T.toList.reverse.drop (n - groupEndPosVal i g q) := by
      intro q hq
      rw [← (hep.1 q hq).2.2]
      have hlen : (T.toList.drop (groupEndPosVal i g q)).reverse.length =
          n - groupEndPosVal i g q := by simp [hT_len]
      have h := congrArg (List.drop (n - groupEndPosVal i g q) ∘ List.reverse)
        (List.take_append_drop (groupEndPosVal i g q) T.toList)
      simp only [Function.comp_apply, List.reverse_append] at h
      rw [List.drop_left' hlen] at h
      exact h
    rw [hrev_drop q1 hq1.1, hrev_drop q2 hq2.1, hq1.2, hq2.2]
    exact hlt
  have hnd : (saRev.toList.flatMap (fun p =>
      (List.range m).filter (fun q => decide (n - groupEndPosVal i g q = p)))).Nodup :=
    hpw.imp (fun h => by intro heq; subst heq; exact lt_irrefl _ h)
  have hperm : (saRev.toList.flatMap (fun p =>
      (List.range m).filter (fun q => decide (n - groupEndPosVal i g q = p)))).Perm
        (List.range m) := by
    rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
    intro q
    rw [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨_, _, hq⟩
      rw [List.mem_filter, List.mem_range] at hq; exact hq.1
    · intro hq
      have hbd1 := (hep.1 q hq).1; have hbd2 := (hep.1 q hq).2.1
      change 1 ≤ groupEndPosVal i g q at hbd1; change groupEndPosVal i g q ≤ i at hbd2
      refine ⟨n - groupEndPosVal i g q,
        hsaRev.mem_iff.mpr (by rw [List.length_reverse, hT_len]; dsimp only [n] at *; omega),
        List.mem_filter.mpr ⟨List.mem_range.mpr hq, decide_eq_true rfl⟩⟩
  refine ⟨hperm, fun a b hab hb => ?_⟩
  exact (List.pairwise_iff_getElem.mp hpw) a b (by omega) hb hab

/-- **Exact Linear-Time Sparse Suffix Array Construction** (`main.tex:676-690`):
`buildSparseSAT gs lce` constructs `SparseSAValid T sp` in `≤ 80 * (|T| + 1)` time and
`≤ 10 * (|T| + 1)` words of space. -/
theorem buildSparseSAT_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    (gs : Array (Array PalGroup))
    (hgs_sz : gs.size = T.size + 1)
    (hgs_sum : (gs.toList.map Array.size).sum ≤ 2 * T.size)
    (hgs_eq : ∀ i ≤ T.size, (gs.getD i #[]).toList = palGroups T.toList i) :
    let sp := (buildSparseSAT gs lce).ret
    (buildSparseSAT gs lce).time ≤ 80 * (T.size + 1) ∧
    sp.wordSpace ≤ 10 * (T.size + 1) ∧
    SparseSAValid T sp := by
  set n := T.size
  have hsa_sz : lce.saRev.size = n := by
    have := hlce.2.2.1.length_eq; simpa [List.length_reverse] using this
  have hgr_bd : ∀ i ≤ n, ∀ r < (gs.getD i #[]).size,
      1 ≤ groupEndPosVal i (gs.getD i #[]).toList r ∧
      groupEndPosVal i (gs.getD i #[]).toList r ≤ n := by
    intro i hi r hr
    have hr' : r < (palGroups T.toList i).length := by
      rw [← hgs_eq i hi, Array.length_toList]; exact hr
    rw [hgs_eq i hi]
    have h := (groupEndPosVal_spec T.toList (by simpa using hi)).1 r hr'
    exact ⟨h.1, by omega⟩
  have h1 := buildEndPosBucketsAux_spec n gs hgs_sz hgr_bd (n + 1) 0 #[]
    (Array.replicate n (#[] : Array (ℕ × ℕ))) (by omega) rfl Array.size_replicate
    (fun _ h => by omega)
  dsimp only at h1
  set epAll := (buildEndPosBucketsAux n gs 0 (n + 1) #[]
    (Array.replicate n (#[] : Array (ℕ × ℕ)))).ret.1
  set bkts := (buildEndPosBucketsAux n gs 0 (n + 1) #[]
    (Array.replicate n (#[] : Array (ℕ × ℕ)))).ret.2
  have hbkts_list : ∀ p < n, (bkts.getD p #[]).toList =
      (List.range (n + 1)).flatMap (fun t =>
        ((List.range (gs.getD t #[]).size).filter
          (fun q => decide (n - groupEndPosVal t (gs.getD t #[]).toList q = p))).map
          (fun q => (t, q))) := by
    intro p hp
    have h := h1.2.2.2.2.2.2 p hp
    have hnil : ((Array.replicate n (#[] : Array (ℕ × ℕ))).getD p #[]).toList = [] := by
      simp [Array.getD, hp]
    rw [hnil, List.nil_append, List.range'_eq_map_range] at h
    simpa using h
  have hbkt_bd : ∀ p < n, ∀ t < (bkts.getD p #[]).size,
      ((bkts.getD p #[]).getD t (0, 0)).1 ≤ n := by
    intro p hp t ht
    have hmem : (bkts.getD p #[]).getD t (0, 0) ∈ (bkts.getD p #[]).toList := by
      rw [Array.getD_eq_getD_getElem? (xs := bkts.getD p #[]),
        Array.getElem?_eq_getElem ht, Option.getD_some, ← Array.getElem_toList]
      exact List.getElem_mem (by rw [Array.length_toList]; exact ht)
    rw [hbkts_list p hp, List.mem_flatMap] at hmem
    rcases hmem with ⟨i, hi_rng, hmem2⟩
    rw [List.mem_map] at hmem2
    rcases hmem2 with ⟨_, _, heq⟩
    rw [← heq]; rw [List.mem_range] at hi_rng; omega
  have hsa_lt : ∀ k < n, lce.saRev.getD k 0 < n := by
    intro k hk
    have h := hlce.2.2.1.getElem_lt (by rw [Array.length_toList, hsa_sz]; exact hk)
    have hlen : T.toList.reverse.length = n := by rw [List.length_reverse, Array.length_toList]
    rw [hlen] at h
    rw [Array.getD_eq_getD_getElem? (xs := lce.saRev), Array.getElem?_eq_getElem (by omega),
      Option.getD_some]
    exact h
  have h2 := scatterSaAux_spec n lce.saRev bkts hsa_sz hbkt_bd hsa_lt n 0
    (Array.replicate (n + 1) (#[] : Array ℕ)) (by omega) Array.size_replicate
  dsimp only at h2
  set saAll := (scatterSaAux lce.saRev bkts 0 n
    (Array.replicate (n + 1) (#[] : Array ℕ))).ret
  have hbkts_sum : (lce.saRev.toList.map (fun p => (bkts.getD p #[]).size)).sum =
      (gs.toList.map Array.size).sum := by
    have hperm0 : lce.saRev.toList.Perm (List.range n) := by
      simpa [List.length_reverse, Array.length_toList] using hlce.2.2.1.perm
    have hperm : (lce.saRev.toList.map (fun p => (bkts.getD p #[]).size)).Perm
        ((List.range n).map (fun p => (bkts.getD p #[]).size)) := hperm0.map _
    rw [perm_sum_eq hperm]
    have hmap_eq : (List.range n).map (fun p => (bkts.getD p #[]).size) =
        bkts.toList.map Array.size := by
      apply List.ext_getElem (by simp [h1.2.1])
      intro p hp1 hp2
      simp only [List.getElem_map, List.getElem_range]
      simp [Array.getD, h1.2.1, show p < n by simpa using hp1]
    rw [hmap_eq]
    have hsp := h1.2.2.2.2.1
    rw [nestedArraySpace_eq, nestedArraySpace_eq, h1.2.1, Array.size_replicate,
      List.drop_zero] at hsp
    have h0 : ((Array.replicate n (#[] : Array (ℕ × ℕ))).toList.map Array.size).sum = 0 := by simp
    omega
  have h3 := buildAllLcpAux_spec hlce epAll saAll h2.1 (n + 1) 0 #[] (by omega) rfl
    (fun _ h => by omega)
  dsimp only at h3
  set lcpAll := (buildAllLcpAux lce epAll saAll 0 (n + 1) #[]).ret
  have hsaAll_sum : (saAll.toList.map Array.size).sum = (gs.toList.map Array.size).sum := by
    have hsp := h2.2.2.1
    rw [nestedArraySpace_eq, nestedArraySpace_eq, h2.1, Array.size_replicate,
      List.drop_zero, hbkts_sum] at hsp
    have h0 : ((Array.replicate (n + 1) (#[] : Array ℕ)).toList.map Array.size).sum = 0 := by simp
    omega
  have hsp_ret : (buildSparseSAT gs lce).ret = ⟨n, epAll, saAll, lcpAll⟩ := by
    unfold buildSparseSAT; rw [hlce.1]
    simp only [TimeM.ret_bind, TimeM.ret_pure, arrMkT_ret]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold buildSparseSAT; rw [hlce.1]
    simp only [TimeM.time_bind, TimeM.time_pure, arrMkT_time, arrMkT_ret]
    have ht1 := h1.2.2.1; rw [List.drop_zero] at ht1
    have ht2 := h2.2.1; rw [List.drop_zero, hbkts_sum] at ht2
    have ht3 := h3.2.1; rw [List.drop_zero, hsaAll_sum] at ht3
    dsimp only [epAll, bkts, saAll, lcpAll, n] at ht1 ht2 ht3 ⊢
    omega
  · rw [hsp_ret]; unfold SparseSAIndex.wordSpace
    have hsp1 := h1.2.2.2.1; rw [List.drop_zero] at hsp1
    have hsp2 := h2.2.2.1; rw [List.drop_zero, hbkts_sum] at hsp2
    have hsp3 := h3.2.2.1; rw [List.drop_zero, hsaAll_sum] at hsp3
    have h0a : nestedArraySpace (#[] : Array (Array ℕ)) = 0 := by rw [nestedArraySpace_eq]; simp
    have h0b : nestedArraySpace (Array.replicate (n + 1) (#[] : Array ℕ)) = n + 1 := by
      rw [nestedArraySpace_eq]; simp
    dsimp only [epAll, bkts, saAll, lcpAll, n] at hsp1 hsp2 hsp3 h0b ⊢
    omega
  · rw [hsp_ret]; unfold SparseSAValid
    refine ⟨rfl, h1.1, h2.1, h3.1, fun i hi => ?_⟩
    dsimp only
    set Y := T.toList.take i
    set g := palGroups T.toList i
    set m := g.length
    have hgi_len : (gs.getD i #[]).size = m := by
      rw [← Array.length_toList, hgs_eq i hi]
    have hfilter_eq : (saAll.getD i #[]).toList =
        lce.saRev.toList.flatMap (fun p =>
          (List.range m).filter (fun q => decide (n - groupEndPosVal i g q = p))) := by
      have h := h2.2.2.2 i hi
      have hnil : ((Array.replicate (n + 1) (#[] : Array ℕ)).getD i #[]).toList = [] := by
        simp [Array.getD, show i < n + 1 by omega]
      rw [hnil, List.nil_append, List.drop_zero, List.filterMap_flatMap] at h
      rw [h]
      apply List.flatMap_congr
      intro p hp_mem
      have hp_lt : p < n := by
        have := hlce.2.2.1.mem_iff.mp hp_mem; simpa [List.length_reverse] using this
      rw [hbkts_list p hp_lt, List.filterMap_flatMap]
      have hstep : ∀ t, ((List.range (gs.getD t #[]).size).filter
          (fun q => decide (n - groupEndPosVal t (gs.getD t #[]).toList q = p))
          |>.map (fun q => (t, q))).filterMap (fun pr => if pr.1 = i then some pr.2 else none) =
          if t = i then
            (List.range m).filter (fun q => decide (n - groupEndPosVal i g q = p))
          else [] := by
        intro t
        rw [List.filterMap_map]
        by_cases hti : t = i
        · subst hti
          simp only [↓reduceIte, Function.comp_def, List.filterMap_some, hgi_len, hgs_eq t hi]
          rfl
        · simp only [hti, ↓reduceIte, Function.comp_def, List.filterMap_none]
      have hcongr := List.flatMap_congr (l := List.range (n + 1)) (fun t _ => hstep t)
      rw [hcongr]
      have hsplit : List.range (n + 1) = List.range i ++ [i] ++ List.range' (i + 1) (n - i) := by
        rw [List.range_eq_range', List.range_eq_range',
          show n + 1 = i + (1 + (n - i)) by omega, List.append_assoc,
          show [i] = List.range' i 1 from (List.range'_one (s := i)).symm,
          ← List.range'_append, ← List.range'_append, Nat.zero_add, Nat.one_mul, Nat.one_mul]
      rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
      simp only [↓reduceIte]
      have hnil1 : ((List.range i).flatMap (fun t => if t = i then
          (List.range m).filter (fun q => decide (n - groupEndPosVal i g q = p)) else [])) =
            [] := by
        rw [List.flatMap_eq_nil_iff]; intro t ht; rw [List.mem_range] at ht
        simp [show t ≠ i by omega]
      have hnil2 : ((List.range' (i + 1) (n - i)).flatMap (fun t => if t = i then
          (List.range m).filter (fun q => decide (n - groupEndPosVal i g q = p)) else [])) =
            [] := by
        rw [List.flatMap_eq_nil_iff]; intro t ht; rw [List.mem_range'] at ht
        rcases ht with ⟨k, _, rfl⟩; simp [show i + 1 + k ≠ i by omega]
      rw [hnil1, hnil2, List.nil_append, List.append_nil]
    have hps := sparse_sa_perm_and_sorted T lce.saRev hlce.2.2.1 i hi
    dsimp only at hps
    have hsa_len : (saAll.getD i #[]).size = m := by
      have := hps.1.length_eq
      rw [← hfilter_eq, Array.length_toList, List.length_range] at this; exact this
    have hep_i := h1.2.2.2.2.2.1 i hi
    have hlcp_i := h3.2.2.2 i hi
    have hep_spec : ∀ r < m, 1 ≤ (epAll.getD i #[]).getD r 0 ∧
        (epAll.getD i #[]).getD r 0 ≤ i ∧
        (T.toList.take ((epAll.getD i #[]).getD r 0)).reverse = groupW Y g r := by
      intro r hr
      rw [hep_i.2 r (by omega), hgs_eq i hi]
      exact (groupEndPosVal_spec T.toList (by simpa using hi)).1 r hr
    refine ⟨by rw [hep_i.1, hgi_len], hsa_len, by rw [hlcp_i.1, hsa_len], hep_spec,
      by rw [hfilter_eq]; exact hps.1, ?_, ?_⟩
    · intro a b hab hb
      have ha_eq : (saAll.getD i #[]).getD a 0 =
          (saAll.getD i #[]).toList[a]'(by rw [Array.length_toList, hsa_len]; omega) := by
        rw [Array.getD_eq_getD_getElem? (xs := saAll.getD i #[]),
          Array.getElem?_eq_getElem (by omega), Option.getD_some, Array.getElem_toList]
      have hb_eq : (saAll.getD i #[]).getD b 0 =
          (saAll.getD i #[]).toList[b]'(by rw [Array.length_toList, hsa_len]; omega) := by
        rw [Array.getD_eq_getD_getElem? (xs := saAll.getD i #[]),
          Array.getElem?_eq_getElem (by omega), Option.getD_some, Array.getElem_toList]
      rw [ha_eq, hb_eq]
      have h2' := hps.2 a b hab (by rw [← hfilter_eq, Array.length_toList, hsa_len]; exact hb)
      have hfe_a : (saAll.getD i #[]).toList[a]'(by rw [Array.length_toList, hsa_len]; omega) =
          (lce.saRev.toList.flatMap (fun p =>
            (List.range m).filter (fun q => decide (n - groupEndPosVal i g q = p))))[a]'(by
              rw [← hfilter_eq, Array.length_toList, hsa_len]; omega) := by
        simp only [hfilter_eq]
      have hfe_b : (saAll.getD i #[]).toList[b]'(by rw [Array.length_toList, hsa_len]; omega) =
          (lce.saRev.toList.flatMap (fun p =>
            (List.range m).filter (fun q => decide (n - groupEndPosVal i g q = p))))[b]'(by
              rw [← hfilter_eq, Array.length_toList, hsa_len]; omega) := by
        simp only [hfilter_eq]
      rw [hfe_a, hfe_b]; exact h2'
    · intro j hj1 hjm
      rw [hlcp_i.2 j hj1 (by omega), leftLCE_eq]
      have hmem : ∀ t < m, (saAll.getD i #[]).getD t 0 < m := by
        intro t ht
        have hm : (saAll.getD i #[]).getD t 0 ∈ (saAll.getD i #[]).toList := by
          rw [Array.getD_eq_getD_getElem? (xs := saAll.getD i #[]),
            Array.getElem?_eq_getElem (by omega), Option.getD_some, ← Array.getElem_toList]
          exact List.getElem_mem (by rw [Array.length_toList]; omega)
        rw [hfilter_eq, hps.1.mem_iff, List.mem_range] at hm; exact hm
      rw [(hep_spec _ (hmem (j - 1) (by omega))).2.2, (hep_spec _ (hmem j hjm)).2.2]

/-! ## Lemma 6: Manber–Myers Search on `A_i` (`main.tex:691-705`) -/

private def findWLoopAux (lce : LCEIndex) (epRow saRow : Array ℕ) (i_e : ℕ) (X : Array ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → TimeM ℕ (ℕ × ℕ)
  | 0, lo, hi, lcpLo, lcpHi =>
    if lcpHi ≤ lcpLo then pure (lo, lcpLo) else pure (hi, lcpHi)
  | fuel + 1, lo, hi, lcpLo, lcpHi =>
    if lo + 1 ≥ hi then
      if lcpHi ≤ lcpLo then pure (lo, lcpLo) else pure (hi, lcpHi)
    else do
      let mid := (lo + hi) / 2
      let rMid ← arrGetT saRow mid
      let posMid ← arrGetT epRow rMid
      if lcpHi ≤ lcpLo then do
        let rLo ← arrGetT saRow lo
        let posLo ← arrGetT epRow rLo
        let delta ← leftLCET lce posLo posMid
        if lcpLo < delta then
          findWLoopAux lce epRow saRow i_e X fuel mid hi lcpLo lcpHi
        else if delta < lcpLo then
          findWLoopAux lce epRow saRow i_e X fuel lo mid lcpLo delta
        else do
          let lcpMid ← lcpRevWithZT lce posMid i_e X lcpLo
          let lt ← lexLtRevWithZT lce posMid i_e X lcpMid
          if lt then findWLoopAux lce epRow saRow i_e X fuel mid hi lcpMid lcpHi
          else findWLoopAux lce epRow saRow i_e X fuel lo mid lcpLo lcpMid
      else do
        let rHi ← arrGetT saRow hi
        let posHi ← arrGetT epRow rHi
        let delta ← leftLCET lce posMid posHi
        if lcpHi < delta then
          findWLoopAux lce epRow saRow i_e X fuel lo mid lcpLo lcpHi
        else if delta < lcpHi then
          findWLoopAux lce epRow saRow i_e X fuel mid hi delta lcpHi
        else do
          let lcpMid ← lcpRevWithZT lce posMid i_e X lcpHi
          let lt ← lexLtRevWithZT lce posMid i_e X lcpMid
          if lt then findWLoopAux lce epRow saRow i_e X fuel mid hi lcpMid lcpHi
          else findWLoopAux lce epRow saRow i_e X fuel lo mid lcpLo lcpMid

/-- **Lemma 6** (`lem:find_W`, `main.tex:669-705`): find `(jStar, lcpStar)` with `jStar < |A_{i_b}|`
maximizes `lcp(W_{A_{i_b}[j]}, X ++ T[i_e..n))` in `O(|X| + log log n)` time. -/
def findWT (lce : LCEIndex) (sp : SparseSAIndex) (i_b i_e : ℕ) (X : Array ℕ) :
    TimeM ℕ (ℕ × ℕ) := do
  let epRow ← arrGetT sp.endPos i_b
  let saRow ← arrGetT sp.saSparse i_b
  let m := saRow.size
  if m = 0 then pure (0, 0)
  else do
    let r0 ← arrGetT saRow 0
    let pos0 ← arrGetT epRow r0
    let lcp0 ← lcpRevWithZT lce pos0 i_e X 0
    let lt0 ← lexLtRevWithZT lce pos0 i_e X lcp0
    if !lt0 || m = 1 then pure (0, lcp0)
    else do
      let rLast ← arrGetT saRow (m - 1)
      let posLast ← arrGetT epRow rLast
      let lcpLast ← lcpRevWithZT lce posLast i_e X 0
      let ltLast ← lexLtRevWithZT lce posLast i_e X lcpLast
      if ltLast then pure (m - 1, lcpLast)
      else findWLoopAux lce epRow saRow i_e X (Nat.log 2 m + 1) 0 (m - 1) lcp0 lcpLast

private theorem lex_lt_of_gt_lcp_left {a b Z : List ℕ}
    (haZ : a < Z) (hgt : List.lcpLen a Z < List.lcpLen a b) : b < Z := by
  have hlcp : List.lcpLen b Z = List.lcpLen a Z := by
    have h := lcpLen_eq_of_lt_left (a := Z) (b := a) (c := b)
      (by rw [List.lcpLen_comm Z a]; exact hgt)
    rw [List.lcpLen_comm Z b, List.lcpLen_comm Z a] at h; exact h
  have h1 := (lex_lt_iff_of_lcpLen a Z).mp haZ
  rcases h1 with ⟨hlen, _⟩ | ⟨ha_lt, hZ_lt, hchar⟩
  · have := List.lcpLen_le_length_left a b; omega
  · obtain ⟨_, hb_lt, heq⟩ := getElem_eq_of_lt_lcpLen hgt
    rw [lex_lt_iff_of_lcpLen b Z]
    exact Or.inr ⟨by omega, by omega, by simpa only [hlcp, ← heq] using hchar⟩

private theorem lex_le_of_lt_lcp_left {a b Z : List ℕ}
    (hab : a < b) (hlt : List.lcpLen a b < List.lcpLen a Z) : Z ≤ b := by
  have hlcp : List.lcpLen Z b = List.lcpLen a b := by
    have h := lcpLen_eq_of_lt_left (a := b) (b := a) (c := Z)
      (by rw [List.lcpLen_comm b a]; exact hlt)
    rw [List.lcpLen_comm b Z, List.lcpLen_comm b a] at h; exact h
  have h1 := (lex_lt_iff_of_lcpLen a b).mp hab
  rcases h1 with ⟨hlen, _⟩ | ⟨ha_lt, hb_lt, hchar⟩
  · have := List.lcpLen_le_length_left a Z; omega
  · obtain ⟨_, hZ_lt, heq⟩ := getElem_eq_of_lt_lcpLen hlt
    have hZb : Z < b := by
      rw [lex_lt_iff_of_lcpLen Z b]
      exact Or.inr ⟨by omega, by omega, by simpa only [hlcp, ← heq] using hchar⟩
    exact hZb.le

private theorem lex_le_of_gt_lcp_right {b c Z : List ℕ}
    (hZc : Z ≤ c) (hgt : List.lcpLen c Z < List.lcpLen b c) : Z ≤ b := by
  have hZlt : Z < c := by
    rcases eq_or_lt_of_le hZc with rfl | hlt
    · have := List.lcpLen_le_length_right b Z
      rw [List.lcpLen_self] at hgt; omega
    · exact hlt
  have hlcp : List.lcpLen Z b = List.lcpLen Z c := by
    have h := lcpLen_eq_of_lt_left (a := Z) (b := c) (c := b)
      (by rw [List.lcpLen_comm Z c, List.lcpLen_comm c b]; exact hgt)
    exact h
  have h1 := (lex_lt_iff_of_lcpLen Z c).mp hZlt
  obtain ⟨hb_lt, _, heq⟩ := getElem_eq_of_lt_lcpLen (by rw [List.lcpLen_comm c Z] at hgt; exact hgt)
  have hZb : Z < b := by
    rw [lex_lt_iff_of_lcpLen Z b]
    rcases h1 with ⟨hlen, _⟩ | ⟨hZ_lt, hc_lt, hchar⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by simpa only [hlcp, heq] using hchar⟩
  exact hZb.le

private theorem lex_lt_of_lt_lcp_right {b c Z : List ℕ}
    (hbc : b < c) (hlt : List.lcpLen b c < List.lcpLen c Z) : b < Z := by
  have hlcp : List.lcpLen b Z = List.lcpLen b c := lcpLen_eq_of_lt_left hlt
  have h1 := (lex_lt_iff_of_lcpLen b c).mp hbc
  obtain ⟨_, hZ_lt, heq⟩ := getElem_eq_of_lt_lcpLen hlt
  rw [lex_lt_iff_of_lcpLen b Z]
  rcases h1 with ⟨hlen, _⟩ | ⟨hb_lt, hc_lt, hchar⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by simpa only [hlcp, ← heq] using hchar⟩

private theorem findWLoopAux_spec {T : Array ℕ} {lce : LCEIndex} (hlce : LCEValid T lce)
    (epRow saRow : Array ℕ) (i_e : ℕ) (X : Array ℕ) (hie : i_e ≤ T.size)
    (W : ℕ → List ℕ) (m : ℕ)
    (hep : ∀ j < m, epRow.getD (saRow.getD j 0) 0 ≤ T.size ∧
      (T.toList.take (epRow.getD (saRow.getD j 0) 0)).reverse = W j)
    (hsort : ∀ a b, a < b → b < m → W a < W b) :
    let Z := X.toList ++ T.toList.drop i_e
    ∀ fuel lo hi lcpLo lcpHi,
      lo < hi → hi < m → hi - lo ≤ 2 ^ fuel →
      W lo < Z → Z ≤ W hi →
      lcpLo = List.lcpLen (W lo) Z →
      lcpHi = List.lcpLen (W hi) Z →
      let res := (findWLoopAux lce epRow saRow i_e X fuel lo hi lcpLo lcpHi).ret
      res.1 < m ∧
      res.2 = List.lcpLen (W res.1) Z ∧
      (∀ j < m, List.lcpLen (W j) Z ≤ res.2) ∧
      (findWLoopAux lce epRow saRow i_e X fuel lo hi lcpLo lcpHi).time +
        2 * min (max lcpLo lcpHi) X.size ≤ 52 * fuel + 2 * X.size := by
  dsimp only
  set Z := X.toList ++ T.toList.drop i_e
  have hterm : ∀ lo hi lcpLo lcpHi, lo + 1 = hi → hi < m →
      W lo < Z → Z ≤ W hi →
      lcpLo = List.lcpLen (W lo) Z → lcpHi = List.lcpLen (W hi) Z →
      let res := if lcpHi ≤ lcpLo then (lo, lcpLo) else (hi, lcpHi)
      res.1 < m ∧ res.2 = List.lcpLen (W res.1) Z ∧ ∀ j < m, List.lcpLen (W j) Z ≤ res.2 := by
    intro lo hi lcpLo lcpHi h1 hhi hloZ hZhi hl1 hl2
    have hall : ∀ j < m, List.lcpLen (W j) Z ≤ max lcpLo lcpHi := by
      intro j hj
      by_cases hjlo : j ≤ lo
      · have hW : W j ≤ W lo := by
          rcases eq_or_lt_of_le hjlo with rfl | hlt
          · exact le_rfl
          · exact (hsort j lo hlt (by omega)).le
        have := List.lcpLen_le_lcpLen_of_le_of_le_right hW hloZ.le
        omega
      · have hW : W hi ≤ W j := by
          have : hi ≤ j := by omega
          rcases eq_or_lt_of_le this with rfl | hlt
          · exact le_rfl
          · exact (hsort hi j hlt hj).le
        have := List.lcpLen_le_lcpLen_of_le_of_le_left hZhi hW
        rw [List.lcpLen_comm Z (W j), List.lcpLen_comm Z (W hi)] at this
        omega
    by_cases hle : lcpHi ≤ lcpLo
    · simp only [hle, ↓reduceIte]
      exact ⟨by omega, hl1, fun j hj => by have := hall j hj; omega⟩
    · simp only [hle, ↓reduceIte]
      exact ⟨hhi, hl2, fun j hj => by have := hall j hj; omega⟩
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi lcpLo lcpHi hlt hhi hpow hloZ hZhi hl1 hl2
    simp only [Nat.pow_zero] at hpow
    have h1 : lo + 1 = hi := by omega
    unfold findWLoopAux
    have ht := hterm lo hi lcpLo lcpHi h1 hhi hloZ hZhi hl1 hl2
    by_cases hle : lcpHi ≤ lcpLo
    · simp only [hle, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure] at ht ⊢
      exact ⟨ht.1, ht.2.1, ht.2.2, by omega⟩
    · simp only [hle, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure] at ht ⊢
      exact ⟨ht.1, ht.2.1, ht.2.2, by omega⟩
  | succ fuel ih =>
    intro lo hi lcpLo lcpHi hlt hhi hpow hloZ hZhi hl1 hl2
    unfold findWLoopAux
    by_cases hdone : lo + 1 ≥ hi
    · simp only [hdone, ↓reduceIte]
      have ht := hterm lo hi lcpLo lcpHi (by omega) hhi hloZ hZhi hl1 hl2
      by_cases hle : lcpHi ≤ lcpLo
      · simp only [hle, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure] at ht ⊢
        exact ⟨ht.1, ht.2.1, ht.2.2, by omega⟩
      · simp only [hle, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure] at ht ⊢
        exact ⟨ht.1, ht.2.1, ht.2.2, by omega⟩
    · simp only [hdone, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
        arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
      set mid := (lo + hi) / 2
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      have hpow_l : mid - lo ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hpow_r : hi - mid ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hmid_ep := hep mid (by omega)
      by_cases hcmp : lcpHi ≤ lcpLo
      · simp only [hcmp, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
        have hlo_ep := hep lo (by omega)
        have hdel := hlce.2.2.2.2.1 (epRow.getD (saRow.getD lo 0) 0)
          (epRow.getD (saRow.getD mid 0) 0)
        set delta := (leftLCET lce (epRow.getD (saRow.getD lo 0) 0)
          (epRow.getD (saRow.getD mid 0) 0)).ret
        have hdel_eq : delta = List.lcpLen (W lo) (W mid) := by
          rw [hdel.1, leftLCE_eq, hlo_ep.2, hmid_ep.2]
        by_cases h1 : lcpLo < delta
        · simp only [h1, ↓reduceIte]
          have hmidZ : W mid < Z := lex_lt_of_gt_lcp_left hloZ (by omega)
          have hlmid : lcpLo = List.lcpLen (W mid) Z := by
            have h := lcpLen_eq_of_lt_left (a := Z) (b := W lo) (c := W mid)
              (by rw [List.lcpLen_comm Z (W lo)]; omega)
            rw [List.lcpLen_comm Z (W mid), List.lcpLen_comm Z (W lo)] at h; omega
          have hsub := ih mid hi lcpLo lcpHi hmid_hi hhi hpow_r hmidZ hZhi hlmid hl2
          exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by have := hdel.2; omega⟩
        · simp only [h1, ↓reduceIte]
          by_cases h2 : delta < lcpLo
          · simp only [h2, ↓reduceIte]
            have hZmid : Z ≤ W mid :=
              lex_le_of_lt_lcp_left (hsort lo mid hmid_lo (by omega)) (by omega)
            have hlmid : delta = List.lcpLen (W mid) Z := by
              have h := lcpLen_eq_of_lt_left (a := W mid) (b := W lo) (c := Z)
                (by rw [List.lcpLen_comm (W mid) (W lo)]; omega)
              rw [List.lcpLen_comm (W mid) (W lo)] at h; omega
            have hsub := ih lo mid lcpLo delta hmid_lo (by omega) hpow_l hloZ hZmid hl1 hlmid
            exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by have := hdel.2; omega⟩
          · simp only [h2, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
            have hge : lcpLo ≤ List.lcpLen (W mid) Z := by
              have := lcpLen_ultrametric_le (W mid) (W lo) Z
              rw [List.lcpLen_comm (W mid) (W lo)] at this; omega
            have hlcp := lcpRevWithZT_spec hlce (i_e := i_e) (h0 := lcpLo) X hmid_ep.1
              (by rw [hmid_ep.2]; exact hge)
            dsimp only at hlcp
            set lcpMid := (lcpRevWithZT lce (epRow.getD (saRow.getD mid 0) 0) i_e X lcpLo).ret
            have hlmid : lcpMid = List.lcpLen (W mid) Z := by rw [hlcp.1, hmid_ep.2]
            have hlt := lexLtRevWithZT_spec hlce X hmid_ep.1 hie
            dsimp only at hlt
            rw [← hlcp.1] at hlt
            by_cases hdir : (lexLtRevWithZT lce (epRow.getD (saRow.getD mid 0) 0) i_e X
                lcpMid).ret = true
            · simp only [hdir, ↓reduceIte]
              have hmidZ : W mid < Z := by rw [← hmid_ep.2]; exact hlt.1.mp hdir
              have hsub := ih mid hi lcpMid lcpHi hmid_hi hhi hpow_r hmidZ hZhi hlmid hl2
              exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by
                have := hdel.2; have := hlcp.2; have := hlt.2; omega⟩
            · have hf : (lexLtRevWithZT lce (epRow.getD (saRow.getD mid 0) 0) i_e X
                  lcpMid).ret = false := Bool.eq_false_iff.mpr hdir
              simp only [hf, Bool.false_eq_true, ↓reduceIte]
              have hZmid : Z ≤ W mid := by
                have : ¬ W mid < Z := fun h => hdir (hlt.1.mpr (by rw [hmid_ep.2]; exact h))
                exact not_lt.mp this
              have hsub := ih lo mid lcpLo lcpMid hmid_lo (by omega) hpow_l hloZ hZmid hl1 hlmid
              exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by
                have := hdel.2; have := hlcp.2; have := hlt.2; omega⟩
      · simp only [hcmp, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
        have hhi_ep := hep hi hhi
        have hdel := hlce.2.2.2.2.1 (epRow.getD (saRow.getD mid 0) 0)
          (epRow.getD (saRow.getD hi 0) 0)
        set delta := (leftLCET lce (epRow.getD (saRow.getD mid 0) 0)
          (epRow.getD (saRow.getD hi 0) 0)).ret
        have hdel_eq : delta = List.lcpLen (W mid) (W hi) := by
          rw [hdel.1, leftLCE_eq, hmid_ep.2, hhi_ep.2]
        by_cases h1 : lcpHi < delta
        · simp only [h1, ↓reduceIte]
          have hZmid : Z ≤ W mid := lex_le_of_gt_lcp_right hZhi (by omega)
          have hlmid : lcpHi = List.lcpLen (W mid) Z := by
            have h := lcpLen_eq_of_lt_left (a := Z) (b := W hi) (c := W mid)
              (by rw [List.lcpLen_comm Z (W hi), List.lcpLen_comm (W hi) (W mid)]; omega)
            rw [List.lcpLen_comm Z (W mid), List.lcpLen_comm Z (W hi)] at h; omega
          have hsub := ih lo mid lcpLo lcpHi hmid_lo (by omega) hpow_l hloZ hZmid hl1 hlmid
          exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by have := hdel.2; omega⟩
        · simp only [h1, ↓reduceIte]
          by_cases h2 : delta < lcpHi
          · simp only [h2, ↓reduceIte]
            have hmidZ : W mid < Z := lex_lt_of_lt_lcp_right (hsort mid hi hmid_hi hhi) (by omega)
            have hlmid : delta = List.lcpLen (W mid) Z := by
              rw [hdel_eq]; exact (lcpLen_eq_of_lt_left (by omega)).symm
            have hsub := ih mid hi delta lcpHi hmid_hi hhi hpow_r hmidZ hZhi hlmid hl2
            exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by have := hdel.2; omega⟩
          · simp only [h2, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
            have hge : lcpHi ≤ List.lcpLen (W mid) Z := by
              have := lcpLen_ultrametric_le (W mid) (W hi) Z; omega
            have hlcp := lcpRevWithZT_spec hlce (i_e := i_e) (h0 := lcpHi) X hmid_ep.1
              (by rw [hmid_ep.2]; exact hge)
            dsimp only at hlcp
            set lcpMid := (lcpRevWithZT lce (epRow.getD (saRow.getD mid 0) 0) i_e X lcpHi).ret
            have hlmid : lcpMid = List.lcpLen (W mid) Z := by rw [hlcp.1, hmid_ep.2]
            have hlt := lexLtRevWithZT_spec hlce X hmid_ep.1 hie
            dsimp only at hlt
            rw [← hlcp.1] at hlt
            by_cases hdir : (lexLtRevWithZT lce (epRow.getD (saRow.getD mid 0) 0) i_e X
                lcpMid).ret = true
            · simp only [hdir, ↓reduceIte]
              have hmidZ : W mid < Z := by rw [← hmid_ep.2]; exact hlt.1.mp hdir
              have hsub := ih mid hi lcpMid lcpHi hmid_hi hhi hpow_r hmidZ hZhi hlmid hl2
              exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by
                have := hdel.2; have := hlcp.2; have := hlt.2; omega⟩
            · have hf : (lexLtRevWithZT lce (epRow.getD (saRow.getD mid 0) 0) i_e X
                  lcpMid).ret = false := Bool.eq_false_iff.mpr hdir
              simp only [hf, Bool.false_eq_true, ↓reduceIte]
              have hZmid : Z ≤ W mid := by
                have : ¬ W mid < Z := fun h => hdir (hlt.1.mpr (by rw [hmid_ep.2]; exact h))
                exact not_lt.mp this
              have hsub := ih lo mid lcpLo lcpMid hmid_lo (by omega) hpow_l hloZ hZmid hl1 hlmid
              exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by
                have := hdel.2; have := hlcp.2; have := hlt.2; omega⟩

/-- **Lemma 6** (`lem:find_W`, `main.tex:669-705`):
for any `i_b, i_e ≤ |T|` with `0 < (palGroups T i_b).length` and any replacement block `X`,
`findWT lce sp i_b i_e X` returns `(jStar, lcpStar)` where `jStar` is an index into `A_{i_b}`
maximizing `lcp(W_r, X ++ T.drop i_e)` over all `r < m`, in
`≤ 6 * |X| + 52 * Nat.log 2 (2 * Nat.log 2 |T| + 3) + 115` time (`O(|X| + log log |T|)`). -/
theorem findWT_spec {T : Array ℕ} {lce : LCEIndex} {sp : SparseSAIndex}
    (hlce : LCEValid T lce) (hsp : SparseSAValid T sp)
    (i_b i_e : ℕ) (X : Array ℕ) (hib : i_b ≤ T.size) (hie : i_e ≤ T.size)
    (hm_pos : 0 < (palGroups T.toList i_b).length) :
    let Y := T.toList.take i_b
    let Z := X.toList ++ T.toList.drop i_e
    let g := palGroups T.toList i_b
    let A := sp.saSparse.getD i_b #[]
    let res := (findWT lce sp i_b i_e X).ret
    res.1 < g.length ∧
    A.getD res.1 0 < g.length ∧
    res.2 = List.lcpLen (groupW Y g (A.getD res.1 0)) Z ∧
    (∀ r < g.length, List.lcpLen (groupW Y g r) Z ≤ res.2) ∧
    (findWT lce sp i_b i_e X).time ≤
      6 * X.size + 52 * Nat.log 2 (2 * Nat.log 2 T.size + 3) + 115 := by
  dsimp only
  set Y := T.toList.take i_b
  set Z := X.toList ++ T.toList.drop i_e
  set g := palGroups T.toList i_b
  set m := g.length
  set epRow := sp.endPos.getD i_b #[]
  set A := sp.saSparse.getD i_b #[]
  have hsp_i := hsp.2.2.2.2 i_b hib
  dsimp only at hsp_i
  have hm_eq : A.size = m := hsp_i.2.1
  have hA_lt : ∀ j < m, A.getD j 0 < m := by
    intro j hj
    have hmem : A.getD j 0 ∈ A.toList := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        ← Array.getElem_toList]
      exact List.getElem_mem (by rw [Array.length_toList]; omega)
    rw [hsp_i.2.2.2.2.1.mem_iff, List.mem_range] at hmem; exact hmem
  have hW_mem : ∀ r < m, ∃ j < m, A.getD j 0 = r := by
    intro r hr
    have hmem : r ∈ A.toList := hsp_i.2.2.2.2.1.mem_iff.mpr (List.mem_range.mpr hr)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    refine ⟨j, by rw [Array.length_toList, hm_eq] at hj; exact hj, ?_⟩
    rw [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by rw [Array.length_toList] at hj; exact hj), Option.getD_some]
    rfl
  set W : ℕ → List ℕ := fun j => groupW Y g (A.getD j 0)
  have hep_W : ∀ j < m, epRow.getD (A.getD j 0) 0 ≤ T.size ∧
      (T.toList.take (epRow.getD (A.getD j 0) 0)).reverse = W j := by
    intro j hj
    have h := hsp_i.2.2.2.1 (A.getD j 0) (hA_lt j hj)
    dsimp only [epRow]
    exact ⟨by omega, h.2.2⟩
  have hlog_le : Nat.log 2 m ≤ Nat.log 2 (2 * Nat.log 2 T.size + 3) := by
    apply Nat.log_mono_right
    have h1 := palGroups_length_le_log T.toList i_b
    have h2 : Nat.log 2 i_b ≤ Nat.log 2 T.size := Nat.log_mono_right hib
    dsimp only [m, g]; omega
  have hmax_of_W : ∀ jStar < m, ∀ v,
      (∀ j < m, List.lcpLen (W j) Z ≤ v) → ∀ r < m, List.lcpLen (groupW Y g r) Z ≤ v := by
    intro jStar _ v hall r hr
    obtain ⟨j, hj, rfl⟩ := hW_mem r hr
    exact hall j hj
  unfold findWT
  simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
    show (default : Array ℕ) = #[] from rfl]
  have hepRow_eq : sp.endPos.getD i_b #[] = epRow := rfl
  have hA_eq : sp.saSparse.getD i_b #[] = A := rfl
  rw [hepRow_eq, hA_eq]
  have hm0 : A.size ≠ 0 := by omega
  simp only [hm0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
    arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
  have hlcp0 := lcpRevWithZT_spec hlce (i_e := i_e) (h0 := 0) X (hep_W 0 hm_pos).1 (Nat.zero_le _)
  dsimp only at hlcp0
  set lcp0 := (lcpRevWithZT lce (epRow.getD (A.getD 0 0) 0) i_e X 0).ret
  have hl0_eq : lcp0 = List.lcpLen (W 0) Z := by rw [hlcp0.1, (hep_W 0 hm_pos).2]
  have hlt0 := lexLtRevWithZT_spec hlce X (hep_W 0 hm_pos).1 hie
  dsimp only at hlt0
  rw [← hlcp0.1] at hlt0
  by_cases hcase0 : (!(lexLtRevWithZT lce (epRow.getD (A.getD 0 0) 0) i_e X lcp0).ret ||
      decide (A.size = 1)) = true
  · simp only [hcase0, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨hm_pos, hA_lt 0 hm_pos, hl0_eq, hmax_of_W 0 hm_pos lcp0 (fun j hj => ?_),
      by have := hlcp0.2; have := hlt0.2; omega⟩
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcase0
    rcases hcase0 with hnot | hm1
    · have hZW0 : Z ≤ W 0 := not_lt.mp (fun h => by
        have := hlt0.1.mpr (by rw [(hep_W 0 hm_pos).2]; exact h); rw [hnot] at this; cases this)
      have h0j : W 0 ≤ W j := by
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hpos
        · exact le_rfl
        · exact (hsp_i.2.2.2.2.2.1 0 j hpos hj).le
      have := List.lcpLen_le_lcpLen_of_le_of_le_left hZW0 h0j
      rw [List.lcpLen_comm Z (W j), List.lcpLen_comm Z (W 0)] at this; omega
    · have hj0 : j = 0 := by omega
      subst hj0; omega
  · have hlt0_t : (lexLtRevWithZT lce (epRow.getD (A.getD 0 0) 0) i_e X lcp0).ret = true := by
      cases h : (lexLtRevWithZT lce (epRow.getD (A.getD 0 0) 0) i_e X lcp0).ret
      · simp only [h, Bool.not_false, Bool.true_or, not_true_eq_false] at hcase0
      · rfl
    have hm2 : 2 ≤ m := by
      have : A.size ≠ 1 := by
        intro h1; simp only [h1, decide_true, Bool.or_true, not_true_eq_false] at hcase0
      omega
    have hW0Z : W 0 < Z := by rw [← (hep_W 0 hm_pos).2]; exact hlt0.1.mp hlt0_t
    have hf0 : (!(lexLtRevWithZT lce (epRow.getD (A.getD 0 0) 0) i_e X lcp0).ret ||
        decide (A.size = 1)) = false := Bool.eq_false_iff.mpr hcase0
    simp only [hf0, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
      arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
    rw [hm_eq]
    have hlcpL := lcpRevWithZT_spec hlce (i_e := i_e) (h0 := 0) X
      (hep_W (m - 1) (by omega)).1 (Nat.zero_le _)
    dsimp only at hlcpL
    set lcpLast := (lcpRevWithZT lce (epRow.getD (A.getD (m - 1) 0) 0) i_e X 0).ret
    have hlL_eq : lcpLast = List.lcpLen (W (m - 1)) Z := by
      rw [hlcpL.1, (hep_W (m - 1) (by omega)).2]
    have hltL := lexLtRevWithZT_spec hlce X (hep_W (m - 1) (by omega)).1 hie
    dsimp only at hltL
    rw [← hlcpL.1] at hltL
    by_cases hcaseL : (lexLtRevWithZT lce (epRow.getD (A.getD (m - 1) 0) 0) i_e X
        lcpLast).ret = true
    · simp only [hcaseL, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      have hWLZ : W (m - 1) < Z := by
        rw [← (hep_W (m - 1) (by omega)).2]
        exact hltL.1.mp hcaseL
      refine ⟨by omega, hA_lt (m - 1) (by omega), hlL_eq,
        hmax_of_W (m - 1) (by omega) lcpLast (fun j hj => ?_),
        by have := hlcp0.2; have := hlt0.2; have := hlcpL.2; have := hltL.2; omega⟩
      have hjL : W j ≤ W (m - 1) := by
        by_cases heq : j = m - 1
        · subst heq; exact le_rfl
        · exact (hsp_i.2.2.2.2.2.1 j (m - 1) (by omega)
            (by dsimp only [m, g] at hm2 ⊢; omega)).le
      have := List.lcpLen_le_lcpLen_of_le_of_le_right hjL hWLZ.le
      omega
    · have hfL : (lexLtRevWithZT lce (epRow.getD (A.getD (m - 1) 0) 0) i_e X
          lcpLast).ret = false := Bool.eq_false_iff.mpr hcaseL
      simp only [hfL, Bool.false_eq_true, ↓reduceIte]
      have hZWL : Z ≤ W (m - 1) := by
        apply not_lt.mp; intro h
        exact hcaseL (hltL.1.mpr (by rw [(hep_W (m - 1) (by omega)).2]; exact h))
      have hpow : m - 1 - 0 ≤ 2 ^ (Nat.log 2 m + 1) := by
        have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m; omega
      have hloop := findWLoopAux_spec hlce epRow A i_e X hie W m hep_W
        hsp_i.2.2.2.2.2.1 (Nat.log 2 m + 1) 0 (m - 1) lcp0 lcpLast (by omega) (by omega)
        hpow hW0Z hZWL hl0_eq hlL_eq
      dsimp only at hloop
      refine ⟨hloop.1, hA_lt _ hloop.1, hloop.2.1, hmax_of_W _ hloop.1 _ hloop.2.2.1, ?_⟩
      have ht0 := hlcp0.2; have ht1 := hlt0.2; have ht2 := hlcpL.2; have ht3 := hltL.2
      have ht4 := hloop.2.2.2
      omega

end

end Papers.arxiv_1901_10722

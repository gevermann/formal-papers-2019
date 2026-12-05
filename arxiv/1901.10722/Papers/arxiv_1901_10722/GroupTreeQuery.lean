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
public import Papers.arxiv_1901_10722.LevelAncestor
public import Papers.arxiv_1901_10722.SparseSuffixSearch
import CslibFrontier.Foundations.Data.List.CommonPrefix
import Papers.arxiv_1901_10722.BitTables
import Papers.arxiv_1901_10722.BitmaskTable
import Papers.arxiv_1901_10722.GroupTreeBuild
import Papers.arxiv_1901_10722.PalGroups
import Papers.arxiv_1901_10722.GroupReduction
import Papers.arxiv_1901_10722.BatchedExtTime

/-!
# Forest of $\mathcal{R}_i$-Trees and $O(\log \log n)$ $G_k$ Queries (Lemma 7)

This module formalizes **Lemma 7** (`lem:find_G_k`, `main.tex:708-789`):
- `buildGroupTreeT` assembles the disjoint forest of all $\mathcal{R}_i$-trees (`0 ≤ i ≤ |T|`,
  total size `N = ∑ 2 * m_i ≤ 4 * |T|`) using `buildLocalRTreeT` (`GroupTreeBuild.lean`), computes
  exact depths in one forward scan, and builds the $O(N)$ Bender–Farach-Colton level-ancestor
  index (`LevelAncestor.lean`), achieving `≤ 780 * (|T| + 1)` time and `≤ 200 * (|T| + 1)` space.
- `findGkT` performs binary search on the root-to-leaf path of `jStar` via `laQuery`, locating the
  exact maximum Type-2 group index `k = maxType2Idx (T.take i_b) Z (palGroups T i_b)` in
  `≤ 23 * Nat.log 2 (2 * Nat.log 2 |T| + 3) + 49` time (`O(log log n)`).
-/

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean

public section

/-- Global forest of $\mathcal{R}_i$-trees augmented with linear-space level-ancestor queries
(`main.tex:741-789`). -/
structure GroupTreeIndex where
  /-- Length `n = |T|`. -/
  len : ℕ
  /-- Base node ID in the forest for each text position `0 ≤ i ≤ n`. -/
  treeBase : Array ℕ
  /-- Number of groups `m_i = |palGroups T i|` for each `0 ≤ i ≤ n`. -/
  treeM : Array ℕ
  /-- Group index `r` stored at each internal node `base + r` (`0` at leaves). -/
  nodeGroup : Array ℕ
  /-- Common difference `d_r` stored at each internal node `base + r` (`0` at leaves). -/
  nodeDiff : Array ℕ
  /-- Exact depth of each node (`0` at each tree root `base`). -/
  nodeDepth : Array ℕ
  /-- $O(N)$-space, $O(1)$-query level-ancestor structure on the global forest. -/
  la : LevelAncestorIndex

/-- Machine-word space of `GroupTreeIndex`. -/
@[expose] def GroupTreeIndex.wordSpace (gti : GroupTreeIndex) : ℕ :=
  gti.treeBase.size + gti.treeM.size + gti.nodeGroup.size + gti.nodeDiff.size +
    gti.nodeDepth.size + gti.la.wordSpace

/-- Semantic validity of `GroupTreeIndex` with respect to text `T` and `SparseSAIndex` `sp`. -/
@[expose] def GroupTreeValid (T : Array ℕ) (sp : SparseSAIndex) (gti : GroupTreeIndex) : Prop :=
  gti.len = T.size ∧
  gti.treeBase.size = T.size + 1 ∧
  gti.treeM.size = T.size + 1 ∧
  ∃ par : Array ℕ,
    gti.nodeGroup.size = par.size ∧
    gti.nodeDiff.size = par.size ∧
    gti.nodeDepth.size = par.size ∧
    IsTopoForest par ∧
    (∀ v < par.size, ∀ k,
      (laQuery gti.la v k).ret = kthAnc par k v ∧ (laQuery gti.la v k).time ≤ 22) ∧
    ∀ i ≤ T.size,
      let g := palGroups T.toList i
      let m := g.length
      let base := gti.treeBase.getD i 0
      gti.treeM.getD i 0 = m ∧
      (1 ≤ m →
        base + 2 * m ≤ par.size ∧
        (∀ r < m, gti.nodeGroup.getD (base + r) 0 = r ∧
          gti.nodeDiff.getD (base + r) 0 = (g.getD r ⟨0, 0, 0⟩).diff) ∧
        ∀ j < m,
          let leaf := base + m + j
          let dep := gti.nodeDepth.getD leaf 0
          1 ≤ dep ∧ dep ≤ m ∧
          kthAnc par dep leaf = base ∧
          (∀ s, 1 ≤ s → s ≤ dep →
            base ≤ kthAnc par s leaf ∧ kthAnc par s leaf < base + m) ∧
          (∀ s1 s2, 1 ≤ s1 → s1 < s2 → s2 ≤ dep →
            kthAnc par s2 leaf < kthAnc par s1 leaf) ∧
          (∀ x < m,
            (∀ t, min ((sp.saSparse.getD i #[]).toList.idxOf x) j < t →
              t ≤ max ((sp.saSparse.getD i #[]).toList.idxOf x) j →
              (g.getD x ⟨0, 0, 0⟩).diff ≤ (sp.lcpSparse.getD i #[]).getD t 0) ↔
            ∃ s, 1 ≤ s ∧ s ≤ dep ∧ kthAnc par s leaf = base + x))

private def getDiffOrZeroT (m u : ℕ) (diffs : Array ℕ) : TimeM ℕ ℕ :=
  if u < m then arrGetT diffs u else pure 0

private def appendLocalNodesAux (base m : ℕ) (locParent diffs : Array ℕ) :
    ℕ → ℕ → Array ℕ → Array ℕ → Array ℕ → TimeM ℕ (Array ℕ × Array ℕ × Array ℕ)
  | _, 0, par, ng, nd => pure (par, ng, nd)
  | u, fuel + 1, par, ng, nd => do
    let lp ← arrGetT locParent u
    let par' ← arrPushT par (base + lp)
    let ng' ← arrPushT ng (if u < m then u else 0)
    let d ← getDiffOrZeroT m u diffs
    let nd' ← arrPushT nd d
    appendLocalNodesAux base m locParent diffs (u + 1) fuel par' ng' nd'

private def processOnePosT (msb : Array ℕ) (B : ℕ) (gsRow : Array PalGroup)
    (saRow lcpRow par ng nd : Array ℕ) : TimeM ℕ (Array ℕ × Array ℕ × Array ℕ) := do
  let m := gsRow.size
  if m = 0 then
    pure (par, ng, nd)
  else do
    let base := par.size
    let (locParent, diffs) ← buildLocalRTreeT msb B gsRow saRow lcpRow
    appendLocalNodesAux base m locParent diffs 0 (2 * m) par ng nd

private def assembleForestAux (msb : Array ℕ) (B : ℕ)
    (gs : Array (Array PalGroup)) (sp : SparseSAIndex) :
    ℕ → ℕ → Array ℕ → Array ℕ → Array ℕ → Array ℕ → Array ℕ →
      TimeM ℕ (Array ℕ × Array ℕ × Array ℕ × Array ℕ × Array ℕ)
  | _, 0, tBase, tM, par, ng, nd => pure (tBase, tM, par, ng, nd)
  | i, fuel + 1, tBase, tM, par, ng, nd => do
    let gsRow ← arrGetT gs i
    let saRow ← arrGetT sp.saSparse i
    let lcpRow ← arrGetT sp.lcpSparse i
    let base := par.size
    let m := gsRow.size
    let tBase' ← arrPushT tBase base
    let tM' ← arrPushT tM m
    let (par', ng', nd') ← processOnePosT msb B gsRow saRow lcpRow par ng nd
    assembleForestAux msb B gs sp (i + 1) fuel tBase' tM' par' ng' nd'

private def depthStepT (parent depth : Array ℕ) (v : ℕ) : TimeM ℕ ℕ := do
  let p ← arrGetT parent v
  if p = v then
    pure 0
  else do
    let dp ← arrGetT depth p
    pure (dp + 1)

private def computeDepthAux (parent : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, depth => pure depth
  | v, fuel + 1, depth => do
    let dv ← depthStepT parent depth v
    let depth' ← arrPushT depth dv
    computeDepthAux parent (v + 1) fuel depth'

/-- Build `GroupTreeIndex` for all positions `0 ≤ i ≤ |T|` in $O(|T|)$ total time and space
(`main.tex:741-789`). -/
def buildGroupTreeT (gs : Array (Array PalGroup)) (sp : SparseSAIndex) :
    TimeM ℕ GroupTreeIndex := do
  let n := sp.len
  let B := rmqBlockSize n
  let msb ← buildMsbTable (2 ^ B - 1)
  let (tBase, tM, par, ng, nd) ← assembleForestAux msb B gs sp 0 (n + 1) #[] #[] #[] #[] #[]
  let depth ← computeDepthAux par 0 par.size #[]
  let la ← buildLevelAncestor par
  pure ⟨n, tBase, tM, ng, nd, depth, la⟩

private def findGkLoopAux (gti : GroupTreeIndex) (leaf lcpStar : ℕ) :
    ℕ → ℕ → ℕ → TimeM ℕ ℕ
  | 0, lo, _ => do
    let u ← laQuery gti.la leaf lo
    arrGetT gti.nodeGroup u
  | fuel + 1, lo, hi => do
    if lo = hi then
      let u ← laQuery gti.la leaf lo
      arrGetT gti.nodeGroup u
    else do
      let mid := (lo + hi) / 2
      let u ← laQuery gti.la leaf mid
      let du ← arrGetT gti.nodeDiff u
      if du ≤ lcpStar then
        findGkLoopAux gti leaf lcpStar fuel lo mid
      else
        findGkLoopAux gti leaf lcpStar fuel (mid + 1) hi

/-- **Lemma 7** (`lem:find_G_k`, `main.tex:708-789`): given `jStar` and `lcpStar` from `findWT`,
locate the maximum Type-2 group index `k = maxType2Idx` in `O(log log n)` time. -/
def findGkT (gti : GroupTreeIndex) (i_b jStar lcpStar : ℕ) : TimeM ℕ ℕ := do
  let base ← arrGetT gti.treeBase i_b
  let m ← arrGetT gti.treeM i_b
  let leaf := base + m + jStar
  let dep ← arrGetT gti.nodeDepth leaf
  findGkLoopAux gti leaf lcpStar (Nat.log 2 dep + 1) 1 dep

/-! ## Assembly & depth specifications -/

private theorem getDiffOrZeroT_spec (m u : ℕ) (diffs : Array ℕ) :
    (getDiffOrZeroT m u diffs).ret = (if u < m then diffs.getD u 0 else 0) ∧
    (getDiffOrZeroT m u diffs).time ≤ 1 := by
  unfold getDiffOrZeroT
  by_cases h : u < m
  · simp only [h, ↓reduceIte, arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
    exact ⟨trivial, le_rfl⟩
  · simp only [h, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨trivial, Nat.zero_le _⟩

private theorem appendLocalNodesAux_spec (base m : ℕ) (locParent diffs : Array ℕ) :
    ∀ fuel u (par ng nd : Array ℕ),
      u + fuel = 2 * m → par.size = base + u → ng.size = base + u → nd.size = base + u →
      let res := (appendLocalNodesAux base m locParent diffs u fuel par ng nd).ret
      res.1.size = base + 2 * m ∧ res.2.1.size = base + 2 * m ∧ res.2.2.size = base + 2 * m ∧
      (appendLocalNodesAux base m locParent diffs u fuel par ng nd).time ≤ 5 * fuel ∧
      (∀ v < base + u, res.1.getD v 0 = par.getD v 0 ∧
        res.2.1.getD v 0 = ng.getD v 0 ∧ res.2.2.getD v 0 = nd.getD v 0) ∧
      (∀ t, u ≤ t → t < 2 * m →
        res.1.getD (base + t) 0 = base + locParent.getD t 0 ∧
        res.2.1.getD (base + t) 0 = (if t < m then t else 0) ∧
        res.2.2.getD (base + t) 0 = (if t < m then diffs.getD t 0 else 0)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u par ng nd huf hp hng hnd
    have hu : u = 2 * m := by omega
    subst hu
    simp only [appendLocalNodesAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hp, hng, hnd, Nat.zero_le _, fun _ _ => ⟨trivial, trivial, trivial⟩,
      fun _ h1 h2 => by omega⟩
  | succ fuel ih =>
    intro u par ng nd huf hp hng hnd
    have hd := getDiffOrZeroT_spec m u diffs
    simp only [appendLocalNodesAux, TimeM.ret_bind, TimeM.time_bind,
      arrGetT_ret, arrGetT_time, arrPushT_ret, arrPushT_time,
      show (default : ℕ) = 0 from rfl]
    rw [hd.1]
    set par1 := par.push (base + locParent.getD u 0)
    set ng1 := ng.push (if u < m then u else 0)
    set nd1 := nd.push (if u < m then diffs.getD u 0 else 0)
    have hsub := ih (u + 1) par1 ng1 nd1 (by omega)
      (by rw [Array.size_push, hp]; omega) (by rw [Array.size_push, hng]; omega)
      (by rw [Array.size_push, hnd]; omega)
    dsimp only at hsub
    have hget_lt : ∀ (a : Array ℕ) (x v : ℕ), v < a.size → (a.push x).getD v 0 = a.getD v 0 := by
      intro a x v hv
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by rw [Array.size_push]; omega),
        Array.getElem?_eq_getElem hv, Option.getD_some, Option.getD_some, Array.getElem_push_lt hv]
    have hget_eq : ∀ (a : Array ℕ) (x : ℕ), (a.push x).getD a.size 0 = x := by
      intro a x
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_push]; omega),
        Option.getD_some, Array.getElem_push_eq]
    refine ⟨hsub.1, hsub.2.1, hsub.2.2.1, by have := hd.2; have := hsub.2.2.2.1; omega, ?_, ?_⟩
    · intro v hv
      have h1 := hsub.2.2.2.2.1 v (by omega)
      rw [h1.1, h1.2.1, h1.2.2]
      exact ⟨hget_lt _ _ v (by omega), hget_lt _ _ v (by omega), hget_lt _ _ v (by omega)⟩
    · intro t ht1 ht2
      by_cases htu : t = u
      · subst htu
        have h1 := hsub.2.2.2.2.1 (base + t) (by omega)
        rw [h1.1, h1.2.1, h1.2.2]
        refine ⟨by simpa only [hp] using hget_eq par (base + locParent.getD t 0),
          by simpa only [hng] using hget_eq ng (if t < m then t else 0),
          by simpa only [hnd] using hget_eq nd (if t < m then diffs.getD t 0 else 0)⟩
      · exact hsub.2.2.2.2.2 t (by omega) ht2

private theorem kthAnc_shift {par locParent : Array ℕ} {base m : ℕ}
    (hloc_topo : IsTopoForest locParent) (hloc_sz : locParent.size = 2 * m)
    (hmatch : ∀ u < 2 * m, par.getD (base + u) 0 = base + locParent.getD u 0) :
    ∀ k u, u < 2 * m → kthAnc par k (base + u) = base + kthAnc locParent k u := by
  intro k
  induction k with
  | zero => intro u _; rw [kthAnc_zero, kthAnc_zero]
  | succ k ih =>
    intro u hu
    rw [kthAnc_succ, kthAnc_succ, hmatch u hu]
    exact ih (locParent.getD u 0) (by have := hloc_topo.le (by rw [hloc_sz]; exact hu); omega)

private theorem palGroups_diff_strict_all (T : List ℕ) (i : ℕ) :
    let g := palGroups T i
    (g ≠ [] → (g.getD 0 ⟨0, 0, 0⟩).diff = 0) ∧
    ∀ a b, a < b → b < g.length →
      (g.getD a ⟨0, 0, 0⟩).diff < (g.getD b ⟨0, 0, 0⟩).diff := by
  dsimp only
  set g := palGroups T i
  have hsf := (palGroups_diff_strict_and_fib T i).1
  constructor
  · intro hne
    have h0 := (palGroups_head_and_adj T i hne).1
    have hpos : 0 < g.length := List.length_pos_of_ne_nil hne
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some,
      ← List.head_eq_getElem_zero]
    exact h0
  · have hstep : ∀ d a b, a < b → b < g.length → b - a ≤ d →
        (g.getD a ⟨0, 0, 0⟩).diff < (g.getD b ⟨0, 0, 0⟩).diff := by
      intro d
      induction d with
      | zero => intro a b hab _ hle; omega
      | succ d ih =>
        intro a b hab hb hd
        have hprev : (g.getD (b - 1) ⟨0, 0, 0⟩).diff < (g.getD b ⟨0, 0, 0⟩).diff := by
          have hs := hsf (b - 1) (by dsimp only [g] at hb; omega)
          have h1 : g.getD (b - 1) ⟨0, 0, 0⟩ = g[b - 1]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have h2 : g.getD b ⟨0, 0, 0⟩ = g[b]'hb := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
          have h3 : (palGroups T i)[b - 1 + 1]'(by dsimp only [g] at hb; omega) = g[b]'hb := by
            dsimp only [g]; congr 1; omega
          rw [h1, h2, ← h3]; exact hs
        by_cases h1 : b = a + 1
        · have : b - 1 = a := by omega
          simpa only [this] using hprev
        · exact Nat.lt_trans (ih a (b - 1) (by omega) (by omega) (by omega)) hprev
    intro a b hab hb
    exact hstep (b - a) a b hab hb le_rfl

private theorem processOnePosT_spec {T : Array ℕ} {msb : Array ℕ} {B : ℕ}
    (hB : B = rmqBlockSize T.size)
    (hmsb : ∀ x < 2 ^ B, msb.getD x 0 = Nat.log 2 x)
    {i : ℕ} (hi : i ≤ T.size)
    {gsRow : Array PalGroup} {saRow lcpRow : Array ℕ}
    (hgs_eq : gsRow.toList = palGroups T.toList i)
    (hsa_sz : saRow.size = gsRow.size)
    (hperm : saRow.toList.Perm (List.range gsRow.size))
    {par ng nd : Array ℕ}
    (hsz_ng : ng.size = par.size) (hsz_nd : nd.size = par.size)
    (htopo_in : IsTopoForest par) :
    let m := gsRow.size
    let base := par.size
    let res := (processOnePosT msb B gsRow saRow lcpRow par ng nd).ret
    res.1.size = base + 2 * m ∧ res.2.1.size = base + 2 * m ∧ res.2.2.size = base + 2 * m ∧
    IsTopoForest res.1 ∧
    (processOnePosT msb B gsRow saRow lcpRow par ng nd).time ≤ 60 * m ∧
    (∀ v < base, res.1.getD v 0 = par.getD v 0 ∧
      res.2.1.getD v 0 = ng.getD v 0 ∧ res.2.2.getD v 0 = nd.getD v 0) ∧
    (1 ≤ m →
      res.1.getD base 0 = base ∧
      (∀ u < 2 * m, base ≤ res.1.getD (base + u) 0) ∧
      (∀ u < 2 * m, res.1.getD (base + u) 0 = base + u ∨ res.1.getD (base + u) 0 < base + m) ∧
      (∀ r < m, res.2.1.getD (base + r) 0 = r ∧
        res.2.2.getD (base + r) 0 = ((palGroups T.toList i).getD r ⟨0, 0, 0⟩).diff) ∧
      (∀ j < m, kthAnc res.1 (2 * m) (base + m + j) = base) ∧
      (∀ j < m, ∀ x < m,
        ((∀ t, min (saRow.toList.idxOf x) j < t → t ≤ max (saRow.toList.idxOf x) j →
            ((palGroups T.toList i).getD x ⟨0, 0, 0⟩).diff ≤ lcpRow.getD t 0) ↔
          ∃ s, 1 ≤ s ∧ kthAnc res.1 s (base + m + j) = base + x))) := by
  dsimp only
  set m := gsRow.size
  set base := par.size
  have hB_pos : 1 ≤ B := by rw [hB]; exact rmqBlockSize_pos T.size
  unfold processOnePosT
  by_cases hm0 : gsRow.size = 0
  · simp only [hm0, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, by omega, by omega, htopo_in, Nat.zero_le _,
      fun _ _ => ⟨trivial, trivial, trivial⟩, fun h => by omega⟩
  · simp only [hm0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hgs_getD : ∀ r < m, gsRow.getD r ⟨0, 0, 0⟩ = (palGroups T.toList i).getD r ⟨0, 0, 0⟩ := by
      intro r hr
      rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_eq_getElem hr,
        ← hgs_eq, List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hr),
        Option.getD_some, Option.getD_some]; rfl
    have hds := palGroups_diff_strict_all T.toList i
    dsimp only at hds
    have hne : palGroups T.toList i ≠ [] := by
      rw [← hgs_eq]; exact List.ne_nil_of_length_pos (by rw [Array.length_toList]; exact hm_pos)
    have hd0 : (gsRow.getD 0 ⟨0, 0, 0⟩).diff = 0 := by
      rw [hgs_getD 0 hm_pos]; exact hds.1 hne
    have hstrict : ∀ a b, a < b → b < m →
        (gsRow.getD a ⟨0, 0, 0⟩).diff < (gsRow.getD b ⟨0, 0, 0⟩).diff := by
      intro a b hab hb
      rw [hgs_getD a (by omega), hgs_getD b hb]
      exact hds.2 a b hab (by rw [← hgs_eq, Array.length_toList]; exact hb)
    have hloc := buildLocalRTreeT_spec (lcpRow :=
      lcpRow) hB_pos hmsb hm_pos hsa_sz hperm hd0 hstrict
    dsimp only at hloc
    set locRes := (buildLocalRTreeT msb B gsRow saRow lcpRow).ret
    have happ := appendLocalNodesAux_spec base m locRes.1 locRes.2 (2 * m) 0 par ng nd
      (by omega) rfl hsz_ng hsz_nd
    dsimp only at happ
    have hnb_le : (m + B - 1) / B ≤ 9 := by
      rw [hB]
      apply numBlocks_le_nine
      have h1 := palGroups_length_le_log T.toList i
      have h2 : Nat.log 2 i ≤ Nat.log 2 T.size := Nat.log_mono_right hi
      have h3 : m = (palGroups T.toList i).length := by rw [← hgs_eq, Array.length_toList]
      omega
    have htopo_out : IsTopoForest (appendLocalNodesAux base m locRes.1 locRes.2 0 (2 * m) par ng
        nd).ret.1 := by
      intro v hv
      rw [happ.1] at hv
      by_cases hvb : v < base
      · rw [(happ.2.2.2.2.1 v hvb).1]
        exact htopo_in.le hvb
      · have hshift := (happ.2.2.2.2.2 (v - base) (Nat.zero_le _) (by omega)).1
        rw [show base + (v - base) = v by omega] at hshift
        rw [hshift]
        have := hloc.2.2.1.le (by rw [hloc.1]; omega : v - base < locRes.1.size)
        omega
    have hkshift : ∀ k u, u < 2 * m →
        kthAnc (appendLocalNodesAux base m locRes.1 locRes.2 0 (2 * m) par ng nd).ret.1 k
          (base + u) = base + kthAnc locRes.1 k u :=
      kthAnc_shift hloc.2.2.1 hloc.1 (fun u hu => (happ.2.2.2.2.2 u (Nat.zero_le _) hu).1)
    refine ⟨happ.1, happ.2.1, happ.2.2.1, htopo_out, ?_, happ.2.2.2.2.1, fun _ => ?_⟩
    · have ht1 := hloc.2.2.2.2.2.2.2.2
      have ht2 := happ.2.2.2.1
      have hmul : m * ((m + B - 1) / B + 40) ≤ m * 49 := Nat.mul_le_mul_left m (by omega)
      dsimp only [base, m] at ht1 ht2 hmul ⊢; omega
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h0 := (happ.2.2.2.2.2 0 (Nat.zero_le _) (by omega)).1
        rw [Nat.add_zero, hloc.2.2.2.1, Nat.add_zero] at h0; exact h0
      · intro u hu
        rw [(happ.2.2.2.2.2 u (Nat.zero_le _) hu).1]; omega
      · intro u hu
        rw [(happ.2.2.2.2.2 u (Nat.zero_le _) hu).1]
        rcases hloc.2.2.2.2.1 u hu with heq | hlt
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · intro r hr
        have h1 := happ.2.2.2.2.2 r (Nat.zero_le _) (by omega)
        simp only [hr, ↓reduceIte] at h1
        rw [h1.2.1, h1.2.2, hloc.2.2.2.2.2.1 r hr, hgs_getD r hr]
        exact ⟨rfl, rfl⟩
      · intro j hj
        rw [Nat.add_assoc, hkshift (2 * m) (m + j) (by omega), hloc.2.2.2.2.2.2.1 j hj,
          Nat.add_zero]
      · intro j hj x hx
        have heq := hloc.2.2.2.2.2.2.2.1 j hj x hx
        rw [hloc.2.2.2.2.2.1 x hx, hgs_getD x hx] at heq
        rw [heq]
        constructor
        · rintro ⟨s, hs1, hseq⟩
          refine ⟨s, hs1, ?_⟩
          rw [Nat.add_assoc, hkshift s (m + j) (by omega), hseq]
        · rintro ⟨s, hs1, hseq⟩
          refine ⟨s, hs1, ?_⟩
          rw [Nat.add_assoc, hkshift s (m + j) (by omega)] at hseq
          exact Nat.add_left_cancel hseq

private theorem kthAnc_congr_of_lt {p1 p2 : Array ℕ} {base u : ℕ}
    (htopo1 : IsTopoForest p1) (hu_lt : base + u < p1.size)
    (hagree : ∀ v < p1.size, p2.getD v 0 = p1.getD v 0) :
    ∀ k, kthAnc p2 k (base + u) = kthAnc p1 k (base + u) := by
  intro k
  induction k with
  | zero => rw [kthAnc_zero, kthAnc_zero]
  | succ k ih =>
    rw [kthAnc_succ_right, kthAnc_succ_right, ih,
      hagree _ (kthAnc_lt htopo1 k hu_lt)]

private theorem assembleForestAux_spec {T : Array ℕ} {msb : Array ℕ} {B : ℕ}
    {gs : Array (Array PalGroup)} {sp : SparseSAIndex}
    (hB : B = rmqBlockSize T.size)
    (hmsb : ∀ x < 2 ^ B, msb.getD x 0 = Nat.log 2 x)
    (hgs_sz : gs.size = T.size + 1)
    (hgs_eq : ∀ i ≤ T.size, (gs.getD i #[]).toList = palGroups T.toList i)
    (hsp : SparseSAValid T sp) :
    ∀ fuel i (tBase tM par ng nd : Array ℕ),
      i + fuel = T.size + 1 →
      tBase.size = i → tM.size = i →
      ng.size = par.size → nd.size = par.size →
      IsTopoForest par →
      (∀ t < i,
        let g := palGroups T.toList t
        let m := g.length
        let base := tBase.getD t 0
        tM.getD t 0 = m ∧
        (1 ≤ m →
          base + 2 * m ≤ par.size ∧
          par.getD base 0 = base ∧
          (∀ u < 2 * m, base ≤ par.getD (base + u) 0) ∧
          (∀ u < 2 * m, par.getD (base + u) 0 = base + u ∨ par.getD (base + u) 0 < base + m) ∧
          (∀ r < m, ng.getD (base + r) 0 = r ∧ nd.getD (base + r) 0 = (g.getD r ⟨0, 0, 0⟩).diff) ∧
          (∀ j < m, kthAnc par (2 * m) (base + m + j) = base) ∧
          (∀ j < m, ∀ x < m,
            ((∀ u, min ((sp.saSparse.getD t #[]).toList.idxOf x) j < u →
                u ≤ max ((sp.saSparse.getD t #[]).toList.idxOf x) j →
                (g.getD x ⟨0, 0, 0⟩).diff ≤ (sp.lcpSparse.getD t #[]).getD u 0) ↔
              ∃ s, 1 ≤ s ∧ kthAnc par s (base + m + j) = base + x)))) →
      let res := (assembleForestAux msb B gs sp i fuel tBase tM par ng nd).ret
      let rem := ((gs.toList.drop i).map Array.size).sum
      res.1.size = T.size + 1 ∧ res.2.1.size = T.size + 1 ∧
      res.2.2.1.size = par.size + 2 * rem ∧
      res.2.2.2.1.size = res.2.2.1.size ∧
      res.2.2.2.2.size = res.2.2.1.size ∧
      IsTopoForest res.2.2.1 ∧
      (assembleForestAux msb B gs sp i fuel tBase tM par ng nd).time ≤ 5 * fuel + 60 * rem ∧
      ∀ t ≤ T.size,
        let g := palGroups T.toList t
        let m := g.length
        let base := res.1.getD t 0
        res.2.1.getD t 0 = m ∧
        (1 ≤ m →
          base + 2 * m ≤ res.2.2.1.size ∧
          res.2.2.1.getD base 0 = base ∧
          (∀ u < 2 * m, base ≤ res.2.2.1.getD (base + u) 0) ∧
          (∀ u < 2 * m, res.2.2.1.getD (base + u) 0 = base + u ∨
            res.2.2.1.getD (base + u) 0 < base + m) ∧
          (∀ r < m, res.2.2.2.1.getD (base + r) 0 = r ∧
            res.2.2.2.2.getD (base + r) 0 = (g.getD r ⟨0, 0, 0⟩).diff) ∧
          (∀ j < m, kthAnc res.2.2.1 (2 * m) (base + m + j) = base) ∧
          (∀ j < m, ∀ x < m,
            ((∀ u, min ((sp.saSparse.getD t #[]).toList.idxOf x) j < u →
                u ≤ max ((sp.saSparse.getD t #[]).toList.idxOf x) j →
                (g.getD x ⟨0, 0, 0⟩).diff ≤ (sp.lcpSparse.getD t #[]).getD u 0) ↔
              ∃ s, 1 ≤ s ∧ kthAnc res.2.2.1 s (base + m + j) = base + x))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i tBase tM par ng nd hif htb htm hng hnd htopo hinv
    have hi : i = T.size + 1 := by omega
    subst hi
    have hnil : gs.toList.drop (T.size + 1) = [] :=
      List.drop_eq_nil_of_le (by rw [Array.length_toList, hgs_sz])
    simp only [assembleForestAux, TimeM.ret_pure, TimeM.time_pure, hnil, List.map_nil,
      List.sum_nil]
    exact ⟨htb, htm, by omega, hng, hnd, htopo, Nat.zero_le _, fun t ht => hinv t (by omega)⟩
  | succ fuel ih =>
    intro i tBase tM par ng nd hif htb htm hng hnd htopo hinv
    have hi_le : i ≤ T.size := by omega
    have hi_lt : i < gs.size := by omega
    have hsp_i := hsp.2.2.2.2 i hi_le
    dsimp only at hsp_i
    set gsRow := gs.getD i #[]
    set saRow := sp.saSparse.getD i #[]
    set lcpRow := sp.lcpSparse.getD i #[]
    have hgsRow_sz : gsRow.size = (palGroups T.toList i).length := by
      rw [← hgs_eq i hi_le, Array.length_toList]
    have hp1 := processOnePosT_spec (lcpRow := lcpRow) hB hmsb hi_le (hgs_eq i hi_le)
      (by rw [hsp_i.2.1, hgsRow_sz]) (by rw [hgsRow_sz]; exact hsp_i.2.2.2.2.1) hng hnd htopo
    dsimp only at hp1
    set pRes := (processOnePosT msb B gsRow saRow lcpRow par ng nd).ret
    have hinv' : ∀ t < i + 1,
        let g := palGroups T.toList t
        let m := g.length
        let base := (tBase.push par.size).getD t 0
        (tM.push gsRow.size).getD t 0 = m ∧
        (1 ≤ m →
          base + 2 * m ≤ pRes.1.size ∧
          pRes.1.getD base 0 = base ∧
          (∀ u < 2 * m, base ≤ pRes.1.getD (base + u) 0) ∧
          (∀ u < 2 * m, pRes.1.getD (base + u) 0 = base + u ∨
            pRes.1.getD (base + u) 0 < base + m) ∧
          (∀ r < m, pRes.2.1.getD (base + r) 0 = r ∧
            pRes.2.2.getD (base + r) 0 = (g.getD r ⟨0, 0, 0⟩).diff) ∧
          (∀ j < m, kthAnc pRes.1 (2 * m) (base + m + j) = base) ∧
          (∀ j < m, ∀ x < m,
            ((∀ u, min ((sp.saSparse.getD t #[]).toList.idxOf x) j < u →
                u ≤ max ((sp.saSparse.getD t #[]).toList.idxOf x) j →
                (g.getD x ⟨0, 0, 0⟩).diff ≤ (sp.lcpSparse.getD t #[]).getD u 0) ↔
              ∃ s, 1 ≤ s ∧ kthAnc pRes.1 s (base + m + j) = base + x))) := by
      intro t ht
      by_cases hti : t = i
      · subst hti
        have htb_i : (tBase.push par.size).getD t 0 = par.size := by
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, htb]; omega), Option.getD_some]
          simpa only [htb] using Array.getElem_push_eq (xs := tBase) (x := par.size)
        have htm_i : (tM.push gsRow.size).getD t 0 = gsRow.size := by
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, htm]; omega), Option.getD_some]
          simpa only [htm] using Array.getElem_push_eq (xs := tM) (x := gsRow.size)
        dsimp only
        rw [htb_i, htm_i, hgsRow_sz]
        refine ⟨rfl, fun hm1 => ?_⟩
        have hq := hp1.2.2.2.2.2.2 (by rw [hgsRow_sz]; exact hm1)
        rw [hgsRow_sz] at hq
        exact ⟨by rw [hp1.1, hgsRow_sz], hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
          hq.2.2.2.2.2⟩
      · have hlt : t < i := by omega
        have htb_t : (tBase.push par.size).getD t 0 = tBase.getD t 0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, htb]; omega),
            Array.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some,
            Array.getElem_push_lt (by omega)]
        have htm_t : (tM.push gsRow.size).getD t 0 = tM.getD t 0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, htm]; omega),
            Array.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some,
            Array.getElem_push_lt (by omega)]
        dsimp only
        rw [htb_t, htm_t]
        have ho := hinv t hlt
        dsimp only at ho
        refine ⟨ho.1, fun hm1 => ?_⟩
        have h1 := ho.2 hm1
        have hcongr : ∀ k j, j < (palGroups T.toList t).length →
            kthAnc pRes.1 k (tBase.getD t 0 + (palGroups T.toList t).length + j) =
              kthAnc par k (tBase.getD t 0 + (palGroups T.toList t).length + j) := by
          intro k j hj
          rw [Nat.add_assoc]
          exact kthAnc_congr_of_lt htopo (by omega) (fun v hv => (hp1.2.2.2.2.2.1 v hv).1) k
        refine ⟨by rw [hp1.1]; omega,
          by rw [(hp1.2.2.2.2.2.1 _ (by omega)).1]; exact h1.2.1,
          fun u hu => by rw [(hp1.2.2.2.2.2.1 _ (by omega)).1]; exact h1.2.2.1 u hu,
          fun u hu => by rw [(hp1.2.2.2.2.2.1 _ (by omega)).1]; exact h1.2.2.2.1 u hu,
          fun r hr => by
            rw [(hp1.2.2.2.2.2.1 _ (by omega)).2.1, (hp1.2.2.2.2.2.1 _ (by omega)).2.2]
            exact h1.2.2.2.2.1 r hr,
          fun j hj => by rw [hcongr _ j hj]; exact h1.2.2.2.2.2.1 j hj,
          fun j hj x hx => by
            rw [h1.2.2.2.2.2.2 j hj x hx]
            constructor <;> rintro ⟨s, hs1, hseq⟩
            · exact ⟨s, hs1, by rw [hcongr s j hj, hseq]⟩
            · exact ⟨s, hs1, by rw [← hcongr s j hj, hseq]⟩⟩
    have hsub := ih (i + 1) (tBase.push par.size) (tM.push gsRow.size) pRes.1 pRes.2.1 pRes.2.2
      (by omega) (by rw [Array.size_push, htb]) (by rw [Array.size_push, htm])
      (by rw [hp1.1, hp1.2.1]) (by rw [hp1.1, hp1.2.2.1]) hp1.2.2.2.1 hinv'
    dsimp only at hsub
    have hdrop : gs.toList.drop i = gsRow :: gs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi_lt)]
      dsimp only [gsRow]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi_lt, Option.getD_some]; rfl
    have hrem : ((gs.toList.drop i).map Array.size).sum =
        gsRow.size + ((gs.toList.drop (i + 1)).map Array.size).sum := by
      rw [hdrop, List.map_cons, List.sum_cons]
    simp only [assembleForestAux, TimeM.ret_bind, TimeM.time_bind,
      arrGetT_ret, arrGetT_time, arrPushT_ret, arrPushT_time,
      show (default : Array PalGroup) = #[] from rfl,
      show (default : Array ℕ) = #[] from rfl]
    refine ⟨hsub.1, hsub.2.1, ?_, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1, ?_,
      hsub.2.2.2.2.2.2.2⟩
    · calc
        _ = pRes.1.size + 2 * ((gs.toList.drop (i + 1)).map Array.size).sum := hsub.2.2.1
        _ = (par.size + 2 * gsRow.size) + 2 * ((gs.toList.drop (i + 1)).map Array.size).sum := by
          rw [hp1.1]
        _ = par.size + 2 * ((gs.toList.drop i).map Array.size).sum := by omega
    · have h1 : (processOnePosT msb B (gs.getD i #[]) (sp.saSparse.getD i #[])
          (sp.lcpSparse.getD i #[]) par ng nd).time ≤ 60 * gsRow.size := hp1.2.2.2.2.1
      have h2 : (assembleForestAux msb B gs sp (i + 1) fuel (tBase.push par.size)
          (tM.push gsRow.size) pRes.1 pRes.2.1 pRes.2.2).time ≤
            5 * fuel + 60 * ((gs.toList.drop (i + 1)).map Array.size).sum :=
        hsub.2.2.2.2.2.2.1
      have hstep : 1 + (1 + (1 + (1 + (1 +
          ((processOnePosT msb B (gs.getD i #[]) (sp.saSparse.getD i #[])
            (sp.lcpSparse.getD i #[]) par ng nd).time +
          (assembleForestAux msb B gs sp (i + 1) fuel (tBase.push par.size)
            (tM.push gsRow.size) pRes.1 pRes.2.1 pRes.2.2).time))))) ≤
          5 * (fuel + 1) + 60 * ((gs.toList.drop i).map Array.size).sum := by omega
      exact hstep

private theorem depthStepT_spec (parent depth : Array ℕ) (v : ℕ) :
    (depthStepT parent depth v).ret =
      (if parent.getD v 0 = v then 0 else depth.getD (parent.getD v 0) 0 + 1) ∧
    (depthStepT parent depth v).time ≤ 2 := by
  unfold depthStepT
  simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
    show (default : ℕ) = 0 from rfl]
  by_cases h : parent.getD v 0 = v
  · simp only [h, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨trivial, by omega⟩
  · simp only [h, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      TimeM.ret_pure, TimeM.time_pure, show (default : ℕ) = 0 from rfl]
    exact ⟨trivial, by omega⟩

private theorem computeDepthAux_spec {parent : Array ℕ} (htopo : IsTopoForest parent) :
    ∀ fuel v (depth : Array ℕ),
      v + fuel = parent.size → depth.size = v →
      (∀ u < v,
        let d := depth.getD u 0
        parent.getD (kthAnc parent d u) 0 = kthAnc parent d u ∧
        ∀ s < d, parent.getD (kthAnc parent s u) 0 < kthAnc parent s u) →
      let res := (computeDepthAux parent v fuel depth).ret
      res.size = parent.size ∧
      (computeDepthAux parent v fuel depth).time ≤ 3 * fuel ∧
      ∀ u < parent.size,
        let d := res.getD u 0
        parent.getD (kthAnc parent d u) 0 = kthAnc parent d u ∧
        ∀ s < d, parent.getD (kthAnc parent s u) 0 < kthAnc parent s u := by
  intro fuel
  induction fuel with
  | zero =>
    intro v depth hvf hsz hinv
    have hv : v = parent.size := by omega
    subst hv
    simp only [computeDepthAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, Nat.zero_le _, hinv⟩
  | succ fuel ih =>
    intro v depth hvf hsz hinv
    have hst := depthStepT_spec parent depth v
    simp only [computeDepthAux, TimeM.ret_bind, TimeM.time_bind,
      arrPushT_ret, arrPushT_time]
    rw [hst.1]
    set dv := if parent.getD v 0 = v then 0 else depth.getD (parent.getD v 0) 0 + 1
    have hinv' : ∀ u < v + 1,
        let d := (depth.push dv).getD u 0
        parent.getD (kthAnc parent d u) 0 = kthAnc parent d u ∧
        ∀ s < d, parent.getD (kthAnc parent s u) 0 < kthAnc parent s u := by
      intro u hu
      by_cases huv : u = v
      · subst huv
        have hget : (depth.push dv).getD u 0 = dv := by
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega), Option.getD_some]
          simpa only [hsz] using Array.getElem_push_eq (xs := depth) (x := dv)
        dsimp only; rw [hget]
        dsimp only [dv]
        by_cases hrt : parent.getD u 0 = u
        · simp only [hrt, ↓reduceIte, kthAnc_zero]
          exact ⟨trivial, fun _ hs => by omega⟩
        · simp only [hrt, ↓reduceIte]
          have hp_lt : parent.getD u 0 < u := by
            have := htopo.le (by omega : u < parent.size); omega
          have hp_inv := hinv (parent.getD u 0) hp_lt
          dsimp only at hp_inv
          refine ⟨?_, fun s hs => ?_⟩
          · rw [kthAnc_succ]; exact hp_inv.1
          · cases s with
            | zero => rw [kthAnc_zero]; exact hp_lt
            | succ s' => rw [kthAnc_succ]; exact hp_inv.2 s' (by omega)
      · have hget : (depth.push dv).getD u 0 = depth.getD u 0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega),
            Array.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some,
            Array.getElem_push_lt (by omega)]
        dsimp only; rw [hget]; exact hinv u (by omega)
    have hsub := ih (v + 1) (depth.push dv) (by omega) (by rw [Array.size_push, hsz]) hinv'
    exact ⟨hsub.1, by have := hst.2; have := hsub.2.1; omega, hsub.2.2⟩

private theorem kthAnc_strict_decr {parent : Array ℕ} {v dep : ℕ}
    (hstrict : ∀ s < dep, parent.getD (kthAnc parent s v) 0 < kthAnc parent s v) :
    ∀ s1 s2, s1 < s2 → s2 ≤ dep → kthAnc parent s2 v < kthAnc parent s1 v := by
  have hstep : ∀ d s1 s2, s1 < s2 → s2 ≤ dep → s2 - s1 ≤ d →
      kthAnc parent s2 v < kthAnc parent s1 v := by
    intro d
    induction d with
    | zero => intro s1 s2 h1 _ hle; omega
    | succ d ih =>
      intro s1 s2 h1 h2 hd
      have hlast : kthAnc parent s2 v < kthAnc parent (s2 - 1) v := by
        have hs : s2 - 1 + 1 = s2 := by omega
        rw [← hs, kthAnc_succ_right]; exact hstrict (s2 - 1) (by omega)
      by_cases heq : s2 = s1 + 1
      · have : s2 - 1 = s1 := by omega
        simpa only [this] using hlast
      · exact Nat.lt_trans hlast (ih s1 (s2 - 1) (by omega) (by omega) (by omega))
  intro s1 s2 h1 h2
  exact hstep (s2 - s1) s1 s2 h1 h2 le_rfl

/-- Build specification for **Lemma 7** (`main.tex:708-789`): `buildGroupTreeT` runs in
`≤ 800 * (|T| + 1)` time and `≤ 200 * (|T| + 1)` machine-word space and produces a valid
`GroupTreeIndex`. -/
theorem buildGroupTreeT_spec {T : Array ℕ} {gs : Array (Array PalGroup)} {sp : SparseSAIndex}
    (hgs_sz : gs.size = T.size + 1)
    (hgs_sum : (gs.toList.map Array.size).sum ≤ 2 * T.size)
    (hgs_eq : ∀ i ≤ T.size, (gs.getD i #[]).toList = palGroups T.toList i)
    (hsp : SparseSAValid T sp) :
    let gti := (buildGroupTreeT gs sp).ret
    GroupTreeValid T sp gti ∧
    (buildGroupTreeT gs sp).time ≤ 800 * (T.size + 1) ∧
    gti.wordSpace ≤ 200 * (T.size + 1) := by
  set n := T.size
  set B := rmqBlockSize n
  have hB_pos : 1 ≤ B := rmqBlockSize_pos n
  have h2B : 2 ^ B ≤ 2 * (n + 1) := two_pow_rmqBlockSize_le n
  have h2B_pos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hmsb := buildMsbTable_spec (2 ^ B - 1)
  dsimp only at hmsb
  set msb := (buildMsbTable (2 ^ B - 1)).ret
  have hmsb_spec : ∀ x < 2 ^ B, msb.getD x 0 = Nat.log 2 x :=
    fun x hx => hmsb.2.2 x (by omega)
  have hass := assembleForestAux_spec (T := T) (msb := msb) (B := B) (gs := gs) (sp := sp)
    rfl hmsb_spec hgs_sz hgs_eq hsp (n + 1) 0 #[] #[] #[] #[] #[] (by omega) rfl rfl rfl rfl
    (fun v hv => by simp at hv) (fun _ ht => by omega)
  dsimp only at hass
  rw [List.drop_zero] at hass
  set aRes := (assembleForestAux msb B gs sp 0 (n + 1) #[] #[] #[] #[] #[]).ret
  have hN_le : aRes.2.2.1.size ≤ 4 * n := by
    have := hass.2.2.1; simp only [Array.size_empty, Nat.zero_add] at this; omega
  have hdep := computeDepthAux_spec hass.2.2.2.2.2.1 aRes.2.2.1.size 0 #[] (by omega) rfl
    (fun _ hu => by omega)
  dsimp only at hdep
  set depth := (computeDepthAux aRes.2.2.1 0 aRes.2.2.1.size #[]).ret
  have hla := buildLevelAncestor_and_query_spec hass.2.2.2.2.2.1
  dsimp only at hla
  set la := (buildLevelAncestor aRes.2.2.1).ret
  have hret_eq : (buildGroupTreeT gs sp).ret =
      ⟨n, aRes.1, aRes.2.1, aRes.2.2.2.1, aRes.2.2.2.2, depth, la⟩ := by
    unfold buildGroupTreeT
    simp only [TimeM.ret_bind, TimeM.ret_pure, hsp.1]; rfl
  have htime_eq : (buildGroupTreeT gs sp).time =
      (buildMsbTable (2 ^ B - 1)).time +
      ((assembleForestAux msb B gs sp 0 (n + 1) #[] #[] #[] #[] #[]).time +
      ((computeDepthAux aRes.2.2.1 0 aRes.2.2.1.size #[]).time +
      ((buildLevelAncestor aRes.2.2.1).time + 0))) := by
    unfold buildGroupTreeT
    simp only [TimeM.time_bind, TimeM.time_pure, hsp.1]; rfl
  rw [hret_eq, htime_eq]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rfl, hass.1, hass.2.1, aRes.2.2.1, hass.2.2.2.1, hass.2.2.2.2.1, hdep.1,
      hass.2.2.2.2.2.1, hla.2.2, fun i hi => ?_⟩
    dsimp only
    have hi_inv := hass.2.2.2.2.2.2.2 i hi
    refine ⟨hi_inv.1, fun hm1 => ?_⟩
    have h1 := hi_inv.2 hm1
    set m := (palGroups T.toList i).length
    set base := aRes.1.getD i 0
    refine ⟨h1.1, h1.2.2.2.2.1, fun j hj => ?_⟩
    set leaf := base + m + j
    set dep := depth.getD leaf 0
    have hleaf_lt : leaf < aRes.2.2.1.size := by omega
    have hdep_p := hdep.2.2 leaf hleaf_lt
    have hroot_2m : kthAnc aRes.2.2.1 (2 * m) leaf = base := h1.2.2.2.2.2.1 j hj
    have hroot_eq : kthAnc aRes.2.2.1 dep leaf = base := by
      by_cases hle : dep ≤ 2 * m
      · have := kthAnc_add aRes.2.2.1 (2 * m - dep) dep leaf
        rw [show dep + (2 * m - dep) = 2 * m by omega, hroot_2m,
          kthAnc_of_root hdep_p.1] at this
        exact this.symm
      · have := kthAnc_add aRes.2.2.1 (dep - 2 * m) (2 * m) leaf
        rw [show 2 * m + (dep - 2 * m) = dep by omega, hroot_2m,
          kthAnc_of_root h1.2.1] at this
        exact this
    have hdep_pos : 1 ≤ dep := by
      by_contra h0
      have hd0 : dep = 0 := by omega
      rw [hd0, kthAnc_zero] at hroot_eq; omega
    have hstrict := kthAnc_strict_decr hdep_p.2
    have hrange : ∀ s, 1 ≤ s → s ≤ dep →
        base ≤ kthAnc aRes.2.2.1 s leaf ∧ kthAnc aRes.2.2.1 s leaf < base + m := by
      intro s hs1 hs2
      have hge_base : base ≤ kthAnc aRes.2.2.1 s leaf := by
        rcases eq_or_lt_of_le hs2 with rfl | hlt
        · rw [hroot_eq]
        · exact Nat.le_of_lt (by rw [← hroot_eq]; exact hstrict s dep hlt le_rfl)
      have hlt_top : kthAnc aRes.2.2.1 s leaf < base + m := by
        have h1_lt : kthAnc aRes.2.2.1 1 leaf < base + m := by
          have hlt0 : aRes.2.2.1.getD leaf 0 < leaf := by
            have := hdep_p.2 0 (by omega); rw [kthAnc_zero] at this; exact this
          have hpar := h1.2.2.2.1 (m + j) (by omega)
          rw [show base + (m + j) = leaf by omega] at hpar
          rw [kthAnc_succ, kthAnc_zero]
          rcases hpar with heq | hlt
          · omega
          · exact hlt
        rcases eq_or_lt_of_le hs1 with rfl | hlt
        · exact h1_lt
        · exact Nat.lt_trans (hstrict 1 s hlt hs2) h1_lt
      exact ⟨hge_base, hlt_top⟩
    have hdep_le : dep ≤ m := by
      have h1_lt := (hrange 1 (le_rfl) hdep_pos).2
      have hstep_le : ∀ k, 1 + k ≤ dep →
          kthAnc aRes.2.2.1 (1 + k) leaf + k ≤ kthAnc aRes.2.2.1 1 leaf := by
        intro k
        induction k with
        | zero => intro _; rw [Nat.add_zero, Nat.add_zero]
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hstrict (1 + k) (1 + (k + 1)) (by omega) hk
          omega
      have := hstep_le (dep - 1) (by omega)
      rw [show 1 + (dep - 1) = dep by omega, hroot_eq] at this
      omega
    refine ⟨hdep_pos, hdep_le, hroot_eq, hrange, fun s1 s2 h1 h2 h3 => hstrict s1 s2 h2 h3,
      fun x hx => ?_⟩
    rw [h1.2.2.2.2.2.2 j hj x hx]
    constructor
    · rintro ⟨s, hs1, hseq⟩
      by_cases hsd : s ≤ dep
      · exact ⟨s, hs1, hsd, hseq⟩
      · have hfix := kthAnc_add aRes.2.2.1 (s - dep) dep leaf
        rw [show dep + (s - dep) = s by omega, hseq, kthAnc_of_root hdep_p.1] at hfix
        exact ⟨dep, hdep_pos, le_rfl, hfix.symm⟩
    · rintro ⟨s, hs1, _, hseq⟩
      exact ⟨s, hs1, hseq⟩
  · have ht1 := hmsb.2.1
    have ht2 := hass.2.2.2.2.2.2.1
    have ht3 := hdep.2.1
    have ht4 := hla.1
    omega
  · unfold GroupTreeIndex.wordSpace
    dsimp only
    have hs1 := hass.1; have hs2 := hass.2.1
    have hs3 := hass.2.2.2.1; have hs4 := hass.2.2.2.2.1
    have hs5 := hdep.1; have hs6 := hla.2.1
    omega

/-! ## Query correctness: **Lemma 7** (`findGkT_spec`) -/

private theorem lcp_range_min_iff {m : ℕ} (W : ℕ → List ℕ) (lcpRow : Array ℕ)
    (hsort : ∀ a b, a < b → b < m → W a < W b)
    (hlcp : ∀ t, 1 ≤ t → t < m → lcpRow.getD t 0 = List.lcpLen (W (t - 1)) (W t))
    {a b d : ℕ} (ha : a < m) (hb : b < m) (hd_len : d ≤ (W a).length) :
    (∀ t, min a b < t → t ≤ max a b → d ≤ lcpRow.getD t 0) ↔ d ≤ List.lcpLen (W a) (W b) := by
  have haux : ∀ dist x y, x ≤ y → y < m → y - x ≤ dist →
      (∀ t, x < t → t ≤ y → d ≤ lcpRow.getD t 0) →
      d ≤ (W x).length → d ≤ List.lcpLen (W x) (W y) := by
    intro dist
    induction dist with
    | zero =>
      intro x y hxy _ hle _ hxlen
      have heq : x = y := by omega
      subst heq; rw [List.lcpLen_self]; exact hxlen
    | succ dist ih =>
      intro x y hxy hy hdist hall hxlen
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · rw [List.lcpLen_self]; exact hxlen
      · have h1 := ih x (y - 1) (by omega) (by omega) (by omega)
          (fun t ht1 ht2 => hall t ht1 (by omega)) hxlen
        have h2 : d ≤ List.lcpLen (W (y - 1)) (W y) := by
          rw [← hlcp y (by omega) hy]; exact hall y (by omega) le_rfl
        have hu := lcpLen_ultrametric_le (W x) (W (y - 1)) (W y)
        omega
  constructor
  · intro hall
    rcases le_total a b with hab | hba
    · rw [Nat.min_eq_left hab, Nat.max_eq_right hab] at hall
      exact haux (b - a) a b hab hb le_rfl hall hd_len
    · rw [Nat.min_eq_right hba, Nat.max_eq_left hba] at hall
      have hlen_b : d ≤ (W b).length := by
        rcases eq_or_lt_of_le hba with rfl | hlt
        · exact hd_len
        · have h1 := hall (b + 1) (by omega) (by omega)
          rw [hlcp (b + 1) (by omega) (by omega), show b + 1 - 1 = b by omega] at h1
          have := List.lcpLen_le_length_left (W b) (W (b + 1)); omega
      rw [List.lcpLen_comm]
      exact haux (a - b) b a hba ha le_rfl hall hlen_b
  · intro hle t ht1 ht2
    rw [hlcp t (by omega) (by omega)]
    have hmin_le : W (min a b) ≤ W (t - 1) := by
      rcases eq_or_lt_of_le (show min a b ≤ t - 1 by omega) with heq | hlt
      · rw [heq]
      · exact (hsort _ _ hlt (by omega)).le
    have hmax_ge : W t ≤ W (max a b) := by
      rcases eq_or_lt_of_le ht2 with rfl | hlt
      · exact le_rfl
      · exact (hsort _ _ hlt (by omega)).le
    have hW_lt : W (t - 1) ≤ W t := (hsort _ _ (by omega) (by omega)).le
    have hlcp_ab : List.lcpLen (W (min a b)) (W (max a b)) = List.lcpLen (W a) (W b) := by
      rcases le_total a b with hab | hba
      · rw [Nat.min_eq_left hab, Nat.max_eq_right hab]
      · rw [Nat.min_eq_right hba, Nat.max_eq_left hba, List.lcpLen_comm]
    have h1 := List.lcpLen_le_lcpLen_of_le_of_le_right hmin_le hW_lt
    have h2 := List.lcpLen_le_lcpLen_of_le_of_le_left hmin_le (hW_lt.trans hmax_ge)
    have h3 : List.lcpLen (W (min a b)) (W (max a b)) ≤ List.lcpLen (W (min a b)) (W t) :=
      List.lcpLen_le_lcpLen_of_le_of_le_left (hmin_le.trans hW_lt) hmax_ge
    have h4 : List.lcpLen (W (min a b)) (W t) ≤ List.lcpLen (W (t - 1)) (W t) := h1
    omega

private theorem diff_le_groupW_length (T : List ℕ) {i : ℕ} (hi : i ≤ T.length)
    {x : ℕ} (hx : x < (palGroups T i).length) :
    ((palGroups T i).getD x ⟨0, 0, 0⟩).diff ≤ (groupW (T.take i) (palGroups T i) x).length := by
  have hY : (T.take i).length = i := List.length_take_of_le hi
  have hne : palGroups T i ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hd0, _, hadj⟩ := palGroups_head_and_adj T i hne
  by_cases hx0 : x = 0
  · subst hx0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some,
      ← List.head_eq_getElem_zero (hl := hne), hd0]
    exact Nat.zero_le _
  · have hx1 : x - 1 + 1 = x := by omega
    have ha := hadj (x - 1) (by omega)
    have hgx : (palGroups T i).getD x ⟨0, 0, 0⟩ = (palGroups T i)[x]'hx := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    have hgx' : (palGroups T i)[x - 1 + 1]'(by omega) = (palGroups T i)[x]'hx := by
      congr 1
    rw [hgx'] at ha
    rw [hgx, ha.1]
    have hcnt : 1 ≤ ((palGroups T i)[x]'hx).count :=
      palGroups_count_pos T i _ (List.getElem_mem hx)
    have hmem : ((palGroups T i)[x]'hx).start ∈ maxPalEnd T i :=
      mem_maxPalEnd_of_mem_palGroup hx (PalGroup.start_mem_elems hcnt)
    have hstart_le : ((palGroups T i)[x]'hx).start ≤ i := (mem_maxPalEnd_iff.mp hmem).2.1
    rw [groupW_of_pos (Y := T.take i) (gs := palGroups T i) (by omega)]
    have hgp : (palGroups T i).getD (x - 1) ⟨0, 0, 0⟩ = (palGroups T i)[x - 1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hgp, List.length_reverse, List.length_take, hY]
    omega

private theorem findGkLoopAux_spec {gti : GroupTreeIndex} {par : Array ℕ}
    {leaf lcpStar base m dep : ℕ}
    (hleaf_lt : leaf < par.size)
    (hla : ∀ v < par.size, ∀ k,
      (laQuery gti.la v k).ret = kthAnc par k v ∧ (laQuery gti.la v k).time ≤ 22)
    (hng_nd : ∀ r < m, gti.nodeGroup.getD (base + r) 0 = r ∧
      gti.nodeDiff.getD (base + r) 0 = gti.nodeDiff.getD (base + r) 0)
    (hrange : ∀ s, 1 ≤ s → s ≤ dep →
      base ≤ kthAnc par s leaf ∧ kthAnc par s leaf < base + m)
    (hdiff_mono : ∀ s1 s2, 1 ≤ s1 → s1 ≤ s2 → s2 ≤ dep →
      gti.nodeDiff.getD (kthAnc par s2 leaf) 0 ≤
        gti.nodeDiff.getD (kthAnc par s1 leaf) 0) :
    ∀ fuel lo hi,
      1 ≤ lo → lo ≤ hi → hi ≤ dep → hi - lo < 2 ^ fuel →
      gti.nodeDiff.getD (kthAnc par hi leaf) 0 ≤ lcpStar →
      (∀ s, 1 ≤ s → s < lo → lcpStar < gti.nodeDiff.getD (kthAnc par s leaf) 0) →
      ∃ sStar, 1 ≤ sStar ∧ sStar ≤ dep ∧
        (findGkLoopAux gti leaf lcpStar fuel lo hi).ret =
          kthAnc par sStar leaf - base ∧
        gti.nodeDiff.getD (kthAnc par sStar leaf) 0 ≤ lcpStar ∧
        (∀ s, 1 ≤ s → s < sStar → lcpStar < gti.nodeDiff.getD (kthAnc par s leaf) 0) ∧
        (findGkLoopAux gti leaf lcpStar fuel lo hi).time ≤ 23 * fuel + 23 := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlo1 hlohi hhidep hpow hhi hlt
    have heq : lo = hi := by simp at hpow; omega
    subst heq
    have hq := hla leaf hleaf_lt lo
    simp only [findGkLoopAux, TimeM.ret_bind, TimeM.time_bind,
      arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl, hq.1]
    have hr := hrange lo hlo1 hhidep
    have hng := (hng_nd (kthAnc par lo leaf - base) (by omega)).1
    rw [show base + (kthAnc par lo leaf - base) = kthAnc par lo leaf by omega]
      at hng
    exact ⟨lo, hlo1, hhidep, hng, hhi, hlt, by have := hq.2; omega⟩
  | succ fuel ih =>
    intro lo hi hlo1 hlohi hhidep hpow hhi hlt
    simp only [findGkLoopAux]
    by_cases heq : lo = hi
    · subst heq
      have hq := hla leaf hleaf_lt lo
      simp only [↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
        arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl, hq.1]
      have hr := hrange lo hlo1 hhidep
      have hng := (hng_nd (kthAnc par lo leaf - base) (by omega)).1
      rw [show base + (kthAnc par lo leaf - base) = kthAnc par lo leaf by omega]
        at hng
      exact ⟨lo, hlo1, hhidep, hng, hhi, hlt, by have := hq.2; omega⟩
    · simp only [heq, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
        arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
      set mid := (lo + hi) / 2
      have hq := hla leaf hleaf_lt mid
      rw [hq.1]
      have hpow2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hle : gti.nodeDiff.getD (kthAnc par mid leaf) 0 ≤ lcpStar
      · simp only [hle, ↓reduceIte]
        obtain ⟨sStar, h1, h2, h3, h4, h5, h6⟩ :=
          ih lo mid hlo1 (by omega) (by omega) (by omega) hle hlt
        exact ⟨sStar, h1, h2, h3, h4, h5, by have := hq.2; omega⟩
      · simp only [hle, ↓reduceIte]
        have hlt' : ∀ s, 1 ≤ s → s < mid + 1 →
            lcpStar < gti.nodeDiff.getD (kthAnc par s leaf) 0 := by
          intro s hs1 hs2
          have hm := hdiff_mono s mid hs1 (by omega) (by omega)
          omega
        obtain ⟨sStar, h1, h2, h3, h4, h5, h6⟩ :=
          ih (mid + 1) hi (by omega) (by omega) hhidep (by omega) hhi hlt'
        exact ⟨sStar, h1, h2, h3, h4, h5, by have := hq.2; omega⟩

/-- **Lemma 7** (`lem:find_G_k`, `main.tex:708-789`): given any `jStar` maximizing
`lcp(W_{A_{i_b}[j]}, Z)` and `lcpStar = lcp(W_{A_{i_b}[jStar]}, Z)`, `findGkT` returns the exact
maximum Type-2 group index `maxType2Idx (T.take i_b) Z (palGroups T i_b)` in
`≤ 23 * Nat.log 2 (2 * Nat.log 2 |T| + 3) + 49` time (`O(log log n)`). -/
theorem findGkT_spec {T : Array ℕ} {sp : SparseSAIndex} {gti : GroupTreeIndex}
    (hsp : SparseSAValid T sp) (hgti : GroupTreeValid T sp gti)
    {i_b jStar lcpStar : ℕ} (Z : List ℕ) (hib : i_b ≤ T.size)
    (hm_pos : 0 < (palGroups T.toList i_b).length)
    (hj_lt : jStar < (palGroups T.toList i_b).length)
    (hlcp_eq : lcpStar = List.lcpLen
      (groupW (T.toList.take i_b) (palGroups T.toList i_b)
        ((sp.saSparse.getD i_b #[]).getD jStar 0)) Z)
    (hmax : ∀ r < (palGroups T.toList i_b).length,
      List.lcpLen (groupW (T.toList.take i_b) (palGroups T.toList i_b) r) Z ≤ lcpStar) :
    (findGkT gti i_b jStar lcpStar).ret =
      maxType2Idx (T.toList.take i_b) Z (palGroups T.toList i_b) ∧
    (findGkT gti i_b jStar lcpStar).time ≤
      23 * Nat.log 2 (2 * Nat.log 2 T.size + 3) + 49 := by
  set Y := T.toList.take i_b
  set g := palGroups T.toList i_b
  set m := g.length
  set A := sp.saSparse.getD i_b #[]
  set L := sp.lcpSparse.getD i_b #[]
  set base := gti.treeBase.getD i_b 0
  have hsp_i := hsp.2.2.2.2 i_b hib
  dsimp only at hsp_i
  obtain ⟨par, _, _, _, _, hla_q, htrees⟩ := hgti.2.2.2
  have hgti_i := htrees i_b hib
  dsimp only at hgti_i
  have hgti_1 := hgti_i.2 hm_pos
  have hj_prop := hgti_1.2.2 jStar hj_lt
  set leaf := base + m + jStar
  set dep := gti.nodeDepth.getD leaf 0
  have hds := palGroups_diff_strict_all T.toList i_b
  dsimp only at hds
  have hne : g ≠ [] := List.ne_nil_of_length_pos hm_pos
  have hdiff_mono : ∀ s1 s2, 1 ≤ s1 → s1 ≤ s2 → s2 ≤ dep →
      gti.nodeDiff.getD (kthAnc par s2 leaf) 0 ≤
        gti.nodeDiff.getD (kthAnc par s1 leaf) 0 := by
    intro s1 s2 h1 h12 h2
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have ha1 := hj_prop.2.2.2.1 s1 h1 (by omega)
      have ha2 := hj_prop.2.2.2.1 s2 (by omega) h2
      have hdecr := hj_prop.2.2.2.2.1 s1 s2 h1 hlt h2
      have hd1 := (hgti_1.2.1 (kthAnc par s1 leaf - base) (by omega)).2
      have hd2 := (hgti_1.2.1 (kthAnc par s2 leaf - base) (by omega)).2
      rw [show base + (kthAnc par s1 leaf - base) =
        kthAnc par s1 leaf by omega] at hd1
      rw [show base + (kthAnc par s2 leaf - base) =
        kthAnc par s2 leaf by omega] at hd2
      rw [hd1, hd2]
      exact Nat.le_of_lt (hds.2 _ _ (by omega) (by omega))
  have hdep_le_lcp : gti.nodeDiff.getD (kthAnc par dep leaf) 0 ≤ lcpStar := by
    rw [hj_prop.2.2.1]
    have hd0 := (hgti_1.2.1 0 hm_pos).2
    rw [Nat.add_zero] at hd0
    rw [hd0, hds.1 hne]; exact Nat.zero_le _
  have hpow : dep - 1 < 2 ^ (Nat.log 2 dep + 1) := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) dep; omega
  have hleaf_lt : leaf < par.size := by
    have h1 := hgti_1.1; dsimp only [leaf, m, base, g] at h1 hj_lt ⊢; omega
  obtain ⟨sStar, hs1, hs2, hret, hle_s, hgt_s, htime⟩ :=
    findGkLoopAux_spec (par := par) hleaf_lt hla_q
      (fun r hr => ⟨(hgti_1.2.1 r hr).1, rfl⟩) hj_prop.2.2.2.1 hdiff_mono
      (Nat.log 2 dep + 1) 1 dep le_rfl hj_prop.1 le_rfl hpow hdep_le_lcp (fun _ h1 h2 => by omega)
  unfold findGkT
  simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
    show (default : ℕ) = 0 from rfl, hgti_i.1]
  have hlog_dep : Nat.log 2 dep ≤ Nat.log 2 (2 * Nat.log 2 T.size + 3) := by
    apply Nat.log_mono_right
    have h1 := palGroups_length_le_log T.toList i_b
    have h2 : Nat.log 2 i_b ≤ Nat.log 2 T.size := Nat.log_mono_right hib
    have h3 := hj_prop.2.1
    omega
  refine ⟨?_, ?_⟩
  · rw [hret]
    set rAns := kthAnc par sStar leaf - base
    have hrAns_lt : rAns < m := by
      have h := hj_prop.2.2.2.1 sStar hs1 hs2; dsimp only [rAns, m, g, base] at h ⊢; omega
    have hrAns_eq : base + rAns = kthAnc par sStar leaf := by
      have h := hj_prop.2.2.2.1 sStar hs1 hs2; dsimp only [rAns, m, g, base] at h ⊢; omega
    set W : ℕ → List ℕ := fun j => groupW Y g (A.getD j 0)
    have hidx_spec : ∀ x < m, A.toList.idxOf x < m ∧ A.getD (A.toList.idxOf x) 0 = x := by
      intro x hx
      have hmem : x ∈ A.toList := hsp_i.2.2.2.2.1.mem_iff.mpr (List.mem_range.mpr hx)
      have hlt := List.idxOf_lt_length_iff.mpr hmem
      have hlt_m : A.toList.idxOf x < m := by rw [Array.length_toList, hsp_i.2.1] at hlt; exact hlt
      refine ⟨hlt_m, ?_⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsp_i.2.1]; exact hlt_m),
        Option.getD_some, ← Array.getElem_toList, List.getElem_idxOf]
    have hIn_iff_lcp : ∀ x < m,
        ((∀ t, min (A.toList.idxOf x) jStar < t → t ≤ max (A.toList.idxOf x) jStar →
            (g.getD x ⟨0, 0, 0⟩).diff ≤ L.getD t 0) ↔
          (g.getD x ⟨0, 0, 0⟩).diff ≤ List.lcpLen (groupW Y g x) (W jStar)) := by
      intro x hx
      have hix := hidx_spec x hx
      have hWx : W (A.toList.idxOf x) = groupW Y g x := by dsimp only [W]; rw [hix.2]
      have hdlen : (g.getD x ⟨0, 0, 0⟩).diff ≤ (W (A.toList.idxOf x)).length := by
        rw [hWx]; exact diff_le_groupW_length T.toList (by rw [Array.length_toList]; exact hib) hx
      have hiff := lcp_range_min_iff W L hsp_i.2.2.2.2.2.1 hsp_i.2.2.2.2.2.2 hix.1 hj_lt hdlen
      rwa [hWx] at hiff
    have hMT2 := maxType2Idx_eq_of_argmax_groupW T.toList i_b
      (by rw [Array.length_toList]; exact hib) Z hne (rStar := A.getD jStar 0)
      (fun r hr => by rw [← hlcp_eq]; exact hmax r hr)
    dsimp only at hMT2
    obtain ⟨hk_lt, hk_lcpW, hk_lcpZ, hk_max⟩ := hMT2
    -- Show `rAns ≤ k`:
    have hrAns_in : (g.getD rAns ⟨0, 0, 0⟩).diff ≤ List.lcpLen (groupW Y g rAns) (W jStar) :=
      (hIn_iff_lcp rAns hrAns_lt).mp ((hj_prop.2.2.2.2.2 rAns hrAns_lt).mpr ⟨sStar, hs1, hs2,
        hrAns_eq.symm⟩)
    have hrAns_lcpZ : (g.getD rAns ⟨0, 0, 0⟩).diff ≤ List.lcpLen (W jStar) Z := by
      rw [← hlcp_eq]
      have hd := (hgti_1.2.1 rAns hrAns_lt).2
      rw [hrAns_eq] at hd; rw [← hd]; exact hle_s
    have hrAns_le_k : rAns ≤ maxType2Idx Y Z g := by
      have hge : g.getD rAns ⟨0, 0, 0⟩ = g[rAns]'hrAns_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrAns_lt, Option.getD_some]
      rw [hge] at hrAns_in hrAns_lcpZ
      exact hk_max rAns hrAns_lt hrAns_in hrAns_lcpZ
    -- Show `k ≤ rAns`:
    have hk_getD : g.getD (maxType2Idx Y Z g) ⟨0, 0, 0⟩ = g[maxType2Idx Y Z g]'hk_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
    have hk_anc : ∃ s, 1 ≤ s ∧ s ≤ dep ∧ kthAnc par s leaf = base + maxType2Idx Y Z g :=
      (hj_prop.2.2.2.2.2 _ hk_lt).mp ((hIn_iff_lcp _ hk_lt).mpr (by rw [hk_getD]; exact hk_lcpW))
    obtain ⟨sk, hsk1, hsk2, hsk_eq⟩ := hk_anc
    have hsk_ge : sStar ≤ sk := by
      by_contra hlt
      have hgt := hgt_s sk hsk1 (by omega)
      rw [hsk_eq, (hgti_1.2.1 _ hk_lt).2, hk_getD, hlcp_eq] at hgt
      dsimp only [Y, g, A] at hgt hk_lcpZ; omega
    have hk_le_rAns : maxType2Idx Y Z g ≤ rAns := by
      rcases eq_or_lt_of_le hsk_ge with rfl | hlt
      · rw [← hrAns_eq] at hsk_eq; omega
      · have hdecr := hj_prop.2.2.2.2.1 sStar sk hs1 hlt hsk2
        rw [hsk_eq, ← hrAns_eq] at hdecr; omega
    exact Nat.le_antisymm hrAns_le_k hk_le_rAns
  · dsimp only [leaf, dep, base, m, g] at htime hlog_dep ⊢
    omega

end

end Papers.arxiv_1901_10722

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

public import Papers.arxiv_1911_00044.FMIndex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Algorithm 2: FM-Index Edge Minimization and Boundary Retention (`arXiv:1911.00044`, Section 4)

This module defines the executable FM-index algorithm (`alg:edgemin-fm`, `main.tex:1064-1148`)
operating purely on BWT intervals `[lb, rb]`, `getIntervals`, bitvectors `B` and `F`, `σ`
character-indexed queues `Q : α → List (ℕ × ℕ)`, pointer `last`, and external buffer `extBuf`
(`main.tex:1152-1172`).

## Main definitions

* `Alg2State`, `alg2InitFrom`, `alg2Init`, `alg2Phase1`, `alg2Iter`, `alg2RunUpToFrom`,
  `alg2RunFrom`, `alg2Run`, `alg2Order`, `alg2RetainBounds`.

## Main results

* `alg2RunUpToFrom_inv`: full loop invariant of Algorithm 2 (lexicographic `σ`-queue invariant,
  `B = levelBoundBitvec S k`, `last = none`, exact `(nT, m, fusible, F, kStar, mStar)` values,
  and external-buffer boundary retention invariant).
* `alg2Order_eq_alg1Order` and `alg2Order_isOptimalOrder`: Algorithm 2 returns the exact same
  optimal order `k*` as Algorithm 1 (`IsOptimalOrder S (alg2Order S)`).
* `alg2RetainBounds_eq_of_lt`: clearing the external buffer of literal Algorithm 2 yields
  `levelBoundBitvec S (alg2Order S)` whenever `m* < |S|`.
* `alg2RetainBounds_eq_zero_of_eq`: when `m* = |S|` under literal initialization `m* ← |S|`,
  clearing the external buffer yields `levelBoundBitvec S 0`.
* `alg2RetainBounds_repaired_eq`: initializing `m* ← |S| + 1` yields
  `levelBoundBitvec S (alg2RunFrom S (S.length + 1)).kStar` unconditionally for all null-terminated
  strings `S` (including when `m* = |S|`), with `extBuf.length ≤ m*`.
* `alg2Run_generatedIntervals_le`: total FM-index intervals processed by Algorithm 2 is `≤ 4 * m*`
  (establishing the `O(m* log σ)` runtime claim of `main.tex:1057-1060`).
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler

variable {α : Type*} [LinearOrder α]

/-! ## Algorithm 2 (`alg:edgemin-fm`, `main.tex:1064-1148`) -/

/-- State of Algorithm 2 (`alg:edgemin-fm`), operating purely on BWT intervals `[lb, rb]`,
bitvectors `B` and `F`, `σ` queues `Q_c`, parent left-boundary pointer `last`, and the external
buffer `extBuf` of positions written to `B` since the last improvement of `m*`. -/
@[ext]
structure Alg2State (α : Type*) where
  /-- Boundary bitvector `B` of size `|S| + 1` (0-based). -/
  B : ℕ → Bool
  /-- Fusion bitvector `F` of size `|S|` (0-based). -/
  F : ℕ → Bool
  /-- Current level node counter `n_T`. -/
  nT : ℕ
  /-- Current edge count `m`. -/
  m : ℕ
  /-- Best order `k*` found so far. -/
  kStar : ℕ
  /-- Best edge count `m*` found so far. -/
  mStar : ℕ
  /-- Inherited fusions `fusible`. -/
  fusible : ℕ
  /-- Left boundary of the current parent node (`last`, `none` = `⊥`). -/
  last : Option ℕ
  /-- Character-indexed queues `Q_c` storing BWT intervals `(lb, rb)`. -/
  Q : α → List (ℕ × ℕ)
  /-- External buffer recording positions `rb + 1` newly set to `1` in `B`. -/
  extBuf : List ℕ
  /-- Count of Weiner-link intervals processed from `getIntervals` calls. -/
  generatedIntervals : ℕ
  /-- Whether early termination (`n_T ≥ m*`, lines 37–39) has triggered. -/
  halted : Bool
  /-- Last outer-loop level entered (`0` before the loop starts). -/
  termLevel : ℕ

/-- Initial state of Algorithm 2 parameterized by initial `mStarInit` (literal Algorithm 2 uses
`mStarInit = S.length`; repaired boundary retention uses `mStarInit = S.length + 1`). -/
def alg2InitFrom (S : List α) (mStarInit : ℕ) : Alg2State α where
  B := fun p => decide (p = 0 ∨ p = S.length)
  F := fun _ => false
  nT := (alphabetList S).length
  m := S.length
  kStar := 1
  mStar := mStarInit
  fusible := 0
  last := none
  Q := (getIntervals S 0 (S.length - 1)).foldl
    (fun q entry => Function.update q entry.1 [(entry.2.1, entry.2.2)]) (fun _ => [])
  extBuf := []
  generatedIntervals := 0
  halted := false
  termLevel := 0

/-- Literal initial state of Algorithm 2 (`main.tex:1072-1080`, `m* ← |S|`). -/
def alg2Init (S : List α) : Alg2State α :=
  alg2InitFrom S S.length

/-- Single step of Phase 1 of Algorithm 2 (lines 13–22, `main.tex:1088-1101`) on interval
`(lb, rb)`. -/
def alg2ReverseStep (st : Alg2State α) (iv : ℕ × ℕ) : Alg2State α :=
  let (lb, rb) := iv
  if !st.B (rb + 1) then
    { st with
      B := Function.update st.B (rb + 1) true
      extBuf := (rb + 1) :: st.extBuf
      last := if st.last.isNone then some lb else st.last }
  else
    let st1 :=
      if st.F rb then
        { st with
          m := st.m + (rb - st.last.getD lb)
          F := Function.update st.F rb false }
      else st
    { st1 with last := none }

/-- Phase 1 reverse-and-mark loop over a list of intervals (lines 11–22, `main.tex:1086-1103`). -/
def alg2ReverseList (st : Alg2State α) : List (ℕ × ℕ) → Alg2State α
  | [] => st
  | iv :: rest => alg2ReverseList (alg2ReverseStep st iv) rest

/-- Full Phase 1 of Algorithm 2 (lines 9–22, `main.tex:1083-1103`). -/
def alg2Phase1 (S : List α) (st : Alg2State α) : Alg2State α :=
  let st0 := { st with m := st.m - st.fusible, fusible := 0 }
  alg2ReverseList st0 ((alphabetList S).flatMap st.Q)

/-- Reclassification step of Algorithm 2 (lines 30–34, `main.tex:1115-1122`). -/
def alg2Reclassify (st : Alg2State α) (lb rb : ℕ) (M : List (α × ℕ × ℕ)) : Alg2State α :=
  match M with
  | [(_, i, j)] =>
    let st1 :=
      if st.B i && st.B (j + 1) then
        { st with m := st.m - (rb - lb) }
      else
        { st with fusible := st.fusible + (rb - lb) }
    { st1 with F := Function.update st1.F rb true }
  | _ => st

/-- Single Weiner-link enqueue step of Algorithm 2 (lines 35–42, `main.tex:1124-1134`). -/
def alg2EnqueueOne (st : Alg2State α) (entry : α × ℕ × ℕ) : Alg2State α :=
  let (c, i, j) := entry
  let st1 := { st with generatedIntervals := st.generatedIntervals + 1 }
  if !st.B i || !st.B (j + 1) then
    if !st.B (j + 1) then
      let nT' := st.nT + 1
      if nT' ≥ st.mStar then
        { st1 with nT := nT', halted := true }
      else
        { st1 with nT := nT', Q := Function.update st.Q c (st.Q c ++ [(i, j)]) }
    else
      { st1 with Q := Function.update st.Q c (st.Q c ++ [(i, j)]) }
  else
    st1

/-- Loop over all entries returned by `getIntervals` (lines 35–42, stopping on early halt). -/
def alg2EnqueueList (st : Alg2State α) : List (α × ℕ × ℕ) → Alg2State α
  | [] => st
  | entry :: rest =>
    if st.halted then st
    else alg2EnqueueList (alg2EnqueueOne st entry) rest

/-- Phase 2 loop over all snapshotted intervals of the current level (lines 25–42). -/
def alg2ProcessList (S : List α) (st : Alg2State α) : List (ℕ × ℕ) → Alg2State α
  | [] => st
  | (lb, rb) :: rest =>
    if st.halted then st
    else
      let M := getIntervals S lb rb
      let st1 := alg2Reclassify st lb rb M
      let st2 := alg2EnqueueList st1 M
      alg2ProcessList S st2 rest

/-- One complete outer-loop iteration `k` of Algorithm 2 (lines 8–47, `main.tex:1082-1143`). -/
def alg2Iter (S : List α) (k : ℕ) (st : Alg2State α) : Alg2State α :=
  let oldItems := (alphabetList S).flatMap st.Q
  let st1 := alg2Phase1 S st
  let st2 := alg2ProcessList S { st1 with Q := fun _ => [] } oldItems
  if st2.halted then
    { st2 with termLevel := k }
  else
    let st3 := { st2 with termLevel := k }
    if st3.m < st3.mStar then
      { st3 with kStar := k, mStar := st3.m, extBuf := [] }
    else
      st3

/-- State of Algorithm 2 after outer-loop iterations `1, …, k` (starting from `mStarInit`). -/
def alg2RunUpToFrom (S : List α) (mStarInit : ℕ) : ℕ → Alg2State α
  | 0 => alg2InitFrom S mStarInit
  | k + 1 =>
    let st := alg2RunUpToFrom S mStarInit k
    if st.halted then st else alg2Iter S (k + 1) st

/-- Final state of Algorithm 2 starting from `mStarInit`. -/
def alg2RunFrom (S : List α) (mStarInit : ℕ) : Alg2State α :=
  alg2RunUpToFrom S mStarInit (S.length - 1)

/-- Final state of literal Algorithm 2 (`mStarInit = |S|`). -/
def alg2Run (S : List α) : Alg2State α :=
  alg2RunFrom S S.length

/-- Optimal order `k*` returned by Algorithm 2 (`alg:edgemin-fm`). -/
def alg2Order (S : List α) : ℕ :=
  (alg2Run S).kStar

/-- Post-processing step retaining node boundaries (`main.tex:1166-1169`): clears all markings in
`B` recorded in `extBuf`. -/
def alg2RetainBounds (st : Alg2State α) (p : ℕ) : Bool :=
  if p ∈ st.extBuf then false else st.B p

/-! ## Lexicographic queue and sibling-chain lemmas -/

/-- Sorted list of sibling nodes at level `k` whose first symbol is `c`. -/
def rtSibLevelByChar (S : List α) (k : ℕ) (c : α) : List (List α) :=
  ((rtLevel S k).filter fun u => rtHasSiblings S u ∧ u.head? = some c).sort (· ≤ ·)

/-- Sorted list of all sibling nodes at level `k`. -/
def rtSibLevel (S : List α) (k : ℕ) : List (List α) :=
  ((rtLevel S k).filter fun u => rtHasSiblings S u).sort (· ≤ ·)

/-- `rtSibLevel S k` is strictly increasing. -/
theorem rtSibLevel_pairwise_lt (S : List α) (k : ℕ) : (rtSibLevel S k).Pairwise (· < ·) :=
  ((Finset.pairwise_sort _ (· ≤ ·)).and (Finset.sort_nodup _ (· ≤ ·))).imp fun h =>
    lt_of_le_of_ne h.1 h.2

/-- Concatenating `rtSibLevelByChar S k c` over `c ∈ alphabetList S` gives `rtSibLevel S k`. -/
theorem flatMap_rtSibLevelByChar {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) :
    (alphabetList S).flatMap (rtSibLevelByChar S k) = rtSibLevel S k := by
  have hmem_c : ∀ u ∈ rtLevel S k, ∃ c ∈ alphabetList S, u.head? = some c := by
    intro u hu
    have hlen : u.length = k := length_of_mem_rtLevel hkn hu
    cases hu_eq : u with
    | nil => simp [hu_eq] at hlen; omega
    | cons c rest =>
      obtain ⟨r, hr, htake⟩ := mem_rtLevel_iff.mp hu
      have hc_r : c ∈ r := by
        have h1 : c ∈ r.take k := by rw [htake, hu_eq]; exact List.mem_cons_self
        exact List.mem_of_mem_take h1
      obtain ⟨i, _, hi⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
      rw [← hi] at hc_r
      exact ⟨c, mem_alphabetList_iff.mpr (List.mem_rotate.mp hc_r), rfl⟩
  have hpair_flat : ((alphabetList S).flatMap (rtSibLevelByChar S k)).Pairwise (· ≤ ·) := by
    have hgen : ∀ l : List α, l.Pairwise (· < ·) →
        (l.flatMap (rtSibLevelByChar S k)).Pairwise (· ≤ ·) := by
      intro l hpw
      induction l with
      | nil => simp
      | cons c rest ih =>
        rw [List.pairwise_cons] at hpw
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨Finset.pairwise_sort _ (· ≤ ·), ih hpw.2, fun u hu v hv => ?_⟩
        simp only [rtSibLevelByChar, Finset.mem_sort, Finset.mem_filter] at hu
        rw [List.mem_flatMap] at hv
        obtain ⟨d, hd, hv'⟩ := hv
        simp only [rtSibLevelByChar, Finset.mem_sort, Finset.mem_filter] at hv'
        have hcd : c < d := hpw.1 d hd
        cases hu_eq : u with
        | nil => simp [hu_eq] at hu
        | cons a u' =>
          cases hv_eq : v with
          | nil => simp [hv_eq] at hv'
          | cons b v' =>
            simp only [hu_eq, List.head?_cons, Option.some.injEq] at hu
            simp only [hv_eq, List.head?_cons, Option.some.injEq] at hv'
            rw [hu.2.2, hv'.2.2]
            exact le_of_lt (List.Lex.rel hcd)
    exact hgen (alphabetList S) (alphabetList_pairwise_lt S)
  have hnd_flat : ((alphabetList S).flatMap (rtSibLevelByChar S k)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => Finset.sort_nodup _ (· ≤ ·), ?_⟩
    exact (alphabetList_nodup S).imp fun hne =>
      List.disjoint_left.mpr fun u hu₁ hu₂ => by
        simp only [rtSibLevelByChar, Finset.mem_sort, Finset.mem_filter] at hu₁ hu₂
        exact hne (Option.some.inj (hu₁.2.2.symm.trans hu₂.2.2))
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) hpair_flat (Finset.pairwise_sort _ (· ≤ ·))
  rw [List.perm_ext_iff_of_nodup hnd_flat (Finset.sort_nodup _ (· ≤ ·))]
  intro u
  simp only [List.mem_flatMap, rtSibLevelByChar, Finset.mem_sort, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hu, hsib, _⟩; exact ⟨hu, hsib⟩
  · rintro ⟨hu, hsib⟩
    obtain ⟨c, hc, hhd⟩ := hmem_c u hu
    exact ⟨c, hc, hu, hsib, hhd⟩

/-- A node `u` is the leftmost child of its parent iff `u ≤ w` for all siblings `w`. -/
def rtIsLeftmostSibling (S : List α) (u : List α) : Prop :=
  ∀ w ∈ rtChildren S (rtParent u), u ≤ w

/-- Characterization of `rtIsLeftmostSibling`. -/
theorem rtIsLeftmostSibling_iff (S : List α) (u : List α) :
    rtIsLeftmostSibling S u ↔ ∀ w ∈ rtChildren S (rtParent u), u ≤ w := Iff.rfl

/-- Consecutive elements in any suffix-closed strictly increasing list of level-`k` sibling nodes
either share the same parent (when the first has a right sibling) or start a new sibling group
(when the first is rightmost). -/
private theorem rtSibLevel_chain {S : List α} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ S.length)
    {u v : List α} {rest : List (List α)}
    (hl_sub : ∀ w ∈ u :: v :: rest, w ∈ rtLevel S k ∧ rtHasSiblings S w)
    (hl_lt : (u :: v :: rest).Pairwise (· < ·))
    (hl_closed : ∀ x ∈ u :: v :: rest, ∀ w ∈ rtLevel S k, rtHasSiblings S w → x < w →
      w ∈ u :: v :: rest) :
    (rtHasRightSibling S u → rtParent v = rtParent u ∧ ¬ rtIsLeftmostSibling S v) ∧
    (¬ rtHasRightSibling S u → rtIsLeftmostSibling S v) := by
  rw [List.pairwise_cons] at hl_lt
  have huv : u < v := hl_lt.1 v List.mem_cons_self
  have hu_lvl : u ∈ rtLevel S k := (hl_sub u List.mem_cons_self).1
  have hv_lvl : v ∈ rtLevel S k := (hl_sub v (List.mem_cons_of_mem u List.mem_cons_self)).1
  have hk_eq : (k - 1) + 1 = k := by omega
  have hu_ch : u ∈ rtChildren S (rtParent u) :=
    mem_rtChildren_rtParent (by omega) (hk_eq.symm ▸ hu_lvl)
  have hv_ch : v ∈ rtChildren S (rtParent v) :=
    mem_rtChildren_rtParent (by omega) (hk_eq.symm ▸ hv_lvl)
  have hpar_le : rtParent u ≤ rtParent v := by
    by_contra hgt
    push Not at hgt
    have hrb := rtRb_lt_rtLb_of_lt (by omega)
      (rtParent_mem_rtLevel (by omega) (hk_eq.symm ▸ hv_lvl))
      (rtParent_mem_rtLevel (by omega) (hk_eq.symm ▸ hu_lvl)) hgt
    have h1 := rtInterval_subset_of_prefix
      (mem_rtNodes_of_mem_rtLevel hkn hu_lvl) (rtParent_prefix u)
    have h2 := rtInterval_subset_of_prefix
      (mem_rtNodes_of_mem_rtLevel hkn hv_lvl) (rtParent_prefix v)
    have h3 := rtRb_lt_rtLb_of_lt hkn hu_lvl hv_lvl huv
    have h4 := rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel hkn hu_lvl)
    have h5 := rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel hkn hv_lvl)
    omega
  constructor
  · intro hrs
    obtain ⟨w, hw_ch, huw⟩ := (rtHasRightSibling_iff S u).mp hrs
    have hw_lvl : w ∈ rtLevel S k := by
      have hm := (mem_rtChildren_iff.mp hw_ch).1
      rw [length_rtParent, length_of_mem_rtLevel hkn hu_lvl, hk_eq] at hm; exact hm
    have hw_par : rtParent w = rtParent u :=
      rtParent_of_mem_rtChildren (S := S)
        (by rw [length_rtParent, length_of_mem_rtLevel hkn hu_lvl]; omega) hw_ch
    have hw_sib : rtHasSiblings S w := by
      rw [rtHasSiblings_iff, hw_par]
      exact (rtHasSiblings_iff S u).mp (hl_sub u List.mem_cons_self).2
    have hw_mem : w ∈ u :: v :: rest := hl_closed u List.mem_cons_self w hw_lvl hw_sib huw
    have hw_in_vr : w ∈ v :: rest := (List.mem_cons.mp hw_mem).resolve_left (ne_of_gt huw)
    have hvw : v ≤ w := by
      rcases List.mem_cons.mp hw_in_vr with rfl | hwr
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hl_lt.2).1 w hwr)
    have hpar_vw : rtParent v ≤ rtParent u := by
      rcases eq_or_lt_of_le hvw with rfl | hvltw
      · exact le_of_eq hw_par
      · by_contra hgt
        push Not at hgt
        have hrb := rtRb_lt_rtLb_of_lt (by omega)
          (rtParent_mem_rtLevel (by omega) (hk_eq.symm ▸ hu_lvl))
          (rtParent_mem_rtLevel (by omega) (hk_eq.symm ▸ hv_lvl)) hgt
        have h1 := rtInterval_subset_of_prefix
          (mem_rtNodes_of_mem_rtLevel hkn hw_lvl) (rtParent_prefix w)
        have h2 := rtInterval_subset_of_prefix
          (mem_rtNodes_of_mem_rtLevel hkn hv_lvl) (rtParent_prefix v)
        have h3 := rtRb_lt_rtLb_of_lt hkn hv_lvl hw_lvl hvltw
        have h4 := rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel hkn hv_lvl)
        have h5 := rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel hkn hw_lvl)
        rw [hw_par] at h1
        omega
    have hpar_eq : rtParent v = rtParent u := le_antisymm hpar_vw hpar_le
    refine ⟨hpar_eq, fun hlm => ?_⟩
    have hvu : v ≤ u := (rtIsLeftmostSibling_iff S v).mp hlm u (hpar_eq.symm ▸ hu_ch)
    exact not_lt_of_ge hvu huv
  · intro hnrs
    have hpar_ne : rtParent u ≠ rtParent v := fun heq =>
      hnrs ((rtHasRightSibling_iff S u).mpr ⟨v, heq ▸ hv_ch, huv⟩)
    have hpar_lt : rtParent u < rtParent v := lt_of_le_of_ne hpar_le hpar_ne
    rw [rtIsLeftmostSibling_iff]
    intro w hw_ch
    have hw_lvl : w ∈ rtLevel S k := by
      have hm := (mem_rtChildren_iff.mp hw_ch).1
      rw [length_rtParent, length_of_mem_rtLevel hkn hv_lvl, hk_eq] at hm; exact hm
    have hw_par : rtParent w = rtParent v :=
      rtParent_of_mem_rtChildren (S := S)
        (by rw [length_rtParent, length_of_mem_rtLevel hkn hv_lvl]; omega) hw_ch
    have hw_sib : rtHasSiblings S w := by
      rw [rtHasSiblings_iff, hw_par]
      exact (rtHasSiblings_iff S v).mp (hl_sub v (List.mem_cons_of_mem u List.mem_cons_self)).2
    have hu_lt_w : u < w := by
      by_contra hle
      push Not at hle
      have hrb_par := rtRb_lt_rtLb_of_lt (by omega)
        (rtParent_mem_rtLevel (by omega) (hk_eq.symm ▸ hu_lvl))
        (rtParent_mem_rtLevel (by omega) (hk_eq.symm ▸ hv_lvl)) hpar_lt
      have h1 := rtInterval_subset_of_prefix
        (mem_rtNodes_of_mem_rtLevel hkn hu_lvl) (rtParent_prefix u)
      have h2 := rtInterval_subset_of_prefix
        (mem_rtNodes_of_mem_rtLevel hkn hw_lvl) (rtParent_prefix w)
      have h4 := rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel hkn hu_lvl)
      have h5 := rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel hkn hw_lvl)
      rw [hw_par] at h2
      rcases eq_or_lt_of_le hle with rfl | hwu
      · omega
      · have h3 := rtRb_lt_rtLb_of_lt hkn hw_lvl hu_lvl hwu; omega
    have hw_mem := hl_closed u List.mem_cons_self w hw_lvl hw_sib hu_lt_w
    have hw_vr : w ∈ v :: rest := (List.mem_cons.mp hw_mem).resolve_left (ne_of_gt hu_lt_w)
    rcases List.mem_cons.mp hw_vr with rfl | hwr
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hl_lt.2).1 w hwr)

/-! ## Phase 1 and Phase 2 specifications for Algorithm 2 -/

/-- Precondition on `st.last` during Phase 1 of Algorithm 2 over a suffix `l` of `rtSibLevel`. -/
def Alg2LastInv (S : List α) (st : Alg2State α) : List (List α) → Prop
  | [] => st.last = none
  | u :: _ =>
    (st.last = none ∧ rtIsLeftmostSibling S u) ∨
    (st.last = some (rtLb S (rtParent u)) ∧ ¬ rtIsLeftmostSibling S u)

/-- `Alg2LastInv` on an empty list is `st.last = none`. -/
@[simp]
theorem alg2LastInv_nil (S : List α) (st : Alg2State α) :
    Alg2LastInv S st [] ↔ st.last = none := by rfl

/-- `Alg2LastInv` on a cons list. -/
theorem alg2LastInv_cons (S : List α) (st : Alg2State α) (u : List α) (rest : List (List α)) :
    Alg2LastInv S st (u :: rest) ↔
      (st.last = none ∧ rtIsLeftmostSibling S u) ∨
      (st.last = some (rtLb S (rtParent u)) ∧ ¬ rtIsLeftmostSibling S u) := by rfl

/-- Exact effect of `alg2ReverseList` over a suffix-closed strictly increasing list of level-`k`
sibling nodes (`main.tex:1042-1055, 1086-1103`). -/
theorem alg2ReverseList_spec {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) (st : Alg2State α) (l : List (List α))
    (hl_sub : ∀ u ∈ l, u ∈ rtLevel S k ∧ rtHasSiblings S u)
    (hl_lt : l.Pairwise (· < ·))
    (hl_closed : ∀ u ∈ l, ∀ w ∈ rtLevel S k, rtHasSiblings S w → u < w → w ∈ l)
    (hB_on : ∀ u ∈ l, st.B (rtRb S u + 1) = levelBoundBitvec S (k - 1) (rtRb S u + 1))
    (hbuf_nd : st.extBuf.Nodup) (hbuf_B : ∀ p ∈ st.extBuf, st.B p = true)
    (hlast : Alg2LastInv S st l) :
    let st' := alg2ReverseList st (l.map fun u => (rtLb S u, rtRb S u))
    st'.nT = st.nT ∧ st'.kStar = st.kStar ∧ st'.mStar = st.mStar ∧
    st'.fusible = st.fusible ∧ st'.Q = st.Q ∧ st'.generatedIntervals = st.generatedIntervals ∧
    st'.halted = st.halted ∧ st'.termLevel = st.termLevel ∧
    st'.last = none ∧
    st'.extBuf.Nodup ∧ (∀ p ∈ st'.extBuf, st'.B p = true) ∧
    (∀ p, st'.B p = true ↔ st.B p = true ∨ ∃ u ∈ l, rtHasRightSibling S u ∧ rtRb S u + 1 = p) ∧
    (∀ p, p ∈ st'.extBuf ↔ p ∈ st.extBuf ∨ ∃ u ∈ l, rtHasRightSibling S u ∧ rtRb S u + 1 = p) ∧
    (∀ p, alg2RetainBounds st' p = alg2RetainBounds st p) ∧
    st'.m = st.m + ∑ u ∈ l.toFinset.filter
        (fun u => ¬ rtHasRightSibling S u ∧ st.F (rtRb S u) = true),
        (rtSize S (rtParent u) - 1) ∧
    (∀ p, st'.F p = if ∃ u ∈ l, ¬ rtHasRightSibling S u ∧ rtRb S u = p then false else st.F p) := by
  have hk_eq : (k - 1) + 1 = k := by omega
  induction l generalizing st with
  | nil =>
    rw [List.map_nil, alg2ReverseList]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlast, hbuf_nd, hbuf_B,
      fun _ => by simp, fun _ => by simp, fun _ => rfl, by simp, fun _ => by simp⟩
  | cons u rest ih =>
    rw [List.pairwise_cons] at hl_lt
    have hu_lvl : u ∈ rtLevel S k := (hl_sub u List.mem_cons_self).1
    have hu_sib : rtHasSiblings S u := (hl_sub u List.mem_cons_self).2
    have hu_nd : u ∉ rest := fun h => lt_irrefl u (hl_lt.1 u h)
    have hrest_sub : ∀ w ∈ rest, w ∈ rtLevel S k ∧ rtHasSiblings S w :=
      fun w hw => hl_sub w (List.mem_cons_of_mem u hw)
    have hrest_closed : ∀ x ∈ rest, ∀ w ∈ rtLevel S k, rtHasSiblings S w → x < w → w ∈ rest := by
      intro x hx w hw hsib hxw
      have hux : u < x := hl_lt.1 x hx
      have hmem := hl_closed x (List.mem_cons_of_mem u hx) w hw hsib hxw
      exact (List.mem_cons.mp hmem).resolve_left (ne_of_gt (lt_trans hux hxw))
    have hrb_ne : ∀ w ∈ rest, rtRb S w ≠ rtRb S u := fun w hw heq =>
      hu_nd ((rtRb_injOn_rtLevel hkn (hrest_sub w hw).1 hu_lvl heq) ▸ hw)
    have hBu_eq : st.B (rtRb S u + 1) = levelBoundBitvec S (k - 1) (rtRb S u + 1) :=
      hB_on u List.mem_cons_self
    have hBu_iff : st.B (rtRb S u + 1) = true ↔ ¬ rtHasRightSibling S u := by
      rw [hBu_eq, ← levelBoundBitvec_rightmost_iff hS (by omega) (hk_eq.symm ▸ hu_lvl),
        rtHasRightSibling_iff_not_rightmost, not_not]
    let st1 := alg2ReverseStep st (rtLb S u, rtRb S u)
    have hstep : alg2ReverseList st ((u :: rest).map fun u => (rtLb S u, rtRb S u)) =
        alg2ReverseList st1 (rest.map fun u => (rtLb S u, rtRb S u)) := rfl
    rw [hstep]
    have hB_rest : ∀ w ∈ rest,
        st1.B (rtRb S w + 1) = levelBoundBitvec S (k - 1) (rtRb S w + 1) := by
      intro w hw
      have hne : rtRb S w + 1 ≠ rtRb S u + 1 := fun h => hrb_ne w hw (by omega)
      by_cases hbu : st.B (rtRb S u + 1) = true
      · have hst1_B : st1.B = st.B := by
          dsimp only [st1, alg2ReverseStep]; simp only [hbu, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]; split_ifs <;> rfl
        rw [hst1_B]; exact hB_on w (List.mem_cons_of_mem u hw)
      · have hbf : st.B (rtRb S u + 1) = false := Bool.eq_false_iff.mpr hbu
        have hst1_B : st1.B = Function.update st.B (rtRb S u + 1) true := by
          simp [st1, alg2ReverseStep, hbf]
        rw [hst1_B, Function.update_of_ne hne]
        exact hB_on w (List.mem_cons_of_mem u hw)
    have hlast1 : Alg2LastInv S st1 rest := by
      cases rest with
      | nil =>
        rw [alg2LastInv_nil]
        have hnrs : ¬ rtHasRightSibling S u := by
          intro hrs
          obtain ⟨w, hw_ch, huw⟩ := (rtHasRightSibling_iff S u).mp hrs
          have hw_lvl : w ∈ rtLevel S k := by
            have hm := (mem_rtChildren_iff.mp hw_ch).1
            rw [length_rtParent, length_of_mem_rtLevel hkn hu_lvl, hk_eq] at hm; exact hm
          have hw_par : rtParent w = rtParent u :=
            rtParent_of_mem_rtChildren (S := S)
              (by rw [length_rtParent, length_of_mem_rtLevel hkn hu_lvl]; omega) hw_ch
          have hw_sib : rtHasSiblings S w := by
            rw [rtHasSiblings_iff, hw_par]; exact (rtHasSiblings_iff S u).mp hu_sib
          have hw_mem := hl_closed u List.mem_cons_self w hw_lvl hw_sib huw
          rw [List.mem_singleton] at hw_mem
          exact ne_of_gt huw hw_mem
        have hbu : st.B (rtRb S u + 1) = true := hBu_iff.mpr hnrs
        simp [st1, alg2ReverseStep, hbu]
      | cons v rest' =>
        rw [alg2LastInv_cons]
        have hch := rtSibLevel_chain hk1 hkn hl_sub (List.pairwise_cons.mpr hl_lt) hl_closed
        by_cases hrs : rtHasRightSibling S u
        · have hbf : st.B (rtRb S u + 1) = false :=
            Bool.eq_false_iff.mpr fun h => (hBu_iff.mp h) hrs
          obtain ⟨hpar_eq, hnot_lm⟩ := hch.1 hrs
          right
          refine ⟨?_, hnot_lm⟩
          dsimp only [st1, alg2ReverseStep]
          simp only [hbf, Bool.not_false, ↓reduceIte]
          rcases (alg2LastInv_cons S st u (v :: rest')).mp hlast with ⟨hln, hlm⟩ | ⟨hls, _⟩
          · simp only [hln, Option.isNone_none, ↓reduceIte, hpar_eq,
              (rtIsLeftmostSibling_iff_rtLb_eq (by omega) (hk_eq.symm ▸ hu_lvl)).mp hlm]
          · simp only [hls, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hpar_eq]
        · have hbu : st.B (rtRb S u + 1) = true := hBu_iff.mpr hrs
          left
          exact ⟨by simp [st1, alg2ReverseStep, hbu], hch.2 hrs⟩
    have hst1_props :
        st1.nT = st.nT ∧ st1.kStar = st.kStar ∧ st1.mStar = st.mStar ∧
        st1.fusible = st.fusible ∧ st1.Q = st.Q ∧
        st1.generatedIntervals = st.generatedIntervals ∧
        st1.halted = st.halted ∧ st1.termLevel = st.termLevel ∧
        st1.extBuf.Nodup ∧ (∀ p ∈ st1.extBuf, st1.B p = true) ∧
        (∀ p, st1.B p = true ↔ st.B p = true ∨ (rtHasRightSibling S u ∧ rtRb S u + 1 = p)) ∧
        (∀ p, p ∈ st1.extBuf ↔ p ∈ st.extBuf ∨ (rtHasRightSibling S u ∧ rtRb S u + 1 = p)) ∧
        (∀ p, alg2RetainBounds st1 p = alg2RetainBounds st p) ∧
        st1.m = st.m + (if ¬ rtHasRightSibling S u ∧ st.F (rtRb S u) = true then
            rtSize S (rtParent u) - 1 else 0) ∧
        (∀ p, st1.F p = if ¬ rtHasRightSibling S u ∧ rtRb S u = p then false else st.F p) := by
      by_cases hrs : rtHasRightSibling S u
      · have hbf : st.B (rtRb S u + 1) = false := Bool.eq_false_iff.mpr fun h => (hBu_iff.mp h) hrs
        have hnot_buf : rtRb S u + 1 ∉ st.extBuf := fun h => by
          have := hbuf_B _ h; rw [hbf] at this; simp at this
        have hst1_eq : st1 = { st with
            B := Function.update st.B (rtRb S u + 1) true
            extBuf := (rtRb S u + 1) :: st.extBuf
            last := if st.last.isNone then some (rtLb S u) else st.last } := by
          simp [st1, alg2ReverseStep, hbf]
        rw [hst1_eq]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.nodup_cons.mpr ⟨hnot_buf, hbuf_nd⟩,
          fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp
            · by_cases hpeq : p = rtRb S u + 1
              · simp [hpeq]
              · simp [Function.update_of_ne hpeq, hbuf_B p hp'],
          fun p => by
            by_cases hpeq : rtRb S u + 1 = p
            · subst hpeq; simp [hrs]
            · simp [Function.update_of_ne (Ne.symm hpeq), hpeq],
          fun p => by simp [hrs, eq_comm, or_comm],
          fun p => by
            unfold alg2RetainBounds
            by_cases hpeq : p = rtRb S u + 1
            · subst hpeq; simp [hbf, hnot_buf]
            · simp [hpeq],
          by simp [hrs], fun p => by simp [hrs]⟩
      · have hbu : st.B (rtRb S u + 1) = true := hBu_iff.mpr hrs
        have hrm : rtIsRightmostSibling S u :=
          not_not.mp ((rtHasRightSibling_iff_not_rightmost (S := S) (v := u)).not.mp hrs)
        have hnot_lm : ¬ rtIsLeftmostSibling S u := by
          intro hlm
          have hcard : 1 < (rtChildren S (rtParent u)).card := (rtHasSiblings_iff S u).mp hu_sib
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
          have ha1 := (rtIsLeftmostSibling_iff S u).mp hlm a ha
          have ha2 := (rtIsRightmostSibling_iff S u).mp hrm a ha
          have hb1 := (rtIsLeftmostSibling_iff S u).mp hlm b hb
          have hb2 := (rtIsRightmostSibling_iff S u).mp hrm b hb
          exact hab ((le_antisymm ha2 ha1).trans (le_antisymm hb2 hb1).symm)
        have hlast_eq : st.last = some (rtLb S (rtParent u)) := by
          rcases (alg2LastInv_cons S st u rest).mp hlast with ⟨_, hlm⟩ | ⟨hls, _⟩
          · exact absurd hlm hnot_lm
          · exact hls
        have hrb_par : rtRb S u = rtRb S (rtParent u) :=
          (rtIsRightmostSibling_iff_rtRb_eq (by omega) (hk_eq.symm ▸ hu_lvl)).mp hrm
        have hparN : rtParent u ∈ rtNodes S :=
          mem_rtNodes_of_mem_rtLevel (by omega)
            (rtParent_mem_rtLevel (by omega) (hk_eq.symm ▸ hu_lvl))
        have hdiff : rtRb S u - st.last.getD (rtLb S u) = rtSize S (rtParent u) - 1 := by
          rw [hlast_eq, Option.getD_some, hrb_par, rtSize_eq_rtRb_sub_rtLb_add_one hparN]; omega
        by_cases hfu : st.F (rtRb S u) = true
        · have hst1_eq : st1 = { st with
              m := st.m + (rtSize S (rtParent u) - 1)
              F := Function.update st.F (rtRb S u) false
              last := none } := by
            simp [st1, alg2ReverseStep, hbu, hfu, hdiff]
          rw [hst1_eq]
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbuf_nd, hbuf_B,
            fun p => by simp [hrs], fun p => by simp [hrs], fun p => rfl,
            by simp [hrs, hfu], fun p => by
              by_cases hpeq : rtRb S u = p
              · subst hpeq; simp [hrs]
              · simp [hrs, hpeq, Function.update_of_ne (Ne.symm hpeq)]⟩
        · have hff : st.F (rtRb S u) = false := Bool.eq_false_iff.mpr hfu
          have hst1_eq : st1 = { st with last := none } := by
            simp [st1, alg2ReverseStep, hbu, hff]
          rw [hst1_eq]
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbuf_nd, hbuf_B,
            fun p => by simp [hrs], fun p => by simp [hrs], fun p => rfl,
            by simp [hrs, hff], fun p => by
              by_cases hpeq : rtRb S u = p
              · subst hpeq; simp [hrs, hff]
              · simp [hrs, hpeq]⟩
    have hih := ih st1 hrest_sub hl_lt.2 hrest_closed hB_rest
      hst1_props.2.2.2.2.2.2.2.2.1 hst1_props.2.2.2.2.2.2.2.2.2.1 hlast1
    have hF_rest : ∀ w ∈ rest, st1.F (rtRb S w) = st.F (rtRb S w) := by
      intro w hw
      rw [hst1_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (rtRb S w)]
      simp [Ne.symm (hrb_ne w hw)]
    have hfilt_eq : rest.toFinset.filter
        (fun w => ¬ rtHasRightSibling S w ∧ st1.F (rtRb S w) = true) =
        rest.toFinset.filter (fun w => ¬ rtHasRightSibling S w ∧ st.F (rtRb S w) = true) := by
      ext w; simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun ⟨hw, h1, h2⟩ => ⟨hw, h1, by rwa [← hF_rest w hw]⟩,
        fun ⟨hw, h1, h2⟩ => ⟨hw, h1, by rwa [hF_rest w hw]⟩⟩
    refine ⟨hih.1.trans hst1_props.1, hih.2.1.trans hst1_props.2.1,
      hih.2.2.1.trans hst1_props.2.2.1, hih.2.2.2.1.trans hst1_props.2.2.2.1,
      hih.2.2.2.2.1.trans hst1_props.2.2.2.2.1, hih.2.2.2.2.2.1.trans hst1_props.2.2.2.2.2.1,
      hih.2.2.2.2.2.2.1.trans hst1_props.2.2.2.2.2.2.1,
      hih.2.2.2.2.2.2.2.1.trans hst1_props.2.2.2.2.2.2.2.1,
      hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.1,
      fun p => by
        rw [hih.2.2.2.2.2.2.2.2.2.2.2.1 p, hst1_props.2.2.2.2.2.2.2.2.2.2.1 p]
        constructor
        · rintro ((h | ⟨h1, h2⟩) | ⟨w, hw, h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u, List.mem_cons_self, h1, h2⟩
          · exact Or.inr ⟨w, List.mem_cons_of_mem u hw, h1, h2⟩
        · rintro (h | ⟨w, hw, h1, h2⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact Or.inl (Or.inr ⟨h1, h2⟩)
            · exact Or.inr ⟨w, hw', h1, h2⟩,
      fun p => by
        rw [hih.2.2.2.2.2.2.2.2.2.2.2.2.1 p, hst1_props.2.2.2.2.2.2.2.2.2.2.2.1 p]
        constructor
        · rintro ((h | ⟨h1, h2⟩) | ⟨w, hw, h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u, List.mem_cons_self, h1, h2⟩
          · exact Or.inr ⟨w, List.mem_cons_of_mem u hw, h1, h2⟩
        · rintro (h | ⟨w, hw, h1, h2⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact Or.inl (Or.inr ⟨h1, h2⟩)
            · exact Or.inr ⟨w, hw', h1, h2⟩,
      fun p => (hih.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p).trans
        (hst1_props.2.2.2.2.2.2.2.2.2.2.2.2.1 p),
      ?_, ?_⟩
    · rw [hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hst1_props.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfilt_eq]
      have hu_not_fin : u ∉ rest.toFinset := by simpa using hu_nd
      by_cases hc : ¬ rtHasRightSibling S u ∧ st.F (rtRb S u) = true
      · have hins : (u :: rest).toFinset.filter
            (fun w => ¬ rtHasRightSibling S w ∧ st.F (rtRb S w) = true) =
            insert u (rest.toFinset.filter
              (fun w => ¬ rtHasRightSibling S w ∧ st.F (rtRb S w) = true)) := by
          ext w; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
          exact ⟨fun ⟨h, hp⟩ => h.elim Or.inl (fun hr => Or.inr ⟨hr, hp⟩),
            fun h => h.elim (fun hwu => ⟨Or.inl hwu, hwu ▸ hc⟩)
              (fun ⟨hr, hp⟩ => ⟨Or.inr hr, hp⟩)⟩
        rw [hins, Finset.sum_insert (fun h => hu_not_fin (Finset.mem_filter.mp h).1)]
        simp [hc]; omega
      · have hins : (u :: rest).toFinset.filter
            (fun w => ¬ rtHasRightSibling S w ∧ st.F (rtRb S w) = true) =
            rest.toFinset.filter (fun w => ¬ rtHasRightSibling S w ∧ st.F (rtRb S w) = true) := by
          ext w; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons]
          exact ⟨fun ⟨h, hp⟩ => ⟨h.resolve_left (fun hwu => hc (hwu ▸ hp)), hp⟩,
            fun ⟨hr, hp⟩ => ⟨Or.inr hr, hp⟩⟩
        rw [hins]; simp only [hc, ↓reduceIte]; omega
    · intro p
      rw [hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p, hst1_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p]
      by_cases hrest_p : ∃ w ∈ rest, ¬ rtHasRightSibling S w ∧ rtRb S w = p
      · have hcons_p : ∃ w ∈ u :: rest, ¬ rtHasRightSibling S w ∧ rtRb S w = p := by
          obtain ⟨w, hw, h⟩ := hrest_p; exact ⟨w, List.mem_cons_of_mem u hw, h⟩
        simp only [hrest_p, hcons_p, ↓reduceIte]
      · simp only [hrest_p, ↓reduceIte]
        by_cases hup : ¬ rtHasRightSibling S u ∧ rtRb S u = p
        · simp [hup]
        · have hcons_p : ¬ ∃ w ∈ u :: rest, ¬ rtHasRightSibling S w ∧ rtRb S w = p := by
            rintro ⟨w, hw, hwp⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hup hwp
            · exact hrest_p ⟨w, hw', hwp⟩
          simp only [hup, hcons_p, ↓reduceIte]

/-- Exact effect of `alg2Reclassify` on `u ∈ RT_k(S)` (`k < |S|`) when
`st.B = levelBoundBitvec S k`. -/
theorem alg2Reclassify_spec {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k < S.length) {u : List α} (hu : u ∈ rtLevel S k) (st : Alg2State α)
    (hB : ∀ p, st.B p = levelBoundBitvec S k p) :
    let st' := alg2Reclassify st (rtLb S u) (rtRb S u) (getIntervals S (rtLb S u) (rtRb S u))
    st'.B = st.B ∧ st'.nT = st.nT ∧ st'.kStar = st.kStar ∧ st'.mStar = st.mStar ∧
    st'.last = st.last ∧ st'.Q = st.Q ∧ st'.extBuf = st.extBuf ∧
    st'.generatedIntervals = st.generatedIntervals ∧ st'.halted = st.halted ∧
    st'.termLevel = st.termLevel ∧
    st'.m = st.m - (if ∃ c ∈ weinerChars S u,
        HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c) then
        rtSize S u - 1 else 0) ∧
    st'.fusible = st.fusible + (if ∃ c ∈ weinerChars S u,
        HasUniqueWeinerLink S u ∧ rtHasSiblings S (weinerTarget S u c) then
        rtSize S u - 1 else 0) ∧
    (∀ p, st'.F p = if rtRb S u = p ∧ HasUniqueWeinerLink S u then true else st.F p) := by
  have huN := mem_rtNodes_of_mem_rtLevel (by omega) hu
  have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu
  have hdiff : rtRb S u - rtLb S u = rtSize S u - 1 := by
    rw [rtSize_eq_rtRb_sub_rtLb_add_one huN]; omega
  dsimp only [alg2Reclassify]
  rw [getIntervals_eq_weinerChars hS huN (by omega)]
  cases hsort : (weinerChars S u).sort (· ≤ ·) with
  | nil =>
    have hnot_u : ¬ HasUniqueWeinerLink S u := fun h => by
      have h1 := (hasUniqueWeinerLink_iff S u).mp h
      rw [← Finset.length_sort (· ≤ ·), hsort] at h1; simp at h1
    simp [hnot_u]
  | cons c rest =>
    cases rest with
    | nil =>
      have hcard1 : (weinerChars S u).card = 1 := by
        rw [← Finset.length_sort (· ≤ ·), hsort]; rfl
      have huniq : HasUniqueWeinerLink S u := (hasUniqueWeinerLink_iff S u).mpr hcard1
      have hwl_eq : weinerChars S u = {c} := by
        ext d
        rw [← Finset.mem_sort (· ≤ ·), hsort, List.mem_singleton, Finset.mem_singleton]
      have hc : c ∈ weinerChars S u := by rw [hwl_eq]; exact Finset.mem_singleton_self c
      have hcu_lvl : c :: u ∈ rtLevel S (k + 1) := by
        have hvN := (mem_weinerChars_iff.mp hc).2
        rw [weinerTarget_of_lt (by omega)] at hvN
        simpa [hu_len] using mem_rtLevel_of_mem_rtNodes hvN
      have hwt : weinerTarget S u c = c :: u := weinerTarget_of_lt (by omega) c
      have hB_iff : (st.B (rtLb S (c :: u)) && st.B (rtRb S (c :: u) + 1)) = true ↔
          ¬ rtHasSiblings S (c :: u) := by
        rw [Bool.and_eq_true, hB, hB, levelBoundBitvec_no_siblings_iff hS hkn hcu_lvl]
      simp only [List.map_cons, List.map_nil]
      by_cases hsib : rtHasSiblings S (weinerTarget S u c)
      · have hB_f : (st.B (rtLb S (c :: u)) && st.B (rtRb S (c :: u) + 1)) = false :=
          Bool.eq_false_iff.mpr fun h => hB_iff.mp h (hwt ▸ hsib)
        have hnot_ns : ¬ ∃ d ∈ weinerChars S u,
            HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u d) := by
          rintro ⟨d, hd, _, hns⟩
          rw [hwl_eq, Finset.mem_singleton] at hd; subst hd; exact hns hsib
        have hex_s : ∃ d ∈ weinerChars S u,
            HasUniqueWeinerLink S u ∧ rtHasSiblings S (weinerTarget S u d) := ⟨c, hc, huniq, hsib⟩
        simp only [hB_f, Bool.false_eq_true, ↓reduceIte, hdiff, hnot_ns, hex_s, Nat.sub_zero,
          true_and]
        intro p; simp only [huniq, and_true]
        by_cases hp : rtRb S u = p
        · simp [hp]
        · simp [hp, Function.update_of_ne (Ne.symm hp)]
      · have hB_t : (st.B (rtLb S (c :: u)) && st.B (rtRb S (c :: u) + 1)) = true :=
          hB_iff.mpr (hwt ▸ hsib)
        have hnot_s : ¬ ∃ d ∈ weinerChars S u,
            HasUniqueWeinerLink S u ∧ rtHasSiblings S (weinerTarget S u d) := by
          rintro ⟨d, hd, _, hs⟩
          rw [hwl_eq, Finset.mem_singleton] at hd; subst hd; exact hsib hs
        have hex_ns : ∃ d ∈ weinerChars S u,
            HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u d) := ⟨c, hc, huniq, hsib⟩
        simp only [hB_t, ↓reduceIte, hdiff, hnot_s, hex_ns, Nat.add_zero, true_and]
        intro p; simp only [huniq, and_true]
        by_cases hp : rtRb S u = p
        · simp [hp]
        · simp [hp, Function.update_of_ne (Ne.symm hp)]
    | cons _ _ =>
      have hcard2 : 2 ≤ (weinerChars S u).card := by
        rw [← Finset.length_sort (· ≤ ·), hsort]; simp
      have hnot_u : ¬ HasUniqueWeinerLink S u := fun h => by
        have := (hasUniqueWeinerLink_iff S u).mp h; omega
      simp [hnot_u]

/-- Exact effect of `alg2EnqueueOne` on `(c, rtLb S (c :: u), rtRb S (c :: u))`. -/
theorem alg2EnqueueOne_spec {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k < S.length) {u : List α} (hu : u ∈ rtLevel S k)
    (st : Alg2State α) (G : Finset (List α)) {c : α} (hc : c ∈ weinerChars S u)
    (hB : ∀ p, st.B p = levelBoundBitvec S k p)
    (hfresh : weinerTarget S u c ∉ G) (hG_cnt : st.generatedIntervals = G.card)
    (hhalt0 : st.halted = false) (hnT_le : st.nT ≤ st.mStar)
    (hnT_m1 : st.nT = (rtLevel S 1).card + (G.filter fun v => rtHasRightSibling S v).card) :
    let v := weinerTarget S u c
    let st' := alg2EnqueueOne st (c, rtLb S (c :: u), rtRb S (c :: u))
    let G' := insert v G
    st'.B = st.B ∧ st'.F = st.F ∧ st'.m = st.m ∧ st'.kStar = st.kStar ∧ st'.mStar = st.mStar ∧
    st'.fusible = st.fusible ∧ st'.last = st.last ∧ st'.extBuf = st.extBuf ∧
    st'.termLevel = st.termLevel ∧
    st'.generatedIntervals = G'.card ∧
    st'.nT = (rtLevel S 1).card + (G'.filter fun w => rtHasRightSibling S w).card ∧
    (st'.halted = false → st'.nT ≤ st'.mStar ∧
      ∀ d, st'.Q d = if d = c ∧ rtHasSiblings S v then st.Q d ++ [(rtLb S v, rtRb S v)]
        else st.Q d) ∧
    (st'.halted = true → st'.mStar ≤ st'.nT ∧ st'.nT ≤ st'.mStar + 1) := by
  have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu
  have hwt : weinerTarget S u c = c :: u := weinerTarget_of_lt (by omega) c
  have hcu_lvl : c :: u ∈ rtLevel S (k + 1) := by
    have hvN := (mem_weinerChars_iff.mp hc).2
    rw [hwt] at hvN; simpa [hu_len] using mem_rtLevel_of_mem_rtNodes hvN
  let v := weinerTarget S u c
  have hcard_ins : (insert v G).card = G.card + 1 := Finset.card_insert_of_notMem hfresh
  have hfilt_pos (hrs : rtHasRightSibling S v) :
      ((insert v G).filter fun w => rtHasRightSibling S w).card =
        (G.filter fun w => rtHasRightSibling S w).card + 1 := by
    rw [show (insert v G).filter (fun w => rtHasRightSibling S w) =
        insert v (G.filter fun w => rtHasRightSibling S w) by
      ext w; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩),
        fun h => h.elim (fun hwv => ⟨Or.inl hwv, hwv ▸ hrs⟩)
          (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩]
    exact Finset.card_insert_of_notMem fun h => hfresh (Finset.mem_filter.mp h).1
  have hfilt_neg (hnrs : ¬ rtHasRightSibling S v) :
      ((insert v G).filter fun w => rtHasRightSibling S w).card =
        (G.filter fun w => rtHasRightSibling S w).card := by
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun hwv => hnrs (hwv ▸ h2)), h2⟩,
      fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
  have hB_sib : (!st.B (rtLb S (c :: u)) || !st.B (rtRb S (c :: u) + 1)) = true ↔
      rtHasSiblings S v := by
    have h1 := levelBoundBitvec_no_siblings_iff hS hkn hcu_lvl
    rw [← hwt] at h1
    rw [hB, hB]
    cases hbl : levelBoundBitvec S k (rtLb S (c :: u)) <;>
      cases hbr : levelBoundBitvec S k (rtRb S (c :: u) + 1)
    · simp only [Bool.not_false, Bool.or_self, true_iff]
      by_contra hns; have := (h1.mp hns).1; rw [hwt, hbl] at this; simp at this
    · simp only [Bool.not_false, Bool.true_or, true_iff]
      by_contra hns; have := (h1.mp hns).1; rw [hwt, hbl] at this; simp at this
    · simp only [Bool.not_true, Bool.not_false, Bool.false_or, true_iff]
      by_contra hns; have := (h1.mp hns).2; rw [hwt, hbr] at this; simp at this
    · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, false_iff]
      exact h1.mpr ⟨by rwa [hwt], by rwa [hwt]⟩
  have hB_rs : (!st.B (rtRb S (c :: u) + 1)) = true ↔ rtHasRightSibling S v := by
    rw [hB, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      ← levelBoundBitvec_rightmost_iff hS hkn hcu_lvl, ← hwt,
      ← rtHasRightSibling_iff_not_rightmost]
  dsimp only
  have hcard_ins' : (insert (weinerTarget S u c) G).card = G.card + 1 := hcard_ins
  by_cases hsib : rtHasSiblings S v
  · have h1 : (!st.B (rtLb S (c :: u)) || !st.B (rtRb S (c :: u) + 1)) = true := hB_sib.mpr hsib
    by_cases hrs : rtHasRightSibling S v
    · have h2 : (!st.B (rtRb S (c :: u) + 1)) = true := hB_rs.mpr hrs
      by_cases hge : st.nT + 1 ≥ st.mStar
      · have hst'_eq : alg2EnqueueOne st (c, rtLb S (c :: u), rtRb S (c :: u)) =
            { st with
              generatedIntervals := st.generatedIntervals + 1
              nT := st.nT + 1
              halted := true } := by
          dsimp only [alg2EnqueueOne]
          rw [h1]; simp only [↓reduceIte, h2, hge]
        rw [hst'_eq]; dsimp only
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega,
          by rw [hfilt_pos hrs]; omega, fun h => by simp at h, fun _ => by omega⟩
      · have hst'_eq : alg2EnqueueOne st (c, rtLb S (c :: u), rtRb S (c :: u)) =
            { st with
              generatedIntervals := st.generatedIntervals + 1
              nT := st.nT + 1
              Q := Function.update st.Q c
                (st.Q c ++ [(rtLb S (c :: u), rtRb S (c :: u))]) } := by
          dsimp only [alg2EnqueueOne]
          rw [h1]; simp only [↓reduceIte, h2, hge]
        rw [hst'_eq]; dsimp only
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega,
          by rw [hfilt_pos hrs]; omega, fun _ => ⟨by omega, fun d => ?_⟩,
          fun h => by rw [hhalt0] at h; simp at h⟩
        by_cases hdc : d = c
        · subst hdc
          have hsib' : rtHasSiblings S (d :: u) := hwt ▸ hsib
          simp [hwt, hsib']
        · simp [hdc]
    · have h2 : (!st.B (rtRb S (c :: u) + 1)) = false :=
        Bool.eq_false_iff.mpr fun h => hrs (hB_rs.mp h)
      have hst'_eq : alg2EnqueueOne st (c, rtLb S (c :: u), rtRb S (c :: u)) =
          { st with
            generatedIntervals := st.generatedIntervals + 1
            Q := Function.update st.Q c
              (st.Q c ++ [(rtLb S (c :: u), rtRb S (c :: u))]) } := by
        dsimp only [alg2EnqueueOne]
        rw [h1]; simp only [↓reduceIte, h2, Bool.false_eq_true]
      rw [hst'_eq]; dsimp only
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega,
        by rw [hfilt_neg hrs]; exact hnT_m1, fun _ => ⟨hnT_le, fun d => ?_⟩,
        fun h => by rw [hhalt0] at h; simp at h⟩
      by_cases hdc : d = c
      · subst hdc
        have hsib' : rtHasSiblings S (d :: u) := hwt ▸ hsib
        simp [hwt, hsib']
      · simp [hdc]
  · have h1 : (!st.B (rtLb S (c :: u)) || !st.B (rtRb S (c :: u) + 1)) = false :=
      Bool.eq_false_iff.mpr fun h => hsib (hB_sib.mp h)
    have hnrs : ¬ rtHasRightSibling S v := by
      intro hrs
      obtain ⟨w, hw, hlt⟩ := (rtHasRightSibling_iff S v).mp hrs
      have hv_ch := mem_rtChildren_rtParent (by omega) (hwt.symm ▸ hcu_lvl)
      have hsub : ({v, w} : Finset (List α)) ⊆ rtChildren S (rtParent v) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard : 2 ≤ (rtChildren S (rtParent v)).card := by
        calc 2 = ({v, w} : Finset (List α)).card := (Finset.card_pair hlt.ne).symm
          _ ≤ _ := Finset.card_le_card hsub
      exact hsib ((rtHasSiblings_iff S v).mpr (by omega))
    have hst'_eq : alg2EnqueueOne st (c, rtLb S (c :: u), rtRb S (c :: u)) =
        { st with generatedIntervals := st.generatedIntervals + 1 } := by
      dsimp only [alg2EnqueueOne]
      rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hst'_eq]; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega,
      by rw [hfilt_neg hnrs]; exact hnT_m1,
      fun _ => ⟨hnT_le, fun d => by simp [v, hsib]⟩,
      fun h => by rw [hhalt0] at h; simp at h⟩

/-- Exact effect of `alg2EnqueueList` over a duplicate-free list `cs ⊆ weinerChars S u`. -/
theorem alg2EnqueueList_spec {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k < S.length) {u : List α} (hu : u ∈ rtLevel S k)
    (st : Alg2State α) (G : Finset (List α)) (cs : List α)
    (hcs_nd : cs.Nodup) (hcs_wl : ∀ c ∈ cs, c ∈ weinerChars S u)
    (hB : ∀ p, st.B p = levelBoundBitvec S k p)
    (hfresh : ∀ c ∈ cs, weinerTarget S u c ∉ G) (hG_cnt : st.generatedIntervals = G.card)
    (hhalt0 : st.halted = false) (hnT_le : st.nT ≤ st.mStar)
    (hnT_m1 : st.nT = (rtLevel S 1).card + (G.filter fun v => rtHasRightSibling S v).card) :
    let st' := alg2EnqueueList st (cs.map fun c => (c, rtLb S (c :: u), rtRb S (c :: u)))
    ∃ G' : Finset (List α),
      st'.B = st.B ∧ st'.F = st.F ∧ st'.m = st.m ∧ st'.kStar = st.kStar ∧ st'.mStar = st.mStar ∧
      st'.fusible = st.fusible ∧ st'.last = st.last ∧ st'.extBuf = st.extBuf ∧
      st'.termLevel = st.termLevel ∧
      G ⊆ G' ∧ (∀ v ∈ G', v ∈ G ∨ ∃ c ∈ cs, v = weinerTarget S u c) ∧
      st'.generatedIntervals = G'.card ∧
      st'.nT = (rtLevel S 1).card + (G'.filter fun w => rtHasRightSibling S w).card ∧
      (st'.halted = false → st'.nT ≤ st'.mStar ∧
        G' = G ∪ (cs.map (weinerTarget S u)).toFinset ∧
        ∀ d, st'.Q d = if d ∈ cs ∧ rtHasSiblings S (weinerTarget S u d) then
            st.Q d ++ [(rtLb S (weinerTarget S u d), rtRb S (weinerTarget S u d))]
          else st.Q d) ∧
      (st'.halted = true → st'.mStar ≤ st'.nT ∧ st'.nT ≤ st'.mStar + 1) := by
  have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu
  have hwt_inj : Function.Injective (weinerTarget S u) := by
    intro c₁ c₂ h
    rw [weinerTarget_of_lt (by omega), weinerTarget_of_lt (by omega)] at h
    exact (List.cons.inj h).1
  induction cs generalizing st G with
  | nil =>
    rw [List.map_nil, alg2EnqueueList]
    refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Finset.Subset.refl _,
      fun _ h => Or.inl h, hG_cnt, hnT_m1,
      fun _ => ⟨hnT_le, by simp, fun d => by simp⟩,
      fun h => by simp [hhalt0] at h⟩
  | cons c rest ih =>
    rw [List.nodup_cons] at hcs_nd
    have hstep : alg2EnqueueList st
        ((c :: rest).map fun c => (c, rtLb S (c :: u), rtRb S (c :: u))) =
        alg2EnqueueList (alg2EnqueueOne st (c, rtLb S (c :: u), rtRb S (c :: u)))
          (rest.map fun c => (c, rtLb S (c :: u), rtRb S (c :: u))) := by
      simp [alg2EnqueueList, hhalt0]
    rw [hstep]
    let st1 := alg2EnqueueOne st (c, rtLb S (c :: u), rtRb S (c :: u))
    let G1 := insert (weinerTarget S u c) G
    have h1 := alg2EnqueueOne_spec hS hkn hu st G (hcs_wl c List.mem_cons_self) hB
      (hfresh c List.mem_cons_self) hG_cnt hhalt0 hnT_le hnT_m1
    by_cases hh1 : st1.halted = true
    · have hloop : alg2EnqueueList st1
          (rest.map fun c => (c, rtLb S (c :: u), rtRb S (c :: u))) = st1 := by
        cases rest <;> simp [alg2EnqueueList, hh1]
      rw [hloop]
      refine ⟨G1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1,
        Finset.subset_insert _ _,
        fun w hw => (Finset.mem_insert.mp hw).elim
          (fun h => Or.inr ⟨c, List.mem_cons_self, h⟩) Or.inl,
        h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1,
        fun h => by simp [hh1] at h,
        fun _ => h1.2.2.2.2.2.2.2.2.2.2.2.2 hh1⟩
    · have hnh1 : st1.halted = false := Bool.eq_false_iff.mpr hh1
      obtain ⟨hnT1, hQ1⟩ := h1.2.2.2.2.2.2.2.2.2.2.2.1 hnh1
      obtain ⟨G', hih⟩ := ih st1 G1 hcs_nd.2 (fun d hd => hcs_wl d (List.mem_cons_of_mem c hd))
        (fun p => by rw [h1.1, hB p])
        (fun d hd hmem => by
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · exact hcs_nd.1 (hwt_inj heq ▸ hd)
          · exact hfresh d (List.mem_cons_of_mem c hd) hmem')
        h1.2.2.2.2.2.2.2.2.2.1 hnh1 hnT1 h1.2.2.2.2.2.2.2.2.2.2.1
      refine ⟨G', hih.1.trans h1.1, hih.2.1.trans h1.2.1, hih.2.2.1.trans h1.2.2.1,
        hih.2.2.2.1.trans h1.2.2.2.1, hih.2.2.2.2.1.trans h1.2.2.2.2.1,
        hih.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, hih.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
        hih.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
        hih.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
        (Finset.subset_insert _ _).trans hih.2.2.2.2.2.2.2.2.2.1,
        fun w hw => (hih.2.2.2.2.2.2.2.2.2.2.1 w hw).elim
          (fun h => (Finset.mem_insert.mp h).elim
            (fun heq => Or.inr ⟨c, List.mem_cons_self, heq⟩) Or.inl)
          (fun ⟨d, hd, heq⟩ => Or.inr ⟨d, List.mem_cons_of_mem c hd, heq⟩),
        hih.2.2.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun hnh => ?_, hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      obtain ⟨r_nT, r_G, r_Q⟩ := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnh
      refine ⟨r_nT, ?_, fun d => ?_⟩
      · rw [r_G]; ext x; simp [G1, or_left_comm]
      · rw [r_Q d, hQ1 d]
        by_cases hdc : d = c
        · subst hdc
          have hd_not_rest : d ∉ rest := hcs_nd.1
          simp [hd_not_rest]
        · simp [hdc]

/-- Exact effect of `alg2ProcessList` on a duplicate-free list `l ⊆ RT_k(S)` (`k < |S|`). -/
theorem alg2ProcessList_spec {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k < S.length) (st : Alg2State α) (G : Finset (List α)) (l : List (List α))
    (hl_nd : l.Nodup) (hl_sub : ∀ u ∈ l, u ∈ rtLevel S k)
    (hB : ∀ p, st.B p = levelBoundBitvec S k p)
    (hfresh : ∀ u ∈ l, ∀ c ∈ weinerChars S u, weinerTarget S u c ∉ G)
    (hG_cnt : st.generatedIntervals = G.card)
    (hhalt0 : st.halted = false) (hnT_le : st.nT ≤ st.mStar)
    (hnT_m1 : st.nT = (rtLevel S 1).card + (G.filter fun v => rtHasRightSibling S v).card)
    (hm_ge : ∑ u ∈ l.toFinset.filter (fun u => ∃ c ∈ weinerChars S u,
        HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)),
        (rtSize S u - 1) ≤ st.m) :
    let st' := alg2ProcessList S st (l.map fun u => (rtLb S u, rtRb S u))
    ∃ G' : Finset (List α),
      st'.B = st.B ∧ st'.kStar = st.kStar ∧ st'.mStar = st.mStar ∧ st'.last = st.last ∧
      st'.extBuf = st.extBuf ∧ st'.termLevel = st.termLevel ∧
      G ⊆ G' ∧ (∀ v ∈ G', v ∈ G ∨ ∃ u ∈ l, ∃ c ∈ weinerChars S u, v = weinerTarget S u c) ∧
      st'.generatedIntervals = G'.card ∧
      st'.nT = (rtLevel S 1).card + (G'.filter fun v => rtHasRightSibling S v).card ∧
      (st'.halted = false →
        st'.nT ≤ st'.mStar ∧
        st'.m = st.m - ∑ u ∈ l.toFinset.filter (fun u => ∃ c ∈ weinerChars S u,
            HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)),
            (rtSize S u - 1) ∧
        st'.fusible = st.fusible + ∑ u ∈ l.toFinset.filter (fun u => ∃ c ∈ weinerChars S u,
            HasUniqueWeinerLink S u ∧ rtHasSiblings S (weinerTarget S u c)),
            (rtSize S u - 1) ∧
        (∀ p, st'.F p = if ∃ u ∈ l, rtRb S u = p ∧ HasUniqueWeinerLink S u then true else st.F p) ∧
        (∀ v, v ∈ G' ↔ v ∈ G ∨ ∃ u ∈ l, ∃ c ∈ weinerChars S u, v = weinerTarget S u c) ∧
        (∀ d, st'.Q d = st.Q d ++
          ((l.filter fun u =>
            decide (d ∈ weinerChars S u ∧ rtHasSiblings S (weinerTarget S u d))).map
            fun u => (rtLb S (weinerTarget S u d), rtRb S (weinerTarget S u d))))) ∧
      (st'.halted = true → st'.mStar ≤ st'.nT ∧ st'.nT ≤ st'.mStar + 1) := by
  induction l generalizing st G with
  | nil =>
    rw [List.map_nil, alg2ProcessList]
    refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, Finset.Subset.refl _, fun _ h => Or.inl h,
      hG_cnt, hnT_m1,
      fun _ => ⟨hnT_le, by simp, by simp, by simp, by simp, fun d => by simp⟩,
      fun h => by simp [hhalt0] at h⟩
  | cons u rest ih =>
    rw [List.nodup_cons] at hl_nd
    have hu_lvl : u ∈ rtLevel S k := hl_sub u List.mem_cons_self
    have huN := mem_rtNodes_of_mem_rtLevel (by omega) hu_lvl
    have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu_lvl
    have hrest_sub : ∀ w ∈ rest, w ∈ rtLevel S k := fun w hw => hl_sub w (List.mem_cons_of_mem u hw)
    have hstep : alg2ProcessList S st ((u :: rest).map fun u => (rtLb S u, rtRb S u)) =
        alg2ProcessList S (alg2EnqueueList
            (alg2Reclassify st (rtLb S u) (rtRb S u) (getIntervals S (rtLb S u) (rtRb S u)))
            (getIntervals S (rtLb S u) (rtRb S u)))
          (rest.map fun u => (rtLb S u, rtRb S u)) := by
      simp [alg2ProcessList, hhalt0]
    rw [hstep]
    let st1 := alg2Reclassify st (rtLb S u) (rtRb S u) (getIntervals S (rtLb S u) (rtRb S u))
    have hrec := alg2Reclassify_spec hS hkn hu_lvl st hB
    let cs := (weinerChars S u).sort (· ≤ ·)
    have hcs_nd : cs.Nodup := Finset.sort_nodup (weinerChars S u) (· ≤ ·)
    have hcs_wl : ∀ c ∈ cs, c ∈ weinerChars S u := fun c hc => (Finset.mem_sort (· ≤ ·)).mp hc
    have hget_eq : getIntervals S (rtLb S u) (rtRb S u) =
        cs.map fun c => (c, rtLb S (c :: u), rtRb S (c :: u)) :=
      getIntervals_eq_weinerChars hS huN (by omega)
    let st2 := alg2EnqueueList st1 (getIntervals S (rtLb S u) (rtRb S u))
    obtain ⟨G2, henq⟩ := alg2EnqueueList_spec hS hkn hu_lvl st1 G cs hcs_nd hcs_wl
      (fun p => by rw [hrec.1, hB p])
      (fun c hc => hfresh u List.mem_cons_self c (hcs_wl c hc))
      (hrec.2.2.2.2.2.2.2.1.trans hG_cnt)
      (hrec.2.2.2.2.2.2.2.2.1.trans hhalt0)
      (by rw [hrec.2.1, hrec.2.2.2.1]; exact hnT_le)
      (by rw [hrec.2.1]; exact hnT_m1)
    rw [← hget_eq] at henq
    let P_ns : List α → Prop := fun x => ∃ c ∈ weinerChars S x,
      HasUniqueWeinerLink S x ∧ ¬ rtHasSiblings S (weinerTarget S x c)
    let P_s : List α → Prop := fun x => ∃ c ∈ weinerChars S x,
      HasUniqueWeinerLink S x ∧ rtHasSiblings S (weinerTarget S x c)
    have hu_not_rest : u ∉ rest.toFinset := by simpa using hl_nd.1
    have hsum_split (P : List α → Prop) [DecidablePred P] :
        ∑ x ∈ (u :: rest).toFinset.filter P, (rtSize S x - 1) =
        (if P u then rtSize S u - 1 else 0) + ∑ x ∈ rest.toFinset.filter P, (rtSize S x - 1) := by
      by_cases hpu : P u
      · have hfilt : (u :: rest).toFinset.filter P = insert u (rest.toFinset.filter P) := by
          ext x; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
          exact ⟨fun ⟨h, hp⟩ => h.elim Or.inl (fun hr => Or.inr ⟨hr, hp⟩),
            fun h => h.elim (fun hxu => ⟨Or.inl hxu, hxu ▸ hpu⟩)
              (fun ⟨hr, hp⟩ => ⟨Or.inr hr, hp⟩)⟩
        rw [hfilt, Finset.sum_insert (fun h => hu_not_rest (Finset.mem_filter.mp h).1)]
        simp only [hpu, ↓reduceIte]
      · have hfilt : (u :: rest).toFinset.filter P = rest.toFinset.filter P := by
          ext x; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons]
          exact ⟨fun ⟨h, hp⟩ => ⟨h.resolve_left (fun hxu => hpu (hxu ▸ hp)), hp⟩,
            fun ⟨hr, hp⟩ => ⟨Or.inr hr, hp⟩⟩
        rw [hfilt]; simp only [hpu, ↓reduceIte, zero_add]
    have hsum_ns := hsum_split P_ns
    have hsum_s := hsum_split P_s
    by_cases hhalt2 : st2.halted = true
    · have hpq_eq : alg2ProcessList S st2 (rest.map fun u => (rtLb S u, rtRb S u)) = st2 := by
        cases rest <;> simp [alg2ProcessList, hhalt2]
      rw [hpq_eq]
      refine ⟨G2, henq.1.trans hrec.1, henq.2.2.2.1.trans hrec.2.2.1,
        henq.2.2.2.2.1.trans hrec.2.2.2.1, henq.2.2.2.2.2.2.1.trans hrec.2.2.2.2.1,
        henq.2.2.2.2.2.2.2.1.trans hrec.2.2.2.2.2.2.1,
        henq.2.2.2.2.2.2.2.2.1.trans hrec.2.2.2.2.2.2.2.2.2.1,
        henq.2.2.2.2.2.2.2.2.2.1,
        fun v hv => (henq.2.2.2.2.2.2.2.2.2.2.1 v hv).elim Or.inl
          (fun ⟨c, hc, heq⟩ => Or.inr ⟨u, List.mem_cons_self, c, hcs_wl c hc, heq⟩),
        henq.2.2.2.2.2.2.2.2.2.2.2.1, henq.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun h => by simp [hhalt2] at h,
        fun _ => henq.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hhalt2⟩
    · have hnh2 : st2.halted = false := Bool.eq_false_iff.mpr hhalt2
      obtain ⟨hn1, hn2, hn3⟩ := henq.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnh2
      have hdisj_wt : ∀ w ∈ rest, ∀ d ∈ weinerChars S w, ∀ c ∈ cs,
          weinerTarget S w d ≠ weinerTarget S u c := by
        intro w hw d _ c _ heq
        have hw_len : w.length = k := length_of_mem_rtLevel (by omega) (hrest_sub w hw)
        rw [weinerTarget_of_lt (by omega), weinerTarget_of_lt (by omega)] at heq
        exact hl_nd.1 ((List.cons.inj heq).2 ▸ hw)
      have hst2_m : st2.m = st.m - (if P_ns u then rtSize S u - 1 else 0) :=
        henq.2.2.1.trans hrec.2.2.2.2.2.2.2.2.2.2.1
      have hst2_fus : st2.fusible = st.fusible + (if P_s u then rtSize S u - 1 else 0) :=
        henq.2.2.2.2.2.1.trans hrec.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨G', hih⟩ := ih st2 G2 hl_nd.2 hrest_sub
        (fun p => by rw [henq.1, hrec.1, hB p])
        (fun w hw d hd hmem => by
          rcases henq.2.2.2.2.2.2.2.2.2.2.1 _ hmem with hG | ⟨c, hc, heq⟩
          · exact hfresh w (List.mem_cons_of_mem u hw) d hd hG
          · exact hdisj_wt w hw d hd c hc heq)
        henq.2.2.2.2.2.2.2.2.2.2.2.1 hnh2 hn1 henq.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by
          have hm_ge' : ∑ x ∈ (u :: rest).toFinset.filter P_ns, (rtSize S x - 1) ≤ st.m := hm_ge
          rw [hsum_ns] at hm_ge'
          change ∑ x ∈ rest.toFinset.filter P_ns, (rtSize S x - 1) ≤ st2.m
          rw [hst2_m]; omega)
      refine ⟨G', hih.1.trans (henq.1.trans hrec.1),
        hih.2.1.trans (henq.2.2.2.1.trans hrec.2.2.1),
        hih.2.2.1.trans (henq.2.2.2.2.1.trans hrec.2.2.2.1),
        hih.2.2.2.1.trans (henq.2.2.2.2.2.2.1.trans hrec.2.2.2.2.1),
        hih.2.2.2.2.1.trans (henq.2.2.2.2.2.2.2.1.trans hrec.2.2.2.2.2.2.1),
        hih.2.2.2.2.2.1.trans (henq.2.2.2.2.2.2.2.2.1.trans hrec.2.2.2.2.2.2.2.2.2.1),
        henq.2.2.2.2.2.2.2.2.2.1.trans hih.2.2.2.2.2.2.1,
        fun v hv => (hih.2.2.2.2.2.2.2.1 v hv).elim
          (fun h => (henq.2.2.2.2.2.2.2.2.2.2.1 v h).elim Or.inl
            (fun ⟨c, hc, heq⟩ => Or.inr ⟨u, List.mem_cons_self, c, hcs_wl c hc, heq⟩))
          (fun ⟨w, hw, c, hc, heq⟩ => Or.inr ⟨w, List.mem_cons_of_mem u hw, c, hc, heq⟩),
        hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.1,
        fun hnh => ?_, hih.2.2.2.2.2.2.2.2.2.2.2⟩
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hih.2.2.2.2.2.2.2.2.2.2.1 hnh
      refine ⟨r1, ?_, ?_, ?_, ?_, ?_⟩
      · have r2' : (alg2ProcessList S st2 (rest.map fun u => (rtLb S u, rtRb S u))).m =
            st2.m - ∑ x ∈ rest.toFinset.filter P_ns, (rtSize S x - 1) := r2
        change (alg2ProcessList S st2 (rest.map fun u => (rtLb S u, rtRb S u))).m =
          st.m - ∑ x ∈ (u :: rest).toFinset.filter P_ns, (rtSize S x - 1)
        rw [r2', hst2_m, hsum_ns]; omega
      · have r3' : (alg2ProcessList S st2 (rest.map fun u => (rtLb S u, rtRb S u))).fusible =
            st2.fusible + ∑ x ∈ rest.toFinset.filter P_s, (rtSize S x - 1) := r3
        change (alg2ProcessList S st2 (rest.map fun u => (rtLb S u, rtRb S u))).fusible =
          st.fusible + ∑ x ∈ (u :: rest).toFinset.filter P_s, (rtSize S x - 1)
        rw [r3', hst2_fus, hsum_s]; omega
      · intro p
        rw [r4 p, henq.2.1, hrec.2.2.2.2.2.2.2.2.2.2.2.2 p]
        by_cases hrest_p : ∃ w ∈ rest, rtRb S w = p ∧ HasUniqueWeinerLink S w
        · have hcons_p : ∃ w ∈ u :: rest, rtRb S w = p ∧ HasUniqueWeinerLink S w := by
            obtain ⟨w, hw, h⟩ := hrest_p; exact ⟨w, List.mem_cons_of_mem u hw, h⟩
          simp only [hrest_p, hcons_p, ↓reduceIte]
        · simp only [hrest_p, ↓reduceIte]
          by_cases hup : rtRb S u = p ∧ HasUniqueWeinerLink S u
          · have hcons_p : ∃ w ∈ u :: rest, rtRb S w = p ∧ HasUniqueWeinerLink S w :=
              ⟨u, List.mem_cons_self, hup⟩
            simp only [hup, hcons_p, and_self, ↓reduceIte]
          · have hcons_p : ¬ ∃ w ∈ u :: rest, rtRb S w = p ∧ HasUniqueWeinerLink S w := by
              rintro ⟨w, hw, hwp⟩
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hup hwp
              · exact hrest_p ⟨w, hw', hwp⟩
            simp only [hup, hcons_p, ↓reduceIte]
      · intro v
        rw [r5 v, hn2, Finset.mem_union, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ((h | ⟨c, hc, rfl⟩) | ⟨w, hw, c, hc, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u, List.mem_cons_self, c, hcs_wl c hc, rfl⟩
          · exact Or.inr ⟨w, List.mem_cons_of_mem u hw, c, hc, rfl⟩
        · rintro (h | ⟨w, hw, c, hc, rfl⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact Or.inl (Or.inr ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc, rfl⟩)
            · exact Or.inr ⟨w, hw', c, hc, rfl⟩
      · intro d
        rw [r6 d, hn3 d, hrec.2.2.2.2.2.1]
        have hmem_cs : d ∈ cs ↔ d ∈ weinerChars S u := Finset.mem_sort (· ≤ ·)
        rw [List.filter_cons]
        by_cases hd : d ∈ weinerChars S u ∧ rtHasSiblings S (weinerTarget S u d)
        · simp [hmem_cs, hd, List.append_assoc]
        · have hnot : ¬ (d ∈ cs ∧ rtHasSiblings S (weinerTarget S u d)) := by
            rwa [hmem_cs]
          simp [hd, hnot]

/-! ## Loop invariant `Alg2Inv`, lockstep with Algorithm 1, optimality, and boundary retention -/


/-- Equation lemma for `alg2InitFrom` fields. -/
theorem alg2InitFrom_fields (S : List α) (mStarInit : ℕ) :
    (alg2InitFrom S mStarInit).B = (fun p => decide (p = 0 ∨ p = S.length)) ∧
    (alg2InitFrom S mStarInit).F = (fun _ => false) ∧
    (alg2InitFrom S mStarInit).nT = (alphabetList S).length ∧
    (alg2InitFrom S mStarInit).m = S.length ∧
    (alg2InitFrom S mStarInit).kStar = 1 ∧
    (alg2InitFrom S mStarInit).mStar = mStarInit ∧
    (alg2InitFrom S mStarInit).fusible = 0 ∧
    (alg2InitFrom S mStarInit).last = none ∧
    (alg2InitFrom S mStarInit).extBuf = [] ∧
    (alg2InitFrom S mStarInit).generatedIntervals = 0 ∧
    (alg2InitFrom S mStarInit).halted = false ∧
    (alg2InitFrom S mStarInit).termLevel = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Equation lemma for `(alg2InitFrom S mStarInit).Q`. -/
theorem alg2InitFrom_Q (S : List α) (mStarInit : ℕ) :
    (alg2InitFrom S mStarInit).Q = (getIntervals S 0 (S.length - 1)).foldl
      (fun (q : α → List (ℕ × ℕ)) (entry : α × ℕ × ℕ) =>
        Function.update q entry.1 [(entry.2.1, entry.2.2)]) (fun _ => []) := by
  rfl

/-- Equation lemma for `alg2Phase1`. -/
theorem alg2Phase1_eq (S : List α) (st : Alg2State α) :
    alg2Phase1 S st =
      alg2ReverseList { st with m := st.m - st.fusible, fusible := 0 }
        ((alphabetList S).flatMap st.Q) := by
  rfl

/-- Equation lemma for `alg2Iter` when Phase 2 triggers early halt. -/
theorem alg2Iter_of_halted (S : List α) (k : ℕ) (st : Alg2State α)
    (hh : (alg2ProcessList S { alg2Phase1 S st with Q := fun _ => [] }
        ((alphabetList S).flatMap st.Q)).halted = true) :
    let st2 := alg2ProcessList S { alg2Phase1 S st with Q := fun _ => [] }
      ((alphabetList S).flatMap st.Q)
    alg2Iter S k st = { st2 with termLevel := k } := by
  simp [alg2Iter, hh]

/-- Equation lemma for `alg2Iter` when Phase 2 completes without halting and improves `m*`. -/
theorem alg2Iter_of_not_halted_lt (S : List α) (k : ℕ) (st : Alg2State α)
    (hnh : (alg2ProcessList S { alg2Phase1 S st with Q := fun _ => [] }
        ((alphabetList S).flatMap st.Q)).halted = false)
    (hlt : (alg2ProcessList S { alg2Phase1 S st with Q := fun _ => [] }
        ((alphabetList S).flatMap st.Q)).m <
      (alg2ProcessList S { alg2Phase1 S st with Q := fun _ => [] }
        ((alphabetList S).flatMap st.Q)).mStar) :
    let st2 := alg2ProcessList S { alg2Phase1 S st with Q := fun _ => [] }
      ((alphabetList S).flatMap st.Q)
    alg2Iter S k st = { st2 with termLevel := k, kStar := k, mStar := st2.m, extBuf := [] } := by
  simp [alg2Iter, hnh, hlt]

/-- Equation lemma for `alg2Iter` when Phase 2 completes without halting and does not improve
`m*`. -/
theorem alg2Iter_of_not_halted_ge (S : List α) (k : ℕ) (st : Alg2State α)
    (hnh : (alg2ProcessList S { alg2Phase1 S st with Q := fun _ => [] }
        ((alphabetList S).flatMap st.Q)).halted = false)
    (hge : ¬ (alg2ProcessList S { alg2Phase1 S st with Q := fun _ => [] }
        ((alphabetList S).flatMap st.Q)).m <
      (alg2ProcessList S { alg2Phase1 S st with Q := fun _ => [] }
        ((alphabetList S).flatMap st.Q)).mStar) :
    let st2 := alg2ProcessList S { alg2Phase1 S st with Q := fun _ => [] }
      ((alphabetList S).flatMap st.Q)
    alg2Iter S k st = { st2 with termLevel := k } := by
  simp [alg2Iter, hnh, hge]

/-- `alg2RunUpToFrom S mStarInit 0` equals `alg2InitFrom S mStarInit`. -/
@[simp]
theorem alg2RunUpToFrom_zero (S : List α) (mStarInit : ℕ) :
    alg2RunUpToFrom S mStarInit 0 = alg2InitFrom S mStarInit := by rfl

/-- `alg2RunUpToFrom` stays fixed once halted. -/
theorem alg2RunUpToFrom_succ_of_halted (S : List α) (mStarInit k : ℕ)
    (hh : (alg2RunUpToFrom S mStarInit k).halted = true) :
    alg2RunUpToFrom S mStarInit (k + 1) = alg2RunUpToFrom S mStarInit k := by
  simp [alg2RunUpToFrom, hh]

/-- `alg2RunUpToFrom` advances via `alg2Iter` when not yet halted. -/
theorem alg2RunUpToFrom_succ_of_not_halted (S : List α) (mStarInit k : ℕ)
    (hnh : (alg2RunUpToFrom S mStarInit k).halted = false) :
    alg2RunUpToFrom S mStarInit (k + 1) = alg2Iter S (k + 1) (alg2RunUpToFrom S mStarInit k) := by
  simp [alg2RunUpToFrom, hnh]

/-- `alg2RunFrom S mStarInit` equals `alg2RunUpToFrom S mStarInit (S.length - 1)`. -/
theorem alg2RunFrom_eq (S : List α) (mStarInit : ℕ) :
    alg2RunFrom S mStarInit = alg2RunUpToFrom S mStarInit (S.length - 1) := by rfl

/-- `alg2Run S` equals `alg2RunFrom S S.length`. -/
theorem alg2Run_eq (S : List α) : alg2Run S = alg2RunFrom S S.length := by rfl

/-- `alg2Order S` equals `(alg2Run S).kStar`. -/
theorem alg2Order_eq (S : List α) : alg2Order S = (alg2Run S).kStar := by rfl

omit [LinearOrder α] in
/-- Equation lemma for `alg2RetainBounds`. -/
theorem alg2RetainBounds_eq (st : Alg2State α) (p : ℕ) :
    alg2RetainBounds st p = if p ∈ st.extBuf then false else st.B p := by rfl

/-- Membership characterization for `rtSibLevel S k`. -/
theorem mem_rtSibLevel_iff {S : List α} {k : ℕ} {u : List α} :
    u ∈ rtSibLevel S k ↔ u ∈ rtLevel S k ∧ rtHasSiblings S u := by
  simp [rtSibLevel]

/-- `rtSibLevel S k` is duplicate-free. -/
theorem rtSibLevel_nodup (S : List α) (k : ℕ) : (rtSibLevel S k).Nodup :=
  Finset.sort_nodup _ (· ≤ ·)

/-- `rtSibLevelByChar S k c` equals the sorted filtered set of sibling nodes starting with `c`. -/
theorem rtSibLevelByChar_eq (S : List α) (k : ℕ) (c : α) :
    rtSibLevelByChar S k c =
      ((rtLevel S k).filter fun u => rtHasSiblings S u ∧ u.head? = some c).sort (· ≤ ·) := by
  rfl

end Papers.arxiv_1911_00044

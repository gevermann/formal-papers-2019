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

public import Papers.arxiv_1901_10722.LevelAncestorMicro

/-!
# Level Ancestor Forest Metadata and Extended Ladders

Passes 1 and 2 of the Bender–Farach-Colton (2004) $O(N)$-preprocessing, $O(N)$-space,
$O(1)$-query Level Ancestor algorithm on topological rooted forests (`IsTopoForest parent`):
1. `buildForestMeta`: forward sweep for `depth`, `treeRoot`, `children`, plus backward sweep for
   `subSz`, `height`, `heavy`, `descLeaf`, and the macro-leaf count bound `numMacroLeaves * B ≤ N`.
2. `buildLadders`: $O(N)$-time, $O(N)$-space long-path decomposition and extended $2L$-ladders.
3. Shared array-update helpers (`array_getD_setIfInBounds_eq`, `array_getD_setIfInBounds_ne`) used
   across `LevelAncestorLadders`, `LevelAncestorJumps`, and `LevelAncestor`.
-/

public section

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean

/-! ## Helper lemmas for array updates, sums, and filtered sorted lists -/

theorem array_getD_setIfInBounds_eq {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) (v : α)
    (hi : i < a.size) : (a.setIfInBounds i v).getD i default = v := by
  simp [Array.getD, Array.size_setIfInBounds, hi, Array.getElem_setIfInBounds_self]

theorem array_getD_setIfInBounds_ne {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hne : j ≠ i) : (a.setIfInBounds i v).getD j default = a.getD j default := by
  by_cases hj : j < a.size
  · simp [Array.getD, Array.size_setIfInBounds, hj,
      Array.getElem_setIfInBounds_ne (h := Ne.symm hne)]
  · simp [Array.getD, Array.size_setIfInBounds, hj]

private theorem list_sum_eq_zero' {xs : List ℕ} (h : ∀ x ∈ xs, x = 0) : xs.sum = 0 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.sum_cons, h a (by simp), Nat.zero_add]
    exact ih (fun x hx => h x (by simp [hx]))

private theorem list_le_sum_of_mem' {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at ha
  | cons x tl ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | htl
    · omega
    · have := ih htl; omega

private theorem list_perm_sum_eq' {xs ys : List ℕ} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem list_sum_set_eq (xs : List ℕ) (i c : ℕ) (hi : i < xs.length) :
    (xs.set i (xs[i]'hi + c)).sum = xs.sum + c := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero => simp; omega
    | succ i' =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      rw [ih i' (by simp at hi; omega)]
      omega

theorem nestedArraySpace_set_push {α : Type*} (aa : Array (Array α)) (i : ℕ) (hi : i < aa.size)
    (v : α) :
    nestedArraySpace (aa.setIfInBounds i ((aa.getD i #[]).push v)) = nestedArraySpace aa + 1 := by
  rw [nestedArraySpace_eq, nestedArraySpace_eq, Array.size_setIfInBounds]
  have hget : aa.getD i #[] = aa[i]'hi := by simp [Array.getD, hi]
  rw [hget]
  have htoList : (aa.setIfInBounds i ((aa[i]'hi).push v)).toList =
      aa.toList.set i ((aa[i]'hi).push v) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      have hk : k < aa.size := by simpa [Array.size_setIfInBounds] using hk1
      by_cases hki : k = i
      · subst hki
        simp
      · simp [Ne.symm hki]
  have hmap : ((aa.setIfInBounds i ((aa[i]'hi).push v)).toList).map Array.size =
      (aa.toList.map Array.size).set i ((aa.toList.map Array.size)[i]'(by simpa using hi) + 1) := by
    rw [htoList, List.map_set]
    simp [Array.size_push]
  rw [hmap, list_sum_set_eq]
  omega

theorem nestedArraySpace_push {α : Type*} (aa : Array (Array α)) (row : Array α) :
    nestedArraySpace (aa.push row) = nestedArraySpace aa + 1 + row.size := by
  rw [nestedArraySpace_eq, nestedArraySpace_eq, Array.size_push, Array.toList_push,
    List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  omega

theorem nestedArraySpace_replicate_empty {α : Type*} (n : ℕ) :
    nestedArraySpace (Array.replicate n (#[] : Array α)) = n := by
  rw [nestedArraySpace_eq, Array.size_replicate]
  have hzero : ((Array.replicate n (#[] : Array α)).toList.map Array.size).sum = 0 := by
    have hall : ∀ x ∈ (Array.replicate n (#[] : Array α)).toList.map Array.size, x = 0 := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      rw [Array.toList_replicate, List.mem_replicate] at hr
      rw [hr.2]; rfl
    exact list_sum_eq_zero' hall
  omega

private theorem list_filter_ge_of_pairwise_mem {xs : List ℕ} (hpw : xs.Pairwise (· < ·))
    {v : ℕ} (hv : v ∈ xs) :
    xs.filter (fun c => decide (v ≤ c)) = v :: xs.filter (fun c => decide (v + 1 ≤ c)) := by
  induction xs with
  | nil => simp at hv
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hv with rfl | hmem
    · simp only [List.filter_cons, decide_eq_true_eq, le_refl, ↓reduceIte,
        show ¬ v + 1 ≤ v by omega]
      congr 1
      apply List.filter_congr
      intro c hc
      have hlt : v < c := hpw.1 c hc
      simp [show v ≤ c by omega, show v + 1 ≤ c by omega]
    · have hlt : a < v := hpw.1 v hmem
      simp only [List.filter_cons, show ¬ v ≤ a by omega, show ¬ v + 1 ≤ a by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hpw.2 hmem

private theorem list_filter_ge_of_not_mem {xs : List ℕ} {v : ℕ} (hnot : v ∉ xs) :
    xs.filter (fun c => decide (v ≤ c)) = xs.filter (fun c => decide (v + 1 ≤ c)) := by
  apply List.filter_congr
  intro c hc
  have hne : c ≠ v := fun h => hnot (h ▸ hc)
  by_cases h : v ≤ c
  · simp [h, show v + 1 ≤ c by omega]
  · simp [h, show ¬ v + 1 ≤ c by omega]

private theorem pairwise_append_singleton {xs : List ℕ} {v : ℕ} (hpw : xs.Pairwise (· < ·))
    (hlt : ∀ x ∈ xs, x < v) : (xs ++ [v]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
  rw [List.mem_singleton.mp hy]
  exact hlt x hx

/-! ## Pass 1: Forest metadata (`depth`, `treeRoot`, `children`, `subSz`, `height`, `heavy`) -/

/-- Structural metadata of a topological forest computed in two linear sweeps. -/
@[ext]
structure ForestMeta where
  /-- Depth of each vertex (roots have depth `0`). -/
  depth : Array ℕ
  /-- Root of the connected tree containing each vertex. -/
  treeRoot : Array ℕ
  /-- Strictly increasing child lists of each vertex. -/
  children : Array (Array ℕ)
  /-- Subtree size of each vertex. -/
  subSz : Array ℕ
  /-- Maximum downward path length from each vertex (`0` at leaves). -/
  height : Array ℕ
  /-- Heavy child (maximizing `height`) of each non-leaf vertex. -/
  heavy : Array ℕ
  /-- For every macro vertex (`subSz[v] ≥ B`), a descendant macro-leaf. -/
  descLeaf : Array ℕ

/-- Forward sweep `v = 0 .. N - 1`: builds `depth`, `treeRoot`, and `children`. -/
private def buildForwardAux (parent : Array ℕ) :
    ℕ → ℕ → Array ℕ → Array ℕ → Array (Array ℕ) →
      TimeM ℕ (Array ℕ × Array ℕ × Array (Array ℕ))
  | _, 0, depth, root, children => pure (depth, root, children)
  | v, fuel + 1, depth, root, children => do
    let p ← arrGetT parent v
    if p = v then
      let depth' ← arrPushT depth 0
      let root' ← arrPushT root v
      buildForwardAux parent (v + 1) fuel depth' root' children
    else
      let dp ← arrGetT depth p
      let rp ← arrGetT root p
      let depth' ← arrPushT depth (dp + 1)
      let root' ← arrPushT root rp
      let row ← arrGetT children p
      let row' ← arrPushT row v
      let children' ← arrSetT children p row'
      buildForwardAux parent (v + 1) fuel depth' root' children'

private theorem buildForwardAux_spec (parent : Array ℕ) (hf : IsTopoForest parent)
    (v fuel : ℕ) (depth root : Array ℕ) (children : Array (Array ℕ))
    (hvf : v + fuel = parent.size) (hdsz : depth.size = v) (hrsz : root.size = v)
    (hcsz : children.size = parent.size)
    (hspace : nestedArraySpace children ≤ parent.size + v)
    (hdep : ∀ u < v,
      depth.getD u 0 ≤ u ∧
      (parent.getD u 0 = u → depth.getD u 0 = 0 ∧ root.getD u 0 = u) ∧
      (parent.getD u 0 < u →
        depth.getD u 0 = depth.getD (parent.getD u 0) 0 + 1 ∧
        root.getD u 0 = root.getD (parent.getD u 0) 0))
    (hch : ∀ u < parent.size,
      (children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (children.getD u #[]).toList ↔ c < v ∧ parent.getD c 0 = u ∧ c ≠ u) :
    let res := (buildForwardAux parent v fuel depth root children).ret
    res.1.size = parent.size ∧ res.2.1.size = parent.size ∧ res.2.2.size = parent.size ∧
    (buildForwardAux parent v fuel depth root children).time ≤ 8 * fuel ∧
    nestedArraySpace res.2.2 ≤ 2 * parent.size ∧
    (∀ u < parent.size,
      res.1.getD u 0 ≤ u ∧
      (parent.getD u 0 = u → res.1.getD u 0 = 0 ∧ res.2.1.getD u 0 = u) ∧
      (parent.getD u 0 < u →
        res.1.getD u 0 = res.1.getD (parent.getD u 0) 0 + 1 ∧
        res.2.1.getD u 0 = res.2.1.getD (parent.getD u 0) 0)) ∧
    (∀ u < parent.size,
      (res.2.2.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (res.2.2.getD u #[]).toList ↔ c < parent.size ∧ parent.getD c 0 = u ∧ c ≠ u) := by
  induction fuel generalizing v depth root children with
  | zero =>
    simp only [buildForwardAux, TimeM.ret_pure, TimeM.time_pure]
    have hvN : v = parent.size := by omega
    subst hvN
    exact ⟨hdsz, hrsz, hcsz, Nat.zero_le _, by omega, hdep, hch⟩
  | succ fuel ih =>
    unfold buildForwardAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    have hv_lt : v < parent.size := by omega
    have hp_le : parent.getD v 0 ≤ v := hf.le hv_lt
    by_cases hpv : parent.getD v 0 = v
    · simp only [hpv, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      have hdep' : ∀ u < v + 1,
          (depth.push 0).getD u 0 ≤ u ∧
          (parent.getD u 0 = u → (depth.push 0).getD u 0 = 0 ∧ (root.push v).getD u 0 = u) ∧
          (parent.getD u 0 < u →
            (depth.push 0).getD u 0 = (depth.push 0).getD (parent.getD u 0) 0 + 1 ∧
            (root.push v).getD u 0 = (root.push v).getD (parent.getD u 0) 0) := by
        intro u hu
        have hgetD_lt : ∀ w < v, (depth.push 0).getD w 0 = depth.getD w 0 ∧
            (root.push v).getD w 0 = root.getD w 0 := fun w hw => by
          constructor <;> simp [Array.getD, Array.size_push, hdsz, hrsz, hw,
            Nat.lt_succ_of_lt hw, Array.getElem_push_lt]
        by_cases hlt : u < v
        · obtain ⟨hd1, hr1⟩ := hgetD_lt u hlt
          rw [hd1, hr1]
          refine ⟨(hdep u hlt).1, (hdep u hlt).2.1, fun hpu => ?_⟩
          obtain ⟨hd2, hr2⟩ := hgetD_lt (parent.getD u 0) (by omega)
          rw [hd2, hr2]; exact (hdep u hlt).2.2 hpu
        · have hueq : u = v := by omega
          subst u
          have hd_v : (depth.push 0).getD v 0 = 0 := by
            rw [← hdsz]; simp [Array.getD, Array.size_push]
          have hr_v : (root.push v).getD v 0 = v := by
            rw [← hrsz]; simp [Array.getD, Array.size_push]
          rw [hd_v, hr_v]
          exact ⟨Nat.zero_le _, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
      have hch' : ∀ u < parent.size,
          (children.getD u #[]).toList.Pairwise (· < ·) ∧
          ∀ c, c ∈ (children.getD u #[]).toList ↔ c < v + 1 ∧ parent.getD c 0 = u ∧ c ≠ u := by
        intro u hu
        refine ⟨(hch u hu).1, fun c => ?_⟩
        rw [(hch u hu).2 c]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          have hne : c ≠ v := by intro hc; subst hc; omega
          exact ⟨by omega, h2, h3⟩
      have hsub := ih (v + 1) (depth.push 0) (root.push v) children (by omega)
        (by rw [Array.size_push]; omega) (by rw [Array.size_push]; omega) hcsz (by omega)
        hdep' hch'
      exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by omega, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1,
        hsub.2.2.2.2.2.2⟩
    · simp only [hpv, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        arrPushT_ret, arrPushT_time, arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl,
        show (default : Array ℕ) = #[] from rfl]
      set p := parent.getD v 0
      have hp_lt_v : p < v := by omega
      have hdep' : ∀ u < v + 1,
          (depth.push (depth.getD p 0 + 1)).getD u 0 ≤ u ∧
          (parent.getD u 0 = u →
            (depth.push (depth.getD p 0 + 1)).getD u 0 = 0 ∧
            (root.push (root.getD p 0)).getD u 0 = u) ∧
          (parent.getD u 0 < u →
            (depth.push (depth.getD p 0 + 1)).getD u 0 =
              (depth.push (depth.getD p 0 + 1)).getD (parent.getD u 0) 0 + 1 ∧
            (root.push (root.getD p 0)).getD u 0 =
              (root.push (root.getD p 0)).getD (parent.getD u 0) 0) := by
        intro u hu
        have hgetD_lt : ∀ w < v,
            (depth.push (depth.getD p 0 + 1)).getD w 0 = depth.getD w 0 ∧
            (root.push (root.getD p 0)).getD w 0 = root.getD w 0 := fun w hw => by
          constructor <;> simp [Array.getD, Array.size_push, hdsz, hrsz, hw,
            Nat.lt_succ_of_lt hw, Array.getElem_push_lt]
        by_cases hlt : u < v
        · obtain ⟨hd1, hr1⟩ := hgetD_lt u hlt
          rw [hd1, hr1]
          refine ⟨(hdep u hlt).1, (hdep u hlt).2.1, fun hpu => ?_⟩
          obtain ⟨hd2, hr2⟩ := hgetD_lt (parent.getD u 0) (by omega)
          rw [hd2, hr2]; exact (hdep u hlt).2.2 hpu
        · have hueq : u = v := by omega
          subst u
          have hd_v : (depth.push (depth.getD p 0 + 1)).getD v 0 = depth.getD p 0 + 1 := by
            rw [← hdsz]; simp [Array.getD, Array.size_push]
          have hr_v : (root.push (root.getD p 0)).getD v 0 = root.getD p 0 := by
            rw [← hrsz]; simp [Array.getD, Array.size_push]
          obtain ⟨hd2, hr2⟩ := hgetD_lt p hp_lt_v
          rw [hd_v, hr_v]
          have hdp_le : depth.getD p 0 ≤ p := (hdep p hp_lt_v).1
          refine ⟨by omega, fun h => absurd h hpv, fun _ => ⟨by rw [hd2], by rw [hr2]⟩⟩
      set ch' := children.setIfInBounds p ((children.getD p #[]).push v)
      have hcsz' : ch'.size = parent.size := by rw [Array.size_setIfInBounds, hcsz]
      have hspace' : nestedArraySpace ch' ≤ parent.size + (v + 1) := by
        rw [nestedArraySpace_set_push children p (by omega) v]; omega
      have hch' : ∀ u < parent.size,
          (ch'.getD u #[]).toList.Pairwise (· < ·) ∧
          ∀ c, c ∈ (ch'.getD u #[]).toList ↔ c < v + 1 ∧ parent.getD c 0 = u ∧ c ≠ u := by
        intro u hu
        by_cases hup : u = p
        · subst u
          have hget : ch'.getD p #[] = (children.getD p #[]).push v :=
            array_getD_setIfInBounds_eq children p _ (by omega)
          rw [hget, Array.toList_push]
          refine ⟨pairwise_append_singleton (hch p hu).1
            (fun x hx => ((hch p hu).2 x).mp hx |>.1), fun c => ?_⟩
          rw [List.mem_append, List.mem_singleton, (hch p hu).2 c]
          constructor
          · rintro (⟨h1, h2, h3⟩ | rfl)
            · exact ⟨by omega, h2, h3⟩
            · exact ⟨by omega, rfl, by omega⟩
          · rintro ⟨h1, h2, h3⟩
            by_cases hcv : c = v
            · exact Or.inr hcv
            · exact Or.inl ⟨by omega, h2, h3⟩
        · have hget : ch'.getD u #[] = children.getD u #[] :=
            array_getD_setIfInBounds_ne children p u _ hup
          rw [hget]
          refine ⟨(hch u hu).1, fun c => ?_⟩
          rw [(hch u hu).2 c]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩
            have hcv : c ≠ v := by intro hc; subst hc; exact hup h2.symm
            exact ⟨by omega, h2, h3⟩
      have hsub := ih (v + 1) (depth.push (depth.getD p 0 + 1)) (root.push (root.getD p 0)) ch'
        (by omega) (by rw [Array.size_push]; omega) (by rw [Array.size_push]; omega) hcsz'
        hspace' hdep' hch'
      exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by omega, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1,
        hsub.2.2.2.2.2.2⟩

private def finalizeDescLeaf (B N v sv dlv0 : ℕ) (descLeaf : Array ℕ) :
    TimeM ℕ (Array ℕ × ℕ) :=
  if B ≤ sv ∧ dlv0 = N then do
    let dl1 ← arrSetT descLeaf v v
    pure (dl1, v)
  else
    pure (descLeaf, dlv0)

private def updateHeightHeavy (p v hv hp : ℕ) (height heavy : Array ℕ) :
    TimeM ℕ (Array ℕ × Array ℕ) :=
  if hv + 1 > hp then do
    let h' ← arrSetT height p (hv + 1)
    let hv' ← arrSetT heavy p v
    pure (h', hv')
  else
    pure (height, heavy)

private def updateParentDescLeaf (B sv p dlv : ℕ) (descLeaf : Array ℕ) :
    TimeM ℕ (Array ℕ) :=
  if B ≤ sv then arrSetT descLeaf p dlv else pure descLeaf

/-- Backward sweep `v = N - 1 .. 0`: computes `subSz`, `height`, `heavy`, `descLeaf`. -/
private def buildBackwardAux (parent : Array ℕ) (B : ℕ) :
    ℕ → Array ℕ → Array ℕ → Array ℕ → Array ℕ →
      TimeM ℕ (Array ℕ × Array ℕ × Array ℕ × Array ℕ)
  | 0, subSz, height, heavy, descLeaf => pure (subSz, height, heavy, descLeaf)
  | v + 1, subSz, height, heavy, descLeaf => do
    let sv ← arrGetT subSz v
    let dlv0 ← arrGetT descLeaf v
    let (descLeaf1, dlv) ← finalizeDescLeaf B parent.size v sv dlv0 descLeaf
    let p ← arrGetT parent v
    if p = v then
      buildBackwardAux parent B v subSz height heavy descLeaf1
    else
      let sp ← arrGetT subSz p
      let subSz' ← arrSetT subSz p (sp + sv)
      let hv ← arrGetT height v
      let hp ← arrGetT height p
      let (height', heavy') ← updateHeightHeavy p v hv hp height heavy
      let descLeaf' ← updateParentDescLeaf B sv p dlv descLeaf1
      buildBackwardAux parent B v subSz' height' heavy' descLeaf'

/-- Full Pass 1: build `ForestMeta` in $O(N)$ time and space. -/
def buildForestMeta (parent : Array ℕ) (B : ℕ) : TimeM ℕ ForestMeta := do
  let N := parent.size
  let ch0 ← arrMkT N (#[] : Array ℕ)
  let (depth, root, children) ← buildForwardAux parent 0 N #[] #[] ch0
  let subSz0 ← arrMkT N 1
  let height0 ← arrMkT N 0
  let heavy0 ← arrMkT N 0
  let descLeaf0 ← arrMkT N N
  let (subSz, height, heavy, descLeaf) ←
    buildBackwardAux parent B N subSz0 height0 heavy0 descLeaf0
  pure ⟨depth, root, children, subSz, height, heavy, descLeaf⟩

/-- Predicate: `v` is a macro-leaf (`subSz[v] ≥ B` and no child has `subSz[c] ≥ B`). -/
def isMacroLeafAt (m : ForestMeta) (B v : ℕ) : Prop :=
  B ≤ m.subSz.getD v 0 ∧ ∀ c ∈ (m.children.getD v #[]).toList, m.subSz.getD c 0 < B

theorem isMacroLeafAt_iff (m : ForestMeta) (B v : ℕ) :
    isMacroLeafAt m B v ↔
      B ≤ m.subSz.getD v 0 ∧
        ∀ c ∈ (m.children.getD v #[]).toList, m.subSz.getD c 0 < B := by
  simp only [isMacroLeafAt]

private theorem depth_and_root_props {parent depth root : Array ℕ} (hf : IsTopoForest parent)
    (hdep : ∀ u < parent.size,
      depth.getD u 0 ≤ u ∧
      (parent.getD u 0 = u → depth.getD u 0 = 0 ∧ root.getD u 0 = u) ∧
      (parent.getD u 0 < u →
        depth.getD u 0 = depth.getD (parent.getD u 0) 0 + 1 ∧
        root.getD u 0 = root.getD (parent.getD u 0) 0)) :
    (∀ u < parent.size,
      root.getD u 0 < parent.size ∧ parent.getD (root.getD u 0) 0 = root.getD u 0 ∧
      kthAnc parent (depth.getD u 0) u = root.getD u 0) ∧
    (∀ u < parent.size, ∀ k, depth.getD u 0 ≤ k → kthAnc parent k u = root.getD u 0) ∧
    (∀ u < parent.size, ∀ k ≤ depth.getD u 0,
      depth.getD (kthAnc parent k u) 0 = depth.getD u 0 - k) := by
  have h1 : ∀ u < parent.size,
      root.getD u 0 < parent.size ∧ parent.getD (root.getD u 0) 0 = root.getD u 0 ∧
      kthAnc parent (depth.getD u 0) u = root.getD u 0 := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu
      have hp_le := hf.le hu
      by_cases hpu : parent.getD u 0 = u
      · obtain ⟨hd0, hr0⟩ := (hdep u hu).2.1 hpu
        rw [hd0, hr0, kthAnc_zero]
        exact ⟨hu, hpu, rfl⟩
      · have hplt : parent.getD u 0 < u := by omega
        obtain ⟨hd1, hr1⟩ := (hdep u hu).2.2 hplt
        obtain ⟨hr_lt, hr_root, hanc⟩ := ih (parent.getD u 0) hplt (by omega)
        rw [hd1, hr1, kthAnc_succ]
        exact ⟨hr_lt, hr_root, hanc⟩
  have h2 : ∀ u < parent.size, ∀ k, depth.getD u 0 ≤ k → kthAnc parent k u = root.getD u 0 := by
    intro u hu k hk
    obtain ⟨_, hr_root, hanc⟩ := h1 u hu
    rw [show k = depth.getD u 0 + (k - depth.getD u 0) by omega, kthAnc_add, hanc,
      kthAnc_of_root hr_root]
  have h3 : ∀ u < parent.size, ∀ k ≤ depth.getD u 0,
      depth.getD (kthAnc parent k u) 0 = depth.getD u 0 - k := by
    intro u hu k
    induction k generalizing u with
    | zero => intro _; rw [kthAnc_zero, Nat.sub_zero]
    | succ k ih =>
      intro hk
      have hp_le := hf.le hu
      by_cases hpu : parent.getD u 0 = u
      · have hd0 := ((hdep u hu).2.1 hpu).1; omega
      · have hplt : parent.getD u 0 < u := by omega
        have hd1 := ((hdep u hu).2.2 hplt).1
        rw [kthAnc_succ, ih (parent.getD u 0) (by omega) (by omega)]
        omega
  exact ⟨h1, h2, h3⟩

private theorem buildBackwardAux_spec (parent : Array ℕ) (B : ℕ) (hf : IsTopoForest parent)
    (depth : Array ℕ) (children : Array (Array ℕ))
    (hdep : ∀ u < parent.size,
      (parent.getD u 0 = u → depth.getD u 0 = 0) ∧
      (parent.getD u 0 < u → depth.getD u 0 = depth.getD (parent.getD u 0) 0 + 1))
    (hch : ∀ u < parent.size,
      (children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (children.getD u #[]).toList ↔ c < parent.size ∧ parent.getD c 0 = u ∧ c ≠ u)
    (rem : ℕ) (hrem : rem ≤ parent.size)
    (subSz height heavy descLeaf : Array ℕ)
    (hs_sz : subSz.size = parent.size) (hh_sz : height.size = parent.size)
    (hv_sz : heavy.size = parent.size) (hd_sz : descLeaf.size = parent.size)
    (hsub_inv : ∀ u < parent.size,
      subSz.getD u 0 =
        1 + (((children.getD u #[]).toList.filter (fun c => decide (rem ≤ c))).map
          (fun c => subSz.getD c 0)).sum)
    (hht_inv : ∀ u < parent.size,
      (∀ c ∈ (children.getD u #[]).toList, rem ≤ c → height.getD c 0 + 1 ≤ height.getD u 0) ∧
      (height.getD u 0 = 0 ∨
        (heavy.getD u 0 ∈ (children.getD u #[]).toList ∧ rem ≤ heavy.getD u 0 ∧
          height.getD u 0 = height.getD (heavy.getD u 0) 0 + 1)))
    (hdl_inv : ∀ u < parent.size,
      descLeaf.getD u 0 ≤ parent.size ∧
      (descLeaf.getD u 0 = parent.size ↔
        (u < rem ∧ ∀ c ∈ (children.getD u #[]).toList, rem ≤ c → subSz.getD c 0 < B) ∨
        (rem ≤ u ∧ subSz.getD u 0 < B)) ∧
      (descLeaf.getD u 0 < parent.size →
        let w := descLeaf.getD u 0
        rem ≤ w ∧ B ≤ subSz.getD w 0 ∧
        (∀ c ∈ (children.getD w #[]).toList, subSz.getD c 0 < B) ∧
        depth.getD u 0 ≤ depth.getD w 0 ∧
        kthAnc parent (depth.getD w 0 - depth.getD u 0) w = u)) :
    let res := (buildBackwardAux parent B rem subSz height heavy descLeaf).ret
    res.1.size = parent.size ∧ res.2.1.size = parent.size ∧
    res.2.2.1.size = parent.size ∧ res.2.2.2.size = parent.size ∧
    (buildBackwardAux parent B rem subSz height heavy descLeaf).time ≤ 12 * rem ∧
    (∀ u < parent.size,
      res.1.getD u 0 = 1 + ((children.getD u #[]).toList.map (fun c => res.1.getD c 0)).sum) ∧
    (∀ u < parent.size,
      (∀ c ∈ (children.getD u #[]).toList, res.2.1.getD c 0 + 1 ≤ res.2.1.getD u 0) ∧
      (0 < res.2.1.getD u 0 →
        res.2.2.1.getD u 0 ∈ (children.getD u #[]).toList ∧
        res.2.1.getD u 0 = res.2.1.getD (res.2.2.1.getD u 0) 0 + 1)) ∧
    (∀ u < parent.size, B ≤ res.1.getD u 0 →
      let w := res.2.2.2.getD u 0
      w < parent.size ∧ B ≤ res.1.getD w 0 ∧
      (∀ c ∈ (children.getD w #[]).toList, res.1.getD c 0 < B) ∧
      depth.getD u 0 ≤ depth.getD w 0 ∧
      kthAnc parent (depth.getD w 0 - depth.getD u 0) w = u) := by
  induction rem generalizing subSz height heavy descLeaf with
  | zero =>
    simp only [buildBackwardAux, TimeM.ret_pure, TimeM.time_pure]
    have hflt0 : ∀ u < parent.size,
        (children.getD u #[]).toList.filter (fun c => decide (0 ≤ c)) =
          (children.getD u #[]).toList := fun u _ => by
      apply List.filter_eq_self.mpr; intro c _; simp
    refine ⟨hs_sz, hh_sz, hv_sz, hd_sz, Nat.zero_le _, ?_, ?_, ?_⟩
    · intro u hu; have := hsub_inv u hu; rwa [hflt0 u hu] at this
    · intro u hu
      refine ⟨fun c hc => (hht_inv u hu).1 c hc (Nat.zero_le _), fun hpos => ?_⟩
      rcases (hht_inv u hu).2 with h0 | ⟨hm, _, heq⟩
      · omega
      · exact ⟨hm, heq⟩
    · intro u hu hBu
      have hleN := (hdl_inv u hu).1
      have hneN : descLeaf.getD u 0 ≠ parent.size := by
        intro heq
        rcases (hdl_inv u hu).2.1.mp heq with ⟨hlt, _⟩ | ⟨_, hltB⟩ <;> omega
      have hltN : descLeaf.getD u 0 < parent.size := by omega
      have hspec := (hdl_inv u hu).2.2 hltN
      exact ⟨hltN, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩
  | succ v ih =>
    unfold buildBackwardAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    have hv_lt : v < parent.size := by omega
    have hch_gt :
        ∀ u < parent.size, ∀ c ∈ (children.getD u #[]).toList, u < c ∧ c < parent.size := by
      intro u hu c hc
      obtain ⟨hc_lt, hpc, hne⟩ := ((hch u hu).2 c).mp hc
      have hle := hf.le hc_lt
      omega
    have hsub_ge_child : ∀ u < parent.size, ∀ c ∈ (children.getD u #[]).toList,
        v + 1 ≤ c → subSz.getD c 0 < subSz.getD u 0 := by
      intro u hu c hc hcv
      have hmem_flt : c ∈ (children.getD u #[]).toList.filter (fun x => decide (v + 1 ≤ x)) :=
        List.mem_filter.mpr ⟨hc, decide_eq_true hcv⟩
      have hle_sum : subSz.getD c 0 ≤
          (((children.getD u #[]).toList.filter (fun x => decide (v + 1 ≤ x))).map
            (fun x => subSz.getD x 0)).sum :=
        list_le_sum_of_mem' (List.mem_map_of_mem hmem_flt)
      have := hsub_inv u hu
      omega
    set sv := subSz.getD v 0
    set dlv0 := descLeaf.getD v 0
    set step1 := finalizeDescLeaf B parent.size v sv dlv0 descLeaf
    have hstep1_time : step1.time ≤ 1 := by
      dsimp only [step1, finalizeDescLeaf]; split_ifs <;> simp [arrSetT_time]
    have hstep1_sz : step1.ret.1.size = parent.size := by
      dsimp only [step1, finalizeDescLeaf]
      split_ifs <;> simp [arrSetT_ret, Array.size_setIfInBounds, hd_sz]
    have hstep1_get_ne : ∀ u, u ≠ v → step1.ret.1.getD u 0 = descLeaf.getD u 0 := by
      intro u hne
      dsimp only [step1, finalizeDescLeaf]; split_ifs
      · simp only [TimeM.ret_bind, TimeM.ret_pure, arrSetT_ret]
        exact array_getD_setIfInBounds_ne descLeaf v u v hne
      · rfl
    have hstep1_get_v : step1.ret.1.getD v 0 = step1.ret.2 := by
      dsimp only [step1, finalizeDescLeaf]; split_ifs
      · simp only [TimeM.ret_bind, TimeM.ret_pure, arrSetT_ret]
        exact array_getD_setIfInBounds_eq descLeaf v v (by omega)
      · rfl
    have hdlv_spec : B ≤ sv →
        let w := step1.ret.2
        v ≤ w ∧ w < parent.size ∧ B ≤ subSz.getD w 0 ∧
        (∀ c ∈ (children.getD w #[]).toList, subSz.getD c 0 < B) ∧
        depth.getD v 0 ≤ depth.getD w 0 ∧
        kthAnc parent (depth.getD w 0 - depth.getD v 0) w = v := by
      intro hBv
      dsimp only [step1, finalizeDescLeaf]
      by_cases hN : dlv0 = parent.size
      · simp only [hBv, hN, and_self, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
        have hch_lt := (hdl_inv v hv_lt).2.1.mp hN
        have hch_all : ∀ c ∈ (children.getD v #[]).toList, subSz.getD c 0 < B := by
          intro c hc
          have hgt := (hch_gt v hv_lt c hc).1
          rcases hch_lt with ⟨_, h1⟩ | ⟨h1, _⟩
          · exact h1 c hc (by omega)
          · omega
        exact ⟨le_rfl, hv_lt, hBv, hch_all, le_rfl, by simp [kthAnc_zero]⟩
      · simp only [hBv, hN, and_false, ↓reduceIte, TimeM.ret_pure]
        have hle := (hdl_inv v hv_lt).1
        have hspec := (hdl_inv v hv_lt).2.2 (by omega)
        exact ⟨by omega, by omega, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩
    have hdlv_ltB : sv < B → step1.ret.2 = parent.size := by
      intro hltB
      dsimp only [step1, finalizeDescLeaf]
      simp only [show ¬ (B ≤ sv ∧ dlv0 = parent.size) by omega, ↓reduceIte, TimeM.ret_pure]
      apply (hdl_inv v hv_lt).2.1.mpr
      left
      refine ⟨by omega, fun c hc hcv => ?_⟩
      have := hsub_ge_child v hv_lt c hc hcv
      omega
    have hp_le : parent.getD v 0 ≤ v := hf.le hv_lt
    by_cases hpv : parent.getD v 0 = v
    · simp only [hpv, ↓reduceIte]
      have hsub_inv' : ∀ u < parent.size,
          subSz.getD u 0 =
            1 + (((children.getD u #[]).toList.filter (fun c => decide (v ≤ c))).map
              (fun c => subSz.getD c 0)).sum := by
        intro u hu
        have hnot : v ∉ (children.getD u #[]).toList := by
          intro hm; have := ((hch u hu).2 v).mp hm; omega
        rw [list_filter_ge_of_not_mem hnot]
        exact hsub_inv u hu
      have hht_inv' : ∀ u < parent.size,
          (∀ c ∈ (children.getD u #[]).toList, v ≤ c → height.getD c 0 + 1 ≤ height.getD u 0) ∧
          (height.getD u 0 = 0 ∨
            (heavy.getD u 0 ∈ (children.getD u #[]).toList ∧ v ≤ heavy.getD u 0 ∧
              height.getD u 0 = height.getD (heavy.getD u 0) 0 + 1)) := by
        intro u hu
        refine ⟨fun c hc hcv => ?_, ?_⟩
        · have hne : c ≠ v := by intro h; subst h; have := ((hch u hu).2 c).mp hc; omega
          exact (hht_inv u hu).1 c hc (by omega)
        · rcases (hht_inv u hu).2 with h0 | ⟨hm, hge, heq⟩
          · exact Or.inl h0
          · exact Or.inr ⟨hm, by omega, heq⟩
      have hdl_inv' : ∀ u < parent.size,
          step1.ret.1.getD u 0 ≤ parent.size ∧
          (step1.ret.1.getD u 0 = parent.size ↔
            (u < v ∧ ∀ c ∈ (children.getD u #[]).toList, v ≤ c → subSz.getD c 0 < B) ∨
            (v ≤ u ∧ subSz.getD u 0 < B)) ∧
          (step1.ret.1.getD u 0 < parent.size →
            let w := step1.ret.1.getD u 0
            v ≤ w ∧ B ≤ subSz.getD w 0 ∧
            (∀ c ∈ (children.getD w #[]).toList, subSz.getD c 0 < B) ∧
            depth.getD u 0 ≤ depth.getD w 0 ∧
            kthAnc parent (depth.getD w 0 - depth.getD u 0) w = u) := by
        intro u hu
        by_cases huv : u = v
        · subst huv
          rw [hstep1_get_v]
          by_cases hBv : B ≤ sv
          · obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ := hdlv_spec hBv
            exact ⟨by omega, ⟨fun h => by omega, fun h => by
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega⟩,
              fun _ => ⟨hw1, hw3, hw4, hw5, hw6⟩⟩
          · have hltB : sv < B := by omega
            rw [hdlv_ltB hltB]
            exact ⟨le_rfl, ⟨fun _ => Or.inr ⟨le_rfl, hltB⟩, fun _ => rfl⟩, fun h => by omega⟩
        · rw [hstep1_get_ne u huv]
          have hnot : v ∉ (children.getD u #[]).toList := by
            intro hm; have := ((hch u hu).2 v).mp hm; omega
          refine ⟨(hdl_inv u hu).1, ?_, fun hlt => ?_⟩
          · rw [(hdl_inv u hu).2.1]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · left; refine ⟨by omega, fun c hc hcv => h2 c hc ?_⟩
                have hne : c ≠ v := fun h => hnot (h ▸ hc)
                omega
              · right; exact ⟨by omega, h2⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · left; exact ⟨by omega, fun c hc hcv => h2 c hc (by omega)⟩
              · right; exact ⟨by omega, h2⟩
          · have hsp := (hdl_inv u hu).2.2 hlt
            exact ⟨by omega, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2⟩
      have hsub := ih (by omega) subSz height heavy step1.ret.1 hs_sz hh_sz hv_sz hstep1_sz
        hsub_inv' hht_inv' hdl_inv'
      exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, by omega,
        hsub.2.2.2.2.2.1, hsub.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.2⟩
    · simp only [hpv, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
      set p := parent.getD v 0
      have hp_lt_v : p < v := by omega
      have hv_in_chp : v ∈ (children.getD p #[]).toList :=
        ((hch p (by omega)).2 v).mpr ⟨hv_lt, rfl, by omega⟩
      set subSz' := subSz.setIfInBounds p (subSz.getD p 0 + sv)
      have hs'_sz : subSz'.size = parent.size := by rw [Array.size_setIfInBounds, hs_sz]
      have hsub'_ne : ∀ u, u ≠ p → subSz'.getD u 0 = subSz.getD u 0 := fun u hne =>
        array_getD_setIfInBounds_ne subSz p u _ hne
      have hsub'_p : subSz'.getD p 0 = subSz.getD p 0 + sv :=
        array_getD_setIfInBounds_eq subSz p _ (by omega)
      have hsub_inv' : ∀ u < parent.size,
          subSz'.getD u 0 =
            1 + (((children.getD u #[]).toList.filter (fun c => decide (v ≤ c))).map
              (fun c => subSz'.getD c 0)).sum := by
        intro u hu
        have hmap_eq : ∀ xs : List ℕ, (∀ c ∈ xs, v ≤ c) →
            xs.map (fun c => subSz'.getD c 0) = xs.map (fun c => subSz.getD c 0) := by
          intro xs hxs
          apply List.map_congr_left
          intro c hc; exact hsub'_ne c (by have := hxs c hc; omega)
        by_cases hup : u = p
        · subst u
          rw [hsub'_p, list_filter_ge_of_pairwise_mem (hch p hu).1 hv_in_chp, List.map_cons,
            List.sum_cons, hsub'_ne v (by omega), hmap_eq _ (fun c hc => by
              have := (List.mem_filter.mp hc).2; simp at this; omega), hsub_inv p hu]
          omega
        · have hnot : v ∉ (children.getD u #[]).toList := by
            intro hm; have := ((hch u hu).2 v).mp hm; exact hup this.2.1.symm
          rw [hsub'_ne u hup, list_filter_ge_of_not_mem hnot, hmap_eq _ (fun c hc => by
            have := (List.mem_filter.mp hc).2; simp at this; omega)]
          exact hsub_inv u hu
      set stepH := updateHeightHeavy p v (height.getD v 0) (height.getD p 0) height heavy
      have hstepH_time : stepH.time ≤ 2 := by
        dsimp only [stepH, updateHeightHeavy]; split_ifs <;> simp [arrSetT_time]
      have hstepH_sz1 : stepH.ret.1.size = parent.size := by
        dsimp only [stepH, updateHeightHeavy]
        split_ifs <;> simp [arrSetT_ret, Array.size_setIfInBounds, hh_sz]
      have hstepH_sz2 : stepH.ret.2.size = parent.size := by
        dsimp only [stepH, updateHeightHeavy]
        split_ifs <;> simp [arrSetT_ret, Array.size_setIfInBounds, hv_sz]
      have hstepH_ne : ∀ u, u ≠ p →
          stepH.ret.1.getD u 0 = height.getD u 0 ∧ stepH.ret.2.getD u 0 = heavy.getD u 0 := by
        intro u hne
        dsimp only [stepH, updateHeightHeavy]; split_ifs
        · simp only [TimeM.ret_bind, TimeM.ret_pure, arrSetT_ret]
          exact ⟨array_getD_setIfInBounds_ne height p u _ hne,
            array_getD_setIfInBounds_ne heavy p u _ hne⟩
        · exact ⟨rfl, rfl⟩
      have hht_inv' : ∀ u < parent.size,
          (∀ c ∈ (children.getD u #[]).toList, v ≤ c →
            stepH.ret.1.getD c 0 + 1 ≤ stepH.ret.1.getD u 0) ∧
          (stepH.ret.1.getD u 0 = 0 ∨
            (stepH.ret.2.getD u 0 ∈ (children.getD u #[]).toList ∧ v ≤ stepH.ret.2.getD u 0 ∧
              stepH.ret.1.getD u 0 = stepH.ret.1.getD (stepH.ret.2.getD u 0) 0 + 1)) := by
        intro u hu
        by_cases hup : u = p
        · subst u
          dsimp only [stepH, updateHeightHeavy]
          by_cases hgt : height.getD v 0 + 1 > height.getD p 0
          · simp only [hgt, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, arrSetT_ret]
            have hhp : (height.setIfInBounds p (height.getD v 0 + 1)).getD p 0 =
                height.getD v 0 + 1 := array_getD_setIfInBounds_eq height p _ (by omega)
            have hvp : (heavy.setIfInBounds p v).getD p 0 = v :=
              array_getD_setIfInBounds_eq heavy p _ (by omega)
            rw [hhp, hvp]
            refine ⟨fun c hc hcv => ?_, Or.inr ⟨hv_in_chp, le_rfl, ?_⟩⟩
            · have hhc : (height.setIfInBounds p (height.getD v 0 + 1)).getD c 0 =
                  height.getD c 0 := array_getD_setIfInBounds_ne height p c _ (by omega)
              rw [hhc]
              by_cases hcv' : c = v
              · subst hcv'; exact le_rfl
              · have := (hht_inv p hu).1 c hc (by omega); omega
            · have hne := array_getD_setIfInBounds_ne height p v (height.getD v 0 + 1) (by omega)
              exact congrArg (· + 1) hne.symm
          · simp only [hgt, ↓reduceIte, TimeM.ret_pure]
            refine ⟨fun c hc hcv => ?_, ?_⟩
            · by_cases hcv' : c = v
              · subst hcv'; omega
              · exact (hht_inv p hu).1 c hc (by omega)
            · rcases (hht_inv p hu).2 with h0 | ⟨hm, hge, heq⟩
              · exact Or.inl h0
              · exact Or.inr ⟨hm, by omega, heq⟩
        · obtain ⟨h1, h2⟩ := hstepH_ne u hup
          rw [h1, h2]
          have hnot : v ∉ (children.getD u #[]).toList := by
            intro hm; have := ((hch u hu).2 v).mp hm; exact hup this.2.1.symm
          refine ⟨fun c hc hcv => ?_, ?_⟩
          · rw [(hstepH_ne c (by omega)).1]
            have hne : c ≠ v := fun h => hnot (h ▸ hc)
            exact (hht_inv u hu).1 c hc (by omega)
          · rcases (hht_inv u hu).2 with h0 | ⟨hm, hge, heq⟩
            · exact Or.inl h0
            · exact Or.inr ⟨hm, by omega, by rw [(hstepH_ne _ (by omega)).1]; exact heq⟩
      set stepDL := updateParentDescLeaf B sv p step1.ret.2 step1.ret.1
      have hstepDL_time : stepDL.time ≤ 1 := by
        dsimp only [stepDL, updateParentDescLeaf]; split_ifs <;> simp [arrSetT_time]
      have hstepDL_sz : stepDL.ret.size = parent.size := by
        dsimp only [stepDL, updateParentDescLeaf]
        split_ifs <;> simp [arrSetT_ret, Array.size_setIfInBounds, hstep1_sz]
      have hstepDL_ne_p : ∀ u, u ≠ p → stepDL.ret.getD u 0 = step1.ret.1.getD u 0 := by
        intro u hne
        dsimp only [stepDL, updateParentDescLeaf]; split_ifs
        · simp only [arrSetT_ret]; exact array_getD_setIfInBounds_ne step1.ret.1 p u _ hne
        · rfl
      have hdl_inv' : ∀ u < parent.size,
          stepDL.ret.getD u 0 ≤ parent.size ∧
          (stepDL.ret.getD u 0 = parent.size ↔
            (u < v ∧ ∀ c ∈ (children.getD u #[]).toList, v ≤ c → subSz'.getD c 0 < B) ∨
            (v ≤ u ∧ subSz'.getD u 0 < B)) ∧
          (stepDL.ret.getD u 0 < parent.size →
            let w := stepDL.ret.getD u 0
            v ≤ w ∧ B ≤ subSz'.getD w 0 ∧
            (∀ c ∈ (children.getD w #[]).toList, subSz'.getD c 0 < B) ∧
            depth.getD u 0 ≤ depth.getD w 0 ∧
            kthAnc parent (depth.getD w 0 - depth.getD u 0) w = u) := by
        intro u hu
        by_cases hup : u = p
        · subst u
          by_cases hBv : B ≤ sv
          · have hget_p : stepDL.ret.getD p 0 = step1.ret.2 := by
              dsimp only [stepDL, updateParentDescLeaf]; simp only [hBv, ↓reduceIte, arrSetT_ret]
              exact array_getD_setIfInBounds_eq step1.ret.1 p _ (by omega)
            rw [hget_p]
            obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ := hdlv_spec hBv
            have hdep_v : depth.getD v 0 = depth.getD p 0 + 1 := (hdep v hv_lt).2 hp_lt_v
            have hanc_u :
                kthAnc parent (depth.getD step1.ret.2 0 - depth.getD p 0) step1.ret.2 = p := by
              rw [show depth.getD step1.ret.2 0 - depth.getD p 0 =
                (depth.getD step1.ret.2 0 - depth.getD v 0) + 1 by omega,
                kthAnc_succ_right, hw6]
            refine ⟨by omega, ⟨fun h => by omega, fun h => ?_⟩, fun _ => ?_⟩
            · rcases h with ⟨_, hall⟩ | ⟨hge, _⟩
              · have := hall v hv_in_chp le_rfl; rw [hsub'_ne v (by omega)] at this; omega
              · omega
            · refine ⟨hw1, by rw [hsub'_ne _ (by omega)]; exact hw3, fun c hc => ?_,
                by omega, hanc_u⟩
              have hcgt := (hch_gt _ hw2 c hc).1
              rw [hsub'_ne c (by omega)]; exact hw4 c hc
          · have hltB : sv < B := by omega
            have hget_p : stepDL.ret.getD p 0 = descLeaf.getD p 0 := by
              dsimp only [stepDL, updateParentDescLeaf]
              simp only [hBv, ↓reduceIte, TimeM.ret_pure]
              exact hstep1_get_ne p (by omega)
            rw [hget_p]
            refine ⟨(hdl_inv p hu).1, ?_, fun hlt => ?_⟩
            · rw [(hdl_inv p hu).2.1]
              constructor
              · rintro (⟨_, hall⟩ | ⟨hge, _⟩)
                · left; refine ⟨hp_lt_v, fun c hc hcv => ?_⟩
                  rw [hsub'_ne c (by omega)]
                  by_cases hcv' : c = v
                  · subst hcv'; exact hltB
                  · exact hall c hc (by omega)
                · omega
              · rintro (⟨_, hall⟩ | ⟨hge, _⟩)
                · left; refine ⟨by omega, fun c hc hcv => ?_⟩
                  have := hall c hc (by omega); rwa [hsub'_ne c (by omega)] at this
                · omega
            · have hsp := (hdl_inv p hu).2.2 hlt
              refine ⟨by omega, by rw [hsub'_ne _ (by omega)]; exact hsp.2.1, fun c hc => ?_,
                hsp.2.2.2.1, hsp.2.2.2.2⟩
              have hcgt := (hch_gt _ hlt c hc).1
              rw [hsub'_ne c (by omega)]; exact hsp.2.2.1 c hc
        · rw [hstepDL_ne_p u hup]
          by_cases huv : u = v
          · subst u
            rw [hstep1_get_v, hsub'_ne v (by omega)]
            by_cases hBv : B ≤ sv
            · obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ := hdlv_spec hBv
              refine ⟨by omega, ⟨fun h => by omega, fun h => ?_⟩, fun _ => ?_⟩
              · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
              · refine ⟨hw1, by rw [hsub'_ne _ (by omega)]; exact hw3, fun c hc => ?_, hw5, hw6⟩
                have hcgt := (hch_gt _ hw2 c hc).1
                rw [hsub'_ne c (by omega)]; exact hw4 c hc
            · have hltB : sv < B := by omega
              rw [hdlv_ltB hltB]
              exact ⟨le_rfl, ⟨fun _ => Or.inr ⟨le_rfl, hltB⟩, fun _ => rfl⟩, fun h => by omega⟩
          · rw [hstep1_get_ne u huv, hsub'_ne u hup]
            have hnot : v ∉ (children.getD u #[]).toList := by
              intro hm; have := ((hch u hu).2 v).mp hm; exact hup this.2.1.symm
            refine ⟨(hdl_inv u hu).1, ?_, fun hlt => ?_⟩
            · rw [(hdl_inv u hu).2.1]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · left; refine ⟨by omega, fun c hc hcv => ?_⟩
                  have hne : c ≠ v := fun h => hnot (h ▸ hc)
                  rw [hsub'_ne c (by omega)]; exact h2 c hc (by omega)
                · right; exact ⟨by omega, h2⟩
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · left; refine ⟨by omega, fun c hc hcv => ?_⟩
                  have := h2 c hc (by omega); rwa [hsub'_ne c (by omega)] at this
                · right; exact ⟨by omega, h2⟩
            · have hsp := (hdl_inv u hu).2.2 hlt
              refine ⟨by omega, by rw [hsub'_ne _ (by omega)]; exact hsp.2.1, fun c hc => ?_,
                hsp.2.2.2.1, hsp.2.2.2.2⟩
              have hcgt := (hch_gt _ hlt c hc).1
              rw [hsub'_ne c (by omega)]; exact hsp.2.2.1 c hc
      have hsub := ih (by omega) subSz' stepH.ret.1 stepH.ret.2 stepDL.ret
        hs'_sz hstepH_sz1 hstepH_sz2 hstepDL_sz hsub_inv' hht_inv' hdl_inv'
      exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, by omega,
        hsub.2.2.2.2.2.1, hsub.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.2⟩

/-- Full specification of `buildForestMeta`: $O(N)$ time, $O(N)$ space, exact invariants,
ancestor depth/height bounds, and `numMacroLeaves * B ≤ N`. -/
theorem buildForestMeta_spec (parent : Array ℕ) (B : ℕ) (hf : IsTopoForest parent) :
    let m := (buildForestMeta parent B).ret
    let N := parent.size
    (buildForestMeta parent B).time ≤ 25 * N + 5 ∧
    m.depth.size = N ∧ m.treeRoot.size = N ∧ m.children.size = N ∧
    m.subSz.size = N ∧ m.height.size = N ∧ m.heavy.size = N ∧ m.descLeaf.size = N ∧
    nestedArraySpace m.children ≤ 2 * N ∧
    (∀ u < N, m.depth.getD u 0 ≤ u ∧
      (parent.getD u 0 = u → m.depth.getD u 0 = 0 ∧ m.treeRoot.getD u 0 = u) ∧
      (parent.getD u 0 < u →
        m.depth.getD u 0 = m.depth.getD (parent.getD u 0) 0 + 1 ∧
        m.treeRoot.getD u 0 = m.treeRoot.getD (parent.getD u 0) 0)) ∧
    (∀ u < N, ∀ k, m.depth.getD u 0 ≤ k → kthAnc parent k u = m.treeRoot.getD u 0) ∧
    (∀ u < N, ∀ k ≤ m.depth.getD u 0,
      m.depth.getD (kthAnc parent k u) 0 = m.depth.getD u 0 - k ∧
      k ≤ m.height.getD (kthAnc parent k u) 0) ∧
    (∀ u < N, (m.children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (m.children.getD u #[]).toList ↔ c < N ∧ parent.getD c 0 = u ∧ c ≠ u) ∧
    (∀ u < N, m.subSz.getD u 0 =
      1 + ((m.children.getD u #[]).toList.map (fun c => m.subSz.getD c 0)).sum) ∧
    (∀ u < N,
      (∀ c ∈ (m.children.getD u #[]).toList, m.height.getD c 0 + 1 ≤ m.height.getD u 0) ∧
      (0 < m.height.getD u 0 →
        m.heavy.getD u 0 ∈ (m.children.getD u #[]).toList ∧
        m.height.getD u 0 = m.height.getD (m.heavy.getD u 0) 0 + 1)) ∧
    (∀ u < N, B ≤ m.subSz.getD u 0 →
      let w := m.descLeaf.getD u 0
      w < N ∧ isMacroLeafAt m B w ∧
      m.depth.getD u 0 ≤ m.depth.getD w 0 ∧
      kthAnc parent (m.depth.getD w 0 - m.depth.getD u 0) w = u) := by
  unfold buildForestMeta
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
    arrMkT_ret, arrMkT_time]
  set N := parent.size
  have hfwd := buildForwardAux_spec parent hf 0 N #[] #[] (Array.replicate N #[])
    (by omega) rfl rfl Array.size_replicate
    (by rw [nestedArraySpace_replicate_empty]; omega)
    (fun _ hu => by omega)
    (fun u hu => by
      have hget : (Array.replicate N (#[] : Array ℕ)).getD u #[] = #[] := by
        simp [Array.getD]
      rw [hget]; exact ⟨List.Pairwise.nil, fun c => by simp⟩)
  dsimp only at hfwd
  set fwd := (buildForwardAux parent 0 N #[] #[] (Array.replicate N #[])).ret
  have hdep_short : ∀ u < N,
      (parent.getD u 0 = u → fwd.1.getD u 0 = 0) ∧
      (parent.getD u 0 < u → fwd.1.getD u 0 = fwd.1.getD (parent.getD u 0) 0 + 1) :=
    fun u hu => ⟨fun h => ((hfwd.2.2.2.2.2.1 u hu).2.1 h).1,
      fun h => ((hfwd.2.2.2.2.2.1 u hu).2.2 h).1⟩
  have hbwd := buildBackwardAux_spec parent B hf fwd.1 fwd.2.2 hdep_short
    hfwd.2.2.2.2.2.2 N le_rfl (Array.replicate N 1) (Array.replicate N 0)
    (Array.replicate N 0) (Array.replicate N N)
    Array.size_replicate Array.size_replicate Array.size_replicate Array.size_replicate
    (fun u hu => by
      have hflt : (fwd.2.2.getD u #[]).toList.filter (fun c => decide (N ≤ c)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc; have := ((hfwd.2.2.2.2.2.2 u hu).2 c).mp hc; simp; omega
      have huN : u < N := hu
      rw [hflt]; simp [Array.getD, huN])
    (fun u hu => by
      refine ⟨fun c hc hge => ?_, Or.inl (by simp [Array.getD])⟩
      have := ((hfwd.2.2.2.2.2.2 u hu).2 c).mp hc; omega)
    (fun u hu => by
      have huN : u < N := hu
      have hget : (Array.replicate N N).getD u 0 = N := by
        simp [Array.getD, huN]
      rw [hget]
      refine ⟨le_rfl, ⟨fun _ => Or.inl ⟨hu, fun c hc hge => ?_⟩, fun _ => rfl⟩, fun h => by omega⟩
      have := ((hfwd.2.2.2.2.2.2 u hu).2 c).mp hc; omega)
  dsimp only at hbwd
  obtain ⟨_, hroot_anc, hdep_kth⟩ := depth_and_root_props hf hfwd.2.2.2.2.2.1
  have hht_kth : ∀ u < N, ∀ k ≤ fwd.1.getD u 0,
      k ≤ (buildBackwardAux parent B N (Array.replicate N 1) (Array.replicate N 0)
        (Array.replicate N 0) (Array.replicate N N)).ret.2.1.getD (kthAnc parent k u) 0 := by
    intro u hu k
    induction k generalizing u with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hp_le := hf.le hu
      by_cases hpu : parent.getD u 0 = u
      · have hd0 := ((hfwd.2.2.2.2.2.1 u hu).2.1 hpu).1; omega
      · have hplt : parent.getD u 0 < u := by omega
        have hd1 := ((hfwd.2.2.2.2.2.1 u hu).2.2 hplt).1
        have hku_lt : kthAnc parent k u < N := kthAnc_lt hf k hu
        have hdep_ku : fwd.1.getD (kthAnc parent k u) 0 = fwd.1.getD u 0 - k :=
          hdep_kth u hu k (by omega)
        have hne_root : parent.getD (kthAnc parent k u) 0 ≠ kthAnc parent k u := by
          intro hrt
          have := ((hfwd.2.2.2.2.2.1 _ hku_lt).2.1 hrt).1
          omega
        have hmem_ch : kthAnc parent k u ∈
            (fwd.2.2.getD (parent.getD (kthAnc parent k u) 0) #[]).toList :=
          ((hfwd.2.2.2.2.2.2 _ (by have := hf.le hku_lt; omega)).2 _).mpr
            ⟨hku_lt, rfl, hne_root.symm⟩
        have hstep := (hbwd.2.2.2.2.2.2.1 _ (by have := hf.le hku_lt; omega)).1 _ hmem_ch
        have hprev := ih u hu (by omega)
        rw [kthAnc_succ_right]
        omega
  refine ⟨by omega, hfwd.1, hfwd.2.1, hfwd.2.2.1, hbwd.1, hbwd.2.1, hbwd.2.2.1, hbwd.2.2.2.1,
    hfwd.2.2.2.2.1, hfwd.2.2.2.2.2.1, hroot_anc, fun u hu k hk => ⟨hdep_kth u hu k hk,
    hht_kth u hu k hk⟩, hfwd.2.2.2.2.2.2, hbwd.2.2.2.2.2.1, hbwd.2.2.2.2.2.2.1,
    fun u hu hBu => by
      have hsp := hbwd.2.2.2.2.2.2.2 u hu hBu
      exact ⟨hsp.1, ⟨hsp.2.1, hsp.2.2.1⟩, hsp.2.2.2.1, hsp.2.2.2.2⟩⟩

/-- Disjointness of macro-leaf subtrees: the total number of macro-leaves `v < N`
satisfies `numMacroLeaves * B ≤ N`. -/
theorem macroLeaves_mul_B_le {parent : Array ℕ} {m : ForestMeta} {B : ℕ}
    (hf : IsTopoForest parent)
    (hch : ∀ u < parent.size,
      (m.children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (m.children.getD u #[]).toList ↔ c < parent.size ∧ parent.getD c 0 = u ∧ c ≠ u)
    (hsub : ∀ u < parent.size,
      m.subSz.getD u 0 =
        1 + ((m.children.getD u #[]).toList.map (fun c => m.subSz.getD c 0)).sum) :
    ((List.range parent.size).countP (fun v =>
      decide (B ≤ m.subSz.getD v 0 ∧
        (m.children.getD v #[]).toList.all (fun c => decide (m.subSz.getD c 0 < B))))) * B ≤
      parent.size := by
  set N := parent.size
  set isML : ℕ → Bool := fun v =>
    decide (B ≤ m.subSz.getD v 0 ∧
      (m.children.getD v #[]).toList.all (fun c => decide (m.subSz.getD c 0 < B)))
  have hsubMl_exists : ∀ d ≤ N,
      let k := N - d
      ∃ subMl : ℕ → ℕ,
        (∀ u, k ≤ u → u < N →
          subMl u = (if isML u then 1 else 0) +
            ((m.children.getD u #[]).toList.map subMl).sum ∧
          subMl u * B ≤ m.subSz.getD u 0) ∧
        let front := (List.range N).filter (fun u =>
          decide (k ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k)))
        (front.map (fun u => m.subSz.getD u 0)).sum = d ∧
        (front.map subMl).sum = ((List.range N).filter (fun v => decide (k ≤ v))).countP isML := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun u hu1 hu2 => by omega, ?_, ?_⟩
      · rw [Nat.sub_zero]
        have hempty : (List.range N).filter (fun u =>
            decide (N ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < N))) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro u hu; rw [List.mem_range] at hu; simp; omega
        rw [hempty]; rfl
      · rw [Nat.sub_zero]
        have hempty1 : (List.range N).filter (fun u =>
            decide (N ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < N))) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro u hu; rw [List.mem_range] at hu; simp; omega
        have hempty2 : (List.range N).filter (fun v => decide (N ≤ v)) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro v hv; rw [List.mem_range] at hv; simp; omega
        rw [hempty1, hempty2]; rfl
    | succ d ih =>
      intro hd
      obtain ⟨subMl, hml, hsum_d, hcnt_d⟩ := ih (by omega)
      dsimp only at hml hsum_d hcnt_d ⊢
      set k := N - (d + 1)
      have hk_lt : k < N := by omega
      have hk1 : N - d = k + 1 := by omega
      rw [hk1] at hml hsum_d hcnt_d
      have hch_gt : ∀ c ∈ (m.children.getD k #[]).toList, k < c ∧ c < N := by
        intro c hc
        obtain ⟨hcN, hpc, hne⟩ := ((hch k hk_lt).2 c).mp hc
        have := hf.le hcN; omega
      set valK : ℕ := (if isML k then 1 else 0) +
        ((m.children.getD k #[]).toList.map subMl).sum
      set subMl' : ℕ → ℕ := fun u => if u = k then valK else subMl u
      have hsubMl'_gt : ∀ u, k < u → subMl' u = subMl u := fun u hu => by
        dsimp only [subMl']; simp [show u ≠ k by omega]
      have hch_map_eq : (m.children.getD k #[]).toList.map subMl' =
          (m.children.getD k #[]).toList.map subMl :=
        List.map_congr_left (fun c hc => hsubMl'_gt c (hch_gt c hc).1)
      have hvalK_le : valK * B ≤ m.subSz.getD k 0 := by
        have hsum_ch_le : ((m.children.getD k #[]).toList.map subMl).sum * B ≤
            ((m.children.getD k #[]).toList.map (fun c => m.subSz.getD c 0)).sum := by
          have hgen : ∀ xs : List ℕ, (∀ c ∈ xs, subMl c * B ≤ m.subSz.getD c 0) →
              (xs.map subMl).sum * B ≤ (xs.map (fun c => m.subSz.getD c 0)).sum := by
            intro xs
            induction xs with
            | nil => intro _; simp
            | cons c tl ihtl =>
              intro hall
              simp only [List.map_cons, List.sum_cons, Nat.add_mul]
              have h1 := hall c (by simp)
              have h2 := ihtl (fun x hx => hall x (by simp [hx]))
              omega
          exact hgen _ (fun c hc => (hml c (by have := (hch_gt c hc).1; omega)
            (hch_gt c hc).2).2)
        have hsub_k := hsub k hk_lt
        by_cases hmlk : isML k = true
        · have hmlk' : B ≤ m.subSz.getD k 0 ∧
              ∀ c ∈ (m.children.getD k #[]).toList, m.subSz.getD c 0 < B := by
            dsimp only [isML] at hmlk
            rw [decide_eq_true_eq, List.all_eq_true] at hmlk
            exact ⟨hmlk.1, fun c hc => of_decide_eq_true (hmlk.2 c hc)⟩
          have hch_zero : ((m.children.getD k #[]).toList.map subMl).sum = 0 := by
            apply list_sum_eq_zero'
            intro x hx
            rw [List.mem_map] at hx
            obtain ⟨c, hc, rfl⟩ := hx
            have hc1 := (hml c (by have := (hch_gt c hc).1; omega) (hch_gt c hc).2).2
            have hc2 := hmlk'.2 c hc
            by_contra hne0
            have h1 : 1 * B ≤ subMl c * B := Nat.mul_le_mul_right B (by omega)
            omega
          dsimp only [valK]
          simp only [hmlk, ↓reduceIte, hch_zero, Nat.add_zero, Nat.one_mul]
          exact hmlk'.1
        · dsimp only [valK]
          simp only [hmlk, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          omega
      have hfront_perm :
          ((List.range N).filter (fun u =>
            decide (k ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k))) ++
            (m.children.getD k #[]).toList).Perm
          (k :: (List.range N).filter (fun u =>
            decide (k + 1 ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k + 1)))) := by
        have hnd1 : ((List.range N).filter (fun u =>
            decide (k ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k))) ++
            (m.children.getD k #[]).toList).Nodup := by
          rw [List.nodup_append]
          refine ⟨List.nodup_range.filter _, (hch k hk_lt).1.nodup, fun a ha b hb heq => ?_⟩
          subst heq
          have ha' := (List.mem_filter.mp ha).2
          have hb' := ((hch k hk_lt).2 a).mp hb
          simp only [decide_eq_true_eq] at ha'
          omega
        have hnd2 : (k :: (List.range N).filter (fun u =>
            decide (k + 1 ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k + 1)))).Nodup := by
          rw [List.nodup_cons]
          refine ⟨?_, List.nodup_range.filter _⟩
          intro hm; have := (List.mem_filter.mp hm).2; simp only [decide_eq_true_eq] at this; omega
        refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (fun x => ?_)
        rw [List.mem_append, List.mem_cons, List.mem_filter, List.mem_filter, List.mem_range,
          (hch k hk_lt).2 x]
        simp only [decide_eq_true_eq]
        have hpk := hf.le hk_lt
        by_cases hxk : x = k
        · subst hxk; constructor
          · intro _; exact Or.inl rfl
          · intro _; left; exact ⟨hk_lt, le_rfl, by omega⟩
        · constructor
          · rintro (⟨hxN, hxk', hp⟩ | ⟨hxN, hpx, _⟩)
            · right; exact ⟨hxN, by omega, by omega⟩
            · right; have hlt := hf.le hxN; exact ⟨hxN, by omega, Or.inr (by omega)⟩
          · rintro (rfl | ⟨hxN, hxk', hp⟩)
            · exact absurd rfl hxk
            · by_cases hpx : parent.getD x 0 = k
              · right; exact ⟨hxN, hpx, hxk⟩
              · left; exact ⟨hxN, by omega, by omega⟩
      have hsum_eq :
          (((List.range N).filter (fun u =>
            decide (k ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k)))).map
            (fun u => m.subSz.getD u 0)).sum +
          ((m.children.getD k #[]).toList.map (fun c => m.subSz.getD c 0)).sum =
          m.subSz.getD k 0 +
          (((List.range N).filter (fun u =>
            decide (k + 1 ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k + 1)))).map
            (fun u => m.subSz.getD u 0)).sum := by
        have h := list_perm_sum_eq' (hfront_perm.map (fun u => m.subSz.getD u 0))
        simpa [List.map_append, List.sum_append] using h
      have hml_sum_eq :
          (((List.range N).filter (fun u =>
            decide (k ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k)))).map subMl').sum +
          ((m.children.getD k #[]).toList.map subMl').sum =
          subMl' k +
          (((List.range N).filter (fun u =>
            decide (k + 1 ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k + 1)))).map
            subMl').sum := by
        have h := list_perm_sum_eq' (hfront_perm.map subMl')
        simpa [List.map_append, List.sum_append] using h
      have hprev_map_eq :
          ((List.range N).filter (fun u =>
            decide (k + 1 ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k + 1)))).map subMl' =
          ((List.range N).filter (fun u =>
            decide (k + 1 ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k + 1)))).map subMl := by
        apply List.map_congr_left
        intro u hu
        have hu' := (List.mem_filter.mp hu).2
        simp only [decide_eq_true_eq] at hu'
        exact hsubMl'_gt u (by omega)
      have hge_eq : (List.range N).filter (fun v => decide (k ≤ v)) =
          k :: (List.range N).filter (fun v => decide (k + 1 ≤ v)) :=
        list_filter_ge_of_pairwise_mem List.pairwise_lt_range (List.mem_range.mpr hk_lt)
      have hcnt_step : ((List.range N).filter (fun v => decide (k ≤ v))).countP isML =
          (if isML k then 1 else 0) +
            ((List.range N).filter (fun v => decide (k + 1 ≤ v))).countP isML := by
        rw [hge_eq, List.countP_cons]; split_ifs <;> omega
      have hsub_k := hsub k hk_lt
      refine ⟨subMl', ?_, by omega, ?_⟩
      · intro u hu1 hu2
        by_cases huk : u = k
        · subst u
          have heq : subMl' k = valK := by dsimp only [subMl']; simp
          rw [heq, hch_map_eq]
          exact ⟨rfl, hvalK_le⟩
        · rw [hsubMl'_gt u (by omega)]
          have hmap_u : (m.children.getD u #[]).toList.map subMl' =
              (m.children.getD u #[]).toList.map subMl := by
            apply List.map_congr_left
            intro c hc
            obtain ⟨hcN, hpc, hne⟩ := ((hch u hu2).2 c).mp hc
            have := hf.le hcN
            exact hsubMl'_gt c (by omega)
          rw [hmap_u]
          exact hml u (by omega) hu2
      · rw [hch_map_eq, hprev_map_eq, hcnt_d] at hml_sum_eq
        have heq_k : subMl' k = valK := by dsimp only [subMl']; simp
        rw [heq_k] at hml_sum_eq
        dsimp only [valK] at hml_sum_eq
        omega
  obtain ⟨subMl, hml, hsumN, hcntN⟩ := hsubMl_exists N le_rfl
  rw [Nat.sub_self] at hml hsumN hcntN
  have hflt_all : (List.range N).filter (fun v => decide (0 ≤ v)) = List.range N := by
    apply List.filter_eq_self.mpr; intro v _; simp
  rw [hflt_all] at hcntN
  set front0 := (List.range N).filter (fun u =>
    decide (0 ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < 0)))
  have hmul_le : (front0.map subMl).sum * B ≤ (front0.map (fun u => m.subSz.getD u 0)).sum := by
    have hgen : ∀ xs : List ℕ, (∀ u ∈ xs, subMl u * B ≤ m.subSz.getD u 0) →
        (xs.map subMl).sum * B ≤ (xs.map (fun u => m.subSz.getD u 0)).sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons u tl ihtl =>
        intro hall
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        have h1 := hall u (by simp)
        have h2 := ihtl (fun x hx => hall x (by simp [hx]))
        omega
    exact hgen front0 (fun u hu => (hml u (Nat.zero_le _)
      (List.mem_range.mp (List.mem_filter.mp hu).1)).2)
  rw [hcntN, hsumN] at hmul_le
  exact hmul_le

end Papers.arxiv_1901_10722


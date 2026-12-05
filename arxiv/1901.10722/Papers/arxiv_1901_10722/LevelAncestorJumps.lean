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

public import Papers.arxiv_1901_10722.LevelAncestorLadders

/-!
# Level Ancestor Macro-Leaf Jump Tables

Pass 3 of the Bender–Farach-Colton (2004) $O(N)$-preprocessing, $O(N)$-space, $O(1)$-query
Level Ancestor algorithm: $O(N)$-time/$O(N)$-space DFS jump-pointer table on macro-leaves.
-/

public section

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean

/-! ## Pass 3: Macro-leaf jump-pointer tables (`buildMacroJumps`) -/

/-- Macro-leaf identification and jump-pointer table. -/
@[ext]
structure MacroJumpData where
  /-- Sequential index `0 .. numLeaves - 1` assigned to each macro-leaf. -/
  leafIdx : Array ℕ
  /-- Total number of macro-leaves (`≤ N / B`). -/
  numLeaves : ℕ
  /-- Jump table: `jumps[leafIdx[w]][j] = kthAnc parent (2^j) w` for each macro-leaf `w`. -/
  jumps : Array (Array ℕ)

/-- Corollary of Pass 1: a vertex `v < N` is a macro-leaf iff `B ≤ subSz[v] ∧ descLeaf[v] = v`. -/
theorem descLeaf_eq_self_iff_isMacroLeaf {parent : Array ℕ} {m : ForestMeta} {B : ℕ}
    (hf : IsTopoForest parent)
    (hdep : ∀ u < parent.size,
      (parent.getD u 0 = u → m.depth.getD u 0 = 0) ∧
      (parent.getD u 0 < u → m.depth.getD u 0 = m.depth.getD (parent.getD u 0) 0 + 1))
    (hch : ∀ u < parent.size,
      (m.children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (m.children.getD u #[]).toList ↔ c < parent.size ∧ parent.getD c 0 = u ∧ c ≠ u)
    (hsub : ∀ u < parent.size,
      m.subSz.getD u 0 =
        1 + ((m.children.getD u #[]).toList.map (fun c => m.subSz.getD c 0)).sum)
    (hdl : ∀ u < parent.size, B ≤ m.subSz.getD u 0 →
      let w := m.descLeaf.getD u 0
      w < parent.size ∧ isMacroLeafAt m B w ∧
      m.depth.getD u 0 ≤ m.depth.getD w 0 ∧
      kthAnc parent (m.depth.getD w 0 - m.depth.getD u 0) w = u)
    {v : ℕ} (hv : v < parent.size) :
    (B ≤ m.subSz.getD v 0 ∧ m.descLeaf.getD v 0 = v) ↔ isMacroLeafAt m B v := by
  have hsub_anc : ∀ k w, w < parent.size →
      m.subSz.getD w 0 ≤ m.subSz.getD (kthAnc parent k w) 0 := by
    intro k
    induction k with
    | zero => intro w _; simp [kthAnc_zero]
    | succ k ih =>
      intro w hw
      have hku := kthAnc_lt hf k hw
      have hp_le := hf.le hku
      rw [kthAnc_succ_right]
      by_cases hrt : parent.getD (kthAnc parent k w) 0 = kthAnc parent k w
      · rw [hrt]; exact ih w hw
      · have hmem : kthAnc parent k w ∈
            (m.children.getD (parent.getD (kthAnc parent k w) 0) #[]).toList :=
          ((hch _ (by omega)).2 _).mpr ⟨hku, rfl, Ne.symm hrt⟩
        have hsum := hsub (parent.getD (kthAnc parent k w) 0) (by omega)
        have hle_sum : m.subSz.getD (kthAnc parent k w) 0 ≤
            ((m.children.getD (parent.getD (kthAnc parent k w) 0) #[]).toList.map
              (fun c => m.subSz.getD c 0)).sum := by
          have hmem_map := List.mem_map_of_mem (f := fun c => m.subSz.getD c 0) hmem
          have haux : ∀ xs : List ℕ, ∀ a ∈ xs, a ≤ xs.sum := by
            intro xs
            induction xs with
            | nil => intro _ h; simp at h
            | cons x tl ihtl =>
              intro a ha; rw [List.sum_cons]
              rcases List.mem_cons.mp ha with rfl | htl
              · omega
              · have := ihtl a htl; omega
          exact haux _ _ hmem_map
        have := ih w hw
        omega
  constructor
  · rintro ⟨hBv, heq⟩
    have h := (hdl v hv hBv).2.1
    rwa [heq] at h
  · intro hml
    rw [isMacroLeafAt_iff] at hml
    refine ⟨hml.1, ?_⟩
    have hsp := hdl v hv hml.1
    dsimp only at hsp
    set w := m.descLeaf.getD v 0
    by_contra hne
    have hpos : 0 < m.depth.getD w 0 - m.depth.getD v 0 := by
      by_contra h0
      have hdz : m.depth.getD w 0 - m.depth.getD v 0 = 0 := by omega
      have hanc := hsp.2.2.2
      rw [hdz, kthAnc_zero] at hanc
      exact hne hanc
    set c := kthAnc parent (m.depth.getD w 0 - m.depth.getD v 0 - 1) w
    have hc_lt : c < parent.size := kthAnc_lt hf _ hsp.1
    have hpc : parent.getD c 0 = v := by
      have hanc := hsp.2.2.2
      rw [show m.depth.getD w 0 - m.depth.getD v 0 =
        (m.depth.getD w 0 - m.depth.getD v 0 - 1) + 1 by omega, kthAnc_succ_right] at hanc
      exact hanc
    have hcv_ne : c ≠ v := by
      intro hcv
      have hdep_kth : ∀ k u, u < parent.size → k ≤ m.depth.getD u 0 →
          m.depth.getD (kthAnc parent k u) 0 = m.depth.getD u 0 - k := by
        intro k
        induction k with
        | zero => intro u _ _; simp [kthAnc_zero]
        | succ k ih =>
          intro u hu hk
          have hp_le := hf.le hu
          by_cases hpu : parent.getD u 0 = u
          · have := (hdep u hu).1 hpu; omega
          · have hd1 := (hdep u hu).2 (by omega)
            rw [kthAnc_succ, ih (parent.getD u 0) (by omega) (by omega)]; omega
      have hdc := hdep_kth (m.depth.getD w 0 - m.depth.getD v 0 - 1) w hsp.1 (by omega)
      change m.depth.getD c 0 = _ at hdc
      rw [hcv] at hdc; omega
    have hc_in_ch : c ∈ (m.children.getD v #[]).toList :=
      ((hch v hv).2 c).mpr ⟨hc_lt, hpc, hcv_ne⟩
    have hBc : B ≤ m.subSz.getD c 0 :=
      (isMacroLeafAt_iff m B w |>.mp hsp.2.1).1.trans (hsub_anc _ w hsp.1)
    have := hml.2 c hc_in_ch
    omega

/-- Assign sequential indices `0 .. numLeaves - 1` to macro-leaves
(`B ≤ subSz[v] ∧ descLeaf[v] = v`). -/
private def assignLeafIdsAux (subSz descLeaf : Array ℕ) (B : ℕ) :
    ℕ → ℕ → Array ℕ → ℕ → TimeM ℕ (Array ℕ × ℕ)
  | _, 0, ids, cnt => pure (ids, cnt)
  | v, fuel + 1, ids, cnt => do
    let sv ← arrGetT subSz v
    let dlv ← arrGetT descLeaf v
    if B ≤ sv ∧ dlv = v then
      let ids' ← arrPushT ids cnt
      assignLeafIdsAux subSz descLeaf B (v + 1) fuel ids' (cnt + 1)
    else
      let ids' ← arrPushT ids 0
      assignLeafIdsAux subSz descLeaf B (v + 1) fuel ids' cnt

/-- Fill one jump-pointer row of length `J` from the current root-to-node `path`. -/
private def fillJumpRowAux (path : Array ℕ) :
    ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, _, row => pure row
  | rem + 1, pow2, row => do
    let idx := if pow2 < path.size then path.size - 1 - pow2 else 0
    let v ← arrGetT path idx
    let row' ← arrPushT row v
    fillJumpRowAux path rem (2 * pow2) row'

/-- Populate the jump row for `u` if `u` is a macro-leaf (`B ≤ su ∧ dlu = u`). -/
private def fillJumpIfLeaf (path1 leafIdx : Array ℕ) (B J u su dlu : ℕ)
    (jumps : Array (Array ℕ)) : TimeM ℕ (Array (Array ℕ)) :=
  if B ≤ su ∧ dlu = u then do
    let row ← fillJumpRowAux path1 J 1 #[]
    let lid ← arrGetT leafIdx u
    arrSetT jumps lid row
  else
    pure jumps

/-- Recursive DFS over `children` populating jump rows for macro-leaves. -/
private def fillJumpsDFS (children : Array (Array ℕ)) (subSz descLeaf leafIdx : Array ℕ)
    (B J : ℕ) : ℕ → ℕ → Array ℕ → Array (Array ℕ) → TimeM ℕ (Array (Array ℕ))
  | 0, _, _, jumps => pure jumps
  | fuel + 1, u, path, jumps => do
    let path1 ← arrPushT path u
    let su ← arrGetT subSz u
    let dlu ← arrGetT descLeaf u
    let jumps1 ← fillJumpIfLeaf path1 leafIdx B J u su dlu jumps
    let ch ← arrGetT children u
    let rec loopCh : ℕ → ℕ → Array (Array ℕ) → TimeM ℕ (Array (Array ℕ))
      | _, 0, js => pure js
      | ci, rem + 1, js => do
        let c ← arrGetT ch ci
        let js' ← fillJumpsDFS children subSz descLeaf leafIdx B J fuel c path1 js
        loopCh (ci + 1) rem js'
    let jumps2 ← loopCh 0 ch.size jumps1
    let _ ← tick1 ()
    pure jumps2

/-- Run `fillJumpsDFS` over all forest roots `r = 0 .. N - 1` (`parent[r] = r`). -/
private def fillAllRootsAux (parent : Array ℕ) (children : Array (Array ℕ))
    (subSz descLeaf leafIdx : Array ℕ) (B J : ℕ) :
    ℕ → ℕ → Array (Array ℕ) → TimeM ℕ (Array (Array ℕ))
  | _, 0, jumps => pure jumps
  | r, fuel + 1, jumps => do
    let pr ← arrGetT parent r
    if pr = r then
      let jumps' ← fillJumpsDFS children subSz descLeaf leafIdx B J parent.size r #[] jumps
      fillAllRootsAux parent children subSz descLeaf leafIdx B J (r + 1) fuel jumps'
    else
      fillAllRootsAux parent children subSz descLeaf leafIdx B J (r + 1) fuel jumps

/-- Full Pass 3: build `MacroJumpData` in $O(N)$ time and space. -/
def buildMacroJumps (parent : Array ℕ) (m : ForestMeta) (B J : ℕ) : TimeM ℕ MacroJumpData := do
  let N := parent.size
  let (leafIdx, numLeaves) ← assignLeafIdsAux m.subSz m.descLeaf B 0 N #[] 0
  let jumps0 ← arrMkT numLeaves (#[] : Array ℕ)
  let jumps ← fillAllRootsAux parent m.children m.subSz m.descLeaf leafIdx B J 0 N jumps0
  pure ⟨leafIdx, numLeaves, jumps⟩

private theorem assignLeafIdsAux_spec (subSz descLeaf : Array ℕ) (B v fuel : ℕ)
    (ids : Array ℕ) (cnt : ℕ) (hsz : ids.size = v)
    (hcnt : cnt = (List.range v).countP
      (fun u => decide (B ≤ subSz.getD u 0 ∧ descLeaf.getD u 0 = u)))
    (hlt : ∀ u < v, B ≤ subSz.getD u 0 → descLeaf.getD u 0 = u → ids.getD u 0 < cnt)
    (hinj : ∀ u1 u2, u1 < v → u2 < v →
      B ≤ subSz.getD u1 0 → descLeaf.getD u1 0 = u1 →
      B ≤ subSz.getD u2 0 → descLeaf.getD u2 0 = u2 →
      ids.getD u1 0 = ids.getD u2 0 → u1 = u2) :
    let res := (assignLeafIdsAux subSz descLeaf B v fuel ids cnt).ret
    res.1.size = v + fuel ∧
    res.2 = (List.range (v + fuel)).countP
      (fun u => decide (B ≤ subSz.getD u 0 ∧ descLeaf.getD u 0 = u)) ∧
    (assignLeafIdsAux subSz descLeaf B v fuel ids cnt).time ≤ 3 * fuel ∧
    (∀ u < v + fuel, B ≤ subSz.getD u 0 → descLeaf.getD u 0 = u → res.1.getD u 0 < res.2) ∧
    (∀ u1 u2, u1 < v + fuel → u2 < v + fuel →
      B ≤ subSz.getD u1 0 → descLeaf.getD u1 0 = u1 →
      B ≤ subSz.getD u2 0 → descLeaf.getD u2 0 = u2 →
      res.1.getD u1 0 = res.1.getD u2 0 → u1 = u2) := by
  induction fuel generalizing v ids cnt with
  | zero =>
    simp only [assignLeafIdsAux, TimeM.ret_pure, TimeM.time_pure, Nat.add_zero]
    exact ⟨hsz, hcnt, Nat.zero_le _, hlt, hinj⟩
  | succ fuel ih =>
    unfold assignLeafIdsAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    by_cases hml : B ≤ subSz.getD v 0 ∧ descLeaf.getD v 0 = v
    · simp only [hml, and_self, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
        arrPushT_ret, arrPushT_time]
      have hcnt' : cnt + 1 = (List.range (v + 1)).countP
          (fun u => decide (B ≤ subSz.getD u 0 ∧ descLeaf.getD u 0 = u)) := by
        rw [List.range_succ, List.countP_append, List.countP_singleton, decide_eq_true hml, hcnt]
        simp
      have hlt' : ∀ u < v + 1, B ≤ subSz.getD u 0 → descLeaf.getD u 0 = u →
          (ids.push cnt).getD u 0 < cnt + 1 := by
        intro u hu h1 h2
        by_cases hltv : u < v
        · have hget : (ids.push cnt).getD u 0 = ids.getD u 0 := by
            simp [Array.getD, Array.size_push, hsz, hltv, Nat.lt_succ_of_lt hltv,
              Array.getElem_push_lt]
          rw [hget]; have := hlt u hltv h1 h2; omega
        · have hueq : u = v := by omega
          subst u
          have hget : (ids.push cnt).getD v 0 = cnt := by
            rw [← hsz]; simp [Array.getD, Array.size_push]
          rw [hget]; omega
      have hinj' : ∀ u1 u2, u1 < v + 1 → u2 < v + 1 →
          B ≤ subSz.getD u1 0 → descLeaf.getD u1 0 = u1 →
          B ≤ subSz.getD u2 0 → descLeaf.getD u2 0 = u2 →
          (ids.push cnt).getD u1 0 = (ids.push cnt).getD u2 0 → u1 = u2 := by
        intro u1 u2 hu1 hu2 h1a h1b h2a h2b heq
        by_cases h1 : u1 < v <;> by_cases h2 : u2 < v
        · have hg1 : (ids.push cnt).getD u1 0 = ids.getD u1 0 := by
            simp [Array.getD, Array.size_push, hsz, h1, Nat.lt_succ_of_lt h1, Array.getElem_push_lt]
          have hg2 : (ids.push cnt).getD u2 0 = ids.getD u2 0 := by
            simp [Array.getD, Array.size_push, hsz, h2, Nat.lt_succ_of_lt h2, Array.getElem_push_lt]
          rw [hg1, hg2] at heq; exact hinj u1 u2 h1 h2 h1a h1b h2a h2b heq
        · have hu2e : u2 = v := by omega
          subst u2
          have hg1 : (ids.push cnt).getD u1 0 = ids.getD u1 0 := by
            simp [Array.getD, Array.size_push, hsz, h1, Nat.lt_succ_of_lt h1, Array.getElem_push_lt]
          have hg2 : (ids.push cnt).getD v 0 = cnt := by
            rw [← hsz]; simp [Array.getD, Array.size_push]
          rw [hg1, hg2] at heq; have := hlt u1 h1 h1a h1b; omega
        · have hu1e : u1 = v := by omega
          subst u1
          have hg1 : (ids.push cnt).getD v 0 = cnt := by
            rw [← hsz]; simp [Array.getD, Array.size_push]
          have hg2 : (ids.push cnt).getD u2 0 = ids.getD u2 0 := by
            simp [Array.getD, Array.size_push, hsz, h2, Nat.lt_succ_of_lt h2, Array.getElem_push_lt]
          rw [hg1, hg2] at heq; have := hlt u2 h2 h2a h2b; omega
        · omega
      have hsub := ih (v + 1) (ids.push cnt) (cnt + 1) (by rw [Array.size_push]; omega)
        hcnt' hlt' hinj'
      rw [show v + 1 + fuel = v + (fuel + 1) by omega] at hsub
      exact ⟨hsub.1, hsub.2.1, by omega, hsub.2.2.2.1, hsub.2.2.2.2⟩
    · simp only [hml, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      have hcnt' : cnt = (List.range (v + 1)).countP
          (fun u => decide (B ≤ subSz.getD u 0 ∧ descLeaf.getD u 0 = u)) := by
        rw [List.range_succ, List.countP_append, List.countP_singleton, decide_eq_false hml, hcnt]
        simp
      have hlt' : ∀ u < v + 1, B ≤ subSz.getD u 0 → descLeaf.getD u 0 = u →
          (ids.push 0).getD u 0 < cnt := by
        intro u hu h1 h2
        have hltv : u < v := by
          by_contra hge
          have heq : u = v := by omega
          subst heq; exact hml ⟨h1, h2⟩
        have hget : (ids.push 0).getD u 0 = ids.getD u 0 := by
          simp [Array.getD, Array.size_push, hsz, hltv, Nat.lt_succ_of_lt hltv,
            Array.getElem_push_lt]
        rw [hget]; exact hlt u hltv h1 h2
      have hinj' : ∀ u1 u2, u1 < v + 1 → u2 < v + 1 →
          B ≤ subSz.getD u1 0 → descLeaf.getD u1 0 = u1 →
          B ≤ subSz.getD u2 0 → descLeaf.getD u2 0 = u2 →
          (ids.push 0).getD u1 0 = (ids.push 0).getD u2 0 → u1 = u2 := by
        intro u1 u2 hu1 hu2 h1a h1b h2a h2b heq
        have h1 : u1 < v := by
          by_contra h
          have heq1 : u1 = v := by omega
          subst heq1; exact hml ⟨h1a, h1b⟩
        have h2 : u2 < v := by
          by_contra h
          have heq2 : u2 = v := by omega
          subst heq2; exact hml ⟨h2a, h2b⟩
        have hg1 : (ids.push 0).getD u1 0 = ids.getD u1 0 := by
          simp [Array.getD, Array.size_push, hsz, h1, Nat.lt_succ_of_lt h1, Array.getElem_push_lt]
        have hg2 : (ids.push 0).getD u2 0 = ids.getD u2 0 := by
          simp [Array.getD, Array.size_push, hsz, h2, Nat.lt_succ_of_lt h2, Array.getElem_push_lt]
        rw [hg1, hg2] at heq; exact hinj u1 u2 h1 h2 h1a h1b h2a h2b heq
      have hsub := ih (v + 1) (ids.push 0) cnt (by rw [Array.size_push]; omega) hcnt' hlt' hinj'
      rw [show v + 1 + fuel = v + (fuel + 1) by omega] at hsub
      exact ⟨hsub.1, hsub.2.1, by omega, hsub.2.2.2.1, hsub.2.2.2.2⟩

private theorem fillJumpRowAux_spec {parent : Array ℕ} (path : Array ℕ) (u : ℕ)
    (hpath_pos : 0 < path.size)
    (hpath_anc : ∀ k < path.size, path.getD (path.size - 1 - k) 0 = kthAnc parent k u)
    (hpath_root : ∀ k, path.size - 1 ≤ k → kthAnc parent k u = path.getD 0 0)
    (rem p0 : ℕ) (row : Array ℕ) :
    let res := (fillJumpRowAux path rem (2 ^ p0) row).ret
    res.size = row.size + rem ∧
    (fillJumpRowAux path rem (2 ^ p0) row).time ≤ 2 * rem ∧
    (∀ i < row.size, res.getD i 0 = row.getD i 0) ∧
    (∀ j < rem, res.getD (row.size + j) 0 = kthAnc parent (2 ^ (p0 + j)) u) := by
  induction rem generalizing p0 row with
  | zero =>
    simp only [fillJumpRowAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, Nat.zero_le _, fun _ _ => trivial, fun _ h => by omega⟩
  | succ rem ih =>
    unfold fillJumpRowAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
    set v := path.getD (if 2 ^ p0 < path.size then path.size - 1 - 2 ^ p0 else 0) 0
    have hv_eq : v = kthAnc parent (2 ^ p0) u := by
      by_cases hlt : 2 ^ p0 < path.size
      · simp only [v, hlt, ↓reduceIte]
        exact hpath_anc (2 ^ p0) hlt
      · simp only [v, hlt, ↓reduceIte]
        exact (hpath_root (2 ^ p0) (by omega)).symm
    have hpow : 2 * 2 ^ p0 = 2 ^ (p0 + 1) := by rw [Nat.pow_succ']
    rw [hpow]
    have hsub := ih (p0 + 1) (row.push v)
    dsimp only at hsub
    rw [Array.size_push] at hsub
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro i hi
      rw [hsub.2.2.1 i (by omega)]
      simp [Array.getD, Array.size_push, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt]
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [hsub.2.2.1 row.size (by omega)]
        have hget : (row.push v).getD row.size 0 = v := by
          simp [Array.getD, Array.size_push]
        rw [hget, hv_eq]
      | succ j' =>
        rw [show row.size + (j' + 1) = row.size + 1 + j' by omega,
          show p0 + (j' + 1) = (p0 + 1) + j' by omega]
        exact hsub.2.2.2 j' (by omega)

private theorem nestedArraySpace_set_le {α : Type*} (aa : Array (Array α)) (i : ℕ)
    (row : Array α) :
    nestedArraySpace (aa.setIfInBounds i row) ≤ nestedArraySpace aa + row.size := by
  rw [nestedArraySpace_eq, nestedArraySpace_eq, Array.size_setIfInBounds]
  by_cases hi : i < aa.size
  · have htoList : (aa.setIfInBounds i row).toList = aa.toList.set i row := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        by_cases hki : k = i
        · subst hki; simp
        · simp [Ne.symm hki]
    rw [htoList, List.map_set]
    have hsum_set : ∀ (xs : List ℕ) (idx val : ℕ), (xs.set idx val).sum ≤ xs.sum + val := by
      intro xs
      induction xs with
      | nil => intro _ _; simp
      | cons a tl ih =>
        intro idx val
        cases idx with
        | zero => simp; omega
        | succ idx' =>
          simp only [List.set_cons_succ, List.sum_cons]
          have := ih idx' val; omega
    have := hsum_set (aa.toList.map Array.size) i row.size
    omega
  · have heq : aa.setIfInBounds i row = aa := Array.setIfInBounds_eq_of_size_le (by omega)
    rw [heq]; omega

private def subMlAux (children : Array (Array ℕ)) (subSz descLeaf : Array ℕ) (B : ℕ) :
    ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, u =>
    (if B ≤ subSz.getD u 0 ∧ descLeaf.getD u 0 = u then 1 else 0) +
    ((children.getD u #[]).toList.map (subMlAux children subSz descLeaf B fuel)).sum

private theorem subMlAux_indep {parent : Array ℕ} {children : Array (Array ℕ)}
    {subSz descLeaf : Array ℕ} {B : ℕ} (hf : IsTopoForest parent)
    (hch : ∀ u < parent.size,
      (children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (children.getD u #[]).toList ↔ c < parent.size ∧ parent.getD c 0 = u ∧ c ≠ u) :
    ∀ k u f1 f2, u < parent.size → parent.size - u ≤ k → k ≤ f1 → k ≤ f2 →
      subMlAux children subSz descLeaf B f1 u = subMlAux children subSz descLeaf B f2 u := by
  intro k
  induction k with
  | zero => intro u _ _ hu hle; omega
  | succ k ih =>
    intro u f1 f2 hu hle hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [subMlAux]
        congr 1
        congr 1
        apply List.map_congr_left
        intro c hc
        obtain ⟨hcN, hpc, hne⟩ := ((hch u hu).2 c).mp hc
        have := hf.le hcN
        exact ih c f1' f2' hcN (by omega) (by omega) (by omega)

/-- Main Pass-3 specification: `buildMacroJumps` runs in $O(N)$ time and $O(N)$ space, and stores
exact `2^j`-th ancestor pointers for every macro-leaf. -/
theorem buildMacroJumps_spec {parent : Array ℕ} {m : ForestMeta} {B J : ℕ}
    (hf : IsTopoForest parent) (hB : 1 ≤ B)
    (hdep : ∀ u < parent.size,
      m.depth.getD u 0 ≤ u ∧
      (parent.getD u 0 = u → m.depth.getD u 0 = 0 ∧ m.treeRoot.getD u 0 = u) ∧
      (parent.getD u 0 < u →
        m.depth.getD u 0 = m.depth.getD (parent.getD u 0) 0 + 1 ∧
        m.treeRoot.getD u 0 = m.treeRoot.getD (parent.getD u 0) 0))
    (hroot_anc : ∀ u < parent.size, ∀ k, m.depth.getD u 0 ≤ k →
      kthAnc parent k u = m.treeRoot.getD u 0)
    (hch : ∀ u < parent.size,
      (m.children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (m.children.getD u #[]).toList ↔ c < parent.size ∧ parent.getD c 0 = u ∧ c ≠ u)
    (hsub : ∀ u < parent.size,
      m.subSz.getD u 0 =
        1 + ((m.children.getD u #[]).toList.map (fun c => m.subSz.getD c 0)).sum)
    (hdl : ∀ u < parent.size, B ≤ m.subSz.getD u 0 →
      let w := m.descLeaf.getD u 0
      w < parent.size ∧ isMacroLeafAt m B w ∧
      m.depth.getD u 0 ≤ m.depth.getD w 0 ∧
      kthAnc parent (m.depth.getD w 0 - m.depth.getD u 0) w = u) :
    let mj := (buildMacroJumps parent m B J).ret
    let N := parent.size
    (buildMacroJumps parent m B J).time ≤ 15 * N + (2 * J + 4) * (N / B) + 1 ∧
    mj.leafIdx.size = N ∧ mj.numLeaves ≤ N / B ∧
    mj.jumps.size = mj.numLeaves ∧
    nestedArraySpace mj.jumps ≤ (N / B) * (J + 1) ∧
    ∀ w < N, isMacroLeafAt m B w →
      mj.leafIdx.getD w 0 < mj.numLeaves ∧
      (mj.jumps.getD (mj.leafIdx.getD w 0) #[]).size = J ∧
      ∀ j < J, (mj.jumps.getD (mj.leafIdx.getD w 0) #[]).getD j 0 = kthAnc parent (2 ^ j) w := by
  set N := parent.size
  have hdep_short : ∀ u < N,
      (parent.getD u 0 = u → m.depth.getD u 0 = 0) ∧
      (parent.getD u 0 < u → m.depth.getD u 0 = m.depth.getD (parent.getD u 0) 0 + 1) :=
    fun u hu => ⟨fun h => ((hdep u hu).2.1 h).1, fun h => ((hdep u hu).2.2 h).1⟩
  have hml_iff : ∀ v < N,
      (B ≤ m.subSz.getD v 0 ∧ m.descLeaf.getD v 0 = v) ↔ isMacroLeafAt m B v :=
    fun v hv => descLeaf_eq_self_iff_isMacroLeaf hf hdep_short hch hsub hdl hv
  set subMl : ℕ → ℕ := subMlAux m.children m.subSz m.descLeaf B N
  have hsubMl_rec : ∀ u < N,
      subMl u = (if B ≤ m.subSz.getD u 0 ∧ m.descLeaf.getD u 0 = u then 1 else 0) +
        ((m.children.getD u #[]).toList.map subMl).sum := by
    intro u hu
    cases hN : N with
    | zero => omega
    | succ N' =>
      dsimp only [subMl]
      rw [hN]; simp only [subMlAux]
      congr 1; congr 1
      apply List.map_congr_left
      intro c hc
      obtain ⟨hcN, hpc, hne⟩ := ((hch u hu).2 c).mp hc
      have := hf.le hcN
      exact subMlAux_indep hf hch (N - c) c N' (N' + 1) hcN le_rfl (by omega) (by omega)
  have hids := assignLeafIdsAux_spec m.subSz m.descLeaf B 0 N #[] 0 rfl (by simp)
    (fun _ h => by omega) (fun _ _ h => by omega)
  dsimp only at hids
  simp only [Nat.zero_add] at hids
  set leafIdx := (assignLeafIdsAux m.subSz m.descLeaf B 0 N #[] 0).ret.1
  set numLeaves := (assignLeafIdsAux m.subSz m.descLeaf B 0 N #[] 0).ret.2
  have hnumLeaves_eq : numLeaves = (List.range N).countP (fun v =>
      decide (B ≤ m.subSz.getD v 0 ∧
        (m.children.getD v #[]).toList.all (fun c => decide (m.subSz.getD c 0 < B)))) := by
    rw [hids.2.1]
    have hcongr : ∀ v ∈ List.range N,
        decide (B ≤ m.subSz.getD v 0 ∧ m.descLeaf.getD v 0 = v) =
        decide (B ≤ m.subSz.getD v 0 ∧
          (m.children.getD v #[]).toList.all (fun c => decide (m.subSz.getD c 0 < B))) := by
      intro v hv
      rw [List.mem_range] at hv
      simp only [decide_eq_decide, List.all_eq_true, decide_eq_true_eq]
      exact (hml_iff v hv).trans (isMacroLeafAt_iff m B v)
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.filter_congr hcongr]
  have hnumLeaves_le : numLeaves ≤ N / B := by
    have hmul := macroLeaves_mul_B_le (B := B) hf hch hsub
    rw [← hnumLeaves_eq] at hmul
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have hroots_subSz : (((List.range N).filter (fun r => decide (parent.getD r 0 = r))).map
      (fun u => m.subSz.getD u 0)).sum = N := by
    have h := roots_sum_eq_total hf hch (fun _ => 1) (fun u => m.subSz.getD u 0) hsub
    have hsum1 : ((List.range N).map (fun _ => 1)).sum = N := by
      have : (List.range N).map (fun _ => 1) = List.replicate N 1 := by
        apply List.eq_replicate_iff.mpr
        exact ⟨by simp, fun x hx => by rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl⟩
      rw [this]
      have hrep : ∀ k, (List.replicate k 1).sum = k := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [List.replicate_succ, List.sum_cons, ih]; omega
      exact hrep N
    rwa [hsum1] at h
  have hroots_subMl : (((List.range N).filter (fun r => decide (parent.getD r 0 = r))).map
      subMl).sum = numLeaves := by
    have h := roots_sum_eq_total hf hch
      (fun u => if B ≤ m.subSz.getD u 0 ∧ m.descLeaf.getD u 0 = u then 1 else 0) subMl hsubMl_rec
    have hsum_cnt : ((List.range N).map
        (fun u => if B ≤ m.subSz.getD u 0 ∧ m.descLeaf.getD u 0 = u then 1 else 0)).sum =
        (List.range N).countP
          (fun u => decide (B ≤ m.subSz.getD u 0 ∧ m.descLeaf.getD u 0 = u)) := by
      have hgen : ∀ (xs : List ℕ) (p : ℕ → Bool),
          (xs.map (fun u => if p u then 1 else 0)).sum = xs.countP p := by
        intro xs p
        induction xs with
        | nil => simp
        | cons a tl ih =>
          rw [List.map_cons, List.sum_cons, List.countP_cons, ih]
          cases p a <;> simp; omega
      simpa [decide_eq_true_eq] using hgen (List.range N)
        (fun u => decide (B ≤ m.subSz.getD u 0 ∧ m.descLeaf.getD u 0 = u))
    rw [hsum_cnt, ← hids.2.1] at h
    exact h
  have hsub_disj_ch : ∀ u < N, ∀ c1 c2,
      c1 ∈ (m.children.getD u #[]).toList → c2 ∈ (m.children.getD u #[]).toList →
      c1 ≠ c2 → ∀ w < N, (∃ t1, kthAnc parent t1 w = c1) → ¬ ∃ t2, kthAnc parent t2 w = c2 := by
    intro u hu c1 c2 hc1 hc2 hne w hw ⟨t1, ht1⟩ ⟨t2, ht2⟩
    have hc1p := ((hch u hu).2 c1).mp hc1
    have hc2p := ((hch u hu).2 c2).mp hc2
    have hlt_u : ∀ c, c < N → parent.getD c 0 = u → c ≠ u → ∀ k, 0 < k → kthAnc parent k c ≤ u := by
      intro c hc hpc _ k hk
      cases k with
      | zero => omega
      | succ k' =>
        rw [kthAnc_succ, hpc]
        exact kthAnc_le hf k' hu
    rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
    · have h1 : kthAnc parent (t2 - t1) c1 = c2 := by
        rw [← ht1, ← kthAnc_add, show t1 + (t2 - t1) = t2 by omega, ht2]
      have h2 := hlt_u c1 hc1p.1 hc1p.2.1 hc1p.2.2 (t2 - t1) (by omega)
      have := hf.le hc2p.1
      omega
    · exact hne (ht1.symm.trans ht2)
    · have h1 : kthAnc parent (t1 - t2) c2 = c1 := by
        rw [← ht2, ← kthAnc_add, show t2 + (t1 - t2) = t1 by omega, ht1]
      have h2 := hlt_u c2 hc2p.1 hc2p.2.1 hc2p.2.2 (t1 - t2) (by omega)
      have := hf.le hc1p.1
      omega
  have hsub_ne_self : ∀ u < N, ∀ c ∈ (m.children.getD u #[]).toList,
      ¬ ∃ t, kthAnc parent t u = c := by
    intro u hu c hc ⟨t, ht⟩
    have hcp := ((hch u hu).2 c).mp hc
    have h1 := kthAnc_le hf t hu
    have h2 := hf.le hcp.1
    omega
  have hdfs : ∀ fuel u (path : Array ℕ) (jumps : Array (Array ℕ)),
      u < N → N - u ≤ fuel → jumps.size = numLeaves →
      path.size = m.depth.getD u 0 →
      (∀ k < path.size, path.getD (path.size - 1 - k) 0 = kthAnc parent (k + 1) u) →
      (0 < path.size → path.getD 0 0 = m.treeRoot.getD u 0) →
      let res := (fillJumpsDFS m.children m.subSz m.descLeaf leafIdx B J fuel u path jumps).ret
      res.size = numLeaves ∧
      (fillJumpsDFS m.children m.subSz m.descLeaf leafIdx B J fuel u path jumps).time + 1 ≤
        6 * m.subSz.getD u 0 + (2 * J + 3) * subMl u ∧
      nestedArraySpace res ≤ nestedArraySpace jumps + J * subMl u ∧
      (∀ lid < numLeaves,
        (∀ w < N, (∃ t, kthAnc parent t w = u) →
          B ≤ m.subSz.getD w 0 → m.descLeaf.getD w 0 = w → leafIdx.getD w 0 ≠ lid) →
        res.getD lid #[] = jumps.getD lid #[]) ∧
      (∀ w < N, (∃ t, kthAnc parent t w = u) →
        B ≤ m.subSz.getD w 0 → m.descLeaf.getD w 0 = w →
        (res.getD (leafIdx.getD w 0) #[]).size = J ∧
        ∀ j < J, (res.getD (leafIdx.getD w 0) #[]).getD j 0 = kthAnc parent (2 ^ j) w) := by
    intro fuel
    induction fuel with
    | zero => intro u _ _ hu hle; omega
    | succ fuel ih =>
      intro u path jumps hu hfuel hjsz hpsz hpanc hproot
      unfold fillJumpsDFS
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
        arrPushT_ret, arrPushT_time, arrGetT_ret, arrGetT_time, tick1_time,
        show (default : ℕ) = 0 from rfl, show (default : Array ℕ) = #[] from rfl]
      set path1 := path.push u
      have hp1_sz : path1.size = m.depth.getD u 0 + 1 := by rw [Array.size_push, hpsz]
      have hp1_anc : ∀ k < path1.size, path1.getD (path1.size - 1 - k) 0 = kthAnc parent k u := by
        intro k hk
        cases k with
        | zero =>
          simp only [Nat.sub_zero, kthAnc_zero]
          have hget : path1.getD path.size 0 = u := by simp [path1, Array.getD, Array.size_push]
          rw [show path1.size - 1 = path.size by rw [Array.size_push]; omega, hget]
        | succ k' =>
          have hlt : path.size - 1 - k' < path.size := by rw [Array.size_push] at hk; omega
          have hget : path1.getD (path1.size - 1 - (k' + 1)) 0 =
              path.getD (path.size - 1 - k') 0 := by
            rw [show path1.size - 1 - (k' + 1) = path.size - 1 - k' by rw [Array.size_push]; omega]
            simp [path1, Array.getD, Array.size_push, hlt, Nat.lt_succ_of_lt hlt,
              Array.getElem_push_lt]
          rw [hget]; exact hpanc k' (by rw [Array.size_push] at hk; omega)
      have hp1_root : ∀ k, path1.size - 1 ≤ k → kthAnc parent k u = path1.getD 0 0 := by
        intro k hk
        rw [hroot_anc u hu k (by omega)]
        by_cases hp0 : path.size = 0
        · have hdep0 : m.depth.getD u 0 = 0 := by omega
          have hpu : parent.getD u 0 = u := by
            have hle := hf.le hu
            by_contra hne
            have := ((hdep u hu).2.2 (by omega)).1; omega
          have hru : m.treeRoot.getD u 0 = u := ((hdep u hu).2.1 hpu).2
          have hget : path1.getD 0 0 = u := by
            rw [← hp0]; simp [path1, Array.getD, Array.size_push]
          rw [hru, hget]
        · have hget : path1.getD 0 0 = path.getD 0 0 := by
            have h0 : 0 < path.size := by omega
            simp [path1, Array.getD, Array.size_push, h0, Nat.lt_succ_of_lt h0,
              Array.getElem_push_lt]
          rw [hget, hproot (by omega)]
      set stepU : TimeM ℕ (Array (Array ℕ)) :=
        fillJumpIfLeaf path1 leafIdx B J u (m.subSz.getD u 0) (m.descLeaf.getD u 0) jumps
      have hstepU_sz : stepU.ret.size = numLeaves := by
        dsimp only [stepU, fillJumpIfLeaf]; split_ifs
        · simp only [TimeM.ret_bind, arrSetT_ret, Array.size_setIfInBounds, hjsz]
        · exact hjsz
      have hstepU_time : stepU.time ≤
          (if B ≤ m.subSz.getD u 0 ∧ m.descLeaf.getD u 0 = u then 2 * J + 2 else 0) := by
        dsimp only [stepU, fillJumpIfLeaf]; split_ifs with hml
        · simp only [TimeM.time_bind, arrGetT_time, arrSetT_time]
          have hrow := fillJumpRowAux_spec (parent := parent) path1 u (by omega) hp1_anc hp1_root
            J 0 #[]
          simp only [Nat.pow_zero] at hrow
          have := hrow.2.1; omega
        · simp
      have hstepU_space : nestedArraySpace stepU.ret ≤
          nestedArraySpace jumps +
          (if B ≤ m.subSz.getD u 0 ∧ m.descLeaf.getD u 0 = u then J else 0) := by
        dsimp only [stepU, fillJumpIfLeaf]; split_ifs with hml
        · simp only [TimeM.ret_bind, arrGetT_ret, arrSetT_ret, show (default : ℕ) = 0 from rfl]
          have hrow := fillJumpRowAux_spec (parent := parent) path1 u (by omega) hp1_anc hp1_root
            J 0 #[]
          simp only [Nat.pow_zero, Array.size_empty, Nat.zero_add] at hrow
          have hsp := nestedArraySpace_set_le jumps (leafIdx.getD u 0)
            (fillJumpRowAux path1 J 1 #[]).ret
          omega
        · simp
      have hstepU_ne : ∀ lid,
          (B ≤ m.subSz.getD u 0 → m.descLeaf.getD u 0 = u → leafIdx.getD u 0 ≠ lid) →
          stepU.ret.getD lid #[] = jumps.getD lid #[] := by
        intro lid hne
        dsimp only [stepU, fillJumpIfLeaf]; split_ifs with hml
        · simp only [TimeM.ret_bind, arrGetT_ret, arrSetT_ret, show (default : ℕ) = 0 from rfl]
          exact array_getD_setIfInBounds_ne jumps (leafIdx.getD u 0) lid _ (hne hml.1 hml.2).symm
        · rfl
      have hstepU_u : B ≤ m.subSz.getD u 0 → m.descLeaf.getD u 0 = u →
          (stepU.ret.getD (leafIdx.getD u 0) #[]).size = J ∧
          ∀ j < J, (stepU.ret.getD (leafIdx.getD u 0) #[]).getD j 0 = kthAnc parent (2 ^ j) u := by
        intro h1 h2
        dsimp only [stepU, fillJumpIfLeaf]
        simp only [h1, h2, and_self, ↓reduceIte, TimeM.ret_bind, arrGetT_ret, arrSetT_ret,
          show (default : ℕ) = 0 from rfl]
        have hlid_lt : leafIdx.getD u 0 < jumps.size := by rw [hjsz]; exact hids.2.2.2.1 u hu h1 h2
        have hget : (jumps.setIfInBounds (leafIdx.getD u 0)
            (fillJumpRowAux path1 J 1 #[]).ret).getD (leafIdx.getD u 0) #[] =
            (fillJumpRowAux path1 J 1 #[]).ret :=
          array_getD_setIfInBounds_eq jumps (leafIdx.getD u 0) _ hlid_lt
        rw [hget]
        have hrow := fillJumpRowAux_spec (parent := parent) path1 u (by omega) hp1_anc hp1_root
          J 0 #[]
        simp only [Nat.pow_zero, Array.size_empty, Nat.zero_add] at hrow
        exact ⟨hrow.1, hrow.2.2.2⟩
      set ch := m.children.getD u #[]
      have hloop : ∀ ci rem (js : Array (Array ℕ)),
          ci + rem = ch.size → js.size = numLeaves →
          let res := (fillJumpsDFS.loopCh m.children m.subSz m.descLeaf leafIdx B J fuel path1 ch
            ci rem js).ret
          res.size = numLeaves ∧
          (fillJumpsDFS.loopCh m.children m.subSz m.descLeaf leafIdx B J fuel path1 ch
            ci rem js).time ≤
            6 * ((ch.toList.drop ci).map (fun c => m.subSz.getD c 0)).sum +
              (2 * J + 3) * ((ch.toList.drop ci).map subMl).sum ∧
          nestedArraySpace res ≤ nestedArraySpace js + J * ((ch.toList.drop ci).map subMl).sum ∧
          (∀ lid < numLeaves,
            (∀ c ∈ ch.toList.drop ci, ∀ w < N, (∃ t, kthAnc parent t w = c) →
              B ≤ m.subSz.getD w 0 → m.descLeaf.getD w 0 = w → leafIdx.getD w 0 ≠ lid) →
            res.getD lid #[] = js.getD lid #[]) ∧
          (∀ c ∈ ch.toList.drop ci, ∀ w < N, (∃ t, kthAnc parent t w = c) →
            B ≤ m.subSz.getD w 0 → m.descLeaf.getD w 0 = w →
            (res.getD (leafIdx.getD w 0) #[]).size = J ∧
            ∀ j < J, (res.getD (leafIdx.getD w 0) #[]).getD j 0 = kthAnc parent (2 ^ j) w) := by
        intro ci rem
        induction rem generalizing ci with
        | zero =>
          intro js hcr hjs
          simp only [fillJumpsDFS.loopCh, TimeM.ret_pure, TimeM.time_pure]
          have hdrop : ch.toList.drop ci = [] := List.drop_eq_nil_of_le (by simp; omega)
          rw [hdrop]
          exact ⟨hjs, Nat.zero_le _, by omega, fun _ _ _ => trivial, fun _ hc => by simp at hc⟩
        | succ rem ihc =>
          intro js hcr hjs
          unfold fillJumpsDFS.loopCh
          simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
            show (default : ℕ) = 0 from rfl]
          have hci_lt : ci < ch.size := by omega
          have hget_c : ch.getD ci 0 = ch[ci]'hci_lt := by simp [Array.getD, hci_lt]
          set c := ch.getD ci 0
          have hc_mem : c ∈ ch.toList := by rw [hget_c]; exact Array.getElem_mem_toList hci_lt
          obtain ⟨hcN, hpc, hne_cu⟩ := ((hch u hu).2 c).mp hc_mem
          have hc_gt_u : u < c := by have := hf.le hcN; omega
          have hdep_c : m.depth.getD c 0 = m.depth.getD u 0 + 1 := by
            have h := ((hdep c hcN).2.2 (by omega)).1; rwa [hpc] at h
          have hroot_c : m.treeRoot.getD c 0 = m.treeRoot.getD u 0 := by
            have h := ((hdep c hcN).2.2 (by omega)).2; rwa [hpc] at h
          have hp1_anc_c : ∀ k < path1.size,
              path1.getD (path1.size - 1 - k) 0 = kthAnc parent (k + 1) c := by
            intro k hk
            rw [hp1_anc k hk, kthAnc_succ, hpc]
          have hp1_root_c : 0 < path1.size → path1.getD 0 0 = m.treeRoot.getD c 0 := by
            intro _
            rw [hroot_c, ← hroot_anc u hu (path1.size - 1) (by omega), hp1_root _ le_rfl]
          have hcall := ih c path1 js hcN (by omega) hjs (by omega) hp1_anc_c hp1_root_c
          dsimp only at hcall
          set js1 := (fillJumpsDFS m.children m.subSz m.descLeaf leafIdx B J fuel c path1 js).ret
          have hrest := ihc (ci + 1) js1 (by omega) hcall.1
          dsimp only at hrest
          have hdrop_eq : ch.toList.drop ci = c :: ch.toList.drop (ci + 1) := by
            rw [List.drop_eq_getElem_cons (by simp; omega)]
            simp [c, hget_c]
          rw [hdrop_eq, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          refine ⟨hrest.1, ?_, ?_, ?_, ?_⟩
          · have ht1 := hcall.2.1; have ht2 := hrest.2.1
            have hmul1 : 6 * (m.subSz.getD c 0 +
                ((ch.toList.drop (ci + 1)).map (fun x => m.subSz.getD x 0)).sum) =
                6 * m.subSz.getD c 0 +
                6 * ((ch.toList.drop (ci + 1)).map (fun x => m.subSz.getD x 0)).sum :=
              Nat.mul_add 6 _ _
            have hmul2 : (2 * J + 3) * (subMl c +
                ((ch.toList.drop (ci + 1)).map subMl).sum) =
                (2 * J + 3) * subMl c +
                (2 * J + 3) * ((ch.toList.drop (ci + 1)).map subMl).sum :=
              Nat.mul_add (2 * J + 3) _ _
            omega
          · have hs1 := hcall.2.2.1; have hs2 := hrest.2.2.1
            have hmul : J * (subMl c + ((ch.toList.drop (ci + 1)).map subMl).sum) =
                J * subMl c + J * ((ch.toList.drop (ci + 1)).map subMl).sum :=
              Nat.mul_add J _ _
            omega
          · intro lid hlid hall
            rw [hrest.2.2.2.1 lid hlid (fun c' hc' => hall c' (by simp [hc']))]
            exact hcall.2.2.2.1 lid hlid (hall c (by simp))
          · intro c' hc' w hw hanc h1 h2
            rcases List.mem_cons.mp hc' with rfl | hc'_tl
            · have hnot_in_tl : ∀ c'' ∈ ch.toList.drop (ci + 1), ∀ w' < N,
                  (∃ t, kthAnc parent t w' = c'') → B ≤ m.subSz.getD w' 0 →
                  m.descLeaf.getD w' 0 = w' → leafIdx.getD w' 0 ≠ leafIdx.getD w 0 := by
                intro c'' hc'' w' hw' hanc' h1' h2' heq
                have hw_eq : w' = w := hids.2.2.2.2 w' w hw' hw h1' h2' h1 h2 heq
                subst hw_eq
                have hc''_mem : c'' ∈ ch.toList := List.mem_of_mem_drop hc''
                have hc_ne : c ≠ c'' := by
                  have hpw := (hch u hu).1
                  have hdrop_pw : (c :: ch.toList.drop (ci + 1)).Pairwise (· < ·) := by
                    rw [← hdrop_eq]; exact hpw.drop
                  have hlt := (List.pairwise_cons.mp hdrop_pw).1 c'' hc''
                  omega
                exact hsub_disj_ch u hu c c'' hc_mem hc''_mem hc_ne w' hw' hanc hanc'
              rw [hrest.2.2.2.1 (leafIdx.getD w 0) (hids.2.2.2.1 w hw h1 h2) hnot_in_tl]
              exact hcall.2.2.2.2 w hw hanc h1 h2
            · exact hrest.2.2.2.2 c' hc'_tl w hw hanc h1 h2
      have hres := hloop 0 ch.size stepU.ret (by omega) hstepU_sz
      dsimp only at hres
      rw [List.drop_zero] at hres
      have hch_len_le : ch.size ≤ ((ch.toList).map (fun c => m.subSz.getD c 0)).sum := by
        have hgen : ∀ xs : List ℕ, (∀ c ∈ xs, 1 ≤ m.subSz.getD c 0) →
            xs.length ≤ (xs.map (fun c => m.subSz.getD c 0)).sum := by
          intro xs
          induction xs with
          | nil => intro _; simp
          | cons c tl ihtl =>
            intro hall; simp only [List.length_cons, List.map_cons, List.sum_cons]
            have h1 := hall c (by simp)
            have h2 := ihtl (fun x hx => hall x (by simp [hx]))
            omega
        simpa [Array.length_toList] using hgen ch.toList (fun c hc => by
          have hcN := ((hch u hu).2 c).mp hc |>.1
          have := hsub c hcN; omega)
      have hsub_u := hsub u hu
      have hsubMl_u := hsubMl_rec u hu
      refine ⟨hres.1, ?_, ?_, ?_, ?_⟩
      · have ht1 := hstepU_time; have ht2 := hres.2.1
        have hmul1 : 6 * m.subSz.getD u 0 =
            6 + 6 * (ch.toList.map (fun c => m.subSz.getD c 0)).sum := by
          rw [hsub_u, Nat.mul_add, Nat.mul_one]
        by_cases hml : B ≤ m.subSz.getD u 0 ∧ m.descLeaf.getD u 0 = u
        · have hmul2 : (2 * J + 3) * subMl u =
              (2 * J + 3) + (2 * J + 3) * (ch.toList.map subMl).sum := by
            rw [hsubMl_u]
            simp only [hml, and_self, ↓reduceIte, Nat.mul_add, Nat.mul_one]; rfl
          simp only [hml, and_self, ↓reduceIte] at ht1
          omega
        · have hmul2 : (2 * J + 3) * subMl u =
              (2 * J + 3) * (ch.toList.map subMl).sum := by
            rw [hsubMl_u]
            simp only [hml, ↓reduceIte, Nat.zero_add]; rfl
          simp only [hml, ↓reduceIte] at ht1
          omega
      · have hs1 := hstepU_space; have hs2 := hres.2.2.1
        by_cases hml : B ≤ m.subSz.getD u 0 ∧ m.descLeaf.getD u 0 = u
        · have hmul : J * subMl u = J + J * (ch.toList.map subMl).sum := by
            rw [hsubMl_u]
            simp only [hml, and_self, ↓reduceIte, Nat.mul_add, Nat.mul_one]; rfl
          simp only [hml, and_self, ↓reduceIte] at hs1
          omega
        · have hmul : J * subMl u = J * (ch.toList.map subMl).sum := by
            rw [hsubMl_u]
            simp only [hml, ↓reduceIte, Nat.zero_add]; rfl
          simp only [hml, ↓reduceIte] at hs1
          omega
      · intro lid hlid hall
        rw [hres.2.2.2.1 lid hlid (fun c hc w hw ⟨t, ht⟩ h1 h2 => by
          have hcp := ((hch u hu).2 c).mp hc
          exact hall w hw ⟨t + 1, by rw [kthAnc_succ_right, ht, hcp.2.1]⟩ h1 h2)]
        exact hstepU_ne lid (fun h1 h2 => hall u hu ⟨0, kthAnc_zero parent u⟩ h1 h2)
      · intro w hw ⟨t, ht⟩ h1 h2
        by_cases hwu : w = u
        · subst hwu
          have hnot_ch : ∀ c ∈ ch.toList, ∀ w' < N, (∃ t', kthAnc parent t' w' = c) →
              B ≤ m.subSz.getD w' 0 → m.descLeaf.getD w' 0 = w' →
              leafIdx.getD w' 0 ≠ leafIdx.getD w 0 := by
            intro c hc w' hw' hanc' h1' h2' heq
            have hweq : w' = w := hids.2.2.2.2 w' w hw' hw h1' h2' h1 h2 heq
            subst w'
            exact hsub_ne_self w hw c hc hanc'
          rw [hres.2.2.2.1 (leafIdx.getD w 0) (hids.2.2.2.1 w hw h1 h2) hnot_ch]
          exact hstepU_u h1 h2
        · have ht_pos : 0 < t := by
            cases t with
            | zero => rw [kthAnc_zero] at ht; exact absurd ht hwu
            | succ _ => omega
          -- Take the LAST `t' < t` with `kthAnc parent t' w ≠ u`? Even simpler: take the SMALLEST
          -- `t0` with `kthAnc parent t0 w = u`!
          have hex_min : ∃ t0, 0 < t0 ∧ kthAnc parent t0 w = u ∧ kthAnc parent (t0 - 1) w ≠ u := by
            have haux : ∀ k, kthAnc parent k w = u →
                ∃ t0, 0 < t0 ∧ kthAnc parent t0 w = u ∧ kthAnc parent (t0 - 1) w ≠ u := by
              intro k
              induction k with
              | zero => intro h0; rw [kthAnc_zero] at h0; exact absurd h0 hwu
              | succ k' ihk =>
                intro hk
                by_cases hk' : kthAnc parent k' w = u
                · exact ihk hk'
                · exact ⟨k' + 1, by omega, hk, hk'⟩
            exact haux t ht
          obtain ⟨t0, ht0_pos, ht0_eq, ht0_ne⟩ := hex_min
          set c := kthAnc parent (t0 - 1) w
          have hcN : c < N := kthAnc_lt hf (t0 - 1) hw
          have hpc : parent.getD c 0 = u := by
            rw [show t0 = (t0 - 1) + 1 by omega, kthAnc_succ_right] at ht0_eq
            exact ht0_eq
          have hc_mem : c ∈ ch.toList := ((hch u hu).2 c).mpr ⟨hcN, hpc, ht0_ne⟩
          exact hres.2.2.2.2 c hc_mem w hw ⟨t0 - 1, rfl⟩ h1 h2
  -- Now fold `fillAllRootsAux` over `r = 0 .. N - 1`!
  have hall_roots : ∀ fuel r (jumps : Array (Array ℕ)),
      r + fuel = N → jumps.size = numLeaves →
      let res := (fillAllRootsAux parent m.children m.subSz m.descLeaf leafIdx B J r fuel jumps).ret
      res.size = numLeaves ∧
      (fillAllRootsAux parent m.children m.subSz m.descLeaf leafIdx B J r fuel jumps).time ≤
        fuel +
        8 * (((List.range N).filter (fun u => decide (r ≤ u ∧ parent.getD u 0 = u))).map
          (fun u => m.subSz.getD u 0)).sum +
        (2 * J + 3) * (((List.range N).filter (fun u => decide (r ≤ u ∧ parent.getD u 0 = u))).map
          subMl).sum ∧
      nestedArraySpace res ≤ nestedArraySpace jumps +
        J * (((List.range N).filter (fun u => decide (r ≤ u ∧ parent.getD u 0 = u))).map
          subMl).sum ∧
      (∀ lid < numLeaves,
        (∀ w < N, r ≤ m.treeRoot.getD w 0 →
          B ≤ m.subSz.getD w 0 → m.descLeaf.getD w 0 = w → leafIdx.getD w 0 ≠ lid) →
        res.getD lid #[] = jumps.getD lid #[]) ∧
      (∀ w < N, r ≤ m.treeRoot.getD w 0 →
        B ≤ m.subSz.getD w 0 → m.descLeaf.getD w 0 = w →
        (res.getD (leafIdx.getD w 0) #[]).size = J ∧
        ∀ j < J, (res.getD (leafIdx.getD w 0) #[]).getD j 0 = kthAnc parent (2 ^ j) w) := by
    intro fuel
    induction fuel with
    | zero =>
      intro r jumps hrf hjsz
      have hrN : r = N := by omega
      subst hrN
      simp only [fillAllRootsAux, TimeM.ret_pure, TimeM.time_pure]
      have hempty : (List.range N).filter (fun u => decide (N ≤ u ∧ parent.getD u 0 = u)) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro u hu; rw [List.mem_range] at hu; simp; omega
      rw [hempty]
      refine ⟨hjsz, Nat.zero_le _, by omega, fun _ _ _ => trivial, fun w hw hge => ?_⟩
      have hrt := kthAnc_lt hf (m.depth.getD w 0) hw
      rw [hroot_anc w hw (m.depth.getD w 0) le_rfl] at hrt
      omega
    | succ fuel ih =>
      intro r jumps hrf hjsz
      unfold fillAllRootsAux
      simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        show (default : ℕ) = 0 from rfl]
      have hr_lt : r < N := by omega
      have hflt_split : ∀ p : ℕ → Bool,
          (List.range N).filter (fun u => decide (r ≤ u ∧ p u = true)) =
          (if p r = true then [r] else []) ++
          (List.range N).filter (fun u => decide (r + 1 ≤ u ∧ p u = true)) := by
        intro p
        have h1 : ∀ xs : List ℕ,
            xs.filter (fun u => decide (r ≤ u ∧ p u = true)) =
            (xs.filter (fun u => decide (r ≤ u))).filter p := by
          intro xs; induction xs with
          | nil => simp
          | cons a tl iht =>
            simp only [List.filter_cons]
            by_cases h1 : r ≤ a <;> cases h2 : p a <;>
              simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true,
                and_false, and_true, ↓reduceIte, List.filter_cons, iht]
        have h2 : ∀ xs : List ℕ,
            xs.filter (fun u => decide (r + 1 ≤ u ∧ p u = true)) =
            (xs.filter (fun u => decide (r + 1 ≤ u))).filter p := by
          intro xs; induction xs with
          | nil => simp
          | cons a tl iht =>
            simp only [List.filter_cons]
            by_cases h1 : r + 1 ≤ a <;> cases h2 : p a <;>
              simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true,
                and_false, and_true, ↓reduceIte, List.filter_cons, iht]
        rw [h1, h2,
          list_filter_ge_of_pairwise_mem' List.pairwise_lt_range (List.mem_range.mpr hr_lt),
          List.filter_cons]
        split_ifs <;> simp
      have hflt := hflt_split (fun u => decide (parent.getD u 0 = u))
      simp only [decide_eq_true_eq] at hflt
      by_cases hpr : parent.getD r 0 = r
      · simp only [hpr, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
        rw [hflt]
        simp only [hpr, ↓reduceIte, List.singleton_append, List.map_cons, List.sum_cons]
        have hdep_r : m.depth.getD r 0 = 0 := ((hdep r hr_lt).2.1 hpr).1
        have hcall := hdfs N r #[] jumps hr_lt (by omega) hjsz (by simp [hdep_r])
          (fun _ h => by simp at h) (fun h => by simp at h)
        dsimp only at hcall
        set jumps1 := (fillJumpsDFS m.children m.subSz m.descLeaf leafIdx B J N r #[] jumps).ret
        have hrest := ih (r + 1) jumps1 (by omega) hcall.1
        dsimp only at hrest
        refine ⟨hrest.1, ?_, ?_, ?_, ?_⟩
        · have ht1 := hcall.2.1; have ht2 := hrest.2.1
          dsimp only [N] at ht1
          rw [Nat.mul_add, Nat.mul_add]; omega
        · have hs1 := hcall.2.2.1; have hs2 := hrest.2.2.1
          rw [Nat.mul_add]; omega
        · intro lid hlid hall
          rw [hrest.2.2.2.1 lid hlid (fun w hw hge => hall w hw (by omega))]
          exact hcall.2.2.2.1 lid hlid (fun w hw ⟨t, ht⟩ h1 h2 => by
            have hrt_w : m.treeRoot.getD w 0 = r := by
              rw [← hroot_anc w hw (max t (m.depth.getD w 0)) (Nat.le_max_right _ _)]
              rw [show max t (m.depth.getD w 0) = t + (max t (m.depth.getD w 0) - t) by omega,
                kthAnc_add, ht, kthAnc_of_root hpr]
            exact hall w hw (by omega) h1 h2)
        · intro w hw hge h1 h2
          by_cases hrt_eq : m.treeRoot.getD w 0 = r
          · have hnot_gt : ∀ w' < N, r + 1 ≤ m.treeRoot.getD w' 0 →
                B ≤ m.subSz.getD w' 0 → m.descLeaf.getD w' 0 = w' →
                leafIdx.getD w' 0 ≠ leafIdx.getD w 0 := by
              intro w' hw' hge' h1' h2' heq
              have hweq : w' = w := hids.2.2.2.2 w' w hw' hw h1' h2' h1 h2 heq
              subst hweq; omega
            rw [hrest.2.2.2.1 (leafIdx.getD w 0) (hids.2.2.2.1 w hw h1 h2) hnot_gt]
            exact hcall.2.2.2.2 w hw ⟨m.depth.getD w 0,
              by rw [hroot_anc w hw _ le_rfl, hrt_eq]⟩ h1 h2
          · exact hrest.2.2.2.2 w hw (by omega) h1 h2
      · simp only [hpr, ↓reduceIte]
        rw [hflt]
        simp only [hpr, ↓reduceIte, List.nil_append]
        have hrest := ih (r + 1) jumps (by omega) hjsz
        dsimp only at hrest
        have hroot_ne_r : ∀ w < N, m.treeRoot.getD w 0 ≠ r := by
          intro w hw heq
          have h1 : parent.getD (m.treeRoot.getD w 0) 0 = m.treeRoot.getD w 0 := by
            have ha := hroot_anc w hw (m.depth.getD w 0) le_rfl
            have hb := hroot_anc w hw (m.depth.getD w 0 + 1) (by omega)
            rw [kthAnc_succ_right, ha] at hb
            exact hb
          rw [heq] at h1; exact hpr h1
        exact ⟨hrest.1, by omega, hrest.2.2.1,
          fun lid hlid hall => hrest.2.2.2.1 lid hlid (fun w hw hge => hall w hw (by omega)),
          fun w hw hge => hrest.2.2.2.2 w hw (by have := hroot_ne_r w hw; omega)⟩
  unfold buildMacroJumps
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
    arrMkT_ret, arrMkT_time]
  have hmain := hall_roots N 0 (Array.replicate numLeaves #[]) (by omega) Array.size_replicate
  dsimp only at hmain
  have hflt0 : (List.range N).filter (fun u => decide (0 ≤ u ∧ parent.getD u 0 = u)) =
      (List.range N).filter (fun r => decide (parent.getD r 0 = r)) := by
    apply List.filter_congr; intro u _; simp
  rw [hflt0, hroots_subSz, hroots_subMl, nestedArraySpace_replicate_empty] at hmain
  refine ⟨?_, hids.1, hnumLeaves_le, hmain.1, ?_, fun w hw hml => ?_⟩
  · have ht1 := hids.2.2.1; have ht2 := hmain.2.1
    have hmul : (2 * J + 3) * numLeaves ≤ (2 * J + 3) * (N / B) :=
      Nat.mul_le_mul_left _ hnumLeaves_le
    have hmul' : (2 * J + 4) * (N / B) = (2 * J + 3) * (N / B) + N / B := by
      rw [show 2 * J + 4 = (2 * J + 3) + 1 by omega, Nat.add_mul, Nat.one_mul]
    change (assignLeafIdsAux m.subSz m.descLeaf B 0 N #[] 0).time +
      (numLeaves + 1 +
        ((fillAllRootsAux parent m.children m.subSz m.descLeaf leafIdx B J 0 N
          (Array.replicate numLeaves #[])).time + 0)) ≤ _
    omega
  · have hsp := hmain.2.2.1
    have hmul : numLeaves * (J + 1) ≤ (N / B) * (J + 1) := Nat.mul_le_mul_right _ hnumLeaves_le
    have hmul2 : numLeaves + J * numLeaves = numLeaves * (J + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm J numLeaves]; omega
    change nestedArraySpace
      (fillAllRootsAux parent m.children m.subSz m.descLeaf leafIdx B J 0 N
        (Array.replicate numLeaves #[])).ret ≤ _
    omega
  · have hml' := (hml_iff w hw).mpr hml
    exact ⟨hids.2.2.2.1 w hw hml'.1 hml'.2,
      (hmain.2.2.2.2 w hw (Nat.zero_le _) hml'.1 hml'.2).1,
      (hmain.2.2.2.2 w hw (Nat.zero_le _) hml'.1 hml'.2).2⟩

end Papers.arxiv_1901_10722

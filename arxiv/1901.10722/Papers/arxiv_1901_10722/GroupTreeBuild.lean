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
public import Papers.arxiv_1901_10722.BitmaskTable
public import Papers.arxiv_1901_10722.LevelAncestorMicro
import Papers.arxiv_1901_10722.BatchedExtTime

/-!
# Local $\mathcal{R}_i$-Tree Construction for Lemma 7

Implements the $O(m)$-time bottom-up construction of the $\mathcal{R}_i$-tree (`main.tex:741-788`)
for a single text position $i$ with $m = |\mathcal{A}_i| = O(\log n)$ palindrome groups.
Processing groups $r = m - 1, \ldots, 0$ in strictly decreasing order of $d_r$ using the word-packed
bitmask from `BitmaskTable.lean` yields a topological tree (`IsTopoForest`) on `2 * m` nodes rooted
at `0` whose strict ancestors of each leaf `m + j` are precisely `{x < m | InRInterval x j}`.
-/

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean

public section

/-- Predicate expressing that sparse-SA leaf `j` lies in the maximal `≥ d_x` LCP interval around
`invA[x]` (equivalently `d_x ≤ lcp(W_x, W_{A[j]})`). -/
@[expose] def InRInterval (invA lcpRow diffs : Array ℕ) (x j : ℕ) : Prop :=
  ∀ t, min (invA.getD x 0) j < t → t ≤ max (invA.getD x 0) j →
    diffs.getD x 0 ≤ lcpRow.getD t 0

/-- Mutable state of the bottom-up local $\mathcal{R}_i$-tree construction. -/
structure LocalRTreeState where
  /-- Parent pointer for local nodes `0 .. 2 * m - 1` (`0 .. m - 1` internal,
  `m .. 2 * m - 1` leaves). -/
  locParent : Array ℕ
  /-- Leftmost leaf index covered by each node `0 .. 2 * m - 1`. -/
  leftEnd : Array ℕ
  /-- Rightmost leaf index covered by each node `0 .. 2 * m - 1`. -/
  rightEnd : Array ℕ
  /-- Current active component root starting at left endpoint `L < m`. -/
  topAtL : Array ℕ
  /-- Current active component root ending at right endpoint `R < m`. -/
  topAtR : Array ℕ
  /-- Packed bitmask of active component left endpoints. -/
  bm : Array ℕ

private def initInvAAux (saRow : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, invA => pure invA
  | j, fuel + 1, invA => do
    let r ← arrGetT saRow j
    let invA' ← arrSetT invA r j
    initInvAAux saRow (j + 1) fuel invA'

private def initDiffsAux (gsRow : Array PalGroup) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | r, fuel + 1, acc => do
    let g ← tick1 (gsRow.getD r ⟨0, 0, 0⟩)
    let acc' ← arrPushT acc g.diff
    initDiffsAux gsRow (r + 1) fuel acc'

private def initIdArrAux : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | i, fuel + 1, acc => do
    let acc' ← arrPushT acc i
    initIdArrAux (i + 1) fuel acc'

private def initLeafEndAux (m : ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | i, fuel + 1, acc => do
    let acc' ← arrPushT acc (i - m)
    initLeafEndAux m (i + 1) fuel acc'

private def initTopAux (m : ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | j, fuel + 1, acc => do
    let acc' ← arrPushT acc (m + j)
    initTopAux m (j + 1) fuel acc'

private def mergeLeftAux (lcpRow : Array ℕ) (B r d : ℕ) :
    ℕ → ℕ → Array ℕ → Array ℕ → Array ℕ → Array ℕ → TimeM ℕ (ℕ × Array ℕ × Array ℕ)
  | 0, L, locParent, _, _, bm => pure (L, locParent, bm)
  | fuel + 1, L, locParent, leftEnd, topAtR, bm => do
    if L = 0 then
      pure (L, locParent, bm)
    else do
      let lcpVal ← arrGetT lcpRow L
      if lcpVal < d then
        pure (L, locParent, bm)
      else do
        let cL ← arrGetT topAtR (L - 1)
        let L' ← arrGetT leftEnd cL
        let locParent' ← arrSetT locParent cL r
        let bm' ← bmClearT bm B L
        mergeLeftAux lcpRow B r d fuel L' locParent' leftEnd topAtR bm'

private def mergeRightAux (lcpRow : Array ℕ) (m B r d : ℕ) :
    ℕ → ℕ → Array ℕ → Array ℕ → Array ℕ → Array ℕ → TimeM ℕ (ℕ × Array ℕ × Array ℕ)
  | 0, R, locParent, _, _, bm => pure (R, locParent, bm)
  | fuel + 1, R, locParent, rightEnd, topAtL, bm => do
    if R + 1 ≥ m then
      pure (R, locParent, bm)
    else do
      let lcpVal ← arrGetT lcpRow (R + 1)
      if lcpVal < d then
        pure (R, locParent, bm)
      else do
        let cR ← arrGetT topAtL (R + 1)
        let R' ← arrGetT rightEnd cR
        let locParent' ← arrSetT locParent cR r
        let bm' ← bmClearT bm B (R + 1)
        mergeRightAux lcpRow m B r d fuel R' locParent' rightEnd topAtL bm'

private def processGroupsAux (msb invA lcpRow diffs : Array ℕ) (m B : ℕ) :
    ℕ → LocalRTreeState → TimeM ℕ LocalRTreeState
  | 0, st => pure st
  | rem + 1, st =>
    let r := rem
    let mJ0 := arrGetT invA r
    let mD := arrGetT diffs r
    let mL0 := bmPrevSetT msb st.bm B mJ0.ret
    let mC0 := arrGetT st.topAtL mL0.ret
    let mR0 := arrGetT st.rightEnd mC0.ret
    let mLp1 := arrSetT st.locParent mC0.ret r
    let mL := mergeLeftAux lcpRow B r mD.ret m mL0.ret mLp1.ret st.leftEnd st.topAtR st.bm
    let mR := mergeRightAux lcpRow m B r mD.ret m mR0.ret mL.ret.2.1 st.rightEnd st.topAtL
      mL.ret.2.2
    let mLe := arrSetT st.leftEnd r mL.ret.1
    let mRe := arrSetT st.rightEnd r mR.ret.1
    let mTopL := arrSetT st.topAtL mL.ret.1 r
    let mTopR := arrSetT st.topAtR mR.ret.1 r
    let mNext := processGroupsAux msb invA lcpRow diffs m B rem
      ⟨mR.ret.2.1, mLe.ret, mRe.ret, mTopL.ret, mTopR.ret, mR.ret.2.2⟩
    ⟨mNext.ret,
      mJ0.time + mD.time + mL0.time + mC0.time + mR0.time + mLp1.time +
        mL.time + mR.time + mLe.time + mRe.time + mTopL.time + mTopR.time + mNext.time⟩

private def initLocalRTreeStateT (m B : ℕ) : TimeM ℕ LocalRTreeState :=
  let mLp0 := initIdArrAux 0 (2 * m) #[]
  let mLe0 := initLeafEndAux m 0 (2 * m) #[]
  let mRe0 := initLeafEndAux m 0 (2 * m) #[]
  let mTopL0 := initTopAux m 0 m #[]
  let mTopR0 := initTopAux m 0 m #[]
  let mBm0 := bmInitT m B
  ⟨⟨mLp0.ret, mLe0.ret, mRe0.ret, mTopL0.ret, mTopR0.ret, mBm0.ret⟩,
    mLp0.time + mLe0.time + mRe0.time + mTopL0.time + mTopR0.time + mBm0.time⟩

/-- Build the local $\mathcal{R}_i$-tree parent array (`size = 2 * m`) and `diffs` array
(`size = m`) for a single text position `i` (`m = gsRow.size ≥ 1`) in $O(m)$ time. -/
def buildLocalRTreeT (msb : Array ℕ) (B : ℕ) (gsRow : Array PalGroup)
    (saRow lcpRow : Array ℕ) : TimeM ℕ (Array ℕ × Array ℕ) :=
  let m := gsRow.size
  let mInvA0 := arrMkT m 0
  let mInvA := initInvAAux saRow 0 m mInvA0.ret
  let mDiffs := initDiffsAux gsRow 0 m #[]
  let mSt0 := initLocalRTreeStateT m B
  let mFin := processGroupsAux msb mInvA.ret lcpRow mDiffs.ret m B m mSt0.ret
  ⟨(mFin.ret.locParent, mDiffs.ret),
    mInvA0.time + mInvA.time + mDiffs.time + mSt0.time + mFin.time⟩

/-! ## Initialization lemmas -/

private theorem initInvAAux_spec (saRow : Array ℕ) (m : ℕ) (hsa_sz : saRow.size = m)
    (hperm : saRow.toList.Perm (List.range m)) :
    ∀ fuel j (invA : Array ℕ),
      j + fuel = m → invA.size = m →
      (∀ t < j, invA.getD (saRow.getD t 0) 0 = t) →
      let res := (initInvAAux saRow j fuel invA).ret
      res.size = m ∧ (initInvAAux saRow j fuel invA).time = 2 * fuel ∧
      ∀ t < m, res.getD (saRow.getD t 0) 0 = t := by
  have hlt : ∀ t < m, saRow.getD t 0 < m := by
    intro t ht
    have hmem : saRow.getD t 0 ∈ saRow.toList := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        ← Array.getElem_toList]
      exact List.getElem_mem (by rw [Array.length_toList]; omega)
    rw [hperm.mem_iff, List.mem_range] at hmem; exact hmem
  have hinj : ∀ a b, a < m → b < m → saRow.getD a 0 = saRow.getD b 0 → a = b := by
    intro a b ha hb heq
    have hnd : saRow.toList.Nodup := hperm.nodup_iff.mpr List.nodup_range
    have ha' : a < saRow.toList.length := by rw [Array.length_toList]; omega
    have hb' : b < saRow.toList.length := by rw [Array.length_toList]; omega
    have hge : saRow.toList[a]'ha' = saRow.toList[b]'hb' := by
      rw [Array.getElem_toList, Array.getElem_toList]
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega),
        Option.getD_some, Option.getD_some] at heq
      exact heq
    exact (List.Nodup.getElem_inj_iff hnd).mp hge
  intro fuel
  induction fuel with
  | zero =>
    intro j invA hjf hsz hinv
    have hj : j = m := by omega
    subst hj
    simp only [initInvAAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, rfl, hinv⟩
  | succ fuel ih =>
    intro j invA hjf hsz hinv
    unfold initInvAAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
    have hinv' : ∀ t < j + 1,
        (invA.setIfInBounds (saRow.getD j 0) j).getD (saRow.getD t 0) 0 = t := by
      intro t ht
      by_cases htj : t = j
      · subst htj
        exact arrGetD_set_eq_s _ _ _ _ (by rw [hsz]; exact hlt t (by omega))
      · have hne : saRow.getD t 0 ≠ saRow.getD j 0 :=
          fun heq => htj (hinj t j (by omega) (by omega) heq)
        rw [arrGetD_set_ne_s _ _ _ _ _ hne]
        exact hinv t (by omega)
    have hsub := ih (j + 1) (invA.setIfInBounds (saRow.getD j 0) j) (by omega)
      (by rw [Array.size_setIfInBounds, hsz]) hinv'
    exact ⟨hsub.1, by omega, hsub.2.2⟩

private theorem arrGetD_push_step {acc : Array ℕ} {n v t : ℕ}
    (hsz : acc.size = n) (ht : t < n + 1) :
    (acc.push v).getD t 0 = if t = n then v else acc.getD t 0 := by
  by_cases htn : t = n
  · subst htn
    simp only [↓reduceIte]
    rw [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega), Option.getD_some]
    simpa only [hsz] using Array.getElem_push_eq (xs := acc) (x := v)
  · simp only [htn, ↓reduceIte]
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega),
      Array.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some,
      Array.getElem_push_lt (by omega)]

private theorem initDiffsAux_spec (gsRow : Array PalGroup) :
    ∀ fuel r (acc : Array ℕ),
      r + fuel = gsRow.size → acc.size = r →
      (∀ t < r, acc.getD t 0 = (gsRow.getD t ⟨0, 0, 0⟩).diff) →
      let res := (initDiffsAux gsRow r fuel acc).ret
      res.size = gsRow.size ∧ (initDiffsAux gsRow r fuel acc).time = 2 * fuel ∧
      ∀ t < gsRow.size, res.getD t 0 = (gsRow.getD t ⟨0, 0, 0⟩).diff := by
  intro fuel
  induction fuel with
  | zero =>
    intro r acc hrf hsz hinv
    have hr : r = gsRow.size := by omega
    subst hr; simp only [initDiffsAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, rfl, hinv⟩
  | succ fuel ih =>
    intro r acc hrf hsz hinv
    unfold initDiffsAux
    simp only [TimeM.ret_bind, TimeM.time_bind, tick1_ret, tick1_time,
      arrPushT_ret, arrPushT_time]
    have hinv' : ∀ t < r + 1,
        (acc.push (gsRow.getD r ⟨0, 0, 0⟩).diff).getD t 0 = (gsRow.getD t ⟨0, 0, 0⟩).diff := by
      intro t ht
      rw [arrGetD_push_step hsz ht]
      split_ifs with htr
      · subst htr; rfl
      · exact hinv t (by omega)
    have hsub := ih (r + 1) (acc.push (gsRow.getD r ⟨0, 0, 0⟩).diff) (by omega)
      (by rw [Array.size_push, hsz]) hinv'
    exact ⟨hsub.1, by omega, hsub.2.2⟩

private theorem initIdArrAux_spec :
    ∀ fuel i (acc : Array ℕ),
      acc.size = i → (∀ t < i, acc.getD t 0 = t) →
      let res := (initIdArrAux i fuel acc).ret
      res.size = i + fuel ∧ (initIdArrAux i fuel acc).time = fuel ∧
      ∀ t < i + fuel, res.getD t 0 = t := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc hsz hinv
    simp only [initIdArrAux, TimeM.ret_pure, TimeM.time_pure, Nat.add_zero]
    exact ⟨hsz, trivial, hinv⟩
  | succ fuel ih =>
    intro i acc hsz hinv
    unfold initIdArrAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
    have hinv' : ∀ t < i + 1, (acc.push i).getD t 0 = t := by
      intro t ht
      rw [arrGetD_push_step hsz ht]
      split_ifs with hti
      · exact hti.symm
      · exact hinv t (by omega)
    have hsub := ih (i + 1) (acc.push i) (by rw [Array.size_push, hsz]) hinv'
    exact ⟨by omega, by omega, fun t ht => hsub.2.2 t (by omega)⟩

private theorem initLeafEndAux_spec (m : ℕ) :
    ∀ fuel i (acc : Array ℕ),
      acc.size = i → (∀ t < i, acc.getD t 0 = t - m) →
      let res := (initLeafEndAux m i fuel acc).ret
      res.size = i + fuel ∧ (initLeafEndAux m i fuel acc).time = fuel ∧
      ∀ t < i + fuel, res.getD t 0 = t - m := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc hsz hinv
    simp only [initLeafEndAux, TimeM.ret_pure, TimeM.time_pure, Nat.add_zero]
    exact ⟨hsz, trivial, hinv⟩
  | succ fuel ih =>
    intro i acc hsz hinv
    unfold initLeafEndAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
    have hinv' : ∀ t < i + 1, (acc.push (i - m)).getD t 0 = t - m := by
      intro t ht
      rw [arrGetD_push_step hsz ht]
      split_ifs with hti
      · subst hti; rfl
      · exact hinv t (by omega)
    have hsub := ih (i + 1) (acc.push (i - m)) (by rw [Array.size_push, hsz]) hinv'
    exact ⟨by omega, by omega, fun t ht => hsub.2.2 t (by omega)⟩

private theorem initTopAux_spec (m : ℕ) :
    ∀ fuel j (acc : Array ℕ),
      acc.size = j → (∀ t < j, acc.getD t 0 = m + t) →
      let res := (initTopAux m j fuel acc).ret
      res.size = j + fuel ∧ (initTopAux m j fuel acc).time = fuel ∧
      ∀ t < j + fuel, res.getD t 0 = m + t := by
  intro fuel
  induction fuel with
  | zero =>
    intro j acc hsz hinv
    simp only [initTopAux, TimeM.ret_pure, TimeM.time_pure, Nat.add_zero]
    exact ⟨hsz, trivial, hinv⟩
  | succ fuel ih =>
    intro j acc hsz hinv
    unfold initTopAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
    have hinv' : ∀ t < j + 1, (acc.push (m + j)).getD t 0 = m + t := by
      intro t ht
      rw [arrGetD_push_step hsz ht]
      split_ifs with htj
      · subst htj; rfl
      · exact hinv t (by omega)
    have hsub := ih (j + 1) (acc.push (m + j)) (by rw [Array.size_push, hsz]) hinv'
    exact ⟨by omega, by omega, fun t ht => hsub.2.2 t (by omega)⟩

/-! ## Loop invariant, merge-walk correctness, and ancestor theorem -/

private structure LocalTreeInv (m B numBlocks : ℕ) (invA lcpRow diffs : Array ℕ)
    (rem : ℕ) (st : LocalRTreeState) : Prop where
  hsz_lp : st.locParent.size = 2 * m
  hsz_le : st.leftEnd.size = 2 * m
  hsz_re : st.rightEnd.size = 2 * m
  hsz_tl : st.topAtL.size = m
  hsz_tr : st.topAtR.size = m
  hsz_bm : st.bm.size = numBlocks
  hbm_bd : ∀ b < numBlocks, st.bm.getD b 0 < 2 ^ B
  hbit0 : bmBit st.bm B 0 = true
  htopo : IsTopoForest st.locParent
  hpar_lt : ∀ v < 2 * m, st.locParent.getD v 0 = v ∨ st.locParent.getD v 0 < m
  hunproc : ∀ u < rem, st.locParent.getD u 0 = u
  hcomp : ∀ L < m, bmBit st.bm B L = true →
    let c := st.topAtL.getD L 0
    let R := st.rightEnd.getD c 0
    rem ≤ c ∧ c < 2 * m ∧ st.locParent.getD c 0 = c ∧
    st.leftEnd.getD c 0 = L ∧ L ≤ R ∧ R < m ∧ st.topAtR.getD R 0 = c ∧
    (∀ t, L < t → t ≤ R → bmBit st.bm B t = false) ∧
    (R + 1 < m → bmBit st.bm B (R + 1) = true) ∧
    (∀ t, L < t → t ≤ R → ∀ x < rem, diffs.getD x 0 < lcpRow.getD t 0)
  hroot : ∀ j < m, ∀ L < m, bmBit st.bm B L = true →
    L ≤ j → j ≤ st.rightEnd.getD (st.topAtL.getD L 0) 0 →
    kthAnc st.locParent (2 * m) (m + j) = st.topAtL.getD L 0
  hanc : ∀ j < m, ∀ x, rem ≤ x → x < m →
    (InRInterval invA lcpRow diffs x j ↔ ∃ s, 1 ≤ s ∧ kthAnc st.locParent s (m + j) = x)

private theorem kthAnc_eq_fixed_of_topo {p : Array ℕ} (hf : IsTopoForest p) :
    ∀ k v, v < p.size → (p.getD (kthAnc p k v) 0 = kthAnc p k v ∨ kthAnc p k v + k ≤ v) := by
  intro k
  induction k with
  | zero => intro v _; exact Or.inr (by rw [kthAnc_zero]; omega)
  | succ k ih =>
    intro v hv
    rw [kthAnc_succ_right]
    have hkv : kthAnc p k v < p.size := kthAnc_lt hf k hv
    have hle : p.getD (kthAnc p k v) 0 ≤ kthAnc p k v := hf.le hkv
    rcases ih v hv with hfix | hstep
    · rw [hfix]; exact Or.inl hfix
    · by_cases heq : p.getD (kthAnc p k v) 0 = kthAnc p k v
      · rw [heq]; exact Or.inl heq
      · exact Or.inr (by omega)

private theorem kthAnc_eq_of_ge_size {p : Array ℕ} (hf : IsTopoForest p) {v : ℕ}
    (hv : v < p.size) {s : ℕ} (hs : p.size ≤ s) :
    p.getD (kthAnc p s v) 0 = kthAnc p s v := by
  rcases kthAnc_eq_fixed_of_topo hf s v hv with hfix | hle
  · exact hfix
  · omega

private theorem kthAnc_ge_fixed_eq {p : Array ℕ} {v d : ℕ}
    (hd : p.getD (kthAnc p d v) 0 = kthAnc p d v) {s : ℕ} (hs : d ≤ s) :
    kthAnc p s v = kthAnc p d v := by
  have hsplit : s = d + (s - d) := by omega
  rw [hsplit, kthAnc_add, kthAnc_of_root hd]

private theorem kthAnc_first_hit {p : Array ℕ} (hf : IsTopoForest p) {v r : ℕ}
    (hv : v < p.size) (hroot : kthAnc p p.size v = r) :
    ∃ d ≤ p.size, kthAnc p d v = r ∧
      ∀ s < d, kthAnc p s v ≠ r ∧ p.getD (kthAnc p s v) 0 < kthAnc p s v := by
  have hex : ∃ d, kthAnc p d v = r := ⟨p.size, hroot⟩
  let d := Nat.find hex
  have hd_eq : kthAnc p d v = r := Nat.find_spec hex
  have hd_le : d ≤ p.size := Nat.find_min' hex hroot
  refine ⟨d, hd_le, hd_eq, fun s hs => ?_⟩
  have hne : kthAnc p s v ≠ r := Nat.find_min hex hs
  have hlt : p.getD (kthAnc p s v) 0 < kthAnc p s v := by
    have hle := hf.le (kthAnc_lt hf s hv)
    by_contra hge
    have hfix : p.getD (kthAnc p s v) 0 = kthAnc p s v := by omega
    have := kthAnc_ge_fixed_eq hfix (le_of_lt hs)
    rw [hd_eq] at this
    exact hne this.symm
  exact ⟨hne, hlt⟩

private theorem kthAnc_congr_upto {p1 p2 : Array ℕ} {v : ℕ} :
    ∀ d, (∀ s < d, p2.getD (kthAnc p1 s v) 0 = p1.getD (kthAnc p1 s v) 0) →
      kthAnc p2 d v = kthAnc p1 d v := by
  intro d
  induction d with
  | zero => intro _; rw [kthAnc_zero, kthAnc_zero]
  | succ d ih =>
    intro h
    rw [kthAnc_succ_right, kthAnc_succ_right,
      ih (fun s hs => h s (Nat.lt_succ_of_lt hs)), h d (Nat.lt_succ_self d)]

private theorem comp_unique_start {bm : Array ℕ} {B m : ℕ}
    {topAtL rightEnd : Array ℕ}
    (hbit0 : bmBit bm B 0 = true)
    (hcomp : ∀ L < m, bmBit bm B L = true →
      let c := topAtL.getD L 0
      let R := rightEnd.getD c 0
      L ≤ R ∧ R < m ∧
      (∀ t, L < t → t ≤ R → bmBit bm B t = false) ∧
      (R + 1 < m → bmBit bm B (R + 1) = true)) :
    ∀ j < m, ∃ L < m, bmBit bm B L = true ∧ L ≤ j ∧ j ≤ rightEnd.getD (topAtL.getD L 0) 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h0 : j = 0
    · subst h0
      have hc := hcomp 0 hj hbit0
      exact ⟨0, hj, hbit0, le_rfl, hc.1⟩
    · by_cases hbj : bmBit bm B j = true
      · have hc := hcomp j hj hbj
        exact ⟨j, hj, hbj, le_rfl, hc.1⟩
      · obtain ⟨L, hLm, hLb, hLj, hRj⟩ := ih (j - 1) (by omega) (by omega)
        have hc := hcomp L hLm hLb
        by_cases heq : j - 1 = rightEnd.getD (topAtL.getD L 0) 0
        · have hnext := hc.2.2.2 (by omega)
          rw [show rightEnd.getD (topAtL.getD L 0) 0 + 1 = j by omega] at hnext
          exact absurd hnext hbj
        · exact ⟨L, hLm, hLb, by omega, by omega⟩

private theorem comp_of_prev_set {bm : Array ℕ} {B m j L : ℕ}
    {topAtL rightEnd : Array ℕ}
    (hj : j < m) (hL_le : L ≤ j) (hLb : bmBit bm B L = true)
    (hnone : ∀ t, L < t → t ≤ j → bmBit bm B t = false)
    (hcomp : ∀ L' < m, bmBit bm B L' = true →
      let c := topAtL.getD L' 0
      let R := rightEnd.getD c 0
      L' ≤ R ∧ R < m ∧
      (∀ t, L' < t → t ≤ R → bmBit bm B t = false) ∧
      (R + 1 < m → bmBit bm B (R + 1) = true)) :
    j ≤ rightEnd.getD (topAtL.getD L 0) 0 := by
  have hc := hcomp L (by omega) hLb
  by_contra hgt
  have hnext := hc.2.2.2 (by omega)
  have hfalse := hnone (rightEnd.getD (topAtL.getD L 0) 0 + 1) (by omega) (by omega)
  rw [hnext] at hfalse; cases hfalse

private theorem mergeLeftAux_run {m B numBlocks r d : ℕ}
    (hB : 1 ≤ B) (hm_bd : m ≤ numBlocks * B) (hr : r < m)
    (lcpRow leftEnd rightEnd topAtL topAtR : Array ℕ) (bmOrig : Array ℕ)
    (hbit0O : bmBit bmOrig B 0 = true)
    (hcompO : ∀ L < m, bmBit bmOrig B L = true →
      let c := topAtL.getD L 0
      let R := rightEnd.getD c 0
      r < c ∧ c < 2 * m ∧ leftEnd.getD c 0 = L ∧ L ≤ R ∧ R < m ∧ topAtR.getD R 0 = c ∧
      (∀ t, L < t → t ≤ R → bmBit bmOrig B t = false) ∧
      (R + 1 < m → bmBit bmOrig B (R + 1) = true) ∧
      (∀ t, L < t → t ≤ R → d < lcpRow.getD t 0))
    (L0 : ℕ) (hL0_m : L0 < m) :
    ∀ fuel L (lp bm : Array ℕ),
      bmPopCount bm B m ≤ fuel →
      L ≤ L0 → bmBit bmOrig B L = true →
      lp.size = 2 * m → bm.size = numBlocks →
      (∀ b < numBlocks, bm.getD b 0 < 2 ^ B) →
      (∀ t < m, bmBit bm B t = if L < t ∧ t ≤ L0 then false else bmBit bmOrig B t) →
      (∀ t, L < t → t ≤ L0 → d ≤ lcpRow.getD t 0) →
      let res := (mergeLeftAux lcpRow B r d fuel L lp leftEnd topAtR bm).ret
      res.1 ≤ L ∧
      bmBit bmOrig B res.1 = true ∧
      (res.1 = 0 ∨ lcpRow.getD res.1 0 < d) ∧
      (∀ t, res.1 < t → t ≤ L0 → d ≤ lcpRow.getD t 0) ∧
      res.2.1.size = 2 * m ∧
      res.2.2.size = numBlocks ∧
      (∀ b < numBlocks, res.2.2.getD b 0 < 2 ^ B) ∧
      (∀ t < m, bmBit res.2.2 B t = if res.1 < t ∧ t ≤ L0 then false else bmBit bmOrig B t) ∧
      (∀ v < 2 * m, res.2.1.getD v 0 =
        if (∃ L' < m, bmBit bmOrig B L' = true ∧ res.1 ≤ L' ∧ L' < L ∧ topAtL.getD L' 0 = v)
        then r else lp.getD v 0) ∧
      bmPopCount res.2.2 B m ≤ bmPopCount bm B m ∧
      (mergeLeftAux lcpRow B r d fuel L lp leftEnd topAtR bm).time ≤
        9 * (bmPopCount bm B m - bmPopCount res.2.2 B m) + 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro L lp bm hpop hL_le hLb hlp hbm hbd hbits hlcp
    have h0_set : bmBit bm B 0 = true := by
      have := hbits 0 (by omega); simp only [Nat.not_lt_zero, false_and, ↓reduceIte] at this
      rw [this, hbit0O]
    have hpos : 1 ≤ bmPopCount bm B m := bmPopCount_pos_of_bit (by omega) h0_set
    omega
  | succ fuel ih =>
    intro L lp bm hpop hL_le hLb hlp hbm hbd hbits hlcp
    simp only [mergeLeftAux]
    by_cases hL0 : L = 0
    · subst hL0
      simp only [↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      refine ⟨le_rfl, hLb, Or.inl trivial, hlcp, hlp, hbm, hbd, hbits, ?_, le_rfl, by omega⟩
      intro v _
      have hnex : ¬∃ L' < m, bmBit bmOrig B L' = true ∧ 0 ≤ L' ∧ L' < 0 ∧
          topAtL.getD L' 0 = v := by rintro ⟨_, _, _, _, h2, _⟩; omega
      simp only [hnex, ↓reduceIte]
    · simp only [hL0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        show (default : ℕ) = 0 from rfl]
      by_cases hlt : lcpRow.getD L 0 < d
      · simp only [hlt, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        refine ⟨le_rfl, hLb, Or.inr trivial, hlcp, hlp, hbm, hbd, hbits, ?_, le_rfl, by omega⟩
        intro v _
        have hnex : ¬∃ L' < m, bmBit bmOrig B L' = true ∧ L ≤ L' ∧ L' < L ∧
            topAtL.getD L' 0 = v := by rintro ⟨_, _, _, h1, h2, _⟩; omega
        simp only [hnex, ↓reduceIte]
      · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
          arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
        have hcomp_base : ∀ L' < m, bmBit bmOrig B L' = true →
            let c := topAtL.getD L' 0
            let R := rightEnd.getD c 0
            L' ≤ R ∧ R < m ∧ (∀ t, L' < t → t ≤ R → bmBit bmOrig B t = false) ∧
            (R + 1 < m → bmBit bmOrig B (R + 1) = true) := fun L' hL' hb' =>
          let h := hcompO L' hL' hb'
          ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
        obtain ⟨L', hL'm, hL'b, hL'le, hR'ge⟩ :=
          comp_unique_start hbit0O hcomp_base (L - 1) (by omega)
        have hcL' := hcompO L' hL'm hL'b
        set cL' := topAtL.getD L' 0
        have hR'_eq : rightEnd.getD cL' 0 = L - 1 := by
          by_contra hne
          have hfalse := hcL'.2.2.2.2.2.2.1 L (by omega) (by omega)
          rw [hLb] at hfalse; cases hfalse
        have hL'lt : L' < L := by have := hcL'.2.2.2.1; omega
        have htopR_eq : topAtR.getD (L - 1) 0 = cL' := by rw [← hR'_eq]; exact hcL'.2.2.2.2.2.1
        have hle_eq : leftEnd.getD cL' 0 = L' := hcL'.2.2.1
        have hbmL : bmBit bm B L = true := by
          have := hbits L (by omega)
          simp only [show ¬(L < L ∧ L ≤ L0) by omega, ↓reduceIte] at this
          rw [this, hLb]
        have hclr := bmClearT_spec hB (by omega : L < m) (by rw [hbm]; exact hm_bd)
          (fun b hb => hbd b (by rw [hbm] at hb; exact hb)) hbmL
        dsimp only at hclr
        set bm' := (bmClearT bm B L).ret
        set lp' := lp.setIfInBounds cL' r
        have hbits' : ∀ t < m, bmBit bm' B t =
            if L' < t ∧ t ≤ L0 then false else bmBit bmOrig B t := by
          intro t ht
          rw [hclr.2.2.2.1 t ht]
          by_cases htL : t = L
          · subst htL
            split_ifs <;> first | rfl | omega
          · rw [ite_eq_right (fun h => absurd h htL), hbits t ht]
            split_ifs <;> first | rfl | omega | exact hcL'.2.2.2.2.2.2.1 t (by omega) (by omega)
        have hlcp' : ∀ t, L' < t → t ≤ L0 → d ≤ lcpRow.getD t 0 := by
          intro t ht1 ht2
          rcases lt_trichotomy t L with htl | rfl | hgt
          · exact Nat.le_of_lt (hcL'.2.2.2.2.2.2.2.2 t ht1 (by omega))
          · omega
          · exact hlcp t hgt ht2
        have hsub := ih L' lp' bm' (by omega) (by omega) hL'b
          (by rw [Array.size_setIfInBounds, hlp]) (by rw [hclr.1, hbm])
          (by intro b hb; exact hclr.2.2.1 b (by rw [hclr.1, hbm]; exact hb)) hbits' hlcp'
        dsimp only at hsub
        rw [htopR_eq, hle_eq]
        set resSub := (mergeLeftAux lcpRow B r d fuel L' lp' leftEnd topAtR bm').ret
        refine ⟨by omega, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1,
          hsub.2.2.2.2.2.1, hsub.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.2.1, ?_,
          by have := hclr.2.2.2.2; have := hsub.2.2.2.2.2.2.2.2.2.1; omega, ?_⟩
        swap
        · have ht_s := hsub.2.2.2.2.2.2.2.2.2.2
          have ht_c := hclr.2.1
          have hp01 := hclr.2.2.2.2
          have hp12 := hsub.2.2.2.2.2.2.2.2.2.1
          dsimp only [bm', lp'] at ht_s hp01 hp12 ⊢
          omega
        intro v hv
        rw [hsub.2.2.2.2.2.2.2.2.1 v hv]
        by_cases hex1 : ∃ L1 < m, bmBit bmOrig B L1 = true ∧
            resSub.1 ≤ L1 ∧ L1 < L' ∧ topAtL.getD L1 0 = v
        · have hex2 : ∃ L1 < m, bmBit bmOrig B L1 = true ∧
              resSub.1 ≤ L1 ∧ L1 < L ∧ topAtL.getD L1 0 = v := by
            obtain ⟨L1, h1, h2, h3, h4, h5⟩ := hex1
            exact ⟨L1, h1, h2, h3, by omega, h5⟩
          simp only [hex1, hex2, ↓reduceIte]
        · simp only [hex1, ↓reduceIte]
          by_cases hvc : v = cL'
          · subst hvc
            have hex2 : ∃ L1 < m, bmBit bmOrig B L1 = true ∧
                resSub.1 ≤ L1 ∧ L1 < L ∧ topAtL.getD L1 0 = cL' :=
              ⟨L', hL'm, hL'b, hsub.1, hL'lt, rfl⟩
            simp only [hex2, ↓reduceIte]
            exact arrGetD_set_eq_s _ _ _ _ (by rw [hlp]; exact hcL'.2.1)
          · have hnex2 : ¬∃ L1 < m, bmBit bmOrig B L1 = true ∧
                resSub.1 ≤ L1 ∧ L1 < L ∧ topAtL.getD L1 0 = v := by
              rintro ⟨L1, h1, h2, h3, h4, h5⟩
              by_cases hL1L' : L1 < L'
              · exact hex1 ⟨L1, h1, h2, h3, hL1L', h5⟩
              · by_cases hL1eq : L1 = L'
                · subst hL1eq; exact hvc h5.symm
                · have hfalse := hcL'.2.2.2.2.2.2.1 L1 (by omega) (by omega)
                  rw [h2] at hfalse; cases hfalse
            simp only [hnex2, ↓reduceIte]
            exact arrGetD_set_ne_s _ _ _ _ _ hvc

private theorem mergeRightAux_run {m B numBlocks r d : ℕ}
    (hB : 1 ≤ B) (hm_bd : m ≤ numBlocks * B)
    (lcpRow leftEnd rightEnd topAtL topAtR : Array ℕ) (bmOrig : Array ℕ)
    (hbit0O : bmBit bmOrig B 0 = true)
    (hcompO : ∀ L < m, bmBit bmOrig B L = true →
      let c := topAtL.getD L 0
      let R := rightEnd.getD c 0
      r < c ∧ c < 2 * m ∧ leftEnd.getD c 0 = L ∧ L ≤ R ∧ R < m ∧ topAtR.getD R 0 = c ∧
      (∀ t, L < t → t ≤ R → bmBit bmOrig B t = false) ∧
      (R + 1 < m → bmBit bmOrig B (R + 1) = true) ∧
      (∀ t, L < t → t ≤ R → d < lcpRow.getD t 0))
    (Lfin R0 : ℕ) (hLfin_le : Lfin ≤ R0) :
    ∀ fuel R (lp bm : Array ℕ),
      bmPopCount bm B m ≤ fuel →
      R0 ≤ R → R < m → (R + 1 < m → bmBit bmOrig B (R + 1) = true) →
      lp.size = 2 * m → bm.size = numBlocks →
      (∀ b < numBlocks, bm.getD b 0 < 2 ^ B) →
      (∀ t < m, bmBit bm B t = if Lfin < t ∧ t ≤ R then false else bmBit bmOrig B t) →
      (∀ t, R0 < t → t ≤ R → d ≤ lcpRow.getD t 0) →
      let res := (mergeRightAux lcpRow m B r d fuel R lp rightEnd topAtL bm).ret
      R ≤ res.1 ∧ res.1 < m ∧
      (res.1 + 1 = m ∨ lcpRow.getD (res.1 + 1) 0 < d) ∧
      (res.1 + 1 < m → bmBit bmOrig B (res.1 + 1) = true) ∧
      (∀ t, R0 < t → t ≤ res.1 → d ≤ lcpRow.getD t 0) ∧
      res.2.1.size = 2 * m ∧
      res.2.2.size = numBlocks ∧
      (∀ b < numBlocks, res.2.2.getD b 0 < 2 ^ B) ∧
      (∀ t < m, bmBit res.2.2 B t = if Lfin < t ∧ t ≤ res.1 then false else bmBit bmOrig B t) ∧
      (∀ v < 2 * m, res.2.1.getD v 0 =
        if (∃ L' < m, bmBit bmOrig B L' = true ∧ R < L' ∧ L' ≤ res.1 ∧ topAtL.getD L' 0 = v)
        then r else lp.getD v 0) ∧
      bmPopCount res.2.2 B m ≤ bmPopCount bm B m ∧
      (mergeRightAux lcpRow m B r d fuel R lp rightEnd topAtL bm).time ≤
        9 * (bmPopCount bm B m - bmPopCount res.2.2 B m) + 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro R lp bm hpop _ _ _ _ _ _ hbits _
    have h0_set : bmBit bm B 0 = true := by
      have := hbits 0 (by omega); simp only [Nat.not_lt_zero, false_and, ↓reduceIte] at this
      rw [this, hbit0O]
    have hpos : 1 ≤ bmPopCount bm B m := bmPopCount_pos_of_bit (by omega) h0_set
    omega
  | succ fuel ih =>
    intro R lp bm hpop hR0_le hRm hRend hlp hbm hbd hbits hlcp
    simp only [mergeRightAux]
    by_cases hRm1 : R + 1 ≥ m
    · simp only [hRm1, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      refine ⟨le_rfl, hRm, Or.inl (by omega), hRend, hlcp, hlp, hbm, hbd, hbits, ?_, le_rfl,
        by omega⟩
      intro v _
      have hnex : ¬∃ L' < m, bmBit bmOrig B L' = true ∧ R < L' ∧ L' ≤ R ∧
          topAtL.getD L' 0 = v := by rintro ⟨_, _, _, h1, h2, _⟩; omega
      simp only [hnex, ↓reduceIte]
    · simp only [hRm1, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        show (default : ℕ) = 0 from rfl]
      by_cases hlt : lcpRow.getD (R + 1) 0 < d
      · simp only [hlt, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
        refine ⟨le_rfl, hRm, Or.inr trivial, hRend, hlcp, hlp, hbm, hbd, hbits, ?_, le_rfl,
          by omega⟩
        intro v _
        have hnex : ¬∃ L' < m, bmBit bmOrig B L' = true ∧ R < L' ∧ L' ≤ R ∧
            topAtL.getD L' 0 = v := by rintro ⟨_, _, _, h1, h2, _⟩; omega
        simp only [hnex, ↓reduceIte]
      · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
          arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
        have hRb : bmBit bmOrig B (R + 1) = true := hRend (by omega)
        have hcR := hcompO (R + 1) (by omega) hRb
        set cR := topAtL.getD (R + 1) 0
        set R' := rightEnd.getD cR 0
        have hbmR1 : bmBit bm B (R + 1) = true := by
          have := hbits (R + 1) (by omega)
          simp only [show ¬(Lfin < R + 1 ∧ R + 1 ≤ R) by omega, ↓reduceIte] at this
          rw [this, hRb]
        have hclr := bmClearT_spec hB (by omega : R + 1 < m) (by rw [hbm]; exact hm_bd)
          (fun b hb => hbd b (by rw [hbm] at hb; exact hb)) hbmR1
        dsimp only at hclr
        set bm' := (bmClearT bm B (R + 1)).ret
        set lp' := lp.setIfInBounds cR r
        have hbits' : ∀ t < m, bmBit bm' B t =
            if Lfin < t ∧ t ≤ R' then false else bmBit bmOrig B t := by
          intro t ht
          rw [hclr.2.2.2.1 t ht]
          by_cases htR1 : t = R + 1
          · subst htR1
            split_ifs <;> first | rfl | omega
          · rw [ite_eq_right (fun h => absurd h htR1), hbits t ht]
            split_ifs <;> first | rfl | omega | exact hcR.2.2.2.2.2.2.1 t (by omega) (by omega)
        have hlcp' : ∀ t, R0 < t → t ≤ R' → d ≤ lcpRow.getD t 0 := by
          intro t ht1 ht2
          rcases lt_trichotomy t (R + 1) with htl | rfl | hgt
          · exact hlcp t ht1 (by omega)
          · omega
          · exact Nat.le_of_lt (hcR.2.2.2.2.2.2.2.2 t hgt ht2)
        have hsub := ih R' lp' bm' (by omega) (by omega) hcR.2.2.2.2.1 hcR.2.2.2.2.2.2.2.1
          (by rw [Array.size_setIfInBounds, hlp]) (by rw [hclr.1, hbm])
          (by intro b hb; exact hclr.2.2.1 b (by rw [hclr.1, hbm]; exact hb)) hbits' hlcp'
        dsimp only at hsub
        refine ⟨by omega, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1,
          hsub.2.2.2.2.2.1, hsub.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.2.2.1, ?_,
          by omega, by have := hsub.2.2.2.2.2.2.2.2.2.2.2; have := hclr.2.1; omega⟩
        intro v hv
        rw [hsub.2.2.2.2.2.2.2.2.2.1 v hv]
        set Rfin := (mergeRightAux lcpRow m B r d fuel R' lp' rightEnd topAtL bm').ret.1
        by_cases hex1 : ∃ L1 < m, bmBit bmOrig B L1 = true ∧ R' < L1 ∧ L1 ≤ Rfin ∧
            topAtL.getD L1 0 = v
        · have hex2 : ∃ L1 < m, bmBit bmOrig B L1 = true ∧ R < L1 ∧ L1 ≤ Rfin ∧
              topAtL.getD L1 0 = v := by
            obtain ⟨L1, h1, h2, h3, h4, h5⟩ := hex1
            exact ⟨L1, h1, h2, by omega, h4, h5⟩
          simp only [hex1, hex2, ↓reduceIte]
        · simp only [hex1, ↓reduceIte]
          by_cases hvc : v = cR
          · subst hvc
            have hex2 : ∃ L1 < m, bmBit bmOrig B L1 = true ∧ R < L1 ∧ L1 ≤ Rfin ∧
                topAtL.getD L1 0 = cR := ⟨R + 1, by omega, hRb, by omega, by omega, rfl⟩
            simp only [hex2, ↓reduceIte]
            exact arrGetD_set_eq_s _ _ _ _ (by rw [hlp]; exact hcR.2.1)
          · have hnex2 : ¬∃ L1 < m, bmBit bmOrig B L1 = true ∧ R < L1 ∧ L1 ≤ Rfin ∧
                topAtL.getD L1 0 = v := by
              rintro ⟨L1, h1, h2, h3, h4, h5⟩
              by_cases hL1R' : R' < L1
              · exact hex1 ⟨L1, h1, h2, hL1R', h4, h5⟩
              · by_cases hL1eq : L1 = R + 1
                · subst hL1eq; exact hvc h5.symm
                · have hfalse := hcR.2.2.2.2.2.2.1 L1 (by omega) (by omega)
                  rw [h2] at hfalse; cases hfalse
            simp only [hnex2, ↓reduceIte]
            exact arrGetD_set_ne_s _ _ _ _ _ hvc

/-! ## Induction over `processGroupsAux` and `buildLocalRTreeT_spec` -/

private theorem processGroupsAux_step (msb invA lcpRow diffs : Array ℕ) (m B r : ℕ)
    (st : LocalRTreeState) :
    let j0 := invA.getD r 0
    let d := diffs.getD r 0
    let L0 := (bmPrevSetT msb st.bm B j0).ret
    let c0 := st.topAtL.getD L0 0
    let R0 := st.rightEnd.getD c0 0
    let lp1 := st.locParent.setIfInBounds c0 r
    let resL := (mergeLeftAux lcpRow B r d m L0 lp1 st.leftEnd st.topAtR st.bm).ret
    let resR := (mergeRightAux lcpRow m B r d m R0 resL.2.1 st.rightEnd st.topAtL resL.2.2).ret
    let st' : LocalRTreeState :=
      ⟨resR.2.1, st.leftEnd.setIfInBounds r resL.1, st.rightEnd.setIfInBounds r resR.1,
        st.topAtL.setIfInBounds resL.1 r, st.topAtR.setIfInBounds resR.1 r, resR.2.2⟩
    (processGroupsAux msb invA lcpRow diffs m B (r + 1) st).ret =
      (processGroupsAux msb invA lcpRow diffs m B r st').ret ∧
    (processGroupsAux msb invA lcpRow diffs m B (r + 1) st).time =
      9 + (bmPrevSetT msb st.bm B j0).time +
        (mergeLeftAux lcpRow B r d m L0 lp1 st.leftEnd st.topAtR st.bm).time +
        (mergeRightAux lcpRow m B r d m R0 resL.2.1 st.rightEnd st.topAtL resL.2.2).time +
        (processGroupsAux msb invA lcpRow diffs m B r st').time := by
  dsimp only
  refine ⟨?_, ?_⟩
  · conv_lhs => unfold processGroupsAux
    simp only [arrGetT_ret, arrSetT_ret, show (default : ℕ) = 0 from rfl]
  · conv_lhs => unfold processGroupsAux
    simp only [arrGetT_ret, arrGetT_time, arrSetT_ret, arrSetT_time,
      show (default : ℕ) = 0 from rfl]
    omega

private theorem processGroupsAux_spec (msb invA lcpRow diffs : Array ℕ)
    (m B numBlocks : ℕ) (hB : 1 ≤ B) (hm_pos : 1 ≤ m) (hm_bd : m ≤ numBlocks * B)
    (hmsb : ∀ x < 2 ^ B, msb.getD x 0 = Nat.log 2 x)
    (hinvA_lt : ∀ r < m, invA.getD r 0 < m)
    (hdiffs_strict : ∀ a b, a < b → b < m → diffs.getD a 0 < diffs.getD b 0) :
    ∀ rem (st : LocalRTreeState),
      rem ≤ m → LocalTreeInv m B numBlocks invA lcpRow diffs rem st →
      let stFin := (processGroupsAux msb invA lcpRow diffs m B rem st).ret
      LocalTreeInv m B numBlocks invA lcpRow diffs 0 stFin ∧
      (processGroupsAux msb invA lcpRow diffs m B rem st).time ≤
        rem * (numBlocks + 16) + 9 * (bmPopCount st.bm B m - bmPopCount stFin.bm B m) ∧
      bmPopCount stFin.bm B m ≤ bmPopCount st.bm B m := by
  intro rem
  induction rem with
  | zero =>
    intro st _ hinv
    simp only [processGroupsAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hinv, by omega, le_rfl⟩
  | succ rem ih =>
    intro st hrem hinv
    set r := rem
    have hr_m : r < m := by omega
    have hj0_m : invA.getD r 0 < m := hinvA_lt r hr_m
    have hprev := bmPrevSetT_spec hB hmsb
      (fun b hb => hinv.hbm_bd b (by rw [hinv.hsz_bm] at hb; exact hb))
      (by rw [hinv.hsz_bm]; exact Nat.lt_of_lt_of_le hj0_m hm_bd) hinv.hbit0
    dsimp only at hprev
    set L0 := (bmPrevSetT msb st.bm B (invA.getD r 0)).ret
    have hL0_m : L0 < m := by omega
    have hc0 := hinv.hcomp L0 hL0_m hprev.2.1
    set c0 := st.topAtL.getD L0 0
    set R0 := st.rightEnd.getD c0 0
    have hcomp_base : ∀ L' < m, bmBit st.bm B L' = true →
        let c := st.topAtL.getD L' 0
        let R := st.rightEnd.getD c 0
        L' ≤ R ∧ R < m ∧ (∀ t, L' < t → t ≤ R → bmBit st.bm B t = false) ∧
        (R + 1 < m → bmBit st.bm B (R + 1) = true) := fun L' hL' hb' =>
      let h := hinv.hcomp L' hL' hb'
      ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
    have hj0_le_R0 : invA.getD r 0 ≤ R0 :=
      comp_of_prev_set hj0_m hprev.1 hprev.2.1 hprev.2.2.1 hcomp_base
    have hcomp_for_merge : ∀ L' < m, bmBit st.bm B L' = true →
        let c := st.topAtL.getD L' 0
        let R := st.rightEnd.getD c 0
        r < c ∧ c < 2 * m ∧ st.leftEnd.getD c 0 = L' ∧ L' ≤ R ∧ R < m ∧ st.topAtR.getD R 0 = c ∧
        (∀ t, L' < t → t ≤ R → bmBit st.bm B t = false) ∧
        (R + 1 < m → bmBit st.bm B (R + 1) = true) ∧
        (∀ t, L' < t → t ≤ R → diffs.getD r 0 < lcpRow.getD t 0) := by
      intro L' hL' hb'
      have h := hinv.hcomp L' hL' hb'
      exact ⟨by omega, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
        fun t ht1 ht2 => h.2.2.2.2.2.2.2.2.2 t ht1 ht2 r (by omega)⟩
    set lp1 := st.locParent.setIfInBounds c0 r
    have hpop_le_m : bmPopCount st.bm B m ≤ m := bmPopCount_le st.bm B m
    have hml := mergeLeftAux_run hB hm_bd hr_m lcpRow st.leftEnd st.rightEnd st.topAtL st.topAtR
      st.bm hinv.hbit0 hcomp_for_merge L0 hL0_m
      m L0 lp1 st.bm hpop_le_m le_rfl hprev.2.1 (by rw [Array.size_setIfInBounds, hinv.hsz_lp])
      hinv.hsz_bm hinv.hbm_bd
      (fun t _ => by simp only [show ¬(L0 < t ∧ t ≤ L0) by omega, ↓reduceIte])
      (fun t ht1 ht2 => by omega)
    dsimp only at hml
    set resL := (mergeLeftAux lcpRow B r (diffs.getD r 0) m L0 lp1 st.leftEnd st.topAtR st.bm).ret
    set L := resL.1
    set lp2 := resL.2.1
    set bm1 := resL.2.2
    have hbits_bm1_R0 : ∀ t < m,
        bmBit bm1 B t = if L < t ∧ t ≤ R0 then false else bmBit st.bm B t := by
      intro t ht
      rw [hml.2.2.2.2.2.2.2.1 t ht]
      split_ifs <;> first | rfl | omega | exact hc0.2.2.2.2.2.2.2.1 t (by omega) (by omega)
    have hmr := mergeRightAux_run (r := r) hB hm_bd lcpRow st.leftEnd st.rightEnd st.topAtL
      st.topAtR st.bm hinv.hbit0 hcomp_for_merge L R0 (by omega)
      m R0 lp2 bm1 (by omega) le_rfl hc0.2.2.2.2.2.1 hc0.2.2.2.2.2.2.2.2.1
      hml.2.2.2.2.1 hml.2.2.2.2.2.1 hml.2.2.2.2.2.2.1 hbits_bm1_R0 (fun t ht1 ht2 => by omega)
    dsimp only at hmr
    set resR := (mergeRightAux lcpRow m B r (diffs.getD r 0) m R0 lp2 st.rightEnd st.topAtL bm1).ret
    set R := resR.1
    set lp3 := resR.2.1
    set bm2 := resR.2.2
    have hlcp_LR : ∀ t, L < t → t ≤ R → diffs.getD r 0 ≤ lcpRow.getD t 0 := by
      intro t ht1 ht2
      by_cases h1 : t ≤ L0
      · exact hml.2.2.2.1 t ht1 h1
      · by_cases h2 : t ≤ R0
        · exact Nat.le_of_lt (hc0.2.2.2.2.2.2.2.2.2 t (by omega) h2 r (by omega))
        · exact hmr.2.2.2.2.1 t (by omega) ht2
    have hInR_iff : ∀ j < m, InRInterval invA lcpRow diffs r j ↔ L ≤ j ∧ j ≤ R := by
      intro j hj
      constructor
      · intro hIn
        constructor
        · by_contra hlt
          rcases hml.2.2.1 with hL_zero | hL_lcp
          · omega
          · have := hIn L (by omega) (by omega); omega
        · by_contra hgt
          rcases hmr.2.2.1 with hR_end | hR_lcp
          · omega
          · have := hIn (R + 1) (by omega) (by omega); omega
      · intro ⟨h1, h2⟩ t ht1 ht2
        exact hlcp_LR t (by omega) (by omega)
    have hcomp_inside_iff : ∀ L' < m, bmBit st.bm B L' = true →
        (L ≤ L' ∧ L' ≤ R ↔ L ≤ L' ∧ st.rightEnd.getD (st.topAtL.getD L' 0) 0 ≤ R) := by
      intro L' hL' hb'
      have hc' := hinv.hcomp L' hL' hb'
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        by_contra hgt
        have hfalse := hc'.2.2.2.2.2.2.2.1 (R + 1) (by omega) (by omega)
        have htrue := hmr.2.2.2.1 (by omega)
        rw [htrue] at hfalse; cases hfalse
      · intro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    have hlp3_char : ∀ v < 2 * m, lp3.getD v 0 =
        if (∃ L' < m, bmBit st.bm B L' = true ∧ L ≤ L' ∧ L' ≤ R ∧ st.topAtL.getD L' 0 = v)
        then r else st.locParent.getD v 0 := by
      intro v hv
      rw [hmr.2.2.2.2.2.2.2.2.2.1 v hv]
      by_cases hR_ex : ∃ L' < m, bmBit st.bm B L' = true ∧ R0 < L' ∧ L' ≤ R ∧
          st.topAtL.getD L' 0 = v
      · have hex2 : ∃ L' < m, bmBit st.bm B L' = true ∧ L ≤ L' ∧ L' ≤ R ∧
            st.topAtL.getD L' 0 = v := by
          obtain ⟨L', h1, h2, h3, h4, h5⟩ := hR_ex; exact ⟨L', h1, h2, by omega, h4, h5⟩
        simp only [hR_ex, hex2, ↓reduceIte]
      · simp only [hR_ex, ↓reduceIte, hml.2.2.2.2.2.2.2.2.1 v hv]
        by_cases hL_ex : ∃ L' < m, bmBit st.bm B L' = true ∧ L ≤ L' ∧ L' < L0 ∧
            st.topAtL.getD L' 0 = v
        · have hex2 : ∃ L' < m, bmBit st.bm B L' = true ∧ L ≤ L' ∧ L' ≤ R ∧
              st.topAtL.getD L' 0 = v := by
            obtain ⟨L', h1, h2, h3, h4, h5⟩ := hL_ex; exact ⟨L', h1, h2, h3, by omega, h5⟩
          simp only [hL_ex, hex2, ↓reduceIte]
        · simp only [hL_ex, ↓reduceIte]
          by_cases hvc0 : v = c0
          · subst hvc0
            have hex2 : ∃ L' < m, bmBit st.bm B L' = true ∧ L ≤ L' ∧ L' ≤ R ∧
                st.topAtL.getD L' 0 = c0 := ⟨L0, hL0_m, hprev.2.1, hml.1, by omega, rfl⟩
            simp only [hex2, ↓reduceIte]
            exact arrGetD_set_eq_s _ _ _ _ (by rw [hinv.hsz_lp]; exact hc0.2.1)
          · have hnex2 : ¬∃ L' < m, bmBit st.bm B L' = true ∧ L ≤ L' ∧ L' ≤ R ∧
                st.topAtL.getD L' 0 = v := by
              rintro ⟨L', h1, h2, h3, h4, h5⟩
              by_cases hlt : L' < L0
              · exact hL_ex ⟨L', h1, h2, h3, hlt, h5⟩
              · by_cases heq : L' = L0
                · subst heq; exact hvc0 h5.symm
                · by_cases hgt : R0 < L'
                  · exact hR_ex ⟨L', h1, h2, hgt, h4, h5⟩
                  · have hfalse := hc0.2.2.2.2.2.2.2.1 L' (by omega) (by omega)
                    rw [h2] at hfalse; cases hfalse
            simp only [hnex2, ↓reduceIte]
            exact arrGetD_set_ne_s _ _ _ _ _ hvc0
    set st' : LocalRTreeState := ⟨lp3, st.leftEnd.setIfInBounds r L, st.rightEnd.setIfInBounds r R,
      st.topAtL.setIfInBounds L r, st.topAtR.setIfInBounds R r, bm2⟩
    have htopo' : IsTopoForest lp3 := fun v hv => by
      rw [hmr.2.2.2.2.2.1] at hv
      rw [hlp3_char v hv]
      split_ifs with hex
      · obtain ⟨L', h1, h2, _, _, h5⟩ := hex
        have := (hinv.hcomp L' h1 h2).1
        rw [h5] at this; omega
      · exact hinv.htopo.le (by rw [hinv.hsz_lp]; exact hv)
    have hbit0' : bmBit bm2 B 0 = true := by
      have := hmr.2.2.2.2.2.2.2.2.1 0 (by omega)
      simp only [Nat.not_lt_zero, false_and, ↓reduceIte] at this
      rw [this, hinv.hbit0]
    have hlp_r_fix : lp3.getD r 0 = r := by
      rw [hlp3_char r (by omega)]
      have hnex : ¬∃ L1 < m, bmBit st.bm B L1 = true ∧ L ≤ L1 ∧ L1 ≤ R ∧
          st.topAtL.getD L1 0 = r := by
        rintro ⟨L1, h1, h2, _, _, h5⟩; have := (hinv.hcomp L1 h1 h2).1; omega
      simp only [hnex, ↓reduceIte]
      exact hinv.hunproc r (by omega)
    have hpar_lt' : ∀ v < 2 * m, lp3.getD v 0 = v ∨ lp3.getD v 0 < m := by
      intro v hv
      rw [hlp3_char v hv]
      split_ifs
      · exact Or.inr hr_m
      · exact hinv.hpar_lt v hv
    have hinv' : LocalTreeInv m B numBlocks invA lcpRow diffs r st' := by
      refine ⟨hmr.2.2.2.2.2.1, by rw [Array.size_setIfInBounds, hinv.hsz_le],
        by rw [Array.size_setIfInBounds, hinv.hsz_re], by rw [Array.size_setIfInBounds,
          hinv.hsz_tl],
        by rw [Array.size_setIfInBounds, hinv.hsz_tr], hmr.2.2.2.2.2.2.1, hmr.2.2.2.2.2.2.2.1,
        hbit0', htopo', hpar_lt', ?_, ?_, ?_, ?_⟩
      · intro u hu
        rw [hlp3_char u (by omega)]
        have hnex : ¬∃ L' < m, bmBit st.bm B L' = true ∧ L ≤ L' ∧ L' ≤ R ∧
            st.topAtL.getD L' 0 = u := by
          rintro ⟨L', h1, h2, _, _, h5⟩; have := (hinv.hcomp L' h1 h2).1; omega
        simp only [hnex, ↓reduceIte]
        exact hinv.hunproc u (by omega)
      · intro L' hL' hb'
        dsimp only [st']
        by_cases hL'L : L' = L
        · subst hL'L
          rw [arrGetD_set_eq_s _ _ _ _ (by rw [hinv.hsz_tl]; omega),
            arrGetD_set_eq_s _ _ _ _ (by rw [hinv.hsz_le]; omega),
            arrGetD_set_eq_s _ _ _ _ (by rw [hinv.hsz_re]; omega),
            arrGetD_set_eq_s _ _ _ _ (by rw [hinv.hsz_tr]; exact hmr.2.1)]
          refine ⟨le_rfl, by omega, hlp_r_fix, rfl, by omega, hmr.2.1, rfl, ?_, ?_, ?_⟩
          · intro t ht1 ht2
            have := hmr.2.2.2.2.2.2.2.2.1 t (by omega)
            have hcond : L < t ∧ t ≤ R := ⟨ht1, ht2⟩
            simp only [hcond] at this
            exact this
          · intro hR1
            have := hmr.2.2.2.2.2.2.2.2.1 (R + 1) hR1
            have hcond : ¬(L < R + 1 ∧ R + 1 ≤ R) := by omega
            simp only [hcond, ↓reduceIte] at this
            rw [this]; exact hmr.2.2.2.1 hR1
          · intro t ht1 ht2 x hx
            exact lt_of_lt_of_le (hdiffs_strict x r hx hr_m) (hlcp_LR t ht1 ht2)
        · have hbO : bmBit st.bm B L' = true ∧ ¬(L < L' ∧ L' ≤ R) := by
            rw [hmr.2.2.2.2.2.2.2.2.1 L' hL'] at hb'
            by_cases hc : L < L' ∧ L' ≤ R
            · simp only [hc] at hb'; exact absurd hb' Bool.false_ne_true
            · simp only [hc, ↓reduceIte] at hb'; exact ⟨hb', hc⟩
          have hc' := hinv.hcomp L' hL' hbO.1
          set c' := st.topAtL.getD L' 0
          set R' := st.rightEnd.getD c' 0
          have hc'_ne : c' ≠ r := by omega
          have hR'_ne : R' ≠ R := by
            intro heq
            by_cases hL'lt : L' < L
            · have hfalse := hc'.2.2.2.2.2.2.2.1 L (by omega) (by omega)
              rw [hml.2.1] at hfalse; cases hfalse
            · exact hbO.2 ⟨by omega, by omega⟩
          rw [arrGetD_set_ne_s _ _ _ _ _ hL'L, arrGetD_set_ne_s _ _ _ _ _ hc'_ne,
            arrGetD_set_ne_s _ _ _ _ _ hc'_ne, arrGetD_set_ne_s _ _ _ _ _ hR'_ne]
          have hlp_c' : lp3.getD c' 0 = c' := by
            rw [hlp3_char c' hc'.2.1]
            have hnex : ¬∃ L1 < m, bmBit st.bm B L1 = true ∧ L ≤ L1 ∧ L1 ≤ R ∧
                st.topAtL.getD L1 0 = c' := by
              rintro ⟨L1, h1, h2, h3, h4, h5⟩
              have h1' := hinv.hcomp L1 h1 h2
              have hL1eq : L1 = L' := by
                have := h1'.2.2.2.1; rw [h5] at this; rw [← this, hc'.2.2.2.1]
              subst hL1eq; exact hbO.2 ⟨by omega, h4⟩
            simp only [hnex, ↓reduceIte]
            exact hc'.2.2.1
          have hdisj : R' < L ∨ R < L' := by
            by_cases hlt : L' < L
            · left; by_contra hge
              have hfalse := hc'.2.2.2.2.2.2.2.1 L (by omega) (by omega)
              rw [hml.2.1] at hfalse; cases hfalse
            · right; omega
          refine ⟨by omega, hc'.2.1, hlp_c', hc'.2.2.2.1, hc'.2.2.2.2.1, hc'.2.2.2.2.2.1,
            hc'.2.2.2.2.2.2.1, ?_, ?_,
            fun t ht1 ht2 x hx => hc'.2.2.2.2.2.2.2.2.2 t ht1 ht2 x (by omega)⟩
          · intro t ht1 ht2
            rw [hmr.2.2.2.2.2.2.2.2.1 t (by omega)]
            split_ifs
            · rfl
            · exact hc'.2.2.2.2.2.2.2.1 t ht1 ht2
          · intro hR'1
            have := hmr.2.2.2.2.2.2.2.2.1 (R' + 1) hR'1
            simp only [show ¬(L < R' + 1 ∧ R' + 1 ≤ R) by omega, ↓reduceIte] at this
            rw [this]; exact hc'.2.2.2.2.2.2.2.2.1 hR'1
      · intro j hj L' hL' hb' hL'j hjR'
        dsimp only [st'] at hL'j hjR' ⊢
        obtain ⟨Lo, hLom, hLob, hLoj, hjRo⟩ := comp_unique_start hinv.hbit0 hcomp_base j hj
        have hco := hinv.hcomp Lo hLom hLob
        set co := st.topAtL.getD Lo 0
        have hroot_o : kthAnc st.locParent (2 * m) (m + j) = co :=
          hinv.hroot j hj Lo hLom hLob hLoj hjRo
        obtain ⟨d0, hd0_le, hd0_eq, hd0_lt⟩ := kthAnc_first_hit (v := m + j) (r := co) hinv.htopo
          (by rw [hinv.hsz_lp]; omega) (by rw [hinv.hsz_lp]; exact hroot_o)
        have hcongr : ∀ s ≤ d0, kthAnc lp3 s (m + j) = kthAnc st.locParent s (m + j) := by
          intro s hs
          apply kthAnc_congr_upto s
          intro t ht
          have hlt_t := (hd0_lt t (by omega)).2
          have hv_lt : kthAnc st.locParent t (m + j) < 2 * m := by
            have := kthAnc_lt (v := m + j) hinv.htopo t (by rw [hinv.hsz_lp]; omega)
            rwa [hinv.hsz_lp] at this
          rw [hlp3_char _ hv_lt]
          have hnex : ¬∃ L1 < m, bmBit st.bm B L1 = true ∧ L ≤ L1 ∧ L1 ≤ R ∧
              st.topAtL.getD L1 0 = kthAnc st.locParent t (m + j) := by
            rintro ⟨L1, h1, h2, _, _, h5⟩
            have hfix := (hinv.hcomp L1 h1 h2).2.2.1; rw [h5] at hfix; omega
          simp only [hnex, ↓reduceIte]
        by_cases hL'L : L' = L
        · subst hL'L
          rw [arrGetD_set_eq_s _ _ _ _ (by rw [hinv.hsz_tl]; omega)]
          rw [arrGetD_set_eq_s _ _ _ _ (by rw [hinv.hsz_tl]; omega),
            arrGetD_set_eq_s _ _ _ _ (by rw [hinv.hsz_re]; omega)] at hjR'
          have hLo_in : L ≤ Lo ∧ Lo ≤ R := by
            constructor
            · by_contra hlt
              have hfalse := hco.2.2.2.2.2.2.2.1 L (by omega) (by omega)
              rw [hml.2.1] at hfalse; cases hfalse
            · omega
          have hco_to_r : lp3.getD co 0 = r := by
            rw [hlp3_char co hco.2.1]
            have hex : ∃ L1 < m, bmBit st.bm B L1 = true ∧ L ≤ L1 ∧ L1 ≤ R ∧
                st.topAtL.getD L1 0 = co := ⟨Lo, hLom, hLob, hLo_in.1, hLo_in.2, rfl⟩
            simp only [hex, ↓reduceIte]
          have hd0_lt2m : d0 < 2 * m := by
            have h0 : kthAnc st.locParent d0 (m + j) + d0 ≤ m + j := by
              cases d0 with
              | zero => rw [kthAnc_zero]; omega
              | succ d0' =>
                have hprev_lt := (hd0_lt d0' (Nat.lt_succ_self d0')).2
                have hstep := kthAnc_eq_fixed_of_topo hinv.htopo d0' (m + j)
                  (by rw [hinv.hsz_lp]; omega)
                rcases hstep with hfix | hle
                · omega
                · rw [kthAnc_succ_right]; omega
            omega
          have hd1_eq : kthAnc lp3 (d0 + 1) (m + j) = r := by
            rw [kthAnc_succ_right, hcongr d0 le_rfl, hd0_eq, hco_to_r]
          rw [kthAnc_ge_fixed_eq (d := d0 + 1) (by rw [hd1_eq]; exact hlp_r_fix) (by omega),
            hd1_eq]
        · have hbO : bmBit st.bm B L' = true ∧ ¬(L < L' ∧ L' ≤ R) := by
            rw [hmr.2.2.2.2.2.2.2.2.1 L' hL'] at hb'
            by_cases hc : L < L' ∧ L' ≤ R
            · simp only [hc] at hb'; exact absurd hb' Bool.false_ne_true
            · simp only [hc, ↓reduceIte] at hb'; exact ⟨hb', hc⟩
          have hc' := hinv.hcomp L' hL' hbO.1
          rw [arrGetD_set_ne_s _ _ _ _ _ hL'L] at hjR' ⊢
          rw [arrGetD_set_ne_s _ _ _ _ _ (by omega : st.topAtL.getD L' 0 ≠ r)] at hjR'
          have hL'eq : L' = Lo := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have hfalse := hc'.2.2.2.2.2.2.2.1 Lo (by omega) (by omega)
              rw [hLob] at hfalse; cases hfalse
            · have hfalse := hco.2.2.2.2.2.2.2.1 L' (by omega) (by omega)
              rw [hbO.1] at hfalse; cases hfalse
          subst hL'eq
          have hco_fix : lp3.getD co 0 = co := by
            rw [hlp3_char co hco.2.1]
            have hnex : ¬∃ L1 < m, bmBit st.bm B L1 = true ∧ L ≤ L1 ∧ L1 ≤ R ∧
                st.topAtL.getD L1 0 = co := by
              rintro ⟨L1, h1, h2, h3, h4, h5⟩
              have h1' := hinv.hcomp L1 h1 h2
              have hL1eq : L1 = L' := by
                have := h1'.2.2.2.1; rw [h5] at this; rw [← this, hco.2.2.2.1]
              subst hL1eq; exact hbO.2 ⟨by omega, h4⟩
            simp only [hnex, ↓reduceIte]
            exact hco.2.2.1
          rw [kthAnc_ge_fixed_eq (d := d0) (by rw [hcongr d0 le_rfl, hd0_eq]; exact hco_fix)
            (by rw [hinv.hsz_lp] at hd0_le; exact hd0_le), hcongr d0 le_rfl, hd0_eq]
      · intro j hj x hx_ge hx_m
        obtain ⟨Lo, hLom, hLob, hLoj, hjRo⟩ := comp_unique_start hinv.hbit0 hcomp_base j hj
        have hco := hinv.hcomp Lo hLom hLob
        set co := st.topAtL.getD Lo 0
        have hroot_o : kthAnc st.locParent (2 * m) (m + j) = co :=
          hinv.hroot j hj Lo hLom hLob hLoj hjRo
        obtain ⟨d0, hd0_le, hd0_eq, hd0_lt⟩ := kthAnc_first_hit (v := m + j) (r := co) hinv.htopo
          (by rw [hinv.hsz_lp]; omega) (by rw [hinv.hsz_lp]; exact hroot_o)
        have hcongr : ∀ s ≤ d0, kthAnc lp3 s (m + j) = kthAnc st.locParent s (m + j) := by
          intro s hs
          apply kthAnc_congr_upto s
          intro t ht
          have hlt_t := (hd0_lt t (by omega)).2
          have hv_lt : kthAnc st.locParent t (m + j) < 2 * m := by
            have := kthAnc_lt (v := m + j) hinv.htopo t (by rw [hinv.hsz_lp]; omega)
            rwa [hinv.hsz_lp] at this
          rw [hlp3_char _ hv_lt]
          have hnex : ¬∃ L1 < m, bmBit st.bm B L1 = true ∧ L ≤ L1 ∧ L1 ≤ R ∧
              st.topAtL.getD L1 0 = kthAnc st.locParent t (m + j) := by
            rintro ⟨L1, h1, h2, _, _, h5⟩
            have hfix := (hinv.hcomp L1 h1 h2).2.2.1; rw [h5] at hfix; omega
          simp only [hnex, ↓reduceIte]
        have hj_in_iff : L ≤ j ∧ j ≤ R ↔ L ≤ Lo ∧ Lo ≤ R := by
          constructor
          · intro ⟨h1, h2⟩
            refine ⟨?_, by omega⟩
            by_contra hlt
            have hfalse := hco.2.2.2.2.2.2.2.1 L (by omega) (by omega)
            rw [hml.2.1] at hfalse; cases hfalse
          · intro ⟨h1, h2⟩
            have h3 := (hcomp_inside_iff Lo hLom hLob).mp ⟨h1, h2⟩
            dsimp only [co] at hjRo; omega
        by_cases hxr : x = r
        · subst hxr
          rw [hInR_iff j hj, hj_in_iff]
          constructor
          · intro hLo_in
            refine ⟨d0 + 1, by omega, ?_⟩
            rw [kthAnc_succ_right, hcongr d0 le_rfl, hd0_eq, hlp3_char co hco.2.1]
            have hex : ∃ L1 < m, bmBit st.bm B L1 = true ∧ L ≤ L1 ∧ L1 ≤ R ∧
                st.topAtL.getD L1 0 = co := ⟨Lo, hLom, hLob, hLo_in.1, hLo_in.2, rfl⟩
            simp only [hex, ↓reduceIte]; rfl
          · rintro ⟨s, hs1, hseq⟩
            by_contra hnot
            have hco_fix : lp3.getD co 0 = co := by
              rw [hlp3_char co hco.2.1]
              have hnex : ¬∃ L1 < m, bmBit st.bm B L1 = true ∧ L ≤ L1 ∧ L1 ≤ R ∧
                  st.topAtL.getD L1 0 = co := by
                rintro ⟨L1, h1, h2, h3, h4, h5⟩
                have h1' := hinv.hcomp L1 h1 h2
                have hL1eq : L1 = Lo := by
                  have := h1'.2.2.2.1; rw [h5] at this; rw [← this, hco.2.2.2.1]
                subst hL1eq; exact hnot ⟨h3, h4⟩
              simp only [hnex, ↓reduceIte]
              exact hco.2.2.1
            have hs_ge : r < kthAnc lp3 s (m + j) := by
              by_cases hsd : s ≤ d0
              · rw [hcongr s hsd]
                have hge_co : co ≤ kthAnc st.locParent s (m + j) := by
                  rw [← hd0_eq]
                  have hspl : d0 = s + (d0 - s) := by omega
                  rw [hspl, kthAnc_add]
                  exact kthAnc_le hinv.htopo (d0 - s)
                    (kthAnc_lt hinv.htopo s (by rw [hinv.hsz_lp]; omega))
                omega
              · rw [kthAnc_ge_fixed_eq (d := d0) (by rw [hcongr d0 le_rfl, hd0_eq]; exact hco_fix)
                  (by omega), hcongr d0 le_rfl, hd0_eq]
                omega
            change kthAnc lp3 s (m + j) = r at hseq
            omega
        · have hx_gt : rem + 1 ≤ x := by omega
          rw [hinv.hanc j hj x hx_gt hx_m]
          constructor
          · rintro ⟨s, hs1, hseq⟩
            by_cases hsd : s ≤ d0
            · exact ⟨s, hs1, by rw [hcongr s hsd, hseq]⟩
            · have hco_eq_x : co = x := by
                rw [← hseq, kthAnc_ge_fixed_eq (d := d0) (by rw [hd0_eq]; exact hco.2.2.1)
                  (by omega), hd0_eq]
              have hd0_pos : 1 ≤ d0 := by
                by_contra h0
                have hd0z : d0 = 0 := by omega
                rw [hd0z, kthAnc_zero] at hd0_eq; omega
              exact ⟨d0, hd0_pos, by rw [hcongr d0 le_rfl, hd0_eq, hco_eq_x]⟩
          · rintro ⟨s, hs1, hseq⟩
            by_cases hsd : s ≤ d0
            · exact ⟨s, hs1, by rw [← hcongr s hsd, hseq]⟩
            · by_cases hLo_in : L ≤ Lo ∧ Lo ≤ R
              · have hd1_eq : kthAnc lp3 (d0 + 1) (m + j) = r := by
                  rw [kthAnc_succ_right, hcongr d0 le_rfl, hd0_eq, hlp3_char co hco.2.1]
                  have hex : ∃ L1 < m, bmBit st.bm B L1 = true ∧ L ≤ L1 ∧ L1 ≤ R ∧
                      st.topAtL.getD L1 0 = co := ⟨Lo, hLom, hLob, hLo_in.1, hLo_in.2, rfl⟩
                  simp only [hex, ↓reduceIte]
                have hfix := kthAnc_ge_fixed_eq (v := m + j) (d := d0 + 1) (s := s)
                  (by rw [hd1_eq]; exact hlp_r_fix) (by omega)
                change kthAnc lp3 s (m + j) = x at hseq
                rw [hseq, hd1_eq] at hfix; omega
              · have hco_fix : lp3.getD co 0 = co := by
                  rw [hlp3_char co hco.2.1]
                  have hnex : ¬∃ L1 < m, bmBit st.bm B L1 = true ∧ L ≤ L1 ∧ L1 ≤ R ∧
                      st.topAtL.getD L1 0 = co := by
                    rintro ⟨L1, h1, h2, h3, h4, h5⟩
                    have h1' := hinv.hcomp L1 h1 h2
                    have hL1eq : L1 = Lo := by
                      have := h1'.2.2.2.1; rw [h5] at this; rw [← this, hco.2.2.2.1]
                    subst hL1eq; exact hLo_in ⟨h3, h4⟩
                  simp only [hnex, ↓reduceIte]
                  exact hco.2.2.1
                have := kthAnc_ge_fixed_eq (v := m + j) (d := d0) (s := s)
                  (by rw [hcongr d0 le_rfl, hd0_eq]; exact hco_fix) (by omega)
                rw [hseq, hcongr d0 le_rfl, hd0_eq] at this
                have hd0_pos : 1 ≤ d0 := by
                  by_contra h0
                  have hd0z : d0 = 0 := by omega
                  rw [hd0z, kthAnc_zero] at hd0_eq; omega
                exact ⟨d0, hd0_pos, by rw [hd0_eq, ← this]⟩
    obtain ⟨hstep_ret, hstep_time⟩ := processGroupsAux_step msb invA lcpRow diffs m B r st
    have hr_eq : (processGroupsAux msb invA lcpRow diffs m B (r + 1) st).ret =
        (processGroupsAux msb invA lcpRow diffs m B r st').ret := hstep_ret
    have ht_eq : (processGroupsAux msb invA lcpRow diffs m B (r + 1) st).time =
        9 + (bmPrevSetT msb st.bm B (invA.getD r 0)).time +
          (mergeLeftAux lcpRow B r (diffs.getD r 0) m L0 lp1 st.leftEnd st.topAtR st.bm).time +
          (mergeRightAux lcpRow m B r (diffs.getD r 0) m R0 lp2 st.rightEnd st.topAtL bm1).time +
          (processGroupsAux msb invA lcpRow diffs m B r st').time := hstep_time
    have hsub := ih st' (by omega) hinv'
    dsimp only at hsub
    have hp1 := hml.2.2.2.2.2.2.2.2.2.1
    have hp2 := hmr.2.2.2.2.2.2.2.2.2.2.1
    have hp3 := hsub.2.2
    have hbm_st' : st'.bm = bm2 := rfl
    rw [hbm_st'] at hp3
    rw [hr_eq, ht_eq]
    refine ⟨hsub.1, ?_, Nat.le_trans hp3 (Nat.le_trans hp2 hp1)⟩
    have ht1 := hprev.2.2.2; rw [hinv.hsz_bm] at ht1
    have ht2 := hml.2.2.2.2.2.2.2.2.2.2
    have ht3 := hmr.2.2.2.2.2.2.2.2.2.2.2
    have ht4 := hsub.2.1
    rw [hbm_st'] at ht4
    have hmul : (r + 1) * (numBlocks + 16) = r * (numBlocks + 16) + numBlocks + 16 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega

private theorem initLocalRTreeStateT_spec (m B numBlocks : ℕ) (invA lcpRow diffs : Array ℕ)
    (hB : 1 ≤ B) (hm_pos : 1 ≤ m) (hnb : numBlocks = (m + B - 1) / B) :
    let st0 := (initLocalRTreeStateT m B).ret
    LocalTreeInv m B numBlocks invA lcpRow diffs m st0 ∧
    bmPopCount st0.bm B m = m ∧
    (initLocalRTreeStateT m B).time = 8 * m + numBlocks := by
  have hlp0 := initIdArrAux_spec (2 * m) 0 #[] rfl (fun _ ht => by omega)
  have hle0 := initLeafEndAux_spec m (2 * m) 0 #[] rfl (fun _ ht => by omega)
  have hre0 := initLeafEndAux_spec m (2 * m) 0 #[] rfl (fun _ ht => by omega)
  have htl0 := initTopAux_spec m m 0 #[] rfl (fun _ ht => by omega)
  have htr0 := initTopAux_spec m m 0 #[] rfl (fun _ ht => by omega)
  dsimp only at hlp0 hle0 hre0 htl0 htr0
  simp only [Nat.zero_add] at hlp0 hle0 hre0 htl0 htr0
  have hbm0 := bmInitT_spec m B hB; dsimp only at hbm0
  unfold initLocalRTreeStateT
  dsimp only
  refine ⟨?_, hbm0.2.2.2.2, by omega⟩
  refine ⟨hlp0.1, hle0.1, hre0.1, htl0.1, htr0.1, by rw [hbm0.1, hnb],
    fun b hb => hbm0.2.2.1 b (by rw [hbm0.1, ← hnb]; exact hb), hbm0.2.2.2.1 0 (by omega),
    fun v hv => by rw [hlp0.1] at hv; rw [hlp0.2.2 v hv],
    fun v hv => Or.inl (hlp0.2.2 v hv),
    fun u hu => hlp0.2.2 u (by omega), ?_, ?_, fun _ _ _ h1 h2 => by omega⟩
  · intro L hLm _
    dsimp only
    rw [htl0.2.2 L hLm, hre0.2.2 (m + L) (by omega),
      hlp0.2.2 (m + L) (by omega), show m + L - m = L by omega, htr0.2.2 L hLm]
    refine ⟨by omega, by omega, rfl, rfl, le_rfl, hLm, rfl,
      fun _ h1 h2 => by omega, fun hL1 => hbm0.2.2.2.1 (L + 1) hL1,
      fun _ h1 h2 => by omega⟩
  · intro j hj L hLm _ hLj hjR
    dsimp only at hjR ⊢
    rw [htl0.2.2 L hLm, hre0.2.2 (m + L) (by omega), show m + L - m = L by omega] at hjR
    rw [htl0.2.2 L hLm]
    have heq : j = L := by omega
    subst heq
    exact kthAnc_of_root (hlp0.2.2 (m + j) (by omega)) (2 * m)

private theorem local_tree_time_arith (m nb t0 t1 t2 t3 t4 pFin : ℕ)
    (hm : 1 ≤ m) (hnb : nb ≤ m) (h0 : t0 = m + 1) (h1 : t1 = 2 * m) (h2 : t2 = 2 * m)
    (h3 : t3 = 8 * m + nb) (h4 : t4 ≤ m * (nb + 16) + 9 * (m - pFin)) :
    t0 + t1 + t2 + t3 + t4 ≤ m * (nb + 40) := by
  have hmul : m * (nb + 40) = m * (nb + 16) + 24 * m := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  omega

/-- **Main Local $\mathcal{R}_i$-Tree Specification**: for a single text position with `m ≥ 1`
groups (`d_0 = 0 < d_1 < ... < d_{m-1}`) and block count `numBlocks = (m + B - 1) / B`,
`buildLocalRTreeT` runs in `≤ m * (numBlocks + 40)` time and produces `(locParent, diffs)` where
`locParent` is a topological tree on `2 * m` nodes rooted at `0` whose strict ancestors of each leaf
`m + j` are precisely `{x < m | ∀ t ∈ (min (idxOf x) j, max (idxOf x) j], d_x ≤ lcpRow[t]}`. -/
theorem buildLocalRTreeT_spec {msb : Array ℕ} {B : ℕ} (hB : 1 ≤ B)
    (hmsb : ∀ x < 2 ^ B, msb.getD x 0 = Nat.log 2 x)
    {gsRow : Array PalGroup} {saRow lcpRow : Array ℕ}
    (hm_pos : 1 ≤ gsRow.size) (hsa_sz : saRow.size = gsRow.size)
    (hperm : saRow.toList.Perm (List.range gsRow.size))
    (hd0 : (gsRow.getD 0 ⟨0, 0, 0⟩).diff = 0)
    (hstrict : ∀ a b, a < b → b < gsRow.size →
      (gsRow.getD a ⟨0, 0, 0⟩).diff < (gsRow.getD b ⟨0, 0, 0⟩).diff) :
    let m := gsRow.size
    let numBlocks := (m + B - 1) / B
    let res := (buildLocalRTreeT msb B gsRow saRow lcpRow).ret
    res.1.size = 2 * m ∧
    res.2.size = m ∧
    IsTopoForest res.1 ∧
    res.1.getD 0 0 = 0 ∧
    (∀ v < 2 * m, res.1.getD v 0 = v ∨ res.1.getD v 0 < m) ∧
    (∀ r < m, res.2.getD r 0 = (gsRow.getD r ⟨0, 0, 0⟩).diff) ∧
    (∀ j < m, kthAnc res.1 (2 * m) (m + j) = 0) ∧
    (∀ j < m, ∀ x < m,
      ((∀ t, min (saRow.toList.idxOf x) j < t → t ≤ max (saRow.toList.idxOf x) j →
          res.2.getD x 0 ≤ lcpRow.getD t 0) ↔
        ∃ s, 1 ≤ s ∧ kthAnc res.1 s (m + j) = x)) ∧
    (buildLocalRTreeT msb B gsRow saRow lcpRow).time ≤ m * (numBlocks + 40) := by
  dsimp only
  set m := gsRow.size
  set numBlocks := (m + B - 1) / B
  have hm_bd : m ≤ numBlocks * B := by
    have h1 := Nat.div_add_mod (m + B - 1) B
    have h2 := Nat.mod_lt (m + B - 1) hB
    rw [Nat.mul_comm B] at h1
    dsimp only [numBlocks]; omega
  have hnb_le : numBlocks ≤ m := by
    have h1 : m + B - 1 ≤ m * B + (B - 1) := by
      have : m ≤ m * B := Nat.le_mul_of_pos_right m hB
      omega
    have h2 := Nat.div_le_div_right (c := B) h1
    rw [Nat.mul_comm m B, Nat.mul_add_div (by omega : 0 < B),
      Nat.div_eq_of_lt (by omega : B - 1 < B)] at h2
    dsimp only [numBlocks]; omega
  have hinvA := initInvAAux_spec saRow m hsa_sz hperm m 0 (Array.replicate m 0) (by omega)
    (Array.size_replicate) (fun _ ht => by omega)
  dsimp only at hinvA
  set invA := (initInvAAux saRow 0 m (Array.replicate m 0)).ret
  have hinvA_idx : ∀ x < m, invA.getD x 0 = saRow.toList.idxOf x ∧ invA.getD x 0 < m := by
    intro x hx
    have hmem : x ∈ saRow.toList := hperm.mem_iff.mpr (List.mem_range.mpr hx)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have hjm : j < m := by rw [Array.length_toList, hsa_sz] at hj; exact hj
    have hnd : saRow.toList.Nodup := hperm.nodup_iff.mpr List.nodup_range
    have hge : saRow.getD j 0 = saRow.toList[j]'hj := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        Array.getElem_toList]
    have heq := hinvA.2.2 j hjm
    rw [hge] at heq
    rw [heq, List.Nodup.idxOf_getElem hnd j hj]
    exact ⟨rfl, hjm⟩
  have hdiffs := initDiffsAux_spec gsRow m 0 #[] (by omega) rfl (fun _ ht => by omega)
  dsimp only at hdiffs
  set diffs := (initDiffsAux gsRow 0 m #[]).ret
  have hst0 := initLocalRTreeStateT_spec m B numBlocks invA lcpRow diffs hB hm_pos rfl
  dsimp only at hst0
  set st0 := (initLocalRTreeStateT m B).ret
  have hproc := processGroupsAux_spec msb invA lcpRow diffs m B numBlocks hB hm_pos hm_bd hmsb
    (fun r hr => (hinvA_idx r hr).2)
    (fun a b hab hb => by rw [hdiffs.2.2 a (by omega), hdiffs.2.2 b hb]; exact hstrict a b hab hb)
    m st0 le_rfl hst0.1
  dsimp only at hproc
  set stFin := (processGroupsAux msb invA lcpRow diffs m B m st0).ret
  have hroot0 : ∀ j < m, kthAnc stFin.locParent (2 * m) (m + j) = 0 := by
    intro j hj
    have hIn0 : InRInterval invA lcpRow diffs 0 j := by
      intro t _ _
      rw [hdiffs.2.2 0 (by omega), hd0]; exact Nat.zero_le _
    obtain ⟨s0, _, hs0⟩ := (hproc.1.hanc j hj 0 (Nat.zero_le _) (by omega)).mp hIn0
    have h0_fix : stFin.locParent.getD 0 0 = 0 := by
      have := hproc.1.htopo.le (by rw [hproc.1.hsz_lp]; omega : 0 < stFin.locParent.size)
      omega
    by_cases hs_le : s0 ≤ 2 * m
    · rw [kthAnc_ge_fixed_eq (v := m + j) (d := s0) (s := 2 * m) (by rw [hs0]; exact h0_fix) hs_le,
        hs0]
    · have hfix2m := kthAnc_eq_of_ge_size (v := m + j) (s := 2 * m) hproc.1.htopo
        (by rw [hproc.1.hsz_lp]; omega) (by rw [hproc.1.hsz_lp])
      have := kthAnc_ge_fixed_eq (v := m + j) (d := 2 * m) (s := s0) hfix2m (by omega)
      rw [hs0] at this; exact this.symm
  have hret_eq : (buildLocalRTreeT msb B gsRow saRow lcpRow).ret = (stFin.locParent, diffs) := by
    unfold buildLocalRTreeT
    simp only [arrMkT_ret]; rfl
  have htime_eq : (buildLocalRTreeT msb B gsRow saRow lcpRow).time =
      (m + 1) + (initInvAAux saRow 0 m (Array.replicate m 0)).time +
      (initDiffsAux gsRow 0 m #[]).time + (initLocalRTreeStateT m B).time +
      (processGroupsAux msb invA lcpRow diffs m B m st0).time := by
    unfold buildLocalRTreeT
    simp only [arrMkT_ret, arrMkT_time]; rfl
  rw [hret_eq, htime_eq]
  have hlp0_fix : stFin.locParent.getD 0 0 = 0 := by
    have := hproc.1.htopo.le (by rw [hproc.1.hsz_lp]; omega : 0 < stFin.locParent.size)
    omega
  refine ⟨hproc.1.hsz_lp, hdiffs.1, hproc.1.htopo, hlp0_fix, hproc.1.hpar_lt,
    hdiffs.2.2, hroot0, ?_, ?_⟩
  · intro j hj x hx
    have h := hproc.1.hanc j hj x (Nat.zero_le _) hx
    unfold InRInterval at h
    rw [(hinvA_idx x hx).1] at h
    exact h
  · have ht_proc := hproc.2.1
    rw [hst0.2.1] at ht_proc
    exact local_tree_time_arith m numBlocks _ _ _ _ _ (bmPopCount stFin.bm B m)
      hm_pos hnb_le rfl hinvA.2.1 hdiffs.2.1 hst0.2.2 ht_proc

end

end Papers.arxiv_1901_10722

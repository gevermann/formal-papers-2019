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
public import Papers.arxiv_1901_10722.LinearRMQ
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
import Papers.arxiv_1901_10722.RadixSort
import Papers.arxiv_1901_10722.DC3
import CslibFrontier.Foundations.Data.List.CommonPrefix
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

/-!
# Linear-Time LCE Index (Polynomial-Alphabet Compression + DC3 + Kasai + Linear RMQ)

Constructs an $O(n)$-space, $O(1)$-query longest common extension (LCE) index for any integer
string `T` over a polynomially bounded alphabet `[0, (|T| + 1)^d)` in $O(d \cdot n)$ preprocessing
time, supporting `rightLCET`, `leftLCET`, and `outLCET`, and also exposing the exact suffix array
`saRev` of `T.reverse` for Lemma 6.

## Main definitions

- `LCEIndex`: combined suffix-array / LCP / linear-RMQ index on `T' ++ #[n + 1] ++ T'.reverse`.
- `buildLCEIndex`: $O(d \cdot n)$-time index construction.
- `rightLCET`, `leftLCET`, `outLCET`: $O(1)$-time LCE queries.

## Main results

- `buildLCEIndex_and_query_spec`: exact $O(d \cdot n)$ preprocessing time, $O(n)$ word space,
  `IsSuffixArray T.toList.reverse idx.saRev.toList`, and exact $O(1)$-time `rightLCE`, `leftLCE`,
  and `outLCE` queries.
-/

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray

public section

private theorem lceArrGetD_set_eq (a : Array ℕ) (i v : ℕ) (hi : i < a.size) :
    (a.setIfInBounds i v).getD i 0 = v := by
  simp [Array.getD, Array.size_setIfInBounds, hi, Array.getElem_setIfInBounds_self]

private theorem lceArrGetD_set_ne (a : Array ℕ) (i j v : ℕ) (hne : j ≠ i) :
    (a.setIfInBounds i v).getD j 0 = a.getD j 0 := by
  by_cases hj : j < a.size
  · simp [Array.getD, Array.size_setIfInBounds, hj,
      Array.getElem_setIfInBounds_ne (h := Ne.symm hne)]
  · simp [Array.getD, Array.size_setIfInBounds, hj]

/-! ## Inverse suffix array (rank array) and Kasai LCP in `TimeM` -/

private def buildRankAux (sa : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, rk => pure rk
  | r, fuel + 1, rk => do
    let i ← arrGetT sa r
    let rk' ← arrSetT rk i r
    buildRankAux sa (r + 1) fuel rk'

private def buildRankT (sa : Array ℕ) : TimeM ℕ (Array ℕ) := do
  let rk0 ← arrMkT sa.size 0
  buildRankAux sa 0 sa.size rk0

private theorem buildRankAux_spec {w : List ℕ} {sa : Array ℕ} (hsa : IsSuffixArray w sa.toList) :
    ∀ fuel r (rk : Array ℕ), r + fuel = sa.size → rk.size = sa.size →
      (∀ t < r, rk.getD (sa.getD t 0) 0 = t) →
      let res := (buildRankAux sa r fuel rk).ret
      res.size = sa.size ∧
      (buildRankAux sa r fuel rk).time ≤ 2 * fuel ∧
      ∀ t < sa.size, res.getD (sa.getD t 0) 0 = t := by
  intro fuel
  induction fuel with
  | zero =>
    intro r rk hrf hrk hset
    have hr : r = sa.size := by omega
    subst hr
    simp only [buildRankAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hrk, Nat.zero_le _, hset⟩
  | succ fuel ih =>
    intro r rk hrf hrk hset
    unfold buildRankAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
    have hr : r < sa.size := by omega
    have hr' : r < sa.toList.length := by simpa using hr
    have hi_lt : sa.getD r 0 < sa.size := by
      have h1 := hsa.getElem_lt hr'
      have h2 := hsa.length_eq
      have h3 : sa.getD r 0 = sa.toList[r] := by simp [Array.getD, hr]
      rw [h3]; simp only [Array.length_toList] at h2; omega
    have hset' : ∀ t < r + 1, (rk.setIfInBounds (sa.getD r 0) r).getD (sa.getD t 0) 0 = t := by
      intro t ht
      by_cases htr : t = r
      · subst htr; exact lceArrGetD_set_eq rk (sa.getD t 0) t (by omega)
      · have hne : sa.getD t 0 ≠ sa.getD r 0 := by
          intro heq
          have ht' : t < sa.toList.length := by simp; omega
          have h1 : sa.getD t 0 = sa.toList[t] := by simp [Array.getD, show t < sa.size by omega]
          have h2 : sa.getD r 0 = sa.toList[r] := by simp [Array.getD, hr]
          rw [h1, h2] at heq
          exact htr ((hsa.getElem_eq_getElem_iff ht' hr').mp heq)
        rw [lceArrGetD_set_ne rk (sa.getD r 0) (sa.getD t 0) r hne]
        exact hset t (by omega)
    have hsub := ih (r + 1) (rk.setIfInBounds (sa.getD r 0) r) (by omega)
      (by rw [Array.size_setIfInBounds, hrk]) hset'
    dsimp only at hsub
    exact ⟨hsub.1, by omega, hsub.2.2⟩

private theorem buildRankT_spec {w : List ℕ} {sa : Array ℕ} (hsa : IsSuffixArray w sa.toList) :
    let rk := (buildRankT sa).ret
    rk.size = sa.size ∧
    (buildRankT sa).time ≤ 3 * sa.size + 1 ∧
    (∀ r < sa.size, rk.getD (sa.getD r 0) 0 = r) ∧
    (∀ i < sa.size, rk.getD i 0 < sa.size ∧ sa.getD (rk.getD i 0) 0 = i) := by
  unfold buildRankT
  simp only [TimeM.ret_bind, TimeM.time_bind, arrMkT_ret, arrMkT_time]
  have h := buildRankAux_spec hsa sa.size 0 (Array.replicate sa.size 0) (by omega)
    Array.size_replicate (fun _ h => by omega)
  dsimp only at h
  refine ⟨h.1, by omega, h.2.2, ?_⟩
  intro i hi
  have hiw : i < w.length := by
    have := hsa.length_eq; simp only [Array.length_toList] at this; omega
  obtain ⟨r, hr, hri⟩ := hsa.exists_getElem_eq hiw
  have hr' : r < sa.size := by simpa using hr
  have hget : sa.getD r 0 = i := by simpa [Array.getD, hr'] using hri
  have hrk : (buildRankAux sa 0 sa.size (Array.replicate sa.size 0)).ret.getD i 0 = r := by
    rw [← hget]; exact h.2.2 r hr'
  rw [hrk]; exact ⟨hr', hget⟩

private def extendMatchAux (S : Array ℕ) (i j : ℕ) : ℕ → ℕ → TimeM ℕ ℕ
  | h, 0 => pure h
  | h, fuel + 1 =>
    if i + h < S.size && j + h < S.size then do
      let ci ← arrGetT S (i + h)
      let cj ← arrGetT S (j + h)
      if ci = cj then extendMatchAux S i j (h + 1) fuel else pure h
    else pure h

private theorem extendMatchAux_spec (S : Array ℕ) (i j : ℕ) :
    ∀ fuel h,
      h ≤ List.lcpLen (S.toList.drop i) (S.toList.drop j) →
      S.size - h ≤ fuel →
      (extendMatchAux S i j h fuel).ret = List.lcpLen (S.toList.drop i) (S.toList.drop j) ∧
      (extendMatchAux S i j h fuel).time ≤
        2 * (List.lcpLen (S.toList.drop i) (S.toList.drop j) - h) + 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro h hh hfuel
    simp only [extendMatchAux, TimeM.ret_pure, TimeM.time_pure]
    have hle : List.lcpLen (S.toList.drop i) (S.toList.drop j) ≤ S.size := by
      have := List.lcpLen_le_length_left (S.toList.drop i) (S.toList.drop j)
      simp at this; omega
    exact ⟨by omega, by omega⟩
  | succ fuel ih =>
    intro h hh hfuel
    unfold extendMatchAux
    have hsplit : List.lcpLen (S.toList.drop i) (S.toList.drop j) =
        h + List.lcpLen (S.toList.drop (i + h)) (S.toList.drop (j + h)) := by
      rw [List.lcpLen_eq_add_lcpLen_drop hh, List.drop_drop, List.drop_drop]
    by_cases hbd : i + h < S.size ∧ j + h < S.size
    · have hcond : (decide (i + h < S.size) && decide (j + h < S.size)) = true := by
        simp [hbd.1, hbd.2]
      simp only [hcond, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
        arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
      have hdi : S.toList.drop (i + h) = S.getD (i + h) 0 :: S.toList.drop (i + h + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hbd.1)]; simp [Array.getD, hbd.1]
      have hdj : S.toList.drop (j + h) = S.getD (j + h) 0 :: S.toList.drop (j + h + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hbd.2)]; simp [Array.getD, hbd.2]
      rw [hdi, hdj, List.lcpLen_cons_cons] at hsplit
      by_cases heq : S.getD (i + h) 0 = S.getD (j + h) 0
      · simp only [heq, ↓reduceIte] at hsplit ⊢
        have hsub := ih (h + 1) (by omega) (by omega)
        exact ⟨hsub.1, by omega⟩
      · simp only [heq, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure] at hsplit ⊢
        exact ⟨by omega, by omega⟩
    · have hcond : (decide (i + h < S.size) && decide (j + h < S.size)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      have hnil : S.toList.drop (i + h) = [] ∨ S.toList.drop (j + h) = [] := by
        by_cases h1 : i + h < S.size
        · right; exact List.drop_eq_nil_of_le (by simp; omega)
        · left; exact List.drop_eq_nil_of_le (by simp; omega)
      rcases hnil with hn | hn <;> rw [hn] at hsplit
      · rw [List.lcpLen_nil_left] at hsplit; exact ⟨by omega, by omega⟩
      · rw [List.lcpLen_nil_right] at hsplit; exact ⟨by omega, by omega⟩

private def kasaiStepT (S sa rk : Array ℕ) (i h : ℕ) (lcp : Array ℕ) : TimeM ℕ (ℕ × Array ℕ) := do
  let r ← arrGetT rk i
  if r = 0 then
    pure (0, lcp)
  else do
    let j ← arrGetT sa (r - 1)
    let h' ← extendMatchAux S i j h (S.size - h)
    let lcp' ← arrSetT lcp r h'
    pure (h' - 1, lcp')

private def kasaiAux (S sa rk : Array ℕ) : ℕ → ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, _, lcp => pure lcp
  | i, fuel + 1, h, lcp => do
    let (h', lcp') ← kasaiStepT S sa rk i h lcp
    kasaiAux S sa rk (i + 1) fuel h' lcp'

private def kasaiT (S sa rk : Array ℕ) : TimeM ℕ (Array ℕ) := do
  let lcp0 ← arrMkT S.size 0
  kasaiAux S sa rk 0 S.size 0 lcp0

private theorem kasaiAux_spec {S sa rk : Array ℕ}
    (hsa : IsSuffixArray S.toList sa.toList)
    (hrk_inv : ∀ i < S.size, rk.getD i 0 < S.size ∧ sa.getD (rk.getD i 0) 0 = i) :
    ∀ fuel i h (lcp : Array ℕ),
      i + fuel = S.size → lcp.size = S.size → h ≤ S.size →
      (i < S.size → h ≤ (lcpArray S.toList sa.toList).getD (rk.getD i 0) 0) →
      lcp.getD 0 0 = 0 →
      (∀ t < i, lcp.getD (rk.getD t 0) 0 = (lcpArray S.toList sa.toList).getD (rk.getD t 0) 0) →
      let res := (kasaiAux S sa rk i fuel h lcp).ret
      res.size = S.size ∧
      (kasaiAux S sa rk i fuel h lcp).time + 2 * h ≤ 7 * fuel + 2 * S.size ∧
      res.getD 0 0 = 0 ∧
      ∀ t < S.size,
        res.getD (rk.getD t 0) 0 = (lcpArray S.toList sa.toList).getD (rk.getD t 0) 0 := by
  have hsa_sz : sa.size = S.size := by
    have := hsa.length_eq; simpa only [Array.length_toList] using this
  have hlcp_len : (lcpArray S.toList sa.toList).length = S.size := by
    rw [length_lcpArray, Array.length_toList, hsa_sz]
  have hL_val : ∀ i < S.size, rk.getD i 0 ≠ 0 →
      (lcpArray S.toList sa.toList).getD (rk.getD i 0) 0 =
        List.lcpLen (S.toList.drop i) (S.toList.drop (sa.getD (rk.getD i 0 - 1) 0)) := by
    intro i hi hr0
    set r := rk.getD i 0
    have hrlt : r < S.size := (hrk_inv i hi).1
    have hget : (lcpArray S.toList sa.toList).getD r 0 =
        (lcpArray S.toList sa.toList)[r]'(by rw [hlcp_len]; exact hrlt) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlcp_len]; exact hrlt),
        Option.getD_some]
    rw [hget, getElem_lcpArray_of_pos S.toList sa.toList (by rw [hlcp_len]; exact hrlt) (by omega)]
    have h1 : sa.toList[r - 1]'(by rw [Array.length_toList, hsa_sz]; omega) =
        sa.getD (r - 1) 0 := by
      simp [Array.getD, hsa_sz, show r - 1 < S.size by omega]
    have h2 : sa.toList[r]'(by rw [Array.length_toList, hsa_sz]; exact hrlt) = i := by
      have h2' : sa.getD r 0 = i := (hrk_inv i hi).2
      simpa [Array.getD, hsa_sz, hrlt] using h2'
    rw [h1, h2, List.lcpLen_comm]
  have hL_zero : ∀ i < S.size, rk.getD i 0 = 0 →
      (lcpArray S.toList sa.toList).getD (rk.getD i 0) 0 = 0 := by
    intro i hi hr0
    rw [hr0]
    have hpos : 0 < (lcpArray S.toList sa.toList).length := by rw [hlcp_len]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some,
      getElem_lcpArray_zero S.toList sa.toList hpos]
  have hheight : ∀ i, i + 1 < S.size →
      (lcpArray S.toList sa.toList).getD (rk.getD i 0) 0 - 1 ≤
        (lcpArray S.toList sa.toList).getD (rk.getD (i + 1) 0) 0 := by
    intro i hi1
    set r1 := rk.getD i 0
    set r2 := rk.getD (i + 1) 0
    have hr1_lt : r1 < S.size := (hrk_inv i (by omega)).1
    have hr2_lt : r2 < S.size := (hrk_inv (i + 1) hi1).1
    have hr1 : r1 < sa.toList.length := by rw [Array.length_toList, hsa_sz]; exact hr1_lt
    have hr2 : r2 < sa.toList.length := by rw [Array.length_toList, hsa_sz]; exact hr2_lt
    have hsucc : sa.toList[r1]'hr1 + 1 = sa.toList[r2]'hr2 := by
      have h1 : sa.getD r1 0 = i := (hrk_inv i (by omega)).2
      have h2 : sa.getD r2 0 = i + 1 := (hrk_inv (i + 1) hi1).2
      have h1' : sa.toList[r1]'hr1 = i := by simpa [Array.getD, hsa_sz, hr1_lt] using h1
      have h2' : sa.toList[r2]'hr2 = i + 1 := by simpa [Array.getD, hsa_sz, hr2_lt] using h2
      rw [h1', h2']
    have hh := hsa.getElem_lcpArray_sub_one_le hr1 hr2 hsucc
    have hg1 : (lcpArray S.toList sa.toList).getD r1 0 =
        (lcpArray S.toList sa.toList)[r1]'(by rw [hlcp_len]; exact hr1_lt) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlcp_len]; exact hr1_lt),
        Option.getD_some]
    have hg2 : (lcpArray S.toList sa.toList).getD r2 0 =
        (lcpArray S.toList sa.toList)[r2]'(by rw [hlcp_len]; exact hr2_lt) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlcp_len]; exact hr2_lt),
        Option.getD_some]
    rw [hg1, hg2]; exact hh
  intro fuel
  induction fuel with
  | zero =>
    intro i h lcp hif hlcp hhle _ h0 hdone
    have hi : i = S.size := by omega
    subst hi
    simp only [kasaiAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hlcp, by omega, h0, hdone⟩
  | succ fuel ih =>
    intro i h lcp hif hlcp hhle hhL h0 hdone
    have hi : i < S.size := by omega
    have hri_lt : rk.getD i 0 < S.size := (hrk_inv i hi).1
    unfold kasaiAux
    simp only [TimeM.ret_bind, TimeM.time_bind]
    unfold kasaiStepT
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    by_cases hr0 : rk.getD i 0 = 0
    · simp only [hr0, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      have hh0 : h = 0 := by have := hhL hi; rw [hL_zero i hi hr0] at this; omega
      have hdone' : ∀ t < i + 1,
          lcp.getD (rk.getD t 0) 0 = (lcpArray S.toList sa.toList).getD (rk.getD t 0) 0 := by
        intro t ht
        by_cases hti : t = i
        · subst hti; rw [hL_zero t hi hr0, hr0, h0]
        · exact hdone t (by omega)
      have hsub := ih (i +
        1) 0 lcp (by omega) hlcp (Nat.zero_le _) (fun _ => Nat.zero_le _) h0 hdone'
      dsimp only at hsub
      exact ⟨hsub.1, by omega, hsub.2.2⟩
    · simp only [hr0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        arrSetT_ret, arrSetT_time, TimeM.ret_pure, TimeM.time_pure,
        show (default : ℕ) = 0 from rfl]
      set r := rk.getD i 0
      set j := sa.getD (r - 1) 0
      have hLeq : (lcpArray S.toList sa.toList).getD r 0 =
          List.lcpLen (S.toList.drop i) (S.toList.drop j) := hL_val i hi hr0
      have hh_le_lcp : h ≤ List.lcpLen (S.toList.drop i) (S.toList.drop j) := by
        rw [← hLeq]; exact hhL hi
      have hext := extendMatchAux_spec S i j (S.size - h) h hh_le_lcp le_rfl
      rw [hext.1]
      set L := List.lcpLen (S.toList.drop i) (S.toList.drop j)
      have hL_le : L ≤ S.size := by
        have := List.lcpLen_le_length_left (S.toList.drop i) (S.toList.drop j)
        simp at this; omega
      have h0' : (lcp.setIfInBounds r L).getD 0 0 = 0 := by
        rw [lceArrGetD_set_ne lcp r 0 L (Ne.symm hr0), h0]
      have hdone' : ∀ t < i + 1,
          (lcp.setIfInBounds r L).getD (rk.getD t 0) 0 =
            (lcpArray S.toList sa.toList).getD (rk.getD t 0) 0 := by
        intro t ht
        by_cases hti : t = i
        · subst hti
          rw [lceArrGetD_set_eq lcp r L (by omega), hLeq]
        · have hne : rk.getD t 0 ≠ r := by
            intro heq
            have h1 := (hrk_inv t (by omega)).2
            have h2 := (hrk_inv i hi).2
            rw [heq] at h1
            have : t = i := by rw [← h1, h2]
            exact hti this
          rw [lceArrGetD_set_ne lcp r (rk.getD t 0) L hne]
          exact hdone t (by omega)
      have hnext_le : i + 1 < S.size →
          L - 1 ≤ (lcpArray S.toList sa.toList).getD (rk.getD (i + 1) 0) 0 := by
        intro hi1
        rw [← hLeq]; exact hheight i hi1
      have hsub := ih (i + 1) (L - 1) (lcp.setIfInBounds r L) (by omega)
        (by rw [Array.size_setIfInBounds, hlcp]) (by omega) hnext_le h0' hdone'
      dsimp only at hsub
      refine ⟨hsub.1, ?_, hsub.2.2⟩
      have ht1 := hext.2; have ht2 := hsub.2.1; omega

private theorem kasaiT_spec {S sa rk : Array ℕ}
    (hsa : IsSuffixArray S.toList sa.toList)
    (hrk_inv : ∀ i < S.size, rk.getD i 0 < S.size ∧ sa.getD (rk.getD i 0) 0 = i) :
    let lcp := (kasaiT S sa rk).ret
    lcp.size = S.size ∧
    lcp.toList = lcpArray S.toList sa.toList ∧
    (kasaiT S sa rk).time ≤ 10 * S.size + 1 := by
  unfold kasaiT
  simp only [TimeM.ret_bind, TimeM.time_bind, arrMkT_ret, arrMkT_time]
  have h := kasaiAux_spec hsa hrk_inv S.size 0 0 (Array.replicate S.size 0)
    (by omega) Array.size_replicate (Nat.zero_le _) (fun _ => Nat.zero_le _)
    (by simp [Array.getD]) (fun _ ht => by omega)
  dsimp only at h
  have hsa_sz : sa.size = S.size := by
    have := hsa.length_eq; simpa only [Array.length_toList] using this
  have hlcp_len : (lcpArray S.toList sa.toList).length = S.size := by
    rw [length_lcpArray, Array.length_toList, hsa_sz]
  refine ⟨h.1, ?_, by omega⟩
  apply List.ext_getElem
  · rw [Array.length_toList, h.1, hlcp_len]
  · intro r hr1 hr2
    have hr : r < S.size := by rw [Array.length_toList, h.1] at hr1; exact hr1
    have hsa_r : sa.getD r 0 < S.size := by
      have hr' : r < sa.toList.length := by rw [Array.length_toList, hsa_sz]; exact hr
      have := hsa.getElem_lt hr'
      simpa [Array.getD, hsa_sz, hr] using this
    have hrk_eq : rk.getD (sa.getD r 0) 0 = r := by
      set rr := rk.getD (sa.getD r 0) 0
      have h1 : sa.getD rr 0 = sa.getD r 0 := (hrk_inv (sa.getD r 0) hsa_r).2
      have hrr_lt : rr < S.size := (hrk_inv _ hsa_r).1
      have hr1' : rr < sa.toList.length := by rw [Array.length_toList, hsa_sz]; exact hrr_lt
      have hr2' : r < sa.toList.length := by rw [Array.length_toList, hsa_sz]; exact hr
      have hget1 : sa.toList[rr]'hr1' = sa.toList[r]'hr2' := by
        have ha : sa.getD rr 0 = sa.toList[rr]'hr1' := by simp [Array.getD, hsa_sz, hrr_lt]
        have hb : sa.getD r 0 = sa.toList[r]'hr2' := by simp [Array.getD, hsa_sz, hr]
        rw [← ha, ← hb, h1]
      exact (hsa.getElem_eq_getElem_iff hr1' hr2').mp hget1
    have hd := h.2.2.2 (sa.getD r 0) hsa_r
    rw [hrk_eq] at hd
    have hL1 : (kasaiAux S sa rk 0 S.size 0 (Array.replicate S.size 0)).ret.getD r 0 =
        (kasaiAux S sa rk 0 S.size 0 (Array.replicate S.size 0)).ret.toList[r]'hr1 := by
      simp [Array.getD, h.1, hr]
    have hL2 : (lcpArray S.toList sa.toList).getD r 0 = (lcpArray S.toList sa.toList)[r]'hr2 := by
      simp [List.getD, hlcp_len, hr]
    rw [← hL1, ← hL2, hd]

/-! ## LCP-RMQ equivalence and order-isomorphism invariance -/

private theorem lcpLen_drop_eq_of_rmq {w : List ℕ} {sa : List ℕ} (hsa : IsSuffixArray w sa)
    {r1 r2 k : ℕ} (hr12 : r1 < r2) (hr2 : r2 < sa.length)
    (hk1 : r1 + 1 ≤ k) (hk2 : k ≤ r2)
    (hmin : ∀ j, r1 + 1 ≤ j → j ≤ r2 →
      (lcpArray w sa).getD k 0 ≤ (lcpArray w sa).getD j 0) :
    List.lcpLen (w.drop (sa[r1]'(by omega))) (w.drop (sa[r2]'hr2)) =
      (lcpArray w sa).getD k 0 := by
  have hlcp_len : (lcpArray w sa).length = sa.length := length_lcpArray w sa
  have hk_get : (lcpArray w sa).getD k 0 = (lcpArray w sa)[k]'(by rw [hlcp_len]; omega) := by
    simp [List.getD, hlcp_len, show k < sa.length by omega]
  have hle : List.lcpLen (w.drop (sa[r1]'(by omega))) (w.drop (sa[r2]'hr2)) ≤
      (lcpArray w sa).getD k 0 := by
    rw [hk_get, getElem_lcpArray_of_pos w sa (by rw [hlcp_len]; omega) (by omega)]
    have h1 : w.drop (sa[r1]'(by omega)) ≤ w.drop (sa[k - 1]'(by omega)) := by
      by_cases heq : r1 = k - 1
      · simp [heq]
      · exact (hsa.drop_lt_drop (by omega) (by omega)).le
    have h2 : w.drop (sa[k - 1]'(by omega)) ≤ w.drop (sa[k]'(by omega)) :=
      (hsa.drop_lt_drop (by omega) (by omega)).le
    have h3 : w.drop (sa[k]'(by omega)) ≤ w.drop (sa[r2]'hr2) := by
      by_cases heq : k = r2
      · simp [heq]
      · exact (hsa.drop_lt_drop (by omega) hr2).le
    exact (List.lcpLen_le_lcpLen_of_le_of_le_left (le_trans h1 h2) h3).trans
      (List.lcpLen_le_lcpLen_of_le_of_le_right h1 h2)
  have hge : ∀ d, ∀ a b (hab : a < b) (hb : b < sa.length), b - a ≤ d →
      (∀ j, a + 1 ≤ j → j ≤ b → (lcpArray w sa).getD k 0 ≤ (lcpArray w sa).getD j 0) →
      (lcpArray w sa).getD k 0 ≤
        List.lcpLen (w.drop (sa[a]'(Nat.lt_trans hab hb))) (w.drop (sa[b]'hb)) := by
    intro d
    induction d with
    | zero => intro a b hab _ hle; omega
    | succ d ih =>
      intro a b hab hb hd hbound
      by_cases h1 : b = a + 1
      · have hjb := hbound b (by omega) le_rfl
        have hbg : (lcpArray w sa).getD b 0 = (lcpArray w sa)[b]'(by rw [hlcp_len]; exact hb) := by
          simp [List.getD, hlcp_len, hb]
        rw [hbg, getElem_lcpArray_of_pos w sa (by rw [hlcp_len]; exact hb) (by omega)] at hjb
        have hsub : b - 1 = a := by omega
        simpa [hsub] using hjb
      · have hprev := ih a (b - 1) (by omega) (by omega) (by omega)
          (fun j hj1 hj2 => hbound j hj1 (by omega))
        have hlast := hbound b (by omega) le_rfl
        have hbg : (lcpArray w sa).getD b 0 = (lcpArray w sa)[b]'(by rw [hlcp_len]; exact hb) := by
          simp [List.getD, hlcp_len, hb]
        rw [hbg, getElem_lcpArray_of_pos w sa (by rw [hlcp_len]; exact hb) (by omega)] at hlast
        obtain ⟨h1a, _, ht1⟩ := List.le_lcpLen_iff.mp hprev
        obtain ⟨_, h2b, ht2⟩ := List.le_lcpLen_iff.mp hlast
        exact List.le_lcpLen_iff.mpr ⟨h1a, h2b, ht1.trans ht2⟩
  exact Nat.le_antisymm hle (hge (r2 - r1) r1 r2 hr12 hr2 le_rfl hmin)

private theorem lcpLen_eq_of_prefix_and_bound {u1 v1 u2 v2 : List ℕ} {M : ℕ}
    (hb1 : List.lcpLen u1 v1 ≤ M) (hb2 : List.lcpLen u2 v2 ≤ M)
    (hu : u1.take M = u2.take M) (hv : v1.take M = v2.take M) :
    List.lcpLen u1 v1 = List.lcpLen u2 v2 := by
  have hiff : ∀ k ≤ M, k ≤ List.lcpLen u1 v1 ↔ k ≤ List.lcpLen u2 v2 := by
    intro k hk
    have hu' : u1.take k = u2.take k := by
      rw [← Nat.min_eq_left hk, ← List.take_take, hu, List.take_take]
    have hv' : v1.take k = v2.take k := by
      rw [← Nat.min_eq_left hk, ← List.take_take, hv, List.take_take]
    have hlu : min k u1.length = min k u2.length := by
      have := congrArg List.length hu'; simpa [List.length_take] using this
    have hlv : min k v1.length = min k v2.length := by
      have := congrArg List.length hv'; simpa [List.length_take] using this
    rw [List.le_lcpLen_iff, List.le_lcpLen_iff, hu', hv']
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩⟩
  have h1 := (hiff (List.lcpLen u1 v1) hb1).mp le_rfl
  have h2 := (hiff (List.lcpLen u2 v2) hb2).mpr le_rfl
  omega

private theorem lcpLen_iso_eq {u1 v1 u2 v2 : List ℕ}
    (hlu : u1.length = u2.length) (hlv : v1.length = v2.length)
    (hiso : ∀ k, k < u1.length → k < v1.length →
      (u1[k]? = v1[k]? ↔ u2[k]? = v2[k]?)) :
    List.lcpLen u1 v1 = List.lcpLen u2 v2 := by
  have hiff : ∀ m, m ≤ List.lcpLen u1 v1 ↔ m ≤ List.lcpLen u2 v2 := by
    intro m
    rw [List.le_lcpLen_iff, List.le_lcpLen_iff, hlu, hlv]
    constructor
    · rintro ⟨hm1, hm2, htake⟩
      refine ⟨hm1, hm2, List.ext_getElem? (fun k => ?_)⟩
      by_cases hk : k < m
      · have h1 := congrArg (·[k]?) htake
        simp only [List.getElem?_take_of_lt hk] at h1
        simp only [List.getElem?_take_of_lt hk]
        exact (hiso k (by omega) (by omega)).mp h1
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rintro ⟨hm1, hm2, htake⟩
      refine ⟨hm1, hm2, List.ext_getElem? (fun k => ?_)⟩
      by_cases hk : k < m
      · have h1 := congrArg (·[k]?) htake
        simp only [List.getElem?_take_of_lt hk] at h1
        simp only [List.getElem?_take_of_lt hk]
        exact (hiso k (by omega) (by omega)).mpr h1
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have h1 := (hiff (List.lcpLen u1 v1)).mp le_rfl
  have h2 := (hiff (List.lcpLen u2 v2)).mpr le_rfl
  omega

private theorem lex_lt_iso_iff : ∀ (u1 v1 u2 v2 : List ℕ),
    u1.length = u2.length → v1.length = v2.length →
    (∀ k, k < u1.length → k < v1.length →
      (u1[k]! < v1[k]! ↔ u2[k]! < v2[k]!) ∧ (u1[k]! = v1[k]! ↔ u2[k]! = v2[k]!)) →
    (u1 < v1 ↔ u2 < v2) := by
  intro u1
  induction u1 with
  | nil =>
    intro v1 u2 v2 hlu hlv _
    have hu2 : u2 = [] := List.eq_nil_of_length_eq_zero hlu.symm
    subst hu2
    cases v1 <;> cases v2 <;> simp at hlv ⊢
  | cons a u1 ih =>
    intro v1 u2 v2 hlu hlv hiso
    cases u2 with
    | nil => simp at hlu
    | cons a' u2 =>
      cases v1 with
      | nil =>
        have hv2 : v2 = [] := List.eq_nil_of_length_eq_zero hlv.symm
        subst hv2
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      | cons b v1 =>
        cases v2 with
        | nil => simp at hlv
        | cons b' v2 =>
          have h0 := hiso 0 (by simp) (by simp)
          simp only [List.getElem!_cons_zero] at h0
          have hlu' : u1.length = u2.length := by
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlu; exact hlu
          have hlv' : v1.length = v2.length := by
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlv; exact hlv
          have htail := ih v1 u2 v2 hlu' hlv'
            (fun k hk1 hk2 => by
              have := hiso (k + 1) (by simp; omega) (by simp; omega)
              simpa [List.getElem!_cons_succ] using this)
          have hcons : ∀ (x y : ℕ) (xs ys : List ℕ),
              x :: xs < y :: ys ↔ x < y ∨ (x = y ∧ xs < ys) := fun x y xs ys => by
            constructor
            · intro h; cases h with | rel h1 => exact Or.inl h1 | cons h2 => exact Or.inr ⟨rfl, h2⟩
            · rintro (h1 | ⟨rfl, h2⟩)
              · exact List.Lex.rel h1
              · exact List.Lex.cons h2
          rw [hcons, hcons, h0.1, h0.2, htail]

/-! ## Combined string `C = T' ++ #[n + 1] ++ T'.reverse` and `saRev` extraction -/

private def pushCopyAux (A : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | i, fuel + 1, acc => do
    let v ← arrGetT A i
    let acc' ← arrPushT acc v
    pushCopyAux A (i + 1) fuel acc'

private theorem pushCopyAux_spec (A : Array ℕ) :
    ∀ fuel i (acc : Array ℕ), i + fuel = A.size →
      (pushCopyAux A i fuel acc).ret.toList = acc.toList ++ A.toList.drop i ∧
      (pushCopyAux A i fuel acc).time ≤ 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc hif
    have hi : i = A.size := by omega
    subst hi
    simp only [pushCopyAux, TimeM.ret_pure, TimeM.time_pure]
    rw [List.drop_eq_nil_of_le (by simp), List.append_nil]
    exact ⟨rfl, Nat.zero_le _⟩
  | succ fuel ih =>
    intro i acc hif
    unfold pushCopyAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
    have hi : i < A.size := by omega
    have hsub := ih (i + 1) (acc.push (A.getD i 0)) (by omega)
    refine ⟨?_, by omega⟩
    rw [hsub.1, Array.toList_push, List.append_assoc, List.singleton_append]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp [Array.getD, hi]

private def pushRevAux (A : Array ℕ) : ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, acc => pure acc
  | k + 1, acc => do
    let v ← arrGetT A k
    let acc' ← arrPushT acc v
    pushRevAux A k acc'

private theorem pushRevAux_spec (A : Array ℕ) :
    ∀ k (acc : Array ℕ), k ≤ A.size →
      (pushRevAux A k acc).ret.toList = acc.toList ++ (A.toList.take k).reverse ∧
      (pushRevAux A k acc).time ≤ 2 * k := by
  intro k
  induction k with
  | zero =>
    intro acc _
    simp only [pushRevAux, TimeM.ret_pure, TimeM.time_pure, List.take_zero, List.reverse_nil,
      List.append_nil]
    exact ⟨trivial, Nat.zero_le _⟩
  | succ k ih =>
    intro acc hk
    unfold pushRevAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
    have hk' : k < A.size := by omega
    have hsub := ih (acc.push (A.getD k 0)) (by omega)
    refine ⟨?_, by omega⟩
    rw [hsub.1, Array.toList_push, List.take_add_one,
      List.getElem?_eq_getElem (by simpa using hk'), Option.toList_some,
      List.reverse_append, List.reverse_singleton, List.append_assoc]
    simp [Array.getD, hk']

private def buildCombinedT (T' : Array ℕ) : TimeM ℕ (Array ℕ) := do
  let n := T'.size
  let c1 ← pushCopyAux T' 0 n #[]
  let c2 ← arrPushT c1 (n + 1)
  pushRevAux T' n c2

private theorem buildCombinedT_spec (T' : Array ℕ) :
    let C := (buildCombinedT T').ret
    C.toList = T'.toList ++ [T'.size + 1] ++ T'.toList.reverse ∧
    C.size = 2 * T'.size + 1 ∧
    (buildCombinedT T').time ≤ 4 * T'.size + 1 := by
  unfold buildCombinedT
  simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
  have h1 := pushCopyAux_spec T' T'.size 0 #[] (by omega)
  have h2 := pushRevAux_spec T' T'.size ((pushCopyAux T' 0 T'.size #[]).ret.push (T'.size + 1))
    le_rfl
  have hlist : (pushRevAux T' T'.size ((pushCopyAux T' 0 T'.size #[]).ret.push (T'.size +
    1))).ret.toList =
      T'.toList ++ [T'.size + 1] ++ T'.toList.reverse := by
    rw [h2.1, Array.toList_push, h1.1, List.take_of_length_le (by simp)]
    simp
  refine ⟨hlist, ?_, by omega⟩
  rw [← Array.length_toList, hlist]
  simp; omega

private def pushIfGe (n : ℕ) (acc : Array ℕ) (p : ℕ) : TimeM ℕ (Array ℕ) :=
  if n + 1 ≤ p then arrPushT acc (p - (n + 1)) else pure acc

private def extractSaRevAux (n : ℕ) (sa : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | r, fuel + 1, acc => do
    let p ← arrGetT sa r
    let acc' ← pushIfGe n acc p
    extractSaRevAux n sa (r + 1) fuel acc'

private theorem extractSaRevAux_spec (n : ℕ) (sa : Array ℕ) :
    ∀ fuel r (acc : Array ℕ), r + fuel = sa.size →
      acc.toList = ((sa.toList.take r).filter (fun p => decide (n + 1 ≤ p))).map (· - (n + 1)) →
      (extractSaRevAux n sa r fuel acc).ret.toList =
        (sa.toList.filter (fun p => decide (n + 1 ≤ p))).map (· - (n + 1)) ∧
      (extractSaRevAux n sa r fuel acc).time ≤ 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro r acc hrf hacc
    have hr : r = sa.size := by omega
    subst hr
    simp only [extractSaRevAux, TimeM.ret_pure, TimeM.time_pure]
    rw [hacc, List.take_of_length_le (by simp)]
    exact ⟨rfl, Nat.zero_le _⟩
  | succ fuel ih =>
    intro r acc hrf hacc
    unfold extractSaRevAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    have hr : r < sa.size := by omega
    have hpt : (pushIfGe n acc (sa.getD r 0)).time ≤ 1 := by
      unfold pushIfGe; split_ifs <;> simp [arrPushT_time]
    have hacc' : (pushIfGe n acc (sa.getD r 0)).ret.toList =
        ((sa.toList.take (r + 1)).filter (fun p => decide (n + 1 ≤ p))).map (· - (n + 1)) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hr), Option.toList_some,
        List.filter_append, List.map_append, ← hacc]
      have hget : sa.toList[r]'(by simpa using hr) = sa.getD r 0 := by simp [Array.getD, hr]
      rw [hget]
      unfold pushIfGe
      by_cases hge : n + 1 ≤ sa.getD r 0
      · simp only [hge, ↓reduceIte, arrPushT_ret, Array.toList_push, List.filter_cons,
          decide_true, List.filter_nil, List.map_cons, List.map_nil]
      · simp only [hge, ↓reduceIte, TimeM.ret_pure, List.filter_cons, decide_false,
          Bool.false_eq_true, List.filter_nil, List.map_nil, List.append_nil]
    have hsub := ih (r + 1) (pushIfGe n acc (sa.getD r 0)).ret (by omega) hacc'
    exact ⟨hsub.1, by omega⟩

/-! ## `LCEIndex`, construction, and $O(1)$ LCE queries -/

/-- $O(n)$-space LCE data structure over `T` supporting $O(1)$ `rightLCET`, `leftLCET`,
`outLCET`, and exposing the suffix array `saRev` of `T.reverse`. -/
structure LCEIndex where
  /-- Length `|T|` of the indexed string. -/
  len : ℕ
  /-- Original string `T`. -/
  text : Array ℕ
  /-- Suffix array of `C = T' ++ #[n + 1] ++ T'.reverse`. -/
  sa : Array ℕ
  /-- Inverse suffix array of `C`. -/
  rank : Array ℕ
  /-- LCP array of `C`. -/
  lcp : Array ℕ
  /-- Linear-time/space $O(1)$-query RMQ index over `lcp`. -/
  rmq : RMQIndex
  /-- Suffix array of `T.reverse` (used by Lemma 6). -/
  saRev : Array ℕ

/-- Machine-word space usage of `LCEIndex`. -/
@[expose] def LCEIndex.wordSpace (idx : LCEIndex) : ℕ :=
  idx.text.size + idx.sa.size + idx.rank.size + idx.lcp.size + idx.rmq.wordSpace + idx.saRev.size

/-- Build the LCE index for `T` over `[0, (|T| + 1)^d)` in $O(d \cdot |T|)$ time and $O(|T|)$
space. -/
def buildLCEIndex (T : Array ℕ) (d : ℕ) : TimeM ℕ LCEIndex := do
  let n := T.size
  let T' ← compressAlphabetT T d
  let C ← buildCombinedT T'
  let sa ← dc3T C (n + 1)
  let rank ← buildRankT sa
  let lcp ← kasaiT C sa rank
  let rmq ← buildRMQ lcp
  let saRev ← extractSaRevAux n sa 0 sa.size #[]
  pure ⟨n, T, sa, rank, lcp, rmq, saRev⟩

/-- Internal $O(1)$ LCP query between distinct indices `p ≠ q` of `C`. -/
private def lcpPairT (idx : LCEIndex) (p q : ℕ) : TimeM ℕ ℕ := do
  let r1 ← arrGetT idx.rank p
  let r2 ← arrGetT idx.rank q
  let lo := min r1 r2
  let hi := max r1 r2
  let k ← rmqQuery idx.rmq (lo + 1) hi
  arrGetT idx.lcp k

/-- $O(1)$-time rightward LCE query `rightLCE T i j`. -/
def rightLCET (idx : LCEIndex) (i j : ℕ) : TimeM ℕ ℕ :=
  if i ≥ idx.len || j ≥ idx.len then tick1 0
  else if i = j then tick1 (idx.len - i)
  else lcpPairT idx i j

/-- $O(1)$-time leftward LCE query `leftLCE T i j`. -/
def leftLCET (idx : LCEIndex) (i j : ℕ) : TimeM ℕ ℕ :=
  if i = 0 || j = 0 then tick1 0
  else
    let i' := min i idx.len
    let j' := min j idx.len
    if i' = j' then tick1 i'
    else lcpPairT idx (2 * idx.len + 1 - i') (2 * idx.len + 1 - j')

/-- $O(1)$-time outward LCE query `outLCE T i j`. -/
def outLCET (idx : LCEIndex) (i j : ℕ) : TimeM ℕ ℕ :=
  if i = 0 || j ≥ idx.len then tick1 0
  else
    let i' := min i idx.len
    lcpPairT idx (2 * idx.len + 1 - i') j

private theorem lce_prep_time_arith (n d t1 t2 t3 t4 t5 t6 t7 : ℕ)
    (h1 : t1 ≤ (14 * d + 6) * (n + 1))
    (h2 : t2 ≤ 4 * n + 1)
    (h3 : t3 ≤ 440 * (2 * n + 1) + 16 * (n + 1) + 3)
    (h4 : t4 ≤ 3 * (2 * n + 1) + 1)
    (h5 : t5 ≤ 10 * (2 * n + 1) + 1)
    (h6 : t6 ≤ 85 * (2 * n + 1 + 1))
    (h7 : t7 ≤ 2 * (2 * n + 1)) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + 0)))))) ≤ (14 * d + 1110) * (n + 1) := by
  have hm1 : (14 * d + 6) * (n + 1) = 14 * d * (n + 1) + 6 * (n + 1) := Nat.add_mul _ _ _
  have hm2 : (14 * d + 1110) * (n + 1) = 14 * d * (n + 1) + 1110 * (n + 1) := Nat.add_mul _ _ _
  omega

private theorem lce_word_space_arith (n s1 s2 s3 s4 s5 s6 : ℕ)
    (h1 : s1 = n) (h2 : s2 = 2 * n + 1) (h3 : s3 = 2 * n + 1) (h4 : s4 = 2 * n + 1)
    (h5 : s5 ≤ 25 * (2 * n + 1 + 1)) (h6 : s6 = n) :
    s1 + s2 + s3 + s4 + s5 + s6 ≤ 60 * (n + 1) := by omega

private theorem rightLCET_spec_of (idx : LCEIndex) (T T' C : Array ℕ)
    (hlen_e : idx.len = T.size)
    (hT'_sz : T'.size = T.size)
    (hC_list : C.toList = T'.toList ++ [T.size + 1] ++ T'.toList.reverse)
    (hC_sz : C.size = 2 * T.size + 1)
    (hC_get : ∀ k < 2 * T.size + 1,
      (k < T.size → C.getD k 0 = T'.getD k 0) ∧
      (k = T.size → C.getD k 0 = T.size + 1) ∧
      (T.size + 1 ≤ k → C.getD k 0 = T'.getD (2 * T.size - k) 0))
    (hT'_le : ∀ k < T.size, T'.getD k 0 ≤ T.size)
    (hget_iso : ∀ a < T.size, ∀ b < T.size,
      T'.toList[a]? = T'.toList[b]? ↔ T.toList[a]? = T.toList[b]?)
    (hlcpPair : ∀ p q, p < 2 * T.size + 1 → q < 2 * T.size + 1 → p ≠ q →
      (lcpPairT idx p q).ret = List.lcpLen (C.toList.drop p) (C.toList.drop q) ∧
      (lcpPairT idx p q).time ≤ 19)
    (i j : ℕ) :
    (rightLCET idx i j).ret = rightLCE T.toList i j ∧ (rightLCET idx i j).time ≤ 20 := by
  set n := T.size
  have hT'_len : T'.toList.length = n := by rw [Array.length_toList, hT'_sz]
  have hT_len : T.toList.length = n := Array.length_toList
  unfold rightLCET
  rw [hlen_e]
  by_cases hoob : i ≥ n ∨ j ≥ n
  · have hcond : (decide (i ≥ n) || decide (j ≥ n)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hoob
    simp only [hcond, ↓reduceIte, tick1_ret, tick1_time]
    refine ⟨?_, by omega⟩
    rw [rightLCE_eq]
    rcases hoob with hi | hj
    · rw [List.drop_eq_nil_of_le (i := i) (by omega), List.lcpLen_nil_left]
    · rw [List.drop_eq_nil_of_le (i := j) (by omega), List.lcpLen_nil_right]
  · have hi : i < n := by omega
    have hj : j < n := by omega
    have hcond : (decide (i ≥ n) || decide (j ≥ n)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, tick1_ret, tick1_time]
      exact ⟨by rw [rightLCE_eq]; simp [hT_len], by omega⟩
    · simp only [hij, ↓reduceIte]
      have hp := hlcpPair i j (by omega) (by omega) hij
      refine ⟨?_, by omega⟩
      rw [hp.1, rightLCE_eq]
      set M := min (n - i) (n - j)
      have hb1 : List.lcpLen (C.toList.drop i) (C.toList.drop j) ≤ M := by
        by_contra hgt
        have hM1 : M + 1 ≤ List.lcpLen (C.toList.drop i) (C.toList.drop j) := by omega
        obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp hM1
        have hM := congrArg (·[M]?) htake
        simp only [List.getElem?_take_of_lt (by omega : M < M + 1), List.getElem?_drop] at hM
        have hiM : i + M < 2 * n + 1 := by omega
        have hjM : j + M < 2 * n + 1 := by omega
        rw [List.getElem?_eq_getElem (by simp [hC_sz, hiM]),
          List.getElem?_eq_getElem (by simp [hC_sz, hjM]), Option.some.injEq] at hM
        have hg1 : C.toList[i + M]'(by simp [hC_sz, hiM]) = C.getD (i + M) 0 := by
          simp [Array.getD, hC_sz, hiM]
        have hg2 : C.toList[j + M]'(by simp [hC_sz, hjM]) = C.getD (j + M) 0 := by
          simp [Array.getD, hC_sz, hjM]
        rw [hg1, hg2] at hM
        by_cases hleij : n - i ≤ n - j
        · have h1 : i + M = n := by omega
          have h2 : j + M < n := by omega
          rw [(hC_get (i + M) hiM).2.1 h1, (hC_get (j + M) hjM).1 h2] at hM
          have := hT'_le (j + M) h2; omega
        · have h1 : j + M = n := by omega
          have h2 : i + M < n := by omega
          rw [(hC_get (j + M) hjM).2.1 h1, (hC_get (i + M) hiM).1 h2] at hM
          have := hT'_le (i + M) h2; omega
      have hb2 : List.lcpLen (T'.toList.drop i) (T'.toList.drop j) ≤ M := by
        have h1 := List.lcpLen_le_length_left (T'.toList.drop i) (T'.toList.drop j)
        have h2 := List.lcpLen_le_length_right (T'.toList.drop i) (T'.toList.drop j)
        simp [hT'_len] at h1 h2; omega
      have htake_eq : ∀ p < n, (C.toList.drop p).take (n - p) = T'.toList.drop p := by
        intro p hp'
        rw [hC_list, List.append_assoc, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp [hT'_len])]
        exact List.take_of_length_le (by simp [hT'_len])
      have hstep1 : List.lcpLen (C.toList.drop i) (C.toList.drop j) =
          List.lcpLen (T'.toList.drop i) (T'.toList.drop j) := by
        apply lcpLen_eq_of_prefix_and_bound hb1 hb2
        · have hMi : min M (n - i) = M := Nat.min_eq_left (Nat.min_le_left _ _)
          conv_lhs => rw [← hMi, ← List.take_take, htake_eq i hi]
        · have hMj : min M (n - j) = M := Nat.min_eq_left (Nat.min_le_right _ _)
          conv_lhs => rw [← hMj, ← List.take_take, htake_eq j hj]
      rw [hstep1]
      apply lcpLen_iso_eq (by simp [hT'_len, hT_len]) (by simp [hT'_len, hT_len])
      intro k hk1 hk2
      simp only [List.length_drop, hT'_len] at hk1 hk2
      simp only [List.getElem?_drop]
      exact hget_iso (i + k) (by omega) (j + k) (by omega)

private theorem leftLCET_spec_of (idx : LCEIndex) (T T' C : Array ℕ)
    (hlen_e : idx.len = T.size)
    (hT'_sz : T'.size = T.size)
    (hC_drop_rev : ∀ t ≤ T.size, C.toList.drop (T.size + 1 + t) = T'.toList.reverse.drop t)
    (hget_iso : ∀ a < T.size, ∀ b < T.size,
      T'.toList[a]? = T'.toList[b]? ↔ T.toList[a]? = T.toList[b]?)
    (htake_rev_drop : ∀ (L : List ℕ) (i : ℕ), i ≤ L.length →
      (L.take i).reverse = L.reverse.drop (L.length - i))
    (hlcpPair : ∀ p q, p < 2 * T.size + 1 → q < 2 * T.size + 1 → p ≠ q →
      (lcpPairT idx p q).ret = List.lcpLen (C.toList.drop p) (C.toList.drop q) ∧
      (lcpPairT idx p q).time ≤ 19)
    (i j : ℕ) :
    (leftLCET idx i j).ret = leftLCE T.toList i j ∧ (leftLCET idx i j).time ≤ 20 := by
  set n := T.size
  have hT'_len : T'.toList.length = n := by rw [Array.length_toList, hT'_sz]
  have hT_len : T.toList.length = n := Array.length_toList
  unfold leftLCET
  rw [hlen_e]
  by_cases hz : i = 0 ∨ j = 0
  · have hcond : (decide (i = 0) || decide (j = 0)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hz
    simp only [hcond, ↓reduceIte, tick1_ret, tick1_time]
    refine ⟨?_, by omega⟩
    rw [leftLCE_eq]
    rcases hz with rfl | rfl <;> simp
  · have hi0 : 1 ≤ i := by omega
    have hj0 : 1 ≤ j := by omega
    have hcond : (decide (i = 0) || decide (j = 0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    set i' := min i n
    set j' := min j n
    have hti : T.toList.take i = T.toList.take i' := by
      by_cases hle : i ≤ n
      · have : i' = i := Nat.min_eq_left hle; rw [this]
      · have : i' = n := Nat.min_eq_right (by omega)
        rw [this, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    have htj : T.toList.take j = T.toList.take j' := by
      by_cases hle : j ≤ n
      · have : j' = j := Nat.min_eq_left hle; rw [this]
      · have : j' = n := Nat.min_eq_right (by omega)
        rw [this, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    by_cases hij : i' = j'
    · simp only [hij, ↓reduceIte, tick1_ret, tick1_time]
      refine ⟨?_, by omega⟩
      rw [leftLCE_eq, hti, htj, hij, List.lcpLen_self, List.length_reverse, List.length_take]
      omega
    · simp only [hij, ↓reduceIte]
      have hi'_pos : 1 ≤ i' := by omega
      have hj'_pos : 1 ≤ j' := by omega
      have hi'_le : i' ≤ n := Nat.min_le_right i n
      have hj'_le : j' ≤ n := Nat.min_le_right j n
      have hp := hlcpPair (2 * n + 1 - i') (2 * n + 1 - j') (by omega) (by omega) (by omega)
      refine ⟨?_, by omega⟩
      rw [hp.1]
      have he1 : 2 * n + 1 - i' = n + 1 + (n - i') := by omega
      have he2 : 2 * n + 1 - j' = n + 1 + (n - j') := by omega
      rw [he1, he2, hC_drop_rev (n - i') (by omega), hC_drop_rev (n - j') (by omega),
        ← hT'_len, ← htake_rev_drop T'.toList i' (by omega),
        ← htake_rev_drop T'.toList j' (by omega), leftLCE_eq, hti, htj]
      apply lcpLen_iso_eq (by simp [hT'_len, hT_len, hi'_le]) (by simp [hT'_len, hT_len, hj'_le])
      intro k hk1 hk2
      simp only [List.length_reverse, List.length_take, hT'_len] at hk1 hk2
      rw [List.getElem?_eq_getElem (by simp [hT'_len]; omega),
        List.getElem?_eq_getElem (by simp [hT'_len]; omega),
        List.getElem?_eq_getElem (by simp [hT_len]; omega),
        List.getElem?_eq_getElem (by simp [hT_len]; omega),
        List.getElem_reverse, List.getElem_reverse, List.getElem_reverse, List.getElem_reverse,
        List.getElem_take, List.getElem_take, List.getElem_take, List.getElem_take]
      have hlen1 : (T'.toList.take i').length - 1 - k = i' - 1 - k := by simp [hT'_len]; omega
      have hlen2 : (T'.toList.take j').length - 1 - k = j' - 1 - k := by simp [hT'_len]; omega
      have hlen3 : (T.toList.take i').length - 1 - k = i' - 1 - k := by simp [hT_len]; omega
      have hlen4 : (T.toList.take j').length - 1 - k = j' - 1 - k := by simp [hT_len]; omega
      simp only [hlen1, hlen2, hlen3, hlen4]
      have hgi := hget_iso (i' - 1 - k) (by omega) (j' - 1 - k) (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hgi
      exact hgi

private theorem outLCET_spec_of (idx : LCEIndex) (T T' C : Array ℕ)
    (hlen_e : idx.len = T.size)
    (hT'_sz : T'.size = T.size)
    (hC_list : C.toList = T'.toList ++ [T.size + 1] ++ T'.toList.reverse)
    (hC_sz : C.size = 2 * T.size + 1)
    (hC_get : ∀ k < 2 * T.size + 1,
      (k < T.size → C.getD k 0 = T'.getD k 0) ∧
      (k = T.size → C.getD k 0 = T.size + 1) ∧
      (T.size + 1 ≤ k → C.getD k 0 = T'.getD (2 * T.size - k) 0))
    (hC_drop_rev : ∀ t ≤ T.size, C.toList.drop (T.size + 1 + t) = T'.toList.reverse.drop t)
    (hT'_le : ∀ k < T.size, T'.getD k 0 ≤ T.size)
    (hget_iso : ∀ a < T.size, ∀ b < T.size,
      T'.toList[a]? = T'.toList[b]? ↔ T.toList[a]? = T.toList[b]?)
    (htake_rev_drop : ∀ (L : List ℕ) (i : ℕ), i ≤ L.length →
      (L.take i).reverse = L.reverse.drop (L.length - i))
    (hlcpPair : ∀ p q, p < 2 * T.size + 1 → q < 2 * T.size + 1 → p ≠ q →
      (lcpPairT idx p q).ret = List.lcpLen (C.toList.drop p) (C.toList.drop q) ∧
      (lcpPairT idx p q).time ≤ 19)
    (i j : ℕ) :
    (outLCET idx i j).ret = outLCE T.toList i j ∧ (outLCET idx i j).time ≤ 20 := by
  set n := T.size
  have hT'_len : T'.toList.length = n := by rw [Array.length_toList, hT'_sz]
  have hT_len : T.toList.length = n := Array.length_toList
  unfold outLCET
  rw [hlen_e]
  by_cases hoob : i = 0 ∨ j ≥ n
  · have hcond : (decide (i = 0) || decide (j ≥ n)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hoob
    simp only [hcond, ↓reduceIte, tick1_ret, tick1_time]
    refine ⟨?_, by omega⟩
    rw [outLCE_eq]
    rcases hoob with rfl | hj
    · simp
    · rw [List.drop_eq_nil_of_le (i := j) (by omega), List.lcpLen_nil_right]
  · have hi0 : 1 ≤ i := by omega
    have hj : j < n := by omega
    have hcond : (decide (i = 0) || decide (j ≥ n)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    set i' := min i n
    have hi'_pos : 1 ≤ i' := by omega
    have hi'_le : i' ≤ n := Nat.min_le_right i n
    have hti : T.toList.take i = T.toList.take i' := by
      by_cases hle : i ≤ n
      · have : i' = i := Nat.min_eq_left hle; rw [this]
      · have : i' = n := Nat.min_eq_right (by omega)
        rw [this, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    have hp := hlcpPair (2 * n + 1 - i') j (by omega) (by omega) (by omega)
    refine ⟨?_, by omega⟩
    rw [hp.1]
    have he1 : 2 * n + 1 - i' = n + 1 + (n - i') := by omega
    rw [he1, hC_drop_rev (n - i') (by omega), ← hT'_len,
      ← htake_rev_drop T'.toList i' (by omega), outLCE_eq, hti]
    set M := min i' (n - j)
    have hb1 : List.lcpLen (T'.toList.take i').reverse (C.toList.drop j) ≤ M := by
      by_cases hle : i' ≤ n - j
      · have := List.lcpLen_le_length_left (T'.toList.take i').reverse (C.toList.drop j)
        simp [hT'_len] at this; omega
      · by_contra hgt
        have hM1 : M + 1 ≤ List.lcpLen (T'.toList.take i').reverse (C.toList.drop j) := by omega
        obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp hM1
        have hM := congrArg (·[M]?) htake
        simp only [List.getElem?_take_of_lt (by omega : M < M + 1), List.getElem?_drop] at hM
        have hjM : j + M = n := by omega
        rw [hjM, List.getElem?_eq_getElem (l := C.toList) (i := n) (by simp [hC_sz]; omega)] at hM
        have hCn : C.toList[n]'(by simp [hC_sz]; omega) = n + 1 := by
          have := (hC_get n (by omega)).2.1 rfl
          simpa [Array.getD, hC_sz, show n < 2 * n + 1 by omega] using this
        rw [hCn, List.getElem?_eq_getElem (l := (T'.toList.take i').reverse) (i := M)
          (by simp [hT'_len]; omega), Option.some.injEq,
          List.getElem_reverse, List.getElem_take] at hM
        have hidx_lt : (T'.toList.take i').length - 1 - M < n := by simp [hT'_len]; omega
        have hle_n : T'.toList[(T'.toList.take i').length - 1 - M]'(by omega) ≤ n := by
          have h1 := hT'_le _ hidx_lt
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
            Option.getD_some] at h1
          exact h1
        omega
    have hb2 : List.lcpLen (T'.toList.take i').reverse (T'.toList.drop j) ≤ M := by
      have h1 := List.lcpLen_le_length_left (T'.toList.take i').reverse (T'.toList.drop j)
      have h2 := List.lcpLen_le_length_right (T'.toList.take i').reverse (T'.toList.drop j)
      simp [hT'_len] at h1 h2; omega
    have htake_C : (C.toList.drop j).take (n - j) = T'.toList.drop j := by
      rw [hC_list, List.append_assoc, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp [hT'_len])]
      exact List.take_of_length_le (by simp [hT'_len])
    have hstep1 : List.lcpLen (T'.toList.take i').reverse (C.toList.drop j) =
        List.lcpLen (T'.toList.take i').reverse (T'.toList.drop j) := by
      apply lcpLen_eq_of_prefix_and_bound hb1 hb2 rfl
      have hMj : min M (n - j) = M := Nat.min_eq_left (Nat.min_le_right _ _)
      conv_lhs => rw [← hMj, ← List.take_take, htake_C]
    rw [hstep1]
    apply lcpLen_iso_eq (by simp [hT'_len, hT_len, hi'_le]) (by simp [hT'_len, hT_len])
    intro k hk1 hk2
    simp only [List.length_reverse, List.length_take, List.length_drop, hT'_len] at hk1 hk2
    rw [List.getElem?_drop, List.getElem?_drop,
      List.getElem?_eq_getElem (l := (T'.toList.take i').reverse) (i := k)
        (by simp [hT'_len]; omega),
      List.getElem?_eq_getElem (l := T'.toList) (i := j + k) (by omega),
      List.getElem?_eq_getElem (l := (T.toList.take i').reverse) (i := k)
        (by simp [hT_len]; omega),
      List.getElem?_eq_getElem (l := T.toList) (i := j + k) (by omega),
      List.getElem_reverse, List.getElem_reverse, List.getElem_take, List.getElem_take]
    have hlen1 : (T'.toList.take i').length - 1 - k = i' - 1 - k := by simp [hT'_len]; omega
    have hlen2 : (T.toList.take i').length - 1 - k = i' - 1 - k := by simp [hT_len]; omega
    simp only [hlen1, hlen2]
    have hgi := hget_iso (i' - 1 - k) (by omega) (j + k) (by omega)
    rw [List.getElem?_eq_getElem (l := T'.toList) (i := i' - 1 - k) (by omega),
      List.getElem?_eq_getElem (l := T'.toList) (i := j + k) (by omega),
      List.getElem?_eq_getElem (l := T.toList) (i := i' - 1 - k) (by omega),
      List.getElem?_eq_getElem (l := T.toList) (i := j + k) (by omega)] at hgi
    exact hgi

/-- **Main Linear LCE Index Theorem**: for any integer array `T` over `[0, (|T| + 1)^d)`,
`buildLCEIndex T d` runs in `≤ (14 * d + 1110) * (|T| + 1)` time and `≤ 60 * (|T| + 1)` words of
space, produces the exact suffix array `idx.saRev` of `T.reverse`, and supports exact `rightLCE`,
`leftLCE`, and `outLCE` queries in `≤ 20` time units ($O(1)$). -/
theorem buildLCEIndex_and_query_spec (T : Array ℕ) (d : ℕ)
    (hbound : ∀ i < T.size, T.getD i 0 < (T.size + 1) ^ d) :
    let idx := (buildLCEIndex T d).ret
    (buildLCEIndex T d).time ≤ (14 * d + 1110) * (T.size + 1) ∧
    idx.wordSpace ≤ 60 * (T.size + 1) ∧
    idx.len = T.size ∧
    idx.text = T ∧
    IsSuffixArray T.toList.reverse idx.saRev.toList ∧
    (∀ i j, (rightLCET idx i j).ret = rightLCE T.toList i j ∧ (rightLCET idx i j).time ≤ 20) ∧
    (∀ i j, (leftLCET idx i j).ret = leftLCE T.toList i j ∧ (leftLCET idx i j).time ≤ 20) ∧
    (∀ i j, (outLCET idx i j).ret = outLCE T.toList i j ∧ (outLCET idx i j).time ≤ 20) := by
  set n := T.size
  have hcomp := compressAlphabetT_spec T d hbound
  dsimp only at hcomp
  set T' := (compressAlphabetT T d).ret
  have hT'_sz : T'.size = n := hcomp.1
  have hcomb := buildCombinedT_spec T'
  dsimp only at hcomb
  set C := (buildCombinedT T').ret
  have hC_list : C.toList = T'.toList ++ [n + 1] ++ T'.toList.reverse := by
    rw [hcomb.1, hT'_sz]
  have hC_sz : C.size = 2 * n + 1 := by rw [hcomb.2.1, hT'_sz]
  have hC_get : ∀ k < 2 * n + 1,
      (k < n → C.getD k 0 = T'.getD k 0) ∧
      (k = n → C.getD k 0 = n + 1) ∧
      (n + 1 ≤ k → C.getD k 0 = T'.getD (2 * n - k) 0) := by
    intro k hk
    have h1 : C.getD k 0 = C.toList[k]'(by simp [hC_sz, hk]) := by simp [Array.getD, hC_sz, hk]
    rw [h1]
    have hT'_len : T'.toList.length = n := by rw [Array.length_toList, hT'_sz]
    refine ⟨fun hlt => ?_, fun heq => ?_, fun hge => ?_⟩
    · have h2 : C.toList[k]'(by simp [hC_sz, hk]) = T'.toList[k]'(by omega) := by
        simp [hC_list, hT'_len, hlt]
      rw [h2]; simp [Array.getD, hT'_sz, hlt]
    · subst heq
      simp [hC_list, hT'_len]
    · have h2 : C.toList[k]'(by simp [hC_sz, hk]) =
          T'.toList.reverse[k - (n + 1)]'(by simp [hT'_len]; omega) := by
        simp only [hC_list, List.append_assoc]
        rw [List.getElem_append_right (by simp [hT'_len]; omega)]
        have hksub : k - T'.toList.length = (k - (n + 1)) + 1 := by omega
        simp only [hksub, List.cons_append, List.nil_append, List.getElem_cons_succ]
      rw [h2, List.getElem_reverse]
      have hidx : T'.toList.length - 1 - (k - (n + 1)) = 2 * n - k := by omega
      simp only [Array.getD, hT'_sz, show 2 * n - k < n by omega, ↓reduceDIte, Array.getElem_toList]
      congr 1
  have hC_pos : ∀ k < C.size, 1 ≤ C.getD k 0 ∧ C.getD k 0 ≤ n + 1 := by
    intro k hk
    have hk' : k < 2 * n + 1 := by omega
    have hg := hC_get k hk'
    by_cases h1 : k < n
    · rw [hg.1 h1]; have := hcomp.2.2.1 k h1; omega
    · by_cases h2 : k = n
      · rw [hg.2.1 h2]; omega
      · rw [hg.2.2 (by omega)]; have := hcomp.2.2.1 (2 * n - k) (by omega); omega
  have hdc3 := dc3T_spec C (n + 1) hC_pos
  dsimp only at hdc3
  set sa := (dc3T C (n + 1)).ret
  have hsa_sz : sa.size = 2 * n + 1 := by
    have := hdc3.1.length_eq; simp only [Array.length_toList, hC_sz] at this; exact this
  have hrk := buildRankT_spec hdc3.1
  dsimp only at hrk
  set rank := (buildRankT sa).ret
  have hkas := kasaiT_spec (rk := rank) hdc3.1
    (fun i hi => by
      have hsz : C.size = sa.size := by omega
      rw [hsz] at hi ⊢; exact hrk.2.2.2 i hi)
  dsimp only at hkas
  set lcp := (kasaiT C sa rank).ret
  have hrmq := buildRMQ_and_query_spec lcp
  dsimp only at hrmq
  set rmq := (buildRMQ lcp).ret
  have hsarev := extractSaRevAux_spec n sa sa.size 0 #[] (by omega) (by simp)
  set saRev := (extractSaRevAux n sa 0 sa.size #[]).ret
  have hidx_eq : (buildLCEIndex T d).ret = ⟨n, T, sa, rank, lcp, rmq, saRev⟩ := by
    unfold buildLCEIndex
    simp only [TimeM.ret_bind, TimeM.ret_pure]; rfl
  -- Verify `IsSuffixArray T.toList.reverse saRev.toList`
  have hiso_rev : ∀ i < n, ∀ j < n,
      (T'.toList.reverse.drop i < T'.toList.reverse.drop j ↔
        T.toList.reverse.drop i < T.toList.reverse.drop j) := by
    intro i hi j hj
    have hT'_len : T'.toList.length = n := by rw [Array.length_toList, hT'_sz]
    have hT_len : T.toList.length = n := Array.length_toList
    apply lex_lt_iso_iff
    · simp [hT'_len, hT_len]
    · simp [hT'_len, hT_len]
    · intro k hk1 hk2
      simp only [List.length_drop, List.length_reverse, hT'_len] at hk1 hk2
      have h1a : (T'.toList.reverse.drop i)[k]! = T'.getD (n - 1 - (i + k)) 0 := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop,
          List.getElem?_eq_getElem (by simp [hT'_len]; omega), Option.getD_some,
          List.getElem_reverse]
        simp [Array.getD, hT'_sz, hT'_len, show n - 1 - (i + k) < n by omega]
      have h1b : (T'.toList.reverse.drop j)[k]! = T'.getD (n - 1 - (j + k)) 0 := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop,
          List.getElem?_eq_getElem (by simp [hT'_len]; omega), Option.getD_some,
          List.getElem_reverse]
        simp [Array.getD, hT'_sz, hT'_len, show n - 1 - (j + k) < n by omega]
      have h2a : (T.toList.reverse.drop i)[k]! = T.getD (n - 1 - (i + k)) 0 := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop,
          List.getElem?_eq_getElem (by simp [hT_len]; omega), Option.getD_some,
          List.getElem_reverse]
        have hlt : n - 1 - (i + k) < T.size := by dsimp only [n]; omega
        simp [Array.getD, hT_len, hlt]
      have h2b : (T.toList.reverse.drop j)[k]! = T.getD (n - 1 - (j + k)) 0 := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop,
          List.getElem?_eq_getElem (by simp [hT_len]; omega), Option.getD_some,
          List.getElem_reverse]
        have hlt : n - 1 - (j + k) < T.size := by dsimp only [n]; omega
        simp [Array.getD, hT_len, hlt]
      rw [h1a, h1b, h2a, h2b]
      exact hcomp.2.2.2 (n - 1 - (i + k)) (by omega) (n - 1 - (j + k)) (by omega)
  have hC_drop_rev : ∀ t ≤ n, C.toList.drop (n + 1 + t) = T'.toList.reverse.drop t := by
    intro t ht
    have hT'_len : T'.toList.length = n := by rw [Array.length_toList, hT'_sz]
    have hlen1 : (T'.toList ++ [n + 1]).length = n + 1 := by simp [hT'_len]
    rw [hC_list, List.drop_append, hlen1,
      List.drop_eq_nil_of_le (by omega : (T'.toList ++ [n + 1]).length ≤ n + 1 + t),
      List.nil_append, show n + 1 + t - (n + 1) = t by omega]
  have hsaRev_ok : IsSuffixArray T.toList.reverse saRev.toList := by
    have hnd : saRev.toList.Nodup := by
      rw [hsarev.1]
      refine (hdc3.1.nodup.filter _).map_on ?_
      intro a ha b hb heq
      rw [List.mem_filter, decide_eq_true_eq] at ha hb; omega
    have hperm : saRev.toList.Perm (List.range T.toList.reverse.length) := by
      rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
      intro x
      rw [hsarev.1, List.mem_map, List.mem_range, List.length_reverse, Array.length_toList]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq] at hp
        have := hdc3.1.mem_iff.mp hp.1
        rw [Array.length_toList, hC_sz] at this; omega
      · intro hx
        refine ⟨n + 1 + x, List.mem_filter.mpr ⟨hdc3.1.mem_iff.mpr ?_, by simp⟩, by omega⟩
        rw [Array.length_toList, hC_sz]; omega
    have hpw : saRev.toList.Pairwise
        (fun i j => T.toList.reverse.drop i < T.toList.reverse.drop j) := by
      rw [hsarev.1, List.pairwise_map]
      refine (hdc3.1.sorted.filter _).imp_of_mem (fun {a b} ha hb hlt => ?_)
      rw [List.mem_filter, decide_eq_true_eq] at ha hb
      have ha_lt : a < 2 * n + 1 := by
        have := hdc3.1.mem_iff.mp ha.1; rw [Array.length_toList, hC_sz] at this; exact this
      have hb_lt : b < 2 * n + 1 := by
        have := hdc3.1.mem_iff.mp hb.1; rw [Array.length_toList, hC_sz] at this; exact this
      have hae : a = n + 1 + (a - (n + 1)) := by omega
      have hbe : b = n + 1 + (b - (n + 1)) := by omega
      rw [hae, hC_drop_rev (a - (n + 1)) (by omega), hbe, hC_drop_rev (b - (n +
        1)) (by omega)] at hlt
      exact (hiso_rev (a - (n + 1)) (by omega) (b - (n + 1)) (by omega)).mp hlt
    exact ⟨hperm, hpw⟩
  have hsarev_sz : saRev.size = n := by
    have := hsaRev_ok.length_eq; simpa [List.length_reverse] using this
  -- Verify `lcpPairT` exactness
  have hlcpPair : ∀ p q, p < 2 * n + 1 → q < 2 * n + 1 → p ≠ q →
      (lcpPairT (buildLCEIndex T d).ret p q).ret =
        List.lcpLen (C.toList.drop p) (C.toList.drop q) ∧
      (lcpPairT (buildLCEIndex T d).ret p q).time ≤ 19 := by
    intro p q hp hq hpq
    rw [hidx_eq]
    unfold lcpPairT
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    set r1 := rank.getD p 0
    set r2 := rank.getD q 0
    have hr1 : r1 < 2 * n + 1 ∧ sa.getD r1 0 = p := by
      have := hrk.2.2.2 p (by omega); rwa [hsa_sz] at this
    have hr2 : r2 < 2 * n + 1 ∧ sa.getD r2 0 = q := by
      have := hrk.2.2.2 q (by omega); rwa [hsa_sz] at this
    have hr_ne : r1 ≠ r2 := fun h => hpq (by rw [← hr1.2, ← hr2.2, h])
    have hlo_lt : min r1 r2 < max r1 r2 := by omega
    have hhi_lt : max r1 r2 < lcp.size := by rw [hkas.1, hC_sz]; omega
    have hq_spec := hrmq.2.2 (min r1 r2 + 1) (max r1 r2) (by omega) hhi_lt
    set k := (rmqQuery rmq (min r1 r2 + 1) (max r1 r2)).ret
    refine ⟨?_, by have := hq_spec.2.2.2; omega⟩
    have hlcp_eq : ∀ j, lcp.getD j 0 = (lcpArray C.toList sa.toList).getD j 0 := by
      intro j
      rw [← hkas.2.1]
      by_cases hj : j < lcp.size
      · simp [Array.getD, List.getD, hj]
      · simp [Array.getD, List.getD, hj]
    rw [hlcp_eq k]
    have hmin' : ∀ j, min r1 r2 + 1 ≤ j → j ≤ max r1 r2 →
        (lcpArray C.toList sa.toList).getD k 0 ≤ (lcpArray C.toList sa.toList).getD j 0 := by
      intro j hj1 hj2
      rw [← hlcp_eq k, ← hlcp_eq j]
      exact hq_spec.2.2.1 j hj1 hj2
    have hrmq_eq := lcpLen_drop_eq_of_rmq hdc3.1 hlo_lt
      (by rw [Array.length_toList, hsa_sz]; omega) hq_spec.1 hq_spec.2.1 hmin'
    rw [← hrmq_eq]
    by_cases h12 : r1 < r2
    · have hmin_e : min r1 r2 = r1 := Nat.min_eq_left (by omega)
      have hmax_e : max r1 r2 = r2 := Nat.max_eq_right (by omega)
      have hg1 : sa.toList[min r1 r2]'(by rw [Array.length_toList, hsa_sz]; omega) = p := by
        simpa [hmin_e, Array.getD, hsa_sz, hr1.1] using hr1.2
      have hg2 : sa.toList[max r1 r2]'(by rw [Array.length_toList, hsa_sz]; omega) = q := by
        simpa [hmax_e, Array.getD, hsa_sz, hr2.1] using hr2.2
      rw [hg1, hg2]
    · have hmin_e : min r1 r2 = r2 := Nat.min_eq_right (by omega)
      have hmax_e : max r1 r2 = r1 := Nat.max_eq_left (by omega)
      have hg1 : sa.toList[min r1 r2]'(by rw [Array.length_toList, hsa_sz]; omega) = q := by
        simpa [hmin_e, Array.getD, hsa_sz, hr2.1] using hr2.2
      have hg2 : sa.toList[max r1 r2]'(by rw [Array.length_toList, hsa_sz]; omega) = p := by
        simpa [hmax_e, Array.getD, hsa_sz, hr1.1] using hr1.2
      rw [hg1, hg2, List.lcpLen_comm]
  -- Order-isomorphism invariance of rightLCE / leftLCE / outLCE
  have hT'_len : T'.toList.length = n := by rw [Array.length_toList, hT'_sz]
  have hT_len : T.toList.length = n := Array.length_toList
  have hget_iso : ∀ a < n, ∀ b < n, (T'.toList[a]? = T'.toList[b]? ↔
    T.toList[a]? = T.toList[b]?) := by
    intro a ha b hb
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq, Option.some.injEq]
    have h1a : T'.toList[a]'(by omega) = T'.getD a 0 := by simp [Array.getD, hT'_sz, ha]
    have h1b : T'.toList[b]'(by omega) = T'.getD b 0 := by simp [Array.getD, hT'_sz, hb]
    have h2a : T.toList[a]'(by omega) = T.getD a 0 := by
      have ha' : a < T.size := ha; simp [Array.getD, ha']
    have h2b : T.toList[b]'(by omega) = T.getD b 0 := by
      have hb' : b < T.size := hb; simp [Array.getD, hb']
    rw [h1a, h1b, h2a, h2b]
    exact (hcomp.2.2.2 a ha b hb).2
  have htake_rev_drop : ∀ (L : List ℕ) (i : ℕ), i ≤ L.length →
      (L.take i).reverse = L.reverse.drop (L.length - i) := by
    intro L i hi
    have h := congrArg List.reverse (List.take_append_drop i L)
    rw [List.reverse_append] at h
    have h2 := congrArg (List.drop (L.length - i)) h
    have hlen : (L.drop i).reverse.length = L.length - i := by simp
    rw [List.drop_left' hlen] at h2
    exact h2
  refine ⟨?_, ?_, by rw [hidx_eq], by rw [hidx_eq], hsaRev_ok, ?_, ?_, ?_⟩
  · unfold buildLCEIndex
    simp only [TimeM.time_bind, TimeM.time_pure]
    exact lce_prep_time_arith n d _ _ _ _ _ _ _ hcomp.2.1
      (by have := hcomb.2.2; rw [hT'_sz] at this; exact this)
      (by have := hdc3.2; rw [hC_sz] at this; exact this)
      (by have := hrk.2.1; rw [hsa_sz] at this; exact this)
      (by have := hkas.2.2; rw [hC_sz] at this; exact this)
      (by have := hrmq.1; rw [hkas.1, hC_sz] at this; exact this)
      (Nat.le_trans hsarev.2 (by omega))
  · rw [hidx_eq]; unfold LCEIndex.wordSpace
    exact lce_word_space_arith n _ _ _ _ _ _ rfl hsa_sz (by rw [hrk.1, hsa_sz])
      (by rw [hkas.1, hC_sz]) (by have := hrmq.2.1; rw [hkas.1, hC_sz] at this; exact this)
      hsarev_sz
  · exact rightLCET_spec_of _ T T' C (by rw [hidx_eq]) hT'_sz hC_list hC_sz hC_get
      (fun k hk => (hcomp.2.2.1 k hk).2) hget_iso hlcpPair
  · exact leftLCET_spec_of _ T T' C (by rw [hidx_eq]) hT'_sz hC_drop_rev hget_iso
      htake_rev_drop hlcpPair
  · exact outLCET_spec_of _ T T' C (by rw [hidx_eq]) hT'_sz hC_list hC_sz hC_get hC_drop_rev
      (fun k hk => (hcomp.2.2.1 k hk).2) hget_iso htake_rev_drop hlcpPair

end

end Papers.arxiv_1901_10722

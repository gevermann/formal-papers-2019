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
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
import Papers.arxiv_1901_10722.DC3Helpers
import Papers.arxiv_1901_10722.RadixSort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

/-!
# Linear-Time Kärkkäinen–Sanders DC3 Suffix Array Construction

Implements the classical $O(n + K)$ skew / DC3 suffix array algorithm of Kärkkäinen and Sanders
(2003) in the `TimeM ℕ` cost monad, reusing `countingSortT` (backed by
`CslibFrontier.Algorithms.Sorting.Counting`) and the combinatorial lemmas in `DC3Helpers`.

## Main definitions

- `dc3T`: `TimeM`-charged DC3 suffix array construction on positive-integer arrays `S` over
  `[1, K]`.

## Main results

- `dc3T_spec`: proves `IsSuffixArray S.toList (dc3T S K).ret.toList` and exact linear running time
  `(dc3T S K).time ≤ 430 * S.size + 16 * K + 3`.
-/

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray

public section

private theorem dc3ArrGetD_set_eq (a : Array ℕ) (i v : ℕ) (hi : i < a.size) :
    (a.setIfInBounds i v).getD i 0 = v := by
  simp [Array.getD, Array.size_setIfInBounds, hi, Array.getElem_setIfInBounds_self]

private theorem dc3ArrGetD_set_ne (a : Array ℕ) (i j v : ℕ) (hne : j ≠ i) :
    (a.setIfInBounds i v).getD j 0 = a.getD j 0 := by
  by_cases hj : j < a.size
  · simp [Array.getD, Array.size_setIfInBounds, hj,
      Array.getElem_setIfInBounds_ne (h := Ne.symm hne)]
  · simp [Array.getD, Array.size_setIfInBounds, hj]

private theorem list_pairwise_getElem_of_getD {a : Array ℕ} {R : ℕ → ℕ → Prop}
    (hpw : a.toList.Pairwise R) {i j : ℕ} (hij : i < j) (hj : j < a.size) :
    R (a.getD i 0) (a.getD j 0) := by
  have hi : i < a.size := Nat.lt_trans hij hj
  have h1 : a.getD i 0 = a.toList[i]'(by simpa using hi) := by
    simp [Array.getD, hi]
  have h2 : a.getD j 0 = a.toList[j]'(by simpa using hj) := by
    simp [Array.getD, hj]
  rw [h1, h2]
  exact (List.pairwise_iff_getElem.mp hpw) i j (by simpa using hi) (by simpa using hj) hij

private theorem array_mem_iff_exists_getD {a : Array ℕ} {x : ℕ} :
    x ∈ a.toList ↔ ∃ i < a.size, a.getD i 0 = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using hi, by simp [Array.getD, show i < a.size by simpa using hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using hi, by simp [Array.getD, hi]⟩

/-! ## Step 1: Build sample index array `idxs12` -/

private def buildSampleIdxsAux (N : ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | j, fuel + 1, acc => do
    let acc' ← arrPushT acc (dc3ToOrig N j)
    buildSampleIdxsAux N (j + 1) fuel acc'

private theorem buildSampleIdxsAux_spec (N : ℕ) :
    ∀ fuel j (acc : Array ℕ),
      acc.toList = (List.range j).map (dc3ToOrig N) →
      let res := (buildSampleIdxsAux N j fuel acc).ret
      res.toList = (List.range (j + fuel)).map (dc3ToOrig N) ∧
      (buildSampleIdxsAux N j fuel acc).time ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro j acc hacc
    simp only [buildSampleIdxsAux, TimeM.ret_pure, TimeM.time_pure, Nat.add_zero]
    exact ⟨hacc, Nat.zero_le _⟩
  | succ fuel ih =>
    intro j acc hacc
    unfold buildSampleIdxsAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
    have hacc' : (acc.push (dc3ToOrig N j)).toList = (List.range (j + 1)).map (dc3ToOrig N) := by
      rw [Array.toList_push, hacc, List.range_succ, List.map_append, List.map_singleton]
    have hsub := ih (j + 1) (acc.push (dc3ToOrig N j)) hacc'
    dsimp only at hsub
    rw [show j + 1 + fuel = j + (fuel + 1) by omega] at hsub
    exact ⟨hsub.1, by omega⟩

/-! ## Step 2 & 3: Triple comparison & lexicographic naming -/

private def nameTriplesAux (S r0 : Array ℕ) (N : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ × ℕ)
  | _, 0, name, _, _, _, s12 => pure (s12, name)
  | k, fuel + 1, name, p0, p1, p2, s12 => do
    let i ← arrGetT r0 k
    let c0 ← arrGetT S i
    let c1 ← arrGetT S (i + 1)
    let c2 ← arrGetT S (i + 2)
    let name' := if k = 0 || c0 != p0 || c1 != p1 || c2 != p2 then name + 1 else name
    let s12' ← arrSetT s12 (dc3ToCompact N i) name'
    nameTriplesAux S r0 N (k + 1) fuel name' c0 c1 c2 s12'

private theorem nameTriplesAux_spec (S r0 : Array ℕ) (N : ℕ)
    (hr0_sz : r0.size = dc3N12 N)
    (hr0_nodup : r0.toList.Nodup)
    (hr0_mem : ∀ t < dc3N12 N,
      dc3ToCompact N (r0.getD t 0) < dc3N12 N ∧
      dc3ToOrig N (dc3ToCompact N (r0.getD t 0)) = r0.getD t 0)
    (hr0_pw : r0.toList.Pairwise (dc3TripleLe S)) :
    ∀ fuel k name p0 p1 p2 (s12 : Array ℕ),
      k + fuel = dc3N12 N →
      s12.size = dc3N12 N →
      name ≤ k →
      (0 < k → 1 ≤ name ∧
        p0 = dc3Char S (r0.getD (k - 1) 0) ∧
        p1 = dc3Char S (r0.getD (k - 1) 0 + 1) ∧
        p2 = dc3Char S (r0.getD (k - 1) 0 + 2) ∧
        s12.getD (dc3ToCompact N (r0.getD (k - 1) 0)) 0 = name) →
      (∀ t < k, 1 ≤ s12.getD (dc3ToCompact N (r0.getD t 0)) 0 ∧
        s12.getD (dc3ToCompact N (r0.getD t 0)) 0 ≤ name) →
      (∀ t1 t2, t1 < t2 → t2 < k →
        (dc3TripleEq S (r0.getD t1 0) (r0.getD t2 0) →
          s12.getD (dc3ToCompact N (r0.getD t1 0)) 0 =
            s12.getD (dc3ToCompact N (r0.getD t2 0)) 0) ∧
        (dc3TripleLt S (r0.getD t1 0) (r0.getD t2 0) →
          s12.getD (dc3ToCompact N (r0.getD t1 0)) 0 <
            s12.getD (dc3ToCompact N (r0.getD t2 0)) 0)) →
      (name = k → ∀ t < k, s12.getD (dc3ToCompact N (r0.getD t 0)) 0 = t + 1) →
      let res := (nameTriplesAux S r0 N k fuel name p0 p1 p2 s12).ret
      res.1.size = dc3N12 N ∧
      res.2 ≤ dc3N12 N ∧
      (nameTriplesAux S r0 N k fuel name p0 p1 p2 s12).time ≤ 5 * fuel ∧
      (∀ t < dc3N12 N, 1 ≤ res.1.getD (dc3ToCompact N (r0.getD t 0)) 0 ∧
        res.1.getD (dc3ToCompact N (r0.getD t 0)) 0 ≤ res.2) ∧
      (∀ t1 t2, t1 < t2 → t2 < dc3N12 N →
        (dc3TripleEq S (r0.getD t1 0) (r0.getD t2 0) →
          res.1.getD (dc3ToCompact N (r0.getD t1 0)) 0 =
            res.1.getD (dc3ToCompact N (r0.getD t2 0)) 0) ∧
        (dc3TripleLt S (r0.getD t1 0) (r0.getD t2 0) →
          res.1.getD (dc3ToCompact N (r0.getD t1 0)) 0 <
            res.1.getD (dc3ToCompact N (r0.getD t2 0)) 0)) ∧
      (res.2 = dc3N12 N → ∀ t < dc3N12 N,
        res.1.getD (dc3ToCompact N (r0.getD t 0)) 0 = t + 1) := by
  have hcomp_inj : ∀ a b, a < dc3N12 N → b < dc3N12 N → a ≠ b →
      dc3ToCompact N (r0.getD a 0) ≠ dc3ToCompact N (r0.getD b 0) := by
    intro a b ha hb hab heq
    have horig := congrArg (dc3ToOrig N) heq
    rw [(hr0_mem a ha).2, (hr0_mem b hb).2] at horig
    have ha' : a < r0.toList.length := by simpa [hr0_sz] using ha
    have hb' : b < r0.toList.length := by simpa [hr0_sz] using hb
    have hget : r0.toList[a] = r0.toList[b] := by
      have h1 : r0.getD a 0 = r0.toList[a] := by simp [Array.getD, show a < r0.size by omega]
      have h2 : r0.getD b 0 = r0.toList[b] := by simp [Array.getD, show b < r0.size by omega]
      rw [← h1, ← h2, horig]
    exact hab (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hr0_nodup)
      (a₁ := ⟨a, ha'⟩) (a₂ := ⟨b, hb'⟩) hget))
  intro fuel
  induction fuel with
  | zero =>
    intro k name p0 p1 p2 s12 hkf hs12 hnm _ hbd hord hfull
    have hk : k = dc3N12 N := by omega
    subst hk
    simp only [nameTriplesAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hs12, hnm, Nat.zero_le _, hbd, hord, hfull⟩
  | succ fuel ih =>
    intro k name p0 p1 p2 s12 hkf hs12 hnm hprev hbd hord hfull
    unfold nameTriplesAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
    have hk : k < dc3N12 N := by omega
    set i := r0.getD k 0
    set c0 := dc3Char S i
    set c1 := dc3Char S (i + 1)
    set c2 := dc3Char S (i + 2)
    have hc0 : S.getD i 0 = c0 := rfl
    have hc1 : S.getD (i + 1) 0 = c1 := rfl
    have hc2 : S.getD (i + 2) 0 = c2 := rfl
    set diff : Bool := (decide (k = 0) || c0 != p0 || c1 != p1 || c2 != p2)
    set name' : ℕ := if diff = true then name + 1 else name
    set s12' : Array ℕ := s12.setIfInBounds (dc3ToCompact N i) name'
    have hcomp_lt : dc3ToCompact N i < dc3N12 N := (hr0_mem k hk).1
    have hset_k : s12'.getD (dc3ToCompact N i) 0 = name' :=
      dc3ArrGetD_set_eq s12 (dc3ToCompact N i) name' (by omega)
    have hset_old : ∀ t < k, s12'.getD (dc3ToCompact N (r0.getD t 0)) 0 =
        s12.getD (dc3ToCompact N (r0.getD t 0)) 0 := by
      intro t ht
      exact dc3ArrGetD_set_ne s12 (dc3ToCompact N i) (dc3ToCompact N (r0.getD t 0)) name'
        (hcomp_inj t k (by omega) hk (by omega))
    have hdiff_eq : 0 < k → (diff = false ↔ dc3TripleEq S (r0.getD (k - 1) 0) i) := by
      intro hkpos
      obtain ⟨_, hp0, hp1, hp2, _⟩ := hprev hkpos
      dsimp only [diff, c0, c1, c2]
      rw [dc3TripleEq_iff]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
      rw [hp0, hp1, hp2]
      constructor
      · rintro ⟨⟨⟨_, h0⟩, h1⟩, h2⟩; exact ⟨h0.symm, h1.symm, h2.symm⟩
      · rintro ⟨h0, h1, h2⟩; exact ⟨⟨⟨by omega, h0.symm⟩, h1.symm⟩, h2.symm⟩
    have hnm' : name' ≤ k + 1 := by
      dsimp only [name']; split_ifs <;> omega
    have hnm'_pos : 1 ≤ name' := by
      dsimp only [name']
      by_cases hk0 : k = 0
      · have hdt : diff = true := by dsimp only [diff]; simp [hk0]
        simp [hdt]
      · have := (hprev (by omega)).1
        split_ifs <;> omega
    have hprev' : 0 < k + 1 → 1 ≤ name' ∧
        c0 = dc3Char S (r0.getD (k + 1 - 1) 0) ∧
        c1 = dc3Char S (r0.getD (k + 1 - 1) 0 + 1) ∧
        c2 = dc3Char S (r0.getD (k + 1 - 1) 0 + 2) ∧
        s12'.getD (dc3ToCompact N (r0.getD (k + 1 - 1) 0)) 0 = name' := by
      intro _
      simp only [Nat.add_sub_cancel]
      exact ⟨hnm'_pos, rfl, rfl, rfl, hset_k⟩
    have hbd' : ∀ t < k + 1, 1 ≤ s12'.getD (dc3ToCompact N (r0.getD t 0)) 0 ∧
        s12'.getD (dc3ToCompact N (r0.getD t 0)) 0 ≤ name' := by
      intro t ht
      by_cases htk : t = k
      · subst htk; rw [hset_k]; exact ⟨hnm'_pos, le_rfl⟩
      · rw [hset_old t (by omega)]
        have h1 := hbd t (by omega)
        dsimp only [name'] at *; split_ifs <;> omega
    have hord' : ∀ t1 t2, t1 < t2 → t2 < k + 1 →
        (dc3TripleEq S (r0.getD t1 0) (r0.getD t2 0) →
          s12'.getD (dc3ToCompact N (r0.getD t1 0)) 0 =
            s12'.getD (dc3ToCompact N (r0.getD t2 0)) 0) ∧
        (dc3TripleLt S (r0.getD t1 0) (r0.getD t2 0) →
          s12'.getD (dc3ToCompact N (r0.getD t1 0)) 0 <
            s12'.getD (dc3ToCompact N (r0.getD t2 0)) 0) := by
      intro t1 t2 ht12 ht2
      by_cases h2k : t2 = k
      · subst t2
        rw [hset_old t1 ht12, hset_k]
        have hkpos : 0 < k := by omega
        have hle_prev : dc3TripleLe S (r0.getD (k - 1) 0) i :=
          list_pairwise_getElem_of_getD hr0_pw (by omega) (by omega)
        have hle_t1 : dc3TripleLe S (r0.getD t1 0) (r0.getD (k - 1) 0) := by
          by_cases h1p : t1 = k - 1
          · rw [h1p]; exact Or.inr ⟨rfl, rfl, rfl⟩
          · exact list_pairwise_getElem_of_getD hr0_pw (by omega) (by omega)
        have hprev_val : s12.getD (dc3ToCompact N (r0.getD (k - 1) 0)) 0 = name :=
          (hprev hkpos).2.2.2.2
        cases hdt : diff
        · have heq_prev : dc3TripleEq S (r0.getD (k - 1) 0) i := (hdiff_eq hkpos).mp hdt
          have hnm_eq : name' = name := by dsimp only [name']; simp [hdt]
          rw [hnm_eq]
          constructor
          · intro heq1k
            by_cases h1p : t1 = k - 1
            · rw [h1p, hprev_val]
            · have heq1p : dc3TripleEq S (r0.getD t1 0) (r0.getD (k - 1) 0) :=
                dc3Triple_eq_trans heq1k ⟨heq_prev.1.symm, heq_prev.2.1.symm, heq_prev.2.2.symm⟩
              rw [(hord t1 (k - 1) (by omega) (by omega)).1 heq1p, hprev_val]
          · intro hlt1k
            by_cases h1p : t1 = k - 1
            · rw [h1p] at hlt1k
              exact absurd hlt1k (dc3TripleEq_not_lt heq_prev)
            · have hlt1p : dc3TripleLt S (r0.getD t1 0) (r0.getD (k - 1) 0) :=
                dc3Triple_lt_of_lt_of_eq hlt1k
                  ⟨heq_prev.1.symm, heq_prev.2.1.symm, heq_prev.2.2.symm⟩
              rw [← hprev_val]
              exact (hord t1 (k - 1) (by omega) (by omega)).2 hlt1p
        · have hne_prev : ¬ dc3TripleEq S (r0.getD (k - 1) 0) i := by
            intro h; have := (hdiff_eq hkpos).mpr h; rw [hdt] at this; contradiction
          have hlt_prev : dc3TripleLt S (r0.getD (k - 1) 0) i := by
            rcases hle_prev with h | h
            · exact h
            · exact absurd h hne_prev
          have hnm_eq : name' = name + 1 := by dsimp only [name']; simp [hdt]
          rw [hnm_eq]
          have hlt1k : dc3TripleLt S (r0.getD t1 0) i := dc3Triple_le_lt_trans hle_t1 hlt_prev
          constructor
          · intro heq1k
            exact absurd heq1k (dc3TripleLt_not_eq hlt1k)
          · intro _; have := (hbd t1 ht12).2; omega
      · rw [hset_old t1 (by omega), hset_old t2 (by omega)]
        exact hord t1 t2 ht12 (by omega)
    have hfull' : name' = k + 1 → ∀ t < k + 1,
        s12'.getD (dc3ToCompact N (r0.getD t 0)) 0 = t + 1 := by
      intro hne_eq t ht
      have hnm_k : name = k := by
        dsimp only [name'] at hne_eq; split_ifs at hne_eq <;> omega
      by_cases htk : t = k
      · subst htk; rw [hset_k, hne_eq]
      · rw [hset_old t (by omega)]
        exact hfull hnm_k t (by omega)
    have hsub := ih (k + 1) name' c0 c1 c2 s12' (by omega)
      (by dsimp only [s12']; rw [Array.size_setIfInBounds, hs12])
      hnm' hprev' hbd' hord' hfull'
    dsimp only at hsub
    refine ⟨hsub.1, hsub.2.1, ?_, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩
    have ht_sub := hsub.2.2.1
    change 1 + (1 + (1 + (1 + (1 +
      (nameTriplesAux S r0 N (k + 1) fuel name' c0 c1 c2 s12').time)))) ≤ 5 * (fuel + 1)
    omega

/-! ## Step 4–6: Coordinate mapping, `rank12`, mod-0 extraction, and filtering -/

private def mapToOrigAux (N : ℕ) (a : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | k, fuel + 1, acc => do
    let j ← arrGetT a k
    let acc' ← arrPushT acc (dc3ToOrig N j)
    mapToOrigAux N a (k + 1) fuel acc'

private theorem mapToOrigAux_spec (N : ℕ) (a : Array ℕ) :
    ∀ fuel k (acc : Array ℕ), k + fuel = a.size →
      acc.toList = (a.toList.take k).map (dc3ToOrig N) →
      let res := (mapToOrigAux N a k fuel acc).ret
      res.toList = a.toList.map (dc3ToOrig N) ∧
      (mapToOrigAux N a k fuel acc).time ≤ 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc hkf hacc
    have hk : k = a.size := by omega
    subst hk
    simp only [mapToOrigAux, TimeM.ret_pure, TimeM.time_pure]
    rw [hacc, List.take_of_length_le (by simp)]
    exact ⟨rfl, Nat.zero_le _⟩
  | succ fuel ih =>
    intro k acc hkf hacc
    unfold mapToOrigAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
    have hk : k < a.size := by omega
    have hacc' : (acc.push (dc3ToOrig N (a.getD k 0))).toList =
        (a.toList.take (k + 1)).map (dc3ToOrig N) := by
      rw [Array.toList_push, hacc, List.take_add_one, List.getElem?_eq_getElem (by simpa using hk),
        Option.toList_some, List.map_append, List.map_singleton]
      simp [Array.getD, hk]
    have hsub := ih (k + 1) (acc.push (dc3ToOrig N (a.getD k 0))) (by omega) hacc'
    dsimp only at hsub
    exact ⟨hsub.1, by omega⟩

private def buildRank12Aux (sa12 : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, rk => pure rk
  | r, fuel + 1, rk => do
    let i ← arrGetT sa12 r
    let rk' ← arrSetT rk i (r + 1)
    buildRank12Aux sa12 (r + 1) fuel rk'

private theorem buildRank12Aux_spec (sa12 : Array ℕ) (N : ℕ)
    (hnodup : sa12.toList.Nodup)
    (hle : ∀ r < sa12.size, sa12.getD r 0 ≤ N) :
    ∀ fuel r (rk : Array ℕ), r + fuel = sa12.size → rk.size = N + 3 →
      (∀ t < r, rk.getD (sa12.getD t 0) 0 = t + 1) →
      (∀ p, (∀ t < r, sa12.getD t 0 ≠ p) → rk.getD p 0 = 0) →
      let res := (buildRank12Aux sa12 r fuel rk).ret
      res.size = N + 3 ∧
      (buildRank12Aux sa12 r fuel rk).time ≤ 2 * fuel ∧
      (∀ t < sa12.size, res.getD (sa12.getD t 0) 0 = t + 1) ∧
      (∀ p, p ∉ sa12.toList → res.getD p 0 = 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r rk hrf hrk hset hzero
    have hr : r = sa12.size := by omega
    subst hr
    simp only [buildRank12Aux, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨hrk, Nat.zero_le _, hset, fun p hp => hzero p (fun t ht heq => ?_)⟩
    exact hp (array_mem_iff_exists_getD.mpr ⟨t, ht, heq⟩)
  | succ fuel ih =>
    intro r rk hrf hrk hset hzero
    unfold buildRank12Aux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
    have hr : r < sa12.size := by omega
    set i := sa12.getD r 0
    have hi : i < rk.size := by have := hle r hr; omega
    have hset' : ∀ t < r + 1, (rk.setIfInBounds i (r + 1)).getD (sa12.getD t 0) 0 = t + 1 := by
      intro t ht
      by_cases htr : t = r
      · subst htr; exact dc3ArrGetD_set_eq rk i (t + 1) hi
      · have hne : sa12.getD t 0 ≠ i := by
          intro heq
          have ht' : t < sa12.toList.length := by simp; omega
          have hr' : r < sa12.toList.length := by simpa using hr
          have hget : sa12.toList[t] = sa12.toList[r] := by
            have h1 : sa12.getD t 0 = sa12.toList[t] := by
              simp [Array.getD, show t < sa12.size by omega]
            have h2 : i = sa12.toList[r] := by dsimp only [i]; simp [Array.getD, hr]
            rw [← h1, ← h2, heq]
          exact htr (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
            (a₁ := ⟨t, ht'⟩) (a₂ := ⟨r, hr'⟩) hget))
        rw [dc3ArrGetD_set_ne rk i _ _ hne]
        exact hset t (by omega)
    have hzero' : ∀ p, (∀ t < r + 1, sa12.getD t 0 ≠ p) →
        (rk.setIfInBounds i (r + 1)).getD p 0 = 0 := by
      intro p hp
      have hpi : p ≠ i := Ne.symm (hp r (by omega))
      rw [dc3ArrGetD_set_ne rk i p _ hpi]
      exact hzero p (fun t ht => hp t (by omega))
    have hsub := ih (r + 1) (rk.setIfInBounds i (r + 1)) (by omega)
      (by rw [Array.size_setIfInBounds, hrk]) hset' hzero'
    dsimp only at hsub
    exact ⟨hsub.1, by omega, hsub.2.2⟩

private def pushIfMod1 (acc : Array ℕ) (i : ℕ) : TimeM ℕ (Array ℕ) :=
  if i % 3 = 1 then arrPushT acc (i - 1) else pure acc

private def extractMod0Aux (sa12 : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | r, fuel + 1, acc => do
    let i ← arrGetT sa12 r
    let acc' ← pushIfMod1 acc i
    extractMod0Aux sa12 (r + 1) fuel acc'

private theorem extractMod0Aux_spec (sa12 : Array ℕ) :
    ∀ fuel r (acc : Array ℕ), r + fuel = sa12.size →
      acc.toList = ((sa12.toList.take r).filter (fun i => decide (i % 3 = 1))).map (· - 1) →
      let res := (extractMod0Aux sa12 r fuel acc).ret
      res.toList = (sa12.toList.filter (fun i => decide (i % 3 = 1))).map (· - 1) ∧
      (extractMod0Aux sa12 r fuel acc).time ≤ 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro r acc hrf hacc
    have hr : r = sa12.size := by omega
    subst hr
    simp only [extractMod0Aux, TimeM.ret_pure, TimeM.time_pure]
    rw [hacc, List.take_of_length_le (by simp)]
    exact ⟨rfl, Nat.zero_le _⟩
  | succ fuel ih =>
    intro r acc hrf hacc
    unfold extractMod0Aux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    have hr : r < sa12.size := by omega
    have hp_time : (pushIfMod1 acc (sa12.getD r 0)).time ≤ 1 := by
      unfold pushIfMod1; split_ifs <;> simp [arrPushT_time]
    have hacc' : (pushIfMod1 acc (sa12.getD r 0)).ret.toList =
        ((sa12.toList.take (r + 1)).filter (fun i => decide (i % 3 = 1))).map (· - 1) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hr), Option.toList_some,
        List.filter_append, List.map_append, ← hacc]
      have hget : sa12.toList[r]'(by simpa using hr) = sa12.getD r 0 := by simp [Array.getD, hr]
      rw [hget]
      unfold pushIfMod1
      by_cases hm : sa12.getD r 0 % 3 = 1
      · simp only [hm, ↓reduceIte, arrPushT_ret, Array.toList_push, List.filter_cons,
          decide_true, List.filter_nil, List.map_cons, List.map_nil]
      · simp only [hm, ↓reduceIte, TimeM.ret_pure, List.filter_cons, decide_false,
          Bool.false_eq_true, List.filter_nil, List.map_nil, List.append_nil]
    have hsub := ih (r + 1) (pushIfMod1 acc (sa12.getD r 0)).ret (by omega) hacc'
    dsimp only at hsub
    exact ⟨hsub.1, by omega⟩

private def pushIfLt (N : ℕ) (acc : Array ℕ) (i : ℕ) : TimeM ℕ (Array ℕ) :=
  if i < N then arrPushT acc i else pure acc

private def filterReal12Aux (N : ℕ) (sa12 : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | r, fuel + 1, acc => do
    let i ← arrGetT sa12 r
    let acc' ← pushIfLt N acc i
    filterReal12Aux N sa12 (r + 1) fuel acc'

private theorem filterReal12Aux_spec (N : ℕ) (sa12 : Array ℕ) :
    ∀ fuel r (acc : Array ℕ), r + fuel = sa12.size →
      acc.toList = (sa12.toList.take r).filter (fun i => decide (i < N)) →
      let res := (filterReal12Aux N sa12 r fuel acc).ret
      res.toList = sa12.toList.filter (fun i => decide (i < N)) ∧
      (filterReal12Aux N sa12 r fuel acc).time ≤ 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro r acc hrf hacc
    have hr : r = sa12.size := by omega
    subst hr
    simp only [filterReal12Aux, TimeM.ret_pure, TimeM.time_pure]
    rw [hacc, List.take_of_length_le (by simp)]
    exact ⟨rfl, Nat.zero_le _⟩
  | succ fuel ih =>
    intro r acc hrf hacc
    unfold filterReal12Aux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    have hr : r < sa12.size := by omega
    have hp_time : (pushIfLt N acc (sa12.getD r 0)).time ≤ 1 := by
      unfold pushIfLt; split_ifs <;> simp [arrPushT_time]
    have hacc' : (pushIfLt N acc (sa12.getD r 0)).ret.toList =
        (sa12.toList.take (r + 1)).filter (fun i => decide (i < N)) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hr), Option.toList_some,
        List.filter_append, ← hacc]
      have hget : sa12.toList[r]'(by simpa using hr) = sa12.getD r 0 := by simp [Array.getD, hr]
      rw [hget]
      unfold pushIfLt
      by_cases hlt : sa12.getD r 0 < N
      · simp only [hlt, ↓reduceIte, arrPushT_ret, Array.toList_push, List.filter_cons,
          decide_true, List.filter_nil]
      · simp only [hlt, ↓reduceIte, TimeM.ret_pure, List.filter_cons, decide_false,
          Bool.false_eq_true, List.filter_nil, List.append_nil]
    have hsub := ih (r + 1) (pushIfLt N acc (sa12.getD r 0)).ret (by omega) hacc'
    dsimp only at hsub
    exact ⟨hsub.1, by omega⟩

/-! ## Step 7: Linear merge of sorted `sa12_real` and `sa0` -/

private def mergeStepT (S rank12 sa12 sa0 : Array ℕ) (p q : ℕ) (out : Array ℕ) :
    TimeM ℕ (ℕ × ℕ × Array ℕ) :=
  if p < sa12.size then
    if q < sa0.size then do
      let i ← arrGetT sa12 p
      let j ← arrGetT sa0 q
      let lt ← dc3MergeLtT S rank12 i j
      if lt then do
        let out' ← arrPushT out i
        pure (p + 1, q, out')
      else do
        let out' ← arrPushT out j
        pure (p, q + 1, out')
    else do
      let i ← arrGetT sa12 p
      let out' ← arrPushT out i
      pure (p + 1, q, out')
  else do
    let j ← arrGetT sa0 q
    let out' ← arrPushT out j
    pure (p, q + 1, out')

private def mergeAux (S rank12 sa12 sa0 : Array ℕ) :
    ℕ → ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, _, _, out => pure out
  | fuel + 1, p, q, out => do
    let (p', q', out') ← mergeStepT S rank12 sa12 sa0 p q out
    mergeAux S rank12 sa12 sa0 fuel p' q' out'

private theorem mergeAux_spec (S rank12 sa12 sa0 : Array ℕ)
    (h12_pw : sa12.toList.Pairwise (fun a b => S.toList.drop a < S.toList.drop b))
    (h0_pw : sa0.toList.Pairwise (fun a b => S.toList.drop a < S.toList.drop b))
    (hcmp : ∀ i ∈ sa12.toList, ∀ j ∈ sa0.toList,
      (dc3MergeLt S rank12 i j = true ↔ S.toList.drop i < S.toList.drop j) ∧
      (dc3MergeLt S rank12 i j = false → S.toList.drop j < S.toList.drop i)) :
    ∀ fuel p q (out : Array ℕ),
      p ≤ sa12.size → q ≤ sa0.size →
      fuel = (sa12.size - p) + (sa0.size - q) →
      out.toList.Pairwise (fun a b => S.toList.drop a < S.toList.drop b) →
      (∀ x ∈ out.toList, ∀ y ∈ sa12.toList.drop p, S.toList.drop x < S.toList.drop y) →
      (∀ x ∈ out.toList, ∀ y ∈ sa0.toList.drop q, S.toList.drop x < S.toList.drop y) →
      let res := (mergeAux S rank12 sa12 sa0 fuel p q out).ret
      res.toList.Perm (out.toList ++ sa12.toList.drop p ++ sa0.toList.drop q) ∧
      res.toList.Pairwise (fun a b => S.toList.drop a < S.toList.drop b) ∧
      (mergeAux S rank12 sa12 sa0 fuel p q out).time ≤ 9 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro p q out hp hq hfuel hout _ _
    have hp_eq : p = sa12.size := by omega
    have hq_eq : q = sa0.size := by omega
    subst hp_eq; subst hq_eq
    simp only [mergeAux, TimeM.ret_pure, TimeM.time_pure]
    have hd1 : sa12.toList.drop sa12.size = [] := List.drop_eq_nil_of_le (by simp)
    have hd2 : sa0.toList.drop sa0.size = [] := List.drop_eq_nil_of_le (by simp)
    rw [hd1, hd2, List.append_nil, List.append_nil]
    exact ⟨List.Perm.refl _, hout, Nat.zero_le _⟩
  | succ fuel ih =>
    intro p q out hp hq hfuel hout h12_gt h0_gt
    unfold mergeAux
    simp only [TimeM.ret_bind, TimeM.time_bind]
    by_cases hp_lt : p < sa12.size
    · have hdrop12 : sa12.toList.drop p = sa12.getD p 0 :: sa12.toList.drop (p + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hp_lt)]
        simp [Array.getD, hp_lt]
      have hi_mem : sa12.getD p 0 ∈ sa12.toList :=
        array_mem_iff_exists_getD.mpr ⟨p, hp_lt, rfl⟩
      have hi_lt_tail : ∀ y ∈ sa12.toList.drop (p + 1),
          S.toList.drop (sa12.getD p 0) < S.toList.drop y := by
        have hpw_d : (sa12.toList.drop p).Pairwise _ := h12_pw.drop
        rw [hdrop12] at hpw_d
        exact (List.pairwise_cons.mp hpw_d).1
      by_cases hq_lt : q < sa0.size
      · have hdrop0 : sa0.toList.drop q = sa0.getD q 0 :: sa0.toList.drop (q + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hq_lt)]
          simp [Array.getD, hq_lt]
        have hj_mem : sa0.getD q 0 ∈ sa0.toList :=
          array_mem_iff_exists_getD.mpr ⟨q, hq_lt, rfl⟩
        have hj_lt_tail : ∀ y ∈ sa0.toList.drop (q + 1),
            S.toList.drop (sa0.getD q 0) < S.toList.drop y := by
          have hpw_d : (sa0.toList.drop q).Pairwise _ := h0_pw.drop
          rw [hdrop0] at hpw_d
          exact (List.pairwise_cons.mp hpw_d).1
        have hcmp_ij := hcmp (sa12.getD p 0) hi_mem (sa0.getD q 0) hj_mem
        have hlt_spec := dc3MergeLtT_spec S rank12 (sa12.getD p 0) (sa0.getD q 0)
        unfold mergeStepT
        simp only [hp_lt, hq_lt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl, hlt_spec.1]
        cases hres : dc3MergeLt S rank12 (sa12.getD p 0) (sa0.getD q 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
            arrPushT_ret, arrPushT_time, TimeM.ret_pure, TimeM.time_pure]
          have hji : S.toList.drop (sa0.getD q 0) < S.toList.drop (sa12.getD p 0) :=
            hcmp_ij.2 hres
          have hout' : (out.push (sa0.getD q 0)).toList.Pairwise
              (fun a b => S.toList.drop a < S.toList.drop b) := by
            rw [Array.toList_push, List.pairwise_append]
            refine ⟨hout, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
            simp only [List.mem_singleton] at hy; subst hy
            exact h0_gt x hx _ (by rw [hdrop0]; exact List.mem_cons_self)
          have h12' : ∀ x ∈ (out.push (sa0.getD q 0)).toList, ∀ y ∈ sa12.toList.drop p,
              S.toList.drop x < S.toList.drop y := by
            intro x hx y hy
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact h12_gt x hx y hy
            · rw [hdrop12, List.mem_cons] at hy
              rcases hy with rfl | hy
              · exact hji
              · exact lt_trans hji (hi_lt_tail y hy)
          have h0' : ∀ x ∈ (out.push (sa0.getD q 0)).toList, ∀ y ∈ sa0.toList.drop (q + 1),
              S.toList.drop x < S.toList.drop y := by
            intro x hx y hy
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact h0_gt x hx y (by rw [hdrop0]; exact List.mem_cons_of_mem _ hy)
            · exact hj_lt_tail y hy
          have hsub := ih p (q + 1) (out.push (sa0.getD q 0)) hp (by omega) (by omega)
            hout' h12' h0'
          dsimp only at hsub
          refine ⟨hsub.1.trans ?_, hsub.2.1, ?_⟩
          · rw [Array.toList_push, hdrop0, List.append_assoc, List.append_assoc,
              List.append_assoc, List.singleton_append]
            exact List.Perm.append_left out.toList List.perm_middle.symm
          · have ht := hsub.2.2; have hlt_t := hlt_spec.2; omega
        · simp only [↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
            arrPushT_ret, arrPushT_time, TimeM.ret_pure, TimeM.time_pure]
          have hij : S.toList.drop (sa12.getD p 0) < S.toList.drop (sa0.getD q 0) :=
            hcmp_ij.1.mp hres
          have hout' : (out.push (sa12.getD p 0)).toList.Pairwise
              (fun a b => S.toList.drop a < S.toList.drop b) := by
            rw [Array.toList_push, List.pairwise_append]
            refine ⟨hout, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
            simp only [List.mem_singleton] at hy; subst hy
            exact h12_gt x hx _ (by rw [hdrop12]; exact List.mem_cons_self)
          have h12' : ∀ x ∈ (out.push (sa12.getD p 0)).toList, ∀ y ∈ sa12.toList.drop (p + 1),
              S.toList.drop x < S.toList.drop y := by
            intro x hx y hy
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact h12_gt x hx y (by rw [hdrop12]; exact List.mem_cons_of_mem _ hy)
            · exact hi_lt_tail y hy
          have h0' : ∀ x ∈ (out.push (sa12.getD p 0)).toList, ∀ y ∈ sa0.toList.drop q,
              S.toList.drop x < S.toList.drop y := by
            intro x hx y hy
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact h0_gt x hx y hy
            · rw [hdrop0, List.mem_cons] at hy
              rcases hy with rfl | hy
              · exact hij
              · exact lt_trans hij (hj_lt_tail y hy)
          have hsub := ih (p + 1) q (out.push (sa12.getD p 0)) (by omega) hq (by omega)
            hout' h12' h0'
          dsimp only at hsub
          refine ⟨hsub.1.trans ?_, hsub.2.1, ?_⟩
          · rw [Array.toList_push, hdrop12]
            simp only [List.append_assoc, List.cons_append]
            exact List.Perm.refl _
          · have ht := hsub.2.2; have hlt_t := hlt_spec.2; omega
      · have hq_eq : q = sa0.size := by omega
        have hd0 : sa0.toList.drop q = [] := List.drop_eq_nil_of_le (by simp; omega)
        unfold mergeStepT
        simp only [hp_lt, hq_lt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          arrGetT_ret, arrGetT_time, arrPushT_ret, arrPushT_time,
          TimeM.ret_pure, TimeM.time_pure, show (default : ℕ) = 0 from rfl]
        have hout' : (out.push (sa12.getD p 0)).toList.Pairwise
            (fun a b => S.toList.drop a < S.toList.drop b) := by
          rw [Array.toList_push, List.pairwise_append]
          refine ⟨hout, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy
          exact h12_gt x hx _ (by rw [hdrop12]; exact List.mem_cons_self)
        have h12' : ∀ x ∈ (out.push (sa12.getD p 0)).toList, ∀ y ∈ sa12.toList.drop (p + 1),
            S.toList.drop x < S.toList.drop y := by
          intro x hx y hy
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact h12_gt x hx y (by rw [hdrop12]; exact List.mem_cons_of_mem _ hy)
          · exact hi_lt_tail y hy
        have h0' : ∀ x ∈ (out.push (sa12.getD p 0)).toList, ∀ y ∈ sa0.toList.drop q,
            S.toList.drop x < S.toList.drop y := by
          intro x _ y hy; rw [hd0] at hy; cases hy
        have hsub := ih (p + 1) q (out.push (sa12.getD p 0)) (by omega) hq (by omega)
          hout' h12' h0'
        dsimp only at hsub
        refine ⟨hsub.1.trans ?_, hsub.2.1, ?_⟩
        · rw [Array.toList_push, hdrop12]
          simp only [List.append_assoc, List.cons_append]
          exact List.Perm.refl _
        · have ht := hsub.2.2; omega
    · have hp_eq : p = sa12.size := by omega
      have hq_lt : q < sa0.size := by omega
      have hd12 : sa12.toList.drop p = [] := List.drop_eq_nil_of_le (by simp; omega)
      have hdrop0 : sa0.toList.drop q = sa0.getD q 0 :: sa0.toList.drop (q + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hq_lt)]
        simp [Array.getD, hq_lt]
      have hj_lt_tail : ∀ y ∈ sa0.toList.drop (q + 1),
          S.toList.drop (sa0.getD q 0) < S.toList.drop y := by
        have hpw_d : (sa0.toList.drop q).Pairwise _ := h0_pw.drop
        rw [hdrop0] at hpw_d
        exact (List.pairwise_cons.mp hpw_d).1
      unfold mergeStepT
      simp only [hp_lt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
        arrGetT_ret, arrGetT_time, arrPushT_ret, arrPushT_time,
        TimeM.ret_pure, TimeM.time_pure, show (default : ℕ) = 0 from rfl]
      have hout' : (out.push (sa0.getD q 0)).toList.Pairwise
          (fun a b => S.toList.drop a < S.toList.drop b) := by
        rw [Array.toList_push, List.pairwise_append]
        refine ⟨hout, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy
        exact h0_gt x hx _ (by rw [hdrop0]; exact List.mem_cons_self)
      have h12' : ∀ x ∈ (out.push (sa0.getD q 0)).toList, ∀ y ∈ sa12.toList.drop p,
          S.toList.drop x < S.toList.drop y := by
        intro x _ y hy; rw [hd12] at hy; cases hy
      have h0' : ∀ x ∈ (out.push (sa0.getD q 0)).toList, ∀ y ∈ sa0.toList.drop (q + 1),
          S.toList.drop x < S.toList.drop y := by
        intro x hx y hy
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h0_gt x hx y (by rw [hdrop0]; exact List.mem_cons_of_mem _ hy)
        · exact hj_lt_tail y hy
      have hsub := ih p (q + 1) (out.push (sa0.getD q 0)) hp (by omega) (by omega)
        hout' h12' h0'
      dsimp only at hsub
      refine ⟨hsub.1.trans ?_, hsub.2.1, ?_⟩
      · rw [Array.toList_push, hd12, hdrop0, List.append_nil, List.append_nil,
          List.append_assoc, List.singleton_append]
      · have ht := hsub.2.2; omega

/-! ## Full Recursive Kärkkäinen–Sanders DC3 Algorithm -/

/-- Steps 5–7 of DC3: given the sorted sample positions `sa12`, build `rank12`, sort mod-0
positions via counting sort, filter out any dummy sentinel `N`, and linearly merge. -/
private def dc3AfterSample (S : Array ℕ) (K : ℕ) (sa12 : Array ℕ) : TimeM ℕ (Array ℕ) := do
  let N := S.size
  let rk0 ← arrMkT (N + 3) 0
  let rank12 ← buildRank12Aux sa12 0 sa12.size rk0
  let sa0_pre ← extractMod0Aux sa12 0 sa12.size #[]
  let sa0 ← countingSortT sa0_pre (fun i => arrGetT S i) (K + 1)
  let sa12_real ← filterReal12Aux N sa12 0 sa12.size #[]
  mergeAux S rank12 sa12_real sa0 (sa12_real.size + sa0.size) 0 0 #[]

private theorem dc3AfterSample_time_arith (N K n12 n0 t8 t9 t10 t11 t12a t12b : ℕ)
    (ht8 : t8 ≤ N + 4) (ht9 : t9 ≤ 2 * n12) (ht10 : t10 ≤ 2 * n12)
    (ht11 : t11 ≤ 10 * n0 + 4 * (K + 1) + 3) (ht12a : t12a ≤ 2 * n12) (ht12b : t12b ≤ 9 * N) :
    t8 + (t9 + (t10 + (t11 + (t12a + t12b)))) ≤ 10 * N + 6 * n12 + 10 * n0 + 4 * K + 11 := by
  omega

private theorem dc3AfterSample_spec (S : Array ℕ) (K : ℕ) (sa12 : Array ℕ)
    (hpos : ∀ k < S.size, 1 ≤ S.getD k 0 ∧ S.getD k 0 ≤ K)
    (hsa12_perm : sa12.toList.Perm ((List.range (dc3N12 S.size)).map (dc3ToOrig S.size)))
    (hsa12_pw : sa12.toList.Pairwise (fun a b => S.toList.drop a < S.toList.drop b)) :
    let sa := (dc3AfterSample S K sa12).ret
    IsSuffixArray S.toList sa.toList ∧
    (dc3AfterSample S K sa12).time ≤
      10 * S.size + 6 * dc3N12 S.size + 10 * dc3N0 S.size + 4 * K + 11 := by
  set N := S.size
  set n0 := dc3N0 N
  set n12 := dc3N12 N
  have hpos1 : ∀ k < N, 1 ≤ S.getD k 0 := fun k hk => (hpos k hk).1
  have hkey0 : ∀ (arr : Array ℕ), ∀ idx < arr.size,
      (arrGetT S (arr.getD idx 0)).ret = dc3Char S (arr.getD idx 0) ∧
      (arrGetT S (arr.getD idx 0)).time ≤ 1 ∧
      dc3Char S (arr.getD idx 0) < K + 1 := by
    intro arr idx _
    refine ⟨arrGetT_ret_eq_dc3Char S _, by simp [arrGetT_time], ?_⟩
    by_cases hlt : arr.getD idx 0 < N
    · have := dc3Char_le_of_getD_le (hpos _ hlt).2; omega
    · rw [dc3Char_eq_zero (by omega)]; omega
  have hsa12_sz : sa12.size = n12 := by
    rw [← Array.length_toList, hsa12_perm.length_eq, List.length_map, List.length_range]
  have hsa12_nodup : sa12.toList.Nodup :=
    hsa12_perm.nodup_iff.mpr (List.nodup_range.map (fun _ _ heq => dc3ToOrig_inj heq))
  have hsa12_mem : ∀ x, x ∈ sa12.toList ↔ x ≤ N ∧ x % 3 ≠ 0 ∧ (x = N → N % 3 = 1) := by
    intro x
    rw [hsa12_perm.mem_iff, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      exact ⟨dc3ToOrig_le hj, dc3ToOrig_mod3_ne_zero, dc3ToOrig_eq_len_imp hj⟩
    · rintro ⟨hle, hmod, hdum⟩
      obtain ⟨hc_lt, hc_orig⟩ := dc3ToOrig_toCompact hle hmod hdum
      exact ⟨dc3ToCompact N x, List.mem_range.mpr hc_lt, hc_orig⟩
  unfold dc3AfterSample
  simp only [TimeM.ret_bind, TimeM.time_bind, arrMkT_ret, arrMkT_time]
  have hrk := buildRank12Aux_spec sa12 N hsa12_nodup
    (fun r hr => (hsa12_mem _ |>.mp (array_mem_iff_exists_getD.mpr ⟨r, hr, rfl⟩)).1)
    sa12.size 0 (Array.replicate (N + 3) 0) (by omega) Array.size_replicate
    (by intro t ht; omega) (by intro p _; simp [Array.getD])
  dsimp only at hrk
  set rank12 := (buildRank12Aux sa12 0 sa12.size (Array.replicate (N + 3) 0)).ret
  have hex := extractMod0Aux_spec sa12 sa12.size 0 #[] (by omega) (by simp)
  dsimp only at hex
  set sa0_pre := (extractMod0Aux sa12 0 sa12.size #[]).ret
  have hsa0_pre_perm : sa0_pre.toList.Perm ((List.range n0).map (3 * ·)) := by
    have hnd1 : sa0_pre.toList.Nodup := by
      rw [hex.1]
      refine (hsa12_nodup.filter _).map_on ?_
      intro a ha b hb heq
      rw [List.mem_filter, decide_eq_true_eq] at ha hb; omega
    have hnd2 : ((List.range n0).map (3 * ·)).Nodup :=
      List.nodup_range.map (fun _ _ h => by omega)
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    rw [hex.1, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.mem_filter, decide_eq_true_eq] at hi
      have hmem := (hsa12_mem i).mp hi.1
      refine ⟨(i - 1) / 3, List.mem_range.mpr ?_, by omega⟩
      exact lt_dc3N0_iff_mul_three_lt.mpr (by omega)
    · rintro ⟨t, ht, rfl⟩
      rw [List.mem_range] at ht
      have h3t : 3 * t < N := lt_dc3N0_iff_mul_three_lt.mp ht
      refine ⟨3 * t + 1, List.mem_filter.mpr ⟨(hsa12_mem _).mpr ?_, by simp⟩, by omega⟩
      omega
  have hsa0_pre_sz : sa0_pre.size = n0 := by
    rw [← Array.length_toList, hsa0_pre_perm.length_eq, List.length_map, List.length_range]
  have hsa0_pre_pw : sa0_pre.toList.Pairwise
      (fun a b => S.toList.drop (a + 1) < S.toList.drop (b + 1)) := by
    rw [hex.1, List.pairwise_map]
    have hfilt := hsa12_pw.filter (fun i => decide (i % 3 = 1))
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hlt => ?_) hfilt
    rw [List.mem_filter, decide_eq_true_eq] at ha hb
    rwa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
  have hsa0_spec := countingSortT_spec sa0_pre (fun i => arrGetT S i)
    (fun i => dc3Char S i) (K + 1) 1 (hkey0 sa0_pre)
  dsimp only at hsa0_spec
  set sa0 := (countingSortT sa0_pre (fun i => arrGetT S i) (K + 1)).ret
  have hsa0_perm : sa0.toList.Perm ((List.range n0).map (3 * ·)) :=
    hsa0_spec.2.2.1.trans hsa0_pre_perm
  have hsa0_mem : ∀ x, x ∈ sa0.toList ↔ x < N ∧ x % 3 = 0 := by
    intro x
    rw [hsa0_perm.mem_iff, List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [List.mem_range] at ht
      have h3t : 3 * t < N := lt_dc3N0_iff_mul_three_lt.mp ht
      omega
    · rintro ⟨hx, hm⟩
      refine ⟨x / 3, List.mem_range.mpr ?_, by omega⟩
      exact lt_dc3N0_iff_mul_three_lt.mpr (by omega)
  have hsa0_pw : sa0.toList.Pairwise (fun a b => S.toList.drop a < S.toList.drop b) := by
    have hpw := hsa0_spec.2.2.2.2 _ hsa0_pre_pw
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) hpw
    have haN : a < N := ((hsa0_mem a).mp ha).1
    have hbN : b < N := ((hsa0_mem b).mp hb).1
    rw [drop_lt_drop_one_step hpos1 a b]
    rcases h with hlt | ⟨heq, hdrop⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, haN, hbN, hdrop⟩
  have hf12 := filterReal12Aux_spec N sa12 sa12.size 0 #[] (by omega) (by simp)
  dsimp only at hf12
  set sa12_real := (filterReal12Aux N sa12 0 sa12.size #[]).ret
  have hsa12r_mem : ∀ x, x ∈ sa12_real.toList ↔ x < N ∧ x % 3 ≠ 0 := by
    intro x
    rw [hf12.1, List.mem_filter, decide_eq_true_eq, hsa12_mem]
    constructor
    · rintro ⟨⟨_, hm, _⟩, hlt⟩; exact ⟨hlt, hm⟩
    · rintro ⟨hlt, hm⟩; exact ⟨⟨by omega, hm, by omega⟩, hlt⟩
  have hsa12r_pw : sa12_real.toList.Pairwise
      (fun a b => S.toList.drop a < S.toList.drop b) := by
    rw [hf12.1]; exact hsa12_pw.filter _
  have happ_perm : (sa12_real.toList ++ sa0.toList).Perm (List.range N) := by
    have hnd1 : sa12_real.toList.Nodup := by rw [hf12.1]; exact hsa12_nodup.filter _
    have hnd2 : sa0.toList.Nodup :=
      hsa0_perm.nodup_iff.mpr (List.nodup_range.map (fun _ _ h => by omega))
    have hdisj : ∀ a ∈ sa12_real.toList, ∀ b ∈ sa0.toList, a ≠ b := by
      intro a ha b hb heq; subst heq
      exact ((hsa12r_mem a).mp ha).2 ((hsa0_mem a).mp hb).2
    rw [List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨hnd1, hnd2, hdisj⟩) List.nodup_range]
    intro x
    rw [List.mem_append, hsa12r_mem, hsa0_mem, List.mem_range]
    by_cases hm : x % 3 = 0 <;> simp [hm]
  have htot_sz : sa12_real.size + sa0.size = N := by
    have hlen := happ_perm.length_eq
    simp only [List.length_append, List.length_range, Array.length_toList] at hlen
    exact hlen
  have hrk_cmp : ∀ p q, p ≤ N → q ≤ N → p % 3 ≠ 0 → q % 3 ≠ 0 →
      (p = N → N % 3 = 1) → (q = N → N % 3 = 1) →
      (rank12.getD p 0 < rank12.getD q 0 ↔ S.toList.drop p < S.toList.drop q) := by
    intro p q hp hq hpm hqm hpd hqd
    obtain ⟨rp, hrp, hrpe⟩ := array_mem_iff_exists_getD.mp ((hsa12_mem p).mpr ⟨hp, hpm, hpd⟩)
    obtain ⟨rq, hrq, hrqe⟩ := array_mem_iff_exists_getD.mp ((hsa12_mem q).mpr ⟨hq, hqm, hqd⟩)
    have h1 : rank12.getD p 0 = rp + 1 := by rw [← hrpe]; exact hrk.2.2.1 rp hrp
    have h2 : rank12.getD q 0 = rq + 1 := by rw [← hrqe]; exact hrk.2.2.1 rq hrq
    rw [h1, h2]
    rcases lt_trichotomy rp rq with hlt | heq | hgt
    · have hd := list_pairwise_getElem_of_getD hsa12_pw hlt hrq
      rw [hrpe, hrqe] at hd; exact ⟨fun _ => hd, fun _ => by omega⟩
    · subst heq
      have hpq : p = q := by rw [← hrpe, hrqe]
      subst hpq; exact ⟨fun h => by omega, fun h => absurd h (lt_irrefl _)⟩
    · have hd := list_pairwise_getElem_of_getD hsa12_pw hgt hrp
      rw [hrpe, hrqe] at hd
      exact ⟨fun h => by omega, fun h => absurd (lt_trans h hd) (lt_irrefl _)⟩
  have hrk_oob : ∀ p ≥ N, (p = N → N % 3 ≠ 1) → rank12.getD p 0 = 0 := by
    intro p hp hnd
    apply hrk.2.2.2; intro hmem
    have hm := (hsa12_mem p).mp hmem
    have hpN : p = N := by omega
    exact hnd hpN (hm.2.2 hpN)
  have hrk_pos : ∀ p < N, p % 3 ≠ 0 → 1 ≤ rank12.getD p 0 := by
    intro p hp hpm
    obtain ⟨rp, hrp, hrpe⟩ :=
      array_mem_iff_exists_getD.mp ((hsa12_mem p).mpr ⟨by omega, hpm, by omega⟩)
    rw [← hrpe, hrk.2.2.1 rp hrp]; omega
  have hcmp_merge : ∀ i ∈ sa12_real.toList, ∀ j ∈ sa0.toList,
      (dc3MergeLt S rank12 i j = true ↔ S.toList.drop i < S.toList.drop j) ∧
      (dc3MergeLt S rank12 i j = false → S.toList.drop j < S.toList.drop i) := by
    intro i hi j hj
    obtain ⟨hiN, him⟩ := (hsa12r_mem i).mp hi
    obtain ⟨hjN, hjm⟩ := (hsa0_mem j).mp hj
    have hiff := dc3MergeLt_iff hpos1 hrk_cmp hrk_oob hrk_pos hiN hjN him hjm
    refine ⟨hiff, fun hf => ?_⟩
    rcases lt_trichotomy (S.toList.drop i) (S.toList.drop j) with h | heq | h
    · rw [hiff.mpr h] at hf; contradiction
    · exfalso; have := congrArg List.length heq; simp at this; omega
    · exact h
  have hmg := mergeAux_spec S rank12 sa12_real sa0 hsa12r_pw hsa0_pw hcmp_merge
    (sa12_real.size + sa0.size) 0 0 #[] (Nat.zero_le _) (Nat.zero_le _) (by omega)
    List.Pairwise.nil (by simp) (by simp)
  dsimp only at hmg
  refine ⟨⟨?_, hmg.2.1⟩, ?_⟩
  · have hpm := hmg.1
    simp only [List.nil_append, List.drop_zero] at hpm
    rw [Array.length_toList]; exact hpm.trans happ_perm
  · exact dc3AfterSample_time_arith N K n12 n0 _ _ _ _ _ _ le_rfl
      (by have := hrk.2.1; dsimp only [N] at this ⊢; omega) (by have := hex.2; omega)
      (by have := hsa0_spec.2.1; rw [hsa0_pre_sz] at this; omega)
      (by have := hf12.2; dsimp only [N] at this ⊢; omega) (by have := hmg.2.2; omega)

/-- Steps 1–3 of DC3: build sample indices, 3-pass LSD radix sort triples, and assign dense
lexicographic names `(r0, s12, maxName)`. -/
private def dc3PrepareSample (S : Array ℕ) (K : ℕ) : TimeM ℕ (Array ℕ × Array ℕ × ℕ) := do
  let N := S.size
  let n12 := dc3N12 N
  let idxs12 ← buildSampleIdxsAux N 0 n12 #[]
  let r2 ← countingSortT idxs12 (fun i => arrGetT S (i + 2)) (K + 1)
  let r1 ← countingSortT r2 (fun i => arrGetT S (i + 1)) (K + 1)
  let r0 ← countingSortT r1 (fun i => arrGetT S i) (K + 1)
  let s12_0 ← arrMkT n12 0
  let (s12, maxName) ← nameTriplesAux S r0 N 0 n12 0 0 0 0 s12_0
  pure (r0, s12, maxName)

private theorem dc3PrepareSample_time_arith (n12 K t1 t2 t3 t4 t5 t6 : ℕ)
    (ht1 : t1 ≤ n12)
    (ht2 : t2 ≤ 10 * n12 + 4 * (K + 1) + 3)
    (ht3 : t3 ≤ 10 * n12 + 4 * (K + 1) + 3)
    (ht4 : t4 ≤ 10 * n12 + 4 * (K + 1) + 3)
    (ht5 : t5 ≤ n12 + 1)
    (ht6 : t6 ≤ 5 * n12) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0))))) ≤ 37 * n12 + 12 * K + 22 := by
  omega

private theorem dc3PrepareSample_spec (S : Array ℕ) (K : ℕ)
    (hpos : ∀ k < S.size, 1 ≤ S.getD k 0 ∧ S.getD k 0 ≤ K) :
    let res := (dc3PrepareSample S K).ret
    let r0 := res.1
    let s12 := res.2.1
    let maxName := res.2.2
    let n12 := dc3N12 S.size
    (dc3PrepareSample S K).time ≤ 37 * n12 + 12 * K + 22 ∧
    r0.toList.Perm ((List.range n12).map (dc3ToOrig S.size)) ∧
    s12.size = n12 ∧
    maxName ≤ n12 ∧
    (∀ j < n12, 1 ≤ s12.getD j 0 ∧ s12.getD j 0 ≤ maxName) ∧
    (∀ j1 < n12, ∀ j2 < n12,
      (s12.getD j1 0 < s12.getD j2 0 ↔
        dc3TripleLt S (dc3ToOrig S.size j1) (dc3ToOrig S.size j2)) ∧
      (s12.getD j1 0 = s12.getD j2 0 ↔
        dc3TripleEq S (dc3ToOrig S.size j1) (dc3ToOrig S.size j2))) ∧
    (maxName = n12 → r0.toList.Pairwise (fun a b => S.toList.drop a < S.toList.drop b)) := by
  set N := S.size
  set n12 := dc3N12 N
  have hpos1 : ∀ k < N, 1 ≤ S.getD k 0 := fun k hk => (hpos k hk).1
  unfold dc3PrepareSample
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
    arrMkT_ret, arrMkT_time]
  have h1 := buildSampleIdxsAux_spec N n12 0 #[] rfl
  dsimp only at h1; rw [Nat.zero_add] at h1
  set idxs12 := (buildSampleIdxsAux N 0 n12 #[]).ret
  have hidxs_sz : idxs12.size = n12 := by
    rw [← Array.length_toList, h1.1, List.length_map, List.length_range]
  have hidxs_nodup : idxs12.toList.Nodup := by
    rw [h1.1]; exact List.nodup_range.map (fun _ _ heq => dc3ToOrig_inj heq)
  have hkey_dc3 : ∀ (off : ℕ) (arr : Array ℕ), ∀ idx < arr.size,
      (arrGetT S (arr.getD idx 0 + off)).ret = dc3Char S (arr.getD idx 0 + off) ∧
      (arrGetT S (arr.getD idx 0 + off)).time ≤ 1 ∧
      dc3Char S (arr.getD idx 0 + off) < K + 1 := by
    intro off arr idx _
    refine ⟨arrGetT_ret_eq_dc3Char S _, by simp [arrGetT_time], ?_⟩
    by_cases hlt : arr.getD idx 0 + off < N
    · have := dc3Char_le_of_getD_le (hpos _ hlt).2; omega
    · rw [dc3Char_eq_zero (by omega)]; omega
  have hkey0 : ∀ (arr : Array ℕ), ∀ idx < arr.size,
      (arrGetT S (arr.getD idx 0)).ret = dc3Char S (arr.getD idx 0) ∧
      (arrGetT S (arr.getD idx 0)).time ≤ 1 ∧ dc3Char S (arr.getD idx 0) < K + 1 := by
    intro arr idx hi; simpa using hkey_dc3 0 arr idx hi
  have hr2 := countingSortT_spec idxs12 (fun i => arrGetT S (i + 2))
    (fun i => dc3Char S (i + 2)) (K + 1) 1 (hkey_dc3 2 idxs12)
  dsimp only at hr2
  set r2 := (countingSortT idxs12 (fun i => arrGetT S (i + 2)) (K + 1)).ret
  have hr1 := countingSortT_spec r2 (fun i => arrGetT S (i + 1))
    (fun i => dc3Char S (i + 1)) (K + 1) 1 (hkey_dc3 1 r2)
  dsimp only at hr1
  set r1 := (countingSortT r2 (fun i => arrGetT S (i + 1)) (K + 1)).ret
  have hr0 := countingSortT_spec r1 (fun i => arrGetT S i)
    (fun i => dc3Char S i) (K + 1) 1 (hkey0 r1)
  dsimp only at hr0
  set r0 := (countingSortT r1 (fun i => arrGetT S i) (K + 1)).ret
  have hr0_perm : r0.toList.Perm idxs12.toList := hr0.2.2.1.trans (hr1.2.2.1.trans hr2.2.2.1)
  have hr0_sz : r0.size = n12 := by rw [hr0.1, hr1.1, hr2.1, hidxs_sz]
  have hr0_nodup : r0.toList.Nodup := hr0_perm.nodup_iff.mpr hidxs_nodup
  have hr0_pw : r0.toList.Pairwise (dc3TripleLe S) :=
    (hr0.2.2.2.2 _ (hr1.2.2.2.2 _ hr2.2.2.2.1)).imp
      (fun {a b} h => (dc3TripleLe_iff_lex S a b).mp h)
  have hr0_mem : ∀ t < n12,
      dc3ToCompact N (r0.getD t 0) < n12 ∧
      dc3ToOrig N (dc3ToCompact N (r0.getD t 0)) = r0.getD t 0 := by
    intro t ht
    have hmem : r0.getD t 0 ∈ idxs12.toList :=
      hr0_perm.subset (array_mem_iff_exists_getD.mpr ⟨t, by omega, rfl⟩)
    rw [h1.1, List.mem_map] at hmem
    rcases hmem with ⟨j, hj, heq⟩
    rw [List.mem_range] at hj; rw [← heq, dc3ToCompact_toOrig]; exact ⟨hj, rfl⟩
  have hnt := nameTriplesAux_spec S r0 N hr0_sz hr0_nodup hr0_mem hr0_pw
    n12 0 0 0 0 0 (Array.replicate n12 0) (by omega) Array.size_replicate le_rfl
    (by omega) (by intro t ht; omega) (by intro _ _ _ h; omega) (by intro _ t ht; omega)
  dsimp only at hnt
  set nt := (nameTriplesAux S r0 N 0 n12 0 0 0 0 (Array.replicate n12 0)).ret
  set s12 := nt.1
  set maxName := nt.2
  have hfind_r0 : ∀ j < n12, ∃ t < n12, r0.getD t 0 = dc3ToOrig N j := by
    intro j hj
    have hmem : dc3ToOrig N j ∈ r0.toList :=
      hr0_perm.symm.subset (by rw [h1.1, List.mem_map]; exact ⟨j, List.mem_range.mpr hj, rfl⟩)
    obtain ⟨t, ht, heq⟩ := array_mem_iff_exists_getD.mp hmem
    exact ⟨t, by omega, heq⟩
  have hiso : ∀ j1 < n12, ∀ j2 < n12,
      (s12.getD j1 0 < s12.getD j2 0 ↔ dc3TripleLt S (dc3ToOrig N j1) (dc3ToOrig N j2)) ∧
      (s12.getD j1 0 = s12.getD j2 0 ↔ dc3TripleEq S (dc3ToOrig N j1) (dc3ToOrig N j2)) := by
    intro j1 hj1 j2 hj2
    obtain ⟨t1, ht1, hr1e⟩ := hfind_r0 j1 hj1
    obtain ⟨t2, ht2, hr2e⟩ := hfind_r0 j2 hj2
    have h1c : dc3ToCompact N (r0.getD t1 0) = j1 := by rw [hr1e, dc3ToCompact_toOrig]
    have h2c : dc3ToCompact N (r0.getD t2 0) = j2 := by rw [hr2e, dc3ToCompact_toOrig]
    rcases lt_trichotomy t1 t2 with hlt | heq | hgt
    · have hle := list_pairwise_getElem_of_getD hr0_pw hlt (by omega)
      have hord := hnt.2.2.2.2.1 t1 t2 hlt ht2
      rw [h1c, h2c, hr1e, hr2e] at hord; rw [hr1e, hr2e] at hle
      rcases hle with hltT | heqT
      · have hltV := hord.2 hltT
        have hneT : ¬ dc3TripleEq S (dc3ToOrig N j1) (dc3ToOrig N j2) :=
          dc3TripleLt_not_eq hltT
        exact ⟨⟨fun _ => hltT, fun _ => hltV⟩, ⟨fun h => by omega, fun h => absurd h hneT⟩⟩
      · have heqV := hord.1 heqT
        have hnlT : ¬ dc3TripleLt S (dc3ToOrig N j1) (dc3ToOrig N j2) :=
          dc3TripleEq_not_lt heqT
        exact ⟨⟨fun h => by omega, fun h => absurd h hnlT⟩, ⟨fun _ => heqT, fun _ => heqV⟩⟩
    · subst heq
      have hj_eq : j1 = j2 := by rw [← h1c, h2c]
      subst hj_eq
      have hnlT : ¬ dc3TripleLt S (dc3ToOrig N j1) (dc3ToOrig N j1) :=
        dc3TripleLt_irrefl S (dc3ToOrig N j1)
      exact ⟨⟨fun h => by omega, fun h => absurd h hnlT⟩,
        ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩⟩
    · have hle := list_pairwise_getElem_of_getD hr0_pw hgt (by omega)
      have hord := hnt.2.2.2.2.1 t2 t1 hgt ht1
      rw [h1c, h2c, hr1e, hr2e] at hord; rw [hr1e, hr2e] at hle
      rcases hle with hltT | heqT
      · have hltV := hord.2 hltT
        have hnlT : ¬ dc3TripleLt S (dc3ToOrig N j1) (dc3ToOrig N j2) :=
          dc3TripleLt_asymm hltT
        have hneT : ¬ dc3TripleEq S (dc3ToOrig N j1) (dc3ToOrig N j2) :=
          fun h => dc3TripleLt_not_eq hltT ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
        exact ⟨⟨fun h => by omega, fun h => absurd h hnlT⟩,
          ⟨fun h => by omega, fun h => absurd h hneT⟩⟩
      · have heqV := hord.1 heqT
        have heqT' : dc3TripleEq S (dc3ToOrig N j1) (dc3ToOrig N j2) :=
          ⟨heqT.1.symm, heqT.2.1.symm, heqT.2.2.symm⟩
        have hnlT : ¬ dc3TripleLt S (dc3ToOrig N j1) (dc3ToOrig N j2) :=
          dc3TripleEq_not_lt heqT'
        exact ⟨⟨fun h => by omega, fun h => absurd h hnlT⟩,
          ⟨fun _ => heqT', fun _ => heqV.symm⟩⟩
  refine ⟨?_, by rw [← h1.1]; exact hr0_perm, hnt.1, hnt.2.1, ?_, hiso, ?_⟩
  · exact dc3PrepareSample_time_arith n12 K _ _ _ _ _ _ h1.2
      (by have := hr2.2.1; rw [hidxs_sz] at this; omega)
      (by have := hr1.2.1; rw [hr2.1, hidxs_sz] at this; omega)
      (by have := hr0.2.1; rw [hr1.1, hr2.1, hidxs_sz] at this; omega)
      le_rfl hnt.2.2.1
  · intro j hj
    obtain ⟨t, ht, hrt⟩ := hfind_r0 j hj
    have := hnt.2.2.2.1 t ht; rw [hrt, dc3ToCompact_toOrig] at this; exact this
  · intro hmax_eq
    have hfull := hnt.2.2.2.2.2 hmax_eq
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha' : a < n12 := by simpa [hr0_sz] using ha
    have hb' : b < n12 := by simpa [hr0_sz] using hb
    have hga : r0.toList[a] = r0.getD a 0 := by simp [Array.getD, show a < r0.size by omega]
    have hgb : r0.toList[b] = r0.getD b 0 := by simp [Array.getD, show b < r0.size by omega]
    rw [hga, hgb]
    have h1' := hfull a ha'; have h2' := hfull b hb'
    have hltT : dc3TripleLt S (r0.getD a 0) (r0.getD b 0) := by
      have := (hiso (dc3ToCompact N (r0.getD a 0)) (hr0_mem a ha').1
        (dc3ToCompact N (r0.getD b 0)) (hr0_mem b hb').1).1
      rw [(hr0_mem a ha').2, (hr0_mem b hb').2] at this
      exact this.mp (by omega)
    exact (drop_lt_drop_three_step hpos1 _ _).mpr (Or.inl hltT)

private def dc3Aux : ℕ → Array ℕ → ℕ → TimeM ℕ (Array ℕ)
  | 0, S, _ => dc3BaseT S
  | fuel + 1, S, K =>
    if S.size ≤ 3 then dc3BaseT S
    else do
      let (r0, s12, maxName) ← dc3PrepareSample S K
      let sa12 ← (
        if maxName < dc3N12 S.size then do
          let sa12c ← dc3Aux fuel s12 maxName
          mapToOrigAux S.size sa12c 0 sa12c.size #[]
        else
          pure r0)
      dc3AfterSample S K sa12

/-- **Kärkkäinen–Sanders DC3 Suffix Array Construction**: builds the suffix array of `S` (whose
entries lie in `[1, K]`) in $O(|S| + K)$ time. -/
def dc3T (S : Array ℕ) (K : ℕ) : TimeM ℕ (Array ℕ) :=
  dc3Aux S.size S K

private theorem dc3_time_arith (N K n12 n0 tPrep tRec tAfter : ℕ)
    (hN : 4 ≤ N) (h5 : 5 * n12 ≤ 4 * N) (h3 : 3 * n0 ≤ N + 2)
    (h1 : tPrep ≤ 37 * n12 + 12 * K + 22)
    (h2 : tRec ≤ 442 * n12 + 16 * n12 + 3)
    (h3' : tAfter ≤ 10 * N + 6 * n12 + 10 * n0 + 4 * K + 11) :
    tPrep + (tRec + tAfter) ≤ 440 * N + 16 * K + 3 := by
  omega

private theorem dc3Aux_spec :
    ∀ fuel (S : Array ℕ) (K : ℕ),
      S.size ≤ fuel →
      (∀ k < S.size, 1 ≤ S.getD k 0 ∧ S.getD k 0 ≤ K) →
      let sa := (dc3Aux fuel S K).ret
      IsSuffixArray S.toList sa.toList ∧
      (dc3Aux fuel S K).time ≤ 440 * S.size + 16 * K + 3 := by
  intro fuel
  induction fuel with
  | zero =>
    intro S K hsz hpos
    unfold dc3Aux
    have hbase := dc3BaseT_spec (S := S) (by omega) (fun k hk => (hpos k hk).1)
    exact ⟨hbase.1, by omega⟩
  | succ fuel ih =>
    intro S K hsz hpos
    unfold dc3Aux
    by_cases hle3 : S.size ≤ 3
    · simp only [hle3, ↓reduceIte]
      have hbase := dc3BaseT_spec (S := S) hle3 (fun k hk => (hpos k hk).1)
      exact ⟨hbase.1, by omega⟩
    · simp only [hle3, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
      set N := S.size
      have hN : 4 ≤ N := by omega
      set n0 := dc3N0 N
      set n12 := dc3N12 N
      have hn12_lt : n12 < N := dc3N12_lt hN
      have h5n12 : 5 * n12 ≤ 4 * N := dc3N12_five_le_four hN
      have hn0_3 : 3 * n0 ≤ N + 2 := dc3N0_mul_three_le N
      have hprep := dc3PrepareSample_spec S K hpos
      dsimp only at hprep
      set r0 := (dc3PrepareSample S K).ret.1
      set s12 := (dc3PrepareSample S K).ret.2.1
      set maxName := (dc3PrepareSample S K).ret.2.2
      set sa12M : TimeM ℕ (Array ℕ) :=
        if maxName < n12 then do
          let sa12c ← dc3Aux fuel s12 maxName
          mapToOrigAux N sa12c 0 sa12c.size #[]
        else
          pure r0
      have hsa12 : sa12M.ret.toList.Perm ((List.range n12).map (dc3ToOrig N)) ∧
          sa12M.ret.toList.Pairwise (fun a b => S.toList.drop a < S.toList.drop b) ∧
          sa12M.time ≤ 442 * n12 + 16 * n12 + 3 := by
        dsimp only [sa12M]
        by_cases hrec : maxName < n12
        · simp only [hrec, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
          have hs12_sz : s12.size = n12 := hprep.2.2.1
          have hih := ih s12 maxName (by omega) (fun j hj => hprep.2.2.2.2.1 j (by omega))
          dsimp only at hih
          set sa12c := (dc3Aux fuel s12 maxName).ret
          have hsa12c_sz : sa12c.size = n12 := by
            rw [← Array.length_toList, hih.1.1.length_eq, List.length_range, Array.length_toList,
              hs12_sz]
          have hmap := mapToOrigAux_spec N sa12c sa12c.size 0 #[] (by omega) (by simp)
          dsimp only at hmap
          refine ⟨?_, ?_, by have ht1 := hih.2; have ht2 := hmap.2; omega⟩
          · rw [hmap.1]
            have hp := hih.1.1
            rw [Array.length_toList, hs12_sz] at hp
            exact hp.map (dc3ToOrig N)
          · rw [hmap.1, List.pairwise_map]
            have hdrop_iff := dc3_recursive_drop_lt_iff hN (fun k hk => (hpos k hk).1) hs12_sz
              (fun j hj => (hprep.2.2.2.2.1 j (by omega)).1) hprep.2.2.2.2.2.1
            have hmem_lt : ∀ j ∈ sa12c.toList, j < n12 := by
              intro j hj
              have := hih.1.1.subset hj
              rw [List.mem_range, Array.length_toList, hs12_sz] at this; exact this
            exact List.Pairwise.imp_of_mem (fun {j1 j2} hj1 hj2 hlt =>
              (hdrop_iff j1 (hmem_lt j1 hj1) j2 (hmem_lt j2 hj2)).mp hlt) hih.1.2
        · simp only [hrec, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
          have hmax_eq : maxName = n12 := by
            have := hprep.2.2.2.1
            dsimp only [N, n12, maxName] at hrec this ⊢
            omega
          exact ⟨hprep.2.1, hprep.2.2.2.2.2.2 hmax_eq, Nat.zero_le _⟩
      have hafter := dc3AfterSample_spec S K sa12M.ret hpos hsa12.1 hsa12.2.1
      dsimp only at hafter
      exact ⟨hafter.1, dc3_time_arith N K n12 n0 _ _ _ hN h5n12 hn0_3 hprep.1 hsa12.2.2 hafter.2⟩

/-- **Linear-Time DC3 Suffix Array Specification**: for any array `S` with all entries in `[1, K]`,
`dc3T S K` computes the exact suffix array `IsSuffixArray S.toList sa.toList` in
`≤ 440 * S.size + 16 * K + 3` time. -/
theorem dc3T_spec (S : Array ℕ) (K : ℕ)
    (hpos : ∀ k < S.size, 1 ≤ S.getD k 0 ∧ S.getD k 0 ≤ K) :
    let sa := (dc3T S K).ret
    IsSuffixArray S.toList sa.toList ∧
    (dc3T S K).time ≤ 440 * S.size + 16 * K + 3 :=
  dc3Aux_spec S.size S K le_rfl hpos

end

end Papers.arxiv_1901_10722

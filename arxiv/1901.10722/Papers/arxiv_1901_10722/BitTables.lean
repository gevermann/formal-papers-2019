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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1901_10722.Defs

/-!
# Linear-Time Bit Lookup Tables (`lsbTable`, `msbTable`) and Block-Sizing Bounds

Shared $O(n)$-time, $O(n)$-space lookup tables for lowest set bit (`buildLsbTable`),
base-2 floor logarithm (`buildMsbTable`), and RMQ block-sizing inequalities, reused by
`LinearRMQ` and `LevelAncestor`.
-/

public section

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean

/-! ## Parameter sizing (`b`, `M`, `K`) and asymptotic bounds -/

/-- Block size $b = \max(1, \lfloor \log_2(n + 1) / 2 \rfloor)$. -/
def rmqBlockSize (n : ℕ) : ℕ :=
  max 1 (Nat.log 2 (n + 1) / 2)

/-- Number of blocks $M = \lceil n / b \rceil$. -/
def rmqNumBlocks (n : ℕ) : ℕ :=
  (n + rmqBlockSize n - 1) / rmqBlockSize n

/-- Number of sparse-table levels $K = \lfloor \log_2 M \rfloor + 1$. -/
def rmqSparseLevels (n : ℕ) : ℕ :=
  Nat.log 2 (rmqNumBlocks n) + 1

theorem rmqBlockSize_eq (n : ℕ) : rmqBlockSize n = max 1 (Nat.log 2 (n + 1) / 2) := by
  simp only [rmqBlockSize]

theorem rmqNumBlocks_eq (n : ℕ) :
    rmqNumBlocks n = (n + rmqBlockSize n - 1) / rmqBlockSize n := by
  simp only [rmqNumBlocks]

theorem rmqSparseLevels_eq (n : ℕ) :
    rmqSparseLevels n = Nat.log 2 (rmqNumBlocks n) + 1 := by
  simp only [rmqSparseLevels]

theorem rmqBlockSize_pos (n : ℕ) : 1 ≤ rmqBlockSize n :=
  Nat.le_max_left 1 _

theorem two_pow_rmqBlockSize_le (n : ℕ) : 2 ^ rmqBlockSize n ≤ 2 * (n + 1) := by
  unfold rmqBlockSize
  by_cases h : Nat.log 2 (n + 1) / 2 = 0
  · rw [h, Nat.max_eq_left (by omega)]
    omega
  · rw [Nat.max_eq_right (by omega)]
    have h1 : 2 ^ (Nat.log 2 (n + 1) / 2) ≤ 2 ^ Nat.log 2 (n + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)
    have h2 : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
    omega

theorem rmqNumBlocks_le (n : ℕ) : rmqNumBlocks n ≤ n := by
  unfold rmqNumBlocks
  have hb := rmqBlockSize_pos n
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp [rmqBlockSize]
  · have h1 : n + rmqBlockSize n - 1 ≤ n * rmqBlockSize n + (rmqBlockSize n - 1) := by
      have hmul : n ≤ n * rmqBlockSize n := by
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * rmqBlockSize n := Nat.mul_le_mul_left n hb
      omega
    have h2 := Nat.div_le_div_right (c := rmqBlockSize n) h1
    have h3 : (n * rmqBlockSize n + (rmqBlockSize n - 1)) / rmqBlockSize n = n := by
      rw [Nat.mul_comm n (rmqBlockSize n), Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega)]
      omega
    omega

theorem rmqNumBlocks_mul_levels_le (n : ℕ) :
    rmqNumBlocks n * rmqSparseLevels n ≤ 9 * (n + 1) := by
  have hb := rmqBlockSize_pos n
  have hMle := rmqNumBlocks_le n
  by_cases hn4 : n < 4
  · have hlog : Nat.log 2 (rmqNumBlocks n) ≤ 1 := by
      by_cases hM : rmqNumBlocks n < 2
      · have : Nat.log 2 (rmqNumBlocks n) = 0 := by
          cases hM' : rmqNumBlocks n with
          | zero => simp
          | succ m =>
            have : m = 0 := by omega
            subst this; simp
        omega
      · have hle3 : rmqNumBlocks n < 2 ^ 2 := by omega
        have := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hle3
        omega
    unfold rmqSparseLevels
    have h1 : rmqNumBlocks n * (Nat.log 2 (rmqNumBlocks n) + 1) ≤ 3 * 2 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · have hlog2 : 2 ≤ Nat.log 2 (n + 1) :=
      Nat.le_log_of_pow_le (by omega) (show 2 ^ 2 ≤ n + 1 by omega)
    have hb_eq : rmqBlockSize n = Nat.log 2 (n + 1) / 2 := by
      unfold rmqBlockSize; rw [Nat.max_eq_right (by omega)]
    have hlog_le_3b : Nat.log 2 (n + 1) ≤ 3 * rmqBlockSize n := by omega
    have hlogM_le : Nat.log 2 (rmqNumBlocks n) ≤ Nat.log 2 (n + 1) :=
      Nat.log_mono_right (by omega)
    have hK_le : rmqSparseLevels n ≤ 4 * rmqBlockSize n := by
      unfold rmqSparseLevels; omega
    have hM_le : rmqNumBlocks n ≤ n / rmqBlockSize n + 1 := by
      unfold rmqNumBlocks
      have h1 : n + rmqBlockSize n - 1 ≤ n + rmqBlockSize n := by omega
      have h2 := Nat.div_le_div_right (c := rmqBlockSize n) h1
      rw [Nat.add_div_right n hb] at h2
      exact h2
    have hb_le_n : rmqBlockSize n ≤ n := by
      have hlt : Nat.log 2 (n + 1) < n + 1 := Nat.log_lt_self 2 (by omega)
      omega
    have hdiv_mul : (n / rmqBlockSize n) * rmqBlockSize n ≤ n := Nat.div_mul_le_self n _
    calc rmqNumBlocks n * rmqSparseLevels n
        ≤ (n / rmqBlockSize n + 1) * (4 * rmqBlockSize n) := Nat.mul_le_mul hM_le hK_le
      _ = 4 * ((n / rmqBlockSize n) * rmqBlockSize n) + 4 * rmqBlockSize n := by
          rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm (n / rmqBlockSize n) 4,
            Nat.mul_assoc]
      _ ≤ 4 * n + 4 * n := by omega
      _ ≤ 9 * (n + 1) := by omega

/-! ## Precomputed `lsbTable` and `msbTable` -/

/-- Build `lsbTable` of length `sz` storing the lowest set bit index of each `m < sz`. -/
private def buildLsbAux (sz : ℕ) : ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, acc => pure acc
  | fuel + 1, acc => do
    let m := acc.size
    if m = 0 then
      let acc' ← arrPushT acc 0
      buildLsbAux sz fuel acc'
    else if m % 2 = 1 then
      let acc' ← arrPushT acc 0
      buildLsbAux sz fuel acc'
    else
      let prev ← arrGetT acc (m / 2)
      let acc' ← arrPushT acc (prev + 1)
      buildLsbAux sz fuel acc'

/-- Construct `lsbTable` of size `sz` in `O(sz)` time. -/
def buildLsbTable (sz : ℕ) : TimeM ℕ (Array ℕ) :=
  buildLsbAux sz sz #[]

private theorem buildLsbAux_spec (sz fuel : ℕ) (acc : Array ℕ)
    (hinv : ∀ m (hm : m < acc.size), 0 < m →
      Nat.testBit m (acc[m]'hm) = true ∧ ∀ k < acc[m]'hm, Nat.testBit m k = false) :
    let res := (buildLsbAux sz fuel acc).ret
    res.size = acc.size + fuel ∧
    (buildLsbAux sz fuel acc).time ≤ 2 * fuel ∧
    (∀ m (hm : m < res.size), 0 < m →
      Nat.testBit m (res[m]'hm) = true ∧ ∀ k < res[m]'hm, Nat.testBit m k = false) := by
  induction fuel generalizing acc with
  | zero =>
    refine ⟨by simp [buildLsbAux], by simp [buildLsbAux], hinv⟩
  | succ fuel ih =>
    unfold buildLsbAux
    dsimp only
    split_ifs with h0 hodd
    · simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      have hinv' : ∀ m (hm : m < (acc.push 0).size), 0 < m →
          Nat.testBit m ((acc.push 0)[m]'hm) = true ∧
          ∀ k < (acc.push 0)[m]'hm, Nat.testBit m k = false := by
        intro m hm hm0
        rw [Array.size_push] at hm
        omega
      have hsub := ih (acc.push 0) hinv'
      rw [Array.size_push] at hsub
      exact ⟨by omega, by omega, hsub.2.2⟩
    · simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      have hinv' : ∀ m (hm : m < (acc.push 0).size), 0 < m →
          Nat.testBit m ((acc.push 0)[m]'hm) = true ∧
          ∀ k < (acc.push 0)[m]'hm, Nat.testBit m k = false := by
        intro m hm hm0
        rw [Array.size_push] at hm
        by_cases hlt : m < acc.size
        · rw [Array.getElem_push_lt hlt]; exact hinv m hlt hm0
        · have hmeq : m = acc.size := by omega
          subst hmeq
          rw [Array.getElem_push_eq]
          exact ⟨by rw [Nat.testBit_zero]; simp [hodd], fun _ hk => by omega⟩
      have hsub := ih (acc.push 0) hinv'
      rw [Array.size_push] at hsub
      exact ⟨by omega, by omega, hsub.2.2⟩
    · simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
      have hhalf_lt : acc.size / 2 < acc.size := Nat.div_lt_self (by omega) (by omega)
      have hhalf_pos : 0 < acc.size / 2 := by omega
      have hget : acc.getD (acc.size / 2) 0 = acc[acc.size / 2]'hhalf_lt := by
        simp [Array.getD, hhalf_lt]
      have hinv' : ∀ m (hm : m < (acc.push (acc.getD (acc.size / 2) 0 + 1)).size), 0 < m →
          Nat.testBit m ((acc.push (acc.getD (acc.size / 2) 0 + 1))[m]'hm) = true ∧
          ∀ k < (acc.push (acc.getD (acc.size / 2) 0 + 1))[m]'hm, Nat.testBit m k = false := by
        intro m hm hm0
        rw [Array.size_push] at hm
        by_cases hlt : m < acc.size
        · rw [Array.getElem_push_lt hlt]; exact hinv m hlt hm0
        · have hmeq : m = acc.size := by omega
          subst hmeq
          rw [Array.getElem_push_eq, hget]
          have hp := hinv (acc.size / 2) hhalf_lt hhalf_pos
          refine ⟨by rw [Nat.testBit_succ]; exact hp.1, ?_⟩
          intro k hk
          cases k with
          | zero => rw [Nat.testBit_zero]; simp [show acc.size % 2 = 0 by omega]
          | succ k' => rw [Nat.testBit_succ]; exact hp.2 k' (by omega)
      have hsub := ih (acc.push (acc.getD (acc.size / 2) 0 + 1)) hinv'
      rw [Array.size_push] at hsub
      exact ⟨by omega, by omega, hsub.2.2⟩

theorem buildLsbTable_spec (sz : ℕ) :
    let tbl := (buildLsbTable sz).ret
    tbl.size = sz ∧
    (buildLsbTable sz).time ≤ 2 * sz ∧
    ∀ m, m < sz → 0 < m →
      Nat.testBit m (tbl.getD m 0) = true ∧ ∀ k < tbl.getD m 0, Nat.testBit m k = false := by
  have h := buildLsbAux_spec sz sz #[] (fun _ hm => by simp at hm)
  dsimp only at h
  simp only [Array.size_empty, Nat.zero_add] at h
  refine ⟨h.1, h.2.1, fun m hm hm0 => ?_⟩
  have hm' : m < (buildLsbTable sz).ret.size := by rw [buildLsbTable, h.1]; exact hm
  have hget : (buildLsbTable sz).ret.getD m 0 = (buildLsbTable sz).ret[m]'hm' := by
    simp [Array.getD, hm']
  rw [hget]
  exact h.2.2 m hm' hm0

/-- Build `msbTable` of length `m + 1` storing `Nat.log 2 j` for each `j ≤ m`. -/
private def buildMsbAux : ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, acc => pure acc
  | fuel + 1, acc => do
    let j := acc.size
    if j ≤ 1 then
      let acc' ← arrPushT acc 0
      buildMsbAux fuel acc'
    else
      let prev ← arrGetT acc (j / 2)
      let acc' ← arrPushT acc (prev + 1)
      buildMsbAux fuel acc'

/-- Construct `msbTable` of size `m + 1` in `O(m)` time. -/
def buildMsbTable (m : ℕ) : TimeM ℕ (Array ℕ) :=
  buildMsbAux (m + 1) #[]

private theorem buildMsbAux_spec (fuel : ℕ) (acc : Array ℕ)
    (hinv : ∀ j (hj : j < acc.size), acc[j]'hj = Nat.log 2 j) :
    let res := (buildMsbAux fuel acc).ret
    res.size = acc.size + fuel ∧
    (buildMsbAux fuel acc).time ≤ 2 * fuel ∧
    ∀ j (hj : j < res.size), res[j]'hj = Nat.log 2 j := by
  induction fuel generalizing acc with
  | zero => exact ⟨by simp [buildMsbAux], by simp [buildMsbAux], hinv⟩
  | succ fuel ih =>
    unfold buildMsbAux
    dsimp only
    split_ifs with h1
    · simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      have hinv' : ∀ j (hj : j < (acc.push 0).size), (acc.push 0)[j]'hj = Nat.log 2 j := by
        intro j hj
        rw [Array.size_push] at hj
        by_cases hlt : j < acc.size
        · rw [Array.getElem_push_lt hlt]; exact hinv j hlt
        · have hjeq : j = acc.size := by omega
          subst hjeq
          rw [Array.getElem_push_eq]
          have h01 : acc.size = 0 ∨ acc.size = 1 := by omega
          rcases h01 with h0 | h1'
          · simp [h0]
          · simp [h1']
      have hsub := ih (acc.push 0) hinv'
      rw [Array.size_push] at hsub
      exact ⟨by omega, by omega, hsub.2.2⟩
    · simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
      have hhalf_lt : acc.size / 2 < acc.size := Nat.div_lt_self (by omega) (by omega)
      have hget : acc.getD (acc.size / 2) 0 = acc[acc.size / 2]'hhalf_lt := by
        simp [Array.getD, hhalf_lt]
      have hinv' : ∀ j (hj : j < (acc.push (acc.getD (acc.size / 2) 0 + 1)).size),
          (acc.push (acc.getD (acc.size / 2) 0 + 1))[j]'hj = Nat.log 2 j := by
        intro j hj
        rw [Array.size_push] at hj
        by_cases hlt : j < acc.size
        · rw [Array.getElem_push_lt hlt]; exact hinv j hlt
        · have hjeq : j = acc.size := by omega
          subst hjeq
          rw [Array.getElem_push_eq, hget, hinv (acc.size / 2) hhalf_lt]
          have hlog_eq := Nat.log_of_one_lt_of_le (b := 2) (n := acc.size) (by omega) (by omega)
          omega
      have hsub := ih (acc.push (acc.getD (acc.size / 2) 0 + 1)) hinv'
      rw [Array.size_push] at hsub
      exact ⟨by omega, by omega, hsub.2.2⟩

theorem buildMsbTable_spec (m : ℕ) :
    let tbl := (buildMsbTable m).ret
    tbl.size = m + 1 ∧
    (buildMsbTable m).time ≤ 2 * (m + 1) ∧
    ∀ j ≤ m, tbl.getD j 0 = Nat.log 2 j := by
  have h := buildMsbAux_spec (m + 1) #[] (fun j hj => by simp at hj)
  dsimp only at h
  simp only [Array.size_empty, Nat.zero_add] at h
  refine ⟨h.1, h.2.1, fun j hj => ?_⟩
  have hj' : j < (buildMsbTable m).ret.size := by rw [buildMsbTable, h.1]; omega
  have hget : (buildMsbTable m).ret.getD j 0 = (buildMsbTable m).ret[j]'hj' := by
    simp [Array.getD, hj']
  rw [hget]
  exact h.2.2 j hj'

end Papers.arxiv_1901_10722

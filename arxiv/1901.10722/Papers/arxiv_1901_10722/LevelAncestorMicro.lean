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

public import Papers.arxiv_1901_10722.BitTables
import Mathlib.Data.Nat.Bitwise

/-!
# Level Ancestor Micro-Tree Four-Russians Tables

Topological rooted forests (`IsTopoForest`, `kthAnc`), Bender–Farach-Colton (2004) micro-tree
parameter bounds, and $O(N)$-time/$O(N)$-space Four-Russians lookup tables (`buildMicroTable`)
via $2B$-bit Dyck-word tree decoding.
-/

public section

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean

/-! ## Topological rooted forests and `kthAnc` -/

/-- A rooted forest stored as a `parent` array is topological if every vertex `v < parent.size`
satisfies `parent[v] ≤ v` (with `parent[v] = v` denoting a root). -/
@[expose] def IsTopoForest (parent : Array ℕ) : Prop :=
  ∀ v < parent.size, parent.getD v 0 ≤ v

theorem IsTopoForest.le {parent : Array ℕ} (hf : IsTopoForest parent) {v : ℕ}
    (hv : v < parent.size) : parent.getD v 0 ≤ v :=
  hf v hv

/-- The `k`-th ancestor of `v` in `parent` (clamped at any root with `parent[r] = r`). -/
def kthAnc (parent : Array ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v => kthAnc parent k (parent.getD v 0)

theorem kthAnc_zero (parent : Array ℕ) (v : ℕ) : kthAnc parent 0 v = v := by
  simp only [kthAnc]

theorem kthAnc_succ (parent : Array ℕ) (k v : ℕ) :
    kthAnc parent (k + 1) v = kthAnc parent k (parent.getD v 0) := by
  simp only [kthAnc]

theorem kthAnc_add (parent : Array ℕ) (k1 k2 v : ℕ) :
    kthAnc parent (k2 + k1) v = kthAnc parent k1 (kthAnc parent k2 v) := by
  induction k2 generalizing v with
  | zero => simp [kthAnc]
  | succ k2 ih =>
    rw [Nat.succ_add, kthAnc_succ, kthAnc_succ]
    exact ih (parent.getD v 0)

theorem kthAnc_succ_right (parent : Array ℕ) (k v : ℕ) :
    kthAnc parent (k + 1) v = parent.getD (kthAnc parent k v) 0 := by
  rw [kthAnc_add, kthAnc_succ, kthAnc_zero]

theorem kthAnc_le {parent : Array ℕ} (hf : IsTopoForest parent) (k : ℕ) {v : ℕ}
    (hv : v < parent.size) : kthAnc parent k v ≤ v := by
  induction k generalizing v with
  | zero => exact le_rfl
  | succ k ih =>
    rw [kthAnc_succ]
    have hp : parent.getD v 0 ≤ v := hf v hv
    exact (ih (by omega)).trans hp

theorem kthAnc_lt {parent : Array ℕ} (hf : IsTopoForest parent) (k : ℕ) {v : ℕ}
    (hv : v < parent.size) : kthAnc parent k v < parent.size :=
  Nat.lt_of_le_of_lt (kthAnc_le hf k hv) hv

theorem kthAnc_of_root {parent : Array ℕ} {r : ℕ} (hr : parent.getD r 0 = r) (k : ℕ) :
    kthAnc parent k r = r := by
  induction k with
  | zero => exact kthAnc_zero parent r
  | succ k ih => rw [kthAnc_succ, hr, ih]

/-! ## Parameter sizing (`B`, `J`) and asymptotic bounds -/

/-- Micro-tree size threshold $B = \max(1, \lfloor \log_2(N + 1) / 4 \rfloor)$. -/
def laMicroBound (N : ℕ) : ℕ :=
  max 1 (Nat.log 2 (N + 1) / 4)

/-- Number of jump-pointer levels $J = \lfloor \log_2(N + 1) \rfloor + 1$. -/
def laJumpLevels (N : ℕ) : ℕ :=
  Nat.log 2 (N + 1) + 1

theorem laMicroBound_eq (N : ℕ) : laMicroBound N = max 1 (Nat.log 2 (N + 1) / 4) := by
  simp only [laMicroBound]

theorem laJumpLevels_eq (N : ℕ) : laJumpLevels N = Nat.log 2 (N + 1) + 1 := by
  simp only [laJumpLevels]

theorem laMicroBound_pos (N : ℕ) : 1 ≤ laMicroBound N := by
  rw [laMicroBound_eq]; exact Nat.le_max_left 1 _

theorem laJumpLevels_pos (N : ℕ) : 1 ≤ laJumpLevels N := by
  rw [laJumpLevels_eq]; omega

private theorem le_two_pow (b : ℕ) : b ≤ 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega

theorem four_pow_mul_sq_laMicroBound_le (N : ℕ) :
    4 ^ laMicroBound N * (laMicroBound N * laMicroBound N) ≤ 4 * (N + 1) := by
  rw [laMicroBound_eq]
  by_cases h0 : Nat.log 2 (N + 1) / 4 = 0
  · rw [h0, Nat.max_eq_left (by omega)]
    omega
  · rw [Nat.max_eq_right (by omega)]
    set B := Nat.log 2 (N + 1) / 4
    have hB_le_pow : B ≤ 2 ^ B := le_two_pow B
    have hsq : B * B ≤ 2 ^ (2 * B) := by
      calc B * B ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul hB_le_pow hB_le_pow
        _ = 2 ^ (B + B) := (Nat.pow_add 2 B B).symm
        _ = 2 ^ (2 * B) := by rw [Nat.two_mul]
    have h4 : 4 ^ B = 2 ^ (2 * B) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    have hpow4 : 2 ^ (4 * B) ≤ N + 1 := by
      calc 2 ^ (4 * B) ≤ 2 ^ Nat.log 2 (N + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ N + 1 := Nat.pow_log_le_self 2 (by omega)
    calc 4 ^ B * (B * B) = 2 ^ (2 * B) * (B * B) := by rw [h4]
      _ ≤ 2 ^ (2 * B) * 2 ^ (2 * B) := Nat.mul_le_mul_left _ hsq
      _ = 2 ^ (2 * B + 2 * B) := (Nat.pow_add 2 (2 * B) (2 * B)).symm
      _ = 2 ^ (4 * B) := by congr 1; omega
      _ ≤ N + 1 := hpow4
      _ ≤ 4 * (N + 1) := by omega

theorem four_pow_laMicroBound_le (N : ℕ) : 4 ^ laMicroBound N ≤ 4 * (N + 1) := by
  have hB := laMicroBound_pos N
  have h := four_pow_mul_sq_laMicroBound_le N
  have h1 : 1 ≤ laMicroBound N * laMicroBound N := Nat.mul_le_mul hB hB
  calc 4 ^ laMicroBound N = 4 ^ laMicroBound N * 1 := (Nat.mul_one _).symm
    _ ≤ 4 ^ laMicroBound N * (laMicroBound N * laMicroBound N) := Nat.mul_le_mul_left _ h1
    _ ≤ 4 * (N + 1) := h

theorem div_laMicroBound_mul_jumpLevels_le (N : ℕ) :
    (N / laMicroBound N) * laJumpLevels N ≤ 12 * (N + 1) := by
  rw [laMicroBound_eq, laJumpLevels_eq]
  by_cases h16 : N + 1 < 16
  · have hlog : Nat.log 2 (N + 1) ≤ 3 := by
      have : N + 1 < 2 ^ 4 := by omega
      have hlt := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr this
      omega
    have hB : 1 ≤ max 1 (Nat.log 2 (N + 1) / 4) := Nat.le_max_left 1 _
    have hdiv : N / max 1 (Nat.log 2 (N + 1) / 4) ≤ N := Nat.div_le_self N _
    have hmul : (N / max 1 (Nat.log 2 (N + 1) / 4)) * (Nat.log 2 (N + 1) + 1) ≤ N * 4 :=
      Nat.mul_le_mul hdiv (by omega)
    omega
  · have hlog4 : 4 ≤ Nat.log 2 (N + 1) :=
      Nat.le_log_of_pow_le (by omega) (show 2 ^ 4 ≤ N + 1 by omega)
    have hB_eq : max 1 (Nat.log 2 (N + 1) / 4) = Nat.log 2 (N + 1) / 4 :=
      Nat.max_eq_right (by omega)
    rw [hB_eq]
    set B := Nat.log 2 (N + 1) / 4
    have hJ_le : Nat.log 2 (N + 1) + 1 ≤ 8 * B := by omega
    have hdiv_mul : (N / B) * B ≤ N := Nat.div_mul_le_self N B
    calc (N / B) * (Nat.log 2 (N + 1) + 1) ≤ (N / B) * (8 * B) := Nat.mul_le_mul_left _ hJ_le
      _ = 8 * ((N / B) * B) := by rw [← Nat.mul_assoc, Nat.mul_comm (N / B) 8, Nat.mul_assoc]
      _ ≤ 8 * N := Nat.mul_le_mul_left 8 hdiv_mul
      _ ≤ 12 * (N + 1) := by omega

/-! ## $2B$-bit Dyck decoding and Four-Russians micro-tree table -/

/-- Pure step of decoding bit `t` of a Dyck code into `(stk, nextId, par)`. -/
def dyckStep (B code t : ℕ) (st : List ℕ × ℕ × Array ℕ) : List ℕ × ℕ × Array ℕ :=
  let (stk, nextId, par) := st
  if Nat.testBit code t then
    if nextId < B then
      let p := stk.headD nextId
      (nextId :: stk, nextId + 1, par.setIfInBounds nextId p)
    else
      (stk, nextId, par)
  else
    (stk.tail, nextId, par)

/-- Run `dyckStep` for `t = start, ..., start + len - 1`. -/
def dyckRun (B code : ℕ) : ℕ → ℕ → List ℕ × ℕ × Array ℕ → List ℕ × ℕ × Array ℕ
  | _, 0, st => st
  | start, len + 1, st => dyckRun B code (start + 1) len (dyckStep B code start st)

theorem dyckStep_true_lt {B code t nextId : ℕ} {stk : List ℕ} {par : Array ℕ}
    (hbit : Nat.testBit code t = true) (hlt : nextId < B) :
    dyckStep B code t (stk, nextId, par) =
      (nextId :: stk, nextId + 1, par.setIfInBounds nextId (stk.headD nextId)) := by
  simp only [dyckStep, hbit, hlt, ↓reduceIte]

theorem dyckStep_false {B code t nextId : ℕ} {stk : List ℕ} {par : Array ℕ}
    (hbit : Nat.testBit code t = false) :
    dyckStep B code t (stk, nextId, par) = (stk.tail, nextId, par) := by
  simp only [dyckStep, hbit, Bool.false_eq_true, ↓reduceIte]

theorem dyckRun_zero (B code start : ℕ) (st : List ℕ × ℕ × Array ℕ) :
    dyckRun B code start 0 st = st := by
  simp only [dyckRun]

theorem dyckRun_succ (B code start len : ℕ) (st : List ℕ × ℕ × Array ℕ) :
    dyckRun B code start (len + 1) st =
      dyckRun B code (start + 1) len (dyckStep B code start st) := by
  simp only [dyckRun]

theorem dyckRun_add (B code start len1 len2 : ℕ) (st : List ℕ × ℕ × Array ℕ) :
    dyckRun B code start (len1 + len2) st =
      dyckRun B code (start + len1) len2 (dyckRun B code start len1 st) := by
  induction len1 generalizing start st with
  | zero => simp [dyckRun]
  | succ len1 ih =>
    rw [Nat.succ_add, dyckRun_succ, dyckRun_succ, ih (start + 1) (dyckStep B code start st),
      show start + 1 + len1 = start + (len1 + 1) by omega]

theorem dyckRun_congr {B code1 code2 start len : ℕ} (st : List ℕ × ℕ × Array ℕ)
    (hbits : ∀ t, start ≤ t → t < start + len →
      Nat.testBit code1 t = Nat.testBit code2 t) :
    dyckRun B code1 start len st = dyckRun B code2 start len st := by
  induction len generalizing start st with
  | zero => simp [dyckRun]
  | succ len ih =>
    rw [dyckRun_succ, dyckRun_succ]
    have h0 : Nat.testBit code1 start = Nat.testBit code2 start :=
      hbits start le_rfl (by omega)
    have hstep : dyckStep B code1 start st = dyckStep B code2 start st := by
      rcases st with ⟨stk, nextId, par⟩
      simp only [dyckStep, h0]
    rw [hstep]
    exact ih _ (fun t ht1 ht2 => hbits t (by omega) (by omega))

theorem dyckRun_zeros_empty {B code start len nextId : ℕ} {par : Array ℕ}
    (hzeros : ∀ t, start ≤ t → t < start + len → Nat.testBit code t = false) :
    dyckRun B code start len ([], nextId, par) = ([], nextId, par) := by
  induction len generalizing start with
  | zero => simp [dyckRun]
  | succ len ih =>
    rw [dyckRun_succ]
    have h0 : Nat.testBit code start = false := hzeros start le_rfl (by omega)
    have hstep : dyckStep B code start ([], nextId, par) = ([], nextId, par) := by
      simp [dyckStep, h0]
    rw [hstep]
    exact ih (fun t ht1 ht2 => hzeros t (by omega) (by omega))

theorem testBit_add_pow_two_of_lt {code step : ℕ} (hcode : code < 2 ^ step) (t : ℕ) :
    Nat.testBit (code + 2 ^ step) t =
      if t = step then true else Nat.testBit code t := by
  rcases lt_trichotomy t step with hlt | rfl | hgt
  · simp only [show ¬ t = step by omega, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdvd : 2 ^ t ∣ 2 ^ step := Nat.pow_dvd_pow 2 (Nat.le_of_lt hlt)
    have hdiv_eq : (code + 2 ^ step) / 2 ^ t = code / 2 ^ t + 2 ^ (step - t) := by
      have hpow : 2 ^ step = 2 ^ (step - t) * 2 ^ t := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]
    have heven : 2 ^ (step - t) % 2 = 0 := by
      rw [show step - t = (step - t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_mod_left]
    rw [hdiv_eq, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
  · simp only [↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv_eq : (code + 2 ^ t) / 2 ^ t = 1 := by
      rw [Nat.add_div_right code (Nat.two_pow_pos t), Nat.div_eq_of_lt hcode]
    rw [hdiv_eq]; decide
  · simp only [show ¬ t = step by omega, ↓reduceIte]
    have hlt1 : code + 2 ^ step < 2 ^ t := by
      have h2 : 2 ^ (step + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hgt
      rw [Nat.pow_succ, Nat.mul_two] at h2
      omega
    have hlt2 : code < 2 ^ t :=
      Nat.lt_of_lt_of_le hcode (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- Charged Dyck decoder: computes the local `parent` array of length `B` in `O(B)` time. -/
private def decodeMicroParentAux (B code : ℕ) :
    ℕ → ℕ → List ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, _, _, par => pure par
  | t, fuel + 1, stk, nextId, par => do
    let _ ← tick1 ()
    if Nat.testBit code t then
      if nextId < B then
        let p := stk.headD nextId
        let par' ← arrSetT par nextId p
        decodeMicroParentAux B code (t + 1) fuel (nextId :: stk) (nextId + 1) par'
      else
        decodeMicroParentAux B code (t + 1) fuel stk nextId par
    else
      decodeMicroParentAux B code (t + 1) fuel stk.tail nextId par

/-- Decode `code` into a `B`-element local `parent` array in `O(B)` time. -/
def decodeMicroParent (B code : ℕ) : TimeM ℕ (Array ℕ) := do
  let par0 ← arrMkT B 0
  decodeMicroParentAux B code 0 (2 * B) [] 0 par0

private theorem decodeMicroParentAux_spec (B code t fuel : ℕ) (stk : List ℕ)
    (nextId : ℕ) (par : Array ℕ)
    (hsz : par.size = B)
    (hstk : ∀ x ∈ stk, x < nextId)
    (hpar : IsTopoForest par) :
    (decodeMicroParentAux B code t fuel stk nextId par).ret =
      (dyckRun B code t fuel (stk, nextId, par)).2.2 ∧
    (decodeMicroParentAux B code t fuel stk nextId par).time ≤ 2 * fuel ∧
    (decodeMicroParentAux B code t fuel stk nextId par).ret.size = B ∧
    IsTopoForest (decodeMicroParentAux B code t fuel stk nextId par).ret := by
  induction fuel generalizing t stk nextId par with
  | zero =>
    simp only [decodeMicroParentAux, dyckRun_zero, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨trivial, Nat.zero_le _, hsz, hpar⟩
  | succ fuel ih =>
    unfold decodeMicroParentAux
    rw [dyckRun_succ]
    simp only [TimeM.ret_bind, TimeM.time_bind, tick1_time]
    by_cases hb : Nat.testBit code t = true
    · by_cases hlt : nextId < B
      · simp only [hb, ↓reduceIte, hlt, TimeM.ret_bind, TimeM.time_bind,
          arrSetT_ret, arrSetT_time]
        have hstep : dyckStep B code t (stk, nextId, par) =
            (nextId :: stk, nextId + 1, par.setIfInBounds nextId (stk.headD nextId)) := by
          simp [dyckStep, hb, hlt]
        rw [hstep]
        have hp_le : stk.headD nextId ≤ nextId := by
          cases stk with
          | nil => simp
          | cons x xs =>
            simp only [List.headD_cons]
            exact Nat.le_of_lt (hstk x (by simp))
        have hsz' : (par.setIfInBounds nextId (stk.headD nextId)).size = B := by
          rw [Array.size_setIfInBounds, hsz]
        have hpar' : IsTopoForest (par.setIfInBounds nextId (stk.headD nextId)) := by
          intro v hv
          rw [Array.size_setIfInBounds] at hv
          by_cases hveq : v = nextId
          · subst hveq
            have hget : (par.setIfInBounds v (stk.headD v)).getD v 0 = stk.headD v := by
              have hlt' : v < par.size := by omega
              simp [Array.getD, Array.size_setIfInBounds, hlt', Array.getElem_setIfInBounds_self]
            rw [hget]; exact hp_le
          · have hget : (par.setIfInBounds nextId (stk.headD nextId)).getD v 0 =
                par.getD v 0 := by
              simp [Array.getD, Array.size_setIfInBounds, hv,
                Array.getElem_setIfInBounds_ne (h := Ne.symm hveq)]
            rw [hget]; exact hpar v hv
        have hstk' : ∀ x ∈ nextId :: stk, x < nextId + 1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := hstk x hx'; omega
        have hsub := ih (t + 1) (nextId :: stk) (nextId + 1)
          (par.setIfInBounds nextId (stk.headD nextId)) hsz' hstk' hpar'
        exact ⟨hsub.1, by omega, hsub.2.2.1, hsub.2.2.2⟩
      · simp only [hb, ↓reduceIte, hlt]
        have hstep : dyckStep B code t (stk, nextId, par) = (stk, nextId, par) := by
          simp [dyckStep, hb, hlt]
        rw [hstep]
        have hsub := ih (t + 1) stk nextId par hsz hstk hpar
        exact ⟨hsub.1, by omega, hsub.2.2.1, hsub.2.2.2⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hstep : dyckStep B code t (stk, nextId, par) = (stk.tail, nextId, par) := by
        simp [dyckStep, hb]
      rw [hstep]
      have hstk' : ∀ x ∈ stk.tail, x < nextId := fun x hx => hstk x (List.mem_of_mem_tail hx)
      have hsub := ih (t + 1) stk.tail nextId par hsz hstk' hpar
      exact ⟨hsub.1, by omega, hsub.2.2.1, hsub.2.2.2⟩

theorem decodeMicroParent_spec (B code : ℕ) :
    let par := (decodeMicroParent B code).ret
    par = (dyckRun B code 0 (2 * B) ([], 0, Array.replicate B 0)).2.2 ∧
    (decodeMicroParent B code).time ≤ 5 * B + 1 ∧
    par.size = B ∧
    IsTopoForest par := by
  unfold decodeMicroParent
  simp only [TimeM.ret_bind, TimeM.time_bind, arrMkT_ret, arrMkT_time]
  have hbase_sz : (Array.replicate B 0).size = B := Array.size_replicate
  have hbase_f : IsTopoForest (Array.replicate B 0) := by
    intro v _
    simp [Array.getD]
  have h := decodeMicroParentAux_spec B code 0 (2 * B) [] 0 (Array.replicate B 0)
    hbase_sz (fun _ hx => by simp at hx) hbase_f
  exact ⟨h.1, by omega, h.2.2.1, h.2.2.2⟩

/-- Fill `dp[u * B + k] = kthAnc par k u` for fixed `u` and `k = 0 .. B - 1`. -/
private def fillMicroRowAux (B u p : ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, dp => pure dp
  | k, fuel + 1, dp => do
    if k = 0 then
      let dp' ← arrPushT dp u
      fillMicroRowAux B u p (k + 1) fuel dp'
    else
      let anc ← arrGetT dp (p * B + (k - 1))
      let dp' ← arrPushT dp anc
      fillMicroRowAux B u p (k + 1) fuel dp'

/-- Fill `dp` row by row for `u = 0 .. B - 1` in `O(B^2)` time. -/
private def fillMicroDPAux (B : ℕ) (par : Array ℕ) :
    ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, dp => pure dp
  | u, fuel + 1, dp => do
    let p ← arrGetT par u
    let dp' ← fillMicroRowAux B u p 0 B dp
    fillMicroDPAux B par (u + 1) fuel dp'

/-- Build the `B * B` flat LA lookup table for one Dyck code `code`. -/
def buildOneMicroEntry (B code : ℕ) : TimeM ℕ (Array ℕ) := do
  let par ← decodeMicroParent B code
  fillMicroDPAux B par 0 B #[]

private theorem fillMicroRowAux_spec (B u p k fuel : ℕ) (par dp : Array ℕ)
    (hf : IsTopoForest par) (hsz : par.size = B) (hu : u < B)
    (hp : p = par.getD u 0) (hkf : k + fuel = B) (hdp_sz : dp.size = u * B + k)
    (hprev : ∀ u' < u, ∀ j < B, dp.getD (u' * B + j) 0 = kthAnc par j u')
    (hcur : ∀ j < k, dp.getD (u * B + j) 0 = kthAnc par j u) :
    let res := (fillMicroRowAux B u p k fuel dp).ret
    res.size = (u + 1) * B ∧
    (fillMicroRowAux B u p k fuel dp).time ≤ 2 * fuel ∧
    (∀ u' < u, ∀ j < B, res.getD (u' * B + j) 0 = kthAnc par j u') ∧
    (∀ j < B, res.getD (u * B + j) 0 = kthAnc par j u) := by
  induction fuel generalizing k dp with
  | zero =>
    simp only [fillMicroRowAux, TimeM.ret_pure, TimeM.time_pure]
    have hmul : (u + 1) * B = u * B + B := by rw [Nat.add_mul, Nat.one_mul]
    exact ⟨by omega, Nat.zero_le _, hprev, fun j hj => hcur j (by omega)⟩
  | succ fuel ih =>
    unfold fillMicroRowAux
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      have hsz' : (dp.push u).size = u * B + (0 + 1) := by rw [Array.size_push]; omega
      have hprev' : ∀ u' < u, ∀ j < B, (dp.push u).getD (u' * B + j) 0 = kthAnc par j u' := by
        intro u' hu' j hj
        have hlt : u' * B + j < dp.size := by
          have : (u' + 1) * B ≤ u * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hget : (dp.push u).getD (u' * B + j) 0 = dp.getD (u' * B + j) 0 := by
          simp [Array.getD, Array.size_push, hlt, Nat.lt_succ_of_lt hlt, Array.getElem_push_lt]
        rw [hget]; exact hprev u' hu' j hj
      have hcur' : ∀ j < 0 + 1, (dp.push u).getD (u * B + j) 0 = kthAnc par j u := by
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        have heq : u * B + 0 = dp.size := by omega
        rw [heq]
        have hget : (dp.push u).getD dp.size 0 = u := by
          simp [Array.getD, Array.size_push]
        rw [hget, kthAnc_zero]
      have hsub := ih (0 + 1) (dp.push u) (by omega) hsz' hprev' hcur'
      exact ⟨hsub.1, by omega, hsub.2.2.1, hsub.2.2.2⟩
    · simp only [hk0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
        arrGetT_ret, arrGetT_time, arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
      have hp_le : p ≤ u := by rw [hp]; exact hf u (by omega)
      have hanc : dp.getD (p * B + (k - 1)) 0 = kthAnc par k u := by
        rw [show k = (k - 1) + 1 by omega, kthAnc_succ, ← hp]
        rcases eq_or_lt_of_le hp_le with rfl | hplt
        · exact hcur (k - 1) (by omega)
        · exact hprev p hplt (k - 1) (by omega)
      set anc := dp.getD (p * B + (k - 1)) 0
      have hsz' : (dp.push anc).size = u * B + (k + 1) := by rw [Array.size_push]; omega
      have hprev' : ∀ u' < u, ∀ j < B, (dp.push anc).getD (u' * B + j) 0 = kthAnc par j u' := by
        intro u' hu' j hj
        have hlt : u' * B + j < dp.size := by
          have : (u' + 1) * B ≤ u * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hget : (dp.push anc).getD (u' * B + j) 0 = dp.getD (u' * B + j) 0 := by
          simp [Array.getD, Array.size_push, hlt, Nat.lt_succ_of_lt hlt, Array.getElem_push_lt]
        rw [hget]; exact hprev u' hu' j hj
      have hcur' : ∀ j < k + 1, (dp.push anc).getD (u * B + j) 0 = kthAnc par j u := by
        intro j hj
        by_cases hjlt : j < k
        · have hlt : u * B + j < dp.size := by omega
          have hget : (dp.push anc).getD (u * B + j) 0 = dp.getD (u * B + j) 0 := by
            simp [Array.getD, Array.size_push, hlt, Nat.lt_succ_of_lt hlt, Array.getElem_push_lt]
          rw [hget]; exact hcur j hjlt
        · have hjeq : j = k := by omega
          subst j
          have heq : u * B + k = dp.size := by omega
          rw [heq]
          have hget : (dp.push anc).getD dp.size 0 = anc := by
            simp [Array.getD, Array.size_push]
          rw [hget]; exact hanc
      have hsub := ih (k + 1) (dp.push anc) (by omega) hsz' hprev' hcur'
      exact ⟨hsub.1, by omega, hsub.2.2.1, hsub.2.2.2⟩

private theorem fillMicroDPAux_spec (B u fuel : ℕ) (par dp : Array ℕ)
    (hf : IsTopoForest par) (hsz : par.size = B) (huf : u + fuel = B)
    (hdp_sz : dp.size = u * B)
    (hinv : ∀ u' < u, ∀ j < B, dp.getD (u' * B + j) 0 = kthAnc par j u') :
    let res := (fillMicroDPAux B par u fuel dp).ret
    res.size = B * B ∧
    (fillMicroDPAux B par u fuel dp).time ≤ fuel * (2 * B + 2) ∧
    ∀ u' < B, ∀ j < B, res.getD (u' * B + j) 0 = kthAnc par j u' := by
  induction fuel generalizing u dp with
  | zero =>
    simp only [fillMicroDPAux, TimeM.ret_pure, TimeM.time_pure]
    have huB : u = B := by omega
    subst huB
    exact ⟨hdp_sz, Nat.zero_le _, hinv⟩
  | succ fuel ih =>
    unfold fillMicroDPAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    have hrow := fillMicroRowAux_spec B u (par.getD u 0) 0 B par dp hf hsz (by omega) rfl
      (by omega) (by omega) hinv (fun _ hj => by omega)
    dsimp only at hrow
    have hinv' : ∀ u' < u + 1, ∀ j < B,
        (fillMicroRowAux B u (par.getD u 0) 0 B dp).ret.getD (u' * B + j) 0 = kthAnc par j u' := by
      intro u' hu' j hj
      by_cases hlt : u' < u
      · exact hrow.2.2.1 u' hlt j hj
      · have heq : u' = u := by omega
        subst heq; exact hrow.2.2.2 j hj
    have hsub := ih (u + 1) _ (by omega) hrow.1 hinv'
    have hmul : (fuel + 1) * (2 * B + 2) = fuel * (2 * B + 2) + (2 * B + 2) := by
      rw [Nat.add_mul, Nat.one_mul]
    exact ⟨hsub.1, by have := hrow.2.1; have := hsub.2.1; omega, hsub.2.2⟩

theorem buildOneMicroEntry_spec (B code : ℕ) :
    let tbl := (buildOneMicroEntry B code).ret
    let par := (dyckRun B code 0 (2 * B) ([], 0, Array.replicate B 0)).2.2
    tbl.size = B * B ∧
    (buildOneMicroEntry B code).time ≤ 2 * (B * B) + 7 * B + 1 ∧
    ∀ u < B, ∀ k < B, tbl.getD (u * B + k) 0 = kthAnc par k u := by
  unfold buildOneMicroEntry
  simp only [TimeM.ret_bind, TimeM.time_bind]
  have hdec := decodeMicroParent_spec B code
  dsimp only at hdec
  have hdp := fillMicroDPAux_spec B 0 B (decodeMicroParent B code).ret #[]
    hdec.2.2.2 hdec.2.2.1 (by omega) (by simp) (fun _ hu => by omega)
  dsimp only at hdp
  have hmul : B * (2 * B + 2) = 2 * (B * B) + 2 * B := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
  refine ⟨hdp.1, by omega, ?_⟩
  rw [← hdec.1]
  exact hdp.2.2

/-- Build the full Four-Russians micro-tree table for all `code < 4 ^ B`. -/
private def buildMicroTableAux (B : ℕ) : ℕ → Array (Array ℕ) → TimeM ℕ (Array (Array ℕ))
  | 0, acc => pure acc
  | fuel + 1, acc => do
    let entry ← buildOneMicroEntry B acc.size
    let acc' ← arrPushT acc entry
    buildMicroTableAux B fuel acc'

/-- Construct `microTable` of length `4 ^ B` in $O(4^B \cdot B^2) = O(N)$ time and space. -/
def buildMicroTable (B : ℕ) : TimeM ℕ (Array (Array ℕ)) :=
  buildMicroTableAux B (4 ^ B) #[]

theorem buildMicroTable_spec (B : ℕ) (hB : 1 ≤ B) :
    let tbl := (buildMicroTable B).ret
    tbl.size = 4 ^ B ∧
    (buildMicroTable B).time ≤ 11 * (4 ^ B * (B * B)) ∧
    nestedArraySpace tbl ≤ 2 * (4 ^ B * (B * B)) ∧
    ∀ code < 4 ^ B,
      let par := (dyckRun B code 0 (2 * B) ([], 0, Array.replicate B 0)).2.2
      (tbl.getD code #[]).size = B * B ∧
      ∀ u < B, ∀ k < B, (tbl.getD code #[]).getD (u * B + k) 0 = kthAnc par k u := by
  have haux : ∀ fuel (acc : Array (Array ℕ)),
      (∀ c (hc : c < acc.size),
        let par := (dyckRun B c 0 (2 * B) ([], 0, Array.replicate B 0)).2.2
        (acc[c]'hc).size = B * B ∧
        ∀ u < B, ∀ k < B, (acc[c]'hc).getD (u * B + k) 0 = kthAnc par k u) →
      let res := (buildMicroTableAux B fuel acc).ret
      res.size = acc.size + fuel ∧
      (buildMicroTableAux B fuel acc).time ≤ fuel * (2 * (B * B) + 7 * B + 2) ∧
      ∀ c (hc : c < res.size),
        let par := (dyckRun B c 0 (2 * B) ([], 0, Array.replicate B 0)).2.2
        (res[c]'hc).size = B * B ∧
        ∀ u < B, ∀ k < B, (res[c]'hc).getD (u * B + k) 0 = kthAnc par k u := by
    intro fuel
    induction fuel with
    | zero =>
      intro acc hinv
      simp only [buildMicroTableAux, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨by omega, Nat.zero_le _, hinv⟩
    | succ fuel ih =>
      intro acc hinv
      dsimp only
      unfold buildMicroTableAux
      simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      have he := buildOneMicroEntry_spec B acc.size
      dsimp only at he
      have hinv' : ∀ c (hc : c < (acc.push (buildOneMicroEntry B acc.size).ret).size),
          let par := (dyckRun B c 0 (2 * B) ([], 0, Array.replicate B 0)).2.2
          ((acc.push (buildOneMicroEntry B acc.size).ret)[c]'hc).size = B * B ∧
          ∀ u < B, ∀ k < B,
            ((acc.push (buildOneMicroEntry B acc.size).ret)[c]'hc).getD (u * B + k) 0 =
              kthAnc par k u := by
        intro c hc
        rw [Array.size_push] at hc
        by_cases hlt : c < acc.size
        · simpa only [Array.getElem_push_lt hlt] using hinv c hlt
        · have hceq : c = acc.size := by omega
          subst hceq
          simpa only [Array.getElem_push_eq] using ⟨he.1, he.2.2⟩
      have hsub := ih (acc.push (buildOneMicroEntry B acc.size).ret) hinv'
      rw [Array.size_push] at hsub
      have hmul : (fuel + 1) * (2 * (B * B) + 7 * B + 2) =
          fuel * (2 * (B * B) + 7 * B + 2) + (2 * (B * B) + 7 * B + 2) := by
        rw [Nat.add_mul, Nat.one_mul]
      exact ⟨by omega, by omega, hsub.2.2⟩
  unfold buildMicroTable
  have hmain := haux (4 ^ B) #[] (fun _ hc => by simp at hc)
  dsimp only at hmain
  simp only [Array.size_empty, Nat.zero_add] at hmain
  have hsz : (buildMicroTableAux B (4 ^ B) #[]).ret.size = 4 ^ B := hmain.1
  have hB_le_sq : B ≤ B * B := Nat.le_mul_of_pos_right B (by omega)
  have h1_le_sq : 1 ≤ B * B := Nat.mul_le_mul hB hB
  have htime : (buildMicroTableAux B (4 ^ B) #[]).time ≤ 11 * (4 ^ B * (B * B)) := by
    have h1 : 2 * (B * B) + 7 * B + 2 ≤ 11 * (B * B) := by omega
    calc (buildMicroTableAux B (4 ^ B) #[]).time ≤ 4 ^ B * (2 * (B * B) + 7 * B + 2) := hmain.2.1
      _ ≤ 4 ^ B * (11 * (B * B)) := Nat.mul_le_mul_left _ h1
      _ = 11 * (4 ^ B * (B * B)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (4 ^ B) 11, Nat.mul_assoc]
  have hspace :
      nestedArraySpace (buildMicroTableAux B (4 ^ B) #[]).ret ≤ 2 * (4 ^ B * (B * B)) := by
    rw [nestedArraySpace_eq, hsz]
    have hall :
        ∀ x ∈ ((buildMicroTableAux B (4 ^ B) #[]).ret.toList).map Array.size, x = B * B := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨row, hrm, rfl⟩ := hx
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hrm
      exact (hmain.2.2 c (by simpa using hc)).1
    have hlen :
        (((buildMicroTableAux B (4 ^ B) #[]).ret.toList).map Array.size).length = 4 ^ B := by
      rw [List.length_map, Array.length_toList, hsz]
    have hrep : ((buildMicroTableAux B (4 ^ B) #[]).ret.toList).map Array.size =
        List.replicate (4 ^ B) (B * B) :=
      List.eq_replicate_iff.mpr ⟨hlen, hall⟩
    rw [hrep]
    have hsum_rep : ∀ m, (List.replicate m (B * B)).sum = m * (B * B) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]
    rw [hsum_rep]
    have h4le : 4 ^ B ≤ 4 ^ B * (B * B) := by
      calc 4 ^ B = 4 ^ B * 1 := (Nat.mul_one _).symm
        _ ≤ 4 ^ B * (B * B) := Nat.mul_le_mul_left _ h1_le_sq
    omega
  refine ⟨hsz, htime, hspace, fun code hcode => ?_⟩
  have hcode' : code < (buildMicroTableAux B (4 ^ B) #[]).ret.size := by rw [hsz]; exact hcode
  have hget : (buildMicroTableAux B (4 ^ B) #[]).ret.getD code #[] =
      (buildMicroTableAux B (4 ^ B) #[]).ret[code]'hcode' := by
    simp only [Array.getD, hcode', ↓reduceDIte]; rfl
  rw [hget]
  exact hmain.2.2 code hcode'

end Papers.arxiv_1901_10722

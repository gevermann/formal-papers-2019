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
public import Papers.arxiv_1901_10722.BitTables
import Papers.arxiv_1901_10722.BatchedExtTime

/-!
# Word-Packed Bitmask with $O(1)$ Predecessor Queries

Implements a `B`-bit-per-word packed bitmask (`bmInitT`, `bmClearT`, `bmPrevSetT`) backed by
`msbTable` from `BitTables.lean`. When `m = O(log n)` and `B = rmqBlockSize n`, the bitmask fits
in at most `9` words (`numBlocks_le_nine`), supporting $O(1)$ predecessor queries and bit clears
for the bottom-up $\mathcal{R}_i$-tree construction of Lemma 7 (`GroupTreeBuild.lean`).
-/

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean

public section

/-- Bit `j` of a `B`-bit-per-word packed bitmask `bm`. -/
@[expose] def bmBit (bm : Array ℕ) (B j : ℕ) : Bool :=
  decide ((bm.getD (j / B) 0 / 2 ^ (j % B)) % 2 = 1)

/-- Number of set bits in `[0, m)` of packed bitmask `bm`. -/
@[expose] def bmPopCount (bm : Array ℕ) (B m : ℕ) : ℕ :=
  ((List.range m).filter (fun t => bmBit bm B t)).length

private def bmInitAux (m B : ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, acc => pure acc
  | b, fuel + 1, acc => do
    let len := min B (m - b * B)
    let acc' ← arrPushT acc (2 ^ len - 1)
    bmInitAux m B (b + 1) fuel acc'

/-- Initialize a `B`-bit-per-word bitmask with bits `0 .. m - 1` all set to `1`. -/
def bmInitT (m B : ℕ) : TimeM ℕ (Array ℕ) :=
  let nb := (m + B - 1) / B
  bmInitAux m B 0 nb #[]

/-- Clear bit `j` of packed bitmask `bm` (precondition: bit `j` is currently `1`). -/
def bmClearT (bm : Array ℕ) (B j : ℕ) : TimeM ℕ (Array ℕ) := do
  let b := j / B
  let k := j % B
  let w ← arrGetT bm b
  arrSetT bm b (w - 2 ^ k)

private def bmPrevScanAux (msb bm : Array ℕ) (B : ℕ) : ℕ → ℕ → TimeM ℕ ℕ
  | _, 0 => pure 0
  | b, fuel + 1 => do
    let w ← arrGetT bm b
    if w = 0 then
      bmPrevScanAux msb bm B (b - 1) fuel
    else
      let k ← arrGetT msb w
      pure (b * B + k)

/-- Largest index `≤ j` whose bit is `1` in `bm` (precondition: bit `0` is `1`). -/
def bmPrevSetT (msb bm : Array ℕ) (B j : ℕ) : TimeM ℕ ℕ := do
  let b := j / B
  let k := j % B
  let w ← arrGetT bm b
  let masked := w % 2 ^ (k + 1)
  if masked = 0 then
    bmPrevScanAux msb bm B (b - 1) b
  else
    let pos ← arrGetT msb masked
    pure (b * B + pos)

/-- When `m ≤ 2 * Nat.log 2 n + 3` and `B = rmqBlockSize n`, the packed bitmask has `≤ 9` words. -/
theorem numBlocks_le_nine {m n : ℕ} (hm : m ≤ 2 * Nat.log 2 n + 3) :
    (m + rmqBlockSize n - 1) / rmqBlockSize n ≤ 9 := by
  have hB : 1 ≤ rmqBlockSize n := rmqBlockSize_pos n
  have hlog : Nat.log 2 n ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (Nat.le_succ n)
  have hle_B : Nat.log 2 (n + 1) ≤ 2 * rmqBlockSize n + 1 := by
    rw [rmqBlockSize_eq]
    have := Nat.le_max_right 1 (Nat.log 2 (n + 1) / 2)
    omega
  have hnum : m + rmqBlockSize n - 1 ≤ 9 * rmqBlockSize n := by omega
  calc (m + rmqBlockSize n - 1) / rmqBlockSize n
      ≤ (9 * rmqBlockSize n) / rmqBlockSize n := Nat.div_le_div_right hnum
    _ = 9 := Nat.mul_div_cancel 9 hB

private theorem bit_of_pow_sub_one {c k : ℕ} (hk : k < c) :
    ((2 ^ c - 1) / 2 ^ k) % 2 = 1 := by
  have hp_k : 0 < 2 ^ k := Nat.two_pow_pos k
  have hck : 1 ≤ c - k := by omega
  have hpow : 2 ^ c = 2 ^ (c - k) * 2 ^ k := by
    rw [← Nat.pow_add, show c - k + k = c by omega]
  have h2ck : 2 ≤ 2 ^ (c - k) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (c - k) := Nat.pow_le_pow_right (by omega) hck
  have hsplit : 2 ^ c - 1 = (2 ^ k - 1) + 2 ^ k * (2 ^ (c - k) - 1) := by
    rw [hpow, Nat.mul_comm (2 ^ k), Nat.mul_sub_right_distrib, Nat.one_mul]
    have : 2 ^ k ≤ 2 ^ (c - k) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [hsplit, Nat.add_mul_div_left _ _ hp_k, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have heven : 2 ∣ 2 ^ (c - k) := by
    have : c - k = (c - k - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  obtain ⟨q, hq⟩ := heven
  omega

private theorem le_of_bit_one {w k : ℕ} (hset : (w / 2 ^ k) % 2 = 1) : 2 ^ k ≤ w := by
  have hq : 1 ≤ w / 2 ^ k := Nat.pos_of_ne_zero (fun h => by rw [h] at hset; simp at hset)
  have hdm := Nat.div_add_mod w (2 ^ k)
  have hmul : 2 ^ k * 1 ≤ 2 ^ k * (w / 2 ^ k) := Nat.mul_le_mul_left _ hq
  omega

private theorem bit_sub_pow_of_set {w k r : ℕ} (hset : (w / 2 ^ k) % 2 = 1) :
    ((w - 2 ^ k) / 2 ^ r) % 2 = if r = k then 0 else (w / 2 ^ r) % 2 := by
  have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpr : 0 < 2 ^ r := Nat.two_pow_pos r
  have hle : 2 ^ k ≤ w := le_of_bit_one hset
  by_cases hrk : r = k
  · subst hrk
    simp only [↓reduceIte]
    have hq : 1 ≤ w / 2 ^ r := Nat.pos_of_ne_zero (fun h => by rw [h] at hset; simp at hset)
    have hdm := Nat.div_add_mod w (2 ^ r)
    have hrem : w % 2 ^ r < 2 ^ r := Nat.mod_lt w hpr
    have hsplit : w - 2 ^ r = w % 2 ^ r + 2 ^ r * (w / 2 ^ r - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have : 2 ^ r * 1 ≤ 2 ^ r * (w / 2 ^ r) := Nat.mul_le_mul_left _ hq
      omega
    rw [hsplit, Nat.add_mul_div_left _ _ hpr, Nat.div_eq_of_lt hrem, Nat.zero_add]
    omega
  · simp only [hrk, ↓reduceIte]
    rcases Nat.lt_or_gt_of_ne hrk with hlt | hgt
    · have hpow : 2 ^ k = 2 ^ r * 2 ^ (k - r) := by
        rw [← Nat.pow_add, show r + (k - r) = k by omega]
      have hdm := Nat.div_add_mod w (2 ^ r)
      have hrem : w % 2 ^ r < 2 ^ r := Nat.mod_lt w hpr
      have hq_ge : 2 ^ (k - r) ≤ w / 2 ^ r := by
        rw [Nat.le_div_iff_mul_le hpr, Nat.mul_comm, ← hpow]; exact hle
      have hsplit : w - 2 ^ k = w % 2 ^ r + 2 ^ r * (w / 2 ^ r - 2 ^ (k - r)) := by
        rw [Nat.mul_sub_left_distrib, ← hpow]
        have : 2 ^ r * 2 ^ (k - r) ≤ 2 ^ r * (w / 2 ^ r) := Nat.mul_le_mul_left _ hq_ge
        omega
      rw [hsplit, Nat.add_mul_div_left _ _ hpr, Nat.div_eq_of_lt hrem, Nat.zero_add]
      have heven : 2 ∣ 2 ^ (k - r) := by
        have : k - r = (k - r - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      obtain ⟨q, hq⟩ := heven
      omega
    · have hdm := Nat.div_add_mod w (2 ^ r)
      have hrem : w % 2 ^ r < 2 ^ r := Nat.mod_lt w hpr
      have hpow : 2 ^ r = 2 ^ k * 2 ^ (r - k) := by
        rw [← Nat.pow_add, show k + (r - k) = r by omega]
      have heven : 2 ∣ 2 ^ (r - k) := by
        have : r - k = (r - k - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      have hdm' : w = w % 2 ^ r + 2 ^ k * (2 ^ (r - k) * (w / 2 ^ r)) := by
        rw [← Nat.mul_assoc, ← hpow, Nat.add_comm, hdm]
      have hdiv : w / 2 ^ k = (w % 2 ^ r) / 2 ^ k + 2 ^ (r - k) * (w / 2 ^ r) := by
        conv_lhs => rw [hdm']
        rw [Nat.add_mul_div_left _ _ hpk]
      have hrem_bit : ((w % 2 ^ r) / 2 ^ k) % 2 = 1 := by
        rw [hdiv] at hset
        obtain ⟨q, hq⟩ := heven
        rw [hq, Nat.mul_assoc] at hset
        omega
      have hrem_ge : 2 ^ k ≤ w % 2 ^ r := le_of_bit_one hrem_bit
      have hsplit : w - 2 ^ k = (w % 2 ^ r - 2 ^ k) + 2 ^ r * (w / 2 ^ r) := by omega
      rw [hsplit, Nat.add_mul_div_left _ _ hpr, Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem bmInitAux_spec (m B : ℕ) :
    ∀ fuel b (acc : Array ℕ),
      b + fuel = (m + B - 1) / B → acc.size = b →
      (∀ t < b, acc.getD t 0 = 2 ^ (min B (m - t * B)) - 1) →
      let res := (bmInitAux m B b fuel acc).ret
      res.size = (m + B - 1) / B ∧
      (bmInitAux m B b fuel acc).time = fuel ∧
      ∀ t < (m + B - 1) / B, res.getD t 0 = 2 ^ (min B (m - t * B)) - 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro b acc hbf hsz hinv
    have hb : b = (m + B - 1) / B := by omega
    subst hb
    simp only [bmInitAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, trivial, hinv⟩
  | succ fuel ih =>
    intro b acc hbf hsz hinv
    unfold bmInitAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
    have hinv' : ∀ t < b + 1,
        (acc.push (2 ^ min B (m - b * B) - 1)).getD t 0 = 2 ^ min B (m - t * B) - 1 := by
      intro t ht
      by_cases htb : t = b
      · subst htb
        rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega), Option.getD_some]
        simpa only [hsz] using Array.getElem_push_eq (xs := acc)
          (x := 2 ^ min B (m - t * B) - 1)
      · rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by rw [Array.size_push, hsz]; omega), Option.getD_some,
          Array.getElem_push_lt (by omega)]
        have := hinv t (by omega)
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at this
        exact this
    have hsub := ih (b + 1) (acc.push (2 ^ min B (m - b * B) - 1)) (by omega)
      (by rw [Array.size_push, hsz]) hinv'
    exact ⟨hsub.1, by omega, hsub.2.2⟩

/-- Specification of `bmInitT`: builds `(m + B - 1) / B` words with bits `0 .. m - 1` all `1`. -/
theorem bmInitT_spec (m B : ℕ) (hB : 1 ≤ B) :
    let res := (bmInitT m B).ret
    res.size = (m + B - 1) / B ∧
    (bmInitT m B).time = (m + B - 1) / B ∧
    (∀ b < res.size, res.getD b 0 < 2 ^ B) ∧
    (∀ j < m, bmBit res B j = true) ∧
    bmPopCount res B m = m := by
  have h := bmInitAux_spec m B ((m + B - 1) / B) 0 #[] (by omega) rfl (fun _ ht => by omega)
  dsimp only [bmInitT] at h ⊢
  set res := (bmInitAux m B 0 ((m + B - 1) / B) #[]).ret
  have hbd : ∀ b < res.size, res.getD b 0 < 2 ^ B := by
    intro b hb
    rw [h.1] at hb
    rw [h.2.2 b hb]
    have h1 : 2 ^ min B (m - b * B) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (Nat.min_le_left _ _)
    have h2 : 0 < 2 ^ min B (m - b * B) := Nat.two_pow_pos _
    omega
  have hall : ∀ j < m, bmBit res B j = true := by
    intro j hj
    unfold bmBit
    rw [decide_eq_true_eq]
    have hb_lt : j / B < (m + B - 1) / B := by
      have h1 : (j / B + 1) * B ≤ m + B - 1 := by
        have hdm := Nat.div_add_mod j B
        have := Nat.mod_lt j hB
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (j / B) B]
        omega
      have h2 := Nat.div_le_div_right (c := B) h1
      rw [Nat.mul_div_cancel _ hB] at h2
      omega
    rw [h.2.2 (j / B) hb_lt]
    have hdm := Nat.div_add_mod j B
    have hmod : j % B < B := Nat.mod_lt j hB
    have hlt_min : j % B < min B (m - (j / B) * B) := by
      rw [Nat.mul_comm (j / B) B]; omega
    exact bit_of_pow_sub_one hlt_min
  have hpop : bmPopCount res B m = m := by
    unfold bmPopCount
    rw [List.filter_eq_self.mpr (fun j hj => hall j (List.mem_range.mp hj)), List.length_range]
  exact ⟨h.1, h.2.1, hbd, hall, hpop⟩

/-- Specification of `bmClearT`: clears bit `j` in `2` ticks and decrements `bmPopCount` by `1`. -/
theorem bmClearT_spec {bm : Array ℕ} {B m j : ℕ} (hB : 1 ≤ B) (hj_m : j < m)
    (hm_bd : m ≤ bm.size * B) (hbd : ∀ b < bm.size, bm.getD b 0 < 2 ^ B)
    (hset : bmBit bm B j = true) :
    let res := (bmClearT bm B j).ret
    res.size = bm.size ∧
    (bmClearT bm B j).time = 2 ∧
    (∀ b < res.size, res.getD b 0 < 2 ^ B) ∧
    (∀ t < m, bmBit res B t = if t = j then false else bmBit bm B t) ∧
    bmPopCount res B m + 1 = bmPopCount bm B m := by
  have hb_lt : j / B < bm.size := (Nat.div_lt_iff_lt_mul hB).mpr (by omega)
  unfold bmClearT
  simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
    arrSetT_ret, arrSetT_time, show (default : ℕ) = 0 from rfl]
  set res := bm.setIfInBounds (j / B) (bm.getD (j / B) 0 - 2 ^ (j % B))
  have hsz : res.size = bm.size := Array.size_setIfInBounds
  have hbd' : ∀ b < res.size, res.getD b 0 < 2 ^ B := by
    intro b hb
    rw [hsz] at hb
    by_cases hbe : b = j / B
    · subst hbe
      rw [arrGetD_set_eq_s _ _ _ _ hb_lt]
      have hlt := hbd (j / B) hb_lt
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt
    · rw [arrGetD_set_ne_s _ _ _ _ _ hbe]
      exact hbd b hb
  have hbits : ∀ t < m, bmBit res B t = if t = j then false else bmBit bm B t := by
    intro t ht
    unfold bmBit
    by_cases htb : t / B = j / B
    · rw [htb, arrGetD_set_eq_s _ _ _ _ hb_lt]
      unfold bmBit at hset
      rw [decide_eq_true_eq] at hset
      rw [bit_sub_pow_of_set hset]
      by_cases htj : t = j
      · subst htj; simp
      · have hmod_ne : t % B ≠ j % B := by
          intro heq
          have h1 := Nat.div_add_mod t B
          have h2 := Nat.div_add_mod j B
          rw [htb, heq] at h1; omega
        simp only [htj, hmod_ne, ↓reduceIte]
    · rw [arrGetD_set_ne_s _ _ _ _ _ htb]
      have htj : t ≠ j := fun h => htb (by rw [h])
      simp only [htj, ↓reduceIte]
  have hpop : bmPopCount res B m + 1 = bmPopCount bm B m := by
    unfold bmPopCount
    have hsplit : List.range m = List.range j ++ [j] ++ List.range' (j + 1) (m - (j + 1)) := by
      have hm_eq : j + (1 + (m - (j + 1))) = m := by omega
      have h1 := List.range'_append (s := j) (m := 1) (n := m - (j + 1)) (step := 1)
      have h2 := List.range'_append (s := 0) (m := j) (n := 1 + (m - (j + 1))) (step := 1)
      simp only [Nat.zero_add, Nat.one_mul, hm_eq] at h1 h2
      rw [List.range_eq_range', List.range_eq_range', List.append_assoc,
        show [j] = List.range' j 1 from (List.range'_one (s := j)).symm, h1, h2]
    rw [hsplit, List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      List.length_append, List.length_append, List.length_append, List.length_append]
    have hL : (List.range j).filter (fun t => bmBit res B t) =
        (List.range j).filter (fun t => bmBit bm B t) := by
      apply List.filter_congr; intro t ht
      rw [List.mem_range] at ht
      have hne : t ≠ j := by omega
      rw [hbits t (by omega)]; simp only [hne, ↓reduceIte]
    have hR : (List.range' (j + 1) (m - (j + 1))).filter (fun t => bmBit res B t) =
        (List.range' (j + 1) (m - (j + 1))).filter (fun t => bmBit bm B t) := by
      apply List.filter_congr; intro t ht
      rw [List.mem_range'] at ht
      have hne : t ≠ j := by omega
      rw [hbits t (by omega)]; simp only [hne, ↓reduceIte]
    have hM1 : ([j].filter (fun t => bmBit res B t)).length = 0 := by
      simp [hbits j hj_m]
    have hM2 : ([j].filter (fun t => bmBit bm B t)).length = 1 := by
      simp [hset]
    rw [hL, hR, hM1, hM2]; omega
  exact ⟨hsz, trivial, hbd', hbits, hpop⟩

private theorem msb_bit_props {w : ℕ} (hw : 0 < w) :
    (w / 2 ^ Nat.log 2 w) % 2 = 1 ∧ ∀ k, Nat.log 2 w < k → (w / 2 ^ k) % 2 = 0 := by
  have hlo : 2 ^ Nat.log 2 w ≤ w := Nat.pow_log_le_self 2 (by omega)
  have hhi : w < 2 ^ (Nat.log 2 w + 1) := Nat.lt_pow_succ_log_self (by omega) w
  have hq : w / 2 ^ Nat.log 2 w = 1 := by
    have h1 : 1 ≤ w / 2 ^ Nat.log 2 w :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by rw [Nat.one_mul]; exact hlo)
    have h2 : w / 2 ^ Nat.log 2 w < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← Nat.pow_succ]
      exact hhi
    omega
  refine ⟨by rw [hq], fun k hk => ?_⟩
  have hpow : 2 ^ (Nat.log 2 w + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.div_eq_of_lt (by omega)]

private theorem word_mod_bit_eq {w k r : ℕ} (hr : r ≤ k) :
    ((w % 2 ^ (k + 1)) / 2 ^ r) % 2 = (w / 2 ^ r) % 2 := by
  have hpr : 0 < 2 ^ r := Nat.two_pow_pos r
  have hpow : 2 ^ (k + 1) = 2 ^ r * 2 ^ (k + 1 - r) := by
    rw [← Nat.pow_add, show r + (k + 1 - r) = k + 1 by omega]
  have heven : 2 ∣ 2 ^ (k + 1 - r) := by
    have : k + 1 - r = (k - r) + 1 := by omega
    rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  have hdm := Nat.div_add_mod w (2 ^ (k + 1))
  have hdm' : w = w % 2 ^ (k + 1) + 2 ^ r * (2 ^ (k + 1 - r) * (w / 2 ^ (k + 1))) := by
    rw [← Nat.mul_assoc, ← hpow, Nat.add_comm, hdm]
  have hdiv : w / 2 ^ r = (w % 2 ^ (k + 1)) / 2 ^ r + 2 ^ (k + 1 - r) * (w / 2 ^ (k + 1)) := by
    conv_lhs => rw [hdm']
    rw [Nat.add_mul_div_left _ _ hpr]
  rw [hdiv]
  obtain ⟨q, hq⟩ := heven
  rw [hq, Nat.mul_assoc]
  omega

private theorem bmPrevScanAux_spec (msb bm : Array ℕ) (B : ℕ) (hB : 1 ≤ B)
    (hmsb : ∀ x < 2 ^ B, msb.getD x 0 = Nat.log 2 x)
    (hbd : ∀ b < bm.size, bm.getD b 0 < 2 ^ B)
    (hb0 : bm.getD 0 0 ≠ 0) :
    ∀ fuel b, b + 1 = fuel → b < bm.size →
      let res := (bmPrevScanAux msb bm B b fuel).ret
      res < (b + 1) * B ∧
      bmBit bm B res = true ∧
      (∀ t, res < t → t < (b + 1) * B → bmBit bm B t = false) ∧
      (bmPrevScanAux msb bm B b fuel).time ≤ fuel + 1 := by
  intro fuel
  induction fuel with
  | zero => intro b hbf _; omega
  | succ fuel ih =>
    intro b hbf hb_lt
    dsimp only
    simp only [bmPrevScanAux, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    by_cases hw0 : bm.getD b 0 = 0
    · simp only [hw0, ↓reduceIte]
      have hb_pos : 0 < b := by
        by_contra h0
        have : b = 0 := by omega
        subst this; exact hb0 hw0
      have hsub := ih (b - 1) (by omega) (by omega)
      dsimp only at hsub
      have hbb : b - 1 + 1 = b := by omega
      rw [hbb] at hsub
      refine ⟨by rw [Nat.add_mul, Nat.one_mul]; omega, hsub.2.1, ?_, by omega⟩
      intro t ht1 ht2
      by_cases htl : t < b * B
      · exact hsub.2.2.1 t ht1 htl
      · have htb : t / B = b := by
          have hdm := Nat.div_add_mod t B
          have hml := Nat.mod_lt t hB
          rw [Nat.add_mul, Nat.one_mul] at ht2
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have : (t / B + 1) * B ≤ b * B := Nat.mul_le_mul_right B (by omega)
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / B) B] at this; omega
          · have : (b + 1) * B ≤ (t / B) * B := Nat.mul_le_mul_right B (by omega)
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / B) B] at this; omega
        unfold bmBit; rw [htb, hw0]; simp
    · simp only [hw0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        TimeM.ret_pure, TimeM.time_pure, show (default : ℕ) = 0 from rfl]
      have hw_lt : bm.getD b 0 < 2 ^ B := hbd b hb_lt
      rw [hmsb _ hw_lt]
      set k := Nat.log 2 (bm.getD b 0)
      have hk_lt : k < B := by
        have h1 : 2 ^ k ≤ bm.getD b 0 := Nat.pow_log_le_self 2 hw0
        by_contra hge
        have h2 : 2 ^ B ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hdiv : (b * B + k) / B = b := by
        rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hk_lt, Nat.add_zero]
      have hmod : (b * B + k) % B = k := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
      have hmsb_p := msb_bit_props (Nat.pos_of_ne_zero hw0)
      refine ⟨by rw [Nat.add_mul, Nat.one_mul]; omega, ?_, ?_, by omega⟩
      · unfold bmBit; rw [hdiv, hmod, decide_eq_true_eq]; exact hmsb_p.1
      · intro t ht1 ht2
        unfold bmBit; rw [decide_eq_false_iff_not]
        have htb : t / B = b := by
          have hdm := Nat.div_add_mod t B
          have hml := Nat.mod_lt t hB
          rw [Nat.add_mul, Nat.one_mul] at ht2
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have : (t / B + 1) * B ≤ b * B := Nat.mul_le_mul_right B (by omega)
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / B) B] at this; omega
          · have : (b + 1) * B ≤ (t / B) * B := Nat.mul_le_mul_right B (by omega)
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / B) B] at this; omega
        have htmod : k < t % B := by
          have hdm := Nat.div_add_mod t B
          rw [htb, Nat.mul_comm B b] at hdm; omega
        rw [htb]
        have := hmsb_p.2 (t % B) htmod
        omega

/-- Specification of `bmPrevSetT`: returns the largest set bit `≤ j` in `≤ bm.size + 2` ticks. -/
theorem bmPrevSetT_spec {msb bm : Array ℕ} {B j : ℕ} (hB : 1 ≤ B)
    (hmsb : ∀ x < 2 ^ B, msb.getD x 0 = Nat.log 2 x)
    (hbd : ∀ b < bm.size, bm.getD b 0 < 2 ^ B)
    (hj : j < bm.size * B) (hbit0 : bmBit bm B 0 = true) :
    let res := (bmPrevSetT msb bm B j).ret
    res ≤ j ∧
    bmBit bm B res = true ∧
    (∀ t, res < t → t ≤ j → bmBit bm B t = false) ∧
    (bmPrevSetT msb bm B j).time ≤ bm.size + 2 := by
  have hb_lt : j / B < bm.size := (Nat.div_lt_iff_lt_mul hB).mpr hj
  have hmod_lt : j % B < B := Nat.mod_lt j hB
  have hb0_ne : bm.getD 0 0 ≠ 0 := by
    intro h0
    unfold bmBit at hbit0
    rw [Nat.zero_div, h0] at hbit0
    simp at hbit0
  dsimp only
  simp only [bmPrevSetT, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
    show (default : ℕ) = 0 from rfl]
  set b := j / B
  set k := j % B
  set w := bm.getD b 0
  set masked := w % 2 ^ (k + 1)
  have hmasked_lt : masked < 2 ^ B := by
    have h1 : masked < 2 ^ (k + 1) := Nat.mod_lt w (Nat.two_pow_pos _)
    have h2 : 2 ^ (k + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  by_cases hm0 : masked = 0
  · simp only [hm0, ↓reduceIte]
    have hb_pos : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := Nat.eq_zero_of_not_pos h0
      have h1 := word_mod_bit_eq (w := w) (k := k) (Nat.zero_le k)
      have hbit0' : (w / 2 ^ 0) % 2 = 1 := by
        unfold bmBit at hbit0
        rw [Nat.zero_div, Nat.zero_mod, decide_eq_true_eq] at hbit0
        dsimp only [w]; rw [hb0]; exact hbit0
      dsimp only [masked] at hm0; rw [hm0] at h1; simp at h1; omega
    have hsub := bmPrevScanAux_spec msb bm B hB hmsb hbd hb0_ne b (b - 1) (by omega) (by omega)
    dsimp only at hsub
    have hbb : b - 1 + 1 = b := by omega
    rw [hbb] at hsub
    have hdm_j : B * b + k = j := Nat.div_add_mod j B
    refine ⟨by rw [Nat.mul_comm B b] at hdm_j; omega, hsub.2.1, ?_, by omega⟩
    intro t ht1 ht2
    by_cases htl : t < b * B
    · exact hsub.2.2.1 t ht1 htl
    · have htb : t / B = b := by
        have hdm := Nat.div_add_mod t B
        have hml := Nat.mod_lt t hB
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : (t / B + 1) * B ≤ b * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / B) B] at this; omega
        · have : (b + 1) * B ≤ (t / B) * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / B) B, Nat.mul_comm b B] at this; omega
      have htmod_le : t % B ≤ k := by
        have hdm := Nat.div_add_mod t B
        rw [htb] at hdm; omega
      unfold bmBit; rw [htb, decide_eq_false_iff_not]
      have h1 := word_mod_bit_eq (w := w) (k := k) htmod_le
      dsimp only [masked] at hm0; rw [hm0] at h1; simp at h1
      dsimp only [w] at h1; omega
  · simp only [hm0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      TimeM.ret_pure, TimeM.time_pure, show (default : ℕ) = 0 from rfl]
    rw [hmsb masked hmasked_lt]
    set pos := Nat.log 2 masked
    have hpos_le : pos ≤ k := by
      have h1 : 2 ^ pos ≤ masked := Nat.pow_log_le_self 2 hm0
      have h2 : masked < 2 ^ (k + 1) := Nat.mod_lt w (Nat.two_pow_pos _)
      by_contra hgt
      have h3 : 2 ^ (k + 1) ≤ 2 ^ pos := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpos_lt : pos < B := by omega
    have hdiv : (b * B + pos) / B = b := by
      rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hpos_lt, Nat.add_zero]
    have hmod : (b * B + pos) % B = pos := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hpos_lt]
    have hdm_j : B * b + k = j := Nat.div_add_mod j B
    have hmsb_p := msb_bit_props (Nat.pos_of_ne_zero hm0)
    refine ⟨by rw [Nat.mul_comm b B]; omega, ?_, ?_, by omega⟩
    · unfold bmBit; rw [hdiv, hmod, decide_eq_true_eq]
      have h1 := word_mod_bit_eq (w := w) (k := k) hpos_le
      have h2 := hmsb_p.1
      dsimp only [masked, pos] at h2
      dsimp only [w] at h1
      rw [← h1]; exact h2
    · intro t ht1 ht2
      unfold bmBit; rw [decide_eq_false_iff_not]
      have htb : t / B = b := by
        have hdm := Nat.div_add_mod t B
        have hml := Nat.mod_lt t hB
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : (t / B + 1) * B ≤ b * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / B) B] at this; omega
        · have : (b + 1) * B ≤ (t / B) * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / B) B, Nat.mul_comm b B] at this; omega
      have htmod_gt : pos < t % B := by
        have hdm := Nat.div_add_mod t B
        rw [htb, Nat.mul_comm B b] at hdm; omega
      have htmod_le : t % B ≤ k := by
        have hdm := Nat.div_add_mod t B
        rw [htb] at hdm; omega
      rw [htb]
      have h1 := word_mod_bit_eq (w := w) (k := k) htmod_le
      have h2 := hmsb_p.2 (t % B) htmod_gt
      dsimp only [masked] at h2
      dsimp only [w] at h1
      rw [← h1, h2]; decide

/-- Any set bit `j < m` guarantees `1 ≤ bmPopCount bm B m`. -/
theorem bmPopCount_pos_of_bit {bm : Array ℕ} {B m j : ℕ} (hj : j < m)
    (hset : bmBit bm B j = true) : 1 ≤ bmPopCount bm B m := by
  unfold bmPopCount
  have hmem : j ∈ (List.range m).filter (fun t => bmBit bm B t) := by
    rw [List.mem_filter, List.mem_range]; exact ⟨hj, hset⟩
  exact List.length_pos_of_mem hmem

/-- Upper bound `bmPopCount bm B m ≤ m`. -/
theorem bmPopCount_le (bm : Array ℕ) (B m : ℕ) : bmPopCount bm B m ≤ m := by
  unfold bmPopCount
  calc ((List.range m).filter _).length ≤ (List.range m).length := List.length_filter_le _ _
    _ = m := List.length_range

end

end Papers.arxiv_1901_10722

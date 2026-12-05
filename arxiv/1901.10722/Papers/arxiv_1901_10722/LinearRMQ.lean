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

/-!
# Linear-Time, Constant-Query Range Minimum Query (RMQ)

This module implements and verifies a self-contained $O(n)$-preprocessing-time, $O(n)$-word-space,
$O(1)$-query-time Range Minimum Query (RMQ) data structure in `TimeM ℕ` under standard Lean axioms,
using the Fischer–Heun / monotone-stack bitmask block decomposition:

- Block size $b = \max(1, \lfloor \log_2(n + 1) / 2 \rfloor)$ so $2^b \le 2(n + 1)$ and the
  inter-block sparse table over $M = \lceil n / b \rceil$ blocks has size $M (\lfloor \log_2 M
  \rfloor + 1) = O(n)$.
- Intra-block queries are answered in $O(1)$ via a single monotone-stack bitmask `blockMask[r]`
  recording the strict right-to-left suffix minima of the block ending at `r`, combined with a
  precomputed `lsbTable` of size $2^b \le 2(n + 1)$.
- Inter-block queries over full blocks are answered in $O(1)$ via a sparse table indexed by a
  precomputed `msbTable` (`Nat.log 2`) of size $M + 1$.
-/

public section

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean

/-! ## Bitmask sums of distinct powers of two and monotone-stack intra-block masks -/

private theorem sum_pow_two_lt {s : List ℕ} (hdec : s.Pairwise (· > ·)) {B : ℕ}
    (hb : ∀ x ∈ s, x < B) :
    (s.map (fun k => 2 ^ k)).sum < 2 ^ B := by
  induction s generalizing B with
  | nil => simp only [List.map_nil, List.sum_nil]; exact Nat.two_pow_pos B
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons]
    have haB : a < B := hb a List.mem_cons_self
    have hlt_a : ∀ x ∈ tl, x < a := (List.pairwise_cons.mp hdec).1
    have hsub := ih (List.pairwise_cons.mp hdec).2 hlt_a
    have h2 : 2 ^ a + 2 ^ a ≤ 2 ^ B := by
      rw [← Nat.two_mul, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega

private theorem testBit_sum_pow_two {s : List ℕ} (hdec : s.Pairwise (· > ·)) (k : ℕ) :
    Nat.testBit ((s.map (fun j => 2 ^ j)).sum) k = decide (k ∈ s) := by
  induction s with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons]
    have htl_lt : ∀ x ∈ tl, x < a := (List.pairwise_cons.mp hdec).1
    have htl_dec : tl.Pairwise (· > ·) := (List.pairwise_cons.mp hdec).2
    have hsum_lt : (tl.map (fun j => 2 ^ j)).sum < 2 ^ a := sum_pow_two_lt htl_dec htl_lt
    have hbit_add : ∀ (x : ℕ), x < 2 ^ a →
        Nat.testBit (2 ^ a + x) k = (decide (k = a) || Nat.testBit x k) := by
      intro x hx
      rcases lt_trichotomy k a with hka | rfl | hak
      · have h1 : (2 ^ a + x) / 2 ^ k = 2 ^ (a - k) + x / 2 ^ k := by
          have hpow : 2 ^ a = 2 ^ k * 2 ^ (a - k) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hka)]
          rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k)]
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, h1]
        have heven : 2 ^ (a - k) % 2 = 0 := by
          rw [show a - k = (a - k - 1) + 1 by omega, Nat.pow_succ]; omega
        simp only [Nat.one_and_eq_mod_two, Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod,
          show decide (k = a) = false from decide_eq_false (by omega), Bool.false_or]
      · have h1 : (2 ^ k + x) / 2 ^ k = 1 + x / 2 ^ k := by
          have hmul : (2 ^ k + x) / 2 ^ k = (2 ^ k * 1 + x) / 2 ^ k := by rw [Nat.mul_one]
          rw [hmul, Nat.mul_add_div (Nat.two_pow_pos k)]
        have hx0 : x / 2 ^ k = 0 := Nat.div_eq_of_lt hx
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h1, hx0]
        simp
      · have hlt2 : 2 ^ a + x < 2 ^ k := by
          have : 2 ^ a + 2 ^ a ≤ 2 ^ k := by
            rw [← Nat.two_mul, ← Nat.pow_succ']
            exact Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hxlt : x < 2 ^ k := by omega
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt hlt2, Nat.div_eq_of_lt hxlt]
        simp [show decide (k = a) = false from decide_eq_false (by omega)]
    rw [hbit_add _ hsum_lt, ih htl_dec]
    by_cases hka : k = a
    · subst hka; simp
    · simp [hka]

/-- Pop stack entries whose array values are `≥ v`, maintaining the bitmask `m`. -/
private def popWhile (arr : Array ℕ) (base v : ℕ) : List ℕ → ℕ → TimeM ℕ (List ℕ × ℕ)
  | [], m => pure ([], m)
  | top :: rest, m => do
    let aTop ← arrGetT arr (base + top)
    if v ≤ aTop then
      let m' ← tick1 (m - 2 ^ top)
      popWhile arr base v rest m'
    else
      pure (top :: rest, m)

/-- Amortized time and invariant specification for `popWhile`. -/
private theorem popWhile_spec (arr : Array ℕ) (base off : ℕ)
    (stk : List ℕ) (hdec : stk.Pairwise (· > ·)) (hlt : ∀ x ∈ stk, x < off)
    (hinc_val : stk.Pairwise (fun x y => arr.getD (base + y) 0 < arr.getD (base + x) 0))
    (hok : ∀ x ∈ stk, ∀ j, x < j → j < off → arr.getD (base + x) 0 < arr.getD (base + j) 0)
    (hcomp : ∀ k < off,
      (∀ j, k < j → j ≤ off → arr.getD (base + k) 0 < arr.getD (base + j) 0) → k ∈ stk) :
    let v := arr.getD (base + off) 0
    let res := (popWhile arr base v stk (stk.map (fun k => 2 ^ k)).sum).ret
    (popWhile arr base v stk (stk.map (fun k => 2 ^ k)).sum).time + 2 * res.1.length ≤
      2 * stk.length + 1 ∧
    res.2 = (res.1.map (fun k => 2 ^ k)).sum ∧
    (off :: res.1).Pairwise (· > ·) ∧
    (off :: res.1).Pairwise (fun x y => arr.getD (base + y) 0 < arr.getD (base + x) 0) ∧
    (∀ k ≤ off, k ∈ (off :: res.1) ↔
      ∀ j, k < j → j ≤ off → arr.getD (base + k) 0 < arr.getD (base + j) 0) := by
  induction stk with
  | nil =>
    simp only [popWhile, List.map_nil, List.sum_nil, TimeM.ret_pure, TimeM.time_pure,
      List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_le, List.pairwise_singleton,
      true_and]
    intro k hk
    constructor
    · intro hmem j hj1 hj2; rcases List.mem_singleton.mp hmem with rfl; omega
    · intro hmin
      rcases eq_or_lt_of_le hk with rfl | hlt_k
      · exact List.mem_singleton_self _
      · exact absurd (hcomp k hlt_k hmin) (by simp)
  | cons top rest ih =>
    unfold popWhile; dsimp only
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    have htop_lt : top < off := hlt top List.mem_cons_self
    have hrest_dec : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hdec).2
    have hrest_lt : ∀ x ∈ rest, x < off := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hrest_val : rest.Pairwise (fun x y => arr.getD (base + y) 0 < arr.getD (base + x) 0) :=
      (List.pairwise_cons.mp hinc_val).2
    have hrest_lt_val : ∀ x ∈ rest, arr.getD (base + x) 0 < arr.getD (base + top) 0 :=
      (List.pairwise_cons.mp hinc_val).1
    split_ifs with hle
    · simp only [TimeM.ret_bind, TimeM.time_bind, tick1_ret, tick1_time, List.map_cons,
        List.sum_cons, Nat.add_sub_cancel_left]
      have hsub := ih hrest_dec hrest_lt hrest_val
        (fun x hx => hok x (List.mem_cons_of_mem _ hx))
        (fun k hk hmin => by
          have hm := hcomp k hk hmin
          rcases List.mem_cons.mp hm with rfl | htl
          · have := hmin off htop_lt le_rfl; omega
          · exact htl)
      exact ⟨by simp only [List.length_cons]; omega, hsub.2⟩
    · simp only [TimeM.ret_pure, TimeM.time_pure, List.length_cons]
      have hlt_v : arr.getD (base + top) 0 < arr.getD (base + off) 0 := by omega
      refine ⟨by omega, trivial,
        List.pairwise_cons.mpr ⟨hlt, hdec⟩,
        List.pairwise_cons.mpr ⟨fun x hx => by
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hlt_v
          · exact lt_trans (hrest_lt_val x htl) hlt_v, hinc_val⟩, ?_⟩
      intro k hk
      constructor
      · intro hmem j hj1 hj2
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · omega
        · rcases eq_or_lt_of_le hj2 with rfl | hjlt
          · rcases List.mem_cons.mp hmem' with rfl | htl
            · exact hlt_v
            · exact lt_trans (hrest_lt_val k htl) hlt_v
          · exact hok k hmem' j hj1 hjlt
      · intro hmin
        rcases eq_or_lt_of_le hk with rfl | hlt_k
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hcomp k hlt_k hmin)

/-- Build the per-position monotone-stack bitmask array `blockMask` of size `arr.size` in a single
linear amortized pass over `arr`. -/
private def buildBlockMasksAux (arr : Array ℕ) (b : ℕ) :
    ℕ → List ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ × List ℕ)
  | 0, stk, _, masks => pure (masks, stk)
  | fuel + 1, stk, m, masks => do
    let i := masks.size
    let off := i % b
    let base := i - off
    let (stk0, m0) := if off = 0 then ([], 0) else (stk, m)
    let v ← arrGetT arr i
    let (stk1, m1) ← popWhile arr base v stk0 m0
    let m2 ← tick1 (m1 + 2 ^ off)
    let masks' ← arrPushT masks m2
    buildBlockMasksAux arr b fuel (off :: stk1) m2 masks'

/-- Construct `blockMask` for array `arr` with block size `b ≥ 1`. -/
def buildBlockMasks (arr : Array ℕ) (b : ℕ) : TimeM ℕ (Array ℕ) := do
  let (masks, _) ← buildBlockMasksAux arr b arr.size [] 0 #[]
  pure masks

/-- Correctness and linear time bound for `buildBlockMasks`. -/
theorem buildBlockMasks_spec (arr : Array ℕ) (b : ℕ) (hb : 1 ≤ b) :
    let masks := (buildBlockMasks arr b).ret
    masks.size = arr.size ∧
    (buildBlockMasks arr b).time ≤ 6 * arr.size ∧
    ∀ i, i < arr.size →
      let base := (i / b) * b
      let off := i % b
      let m := masks.getD i 0
      m < 2 ^ b ∧
      ∀ k ≤ off, Nat.testBit m k = true ↔
        ∀ j, k < j → j ≤ off → arr.getD (base + k) 0 < arr.getD (base + j) 0 := by
  have haux : ∀ (fuel : ℕ) (stk : List ℕ) (masks : Array ℕ),
      masks.size + fuel = arr.size →
      (masks.size % b = 0 ∨
        (let offPrev := masks.size % b
         let basePrev := masks.size - offPrev
         stk.Pairwise (· > ·) ∧ (∀ x ∈ stk, x < offPrev) ∧
         stk.Pairwise (fun x y => arr.getD (basePrev + y) 0 < arr.getD (basePrev + x) 0) ∧
         (∀ k < offPrev, k ∈ stk ↔
           ∀ j, k < j → j < offPrev →
             arr.getD (basePrev + k) 0 < arr.getD (basePrev + j) 0))) →
      (∀ i (hi : i < masks.size),
        let base := (i / b) * b
        let off := i % b
        let m := masks[i]'hi
        m < 2 ^ b ∧
        ∀ k ≤ off, Nat.testBit m k = true ↔
          ∀ j, k < j → j ≤ off → arr.getD (base + k) 0 < arr.getD (base + j) 0) →
      let res := (buildBlockMasksAux arr b fuel stk (stk.map (fun k => 2 ^ k)).sum masks).ret
      res.1.size = arr.size ∧
      (buildBlockMasksAux arr b fuel stk (stk.map (fun k => 2 ^ k)).sum masks).time +
        2 * res.2.length ≤ 2 * stk.length + 6 * fuel ∧
      ∀ i (hi : i < res.1.size),
        let base := (i / b) * b
        let off := i % b
        let m := res.1[i]'hi
        m < 2 ^ b ∧
        ∀ k ≤ off, Nat.testBit m k = true ↔
          ∀ j, k < j → j ≤ off → arr.getD (base + k) 0 < arr.getD (base + j) 0 := by
    intro fuel
    induction fuel with
    | zero =>
      intro stk masks hsz _ hdone
      simp only [buildBlockMasksAux, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨by omega, by omega, hdone⟩
    | succ fuel ih =>
      intro stk masks hsz hstk hdone
      unfold buildBlockMasksAux
      dsimp only
      set i := masks.size
      set off := i % b
      set base := i - off
      have hbase_eq : base = (i / b) * b := by
        have hdm := Nat.div_add_mod i b
        rw [Nat.mul_comm] at hdm; dsimp only [base, off]; omega
      have hbi : base + off = i := by
        have hle := Nat.mod_le i b; dsimp only [base, off]; omega
      have hbo_lt : base + off < arr.size := by omega
      have hoff_lt : off < b := Nat.mod_lt i hb
      set stk0 : List ℕ := if off = 0 then [] else stk
      have hm0_eq : (if off = 0 then (([] : List ℕ), 0) else (stk, (stk.map (2 ^ ·)).sum)) =
          (stk0, (stk0.map (2 ^ ·)).sum) := by
        by_cases h0 : off = 0 <;> simp [stk0, h0]
      rw [hm0_eq]
      simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        tick1_ret, tick1_time, arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
      have hstk0_inv : stk0.Pairwise (· > ·) ∧ (∀ x ∈ stk0, x < off) ∧
          stk0.Pairwise (fun x y => arr.getD (base + y) 0 < arr.getD (base + x) 0) ∧
          (∀ k < off, k ∈ stk0 ↔
            ∀ j, k < j → j < off → arr.getD (base + k) 0 < arr.getD (base + j) 0) := by
        by_cases h0 : off = 0
        · simp [stk0, h0]
        · rcases hstk with hmod0 | hinv
          · exact absurd hmod0 h0
          · simpa [stk0, h0, off, base] using hinv
      have hstk0_le : stk0.length ≤ stk.length := by
        by_cases h0 : off = 0 <;> simp [stk0, h0]
      have hpop := popWhile_spec arr base off stk0 hstk0_inv.1 hstk0_inv.2.1
        hstk0_inv.2.2.1
        (fun x hx => (hstk0_inv.2.2.2 x (hstk0_inv.2.1 x hx)).mp hx)
        (fun k hk hmin => (hstk0_inv.2.2.2 k hk).mpr (fun j hj1 hj2 => hmin j hj1 (by omega)))
      dsimp only at hpop
      rw [hbi] at hpop
      set resPop := (popWhile arr base (arr.getD i 0) stk0 (stk0.map (2 ^ ·)).sum).ret
      have hm2_eq : resPop.2 + 2 ^ off = ((off :: resPop.1).map (2 ^ ·)).sum := by
        rw [List.map_cons, List.sum_cons, hpop.2.1, Nat.add_comm]
      have hnext_stk : (masks.push ((off :: resPop.1).map (2 ^ ·)).sum).size % b = 0 ∨
          (let offPrev := (masks.push ((off :: resPop.1).map (2 ^ ·)).sum).size % b
           let basePrev := (masks.push ((off :: resPop.1).map (2 ^ ·)).sum).size - offPrev
           (off :: resPop.1).Pairwise (· > ·) ∧ (∀ x ∈ off :: resPop.1, x < offPrev) ∧
           (off :: resPop.1).Pairwise (fun x y =>
             arr.getD (basePrev + y) 0 < arr.getD (basePrev + x) 0) ∧
           (∀ k < offPrev, k ∈ off :: resPop.1 ↔
             ∀ j, k < j → j < offPrev →
               arr.getD (basePrev + k) 0 < arr.getD (basePrev + j) 0)) := by
        rw [Array.size_push]
        by_cases hwrap : (i + 1) % b = 0
        · exact Or.inl hwrap
        · right
          have hoff1 : (i + 1) % b = off + 1 := by
            have h1 : (i + 1) % b = (off + 1) % b := by
              dsimp only [off]
              rw [Nat.add_mod i 1 b, Nat.add_mod (i % b) 1 b, Nat.mod_mod]
            have hlt1 : off + 1 < b := by
              by_contra hge
              have heq : off + 1 = b := by omega
              rw [heq, Nat.mod_self] at h1
              exact hwrap h1
            rw [h1, Nat.mod_eq_of_lt hlt1]
          have hbase1 : i + 1 - (i + 1) % b = base := by rw [hoff1]; omega
          dsimp only
          rw [hbase1, hoff1]
          refine ⟨hpop.2.2.1, fun x hx => ?_, hpop.2.2.2.1, fun k hk => ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · have := (List.pairwise_cons.mp hpop.2.2.1).1 x hx'; omega
          · have h1 := hpop.2.2.2.2 k (by omega)
            simp only [show ∀ j, j < off + 1 ↔ j ≤ off from fun j => Nat.lt_succ_iff]
            exact h1
      have hdone' : ∀ idx (hidx : idx < (masks.push ((off :: resPop.1).map (2 ^ ·)).sum).size),
          let base' := (idx / b) * b
          let off' := idx % b
          let m' := (masks.push ((off :: resPop.1).map (2 ^ ·)).sum)[idx]'hidx
          m' < 2 ^ b ∧
          ∀ k ≤ off', Nat.testBit m' k = true ↔
            ∀ j, k < j → j ≤ off' → arr.getD (base' + k) 0 < arr.getD (base' + j) 0 := by
        intro idx hidx
        rw [Array.size_push] at hidx
        by_cases hlt : idx < masks.size
        · simpa [Array.getElem_push_lt hlt] using hdone idx hlt
        · have heq : idx = masks.size := by omega
          subst heq
          simp only [Array.getElem_push_eq]
          rw [← hbase_eq]
          refine ⟨sum_pow_two_lt hpop.2.2.1 (fun x hx => ?_), fun k hk => ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hoff_lt
            · have := (List.pairwise_cons.mp hpop.2.2.1).1 x hx'; omega
          · rw [testBit_sum_pow_two hpop.2.2.1 k, decide_eq_true_eq]
            exact hpop.2.2.2.2 k hk
      have hsub := ih (off :: resPop.1) (masks.push ((off :: resPop.1).map (2 ^ ·)).sum)
        (by rw [Array.size_push]; omega) hnext_stk hdone'
      rw [← hm2_eq] at hsub
      dsimp only [resPop] at hsub ⊢
      have hlen_cons : (off :: resPop.1).length = resPop.1.length + 1 := List.length_cons
      refine ⟨hsub.1, ?_, hsub.2.2⟩
      have htime_pop := hpop.1
      dsimp only [resPop] at hlen_cons htime_pop
      omega
  have h := haux arr.size [] #[] (by simp) (Or.inl (by simp)) (fun i hi => by simp at hi)
  dsimp only [buildBlockMasks]
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, Nat.add_zero]
  simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.zero_add] at h
  refine ⟨h.1, by omega, fun i hi => ?_⟩
  have hi' : i < (buildBlockMasksAux arr b arr.size [] 0 #[]).ret.1.size := by rw [h.1]; exact hi
  have hget : (buildBlockMasksAux arr b arr.size [] 0 #[]).ret.1.getD i 0 =
      (buildBlockMasksAux arr b arr.size [] 0 #[]).ret.1[i]'hi' := by
    simp [Array.getD, hi']
  rw [hget]
  exact h.2.2 i hi'

/-! ## Block-minimum array and sparse table -/

/-- Return the index among `i, j` with smaller `arr` value (ties broken left). -/
private def argMin2 (arr : Array ℕ) (i j : ℕ) : TimeM ℕ ℕ := do
  let vi ← arrGetT arr i
  let vj ← arrGetT arr j
  pure (if vi ≤ vj then i else j)

private theorem argMin2_spec (arr : Array ℕ) (i j : ℕ) :
    ((argMin2 arr i j).ret = i ∨ (argMin2 arr i j).ret = j) ∧
    arr.getD (argMin2 arr i j).ret 0 ≤ arr.getD i 0 ∧
    arr.getD (argMin2 arr i j).ret 0 ≤ arr.getD j 0 ∧
    (argMin2 arr i j).time = 2 := by
  unfold argMin2
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
    arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
  split_ifs with h
  · exact ⟨Or.inl rfl, le_rfl, h, rfl⟩
  · exact ⟨Or.inr rfl, by omega, le_rfl, rfl⟩

/-- Scan one block `[base, stop)` to find its minimum index. -/
private def scanBlockMin (arr : Array ℕ) (idx best : ℕ) : ℕ → TimeM ℕ ℕ
  | 0 => pure best
  | fuel + 1 => do
    let best' ← argMin2 arr best idx
    scanBlockMin arr (idx + 1) best' fuel

private theorem scanBlockMin_spec (arr : Array ℕ) (idx best fuel : ℕ) :
    let res := (scanBlockMin arr idx best fuel).ret
    (res = best ∨ (idx ≤ res ∧ res < idx + fuel)) ∧
    arr.getD res 0 ≤ arr.getD best 0 ∧
    (∀ j, idx ≤ j → j < idx + fuel → arr.getD res 0 ≤ arr.getD j 0) ∧
    (scanBlockMin arr idx best fuel).time = 2 * fuel := by
  induction fuel generalizing idx best with
  | zero =>
    refine ⟨Or.inl (by simp [scanBlockMin]), by simp [scanBlockMin],
      fun _ h1 h2 => by omega, by simp [scanBlockMin]⟩
  | succ fuel ih =>
    unfold scanBlockMin
    simp only [TimeM.ret_bind, TimeM.time_bind]
    have h2 := argMin2_spec arr best idx
    have hsub := ih (idx + 1) (argMin2 arr best idx).ret
    dsimp only at hsub ⊢
    refine ⟨?_, hsub.2.1.trans h2.2.1, ?_, by omega⟩
    · rcases hsub.1 with heq | ⟨h1, h2'⟩
      · rw [heq]
        rcases h2.1 with hbest | hidx
        · exact Or.inl hbest
        · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · intro j hj1 hj2
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact hsub.2.1.trans h2.2.2.1
      · exact hsub.2.2.1 j (by omega) (by omega)

/-- Build the array `blockMinIdx` of length `M = (arr.size + b - 1) / b`. -/
private def buildBlockMinsAux (arr : Array ℕ) (b : ℕ) :
    ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, acc => pure acc
  | fuel + 1, acc => do
    let blk := acc.size
    let start := blk * b
    let stop := min arr.size (start + b)
    let best ← scanBlockMin arr (start + 1) start (stop - start - 1)
    let acc' ← arrPushT acc best
    buildBlockMinsAux arr b fuel acc'

/-- Compute the array of per-block argmin indices for blocks of size `b` over `arr`. -/
def buildBlockMins (arr : Array ℕ) (b : ℕ) : TimeM ℕ (Array ℕ) :=
  buildBlockMinsAux arr b ((arr.size + b - 1) / b) #[]

theorem buildBlockMins_spec (arr : Array ℕ) (b : ℕ) (hb : 1 ≤ b) :
    let bm := (buildBlockMins arr b).ret
    let M := (arr.size + b - 1) / b
    bm.size = M ∧
    (buildBlockMins arr b).time ≤ 3 * arr.size ∧
    ∀ blk < M,
      let k := bm.getD blk 0
      blk * b ≤ k ∧ k < min arr.size ((blk + 1) * b) ∧
      ∀ j, blk * b ≤ j → j < min arr.size ((blk + 1) * b) →
        arr.getD k 0 ≤ arr.getD j 0 := by
  set M := (arr.size + b - 1) / b
  have haux : ∀ (fuel : ℕ) (acc : Array ℕ),
      acc.size + fuel = M →
      (∀ blk (hblk : blk < acc.size),
        let k := acc[blk]'hblk
        blk * b ≤ k ∧ k < min arr.size ((blk + 1) * b) ∧
        ∀ j, blk * b ≤ j → j < min arr.size ((blk + 1) * b) →
          arr.getD k 0 ≤ arr.getD j 0) →
      let res := (buildBlockMinsAux arr b fuel acc).ret
      res.size = M ∧
      (buildBlockMinsAux arr b fuel acc).time ≤ 3 * (arr.size - acc.size * b) ∧
      ∀ blk < M,
        let k := res.getD blk 0
        blk * b ≤ k ∧ k < min arr.size ((blk + 1) * b) ∧
        ∀ j, blk * b ≤ j → j < min arr.size ((blk + 1) * b) →
          arr.getD k 0 ≤ arr.getD j 0 := by
    intro fuel
    induction fuel with
    | zero =>
      intro acc hsz hinv
      simp only [buildBlockMinsAux, TimeM.ret_pure, TimeM.time_pure]
      refine ⟨by omega, Nat.zero_le _, fun blk hblk => ?_⟩
      have hget : acc.getD blk 0 = acc[blk]'(by omega) := by
        simp [Array.getD, show blk < acc.size by omega]
      rw [hget]; exact hinv blk (by omega)
    | succ fuel ih =>
      intro acc hsz hinv
      unfold buildBlockMinsAux
      dsimp only
      simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      have hblk_lt_M : acc.size < M := by omega
      have hstart_lt : acc.size * b < arr.size := by
        by_contra hge
        have h1 : arr.size + b - 1 < (acc.size + 1) * b := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : M < acc.size + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
        omega
      set stop := min arr.size (acc.size * b + b)
      have hstop_gt : acc.size * b < stop := by dsimp only [stop]; omega
      have hscan := scanBlockMin_spec arr (acc.size * b + 1) (acc.size * b)
        (stop - acc.size * b - 1)
      dsimp only at hscan
      have hinv' : ∀ blk (hblk : blk < (acc.push (scanBlockMin arr (acc.size * b + 1)
          (acc.size * b) (stop - acc.size * b - 1)).ret).size),
          let k := (acc.push (scanBlockMin arr (acc.size * b + 1) (acc.size * b)
            (stop - acc.size * b - 1)).ret)[blk]'hblk
          blk * b ≤ k ∧ k < min arr.size ((blk + 1) * b) ∧
          ∀ j, blk * b ≤ j → j < min arr.size ((blk + 1) * b) →
            arr.getD k 0 ≤ arr.getD j 0 := by
        intro blk hblk
        rw [Array.size_push] at hblk
        by_cases hlt : blk < acc.size
        · simpa [Array.getElem_push_lt hlt] using hinv blk hlt
        · have heq : blk = acc.size := by omega
          subst heq
          simp only [Array.getElem_push_eq]
          have hmul1 : (acc.size + 1) * b = acc.size * b + b := by rw [Nat.add_mul, Nat.one_mul]
          rw [hmul1]
          refine ⟨?_, ?_, ?_⟩
          · rcases hscan.1 with h0 | ⟨h1, _⟩ <;> omega
          · rcases hscan.1 with h0 | ⟨_, h2⟩
            · dsimp only [stop] at hstop_gt; omega
            · dsimp only [stop] at h2 ⊢; omega
          · intro j hj1 hj2
            rcases eq_or_lt_of_le hj1 with rfl | hjgt
            · exact hscan.2.1
            · exact hscan.2.2.1 j (by omega) (by dsimp only [stop]; omega)
      have hsub := ih (acc.push _) (by rw [Array.size_push]; omega) hinv'
      rw [Array.size_push, Nat.add_mul, Nat.one_mul] at hsub
      have hlen_step : stop - acc.size * b ≤ arr.size - acc.size * b := by dsimp only [stop]; omega
      have hrem_eq :
          arr.size - (acc.size * b + b) = arr.size - acc.size * b - (stop - acc.size * b) := by
        dsimp only [stop]; omega
      refine ⟨hsub.1, ?_, hsub.2.2⟩
      have ht_scan := hscan.2.2.2
      have ht_sub := hsub.2.1
      rw [hrem_eq] at ht_sub
      have hd1 : 1 ≤ stop - acc.size * b := by omega
      omega
  have h := haux M #[] (by simp) (fun blk hblk => by simp at hblk)
  dsimp only [buildBlockMins]
  simp only [Array.size_empty, Nat.zero_mul, Nat.sub_zero] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- Build row `p + 1` of the sparse table from `prevRow` (step `step = 2 ^ p`). -/
private def buildSparseRowAux (arr prevRow : Array ℕ) (step : ℕ) :
    ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, acc => pure acc
  | fuel + 1, acc => do
    let j := acc.size
    let a ← arrGetT prevRow j
    let val ←
      if j + step < prevRow.size then do
        let b ← arrGetT prevRow (j + step)
        argMin2 arr a b
      else
        pure a
    let acc' ← arrPushT acc val
    buildSparseRowAux arr prevRow step fuel acc'

private theorem buildSparseRowAux_spec (arr prevRow : Array ℕ) (step fuel : ℕ) (acc : Array ℕ)
    (hsz : acc.size + fuel = prevRow.size)
    (hinv : ∀ j (hj : j < acc.size),
      (acc[j]'hj = prevRow.getD j 0 ∨
        (j + step < prevRow.size ∧ acc[j]'hj = prevRow.getD (j + step) 0)) ∧
      arr.getD (acc[j]'hj) 0 ≤ arr.getD (prevRow.getD j 0) 0 ∧
      (j + step < prevRow.size → arr.getD (acc[j]'hj) 0 ≤ arr.getD (prevRow.getD (j + step) 0) 0)) :
    let res := (buildSparseRowAux arr prevRow step fuel acc).ret
    res.size = prevRow.size ∧
    (buildSparseRowAux arr prevRow step fuel acc).time ≤ 5 * fuel ∧
    ∀ j < prevRow.size,
      (res.getD j 0 = prevRow.getD j 0 ∨
        (j + step < prevRow.size ∧ res.getD j 0 = prevRow.getD (j + step) 0)) ∧
      arr.getD (res.getD j 0) 0 ≤ arr.getD (prevRow.getD j 0) 0 ∧
      (j + step < prevRow.size →
        arr.getD (res.getD j 0) 0 ≤ arr.getD (prevRow.getD (j + step) 0) 0) := by
  induction fuel generalizing acc with
  | zero =>
    simp only [buildSparseRowAux, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨by omega, Nat.zero_le _, fun j hj => ?_⟩
    have hget : acc.getD j 0 = acc[j]'(by omega) := by simp [Array.getD, show j < acc.size by omega]
    rw [hget]; exact hinv j (by omega)
  | succ fuel ih =>
    unfold buildSparseRowAux
    dsimp only
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      show (default : ℕ) = 0 from rfl]
    by_cases hlt : acc.size + step < prevRow.size
    · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
      set v := (argMin2 arr (prevRow.getD acc.size 0) (prevRow.getD (acc.size + step) 0)).ret
      have h2 := argMin2_spec arr (prevRow.getD acc.size 0) (prevRow.getD (acc.size + step) 0)
      have hinv' : ∀ j (hj : j < (acc.push v).size),
          ((acc.push v)[j]'hj = prevRow.getD j 0 ∨
            (j + step < prevRow.size ∧ (acc.push v)[j]'hj = prevRow.getD (j + step) 0)) ∧
          arr.getD ((acc.push v)[j]'hj) 0 ≤ arr.getD (prevRow.getD j 0) 0 ∧
          (j + step < prevRow.size →
            arr.getD ((acc.push v)[j]'hj) 0 ≤ arr.getD (prevRow.getD (j + step) 0) 0) := by
        intro j hj
        rw [Array.size_push] at hj
        by_cases hjlt : j < acc.size
        · simpa [Array.getElem_push_lt hjlt] using hinv j hjlt
        · have heq : j = acc.size := by omega
          subst heq
          simp only [Array.getElem_push_eq]
          exact ⟨h2.1.imp id (fun h => ⟨hlt, h⟩), h2.2.1, fun _ => h2.2.2.1⟩
      have hsub := ih (acc.push v) (by rw [Array.size_push]; omega) hinv'
      exact ⟨hsub.1, by have := h2.2.2.2; omega, hsub.2.2⟩
    · simp only [hlt, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
        arrPushT_ret, arrPushT_time]
      set v := prevRow.getD acc.size 0
      have hinv' : ∀ j (hj : j < (acc.push v).size),
          ((acc.push v)[j]'hj = prevRow.getD j 0 ∨
            (j + step < prevRow.size ∧ (acc.push v)[j]'hj = prevRow.getD (j + step) 0)) ∧
          arr.getD ((acc.push v)[j]'hj) 0 ≤ arr.getD (prevRow.getD j 0) 0 ∧
          (j + step < prevRow.size →
            arr.getD ((acc.push v)[j]'hj) 0 ≤ arr.getD (prevRow.getD (j + step) 0) 0) := by
        intro j hj
        rw [Array.size_push] at hj
        by_cases hjlt : j < acc.size
        · simpa [Array.getElem_push_lt hjlt] using hinv j hjlt
        · have heq : j = acc.size := by omega
          subst heq
          simp only [Array.getElem_push_eq]
          exact ⟨Or.inl rfl, le_rfl, fun h => absurd h hlt⟩
      have hsub := ih (acc.push v) (by rw [Array.size_push]; omega) hinv'
      exact ⟨hsub.1, by omega, hsub.2.2⟩

/-- Build the full sparse table of `K` rows starting from `row0 = blockMinIdx`. -/
private def buildSparseLevelsAux (arr : Array ℕ) :
    ℕ → ℕ → Array ℕ → Array (Array ℕ) → TimeM ℕ (Array (Array ℕ))
  | 0, _, _, rows => pure rows
  | fuel + 1, step, prevRow, rows => do
    let nextRow ← buildSparseRowAux arr prevRow step prevRow.size #[]
    let rows' ← arrPushT rows nextRow
    buildSparseLevelsAux arr fuel (2 * step) nextRow rows'

/-- Build a `K`-level sparse table of argmin indices over `blockMins` indexed into `arr`. -/
def buildSparseTable (arr blockMins : Array ℕ) (K : ℕ) : TimeM ℕ (Array (Array ℕ)) :=
  if K = 0 then pure #[]
  else do
    let rows0 ← arrPushT #[] blockMins
    buildSparseLevelsAux arr (K - 1) 1 blockMins rows0

/-- Correctness, time, and space specification of `buildSparseTable`. -/
theorem buildSparseTable_spec (arr blockMins : Array ℕ) (K : ℕ) (hK : 1 ≤ K) :
    let st := (buildSparseTable arr blockMins K).ret
    st.size = K ∧
    (∀ p < K, (st.getD p #[]).size = blockMins.size) ∧
    (buildSparseTable arr blockMins K).time ≤ 6 * (K * blockMins.size) + K + 1 ∧
    nestedArraySpace st ≤ K + K * blockMins.size ∧
    ∀ p < K, ∀ j < blockMins.size,
      let k := (st.getD p #[]).getD j 0
      (∃ t, j ≤ t ∧ t < min blockMins.size (j + 2 ^ p) ∧ k = blockMins.getD t 0) ∧
      ∀ t, j ≤ t → t < min blockMins.size (j + 2 ^ p) →
        arr.getD k 0 ≤ arr.getD (blockMins.getD t 0) 0 := by
  have haux : ∀ (fuel p0 : ℕ) (prevRow : Array ℕ) (rows : Array (Array ℕ)),
      rows.size = p0 + 1 →
      prevRow.size = blockMins.size →
      rows.getD p0 #[] = prevRow →
      (∀ p (hp : p < rows.size), (rows[p]'hp).size = blockMins.size) →
      (∀ p (hp : p < rows.size) (j : ℕ), j < blockMins.size →
        let k := (rows[p]'hp).getD j 0
        (∃ t, j ≤ t ∧ t < min blockMins.size (j + 2 ^ p) ∧ k = blockMins.getD t 0) ∧
        ∀ t, j ≤ t → t < min blockMins.size (j + 2 ^ p) →
          arr.getD k 0 ≤ arr.getD (blockMins.getD t 0) 0) →
      let res := (buildSparseLevelsAux arr fuel (2 ^ p0) prevRow rows).ret
      res.size = p0 + 1 + fuel ∧
      (∀ p (hp : p < res.size), (res[p]'hp).size = blockMins.size) ∧
      (buildSparseLevelsAux arr fuel (2 ^ p0) prevRow rows).time ≤
        fuel * (5 * blockMins.size + 1) ∧
      ∀ p (hp : p < res.size) (j : ℕ), j < blockMins.size →
        let k := (res[p]'hp).getD j 0
        (∃ t, j ≤ t ∧ t < min blockMins.size (j + 2 ^ p) ∧ k = blockMins.getD t 0) ∧
        ∀ t, j ≤ t → t < min blockMins.size (j + 2 ^ p) →
          arr.getD k 0 ≤ arr.getD (blockMins.getD t 0) 0 := by
    intro fuel
    induction fuel with
    | zero =>
      intro p0 prevRow rows hsz _ _ hsizes hinv
      simp only [buildSparseLevelsAux, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨by omega, hsizes, Nat.zero_le _, hinv⟩
    | succ fuel ih =>
      intro p0 prevRow rows hsz hprev_sz hprev_eq hsizes hinv
      unfold buildSparseLevelsAux
      simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time]
      have hrow := buildSparseRowAux_spec arr prevRow (2 ^ p0) prevRow.size #[] (by simp)
        (fun j hj => by simp at hj)
      dsimp only at hrow
      set nextRow := (buildSparseRowAux arr prevRow (2 ^ p0) prevRow.size #[]).ret
      have hpow_step : 2 * 2 ^ p0 = 2 ^ (p0 + 1) := by rw [Nat.pow_succ']
      rw [hpow_step]
      have hprev_inv : ∀ j < blockMins.size,
          let k := prevRow.getD j 0
          (∃ t, j ≤ t ∧ t < min blockMins.size (j + 2 ^ p0) ∧ k = blockMins.getD t 0) ∧
          ∀ t, j ≤ t → t < min blockMins.size (j + 2 ^ p0) →
            arr.getD k 0 ≤ arr.getD (blockMins.getD t 0) 0 := by
        intro j hj
        have h := hinv p0 (by omega) j hj
        have hget0 : rows.getD p0 #[] = rows[p0]'(by omega) := by
          simp [Array.getD, show p0 < rows.size by omega]
        rw [← hget0, hprev_eq] at h
        exact h
      have hsizes' : ∀ p (hp : p < (rows.push nextRow).size),
          ((rows.push nextRow)[p]'hp).size = blockMins.size := by
        intro p hp
        rw [Array.size_push] at hp
        by_cases hlt : p < rows.size
        · rw [Array.getElem_push_lt hlt]; exact hsizes p hlt
        · have heq : p = rows.size := by omega
          subst heq; rw [Array.getElem_push_eq]; omega
      have hinv' : ∀ p (hp : p < (rows.push nextRow).size) (j : ℕ), j < blockMins.size →
          let k := ((rows.push nextRow)[p]'hp).getD j 0
          (∃ t, j ≤ t ∧ t < min blockMins.size (j + 2 ^ p) ∧ k = blockMins.getD t 0) ∧
          ∀ t, j ≤ t → t < min blockMins.size (j + 2 ^ p) →
            arr.getD k 0 ≤ arr.getD (blockMins.getD t 0) 0 := by
        intro p hp j hj
        rw [Array.size_push] at hp
        by_cases hlt : p < rows.size
        · simpa [Array.getElem_push_lt hlt] using hinv p hlt j hj
        · have heq : p = p0 + 1 := by omega
          subst heq
          have hget_row : (rows.push nextRow)[p0 + 1]'(by rw [Array.size_push]; omega) =
              nextRow := by
            simp only [Array.getElem_push, show ¬ p0 + 1 < rows.size by omega, ↓reduceDIte]
          dsimp only
          rw [hget_row]
          have hrj := hrow.2.2 j (by omega)
          have hpow2 : 2 ^ (p0 + 1) = 2 ^ p0 + 2 ^ p0 := by rw [Nat.pow_succ, Nat.mul_two]
          constructor
          · rcases hrj.1 with he1 | ⟨hlt2, he2⟩
            · rw [he1]
              obtain ⟨t, ht1, ht2, hte⟩ := (hprev_inv j hj).1
              exact ⟨t, ht1, by omega, hte⟩
            · rw [he2]
              obtain ⟨t, ht1, ht2, hte⟩ := (hprev_inv (j + 2 ^ p0) (by omega)).1
              exact ⟨t, by omega, by omega, hte⟩
          · intro t ht1 ht2
            by_cases ht_left : t < j + 2 ^ p0
            · exact hrj.2.1.trans ((hprev_inv j hj).2 t ht1 (by omega))
            · have hlt2 : j + 2 ^ p0 < prevRow.size := by omega
              exact (hrj.2.2 hlt2).trans
                ((hprev_inv (j + 2 ^ p0) (by omega)).2 t (by omega) (by omega))
      have hsub := ih (p0 + 1) nextRow (rows.push nextRow)
        (by rw [Array.size_push]; omega) (by omega)
        (by
          have hlt_push : p0 + 1 < (rows.push nextRow).size := by rw [Array.size_push]; omega
          have hget : (rows.push nextRow).getD (p0 + 1) #[] =
              (rows.push nextRow)[p0 + 1]'hlt_push := by
            simp only [Array.getD, hlt_push, ↓reduceDIte]; rfl
          rw [hget, Array.getElem_push]
          simp only [show ¬ p0 + 1 < rows.size by omega, ↓reduceDIte])
        hsizes' hinv'
      dsimp only at hsub ⊢
      have hsz_sub : (buildSparseLevelsAux arr fuel (2 ^ (p0 + 1)) nextRow
          (rows.push nextRow)).ret.size = p0 + 1 + (fuel + 1) := by have := hsub.1; omega
      refine ⟨hsz_sub, hsub.2.1, ?_, hsub.2.2.2⟩
      have ht1 : (buildSparseRowAux arr prevRow (2 ^ p0) prevRow.size #[]).time ≤
          5 * blockMins.size := by omega
      have ht2 := hsub.2.2.1
      have hmul_step : (fuel + 1) * (5 * blockMins.size + 1) =
          fuel * (5 * blockMins.size + 1) + (5 * blockMins.size + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hmul_step]
      dsimp only [nextRow] at ht2
      omega
  unfold buildSparseTable
  simp only [show ¬ K = 0 by omega, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
    arrPushT_ret, arrPushT_time]
  have hbase_inv : ∀ p (hp : p < (#[].push blockMins).size) (j : ℕ), j < blockMins.size →
      let k := ((#[].push blockMins)[p]'hp).getD j 0
      (∃ t, j ≤ t ∧ t < min blockMins.size (j + 2 ^ p) ∧ k = blockMins.getD t 0) ∧
      ∀ t, j ≤ t → t < min blockMins.size (j + 2 ^ p) →
        arr.getD k 0 ≤ arr.getD (blockMins.getD t 0) 0 := by
    intro p hp j hj
    have hp0 : p = 0 := by simp at hp; omega
    subst hp0
    simp only [Nat.pow_zero]
    refine ⟨⟨j, le_rfl, by omega, rfl⟩, fun t ht1 ht2 => ?_⟩
    have : t = j := by omega
    subst this; exact le_rfl
  have hmain := haux (K - 1) 0 blockMins (#[].push blockMins) (by simp) rfl (by simp)
    (fun p hp => by
      have hp0 : p = 0 := by simp at hp; omega
      subst hp0; simp) hbase_inv
  dsimp only at hmain
  simp only [Nat.pow_zero] at hmain
  have hsz_K :
      (buildSparseLevelsAux arr (K - 1) 1 blockMins (#[].push blockMins)).ret.size = K := by
    have := hmain.1; omega
  have hspace : nestedArraySpace
      (buildSparseLevelsAux arr (K - 1) 1 blockMins (#[].push blockMins)).ret ≤
      K + K * blockMins.size := by
    rw [nestedArraySpace_eq, hsz_K]
    have hsum : (((buildSparseLevelsAux arr (K - 1) 1 blockMins
        (#[].push blockMins)).ret.toList).map Array.size).sum = K * blockMins.size := by
      have hall : ∀ x ∈ ((buildSparseLevelsAux arr (K - 1) 1 blockMins
          (#[].push blockMins)).ret.toList).map Array.size, x = blockMins.size := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨row, hrow_mem, rfl⟩ := hx
        obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hrow_mem
        exact hmain.2.1 p (by simpa using hp)
      have hlen : (((buildSparseLevelsAux arr (K - 1) 1 blockMins
          (#[].push blockMins)).ret.toList).map Array.size).length = K := by
        rw [List.length_map, Array.length_toList, hsz_K]
      have hrep : ((buildSparseLevelsAux arr (K - 1) 1 blockMins
          (#[].push blockMins)).ret.toList).map Array.size = List.replicate K blockMins.size :=
        List.eq_replicate_iff.mpr ⟨hlen, hall⟩
      rw [hrep]
      have hsum_rep : ∀ m, (List.replicate m blockMins.size).sum = m * blockMins.size := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]
      exact hsum_rep K
    omega
  have htime : 1 + (buildSparseLevelsAux arr (K - 1) 1 blockMins (#[].push blockMins)).time ≤
      6 * (K * blockMins.size) + K + 1 := by
    have ht := hmain.2.2.1
    have h1 : (K - 1) * (5 * blockMins.size + 1) ≤ K * (5 * blockMins.size + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : K * (5 * blockMins.size + 1) = 5 * (K * blockMins.size) + K := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm K 5, Nat.mul_assoc]
    omega
  refine ⟨hsz_K, fun p hp => ?_, htime, hspace, fun p hp j hj => ?_⟩
  · have hp' :
        p < (buildSparseLevelsAux arr (K - 1) 1 blockMins (#[].push blockMins)).ret.size := by
      omega
    have hget : (buildSparseLevelsAux arr (K - 1) 1 blockMins (#[].push blockMins)).ret.getD p #[] =
        (buildSparseLevelsAux arr (K - 1) 1 blockMins (#[].push blockMins)).ret[p]'hp' := by
      simp only [Array.getD, hp', ↓reduceDIte]; rfl
    rw [hget]
    exact hmain.2.1 p hp'
  · have hp' :
        p < (buildSparseLevelsAux arr (K - 1) 1 blockMins (#[].push blockMins)).ret.size := by
      omega
    have hget : (buildSparseLevelsAux arr (K - 1) 1 blockMins (#[].push blockMins)).ret.getD p #[] =
        (buildSparseLevelsAux arr (K - 1) 1 blockMins (#[].push blockMins)).ret[p]'hp' := by
      simp only [Array.getD, hp', ↓reduceDIte]; rfl
    rw [hget]
    exact hmain.2.2.2 p hp' j hj

/-! ## Complete `RMQIndex`, $O(n)$ preprocessing, and $O(1)$ query -/

/-- Preprocessed $O(n)$-space, $O(1)$-query Range Minimum Query index on an `Array ℕ`. -/
@[ext]
structure RMQIndex where
  /-- Underlying value array. -/
  arr : Array ℕ
  /-- Block size $b = \max(1, \lfloor \log_2(n + 1)/2 \rfloor)$. -/
  blockSize : ℕ
  /-- Per-position monotone-stack suffix-minimum bitmask within its block. -/
  blockMask : Array ℕ
  /-- Lookup table of lowest set bit indices of length $2^b$. -/
  lsbTable : Array ℕ
  /-- Lookup table of `Nat.log 2` of length $M + 1$. -/
  msbTable : Array ℕ
  /-- Sparse table over block minima (`K` rows of length `M`). -/
  sparseTable : Array (Array ℕ)
  deriving DecidableEq, Repr

/-- Word-space footprint of an `RMQIndex`. -/
def RMQIndex.wordSpace (idx : RMQIndex) : ℕ :=
  idx.arr.size + idx.blockMask.size + idx.lsbTable.size + idx.msbTable.size +
    nestedArraySpace idx.sparseTable

/-- Build an `RMQIndex` on `arr` in $O(n)$ time and $O(n)$ word-space. -/
def buildRMQ (arr : Array ℕ) : TimeM ℕ RMQIndex := do
  let n := arr.size
  let b := rmqBlockSize n
  let M := rmqNumBlocks n
  let K := rmqSparseLevels n
  let masks ← buildBlockMasks arr b
  let lsb ← buildLsbTable (2 ^ b)
  let msb ← buildMsbTable M
  let blockMins ← buildBlockMins arr b
  let st ← buildSparseTable arr blockMins K
  pure ⟨arr, b, masks, lsb, msb, st⟩

/-- Answer an intra-block RMQ `[l, r]` (`l / b = r / b`, `l ≤ r < n`) in $O(1)$ time. -/
private def queryIntraBlock (idx : RMQIndex) (l r : ℕ) : TimeM ℕ ℕ := do
  let m ← arrGetT idx.blockMask r
  let x ← tick1 (m >>> (l % idx.blockSize))
  let d ← arrGetT idx.lsbTable x
  pure (l + d)

/-- Answer an inter-block RMQ over complete blocks `[bl, br]` (`bl ≤ br < M`) in $O(1)$ time. -/
private def queryBlocks (idx : RMQIndex) (bl br : ℕ) : TimeM ℕ ℕ := do
  let p ← arrGetT idx.msbTable (br - bl + 1)
  let row ← arrGetT idx.sparseTable p
  let k1 ← arrGetT row bl
  let k2 ← arrGetT row (br + 1 - 2 ^ p)
  argMin2 idx.arr k1 k2

/-- Answer any RMQ `[l, r]` (`l ≤ r < idx.arr.size`) in $O(1)$ time. -/
def rmqQuery (idx : RMQIndex) (l r : ℕ) : TimeM ℕ ℕ := do
  let bl := l / idx.blockSize
  let br := r / idx.blockSize
  if bl = br then
    queryIntraBlock idx l r
  else
    let leftIdx ← queryIntraBlock idx l ((bl + 1) * idx.blockSize - 1)
    let rightIdx ← queryIntraBlock idx (br * idx.blockSize) r
    let endsBest ← argMin2 idx.arr leftIdx rightIdx
    if bl + 1 < br then do
      let midBest ← queryBlocks idx (bl + 1) (br - 1)
      argMin2 idx.arr endsBest midBest
    else
      pure endsBest

/-- Intra-block query correctness: `queryIntraBlock idx l r` returns the exact argmin on `[l, r]`
in 3 time steps. -/
private theorem queryIntraBlock_correct {arr : Array ℕ} {l r : ℕ}
    (hlr : l ≤ r) (hr : r < arr.size)
    (hsame : l / rmqBlockSize arr.size = r / rmqBlockSize arr.size) :
    let idx := (buildRMQ arr).ret
    let k := (queryIntraBlock idx l r).ret
    l ≤ k ∧ k ≤ r ∧
    (∀ j, l ≤ j → j ≤ r → arr.getD k 0 ≤ arr.getD j 0) ∧
    (queryIntraBlock idx l r).time = 3 := by
  set n := arr.size
  set b := rmqBlockSize n
  have hb := rmqBlockSize_pos n
  have hmasks := buildBlockMasks_spec arr b hb
  have hlsb := buildLsbTable_spec (2 ^ b)
  dsimp only [buildRMQ, queryIntraBlock]
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
    arrGetT_ret, arrGetT_time, tick1_ret, tick1_time, show (default : ℕ) = 0 from rfl]
  have hm_spec := hmasks.2.2 r hr
  dsimp only at hm_spec
  set m := (buildBlockMasks arr b).ret.getD r 0
  set lo := l % b
  set hi := r % b
  set base := (r / b) * b
  have hbase_l : (l / b) * b = base := by rw [hsame]
  have hl_eq : l = base + lo := by
    have := Nat.div_add_mod l b; rw [Nat.mul_comm] at this; omega
  have hr_eq : r = base + hi := by
    have := Nat.div_add_mod r b; rw [Nat.mul_comm] at this; omega
  have hlo_le_hi : lo ≤ hi := by omega
  have hbit_hi : Nat.testBit m hi = true :=
    (hm_spec.2 hi le_rfl).mpr (fun _ h1 h2 => by omega)
  have htest_shift : ∀ t, Nat.testBit (m >>> lo) t = Nat.testBit m (lo + t) := by
    intro t; rw [Nat.testBit_shiftRight]
  have hx_pos : 0 < m >>> lo := by
    by_contra h0
    have hx0 : m >>> lo = 0 := Nat.eq_zero_of_not_pos h0
    have h1 := htest_shift (hi - lo)
    rw [hx0, Nat.zero_testBit, show lo + (hi - lo) = hi by omega, hbit_hi] at h1
    simp at h1
  have hx_lt : m >>> lo < 2 ^ b := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self m _) hm_spec.1
  have hd_spec := hlsb.2.2 (m >>> lo) hx_lt hx_pos
  set d := (buildLsbTable (2 ^ b)).ret.getD (m >>> lo) 0
  have hd_le : d ≤ hi - lo := by
    by_contra hgt
    have hfalse := hd_spec.2 (hi - lo) (by omega)
    rw [htest_shift, show lo + (hi - lo) = hi by omega, hbit_hi] at hfalse
    simp at hfalse
  refine ⟨by omega, by omega, ?_, rfl⟩
  have hbit_k : Nat.testBit m (lo + d) = true := by
    rw [← htest_shift]; exact hd_spec.1
  have hk_min : ∀ t, lo + d < t → t ≤ hi → arr.getD (base + (lo + d)) 0 < arr.getD (base + t) 0 :=
    (hm_spec.2 (lo + d) (by omega)).mp hbit_k
  have hex_rm : ∃ tStar, lo ≤ tStar ∧ tStar ≤ hi ∧
      (∀ t, lo ≤ t → t ≤ hi → arr.getD (base + tStar) 0 ≤ arr.getD (base + t) 0) ∧
      (∀ t, tStar < t → t ≤ hi → arr.getD (base + tStar) 0 < arr.getD (base + t) 0) := by
    have haux : ∀ (len : ℕ), ∃ tStar, lo ≤ tStar ∧ tStar ≤ lo + len ∧
        (∀ t, lo ≤ t → t ≤ lo + len → arr.getD (base + tStar) 0 ≤ arr.getD (base + t) 0) ∧
        (∀ t, tStar < t → t ≤ lo + len → arr.getD (base + tStar) 0 < arr.getD (base + t) 0) := by
      intro len
      induction len with
      | zero =>
        refine ⟨lo, le_rfl, le_rfl, ?_, fun t h1 h2 => by omega⟩
        intro t h1 h2
        have ht : t = lo := by omega
        subst ht; exact le_rfl
      | succ len' ih =>
        obtain ⟨t0, ht01, ht02, hle0, hlt0⟩ := ih
        by_cases hnew : arr.getD (base + (lo + len' + 1)) 0 ≤ arr.getD (base + t0) 0
        · refine ⟨lo + len' + 1, by omega, le_rfl, fun t h1 h2 => ?_, fun t h1 h2 => by omega⟩
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact le_rfl
          · exact hnew.trans (hle0 t h1 (by omega))
        · refine ⟨t0, ht01, by omega, fun t h1 h2 => ?_, fun t h1 h2 => ?_⟩
          · rcases eq_or_lt_of_le h2 with rfl | hlt
            · rw [show lo + (len' + 1) = lo + len' + 1 by omega]; omega
            · exact hle0 t h1 (by omega)
          · rcases eq_or_lt_of_le h2 with rfl | hlt
            · rw [show lo + (len' + 1) = lo + len' + 1 by omega]; omega
            · exact hlt0 t h1 (by omega)
    obtain ⟨tStar, h1, h2, h3, h4⟩ := haux (hi - lo)
    rw [show lo + (hi - lo) = hi by omega] at h2 h3 h4
    exact ⟨tStar, h1, h2, h3, h4⟩
  obtain ⟨tStar, ht1, ht2, ht_le, ht_lt⟩ := hex_rm
  have hbit_tStar : Nat.testBit m tStar = true := (hm_spec.2 tStar ht2).mpr ht_lt
  have hd_le_tStar : lo + d ≤ tStar := by
    by_contra hgt
    have hfalse := hd_spec.2 (tStar - lo) (by omega)
    rw [htest_shift, show lo + (tStar - lo) = tStar by omega, hbit_tStar] at hfalse
    simp at hfalse
  have heq_tStar : lo + d = tStar := by
    rcases eq_or_lt_of_le hd_le_tStar with heq | hlt
    · exact heq
    · have h1 := hk_min tStar hlt ht2
      have h2 := ht_le (lo + d) (by omega) (by omega)
      omega
  intro j hj1 hj2
  rw [show l + d = base + tStar by omega, show j = base + (j - base) by omega]
  exact ht_le (j - base) (by omega) (by omega)

/-- Inter-block sparse-table query correctness: `queryBlocks idx bl br` returns the exact argmin
over `[bl * b, min n ((br + 1) * b))` in 6 time steps. -/
private theorem queryBlocks_correct {arr : Array ℕ} {bl br : ℕ}
    (hbl_br : bl ≤ br) (hbr : br < rmqNumBlocks arr.size) :
    let idx := (buildRMQ arr).ret
    let b := rmqBlockSize arr.size
    let k := (queryBlocks idx bl br).ret
    bl * b ≤ k ∧ k < min arr.size ((br + 1) * b) ∧
    (∀ j, bl * b ≤ j → j < min arr.size ((br + 1) * b) → arr.getD k 0 ≤ arr.getD j 0) ∧
    (queryBlocks idx bl br).time = 6 := by
  set n := arr.size
  set b := rmqBlockSize n
  set M := rmqNumBlocks n
  set K := rmqSparseLevels n
  have hb := rmqBlockSize_pos n
  have hK : 1 ≤ K := by dsimp only [K]; rw [rmqSparseLevels_eq]; omega
  have hmsb := buildMsbTable_spec M
  have hbm := buildBlockMins_spec arr b hb
  have hst := buildSparseTable_spec arr (buildBlockMins arr b).ret K hK
  dsimp only [buildRMQ, queryBlocks]
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure,
    arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl,
    show (default : Array ℕ) = #[] from rfl]
  have hlen_le : br - bl + 1 ≤ M := by omega
  have hp_eq : (buildMsbTable M).ret.getD (br - bl + 1) 0 = Nat.log 2 (br - bl + 1) :=
    hmsb.2.2 (br - bl + 1) hlen_le
  set p := Nat.log 2 (br - bl + 1)
  have hp_lt_K : p < K := by
    have : p ≤ Nat.log 2 M := Nat.log_mono_right hlen_le
    have hKdef : K = Nat.log 2 M + 1 := rmqSparseLevels_eq n
    omega
  have hpow_le : 2 ^ p ≤ br - bl + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow2 : br - bl + 1 < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by omega) (br - bl + 1)
  have h2pow : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [Nat.pow_succ, Nat.mul_two]
  have hbm_sz : (buildBlockMins arr b).ret.size = M := by
    rw [hbm.1]; exact (rmqNumBlocks_eq n).symm
  have hk1_spec := hst.2.2.2.2 p hp_lt_K bl (by rw [hbm_sz]; omega)
  have hk2_spec := hst.2.2.2.2 p hp_lt_K (br + 1 - 2 ^ p) (by rw [hbm_sz]; omega)
  change (let k := (argMin2 arr
      (((buildSparseTable arr (buildBlockMins arr b).ret K).ret.getD
        ((buildMsbTable M).ret.getD (br - bl + 1) 0) #[]).getD bl 0)
      (((buildSparseTable arr (buildBlockMins arr b).ret K).ret.getD
        ((buildMsbTable M).ret.getD (br - bl + 1) 0) #[]).getD
        (br + 1 - 2 ^ ((buildMsbTable M).ret.getD (br - bl + 1) 0)) 0)).ret
    bl * b ≤ k ∧ k < min n ((br + 1) * b) ∧
    (∀ j, bl * b ≤ j → j < min n ((br + 1) * b) → arr.getD k 0 ≤ arr.getD j 0) ∧
    1 + (1 + (1 + (1 + (argMin2 arr _ _).time))) = 6)
  rw [hp_eq]
  set k1 := ((buildSparseTable arr (buildBlockMins arr b).ret K).ret.getD p #[]).getD bl 0
  set k2 := ((buildSparseTable arr (buildBlockMins arr b).ret K).ret.getD p #[]).getD
    (br + 1 - 2 ^ p) 0
  have h2 := argMin2_spec arr k1 k2
  refine ⟨?_, ?_, ?_, by have := h2.2.2.2; dsimp only [k1, k2] at *; omega⟩
  · rcases h2.1 with h | h <;> rw [h]
    · obtain ⟨t, ht1, ht2, hte⟩ := hk1_spec.1
      rw [hte]
      have hbt := hbm.2.2 t (by rw [hbm_sz] at ht2; omega)
      have := Nat.mul_le_mul_right b ht1
      omega
    · obtain ⟨t, ht1, ht2, hte⟩ := hk2_spec.1
      rw [hte]
      have hbt := hbm.2.2 t (by rw [hbm_sz] at ht2; omega)
      have := Nat.mul_le_mul_right b (show bl ≤ t by omega)
      omega
  · rcases h2.1 with h | h <;> rw [h]
    · obtain ⟨t, ht1, ht2, hte⟩ := hk1_spec.1
      rw [hte]
      have hbt := hbm.2.2 t (by rw [hbm_sz] at ht2; omega)
      have := Nat.mul_le_mul_right b (show t + 1 ≤ br + 1 by omega)
      omega
    · obtain ⟨t, ht1, ht2, hte⟩ := hk2_spec.1
      rw [hte]
      have hbt := hbm.2.2 t (by rw [hbm_sz] at ht2; omega)
      have := Nat.mul_le_mul_right b (show t + 1 ≤ br + 1 by omega)
      omega
  · intro j hj1 hj2
    set t := j / b
    have ht_ge : bl ≤ t := by
      by_contra hlt
      have hmul : (t + 1) * b ≤ bl * b := Nat.mul_le_mul_right b (by omega)
      have hdiv : t * b + j % b = j := by
        dsimp only [t]; rw [Nat.mul_comm]; exact Nat.div_add_mod j b
      have hmod : j % b < b := Nat.mod_lt j hb
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have ht_le : t ≤ br := by
      by_contra hgt
      have hmul : (br + 1) * b ≤ t * b := Nat.mul_le_mul_right b (by omega)
      have hdiv : t * b ≤ j := Nat.div_mul_le_self j b
      omega
    have hbt := hbm.2.2 t (by omega)
    have hj_in_t : t * b ≤ j ∧ j < min n ((t + 1) * b) := by
      have h1 : t * b + j % b = j := by
        dsimp only [t]; rw [Nat.mul_comm]; exact Nat.div_add_mod j b
      have h2' : j % b < b := Nat.mod_lt j hb
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hle_t : arr.getD ((buildBlockMins arr b).ret.getD t 0) 0 ≤ arr.getD j 0 :=
      hbt.2.2 j hj_in_t.1 hj_in_t.2
    by_cases ht_left : t < bl + 2 ^ p
    · exact (h2.2.1.trans (hk1_spec.2 t ht_ge (by rw [hbm_sz]; omega))).trans hle_t
    · exact (h2.2.2.1.trans (hk2_spec.2 t (by omega) (by rw [hbm_sz]; omega))).trans hle_t

/-- **Main Linear-RMQ Theorem**: `buildRMQ` runs in $O(n)$ time and $O(n)$ word-space, and
`rmqQuery` answers every valid range `[l, r]` (`l ≤ r < arr.size`) with an exact minimum index in
at most `16` time units ($O(1)$). -/
theorem buildRMQ_and_query_spec (arr : Array ℕ) :
    let idx := (buildRMQ arr).ret
    (buildRMQ arr).time ≤ 85 * (arr.size + 1) ∧
    idx.wordSpace ≤ 25 * (arr.size + 1) ∧
    ∀ l r, l ≤ r → r < arr.size →
      let k := (rmqQuery idx l r).ret
      l ≤ k ∧ k ≤ r ∧
      (∀ j, l ≤ j → j ≤ r → arr.getD k 0 ≤ arr.getD j 0) ∧
      (rmqQuery idx l r).time ≤ 16 := by
  set n := arr.size
  set b := rmqBlockSize n
  set M := rmqNumBlocks n
  set K := rmqSparseLevels n
  have hb : 1 ≤ b := rmqBlockSize_pos n
  have hK : 1 ≤ K := by dsimp only [K]; rw [rmqSparseLevels_eq]; omega
  have h2b : 2 ^ b ≤ 2 * (n + 1) := two_pow_rmqBlockSize_le n
  have hMle : M ≤ n := rmqNumBlocks_le n
  have hMK : M * K ≤ 9 * (n + 1) := rmqNumBlocks_mul_levels_le n
  have hmasks := buildBlockMasks_spec arr b hb
  have hlsb := buildLsbTable_spec (2 ^ b)
  have hmsb := buildMsbTable_spec M
  have hbm := buildBlockMins_spec arr b hb
  have hst := buildSparseTable_spec arr (buildBlockMins arr b).ret K hK
  have hbm_sz : (buildBlockMins arr b).ret.size = M := by
    rw [hbm.1]; exact (rmqNumBlocks_eq n).symm
  have hK_le : K ≤ 9 * (n + 1) := by
    by_cases hM0 : M = 0
    · have hK1 : K = 1 := by
        dsimp only [K]; rw [rmqSparseLevels_eq, show rmqNumBlocks n = 0 from hM0]; simp
      omega
    · calc K = 1 * K := (Nat.one_mul K).symm
        _ ≤ M * K := Nat.mul_le_mul_right K (by omega)
        _ ≤ 9 * (n + 1) := hMK
  refine ⟨?_, ?_, ?_⟩
  · change (buildBlockMasks arr b).time + ((buildLsbTable (2 ^ b)).time +
      ((buildMsbTable M).time + ((buildBlockMins arr b).time +
      ((buildSparseTable arr (buildBlockMins arr b).ret K).time + 0)))) ≤ 85 * (n + 1)
    have ht1 : (buildBlockMasks arr b).time ≤ 6 * n := hmasks.2.1
    have ht2 : (buildLsbTable (2 ^ b)).time ≤ 2 * 2 ^ b := hlsb.2.1
    have ht3 : (buildMsbTable M).time ≤ 2 * (M + 1) := hmsb.2.1
    have ht4 : (buildBlockMins arr b).time ≤ 3 * n := hbm.2.1
    have ht5 : (buildSparseTable arr (buildBlockMins arr b).ret K).time ≤ 6 * (K * M) + K + 1 := by
      simpa only [hbm_sz] using hst.2.2.1
    have hcomm : K * M = M * K := Nat.mul_comm K M
    omega
  · change n + (buildBlockMasks arr b).ret.size + (buildLsbTable (2 ^ b)).ret.size +
      (buildMsbTable M).ret.size +
      nestedArraySpace (buildSparseTable arr (buildBlockMins arr b).ret K).ret ≤ 25 * (n + 1)
    have hs1 : (buildBlockMasks arr b).ret.size = n := hmasks.1
    have hs2 : (buildLsbTable (2 ^ b)).ret.size = 2 ^ b := hlsb.1
    have hs3 : (buildMsbTable M).ret.size = M + 1 := hmsb.1
    have hs4 : nestedArraySpace (buildSparseTable arr (buildBlockMins arr b).ret K).ret ≤
        K + K * M := by
      simpa only [hbm_sz] using hst.2.2.2.1
    have hcomm : K * M = M * K := Nat.mul_comm K M
    omega
  · intro l r hlr hr
    unfold rmqQuery
    dsimp only
    have hbl_le_br : l / b ≤ r / b := Nat.div_le_div_right hlr
    have hbr_lt_M : r / b < M := by
      have h1 : (r / b) * b ≤ r := Nat.div_mul_le_self r b
      have h2 : (r / b + 1) * b ≤ n + b - 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 := Nat.div_le_div_right (c := b) h2
      rw [Nat.mul_div_cancel _ hb] at h3
      have hMdef : M = (n + b - 1) / b := rmqNumBlocks_eq n
      omega
    have hidx_b : (buildRMQ arr).ret.blockSize = b := by
      simp only [buildRMQ, TimeM.ret_bind, TimeM.ret_pure]; rfl
    have hidx_arr : (buildRMQ arr).ret.arr = arr := by
      simp only [buildRMQ, TimeM.ret_bind, TimeM.ret_pure]
    rw [hidx_b]
    split_ifs with hsame hmid
    · have hq := queryIntraBlock_correct hlr hr hsame
      exact ⟨hq.1, hq.2.1, hq.2.2.1, by omega⟩
    · simp only [TimeM.ret_bind, TimeM.time_bind]
      have hL_end_lt : (l / b + 1) * b - 1 < n := by
        have h1 : (l / b + 1) * b ≤ (r / b) * b := Nat.mul_le_mul_right b (by omega)
        have h2 : (r / b) * b ≤ r := Nat.div_mul_le_self r b
        omega
      have hl_le_end : l ≤ (l / b + 1) * b - 1 := by
        have h1 := Nat.div_add_mod l b
        have h2 := Nat.mod_lt l hb
        rw [Nat.mul_comm] at h1; rw [Nat.add_mul, Nat.one_mul]; omega
      have hL_same : l / b = ((l / b + 1) * b - 1) / b := by
        have heq : (l / b + 1) * b - 1 = (l / b) * b + (b - 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [heq, Nat.mul_comm (l / b) b, Nat.mul_add_div (by omega : 0 < b),
          Nat.div_eq_of_lt (show b - 1 < b by omega), Nat.add_zero]
      have hR_start_le : (r / b) * b ≤ r := Nat.div_mul_le_self r b
      have hR_same : ((r / b) * b) / b = r / b := Nat.mul_div_cancel _ hb
      have hqL := queryIntraBlock_correct hl_le_end hL_end_lt hL_same
      have hqR := queryIntraBlock_correct hR_start_le hr hR_same
      have hbr_lt_M' : r / b < rmqNumBlocks arr.size := hbr_lt_M
      have hqM := queryBlocks_correct (arr := arr) (bl := l / b + 1) (br := r / b - 1)
        (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hbr_lt_M')
      change (let k := (queryIntraBlock (buildRMQ arr).ret l ((l / b + 1) * b - 1)).ret
        l ≤ k ∧ k ≤ (l / b + 1) * b - 1 ∧
        (∀ j, l ≤ j → j ≤ (l / b + 1) * b - 1 → arr.getD k 0 ≤ arr.getD j 0) ∧
        (queryIntraBlock (buildRMQ arr).ret l ((l / b + 1) * b - 1)).time = 3) at hqL
      change (let k := (queryIntraBlock (buildRMQ arr).ret ((r / b) * b) r).ret
        (r / b) * b ≤ k ∧ k ≤ r ∧
        (∀ j, (r / b) * b ≤ j → j ≤ r → arr.getD k 0 ≤ arr.getD j 0) ∧
        (queryIntraBlock (buildRMQ arr).ret ((r / b) * b) r).time = 3) at hqR
      change (let k := (queryBlocks (buildRMQ arr).ret (l / b + 1) (r / b - 1)).ret
        (l / b + 1) * b ≤ k ∧ k < min n ((r / b - 1 + 1) * b) ∧
        (∀ j, (l / b + 1) * b ≤ j → j < min n ((r / b - 1 + 1) * b) →
          arr.getD k 0 ≤ arr.getD j 0) ∧
        (queryBlocks (buildRMQ arr).ret (l / b + 1) (r / b - 1)).time = 6) at hqM
      rw [hidx_arr]
      have h2a := argMin2_spec arr (queryIntraBlock (buildRMQ arr).ret l ((l / b + 1) * b - 1)).ret
        (queryIntraBlock (buildRMQ arr).ret ((r / b) * b) r).ret
      have h2b := argMin2_spec arr
        (argMin2 arr (queryIntraBlock (buildRMQ arr).ret l ((l / b + 1) * b - 1)).ret
          (queryIntraBlock (buildRMQ arr).ret ((r / b) * b) r).ret).ret
        (queryBlocks (buildRMQ arr).ret (l / b + 1) (r / b - 1)).ret
      have hrb_pos : 1 ≤ r / b :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_trans (Nat.zero_lt_succ _) hmid)
      have hmul_sub : (r / b - 1 + 1) * b = (r / b) * b := by rw [Nat.sub_add_cancel hrb_pos]
      have hmul_lr : (l / b + 1) * b ≤ (r / b) * b := Nat.mul_le_mul_right b (by omega)
      refine ⟨?_, ?_, ?_, by omega⟩
      · rcases h2b.1 with h | h <;> rw [h]
        · rcases h2a.1 with h' | h' <;> rw [h'] <;> omega
        · have := hqM.1; omega
      · rcases h2b.1 with h | h <;> rw [h]
        · rcases h2a.1 with h' | h' <;> rw [h'] <;> omega
        · have := hqM.2.1; rw [hmul_sub] at this; omega
      · intro j hj1 hj2
        by_cases hjL : j ≤ (l / b + 1) * b - 1
        · exact (h2b.2.1.trans h2a.2.1).trans (hqL.2.2.1 j hj1 hjL)
        · by_cases hjR : (r / b) * b ≤ j
          · exact (h2b.2.1.trans h2a.2.2.1).trans (hqR.2.2.1 j hjR hj2)
          · exact h2b.2.2.1.trans (hqM.2.2.1 j (by omega) (by rw [hmul_sub]; omega))
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure]
      have hbr_eq : r / b = l / b + 1 := by omega
      have hL_end_lt : (l / b + 1) * b - 1 < n := by
        have h2 : (r / b) * b ≤ r := Nat.div_mul_le_self r b
        rw [hbr_eq] at h2; omega
      have hl_le_end : l ≤ (l / b + 1) * b - 1 := by
        have h1 := Nat.div_add_mod l b
        have h2 := Nat.mod_lt l hb
        rw [Nat.mul_comm] at h1; rw [Nat.add_mul, Nat.one_mul]; omega
      have hL_same : l / b = ((l / b + 1) * b - 1) / b := by
        have heq : (l / b + 1) * b - 1 = (l / b) * b + (b - 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [heq, Nat.mul_comm (l / b) b, Nat.mul_add_div (by omega : 0 < b),
          Nat.div_eq_of_lt (show b - 1 < b by omega), Nat.add_zero]
      have hR_start_le : (r / b) * b ≤ r := Nat.div_mul_le_self r b
      have hR_same : ((r / b) * b) / b = r / b := Nat.mul_div_cancel _ hb
      have hqL := queryIntraBlock_correct hl_le_end hL_end_lt hL_same
      have hqR := queryIntraBlock_correct hR_start_le hr hR_same
      change (let k := (queryIntraBlock (buildRMQ arr).ret l ((l / b + 1) * b - 1)).ret
        l ≤ k ∧ k ≤ (l / b + 1) * b - 1 ∧
        (∀ j, l ≤ j → j ≤ (l / b + 1) * b - 1 → arr.getD k 0 ≤ arr.getD j 0) ∧
        (queryIntraBlock (buildRMQ arr).ret l ((l / b + 1) * b - 1)).time = 3) at hqL
      change (let k := (queryIntraBlock (buildRMQ arr).ret ((r / b) * b) r).ret
        (r / b) * b ≤ k ∧ k ≤ r ∧
        (∀ j, (r / b) * b ≤ j → j ≤ r → arr.getD k 0 ≤ arr.getD j 0) ∧
        (queryIntraBlock (buildRMQ arr).ret ((r / b) * b) r).time = 3) at hqR
      have hbr_mul : (r / b) * b = (l / b + 1) * b := by rw [hbr_eq]
      rw [hidx_arr]
      have h2a := argMin2_spec arr (queryIntraBlock (buildRMQ arr).ret l ((l / b + 1) * b - 1)).ret
        (queryIntraBlock (buildRMQ arr).ret ((r / b) * b) r).ret
      refine ⟨?_, ?_, ?_, by omega⟩
      · rcases h2a.1 with h | h <;> rw [h] <;> omega
      · rcases h2a.1 with h | h <;> rw [h] <;> omega
      · intro j hj1 hj2
        by_cases hjL : j ≤ (l / b + 1) * b - 1
        · exact h2a.2.1.trans (hqL.2.2.1 j hj1 hjL)
        · exact h2a.2.2.1.trans (hqR.2.2.1 j (by rw [hbr_eq]; omega) hj2)

end Papers.arxiv_1901_10722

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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_1911_00044.Weights
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Algorithm 1 Definition and Phase 1 Analysis (`arXiv:1911.00044`)

This module defines the executable state machine for Algorithm 1 (`alg:edgemin-st`,
`main.tex:595-654`), its loop invariant `Alg1Inv`, and the exact Phase 1 (fusion reversal)
transition theorem:

* `Alg1State`, `alg1Init`, `alg1Phase1`, `alg1Reclassify`, `alg1EnqueueOne`, `alg1EnqueueLoop`,
  `alg1ProcessQueue`, `alg1Iter`, `alg1RunUpTo`, `alg1Run`, `alg1Order`.
* `fusibleNodes`, `Alg1Inv`, `alg1Init_inv`.
* `alg1Phase1_spec`: exact invariant after lines 6–12 of Algorithm 1.
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler

variable {α : Type*} [LinearOrder α]

/-! ## Algorithm 1 (`alg:edgemin-st`, `main.tex:595-654`) -/

/-- State of Algorithm 1 (`alg:edgemin-st`), carrying the algorithm variables
`(n_T, m, k*, m*, fusible, F, Q)` together with the set `generated` (`M`) of generated Weiner-link
targets, primitive operation count `steps`, early-return flag `halted`, and level `termLevel`. -/
@[ext]
structure Alg1State (α : Type*) where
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
  /-- Bitvector `F` indexed by 0-based rightmost leaf rank `rb(φ)`. -/
  F : ℕ → Bool
  /-- Queue `Q` of nodes at the current level with siblings. -/
  Q : List (List α)
  /-- Set `M` of all nodes `ψ` for which a Weiner link `(φ, ψ, c)` has been generated. -/
  generated : Finset (List α)
  /-- Total count of primitive constant-time rotation-trie operations executed. -/
  steps : ℕ
  /-- Whether early termination (`n_T ≥ m*`, lines 27–28) has triggered. -/
  halted : Bool
  /-- Last outer-loop level entered (`0` before the loop starts). -/
  termLevel : ℕ

/-- Initial state of Algorithm 1 (lines 1–4, `main.tex:602-605`). -/
def alg1Init (S : List α) : Alg1State α where
  nT := (rtLevel S 1).card
  m := S.length
  kStar := 1
  mStar := S.length
  fusible := 0
  F := fun _ => false
  Q := (rtLevel S 1).sort (· ≤ ·)
  generated := ∅
  steps := (rtLevel S 1).card + 1
  halted := false
  termLevel := 0

/-- Lines 8–12 of Algorithm 1: reverse old fusions along the queue `Q`. -/
def alg1ReverseLoop (S : List α) (st : Alg1State α) : List (List α) → Alg1State α
  | [] => st
  | u :: rest =>
    let rb := rtRb S u
    let st' :=
      if st.F rb then
        { st with
          m := st.m + (rtSize S (rtParent u) - 1)
          F := Function.update st.F rb false
          steps := st.steps + 1 }
      else
        { st with steps := st.steps + 1 }
    alg1ReverseLoop S st' rest

/-- Lines 6–12 of Algorithm 1: apply `fusible` and reverse old fusions. -/
def alg1Phase1 (S : List α) (st : Alg1State α) : Alg1State α :=
  let st0 := { st with m := st.m - st.fusible, fusible := 0 }
  alg1ReverseLoop S st0 st.Q

/-- Lines 17–22 of Algorithm 1: reclassify edges for a popped node `u`. -/
def alg1Reclassify (S : List α) (st : Alg1State α) (u : List α) : Alg1State α :=
  match (weinerChars S u).sort (· ≤ ·) with
  | [c] =>
    let v := weinerTarget S u c
    let st1 :=
      if ¬ rtHasSiblings S v then
        { st with m := st.m - (rtSize S u - 1) }
      else
        { st with fusible := st.fusible + (rtSize S u - 1) }
    { st1 with F := Function.update st1.F (rtRb S u) true }
  | _ => st

/-- Single Weiner-link step (body of lines 23–29 of Algorithm 1). -/
def alg1EnqueueOne (S : List α) (u : List α) (st : Alg1State α) (c : α) : Alg1State α :=
  let v := weinerTarget S u c
  let st1 := { st with generated := insert v st.generated, steps := st.steps + 1 }
  if rtHasSiblings S v then
    if rtHasRightSibling S v then
      let nT' := st1.nT + 1
      if nT' ≥ st1.mStar then
        { st1 with nT := nT', halted := true }
      else
        { st1 with nT := nT', Q := st1.Q ++ [v] }
    else
      { st1 with Q := st1.Q ++ [v] }
  else
    st1

/-- Lines 23–29 of Algorithm 1: process all outgoing Weiner links of `u` (with early halt). -/
def alg1EnqueueLoop (S : List α) (u : List α) (st : Alg1State α) : List α → Alg1State α
  | [] => st
  | c :: cs =>
    if st.halted then st
    else alg1EnqueueLoop S u (alg1EnqueueOne S u st c) cs

/-- Lines 13–29 of Algorithm 1: pop all elements of `Q`, reclassify, and enqueue next level. -/
def alg1ProcessQueue (S : List α) (st : Alg1State α) : List (List α) → Alg1State α
  | [] => st
  | u :: rest =>
    if st.halted then st
    else
      let st1 := alg1Reclassify S st u
      let st2 := alg1EnqueueLoop S u st1 ((weinerChars S u).sort (· ≤ ·))
      alg1ProcessQueue S st2 rest

/-- One complete outer-loop iteration `k` of Algorithm 1 (lines 5–32). -/
def alg1Iter (S : List α) (k : ℕ) (st : Alg1State α) : Alg1State α :=
  let st1 := alg1Phase1 S st
  let st2 := alg1ProcessQueue S { st1 with Q := [] } st.Q
  if st2.halted then
    { st2 with termLevel := k }
  else
    let st3 := { st2 with steps := st2.steps + 1, termLevel := k }
    if st3.m < st3.mStar then
      { st3 with kStar := k, mStar := st3.m }
    else
      st3

/-- State of Algorithm 1 after running outer-loop iterations `1, …, k` (stopping if halted). -/
def alg1RunUpTo (S : List α) : ℕ → Alg1State α
  | 0 => alg1Init S
  | k + 1 =>
    let st := alg1RunUpTo S k
    if st.halted then st else alg1Iter S (k + 1) st

/-- Final state of Algorithm 1 after the loop `for k ← 1 to |S| - 1`. -/
def alg1Run (S : List α) : Alg1State α :=
  alg1RunUpTo S (S.length - 1)

/-- The optimal order `k*` returned by Algorithm 1 (`alg:edgemin-st`). -/
def alg1Order (S : List α) : ℕ :=
  (alg1Run S).kStar

/-- Initial `halted` flag of `alg1Init` is `false`. -/
@[simp]
theorem alg1Init_halted (S : List α) : (alg1Init S).halted = false := by rfl

/-- Initial best order `kStar` of `alg1Init` is `1`. -/
@[simp]
theorem alg1Init_kStar (S : List α) : (alg1Init S).kStar = 1 := by rfl

/-- Initial best edge count `mStar` of `alg1Init` is `S.length`. -/
@[simp]
theorem alg1Init_mStar (S : List α) : (alg1Init S).mStar = S.length := by rfl

/-- Initial `nT` of `alg1Init` is `(rtLevel S 1).card`. -/
@[simp]
theorem alg1Init_nT (S : List α) : (alg1Init S).nT = (rtLevel S 1).card := by rfl

/-- Initial `steps` of `alg1Init` is `(rtLevel S 1).card + 1`. -/
@[simp]
theorem alg1Init_steps (S : List α) : (alg1Init S).steps = (rtLevel S 1).card + 1 := by rfl

/-- Initial `generated` set of `alg1Init` is empty. -/
@[simp]
theorem alg1Init_generated (S : List α) : (alg1Init S).generated = ∅ := by rfl

/-- Initial `termLevel` of `alg1Init` is `0`. -/
@[simp]
theorem alg1Init_termLevel (S : List α) : (alg1Init S).termLevel = 0 := by rfl

/-- `alg1EnqueueLoop` on an empty character list leaves the state unchanged. -/
@[simp]
theorem alg1EnqueueLoop_nil (S : List α) (u : List α) (st : Alg1State α) :
    alg1EnqueueLoop S u st [] = st := by rfl

/-- `alg1EnqueueLoop` stops immediately when `st.halted = true`. -/
theorem alg1EnqueueLoop_of_halted (S : List α) (u : List α) {st : Alg1State α}
    (hh : st.halted = true) (cs : List α) :
    alg1EnqueueLoop S u st cs = st := by
  cases cs with
  | nil => rfl
  | cons c rest => simp [alg1EnqueueLoop, hh]

/-- `alg1EnqueueLoop` steps through `alg1EnqueueOne` when `st.halted = false`. -/
theorem alg1EnqueueLoop_cons_of_not_halted (S : List α) (u : List α) {st : Alg1State α}
    (hnh : st.halted = false) (c : α) (rest : List α) :
    alg1EnqueueLoop S u st (c :: rest) = alg1EnqueueLoop S u (alg1EnqueueOne S u st c) rest := by
  simp [alg1EnqueueLoop, hnh]

/-- `alg1ProcessQueue` on an empty queue leaves the state unchanged. -/
@[simp]
theorem alg1ProcessQueue_nil (S : List α) (st : Alg1State α) :
    alg1ProcessQueue S st [] = st := by rfl

/-- `alg1ProcessQueue` stops immediately when `st.halted = true`. -/
theorem alg1ProcessQueue_of_halted (S : List α) {st : Alg1State α}
    (hh : st.halted = true) (l : List (List α)) :
    alg1ProcessQueue S st l = st := by
  cases l with
  | nil => rfl
  | cons u rest => simp [alg1ProcessQueue, hh]

/-- `alg1ProcessQueue` processes the head node via `alg1Reclassify` and `alg1EnqueueLoop`
when `st.halted = false`. -/
theorem alg1ProcessQueue_cons_of_not_halted (S : List α) {st : Alg1State α}
    (hnh : st.halted = false) (u : List α) (rest : List (List α)) :
    alg1ProcessQueue S st (u :: rest) =
      alg1ProcessQueue S
        (alg1EnqueueLoop S u (alg1Reclassify S st u) ((weinerChars S u).sort (· ≤ ·))) rest := by
  simp [alg1ProcessQueue, hnh]

/-- Result of `alg1Iter` when Phase 2 triggers early termination. -/
theorem alg1Iter_of_halted (S : List α) (k : ℕ) (st : Alg1State α)
    (hh : (alg1ProcessQueue S { alg1Phase1 S st with Q := [] } st.Q).halted = true) :
    alg1Iter S k st =
      { alg1ProcessQueue S { alg1Phase1 S st with Q := [] } st.Q with termLevel := k } := by
  simp [alg1Iter, hh]

/-- Result of `alg1Iter` when Phase 2 completes without halting and improves `m*`. -/
theorem alg1Iter_of_not_halted_lt (S : List α) (k : ℕ) (st : Alg1State α)
    (hnh : (alg1ProcessQueue S { alg1Phase1 S st with Q := [] } st.Q).halted = false)
    (hlt : (alg1ProcessQueue S { alg1Phase1 S st with Q := [] } st.Q).m <
      (alg1ProcessQueue S { alg1Phase1 S st with Q := [] } st.Q).mStar) :
    let st2 := alg1ProcessQueue S { alg1Phase1 S st with Q := [] } st.Q
    alg1Iter S k st =
      { st2 with steps := st2.steps + 1, termLevel := k, kStar := k, mStar := st2.m } := by
  simp [alg1Iter, hnh, hlt]

/-- Result of `alg1Iter` when Phase 2 completes without halting and does not improve `m*`. -/
theorem alg1Iter_of_not_halted_ge (S : List α) (k : ℕ) (st : Alg1State α)
    (hnh : (alg1ProcessQueue S { alg1Phase1 S st with Q := [] } st.Q).halted = false)
    (hge : ¬ (alg1ProcessQueue S { alg1Phase1 S st with Q := [] } st.Q).m <
      (alg1ProcessQueue S { alg1Phase1 S st with Q := [] } st.Q).mStar) :
    let st2 := alg1ProcessQueue S { alg1Phase1 S st with Q := [] } st.Q
    alg1Iter S k st = { st2 with steps := st2.steps + 1, termLevel := k } := by
  simp [alg1Iter, hnh, hge]

/-- `alg1RunUpTo S 0` is the initial state `alg1Init S`. -/
@[simp]
theorem alg1RunUpTo_zero (S : List α) : alg1RunUpTo S 0 = alg1Init S := by rfl

/-- `alg1RunUpTo` stays fixed once halted. -/
theorem alg1RunUpTo_succ_of_halted (S : List α) (k : ℕ)
    (hh : (alg1RunUpTo S k).halted = true) :
    alg1RunUpTo S (k + 1) = alg1RunUpTo S k := by
  simp [alg1RunUpTo, hh]

/-- `alg1RunUpTo` advances by one `alg1Iter` step when not yet halted. -/
theorem alg1RunUpTo_succ_of_not_halted (S : List α) (k : ℕ)
    (hnh : (alg1RunUpTo S k).halted = false) :
    alg1RunUpTo S (k + 1) = alg1Iter S (k + 1) (alg1RunUpTo S k) := by
  simp [alg1RunUpTo, hnh]

/-- `alg1Run S` equals `alg1RunUpTo S (S.length - 1)`. -/
theorem alg1Run_eq_runUpTo (S : List α) : alg1Run S = alg1RunUpTo S (S.length - 1) := by rfl

/-- `alg1Order S` is the `kStar` field of `alg1Run S`. -/
theorem alg1Order_eq_kStar (S : List α) : alg1Order S = (alg1Run S).kStar := by rfl

/-- `alg1EnqueueOne` preserves `kStar` and `mStar`. -/
theorem alg1EnqueueOne_kStar_mStar (S : List α) (u : List α) (st : Alg1State α) (c : α) :
    (alg1EnqueueOne S u st c).kStar = st.kStar ∧ (alg1EnqueueOne S u st c).mStar = st.mStar := by
  dsimp only [alg1EnqueueOne]; split_ifs <;> exact ⟨rfl, rfl⟩

/-- Equation lemma for `alg1Phase1`. -/
theorem alg1Phase1_eq (S : List α) (st : Alg1State α) :
    alg1Phase1 S st = alg1ReverseLoop S { st with m := st.m - st.fusible, fusible := 0 } st.Q := by
  rfl

/-! ## Loop invariant `Alg1Inv` -/

/-- Set of nodes at level `k` having a unique Weiner link whose target has siblings
(the exact contributors to `fusible`). -/
def fusibleNodes (S : List α) (k : ℕ) : Finset (List α) :=
  (rtLevel S k).filter fun u =>
    ∃ c ∈ weinerChars S u, HasUniqueWeinerLink S u ∧ rtHasSiblings S (weinerTarget S u c)

/-- Membership characterization for `fusibleNodes`. -/
theorem mem_fusibleNodes_iff {S : List α} {k : ℕ} {u : List α} :
    u ∈ fusibleNodes S k ↔ u ∈ rtLevel S k ∧
      ∃ c ∈ weinerChars S u, HasUniqueWeinerLink S u ∧ rtHasSiblings S (weinerTarget S u c) := by
  simp [fusibleNodes]

/-- The full loop invariant maintained by Algorithm 1 at the end of iteration `k`
(`0 ≤ k ≤ |S| - 1`, when `st.halted = false`). -/
structure Alg1Inv (S : List α) (k : ℕ) (st : Alg1State α) : Prop where
  /-- The queue `Q` is duplicate-free. -/
  q_nodup : st.Q.Nodup
  /-- **Invariant 1**: `Q` contains exactly the nodes of `RT_{k+1}(S)` that have siblings. -/
  q_mem : ∀ u, u ∈ st.Q ↔ u ∈ rtLevel S (k + 1) ∧ rtHasSiblings S u
  /-- **Invariant 3**: `n_T = |RT_{k+1}(S)|`. -/
  nT_eq : st.nT = (rtLevel S (k + 1)).card
  /-- **Invariant 2**: `m = m_k` (or `|S|` for `k = 0`). -/
  m_eq : if k = 0 then st.m = S.length else st.m = reducedEdgeCount S k
  /-- `fusible` sums `|z| - 1` over `fusibleNodes S k` (and is `0` for `k = 0`). -/
  fusible_eq : if k = 0 then st.fusible = 0 else
    st.fusible = ∑ z ∈ fusibleNodes S k, (rtSize S z - 1)
  /-- `F[p] = true` iff `p = rb(z)` for some `z ∈ RT_k(S)` with a unique Weiner link. -/
  f_eq : ∀ p, st.F p = true ↔
    k ≠ 0 ∧ ∃ z ∈ rtLevel S k, rtRb S z = p ∧ HasUniqueWeinerLink S z
  /-- `k*` and `m*` track the minimum of `m_1, …, m_k` (or `(1, |S|)` at `k = 0`). -/
  best_eq : if k = 0 then st.kStar = 1 ∧ st.mStar = S.length else
    1 ≤ st.kStar ∧ st.kStar ≤ k ∧ st.mStar = reducedEdgeCount S st.kStar ∧
      ∀ j, 1 ≤ j → j ≤ k → st.mStar ≤ reducedEdgeCount S j
  /-- Node counter never exceeds `m*` while non-halted. -/
  nT_le_mStar : st.nT ≤ st.mStar
  /-- Exact description of `generated` (`M`) after `k` completed iterations. -/
  gen_eq : ∀ v, v ∈ st.generated ↔
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ u ∈ rtLevel S j, rtHasSiblings S u ∧
      ∃ c ∈ weinerChars S u, v = weinerTarget S u c
  /-- `n_T` equals `|RT_1(S)| + |M_1|`. -/
  nT_eq_sigma_add_m1 :
    st.nT = (rtLevel S 1).card + (st.generated.filter fun v => rtHasRightSibling S v).card
  /-- Exact telescoping step-count bound in terms of `|M|`, `|M ∩ RT_{≤ k}|`, `|RT_1(S)|`, `k`. -/
  steps_le : st.steps ≤ (rtLevel S 1).card + 1 + st.generated.card +
    (st.generated.filter fun v => v.length ≤ k).card +
    (if k = 0 then 0 else (rtLevel S 1).card) + k
  /-- `termLevel` equals `k`. -/
  termLevel_eq : st.termLevel = k

/-! ## Initialization and Phase 1 specification -/

/-- For `S` null-terminated with `2 ≤ |S|`, every node at level `1` has siblings. -/
theorem rtHasSiblings_of_mem_rtLevel_one {S : List α} (hS : IsNullTerminated S)
    (h2 : 2 ≤ S.length) {u : List α} (hu : u ∈ rtLevel S 1) :
    rtHasSiblings S u := by
  have hu_len : u.length = 1 := length_of_mem_rtLevel (by omega) hu
  have hpar : rtParent u = [] := by
    have hlen := length_rtParent u
    rw [hu_len] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  rw [rtHasSiblings_iff, hpar]
  have hch : rtChildren S [] = rtLevel S 1 := by
    ext v; simp [mem_rtChildren_iff]
  rw [hch]
  have := two_le_card_rtLevel_one hS h2
  omega

/-- The initial state `alg1Init S` satisfies `Alg1Inv S 0`. -/
theorem alg1Init_inv {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length) :
    Alg1Inv S 0 (alg1Init S) where
  q_nodup := Finset.sort_nodup (rtLevel S 1) (· ≤ ·)
  q_mem u := by
    simp only [alg1Init, Finset.mem_sort]
    exact ⟨fun hu => ⟨hu, rtHasSiblings_of_mem_rtLevel_one hS h2 hu⟩, fun h => h.1⟩
  nT_eq := rfl
  m_eq := by simp [alg1Init]
  fusible_eq := by simp [alg1Init]
  f_eq p := by simp [alg1Init]
  best_eq := by simp [alg1Init]
  nT_le_mStar := card_rtLevel_le_length hS (by omega)
  gen_eq v := by
    simp only [alg1Init, Finset.notMem_empty, false_iff, not_exists, not_and]
    intro j hj1 hj0; omega
  nT_eq_sigma_add_m1 := by simp [alg1Init]
  steps_le := by simp [alg1Init]
  termLevel_eq := rfl

/-- Distinct nodes at the same level have distinct `rtRb` values. -/
theorem rtRb_injOn_rtLevel {S : List α} {k : ℕ} (hk : k ≤ S.length) :
    Set.InjOn (rtRb S) (rtLevel S k : Set (List α)) := by
  intro u hu v hv heq
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have h1 := rtRb_lt_rtLb_of_lt hk hu hv hlt
    have h2 := rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel hk hv)
    omega
  · rfl
  · have h1 := rtRb_lt_rtLb_of_lt hk hv hu hgt
    have h2 := rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel hk hu)
    omega

/-- For `u ∈ RT_k(S)` with `k ≥ 1`, `rtRb S u = rtRb S z` for some `z ∈ RT_{k-1}(S)` iff
`z = rtParent u` and `u` is the rightmost child of `z`. -/
theorem rtRb_eq_prev_level_iff {S : List α} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ S.length)
    {u z : List α} (hu : u ∈ rtLevel S k) (hz : z ∈ rtLevel S (k - 1)) :
    rtRb S u = rtRb S z ↔ z = rtParent u ∧ rtIsRightmostSibling S u := by
  have hk_eq : (k - 1) + 1 = k := by omega
  have hu' : u ∈ rtLevel S ((k - 1) + 1) := hk_eq.symm ▸ hu
  have hp : rtParent u ∈ rtLevel S (k - 1) := rtParent_mem_rtLevel (by omega) hu'
  have huN := mem_rtNodes_of_mem_rtLevel hkn hu
  have hzN := mem_rtNodes_of_mem_rtLevel (by omega) hz
  constructor
  · intro heq
    have hz_eq : z = rtParent u := by
      rcases lt_trichotomy z (rtParent u) with hlt | rfl | hgt
      · have h1 := rtRb_lt_rtLb_of_lt (by omega) hz hp hlt
        have h2 := rtInterval_subset_of_prefix huN (rtParent_prefix u)
        have h3 := rtLb_le_rtRb huN
        omega
      · rfl
      · have h1 := rtRb_lt_rtLb_of_lt (by omega) hp hz hgt
        have h2 := rtInterval_subset_of_prefix huN (rtParent_prefix u)
        have h3 := rtLb_le_rtRb hzN
        omega
    refine ⟨hz_eq, ?_⟩
    rw [rtIsRightmostSibling_iff_rtRb_eq (by omega) hu', ← hz_eq]
    exact heq
  · rintro ⟨rfl, hrm⟩
    exact (rtIsRightmostSibling_iff_rtRb_eq (by omega) hu').mp hrm

/-- Effect of `alg1ReverseLoop` on a duplicate-free list `l ⊆ RT_k(S)`. -/
theorem alg1ReverseLoop_spec {S : List α} {k : ℕ} (hkn : k ≤ S.length)
    (st : Alg1State α) (l : List (List α))
    (hl_nd : l.Nodup) (hl_sub : ∀ u ∈ l, u ∈ rtLevel S k) :
    let st' := alg1ReverseLoop S st l
    st'.nT = st.nT ∧ st'.kStar = st.kStar ∧ st'.mStar = st.mStar ∧
    st'.fusible = st.fusible ∧ st'.Q = st.Q ∧ st'.generated = st.generated ∧
    st'.halted = st.halted ∧ st'.termLevel = st.termLevel ∧
    st'.steps = st.steps + l.length ∧
    st'.m = st.m + ∑ u ∈ l.toFinset.filter (fun u => st.F (rtRb S u) = true),
      (rtSize S (rtParent u) - 1) ∧
    (∀ p, st'.F p = if ∃ u ∈ l, rtRb S u = p then false else st.F p) := by
  induction l generalizing st with
  | nil => simp [alg1ReverseLoop]
  | cons u rest ih =>
    rw [List.nodup_cons] at hl_nd
    have hu_lvl : u ∈ rtLevel S k := hl_sub u List.mem_cons_self
    have hrest_sub : ∀ w ∈ rest, w ∈ rtLevel S k := fun w hw =>
      hl_sub w (List.mem_cons_of_mem u hw)
    have hrb_ne : ∀ w ∈ rest, rtRb S w ≠ rtRb S u := fun w hw heq =>
      hl_nd.1 ((rtRb_injOn_rtLevel hkn (hrest_sub w hw) hu_lvl heq) ▸ hw)
    let st1 : Alg1State α :=
      if st.F (rtRb S u) then
        { st with
          m := st.m + (rtSize S (rtParent u) - 1)
          F := Function.update st.F (rtRb S u) false
          steps := st.steps + 1 }
      else
        { st with steps := st.steps + 1 }
    have hstep : alg1ReverseLoop S st (u :: rest) = alg1ReverseLoop S st1 rest := rfl
    rw [hstep]
    have hih := ih st1 hl_nd.2 hrest_sub
    have hf_rest : ∀ w ∈ rest, st1.F (rtRb S w) = st.F (rtRb S w) := by
      intro w hw
      by_cases hfu : st.F (rtRb S u) = true
      · simp [st1, hfu, Function.update_of_ne (hrb_ne w hw)]
      · simp [st1, hfu]
    have hfilt_eq : rest.toFinset.filter (fun w => st1.F (rtRb S w) = true) =
        rest.toFinset.filter (fun w => st.F (rtRb S w) = true) := by
      ext w; simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, by rwa [← hf_rest w hw]⟩,
        fun ⟨hw, h⟩ => ⟨hw, by rwa [hf_rest w hw]⟩⟩
    have hm_st1 : st1.m =
        st.m + if st.F (rtRb S u) = true then rtSize S (rtParent u) - 1 else 0 := by
      by_cases hfu : st.F (rtRb S u) = true <;> simp [st1, hfu]
    have hsteps_st1 : st1.steps = st.steps + 1 := by
      by_cases hfu : st.F (rtRb S u) = true <;> simp [st1, hfu]
    have hpres : st1.nT = st.nT ∧ st1.kStar = st.kStar ∧ st1.mStar = st.mStar ∧
        st1.fusible = st.fusible ∧ st1.Q = st.Q ∧ st1.generated = st.generated ∧
        st1.halted = st.halted ∧ st1.termLevel = st.termLevel := by
      by_cases hfu : st.F (rtRb S u) = true <;> simp [st1, hfu]
    refine ⟨hih.1.trans hpres.1, hih.2.1.trans hpres.2.1, hih.2.2.1.trans hpres.2.2.1,
      hih.2.2.2.1.trans hpres.2.2.2.1, hih.2.2.2.2.1.trans hpres.2.2.2.2.1,
      hih.2.2.2.2.2.1.trans hpres.2.2.2.2.2.1, hih.2.2.2.2.2.2.1.trans hpres.2.2.2.2.2.2.1,
      hih.2.2.2.2.2.2.2.1.trans hpres.2.2.2.2.2.2.2, ?_, ?_, ?_⟩
    · rw [hih.2.2.2.2.2.2.2.2.1, hsteps_st1, List.length_cons]; omega
    · rw [hih.2.2.2.2.2.2.2.2.2.1, hm_st1, hfilt_eq]
      have hu_not_in : u ∉ rest.toFinset := by simpa using hl_nd.1
      by_cases hfu : st.F (rtRb S u) = true
      · have hins : (u :: rest).toFinset.filter (fun w => st.F (rtRb S w) = true) =
            insert u (rest.toFinset.filter (fun w => st.F (rtRb S w) = true)) := by
          ext w; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
          exact ⟨fun ⟨h, hfw⟩ => h.elim Or.inl (fun hw => Or.inr ⟨hw, hfw⟩),
            fun h => h.elim (fun hwu => ⟨Or.inl hwu, hwu ▸ hfu⟩)
              (fun ⟨hw, hfw⟩ => ⟨Or.inr hw, hfw⟩)⟩
        rw [hins, Finset.sum_insert (fun h => hu_not_in (Finset.mem_filter.mp h).1)]
        simp only [hfu, ↓reduceIte]; omega
      · have hins : (u :: rest).toFinset.filter (fun w => st.F (rtRb S w) = true) =
            rest.toFinset.filter (fun w => st.F (rtRb S w) = true) := by
          ext w; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons]
          exact ⟨fun ⟨h, hfw⟩ => ⟨h.resolve_left (fun hwu => hfu (hwu ▸ hfw)), hfw⟩,
            fun ⟨hw, hfw⟩ => ⟨Or.inr hw, hfw⟩⟩
        rw [hins]
        have hff : st.F (rtRb S u) = false := Bool.eq_false_iff.mpr hfu
        simp only [hff, Bool.false_eq_true, ↓reduceIte]; omega
    · intro p
      rw [hih.2.2.2.2.2.2.2.2.2.2 p]
      by_cases hrest_p : ∃ w ∈ rest, rtRb S w = p
      · have hcons_p : ∃ w ∈ u :: rest, rtRb S w = p := by
          obtain ⟨w, hw, hwp⟩ := hrest_p; exact ⟨w, List.mem_cons_of_mem u hw, hwp⟩
        simp only [hrest_p, hcons_p, ↓reduceIte]
      · simp only [hrest_p, ↓reduceIte]
        by_cases hup : rtRb S u = p
        · have hcons_p : ∃ w ∈ u :: rest, rtRb S w = p := ⟨u, List.mem_cons_self, hup⟩
          simp only [hcons_p, ↓reduceIte]
          by_cases hfu : st.F (rtRb S u) = true
          · rw [← hup]; simp [st1, hfu]
          · have hff : st.F (rtRb S u) = false := Bool.eq_false_iff.mpr hfu
            rw [← hup]; simp [st1, hff]
        · have hcons_p : ¬ ∃ w ∈ u :: rest, rtRb S w = p := by
            rintro ⟨w, hw, hwp⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hup hwp
            · exact hrest_p ⟨w, hw', hwp⟩
          simp only [hcons_p, ↓reduceIte]
          by_cases hfu : st.F (rtRb S u) = true
          · simp [st1, hfu, Function.update_of_ne (Ne.symm hup)]
          · simp [st1, hfu]

/-- Exact value of `m` and `F` after Phase 1 (`alg1Phase1`) of iteration `k` (`1 ≤ k < |S|`). -/
theorem alg1Phase1_spec {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < S.length) {st : Alg1State α} (hinv : Alg1Inv S (k - 1) st) :
    let st1 := alg1Phase1 S st
    st1.nT = (rtLevel S k).card ∧ st1.kStar = st.kStar ∧ st1.mStar = st.mStar ∧
    st1.fusible = 0 ∧ st1.Q = st.Q ∧ st1.generated = st.generated ∧
    st1.halted = st.halted ∧ st1.termLevel = st.termLevel ∧
    st1.steps = st.steps + st.Q.length ∧
    st1.m = (∑ u ∈ (rtLevel S k).filter (fun u => ¬ rtHasSiblings S u), nodeWeight S u) +
      (∑ u ∈ (rtLevel S k).filter (fun u => rtHasSiblings S u), rtSize S u) ∧
    (∀ p, st1.F p = true ↔
      ∃ u ∈ rtLevel S k, ¬ rtHasSiblings S u ∧ rtRb S u = p ∧ HasUniqueWeinerLink S u) := by
  have hk_eq : (k - 1) + 1 = k := by omega
  have hQ_sub : ∀ u ∈ st.Q, u ∈ rtLevel S k := fun u hu => hk_eq ▸ (hinv.q_mem u).mp hu |>.1
  have hQ_toFinset : st.Q.toFinset = (rtLevel S k).filter (fun u => rtHasSiblings S u) := by
    ext u; rw [List.mem_toFinset, Finset.mem_filter, hinv.q_mem u, hk_eq]
  let st0 : Alg1State α := { st with m := st.m - st.fusible, fusible := 0 }
  have hrev := alg1ReverseLoop_spec (by omega) st0 st.Q hinv.q_nodup hQ_sub
  dsimp only [alg1Phase1]
  refine ⟨by rw [hrev.1]; exact hk_eq ▸ hinv.nT_eq, hrev.2.1, hrev.2.2.1, hrev.2.2.2.1,
    hrev.2.2.2.2.1, hrev.2.2.2.2.2.1, hrev.2.2.2.2.2.2.1, hrev.2.2.2.2.2.2.2.1,
    hrev.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · rw [hrev.2.2.2.2.2.2.2.2.2.1]
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hm0 : st.m = S.length := by simpa using hinv.m_eq
      have hfus0 : st.fusible = 0 := by simpa using hinv.fusible_eq
      have hf0 : ∀ p, st.F p = false := fun p =>
        Bool.eq_false_iff.mpr fun h => ((hinv.f_eq p).mp h).1 rfl
      have hfilt_empty : st.Q.toFinset.filter (fun u => st0.F (rtRb S u) = true) = ∅ := by
        ext u; simp [st0, hf0]
      have hno_nosib : (rtLevel S 1).filter (fun u => ¬ rtHasSiblings S u) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
        exact rtHasSiblings_of_mem_rtLevel_one hS (by omega)
      have hall_sib : (rtLevel S 1).filter (fun u => rtHasSiblings S u) = rtLevel S 1 := by
        ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact rtHasSiblings_of_mem_rtLevel_one hS (by omega)
      simp only [st0, hm0, hfus0, Nat.sub_zero, hfilt_empty, Finset.sum_empty, Nat.add_zero,
        hno_nosib, hall_sib, zero_add]
      exact (sum_rtSize_rtLevel hS (by omega)).symm
    · have hkm1_pos : 1 ≤ k - 1 := by omega
      have hkm1_ne : k - 1 ≠ 0 := by omega
      have hm_prev : st.m = reducedEdgeCount S (k - 1) := by simpa [hkm1_ne] using hinv.m_eq
      have hfus_prev : st.fusible = ∑ z ∈ fusibleNodes S (k - 1), (rtSize S z - 1) := by
        simpa [hkm1_ne] using hinv.fusible_eq
      have hafter_sub : st.m - st.fusible =
          ∑ z ∈ rtLevel S (k - 1), if HasUniqueWeinerLink S z then 1 else rtSize S z := by
        rw [hm_prev, lem_sumOfWeights hS hkm1_pos (by omega), hfus_prev]
        have hsum_add : (∑ z ∈ rtLevel S (k - 1),
              if HasUniqueWeinerLink S z then 1 else rtSize S z) +
            ∑ z ∈ fusibleNodes S (k - 1), (rtSize S z - 1) =
            ∑ z ∈ rtLevel S (k - 1), nodeWeight S z := by
          rw [fusibleNodes, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z hz => ?_
          have hsz_pos := rtSize_pos (mem_rtNodes_of_mem_rtLevel (by omega) hz)
          by_cases huniq : HasUniqueWeinerLink S z
          · obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp ((hasUniqueWeinerLink_iff S z).mp huniq)
            have hc : c ∈ weinerChars S z := by rw [hc_eq]; exact Finset.mem_singleton_self c
            by_cases hsib : rtHasSiblings S (weinerTarget S z c)
            · have hmem_fus : ∃ d ∈ weinerChars S z,
                  HasUniqueWeinerLink S z ∧ rtHasSiblings S (weinerTarget S z d) :=
                ⟨c, hc, huniq, hsib⟩
              have hnot_w1 : ¬ ∃ d ∈ weinerChars S z,
                  HasUniqueWeinerLink S z ∧ ¬ rtHasSiblings S (weinerTarget S z d) := by
                rintro ⟨d, hd, _, hns⟩
                have hdc : d = c := Finset.mem_singleton.mp (hc_eq ▸ hd)
                exact hns (hdc ▸ hsib)
              rw [ite_eq_left_iff.mpr (fun h => absurd huniq h),
                ite_eq_left_iff.mpr (fun h => absurd hmem_fus h),
                nodeWeight_eq_rtSize_of_not hnot_w1]
              omega
            · have hnot_fus : ¬ ∃ d ∈ weinerChars S z,
                  HasUniqueWeinerLink S z ∧ rtHasSiblings S (weinerTarget S z d) := by
                rintro ⟨d, hd, _, hs⟩
                have hdc : d = c := Finset.mem_singleton.mp (hc_eq ▸ hd)
                exact hsib (hdc ▸ hs)
              rw [ite_eq_left_iff.mpr (fun h => absurd huniq h),
                ite_eq_right_iff.mpr (fun h => absurd h hnot_fus), Nat.add_zero,
                nodeWeight_eq_one_of_unique hc huniq hsib]
          · have hnot_fus : ¬ ∃ d ∈ weinerChars S z,
                HasUniqueWeinerLink S z ∧ rtHasSiblings S (weinerTarget S z d) := by
              rintro ⟨_, _, hu, _⟩; exact huniq hu
            have hnot_w1 : ¬ ∃ d ∈ weinerChars S z,
                HasUniqueWeinerLink S z ∧ ¬ rtHasSiblings S (weinerTarget S z d) := by
              rintro ⟨_, _, hu, _⟩; exact huniq hu
            rw [ite_eq_right_iff.mpr (fun h => absurd h huniq),
              ite_eq_right_iff.mpr (fun h => absurd h hnot_fus), Nat.add_zero,
              nodeWeight_eq_rtSize_of_not hnot_w1]
        omega
      have hrev_sum :
          ∑ u ∈ st.Q.toFinset.filter (fun u => st0.F (rtRb S u) = true),
            (rtSize S (rtParent u) - 1) =
          ∑ z ∈ (rtLevel S (k - 1)).filter (fun z =>
              1 < (rtChildren S z).card ∧ HasUniqueWeinerLink S z),
            (rtSize S z - 1) := by
        refine Finset.sum_bij (fun u _ => rtParent u) ?_ ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_filter, hQ_toFinset, Finset.mem_filter] at hu
          obtain ⟨_, z, hz, hrb, huniq⟩ := (hinv.f_eq (rtRb S u)).mp hu.2
          have ⟨hz_par, _⟩ := (rtRb_eq_prev_level_iff hk1 (by omega) hu.1.1 hz).mp hrb.symm
          rw [Finset.mem_filter, ← hz_par]
          refine ⟨hz, ?_, huniq⟩
          have hs := hu.1.2
          rw [rtHasSiblings_iff, ← hz_par] at hs
          exact hs
        · intro u₁ hu₁ u₂ hu₂ hpar
          rw [Finset.mem_filter, hQ_toFinset, Finset.mem_filter] at hu₁ hu₂
          obtain ⟨_, z₁, hz₁, hrb₁, _⟩ := (hinv.f_eq (rtRb S u₁)).mp hu₁.2
          obtain ⟨_, z₂, hz₂, hrb₂, _⟩ := (hinv.f_eq (rtRb S u₂)).mp hu₂.2
          have ⟨_, hrm₁⟩ := (rtRb_eq_prev_level_iff hk1 (by omega) hu₁.1.1 hz₁).mp hrb₁.symm
          have ⟨_, hrm₂⟩ := (rtRb_eq_prev_level_iff hk1 (by omega) hu₂.1.1 hz₂).mp hrb₂.symm
          have hm₁ := mem_rtChildren_rtParent (k := k - 1) (by omega) (hk_eq.symm ▸ hu₁.1.1)
          have hm₂ := mem_rtChildren_rtParent (k := k - 1) (by omega) (hk_eq.symm ▸ hu₂.1.1)
          have h1 := (rtIsRightmostSibling_iff S u₁).mp hrm₁ u₂ (hpar.symm ▸ hm₂)
          have h2 := (rtIsRightmostSibling_iff S u₂).mp hrm₂ u₁ (hpar ▸ hm₁)
          exact le_antisymm h2 h1
        · intro z hz
          rw [Finset.mem_filter] at hz
          have hne : (rtChildren S z).Nonempty := rtChildren_nonempty (by omega) hz.1
          let u := (rtChildren S z).max' hne
          have hu_ch : u ∈ rtChildren S z := Finset.max'_mem _ hne
          have hz_len : z.length = k - 1 := length_of_mem_rtLevel (by omega) hz.1
          have hu_lvl : u ∈ rtLevel S k := by
            rw [mem_rtChildren_iff, hz_len, hk_eq] at hu_ch; exact hu_ch.1
          have hu_par : rtParent u = z := rtParent_of_mem_rtChildren (by omega) hu_ch
          have hu_rm : rtIsRightmostSibling S u := by
            rw [rtIsRightmostSibling_iff, hu_par]
            intro w hw; exact Finset.le_max' (rtChildren S z) w hw
          have hu_rb : rtRb S u = rtRb S z :=
            (rtRb_eq_prev_level_iff hk1 (by omega) hu_lvl hz.1).mpr ⟨hu_par.symm, hu_rm⟩
          refine ⟨u, ?_, hu_par⟩
          rw [Finset.mem_filter, hQ_toFinset, Finset.mem_filter]
          refine ⟨⟨hu_lvl, (rtHasSiblings_iff S u).mpr (by rw [hu_par]; exact hz.2.1)⟩, ?_⟩
          exact (hinv.f_eq (rtRb S u)).mpr ⟨hkm1_ne, z, hz.1, hu_rb.symm, hz.2.2⟩
        · intro _ _; rfl
      change st.m - st.fusible +
        ∑ u ∈ st.Q.toFinset.filter (fun u => st0.F (rtRb S u) = true),
          (rtSize S (rtParent u) - 1) = _
      rw [hafter_sub, hrev_sum]
      have hcomb :
          (∑ z ∈ rtLevel S (k - 1), if HasUniqueWeinerLink S z then 1 else rtSize S z) +
          (∑ z ∈ (rtLevel S (k - 1)).filter (fun z =>
              1 < (rtChildren S z).card ∧ HasUniqueWeinerLink S z), (rtSize S z - 1)) =
          ∑ z ∈ rtLevel S (k - 1),
            if 1 < (rtChildren S z).card then rtSize S z
            else if HasUniqueWeinerLink S z then 1 else rtSize S z := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hsz_pos := rtSize_pos (mem_rtNodes_of_mem_rtLevel (by omega) hz)
        by_cases hch : 1 < (rtChildren S z).card <;> by_cases hu : HasUniqueWeinerLink S z
        · simp only [hu, hch, and_self, ↓reduceIte]; omega
        · simp only [hu, hch, and_false, ↓reduceIte, Nat.add_zero]
        · simp only [hu, hch, false_and, ↓reduceIte, Nat.add_zero]
        · simp only [hu, hch, false_and, ↓reduceIte, Nat.add_zero]
      rw [hcomb]
      have hrhs_split :
          (∑ u ∈ (rtLevel S k).filter (fun u => ¬ rtHasSiblings S u), nodeWeight S u) +
          (∑ u ∈ (rtLevel S k).filter (fun u => rtHasSiblings S u), rtSize S u) =
          ∑ u ∈ rtLevel S k, if rtHasSiblings S u then rtSize S u else nodeWeight S u := by
        rw [add_comm, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : rtHasSiblings S u <;> simp [h]
      rw [hrhs_split, ← hk_eq, rtLevel_succ_eq_biUnion_rtChildren (by omega), Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun z hz => ?_
        have hz_len : z.length = k - 1 := length_of_mem_rtLevel (by omega) hz
        by_cases hch : 1 < (rtChildren S z).card
        · simp only [hch, ↓reduceIte]
          rw [← sum_rtSize_rtChildren (by omega) hz]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hpar := rtParent_of_mem_rtChildren (by omega) hu
          have hs : rtHasSiblings S u := (rtHasSiblings_iff S u).mpr (by rwa [hpar])
          simp only [hs, ↓reduceIte]
        · simp only [hch, ↓reduceIte]
          have hne := rtChildren_nonempty (by omega) hz
          have hcard1 : (rtChildren S z).card = 1 := by
            have := Finset.card_pos.mpr hne; omega
          obtain ⟨u, honly⟩ := Finset.card_eq_one.mp hcard1
          have hu_ch : u ∈ rtChildren S z := by rw [honly]; exact Finset.mem_singleton_self u
          have hpar := rtParent_of_mem_rtChildren (by omega) hu_ch
          have hns : ¬ rtHasSiblings S u := by
            rw [rtHasSiblings_iff, hpar, honly, Finset.card_singleton]; omega
          rw [honly, Finset.sum_singleton]
          simp only [hns, ↓reduceIte]
          have h5 := lem_oneChild hS (by omega) hz honly
          by_cases hu_wl : HasUniqueWeinerLink S z
          · simp only [hu_wl, ↓reduceIte, h5.1 hu_wl]
          · simp only [hu_wl, ↓reduceIte, h5.2 hu_wl]
            have hnot_w : ¬ ∃ c ∈ weinerChars S z,
                HasUniqueWeinerLink S z ∧ ¬ rtHasSiblings S (weinerTarget S z c) := by
              rintro ⟨_, _, h, _⟩; exact hu_wl h
            exact (nodeWeight_eq_rtSize_of_not hnot_w).symm
      · intro z₁ hz₁ z₂ hz₂ hne
        exact disjoint_rtChildren (by omega) hz₁ hz₂ hne
  · intro p
    rw [hrev.2.2.2.2.2.2.2.2.2.2 p]
    by_cases hex_q : ∃ u ∈ st.Q, rtRb S u = p
    · simp only [hex_q, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro u hu hns hrb _
      obtain ⟨w, hwQ, hrbw⟩ := hex_q
      have hw_lvl : w ∈ rtLevel S k := hQ_sub w hwQ
      have hwu : w = u := rtRb_injOn_rtLevel (by omega) hw_lvl hu (hrbw.trans hrb.symm)
      exact hns (hwu ▸ ((hinv.q_mem w).mp hwQ).2)
    · simp only [hex_q, ↓reduceIte]
      change st.F p = true ↔ _
      rw [hinv.f_eq p]
      constructor
      · rintro ⟨_, z, hz, hrb, huniq⟩
        have hne := rtChildren_nonempty (by omega) hz
        let u := (rtChildren S z).max' hne
        have hu_ch : u ∈ rtChildren S z := Finset.max'_mem _ hne
        have hz_len : z.length = k - 1 := length_of_mem_rtLevel (by omega) hz
        have hu_lvl : u ∈ rtLevel S k := by
          rw [mem_rtChildren_iff, hz_len, hk_eq] at hu_ch; exact hu_ch.1
        have hu_par : rtParent u = z := rtParent_of_mem_rtChildren (by omega) hu_ch
        have hu_rm : rtIsRightmostSibling S u := by
          rw [rtIsRightmostSibling_iff, hu_par]
          intro w hw; exact Finset.le_max' (rtChildren S z) w hw
        have hu_rb : rtRb S u = p :=
          ((rtRb_eq_prev_level_iff hk1 (by omega) hu_lvl hz).mpr ⟨hu_par.symm, hu_rm⟩).trans hrb
        have hu_ns : ¬ rtHasSiblings S u := fun hs =>
          hex_q ⟨u, (hinv.q_mem u).mpr ⟨hk_eq.symm ▸ hu_lvl, hs⟩, hu_rb⟩
        have hcard1 : (rtChildren S z).card = 1 := by
          rw [rtHasSiblings_iff, hu_par] at hu_ns
          have := Finset.card_pos.mpr hne; omega
        have honly : rtChildren S z = {u} := by
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
          have : u = w := Finset.mem_singleton.mp (hw ▸ hu_ch)
          rwa [← this] at hw
        have hwl_eq := (weinerChars_eq_of_only_child hS (by omega) hz honly).2
        refine ⟨u, hu_lvl, hu_ns, hu_rb, ?_⟩
        exact (hasUniqueWeinerLink_iff S u).mpr
          (by rw [hwl_eq]; exact (hasUniqueWeinerLink_iff S z).mp huniq)
      · rintro ⟨u, hu_lvl, hu_ns, hu_rb, hu_uniq⟩
        have hkm1_ne : k - 1 ≠ 0 := by
          intro h0
          have hk1' : k = 1 := by omega
          subst hk1'
          exact hu_ns (rtHasSiblings_of_mem_rtLevel_one hS (by omega) hu_lvl)
        have hu' : u ∈ rtLevel S ((k - 1) + 1) := hk_eq.symm ▸ hu_lvl
        have hz : rtParent u ∈ rtLevel S (k - 1) := rtParent_mem_rtLevel (by omega) hu'
        have hu_ch := mem_rtChildren_rtParent (by omega) hu'
        have hcard1 : (rtChildren S (rtParent u)).card = 1 := by
          rw [rtHasSiblings_iff] at hu_ns
          have := Finset.card_pos.mpr ⟨u, hu_ch⟩; omega
        have honly : rtChildren S (rtParent u) = {u} := by
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
          have : u = w := Finset.mem_singleton.mp (hw ▸ hu_ch)
          rwa [← this] at hw
        have hu_rm : rtIsRightmostSibling S u := by
          rw [rtIsRightmostSibling_iff, honly]; simp
        have hrb_eq : rtRb S (rtParent u) = p :=
          ((rtRb_eq_prev_level_iff hk1 (by omega) hu_lvl hz).mpr ⟨rfl, hu_rm⟩).symm.trans hu_rb
        have hwl_eq := (weinerChars_eq_of_only_child hS (by omega) hz honly).2
        refine ⟨hkm1_ne, rtParent u, hz, hrb_eq, ?_⟩
        exact (hasUniqueWeinerLink_iff S _).mpr
          (by rw [← hwl_eq]; exact (hasUniqueWeinerLink_iff S u).mp hu_uniq)

/-! ## Phase 2 single-step specifications (`alg1EnqueueOne`, `alg1Reclassify`) -/

/-- Exact effect of one Weiner-link step `alg1EnqueueOne` (lines 23–29 of Algorithm 1). -/
theorem alg1EnqueueOne_spec {S : List α} {k : ℕ} (hkn : k < S.length)
    {u : List α} (hu : u ∈ rtLevel S k) (st : Alg1State α) {c : α} (hc : c ∈ weinerChars S u)
    (hfresh : weinerTarget S u c ∉ st.generated) (hQ_fresh : weinerTarget S u c ∉ st.Q)
    (hQ_nd : st.Q.Nodup) (hhalt0 : st.halted = false) (hnT_le : st.nT ≤ st.mStar)
    (hnT_m1 : st.nT = (rtLevel S 1).card +
      (st.generated.filter fun v => rtHasRightSibling S v).card) :
    let v := weinerTarget S u c
    let st' := alg1EnqueueOne S u st c
    st'.m = st.m ∧ st'.kStar = st.kStar ∧ st'.mStar = st.mStar ∧
    st'.fusible = st.fusible ∧ st'.F = st.F ∧ st'.termLevel = st.termLevel ∧
    st'.generated = insert v st.generated ∧
    st'.steps = st.steps + 1 ∧
    st'.nT = (rtLevel S 1).card +
      (st'.generated.filter fun w => rtHasRightSibling S w).card ∧
    st'.Q.Nodup ∧
    (st'.halted = false → st'.nT ≤ st'.mStar ∧
      (∀ w, w ∈ st'.Q ↔ w ∈ st.Q ∨ (w = v ∧ rtHasSiblings S v))) ∧
    (st'.halted = true → st'.mStar ≤ st'.nT ∧ st'.nT ≤ st'.mStar + 1) := by
  have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu
  let v := weinerTarget S u c
  have hfilt_pos (hrs : rtHasRightSibling S v) :
      ((insert v st.generated).filter fun w => rtHasRightSibling S w).card =
        (st.generated.filter fun w => rtHasRightSibling S w).card + 1 := by
    rw [show (insert v st.generated).filter (fun w => rtHasRightSibling S w) =
        insert v (st.generated.filter fun w => rtHasRightSibling S w) by
      ext w; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩),
        fun h => h.elim (fun hwv => ⟨Or.inl hwv, hwv ▸ hrs⟩)
          (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩]
    exact Finset.card_insert_of_notMem fun h => hfresh (Finset.mem_filter.mp h).1
  have hfilt_neg (hnrs : ¬ rtHasRightSibling S v) :
      ((insert v st.generated).filter fun w => rtHasRightSibling S w).card =
        (st.generated.filter fun w => rtHasRightSibling S w).card := by
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun hwv => hnrs (hwv ▸ h2)), h2⟩,
      fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
  have hQ_app_nd : (st.Q ++ [v]).Nodup :=
    List.nodup_append.mpr ⟨hQ_nd, List.nodup_singleton v,
      fun x hx y hy hxy => hQ_fresh
        (by rw [List.mem_singleton.mp hy] at hxy; simpa [v, hxy] using hx)⟩
  dsimp only [alg1EnqueueOne]
  by_cases hsib : rtHasSiblings S (weinerTarget S u c)
  · by_cases hrs : rtHasRightSibling S (weinerTarget S u c)
    · by_cases hge : st.nT + 1 ≥ st.mStar
      · simp only [hsib, hrs, hge, ↓reduceIte, true_and, Bool.true_eq_false, false_implies]
        exact ⟨by rw [hfilt_pos hrs]; omega, hQ_nd, fun _ => by omega⟩
      · simp only [hsib, hrs, hge, ↓reduceIte, true_and, hhalt0, Bool.false_eq_true, false_implies,
          and_true]
        exact ⟨by rw [hfilt_pos hrs]; omega, hQ_app_nd, fun _ => ⟨by omega, fun w => by simp⟩⟩
    · simp only [hsib, hrs, ↓reduceIte, true_and, hhalt0, Bool.false_eq_true, false_implies,
        and_true]
      exact ⟨by rw [hfilt_neg hrs]; exact hnT_m1, hQ_app_nd,
        fun _ => ⟨hnT_le, fun w => by simp⟩⟩
  · have hnrs : ¬ rtHasRightSibling S (weinerTarget S u c) := by
      intro hrs
      obtain ⟨w, hw, hlt⟩ := (rtHasRightSibling_iff S (weinerTarget S u c)).mp hrs
      have hv_lvl : weinerTarget S u c ∈ rtLevel S (k + 1) := by
        have hvN := (mem_weinerChars_iff.mp hc).2
        have hv_len : (weinerTarget S u c).length = k + 1 := by
          simp [weinerTarget_of_lt (by omega : u.length < S.length), hu_len]
        exact hv_len ▸ mem_rtLevel_of_mem_rtNodes hvN
      have hv_ch := mem_rtChildren_rtParent (by omega) hv_lvl
      have hsub : ({weinerTarget S u c, w} : Finset (List α)) ⊆
          rtChildren S (rtParent (weinerTarget S u c)) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard : 2 ≤ (rtChildren S (rtParent (weinerTarget S u c))).card := by
        calc 2 = ({weinerTarget S u c, w} : Finset (List α)).card := (Finset.card_pair hlt.ne).symm
          _ ≤ (rtChildren S (rtParent (weinerTarget S u c))).card := Finset.card_le_card hsub
      exact hsib ((rtHasSiblings_iff S (weinerTarget S u c)).mpr (by omega))
    simp only [hsib, ↓reduceIte, true_and, hhalt0, Bool.false_eq_true, false_implies, and_true]
    exact ⟨by rw [hfilt_neg hnrs]; exact hnT_m1, hQ_nd,
      fun _ => ⟨hnT_le, fun w => by simp⟩⟩

/-- Exact effect of `alg1Reclassify` (lines 17–22 of Algorithm 1). -/
theorem alg1Reclassify_spec {S : List α} (st : Alg1State α) (u : List α) :
    let st' := alg1Reclassify S st u
    st'.nT = st.nT ∧ st'.kStar = st.kStar ∧ st'.mStar = st.mStar ∧
    st'.Q = st.Q ∧ st'.generated = st.generated ∧ st'.steps = st.steps ∧
    st'.halted = st.halted ∧ st'.termLevel = st.termLevel ∧
    st'.m = st.m - (if ∃ c ∈ weinerChars S u,
        HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c) then
        rtSize S u - 1 else 0) ∧
    st'.fusible = st.fusible + (if ∃ c ∈ weinerChars S u,
        HasUniqueWeinerLink S u ∧ rtHasSiblings S (weinerTarget S u c) then
        rtSize S u - 1 else 0) ∧
    (∀ p, st'.F p = if rtRb S u = p ∧ HasUniqueWeinerLink S u then true else st.F p) := by
  dsimp only [alg1Reclassify]
  cases hsort : (weinerChars S u).sort (· ≤ ·) with
  | nil =>
    have hcard0 : (weinerChars S u).card = 0 := by
      rw [← Finset.length_sort (· ≤ ·), hsort]; rfl
    have hnot_u : ¬ HasUniqueWeinerLink S u := fun h => by
      have := (hasUniqueWeinerLink_iff S u).mp h; omega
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
      by_cases hsib : rtHasSiblings S (weinerTarget S u c)
      · have hnot_ns : ¬ ∃ d ∈ weinerChars S u,
            HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u d) := by
          rintro ⟨d, hd, _, hns⟩
          rw [hwl_eq, Finset.mem_singleton] at hd; subst hd; exact hns hsib
        have hex_s : ∃ d ∈ weinerChars S u,
            HasUniqueWeinerLink S u ∧ rtHasSiblings S (weinerTarget S u d) := ⟨c, hc, huniq, hsib⟩
        simp only [hsib, not_true_eq_false, hnot_ns, hex_s, ↓reduceIte, Nat.sub_zero, true_and]
        intro p
        simp only [huniq, and_true]
        by_cases hp : rtRb S u = p
        · simp [hp]
        · simp [hp, Function.update_of_ne (Ne.symm hp)]
      · have hnot_s : ¬ ∃ d ∈ weinerChars S u,
            HasUniqueWeinerLink S u ∧ rtHasSiblings S (weinerTarget S u d) := by
          rintro ⟨d, hd, _, hs⟩
          rw [hwl_eq, Finset.mem_singleton] at hd; subst hd; exact hsib hs
        have hex_ns : ∃ d ∈ weinerChars S u,
            HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u d) :=
          ⟨c, hc, huniq, hsib⟩
        simp only [hsib, not_false_eq_true, hnot_s, hex_ns, ↓reduceIte, Nat.add_zero, true_and]
        intro p
        simp only [huniq, and_true]
        by_cases hp : rtRb S u = p
        · simp [hp]
        · simp [hp, Function.update_of_ne (Ne.symm hp)]
    | cons _ _ =>
      have hcard2 : 2 ≤ (weinerChars S u).card := by
        rw [← Finset.length_sort (· ≤ ·), hsort]; simp
      have hnot_u : ¬ HasUniqueWeinerLink S u := fun h => by
        have := (hasUniqueWeinerLink_iff S u).mp h; omega
      simp [hnot_u]

end Papers.arxiv_1911_00044

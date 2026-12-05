module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1911_07154.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `MPC` Parallel-Copy Combinator, `B`-ary Tree Geometry, and Relaxation Algebra

This module provides the foundational combinators and algebraic structures for the sublinear-memory
Massively Parallel Computation (`MPC`) simulation engine (Section 6, `main.tex:299-318`) in
Yasamin Nazari, *Sparse Hopsets in Congested Clique* (`arXiv:1911.07154`).

## Main definitions

* `mpcParallelCopy`: generic `K`-copy parallel `MPCProtocol` combinator preserving `ValidMPC`
  with identical per-machine memory `S` and round count `R`, scaling total memory by `K`.
* `mpcLevelSize`, `mpcTreeHeight`, `mpcTreeMachines`, `mpcNodeId`, `mpcDecodeNode`: explicit
  `B`-ary aggregation tree indexing on `L = ⌈(2m + n) / B⌉` leaf machines.
* `mpcDirectedItems`, `mpcSortedItems`, `mpcPartner`, `mpcSelfPos`: sorted `(2m + n)`-item
  directed edge and self-record layout grouped contiguously by vertex.
* `MPCRelaxSpec`: associative, commutative, idempotent relaxation algebra `(α, bot, op, relax)`
  plus its synchronous graph step `MPCRelaxSpec.step`.

## Main results

* `mpcParallelCopy_valid` and `mpcParallelCopy_run`: exactness and `ValidMPC` preservation.
* `mpcTreeMachines_le`: `mpcTreeMachines B L ≤ 3 * L` (`B ≥ 2`, `L ≥ 1`).
* `mpcTreeHeight_le_ceil_div_gamma`: `d = Nat.clog B L ≤ ⌈2 / γ⌉` for `B ≥ n^γ` (`n ≥ 2`).
* `card_mpcDirectedItems` and `step_eq_fold_items`: exact item count `2m + n` and equivalence
  between `MPCRelaxSpec.step` and key-grouped list folding over `mpcSortedItems`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1911_07154

universe u v

/-! ### Generic Parallel-Copy `MPCProtocol` Combinator -/

/-- Run `K` independent copies of an `M`-machine `MPCProtocol` in parallel on `K * M` machines.
Each copy `c : Fin K` operates strictly within its own block of `M` machines, preserving the
per-machine memory cap `S` and round complexity `R` while scaling total memory by `K`. -/
def mpcParallelCopy {M : ℕ} {Word State Output : Type*} (K : ℕ)
    (P : MPCProtocol M Word State Output) :
    MPCProtocol (K * M) Word State (Fin K → Output) where
  init idx inp := P.init (finProdFinEquiv.symm idx).2 inp
  stateSize := P.stateSize
  send r idx st :=
    let p := finProdFinEquiv.symm idx
    (P.send r p.2 st).map fun msg ↦ (finProdFinEquiv (p.1, msg.1), msg.2)
  recv r idx st inbox :=
    let p := finProdFinEquiv.symm idx
    P.recv r p.2 st (inbox.map fun msg ↦ ((finProdFinEquiv.symm msg.1).2, msg.2))
  output st c := P.output fun m ↦ st (finProdFinEquiv (c, m))

/-- Slice a `K * M`-machine input table to copy `c : Fin K`. -/
def mpcCopyInput {M K : ℕ} {Word : Type*} (input : Fin K → Fin M → List Word) :
    Fin (K * M) → List Word :=
  fun idx ↦ input (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

private theorem finRange_mul_flatMap {α : Type*} (K M : ℕ) (f : Fin (K * M) → List α) :
    (List.finRange (K * M)).flatMap f =
      (List.finRange K).flatMap fun c ↦
        (List.finRange M).flatMap fun m ↦ f (finProdFinEquiv (c, m)) := by
  have h1 : List.finRange (K * M) =
      (List.finRange K).flatMap fun c ↦ (List.finRange M).map fun m ↦ finProdFinEquiv (c, m) := by
    apply List.ext_getElem
    · simp [List.length_flatMap]
    · intro i h1 h2
      have hi : i < K * M := by simpa using h1
      have hM : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi
      let c : Fin K := ⟨i / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let m : Fin M := ⟨i % M, Nat.mod_lt i hM⟩
      have hLHS : (List.finRange (K * M))[i] = ⟨i, hi⟩ := List.getElem_finRange h1
      rw [hLHS]
      -- Show `(List.finRange K).flatMap ...` has length `K * M` and element `i` is `(c, m)`.
      have hgen : ∀ (k : ℕ) (g : Fin k → List (Fin (K * M))) (hg : ∀ j : Fin k, (g j).length = M)
          (p : ℕ) (hp : p < k * M),
            ((List.finRange k).flatMap g)[p]'(by simp [List.length_flatMap, hg, hp]) =
              (g ⟨p / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩)[p % M]'(by
                rw [hg]; exact Nat.mod_lt p hM) := by
        intro k
        induction k with
        | zero => intro _ _ p hp; simp at hp
        | succ k ih =>
          intro g hg p hp
          have hflat : (List.finRange (k + 1)).flatMap g =
              ((List.finRange k).flatMap fun j ↦ g j.castSucc) ++ g (Fin.last k) := by
            rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
              List.flatMap_map]
          have hlen_left : ((List.finRange k).flatMap fun j ↦ g j.castSucc).length = k * M := by
            simp [List.length_flatMap, hg]
          simp_rw [hflat]
          by_cases hlt : p < k * M
          · rw [List.getElem_append_left (by omega)]
            have hrec := ih (fun j ↦ g j.castSucc) (fun j ↦ hg j.castSucc) p hlt
            rw [hrec]
            rfl
          · rw [List.getElem_append_right (by omega)]
            have hp_div : p / M = k := by
              have hle : k * M ≤ p := by omega
              have hlt' : p < (k + 1) * M := by simpa [add_mul] using hp
              have h1 := Nat.le_div_iff_mul_le hM |>.mpr hle
              have h2 := Nat.div_lt_iff_lt_mul hM |>.mpr hlt'
              omega
            have hp_mod : p - ((List.finRange k).flatMap fun j ↦ g j.castSucc).length = p % M := by
              rw [hlen_left]
              have hdm := Nat.div_add_mod p M
              rw [hp_div, mul_comm] at hdm
              omega
            have hfin : (⟨p / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin (k + 1)) =
                Fin.last k := Fin.ext hp_div
            simp only [hfin, hp_mod]
      rw [hgen K (fun c' ↦ (List.finRange M).map fun m' ↦ finProdFinEquiv (c', m'))
        (fun _ ↦ by simp) i hi]
      simp only [List.getElem_map, List.getElem_finRange]
      ext
      dsimp only [finProdFinEquiv]
      change i = i % M + M * (i / M)
      rw [add_comm]
      exact (Nat.div_add_mod i M).symm
  rw [h1, List.flatMap_assoc]
  refine List.flatMap_congr fun c _ ↦ ?_
  rw [List.flatMap_map]

private theorem mpcParallelCopy_inboxOf {M K : ℕ} {Word State Output : Type*}
    (P : MPCProtocol M Word State Output) (r : ℕ) (st : Fin (K * M) → State)
    (c : Fin K) (j : Fin M) :
    ((mpcParallelCopy K P).inboxOf r st (finProdFinEquiv (c, j))).map
        (fun msg ↦ ((finProdFinEquiv.symm msg.1).2, msg.2)) =
      P.inboxOf r (fun m ↦ st (finProdFinEquiv (c, m))) j := by
  rw [MPCProtocol.inboxOf_eq, MPCProtocol.inboxOf_eq, List.map_flatMap, finRange_mul_flatMap]
  have hsingle : ∀ (L : List (Fin K)) (g : Fin K → List (Fin M × Word)),
      L.Nodup → c ∈ L → (∀ c' ∈ L, c' ≠ c → g c' = []) → L.flatMap g = g c := by
    intro L g hnd hc hzero
    induction L with
    | nil => cases hc
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp hc with rfl | has
      · have hrest : as.flatMap g = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro c' hc'
          exact hzero c' (List.mem_cons_of_mem c hc') (fun h ↦ hnd.1 (h ▸ hc'))
        rw [hrest, List.append_nil]
      · have ha : g a = [] :=
          hzero a List.mem_cons_self (fun h ↦ hnd.1 (h.symm ▸ has))
        rw [ha, List.nil_append]
        exact ih hnd.2 has (fun c' hc' ↦ hzero c' (List.mem_cons_of_mem a hc'))
  rw [hsingle (List.finRange K) _ (List.nodup_finRange K) (List.mem_finRange c)]
  · refine List.flatMap_congr fun m _ ↦ ?_
    dsimp only [mpcParallelCopy]
    rw [Equiv.symm_apply_apply, List.filter_map, List.map_map, List.map_map]
    have hfilt : ((fun msg : Fin (K * M) × Word ↦ decide (msg.1 = finProdFinEquiv (c, j))) ∘
        fun msg : Fin M × Word ↦ (finProdFinEquiv (c, msg.1), msg.2)) =
        fun msg : Fin M × Word ↦ decide (msg.1 = j) := by
      funext msg; simp only [Function.comp_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq, true_and]
    rw [hfilt]
    refine List.map_congr_left fun msg _ ↦ ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · intro c' _ hne
    rw [List.flatMap_eq_nil_iff]
    intro m _
    dsimp only [mpcParallelCopy]
    rw [Equiv.symm_apply_apply, List.filter_map, List.map_map, List.map_map]
    have hnil : ((P.send r m (st (finProdFinEquiv (c', m)))).filter
        ((fun msg : Fin (K * M) × Word ↦ decide (msg.1 = finProdFinEquiv (c, j))) ∘
          fun msg : Fin M × Word ↦ (finProdFinEquiv (c', msg.1), msg.2))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro msg _ hdec
      simp only [Function.comp_apply, decide_eq_true_eq, Equiv.apply_eq_iff_eq,
        Prod.mk.injEq] at hdec
      exact hne hdec.1
    rw [hnil]
    rfl

/-- State correspondence for `mpcParallelCopy`: copy `c` evolves identically to `P` on `input c`. -/
theorem mpcParallelCopy_exec {M K : ℕ} {Word State Output : Type*}
    (P : MPCProtocol M Word State Output) (input : Fin K → Fin M → List Word) :
    ∀ (r : ℕ) (c : Fin K) (m : Fin M),
      (mpcParallelCopy K P).exec (mpcCopyInput input) r (finProdFinEquiv (c, m)) =
        P.exec (input c) r m := by
  intro r
  induction r with
  | zero =>
    intro c m
    rw [MPCProtocol.exec_zero, MPCProtocol.exec_zero]
    dsimp only [mpcParallelCopy, mpcCopyInput]
    rw [Equiv.symm_apply_apply]
  | succ r ih =>
    intro c m
    rw [MPCProtocol.exec_succ, MPCProtocol.exec_succ]
    change P.recv r (finProdFinEquiv.symm (finProdFinEquiv (c, m))).2
        ((mpcParallelCopy K P).exec (mpcCopyInput input) r (finProdFinEquiv (c, m)))
        (((mpcParallelCopy K P).inboxOf r ((mpcParallelCopy K P).exec (mpcCopyInput input) r)
          (finProdFinEquiv (c, m))).map
            fun msg ↦ ((finProdFinEquiv.symm msg.1).2, msg.2)) = _
    rw [Equiv.symm_apply_apply, ih c m, mpcParallelCopy_inboxOf]
    congr 1
    have hst : (fun m' ↦ (mpcParallelCopy K P).exec (mpcCopyInput input) r
        (finProdFinEquiv (c, m'))) = P.exec (input c) r := funext (ih c)
    rw [hst]

/-- Exact output semantics of `mpcParallelCopy`. -/
theorem mpcParallelCopy_run {M K : ℕ} {Word State Output : Type*}
    (P : MPCProtocol M Word State Output) (input : Fin K → Fin M → List Word)
    (R : ℕ) (c : Fin K) :
    (mpcParallelCopy K P).run (mpcCopyInput input) R c = P.run (input c) R := by
  rw [MPCProtocol.run_eq, MPCProtocol.run_eq]
  dsimp only [mpcParallelCopy]
  congr 1
  funext m
  exact mpcParallelCopy_exec P input R c m

/-- `mpcParallelCopy` preserves `ValidMPC` with identical per-machine memory `S` and rounds `R`. -/
theorem mpcParallelCopy_valid {M K : ℕ} {Word State Output : Type*}
    (P : MPCProtocol M Word State Output) (S : ℕ) (input : Fin K → Fin M → List Word) (R : ℕ)
    (hvalid : ∀ c : Fin K, P.ValidMPC S (input c) R) :
    (mpcParallelCopy K P).ValidMPC S (mpcCopyInput input) R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro idx
    exact (hvalid (finProdFinEquiv.symm idx).1).1 (finProdFinEquiv.symm idx).2
  · intro r hr idx
    have hidx : idx = finProdFinEquiv (finProdFinEquiv.symm idx) :=
      (Equiv.apply_symm_apply _ _).symm
    rw [hidx]
    change P.stateSize ((mpcParallelCopy K P).exec (mpcCopyInput input) r
        (finProdFinEquiv ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2))) ≤ S
    rw [mpcParallelCopy_exec]
    exact (hvalid _).2.1 r hr _
  · intro r hr idx
    have hidx : idx = finProdFinEquiv (finProdFinEquiv.symm idx) :=
      (Equiv.apply_symm_apply _ _).symm
    rw [hidx]
    change ((P.send r (finProdFinEquiv.symm (finProdFinEquiv (finProdFinEquiv.symm idx))).2
        ((mpcParallelCopy K P).exec (mpcCopyInput input) r
          (finProdFinEquiv ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)))).map
        _).length ≤ S
    rw [Equiv.symm_apply_apply, List.length_map, mpcParallelCopy_exec]
    exact (hvalid _).2.2.1 r hr _
  · intro r hr idx
    have hidx : idx = finProdFinEquiv (finProdFinEquiv.symm idx) :=
      (Equiv.apply_symm_apply _ _).symm
    rw [hidx]
    have hlen : ((mpcParallelCopy K P).inboxOf r ((mpcParallelCopy K P).exec (mpcCopyInput input) r)
        (finProdFinEquiv ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2))).length =
        (P.inboxOf r (P.exec (input (finProdFinEquiv.symm idx).1) r)
          (finProdFinEquiv.symm idx).2).length := by
      have hm := mpcParallelCopy_inboxOf P r ((mpcParallelCopy K P).exec (mpcCopyInput input) r)
        (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      have hst : (fun m' ↦ (mpcParallelCopy K P).exec (mpcCopyInput input) r
          (finProdFinEquiv ((finProdFinEquiv.symm idx).1, m'))) =
          P.exec (input (finProdFinEquiv.symm idx).1) r :=
        funext (mpcParallelCopy_exec P input r _)
      rw [hst] at hm
      rw [← List.length_map (fun msg ↦ ((finProdFinEquiv.symm msg.1).2, msg.2)), hm]
    rw [hlen]
    exact (hvalid _).2.2.2 r hr _

/-! ### `B`-ary Aggregation Tree Geometry and Round/Memory Bounds -/

/-- Number of tree machines at level `ℓ` in a `B`-ary tree over `L` leaf blocks:
`⌈L / B^ℓ⌉ = (L + B^ℓ - 1) / B^ℓ`. -/
@[expose]
def mpcLevelSize (B L ℓ : ℕ) : ℕ :=
  (L + B ^ ℓ - 1) / B ^ ℓ

/-- Height `d = Nat.clog B L` of the `B`-ary tree over `L` leaf blocks. -/
@[expose]
def mpcTreeHeight (B L : ℕ) : ℕ :=
  Nat.clog B L

/-- Machine-index offset of tree level `ℓ`. -/
@[expose]
def mpcLevelOffset (B L ℓ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ℓ, mpcLevelSize B L j

/-- Total number of machines in a single `B`-ary tree over `L` leaf blocks. -/
@[expose]
def mpcTreeMachines (B L : ℕ) : ℕ :=
  mpcLevelOffset B L (mpcTreeHeight B L + 1)

/-- At level `0`, the tree has `L` leaf machines. -/
theorem mpcLevelSize_zero (B L : ℕ) : mpcLevelSize B L 0 = L := by
  simp [mpcLevelSize]

/-- Every tree level `ℓ` has at least one machine when `1 ≤ L` and `1 ≤ B`. -/
theorem one_le_mpcLevelSize {B L : ℕ} (hB : 1 ≤ B) (hL : 1 ≤ L) (ℓ : ℕ) :
    1 ≤ mpcLevelSize B L ℓ := by
  unfold mpcLevelSize
  have hpow : 1 ≤ B ^ ℓ := Nat.one_le_pow ℓ B hB
  exact Nat.div_pos (by omega) (by omega)

/-- Exact characterization `i < mpcLevelSize B L ℓ ↔ i * B^ℓ < L` for `1 ≤ B, 1 ≤ L`. -/
theorem lt_mpcLevelSize_iff {B L : ℕ} (hB : 1 ≤ B) (hL : 1 ≤ L) (ℓ i : ℕ) :
    i < mpcLevelSize B L ℓ ↔ i * B ^ ℓ < L := by
  unfold mpcLevelSize
  have hpow : 0 < B ^ ℓ := Nat.pow_pos hB
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hpow, add_mul, one_mul]
  omega

/-- The root level `d = mpcTreeHeight B L` contains exactly `1` machine when `2 ≤ B` and `1 ≤ L`.
-/
theorem mpcLevelSize_height {B L : ℕ} (hB : 2 ≤ B) (hL : 1 ≤ L) :
    mpcLevelSize B L (mpcTreeHeight B L) = 1 := by
  have hle : L ≤ B ^ mpcTreeHeight B L := Nat.le_pow_clog (by omega : 1 < B) L
  unfold mpcLevelSize
  have hpow : 0 < B ^ mpcTreeHeight B L := Nat.pow_pos (by omega)
  have h1 : 1 ≤ (L + B ^ mpcTreeHeight B L - 1) / B ^ mpcTreeHeight B L :=
    Nat.div_pos (by omega) hpow
  have h2 : (L + B ^ mpcTreeHeight B L - 1) / B ^ mpcTreeHeight B L < 2 :=
    (Nat.div_lt_iff_lt_mul hpow).mpr (by omega)
  omega

/-- Every machine in a `B`-ary tree has strictly valid parent `i / B` at level `ℓ + 1`. -/
theorem div_lt_mpcLevelSize_succ {B L : ℕ} (hB : 2 ≤ B) (hL : 1 ≤ L) {ℓ i : ℕ}
    (hi : i < mpcLevelSize B L ℓ) :
    i / B < mpcLevelSize B L (ℓ + 1) := by
  rw [lt_mpcLevelSize_iff (by omega) hL] at hi ⊢
  have hmul : (i / B) * B ≤ i := Nat.div_mul_le_self i B
  calc (i / B) * B ^ (ℓ + 1) = ((i / B) * B) * B ^ ℓ := by rw [pow_succ']; ring
    _ ≤ i * B ^ ℓ := Nat.mul_le_mul_right _ hmul
    _ < L := hi

/-- Total number of machines in a `B`-ary tree over `L` leaves is at most `3 * L` (`B ≥ 2`). -/
theorem mpcTreeMachines_le {B L : ℕ} (hB : 2 ≤ B) (hL : 1 ≤ L) :
    mpcTreeMachines B L ≤ 3 * L := by
  unfold mpcTreeMachines mpcLevelOffset
  have hterm : ∀ ℓ, mpcLevelSize B L ℓ ≤ (L - 1) / 2 ^ ℓ + 1 := by
    intro ℓ
    unfold mpcLevelSize
    have hpow2 : 2 ^ ℓ ≤ B ^ ℓ := Nat.pow_le_pow_left hB ℓ
    have hpowB : 0 < B ^ ℓ := Nat.pow_pos (by omega)
    have h1 : (L + B ^ ℓ - 1) / B ^ ℓ = (L - 1) / B ^ ℓ + 1 := by
      rw [show L + B ^ ℓ - 1 = (L - 1) + B ^ ℓ by omega, Nat.add_div_right _ hpowB]
    rw [h1]
    exact Nat.add_le_add_right (Nat.div_le_div_left hpow2 (Nat.pow_pos (by omega))) 1
  have hgeom : ∀ (a k : ℕ), ∑ j ∈ Finset.range k, a / 2 ^ j ≤ 2 * a := by
    intro a k
    induction k generalizing a with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one]
      have hdiv : ∀ j, a / 2 ^ (j + 1) = (a / 2) / 2 ^ j := fun j ↦ by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      simp_rw [hdiv]
      have hih := ih (a / 2)
      omega
  have hd_le : mpcTreeHeight B L ≤ L - 1 := by
    unfold mpcTreeHeight
    refine Nat.clog_le_of_le_pow ?_
    have hpow : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ]; omega
    exact (show L ≤ 2 ^ (L - 1) by simpa [Nat.sub_add_cancel hL] using hpow (L - 1)).trans
      (Nat.pow_le_pow_left hB (L - 1))
  calc ∑ j ∈ Finset.range (mpcTreeHeight B L + 1), mpcLevelSize B L j
      ≤ ∑ j ∈ Finset.range (mpcTreeHeight B L + 1), ((L - 1) / 2 ^ j + 1) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j ∈ Finset.range (mpcTreeHeight B L + 1), (L - 1) / 2 ^ j) +
          (mpcTreeHeight B L + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    _ ≤ 2 * (L - 1) + (L - 1 + 1) := by linarith [hgeom (L - 1) (mpcTreeHeight B L + 1)]
    _ ≤ 3 * L := by omega

/-- `O(1 / γ)` tree-height bound: when `B ≥ n^γ`, `n ≥ 2`, `0 < γ`, and `L ≤ n²`,
we have `mpcTreeHeight B L ≤ ⌈2 / γ⌉`. -/
theorem mpcTreeHeight_le_ceil_div_gamma {B L n : ℕ} {γ : ℝ} (hn2 : 2 ≤ n)
    (hγ : 0 < γ) (hBn : (n : ℝ) ^ γ ≤ (B : ℝ)) (hLn : L ≤ n * n) :
    mpcTreeHeight B L ≤ Nat.ceil (2 / γ) := by
  unfold mpcTreeHeight
  refine Nat.clog_le_of_le_pow ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hR : (L : ℝ) ≤ (B : ℝ) ^ (Nat.ceil (2 / γ)) := by
    calc (L : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hLn
      _ = (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two, sq]; push_cast; rfl
      _ ≤ (n : ℝ) ^ (γ * (Nat.ceil (2 / γ) : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
          have h1 : 2 / γ ≤ (Nat.ceil (2 / γ) : ℝ) := Nat.le_ceil _
          have h2 : γ * (2 / γ) ≤ γ * (Nat.ceil (2 / γ) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 hγ.le
          rwa [mul_div_cancel₀ _ hγ.ne'] at h2
      _ = ((n : ℝ) ^ γ) ^ (Nat.ceil (2 / γ) : ℝ) := by rw [Real.rpow_mul hn_pos.le]
      _ = ((n : ℝ) ^ γ) ^ (Nat.ceil (2 / γ)) := Real.rpow_natCast _ _
      _ ≤ (B : ℝ) ^ (Nat.ceil (2 / γ)) := pow_le_pow_left₀ (by positivity) hBn _
  exact_mod_cast hR

/-- Encode a tree node `(ℓ, i)` (`ℓ ≤ d`, `i < mpcLevelSize B L ℓ`) as a machine ID in
`Fin (mpcTreeMachines B L)`. -/
def mpcNodeId (B L : ℕ) (ℓ : Fin (mpcTreeHeight B L + 1))
    (i : Fin (mpcLevelSize B L ℓ.val)) : Fin (mpcTreeMachines B L) :=
  ⟨mpcLevelOffset B L ℓ.val + i.val, by
    unfold mpcTreeMachines
    have hsplit : mpcLevelOffset B L (mpcTreeHeight B L + 1) =
        mpcLevelOffset B L (ℓ.val + 1) +
          ∑ j ∈ Finset.Ico (ℓ.val + 1) (mpcTreeHeight B L + 1), mpcLevelSize B L j := by
      unfold mpcLevelOffset
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt ℓ.isLt)]
    have hsucc : mpcLevelOffset B L (ℓ.val + 1) =
        mpcLevelOffset B L ℓ.val + mpcLevelSize B L ℓ.val := by
      unfold mpcLevelOffset; rw [Finset.sum_range_succ]
    omega⟩

private theorem mpcLevelOffset_mono (B L : ℕ) {a b : ℕ} (hab : a ≤ b) :
    mpcLevelOffset B L a ≤ mpcLevelOffset B L b := by
  unfold mpcLevelOffset
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- `mpcNodeId` is injective on `(ℓ, i)` pairs. -/
theorem mpcNodeId_injective (B L : ℕ)
    {ℓ₁ ℓ₂ : Fin (mpcTreeHeight B L + 1)}
    {i₁ : Fin (mpcLevelSize B L ℓ₁.val)} {i₂ : Fin (mpcLevelSize B L ℓ₂.val)}
    (h : mpcNodeId B L ℓ₁ i₁ = mpcNodeId B L ℓ₂ i₂) :
    ℓ₁ = ℓ₂ ∧ i₁.val = i₂.val := by
  have hv := congrArg Fin.val h
  dsimp only [mpcNodeId] at hv
  have hℓ : ℓ₁.val = ℓ₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : mpcLevelOffset B L (ℓ₁.val + 1) ≤ mpcLevelOffset B L ℓ₂.val :=
        mpcLevelOffset_mono B L hlt
      have h2 : mpcLevelOffset B L (ℓ₁.val + 1) =
          mpcLevelOffset B L ℓ₁.val + mpcLevelSize B L ℓ₁.val := by
        unfold mpcLevelOffset; rw [Finset.sum_range_succ]
      omega
    · have h1 : mpcLevelOffset B L (ℓ₂.val + 1) ≤ mpcLevelOffset B L ℓ₁.val :=
        mpcLevelOffset_mono B L hgt
      have h2 : mpcLevelOffset B L (ℓ₂.val + 1) =
          mpcLevelOffset B L ℓ₂.val + mpcLevelSize B L ℓ₂.val := by
        unfold mpcLevelOffset; rw [Finset.sum_range_succ]
      omega
  have hℓ' : ℓ₁ = ℓ₂ := Fin.ext hℓ
  subst hℓ'
  exact ⟨rfl, by omega⟩

private theorem mpcDecodeNode_exists (B L : ℕ) (m : Fin (mpcTreeMachines B L)) :
    ∃ (ℓ : Fin (mpcTreeHeight B L + 1)) (i : Fin (mpcLevelSize B L ℓ.val)),
      mpcNodeId B L ℓ i = m := by
  have hrec : ∀ k ≤ mpcTreeHeight B L + 1, ∀ x < mpcLevelOffset B L k,
      ∃ (ℓ : Fin (mpcTreeHeight B L + 1)) (i : Fin (mpcLevelSize B L ℓ.val)),
        ℓ.val < k ∧ mpcLevelOffset B L ℓ.val + i.val = x := by
    intro k
    induction k with
    | zero => intro _ x hx; simp [mpcLevelOffset] at hx
    | succ k ih =>
      intro hk x hx
      have hsucc : mpcLevelOffset B L (k + 1) =
          mpcLevelOffset B L k + mpcLevelSize B L k := by
        unfold mpcLevelOffset; rw [Finset.sum_range_succ]
      by_cases hlt : x < mpcLevelOffset B L k
      · obtain ⟨ℓ, i, hℓk, heq⟩ := ih (by omega) x hlt
        exact ⟨ℓ, i, by omega, heq⟩
      · exact ⟨⟨k, by omega⟩, ⟨x - mpcLevelOffset B L k,
          show x - mpcLevelOffset B L k < mpcLevelSize B L k by omega⟩,
          show k < k + 1 by omega, show mpcLevelOffset B L k + (x - mpcLevelOffset B L k) =
            x by omega⟩
  obtain ⟨ℓ, i, _, heq⟩ := hrec (mpcTreeHeight B L + 1) le_rfl m.val m.isLt
  exact ⟨ℓ, i, Fin.ext heq⟩

/-- Decode any machine ID `m : Fin (mpcTreeMachines B L)` into its unique `(ℓ, i)` coordinates. -/
noncomputable def mpcDecodeNode (B L : ℕ) (m : Fin (mpcTreeMachines B L)) :
    Σ ℓ : Fin (mpcTreeHeight B L + 1), Fin (mpcLevelSize B L ℓ.val) :=
  ⟨(mpcDecodeNode_exists B L m).choose, (mpcDecodeNode_exists B L m).choose_spec.choose⟩

/-- `mpcNodeId` is a left inverse of `mpcDecodeNode`. -/
theorem mpcNodeId_decode (B L : ℕ) (m : Fin (mpcTreeMachines B L)) :
    mpcNodeId B L (mpcDecodeNode B L m).1 (mpcDecodeNode B L m).2 = m :=
  (mpcDecodeNode_exists B L m).choose_spec.choose_spec

/-- `mpcDecodeNode` is a left inverse of `mpcNodeId`. -/
theorem mpcDecodeNode_id (B L : ℕ) (ℓ : Fin (mpcTreeHeight B L + 1))
    (i : Fin (mpcLevelSize B L ℓ.val)) :
    mpcDecodeNode B L (mpcNodeId B L ℓ i) = ⟨ℓ, i⟩ := by
  have h := mpcNodeId_decode B L (mpcNodeId B L ℓ i)
  obtain ⟨h1, h2⟩ := mpcNodeId_injective B L h
  rcases hdec : mpcDecodeNode B L (mpcNodeId B L ℓ i) with ⟨ℓ', i'⟩
  rw [hdec] at h1 h2
  dsimp only at h1 h2
  subst h1
  congr 1
  exact Fin.ext h2

/-! ### Sorted Graph Item Layout (`2m + n` Directed Edge + Self Records) -/

/-- The `Finset` of all `(u, v)` items for graph `G`: self-pairs `(u, u)` and directed adjacencies
`(u, v)` (`G.Adj u v`). -/
def mpcDirectedItems {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter fun p ↦ p.1 = p.2 ∨ G.Adj p.1 p.2

/-- Exact cardinality `|mpcDirectedItems G| = 2 * edgeCount G + |V|`. -/
theorem card_mpcDirectedItems {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (mpcDirectedItems G).card = 2 * edgeCount G + Fintype.card V := by
  classical
  have hpart : mpcDirectedItems G =
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2) ∪
      (Finset.univ.filter fun p : V × V ↦ p.1 = p.2) := by
    ext p; simp only [mpcDirectedItems, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
      true_and]; tauto
  have hdisj : Disjoint (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2)
      (Finset.univ.filter fun p : V × V ↦ p.1 = p.2) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h2'] at h1'
    exact G.irrefl h1'
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hdiag : (Finset.univ.filter fun p : V × V ↦ p.1 = p.2).card = Fintype.card V := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext hEq (h1.symm.trans (hEq.trans h2))
    · intro v _; exact ⟨(v, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hadj : (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card = 2 * edgeCount G := by
    have hec : edgeCount G = G.edgeFinset.card := by
      have h1 : (G.edgeFinset : Set (Sym2 V)) = G.edgeSet := by ext e; simp
      rw [edgeCount_eq, ← h1, Set.ncard_coe_finset]
    rw [hec]
    let D := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
    have hbi : D = G.edgeFinset.biUnion fun e ↦ D.filter fun p ↦ s(p.1, p.2) = e := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, SimpleGraph.mem_edgeFinset, D]
      constructor
      · intro hp; exact ⟨s(p.1, p.2), hp.2, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    rw [show (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card = D.card from rfl, hbi,
      Finset.card_biUnion]
    · have hfib : ∀ e ∈ G.edgeFinset, (D.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          have hne : a ≠ b := hab.ne
          have hset : D.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, D,
              Finset.mem_univ, true_and, Sym2.eq_iff, Prod.ext_iff]
            constructor
            · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h2⟩
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
          rw [hset, Finset.card_pair (fun h ↦ hne (congrArg Prod.fst h))]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hadj, hdiag]

/-- Lexicographic order on `V × V` used to sort directed edge + self records contiguously by
first coordinate `u`. -/
private def pairLexLe {V : Type u} [LinearOrder V] (p q : V × V) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

private instance pairLexLe_dec {V : Type u} [LinearOrder V] :
    DecidableRel (pairLexLe (V := V)) :=
  fun p q ↦ by unfold pairLexLe; infer_instance

private theorem pairLexLe_total {V : Type u} [LinearOrder V] (p q : V × V) :
    pairLexLe p q ∨ pairLexLe q p := by
  unfold pairLexLe
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total p.2 q.2 with h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
  · exact Or.inr (Or.inl h)

private theorem pairLexLe_trans {V : Type u} [LinearOrder V] {p q r : V × V}
    (h1 : pairLexLe p q) (h2 : pairLexLe q r) : pairLexLe p r := by
  unfold pairLexLe at *
  rcases h1 with h1 | ⟨he1, h1⟩ <;> rcases h2 with h2 | ⟨he2, h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, h1.trans h2⟩

private theorem pairLexLe_antisymm {V : Type u} [LinearOrder V] {p q : V × V}
    (h1 : pairLexLe p q) (h2 : pairLexLe q p) : p = q := by
  unfold pairLexLe at *
  rcases h1 with h1 | ⟨he1, h1⟩
  · rcases h2 with h2 | ⟨he2, _⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd (he2 ▸ h1) (lt_irrefl _)
  · rcases h2 with h2 | ⟨_, h2⟩
    · exact absurd (he1 ▸ h2) (lt_irrefl _)
    · exact Prod.ext he1 (le_antisymm h1 h2)

private local instance instPairLexTrans {V : Type u} [LinearOrder V] :
    IsTrans (V × V) (pairLexLe (V := V)) := ⟨fun _ _ _ ↦ pairLexLe_trans⟩

private local instance instPairLexTotal {V : Type u} [LinearOrder V] :
    Std.Total (pairLexLe (V := V)) := ⟨pairLexLe_total⟩

private local instance instPairLexAntisymm {V : Type u} [LinearOrder V] :
    Std.Antisymm (pairLexLe (V := V)) := ⟨fun _ _ ↦ pairLexLe_antisymm⟩

/-- Sorted list of all directed edges and self-items of `G`, grouped contiguously by vertex `u`. -/
def mpcSortedItems {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : List (V × V) :=
  (mpcDirectedItems G).sort (pairLexLe (V := V))

/-- Length of `mpcSortedItems G` equals `2 * edgeCount G + |V|`. -/
theorem length_mpcSortedItems {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (mpcSortedItems G).length = 2 * edgeCount G + Fintype.card V := by
  unfold mpcSortedItems
  rw [Finset.length_sort, card_mpcDirectedItems]

/-- Membership in `mpcSortedItems G`. -/
theorem mem_mpcSortedItems_iff {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V × V) :
    p ∈ mpcSortedItems G ↔ p.1 = p.2 ∨ G.Adj p.1 p.2 := by
  unfold mpcSortedItems mpcDirectedItems
  simp [Finset.mem_sort]

/-- First coordinates of `mpcSortedItems G` are monotone in list position. -/
theorem mpcSortedItems_fst_mono {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {i j : Fin (mpcSortedItems G).length} (hij : i ≤ j) :
    ((mpcSortedItems G).get i).1 ≤ ((mpcSortedItems G).get j).1 := by
  by_cases heq : i = j
  · subst heq; exact le_rfl
  · have hlt : i.val < j.val := lt_of_le_of_ne hij (fun h ↦ heq (Fin.ext h))
    have hpw : (mpcSortedItems G).Pairwise (pairLexLe (V := V)) :=
      (mpcDirectedItems G).pairwise_sort (pairLexLe (V := V))
    have hrel := List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hlt
    rcases hrel with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le

/-- `mpcSortedItems G` has no duplicate entries. -/
theorem mpcSortedItems_nodup {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (mpcSortedItems G).Nodup :=
  (mpcDirectedItems G).sort_nodup (pairLexLe (V := V))

private theorem mpcPartner_exists {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Fin (mpcSortedItems G).length) :
    ∃ q : Fin (mpcSortedItems G).length,
      (mpcSortedItems G).get q = (((mpcSortedItems G).get p).2, ((mpcSortedItems G).get p).1) := by
  let item := (mpcSortedItems G).get p
  have hmem : (item.2, item.1) ∈ mpcSortedItems G := by
    have h1 := (mem_mpcSortedItems_iff G item).mp (List.get_mem _ p)
    rw [mem_mpcSortedItems_iff]
    rcases h1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  exact List.mem_iff_get.mp hmem

/-- Static partner-position involution on `Fin (mpcSortedItems G).length` mapping `(u, v)` to
`(v, u)`. -/
noncomputable def mpcPartner {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Fin (mpcSortedItems G).length) :
    Fin (mpcSortedItems G).length :=
  (mpcPartner_exists G p).choose

/-- `mpcPartner` maps `(u, v)` to `(v, u)`. -/
theorem mpcPartner_get {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Fin (mpcSortedItems G).length) :
    (mpcSortedItems G).get (mpcPartner G p) =
      (((mpcSortedItems G).get p).2, ((mpcSortedItems G).get p).1) :=
  (mpcPartner_exists G p).choose_spec

/-- `mpcPartner` is an involution (`mpcPartner (mpcPartner p) = p`). -/
theorem mpcPartner_involutive {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Fin (mpcSortedItems G).length) :
    mpcPartner G (mpcPartner G p) = p := by
  have hget : (mpcSortedItems G).get (mpcPartner G (mpcPartner G p)) =
    (mpcSortedItems G).get p := by
    rw [mpcPartner_get, mpcPartner_get]
  exact (List.nodup_iff_injective_get.mp (mpcSortedItems_nodup G)) hget

private theorem mpcSelfPos_exists {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∃ q : Fin (mpcSortedItems G).length, (mpcSortedItems G).get q = (u, u) :=
  List.mem_iff_get.mp ((mem_mpcSortedItems_iff G (u, u)).mpr (Or.inl rfl))

/-- Position of self-record `(u, u)` in `mpcSortedItems G`. -/
noncomputable def mpcSelfPos {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Fin (mpcSortedItems G).length :=
  (mpcSelfPos_exists G u).choose

/-- `mpcSelfPos u` indeed points to `(u, u)`. -/
theorem mpcSelfPos_get {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (mpcSortedItems G).get (mpcSelfPos G u) = (u, u) :=
  (mpcSelfPos_exists G u).choose_spec

/-! ### Commutative-Idempotent Relaxation Algebra and Segmented-Tree `MPCProtocol` -/

/-- A commutative, associative, idempotent `CONGEST` relaxation specification on vertex values `α`.
Each synchronous round updates every vertex `u` to
`val u ⊕ ⨁_{v : G.Adj u v} relax u v (val v)`. -/
structure MPCRelaxSpec (V : Type u) (α : Type v) where
  /-- Neutral element for empty aggregates. -/
  bot : α
  /-- Commutative, associative, idempotent aggregation operation. -/
  op : α → α → α
  /-- Edge-relaxation transfer from neighbor `v` to `u`. -/
  relax : V → V → α → α
  /-- Commutativity of `op`. -/
  op_comm : ∀ a b, op a b = op b a
  /-- Associativity of `op`. -/
  op_assoc : ∀ a b c, op (op a b) c = op a (op b c)
  /-- Idempotence of `op`. -/
  op_idem : ∀ a, op a a = a
  /-- Right identity of `bot`. -/
  op_bot : ∀ a, op a bot = a

namespace MPCRelaxSpec

variable {V : Type u} {α : Type v}

/-- Left identity of `bot`. -/
theorem bot_op (A : MPCRelaxSpec V α) (a : α) : A.op A.bot a = a := by
  rw [A.op_comm, A.op_bot]

/-- List fold using `A.op` starting from `A.bot`. -/
@[expose]
def fold (A : MPCRelaxSpec V α) (L : List α) : α :=
  L.foldl A.op A.bot

/-- Folding `A.op` from an arbitrary accumulator factors out the accumulator. -/
theorem foldl_eq_op (A : MPCRelaxSpec V α) (acc : α) (L : List α) :
    L.foldl A.op acc = A.op acc (A.fold L) := by
  induction L generalizing acc with
  | nil => simp [fold, A.op_bot]
  | cons x xs ih =>
    unfold fold
    rw [List.foldl_cons, List.foldl_cons, ih, ih, A.bot_op, A.op_assoc]

/-- `A.fold` distributes over list append. -/
theorem fold_append (A : MPCRelaxSpec V α) (L₁ L₂ : List α) :
    A.fold (L₁ ++ L₂) = A.op (A.fold L₁) (A.fold L₂) := by
  unfold fold
  rw [List.foldl_append, A.foldl_eq_op]
  rfl

/-- `A.fold` of a singleton list. -/
@[simp]
theorem fold_singleton (A : MPCRelaxSpec V α) (a : α) : A.fold [a] = a := by
  simp [fold, A.bot_op]

/-- `A.fold` of the empty list. -/
@[simp]
theorem fold_nil (A : MPCRelaxSpec V α) : A.fold [] = A.bot := rfl

/-- `A.fold` of a `cons`. -/
theorem fold_cons (A : MPCRelaxSpec V α) (a : α) (L : List α) :
    A.fold (a :: L) = A.op a (A.fold L) := by
  have := A.fold_append [a] L
  simpa using this

/-- `A.fold` depends only on the set of elements appearing in the list (by commutativity,
associativity, and idempotence). -/
theorem fold_eq_of_mem_iff (A : MPCRelaxSpec V α) {L₁ L₂ : List α}
    (h : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : A.fold L₁ = A.fold L₂ := by
  have habsorb : ∀ (a : α) (L : List α), a ∈ L → A.op a (A.fold L) = A.fold L := by
    intro a L ha
    induction L with
    | nil => cases ha
    | cons x xs ih =>
      rw [A.fold_cons]
      rcases List.mem_cons.mp ha with rfl | hxs
      · rw [← A.op_assoc, A.op_idem]
      · rw [← A.op_assoc, A.op_comm a x, A.op_assoc, ih hxs]
  have hsub : ∀ (M N : List α), (∀ x ∈ M, x ∈ N) → A.op (A.fold M) (A.fold N) = A.fold N := by
    intro M N hMN
    induction M with
    | nil => simp [A.bot_op]
    | cons x xs ih =>
      rw [A.fold_cons, A.op_assoc, ih (fun y hy ↦ hMN y (List.mem_cons_of_mem x hy)),
        habsorb x N (hMN x List.mem_cons_self)]
  have h1 := hsub L₁ L₂ (fun x hx ↦ (h x).mp hx)
  have h2 := hsub L₂ L₁ (fun x hx ↦ (h x).mpr hx)
  rw [A.op_comm] at h2
  exact h2.symm.trans h1

private local instance instMPCRelaxComm (A : MPCRelaxSpec V α) : Std.Commutative A.op :=
  ⟨A.op_comm⟩

private local instance instMPCRelaxAssoc (A : MPCRelaxSpec V α) : Std.Associative A.op :=
  ⟨A.op_assoc⟩

/-- Exact `Finset` fold matching `A.fold` on any list with the same membership. -/
def finsetFold (A : MPCRelaxSpec V α) {β : Type*} (s : Finset β) (f : β → α) : α :=
  s.fold A.op A.bot f

/-- `A.finsetFold` on the empty `Finset` equals `A.bot`. -/
@[simp]
theorem finsetFold_empty (A : MPCRelaxSpec V α) {β : Type*} (f : β → α) :
    A.finsetFold (∅ : Finset β) f = A.bot := by
  unfold finsetFold; simp

/-- `A.finsetFold` on `insert a s` (`a ∉ s`). -/
theorem finsetFold_insert (A : MPCRelaxSpec V α) {β : Type*} [DecidableEq β]
    {a : β} {s : Finset β} (ha : a ∉ s) (f : β → α) :
    A.finsetFold (insert a s) f = A.op (f a) (A.finsetFold s f) := by
  unfold finsetFold; exact Finset.fold_insert ha

/-- One synchronous relaxation round of `A` on graph `G`. -/
def step (A : MPCRelaxSpec V α) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (val : V → α) (u : V) : α :=
  A.op (val u) (A.finsetFold (Finset.univ.filter fun v ↦ G.Adj u v) fun v ↦ A.relax u v (val v))

/-- Unfolding lemma for `MPCRelaxSpec.step` in terms of `G.neighborFinset`. -/
theorem step_eq (A : MPCRelaxSpec V α) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (val : V → α) (u : V) :
    A.step G val u =
      A.op (val u) (A.finsetFold (G.neighborFinset u) fun v ↦ A.relax u v (val v)) := by
  unfold step
  have hnb : (Finset.univ.filter fun v ↦ G.Adj u v) = G.neighborFinset u := by
    ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [hnb]

/-- `A.fold` of `L.map f` equals `A.finsetFold s f` whenever `L` and `s` have identical elements. -/
theorem fold_map_eq_finsetFold (A : MPCRelaxSpec V α) {β : Type*}
    (L : List β) (s : Finset β) (f : β → α) (h : ∀ x, x ∈ L ↔ x ∈ s) :
    A.fold (L.map f) = A.finsetFold s f := by
  classical
  have htoList : A.fold (s.toList.map f) = A.finsetFold s f := by
    unfold finsetFold
    have hrec : ∀ (T : Finset β), A.fold (T.toList.map f) = T.fold A.op A.bot f := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.fold_insert ha, ← ih]
        have hperm : (insert a T).toList.Perm (a :: T.toList) := by
          rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
            (List.nodup_cons.mpr ⟨by simp [ha], Finset.nodup_toList _⟩)]
          intro x; simp
        have hmem : ∀ y, y ∈ (insert a T).toList.map f ↔ y ∈ (a :: T.toList).map f := fun y ↦ by
          simp only [List.mem_map]
          exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hperm.subset hx, hy⟩,
            fun ⟨x, hx, hy⟩ ↦ ⟨x, hperm.symm.subset hx, hy⟩⟩
        rw [A.fold_eq_of_mem_iff hmem, List.map_cons, A.fold_cons]
    exact hrec s
  rw [← htoList]
  refine A.fold_eq_of_mem_iff fun y ↦ ?_
  simp only [List.mem_map, Finset.mem_toList]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, (h x).mp hx, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, (h x).mpr hx, hy⟩⟩

/-- Every vertex's relaxation step `A.step G val u` equals the `A.op`-fold over all positions `p`
in `mpcSortedItems G` whose first coordinate is `u`. -/
theorem step_eq_fold_items (A : MPCRelaxSpec V α) [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (val : V → α) (u : V) :
    A.step G val u =
      A.fold (((List.finRange (mpcSortedItems G).length).filter
          fun p ↦ decide (((mpcSortedItems G).get p).1 = u)).map fun p ↦
        let item := (mpcSortedItems G).get p
        if item.1 = item.2 then val item.1 else A.relax item.1 item.2 (val item.2)) := by
  classical
  let s : Finset V := insert u (Finset.univ.filter fun v ↦ G.Adj u v)
  let f : V → α := fun v ↦ if u = v then val u else A.relax u v (val v)
  have h1 : A.step G val u = A.finsetFold s f := by
    unfold step finsetFold s
    have hu_not : u ∉ Finset.univ.filter fun v ↦ G.Adj u v := by simp
    rw [Finset.fold_insert hu_not]
    have hfu : f u = val u := by simp [f]
    rw [hfu]
    congr 1
    refine Finset.fold_congr fun v hv ↦ ?_
    have hadj : G.Adj u v := (Finset.mem_filter.mp hv).2
    simp [f, hadj.ne]
  rw [h1]
  have h2 := A.fold_map_eq_finsetFold
    (((List.finRange (mpcSortedItems G).length).filter
      fun p ↦ decide (((mpcSortedItems G).get p).1 = u)).map fun p ↦ ((mpcSortedItems G).get p).2)
    s f (fun v ↦ by
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        s, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨p, hp1, rfl⟩
        have hmem := (mem_mpcSortedItems_iff G ((mpcSortedItems G).get p)).mp (List.get_mem _ p)
        rw [hp1] at hmem
        rcases hmem with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      · intro hv
        have hmem : (u, v) ∈ mpcSortedItems G := (mem_mpcSortedItems_iff G (u, v)).mpr (by
          rcases hv with rfl | h
          · exact Or.inl rfl
          · exact Or.inr h)
        obtain ⟨p, hp⟩ := List.mem_iff_get.mp hmem
        exact ⟨p, congrArg Prod.fst hp, congrArg Prod.snd hp⟩)
  rw [← h2, List.map_map]
  refine A.fold_eq_of_mem_iff fun y ↦ ?_
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    Function.comp_apply]
  constructor
  · rintro ⟨p, hp1, rfl⟩
    refine ⟨p, hp1, ?_⟩
    dsimp only [f]
    rw [hp1]
  · rintro ⟨p, hp1, rfl⟩
    refine ⟨p, hp1, ?_⟩
    dsimp only [f]
    rw [hp1]

end MPCRelaxSpec

/-! ### Subtree Position Ranges and Key-Grouped Aggregation Lemmas -/

/-- Recover a machine ID `m` from its decoded `(ℓ, i)` coordinates. -/
theorem mpcNodeId_of_decode_eq {B L : ℕ} {m : Fin (mpcTreeMachines B L)}
    {ℓ : ℕ} (hℓ : ℓ < mpcTreeHeight B L + 1) {i : ℕ} (hi : i < mpcLevelSize B L ℓ)
    (h1 : (mpcDecodeNode B L m).1.val = ℓ) (h2 : (mpcDecodeNode B L m).2.val = i) :
    m = mpcNodeId B L ⟨ℓ, hℓ⟩ ⟨i, hi⟩ := by
  have hdec : mpcDecodeNode B L m = ⟨⟨ℓ, hℓ⟩, ⟨i, hi⟩⟩ := by
    rcases hd : mpcDecodeNode B L m with ⟨ℓm, im⟩
    rw [hd] at h1 h2
    have hℓ_eq : ℓm = ⟨ℓ, hℓ⟩ := Fin.ext h1
    subst hℓ_eq
    congr 1
    exact Fin.ext h2
  have h := mpcNodeId_decode B L m
  rw [hdec] at h
  exact h.symm

/-- Two tree machine IDs coincide iff their decoded `(level, index)` coordinates coincide. -/
theorem mpcDecodeNode_eq_iff {B L : ℕ} (m₁ m₂ : Fin (mpcTreeMachines B L)) :
    m₁ = m₂ ↔ (mpcDecodeNode B L m₁).1.val = (mpcDecodeNode B L m₂).1.val ∧
      (mpcDecodeNode B L m₁).2.val = (mpcDecodeNode B L m₂).2.val := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have hdec : mpcDecodeNode B L m₁ = mpcDecodeNode B L m₂ := by
      rcases hd1 : mpcDecodeNode B L m₁ with ⟨ℓ₁, i₁⟩
      rcases hd2 : mpcDecodeNode B L m₂ with ⟨ℓ₂, i₂⟩
      rw [hd1] at h1 h2; rw [hd2] at h1 h2
      have hℓ : ℓ₁ = ℓ₂ := Fin.ext h1
      subst hℓ
      congr 1
      exact Fin.ext h2
    rw [← mpcNodeId_decode B L m₁, ← mpcNodeId_decode B L m₂, hdec]

/-- Every item position `p : Fin N` maps into a valid leaf index `p.val / B < L`. -/
theorem div_lt_leafCount {N B : ℕ} (hB : 2 ≤ B) (p : Fin N) :
    p.val / B < mpcLevelSize B ((N + B - 1) / B) 0 := by
  rw [mpcLevelSize_zero]
  have hB0 : 0 < B := by omega
  refine (Nat.div_lt_iff_lt_mul hB0).mpr ?_
  have hdiv := Nat.div_add_mod (N + B - 1) B
  have hmod := Nat.mod_lt (N + B - 1) hB0
  have hp : p.val < N := p.isLt
  have hmul : (N + B - 1) / B * B = B * ((N + B - 1) / B) := mul_comm _ _
  omega

/-- Generic flatMap length bound via an injective key projection into a target list. -/
theorem length_flatMap_le_of_nodup_key {α β γ : Type*}
    (L : List α) (f : α → List β) (g : β → γ) (target : List γ)
    (hL : L.Nodup)
    (hf_nd : ∀ a ∈ L, ((f a).map g).Nodup)
    (hdisj : ∀ a₁ ∈ L, ∀ a₂ ∈ L, ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, g b₁ = g b₂ → a₁ = a₂)
    (hsub : ∀ a ∈ L, ∀ b ∈ f a, g b ∈ target) :
    (L.flatMap f).length ≤ target.length := by
  classical
  have hnd : ((L.flatMap f).map g).Nodup := by
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun a ha ↦ hf_nd a ha, ?_⟩
    exact hL.pairwise_of_forall_ne fun a₁ ha₁ a₂ ha₂ hne y hy₁ hy₂ ↦ by
      rcases List.mem_map.mp hy₁ with ⟨b₁, hb₁, rfl⟩
      rcases List.mem_map.mp hy₂ with ⟨b₂, hb₂, hEq⟩
      exact hne (hdisj a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ hEq.symm)
  have hfs : ((L.flatMap f).map g).toFinset ⊆ target.toFinset := by
    intro y hy
    rw [List.mem_toFinset] at hy ⊢
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    rcases List.mem_flatMap.mp hb with ⟨a, ha, hba⟩
    exact hsub a ha b hba
  calc (L.flatMap f).length = ((L.flatMap f).map g).length := (List.length_map _).symm
    _ = ((L.flatMap f).map g).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ target.toFinset.card := Finset.card_le_card hfs
    _ ≤ target.length := List.toFinset_card_le target

/-- Lookup uniqueness helper for `List.find?`. -/
theorem find?_unique_val {α β : Type*} (L : List α) (p : α → Bool) (f : α → β) (v : β)
    (hex : ∃ x ∈ L, p x = true) (huniq : ∀ x ∈ L, p x = true → f x = v) :
    ∃ x, L.find? p = some x ∧ f x = v := by
  cases hf : L.find? p with
  | none =>
    obtain ⟨x, hx, hpx⟩ := hex
    exact absurd ((List.find?_eq_none.mp hf) x hx) (by simp [hpx])
  | some x =>
    exact ⟨x, rfl, huniq x (List.mem_of_find?_eq_some hf) (List.find?_some hf)⟩

/-- Leaf item range `[j * B, min N ((j + 1) * B))` as a sorted list of positions in `Fin N`. -/
@[expose]
def mpcLeafPositions (B N j : ℕ) : List (Fin N) :=
  (List.finRange N).filter fun p ↦ decide (p.val / B = j)

/-- Membership characterization for `mpcLeafPositions`. -/
theorem mem_mpcLeafPositions_iff (B N j : ℕ) (p : Fin N) :
    p ∈ mpcLeafPositions B N j ↔ p.val / B = j := by
  simp [mpcLeafPositions]

/-- Each leaf block holds at most `B` item positions. -/
theorem mpcLeafPositions_length_le {B : ℕ} (hB : 0 < B) (N j : ℕ) :
    (mpcLeafPositions B N j).length ≤ B := by
  have hsub : ∀ x ∈ (mpcLeafPositions B N j).map Fin.val,
      x ∈ (List.range B).map (fun r ↦ j * B + r) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    rw [mpcLeafPositions, List.mem_filter] at hp
    have hdiv : p.val / B = j := decide_eq_true_eq.mp hp.2
    refine List.mem_map.mpr ⟨p.val % B, List.mem_range.mpr (Nat.mod_lt _ hB), ?_⟩
    have := Nat.div_add_mod p.val B
    rw [hdiv, mul_comm] at this
    exact this
  have hnodup : ((mpcLeafPositions B N j).map Fin.val).Nodup :=
    (List.Nodup.filter _ (List.nodup_finRange N)).map Fin.val_injective
  have hfs : ((mpcLeafPositions B N j).map Fin.val).toFinset ⊆
      ((List.range B).map (fun r ↦ j * B + r)).toFinset := by
    intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hsub x hx
  calc (mpcLeafPositions B N j).length
      = ((mpcLeafPositions B N j).map Fin.val).length := (List.length_map _).symm
    _ = ((mpcLeafPositions B N j).map Fin.val).toFinset.card :=
        (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ ((List.range B).map (fun r ↦ j * B + r)).toFinset.card := Finset.card_le_card hfs
    _ ≤ ((List.range B).map (fun r ↦ j * B + r)).length := List.toFinset_card_le _
    _ = B := by rw [List.length_map, List.length_range]

/-- Contiguous item positions covered by tree node `(ℓ, i)`. -/
@[expose]
def subtreePositions (B N ℓ i : ℕ) : List (Fin N) :=
  (List.finRange N).filter fun p ↦ decide (p.val / B ^ (ℓ + 1) = i)

/-- Level-`0` subtree positions coincide with leaf positions. -/
theorem subtreePositions_zero (B N j : ℕ) : subtreePositions B N 0 j = mpcLeafPositions B N j := by
  simp [subtreePositions, mpcLeafPositions]

/-- Membership characterization for `subtreePositions`. -/
theorem mem_subtreePositions_iff (B N ℓ i : ℕ) (p : Fin N) :
    p ∈ subtreePositions B N ℓ i ↔ p.val / B ^ (ℓ + 1) = i := by
  simp [subtreePositions]

/-- Every valid tree node `(ℓ, i)` covers at least one item position. -/
theorem subtreePositions_nonempty {B N L ℓ i : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ N)
    (hL : L = (N + B - 1) / B) (hi : i < mpcLevelSize B L ℓ) :
    subtreePositions B N ℓ i ≠ [] := by
  have hL1 : 1 ≤ L := by subst hL; exact Nat.div_pos (by omega) (by omega)
  have hiL : i * B ^ ℓ < L := (lt_mpcLevelSize_iff (by omega) hL1 ℓ i).mp hi
  have hltN : i * B ^ (ℓ + 1) < N := by
    have hmul : i * B ^ (ℓ + 1) = (i * B ^ ℓ) * B := by rw [pow_succ]; ring
    have hLB : (L - 1) * B < N := by
      subst hL
      have h1 : (N + B - 1) / B * B ≤ N + B - 1 := Nat.div_mul_le_self _ _
      have h2 : ((N + B - 1) / B - 1) * B + B = (N + B - 1) / B * B := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left B hL1)]
      omega
    rw [hmul]
    exact (Nat.mul_le_mul_right B (by omega : i * B ^ ℓ ≤ L - 1)).trans_lt hLB
  intro hnil
  have hpow : 0 < B ^ (ℓ + 1) := Nat.pow_pos (by omega)
  have hmem : (⟨i * B ^ (ℓ + 1), hltN⟩ : Fin N) ∈ subtreePositions B N ℓ i := by
    simp [subtreePositions, Nat.mul_div_cancel i hpow]
  rw [hnil] at hmem
  cases hmem

/-- The root node `(mpcTreeHeight B L, 0)` covers all positions `List.finRange N`. -/
theorem subtreePositions_root {B N L : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ N)
    (hL : L = (N + B - 1) / B) :
    subtreePositions B N (mpcTreeHeight B L) 0 = List.finRange N := by
  have hL1 : 1 ≤ L := by subst hL; exact Nat.div_pos (by omega) (by omega)
  have hle : L ≤ B ^ mpcTreeHeight B L := Nat.le_pow_clog (by omega : 1 < B) L
  have hN_le : N ≤ B ^ (mpcTreeHeight B L + 1) := by
    have hLB : N ≤ L * B := by
      subst hL
      have hdiv := Nat.div_add_mod (N + B - 1) B
      have hmod := Nat.mod_lt (N + B - 1) (by omega : 0 < B)
      have hmul : (N + B - 1) / B * B = B * ((N + B - 1) / B) := mul_comm _ _
      omega
    calc N ≤ L * B := hLB
      _ ≤ B ^ mpcTreeHeight B L * B := Nat.mul_le_mul_right B hle
      _ = B ^ (mpcTreeHeight B L + 1) := (pow_succ _ _).symm
  unfold subtreePositions
  rw [List.filter_eq_self]
  intro p _
  exact decide_eq_true_eq.mpr (Nat.div_eq_of_lt (lt_of_lt_of_le p.isLt hN_le))

/-- Every position in `subtreePositions B N ℓ i` is at least its head. -/
theorem subtreePositions_head_le {B N ℓ i : ℕ} {a : Fin N}
    (ha : (subtreePositions B N ℓ i).head? = some a) {p : Fin N}
    (hp : p ∈ subtreePositions B N ℓ i) : a ≤ p := by
  have hpw : (subtreePositions B N ℓ i).Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_lt_finRange N)
  rcases hL : subtreePositions B N ℓ i with _ | ⟨x, xs⟩
  · rw [hL] at ha; cases ha
  · rw [hL] at ha hp hpw
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rcases List.mem_cons.mp hp with rfl | hxs
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hpw).1 p hxs).le

/-- Every position in `subtreePositions B N ℓ i` is at most its last element. -/
theorem subtreePositions_le_last {B N ℓ i : ℕ} {b : Fin N}
    (hb : (subtreePositions B N ℓ i).getLast? = some b) {p : Fin N}
    (hp : p ∈ subtreePositions B N ℓ i) : p ≤ b := by
  have hpw : (subtreePositions B N ℓ i).Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_lt_finRange N)
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hp
  have hne : subtreePositions B N ℓ i ≠ [] := fun h ↦ by rw [h] at hb; cases hb
  have hlast : (subtreePositions B N ℓ i).get ⟨(subtreePositions B N ℓ i).length - 1,
      Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one⟩ = b := by
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hb
    rw [← hb, List.getLast_eq_getElem]; rfl
  rw [← hk, ← hlast]
  by_cases hlt : k.val < (subtreePositions B N ℓ i).length - 1
  · exact (List.pairwise_iff_getElem.mp hpw k.val ((subtreePositions B N ℓ i).length - 1)
      k.isLt (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) hlt).le
  · have hEq : k = ⟨(subtreePositions B N ℓ i).length - 1,
        Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one⟩ :=
      Fin.ext (show k.val = (subtreePositions B N ℓ i).length - 1 by omega)
    rw [hEq]

/-- Subtree position lists are contiguous intervals `[a, b]` in `Fin N`. -/
theorem subtreePositions_mem_iff_bounds {B N ℓ i : ℕ} {a b : Fin N}
    (ha : (subtreePositions B N ℓ i).head? = some a)
    (hb : (subtreePositions B N ℓ i).getLast? = some b) (p : Fin N) :
    p ∈ subtreePositions B N ℓ i ↔ a ≤ p ∧ p ≤ b := by
  constructor
  · intro hp; exact ⟨subtreePositions_head_le ha hp, subtreePositions_le_last hb hp⟩
  · rintro ⟨hap, hpb⟩
    have ha_mem := List.mem_of_head? ha
    have hb_mem := List.mem_of_getLast? hb
    rw [subtreePositions, List.mem_filter] at ha_mem hb_mem ⊢
    have ha_div : a.val / B ^ (ℓ + 1) = i := decide_eq_true_eq.mp ha_mem.2
    have hb_div : b.val / B ^ (ℓ + 1) = i := decide_eq_true_eq.mp hb_mem.2
    have h1 : i ≤ p.val / B ^ (ℓ + 1) := ha_div ▸ Nat.div_le_div_right hap
    have h2 : p.val / B ^ (ℓ + 1) ≤ i := hb_div ▸ Nat.div_le_div_right hpb
    exact ⟨List.mem_finRange p, decide_eq_true_eq.mpr (le_antisymm h2 h1)⟩

/-- Leftmost position of a parent `(ℓ + 1, i)` coincides with that of its leftmost child `i * B`.
-/
theorem subtreePositions_head_eq_minChild {B N L ℓ i : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ N)
    (hL : L = (N + B - 1) / B) (hi : i < mpcLevelSize B L (ℓ + 1)) :
    (subtreePositions B N (ℓ + 1) i).head? = (subtreePositions B N ℓ (i * B)).head? := by
  have hL1 : 1 ≤ L := by subst hL; exact Nat.div_pos (by omega) (by omega)
  have hcMin : i * B < mpcLevelSize B L ℓ := by
    rw [lt_mpcLevelSize_iff (by omega) hL1] at hi ⊢
    calc (i * B) * B ^ ℓ = i * B ^ (ℓ + 1) := by rw [pow_succ']; ring
      _ < L := hi
  have hneP := subtreePositions_nonempty hB hN hL hi
  have hneC := subtreePositions_nonempty hB hN hL hcMin
  obtain ⟨aP, haP⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hneP)
  obtain ⟨aC, haC⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hneC)
  rw [haP, haC]; congr 1
  have haC_in_P : aC ∈ subtreePositions B N (ℓ + 1) i := by
    have hmem := List.mem_of_head? haC
    rw [subtreePositions, List.mem_filter] at hmem ⊢
    have hdiv : aC.val / B ^ (ℓ + 1) = i * B := decide_eq_true_eq.mp hmem.2
    refine ⟨List.mem_finRange aC, decide_eq_true_eq.mpr ?_⟩
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hdiv, Nat.mul_div_cancel i (by omega)]
  have haP_le_aC : aP ≤ aC := subtreePositions_head_le haP haC_in_P
  have haP_in_C : aP ∈ subtreePositions B N ℓ (i * B) := by
    have hmem := List.mem_of_head? haP
    rw [subtreePositions, List.mem_filter] at hmem ⊢
    have hdivP : aP.val / B ^ (ℓ + 2) = i := decide_eq_true_eq.mp hmem.2
    have hdivC : aC.val / B ^ (ℓ + 1) = i * B :=
      decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_of_head? haC)).2
    have h1 : aP.val / B ^ (ℓ + 1) ≤ i * B := hdivC ▸ Nat.div_le_div_right haP_le_aC
    have h2 : i * B ≤ aP.val / B ^ (ℓ + 1) := by
      have hdiv' : (aP.val / B ^ (ℓ + 1)) / B = i := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdivP
      have := Nat.div_mul_le_self (aP.val / B ^ (ℓ + 1)) B
      rwa [hdiv'] at this
    exact ⟨List.mem_finRange aP, decide_eq_true_eq.mpr (le_antisymm h1 h2)⟩
  exact le_antisymm haP_le_aC (subtreePositions_head_le haC haP_in_C)

/-- Rightmost position of a parent `(ℓ + 1, i)` coincides with that of its rightmost child
`min (mpcLevelSize B L ℓ - 1) (i * B + B - 1)`. -/
theorem subtreePositions_last_eq_maxChild {B N L ℓ i : ℕ} (hB : 2 ≤ B) (hN : 1 ≤ N)
    (hL : L = (N + B - 1) / B) (hi : i < mpcLevelSize B L (ℓ + 1)) :
    let cMax := min (mpcLevelSize B L ℓ - 1) (i * B + B - 1)
    (subtreePositions B N (ℓ + 1) i).getLast? = (subtreePositions B N ℓ cMax).getLast? := by
  intro cMax
  have hL1 : 1 ≤ L := by subst hL; exact Nat.div_pos (by omega) (by omega)
  have hsz_pos : 1 ≤ mpcLevelSize B L ℓ := one_le_mpcLevelSize (by omega) hL1 ℓ
  have hcMin : i * B < mpcLevelSize B L ℓ := by
    rw [lt_mpcLevelSize_iff (by omega) hL1] at hi ⊢
    calc (i * B) * B ^ ℓ = i * B ^ (ℓ + 1) := by rw [pow_succ']; ring
      _ < L := hi
  have hcMax_lt : cMax < mpcLevelSize B L ℓ := by dsimp only [cMax]; omega
  have hcMax_div : cMax / B = i := by
    have hlo : i * B ≤ cMax := by dsimp only [cMax]; omega
    have hhi : cMax < (i + 1) * B := by
      have hmul : (i + 1) * B = i * B + B := by ring
      dsimp only [cMax]; omega
    have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < B)).mpr hlo
    have h2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mpr hhi
    omega
  have hneP := subtreePositions_nonempty hB hN hL hi
  have hneC := subtreePositions_nonempty hB hN hL hcMax_lt
  obtain ⟨bP, hbP⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hneP)
  obtain ⟨bC, hbC⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hneC)
  rw [hbP, hbC]; congr 1
  have hbC_in_P : bC ∈ subtreePositions B N (ℓ + 1) i := by
    have hmem := List.mem_of_getLast? hbC
    rw [subtreePositions, List.mem_filter] at hmem ⊢
    have hdiv : bC.val / B ^ (ℓ + 1) = cMax := decide_eq_true_eq.mp hmem.2
    refine ⟨List.mem_finRange bC, decide_eq_true_eq.mpr ?_⟩
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hdiv, hcMax_div]
  have hbC_le_bP : bC ≤ bP := subtreePositions_le_last hbP hbC_in_P
  have hbP_in_C : bP ∈ subtreePositions B N ℓ cMax := by
    have hmem := List.mem_of_getLast? hbP
    rw [subtreePositions, List.mem_filter] at hmem ⊢
    have hdivP : bP.val / B ^ (ℓ + 2) = i := decide_eq_true_eq.mp hmem.2
    have hdivC : bC.val / B ^ (ℓ + 1) = cMax :=
      decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_of_getLast? hbC)).2
    have h1 : cMax ≤ bP.val / B ^ (ℓ + 1) := hdivC ▸ Nat.div_le_div_right hbC_le_bP
    have hdiv_i : (bP.val / B ^ (ℓ + 1)) / B = i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdivP
    have h2 : bP.val / B ^ (ℓ + 1) ≤ i * B + B - 1 := by
      have := Nat.div_add_mod (bP.val / B ^ (ℓ + 1)) B
      have hmod := Nat.mod_lt (bP.val / B ^ (ℓ + 1)) (by omega : 0 < B)
      rw [hdiv_i, mul_comm] at this
      omega
    have h3 : bP.val / B ^ (ℓ + 1) < mpcLevelSize B L ℓ := by
      rw [lt_mpcLevelSize_iff (by omega) hL1]
      have hq : bP.val / B < L := by
        have := div_lt_leafCount hB bP
        rw [mpcLevelSize_zero] at this
        exact hL.symm ▸ this
      have hdiv_split : bP.val / B ^ (ℓ + 1) = (bP.val / B) / B ^ ℓ := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hdiv_split]
      exact (Nat.div_mul_le_self (bP.val / B) (B ^ ℓ)).trans_lt hq
    have h4 : bP.val / B ^ (ℓ + 1) ≤ cMax := by dsimp only [cMax]; omega
    exact ⟨List.mem_finRange bP, decide_eq_true_eq.mpr (le_antisymm h4 h1)⟩
  exact le_antisymm (subtreePositions_le_last hbC hbP_in_C) hbC_le_bP

end Papers.arxiv_1911_07154

end

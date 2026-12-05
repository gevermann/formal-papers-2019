module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K. Agarwal, Hsien-Chih Chang, Allen
   Xiao, "Efficient Algorithms for Geometric Partial Matching", arXiv:1903.09358,
   https://arxiv.org/abs/1903.09358. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_09358.CostScalingBlockCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 4-BCP Primitives for Blocking Flow DFS: Setup, Step Query & Sync (Section 3.3)

Implements the three `multiBcpSpec (Fin 4) c` building blocks of the `O(k * B)` blocking-flow
phase of `Refine` (`main.tex:1058-1122`):
* `BlockState`, `BlockBcpAligned`: DFS state and 4-BCP alignment during blocking flow.
* `setupBlockBcp` (`costHoare_setupBlockBcp`): transitions `RefineBcpAligned k f₀ π` into
  `BlockBcpAligned` in `≤ 12 * k * B` cost.
* `findStepAt` (`costHoare_findStepAt`): finds a strictly admissible `AliveStep` leaving `u`,
  skips an invalid explicit cursor entry, or proves `u` is a dead end, in `≤ 8 * B + 1` cost.
* `syncBlockBcp` (`costHoare_syncBlockBcp`): transitions `BlockBcpAligned` back to
  `RefineBcpAligned k f' (recoverDeadPotStrict k θ f' π)` in `≤ 510 * k * B` cost via Lemma 3.7.
-/

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure

public section

variable {r n : ℕ}

/-! ### Blocking-Flow DFS State & 4-BCP Alignment -/

/-- State maintained during the 4-BCP blocking-flow DFS (`main.tex:1058-1122`). -/
structure BlockState (r n : ℕ) where
  /-- Current admissible residual pseudoflow accumulated during blocking-flow DFS. -/
  g : ResPseudoflow r n
  /-- Unused alive `A`-vertices remaining in the blocking-flow BCP structures. -/
  uA : Finset (Fin r)
  /-- Unused alive `B`-vertices remaining in the blocking-flow BCP structures. -/
  uB : Finset (Fin n)
  /-- Set of dead-end vertices pruned from future DFS exploration. -/
  blocked : Finset (NetVertex r n)
  /-- Active DFS stack `(root, steps)` if an augmentation search is in progress. -/
  cur : Option (NetVertex r n × List (AliveStep r n))
  /-- Remaining excess roots not yet scanned by the outer DFS loop. -/
  remExc : List (NetVertex r n)
  /-- Remaining outgoing source arcs not yet scanned during DFS. -/
  remSrc : List (Fin r)
  /-- Remaining incoming sink arcs not yet scanned during DFS. -/
  remSnk : List (Fin n)
  /-- Remaining backward bipartite arcs per `B`-vertex not yet scanned during DFS. -/
  remBwdB : Fin n → List (Fin r)

/-- Current tip vertex of an active DFS stack `(r₀, stack)`. -/
@[expose] def stackTip (r₀ : NetVertex r n) (stack : List (AliveStep r n)) : NetVertex r n :=
  match stack.getLast? with
  | none => r₀
  | some st => st.dst

@[simp] theorem stackTip_nil (r₀ : NetVertex r n) : stackTip r₀ [] = r₀ := rfl
@[simp] theorem stackTip_append_singleton (r₀ : NetVertex r n) (stack : List (AliveStep r n))
    (st : AliveStep r n) : stackTip r₀ (stack ++ [st]) = st.dst := by
  simp [stackTip]
theorem stackTip_eq (r₀ : NetVertex r n) (stack : List (AliveStep r n)) :
    stackTip r₀ stack = match stack.getLast? with | none => r₀ | some st => st.dst := rfl

/-- List of visited alive vertices on an active DFS stack `(r₀, stack)`. -/
@[expose] def stackVerts (r₀ : NetVertex r n) (stack : List (AliveStep r n)) :
    List (NetVertex r n) :=
  r₀ :: stack.map AliveStep.dst

@[simp] theorem stackVerts_nil (r₀ : NetVertex r n) : stackVerts r₀ [] = [r₀] := rfl
theorem stackVerts_eq (r₀ : NetVertex r n) (stack : List (AliveStep r n)) :
    stackVerts r₀ stack = r₀ :: stack.map AliveStep.dst := rfl

/-- Alignment of the 4 dynamic BCPs during blocking-flow DFS:
* BCP `0`: `∅` vs `aliveB k f₀ \ blockedB` (weight `π ∘ .right`);
* BCP `1`: `st.uA` (weight `0`) vs `aliveB k f₀ \ blockedB` (weight `π ∘ .right`);
* BCP `2`: `∅` vs `st.uB` (weight `0`);
* BCP `3`: `st.uA` (weight `0`) vs `st.uB` (weight `0`). -/
structure BlockBcpAligned (k : ℕ) (f₀ : IntPseudoflow r n) (π : NetVertex r n → ℝ)
    (st : BlockState r n) (s : Fin 4 → BcpState r n) : Prop where
  act0A : (s 0).activeA = ∅
  act0B : (s 0).activeB = (aliveB k f₀).filter (fun b => .right b ∉ st.blocked)
  wt0B : ∀ b ∈ (aliveB k f₀).filter (fun b => .right b ∉ st.blocked),
    (s 0).weightB b = π (.right b)
  act1A : (s 1).activeA = st.uA
  act1B : (s 1).activeB = (aliveB k f₀).filter (fun b => .right b ∉ st.blocked)
  wt1A : ∀ a ∈ st.uA, (s 1).weightA a = 0
  wt1B : ∀ b ∈ (aliveB k f₀).filter (fun b => .right b ∉ st.blocked),
    (s 1).weightB b = π (.right b)
  act2A : (s 2).activeA = ∅
  act2B : (s 2).activeB = st.uB
  wt2B : ∀ b ∈ st.uB, (s 2).weightB b = 0
  act3A : (s 3).activeA = st.uA
  act3B : (s 3).activeB = st.uB
  wt3A : ∀ a ∈ st.uA, (s 3).weightA a = 0
  wt3B : ∀ b ∈ st.uB, (s 3).weightB b = 0

/-- Cursor invariant guaranteeing explicit adjacency lists cover all remaining unblocked strictly
admissible explicit arcs. -/
structure BlockCursorInv (c : Fin r × Fin n → ℝ) (k : ℕ) (f₀ f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (st : BlockState r n) : Prop where
  exc : ∀ v, IsExcess k f v → v ∉ st.blocked → v ∈ st.remExc
  src : ∀ a ∈ aliveA k f₀, f (.srcToLeft a) = false →
    (ResArc.mk (.srcToLeft a) true).reducedCost c π < 0 → .left a ∉ st.blocked → a ∈ st.remSrc
  snk : ∀ b ∈ aliveB k f₀, f (.rightToSink b) = true →
    (ResArc.mk (.rightToSink b) false).reducedCost c π < 0 → .right b ∉ st.blocked → b ∈ st.remSnk
  bwd : ∀ b a, f (.bip a b) = true →
    (ResArc.mk (.bip a b) false).reducedCost c π < 0 → .left a ∉ st.blocked → a ∈ st.remBwdB b
  srcSub : ∀ a ∈ st.remSrc, a ∈ aliveA k f₀
  snkSub : ∀ b ∈ st.remSnk, b ∈ aliveB k f₀
  bwdSub : ∀ b a, a ∈ st.remBwdB b → a ∈ aliveA k f₀

/-! ### Initial Blocking-Flow State & 4-BCP Setup (`O(k * B)`) -/

/-- Initial DFS state for blocking flow starting from `(f₀, π)`. -/
@[expose] noncomputable def initBlockState (k : ℕ) (f₀ : IntPseudoflow r n) : BlockState r n :=
  { g := fun _ => false
    uA := deadA k f₀
    uB := deadB k f₀
    blocked := ∅
    cur := none
    remExc :=
      (if decide (0 < imbalance k f₀ .source) then [.source] else []) ++
      (if decide (0 < imbalance k f₀ .sink) then [.sink] else []) ++
      ((List.finRange r).filter fun a => decide (a ∈ excA k f₀)).map NetVertex.left ++
      ((List.finRange n).filter fun b => decide (b ∈ excB k f₀)).map NetVertex.right
    remSrc := (List.finRange r).filter fun a => decide (a ∈ aliveA k f₀)
    remSnk := (List.finRange n).filter fun b => decide (b ∈ aliveB k f₀)
    remBwdB := fun b => (List.finRange r).filter fun a => f₀ (.bip a b) }

@[simp] theorem initBlockState_g (k : ℕ) (f₀ : IntPseudoflow r n) :
    (initBlockState k f₀).g = fun _ => false := rfl
@[simp] theorem initBlockState_uA (k : ℕ) (f₀ : IntPseudoflow r n) :
    (initBlockState k f₀).uA = deadA k f₀ := rfl
@[simp] theorem initBlockState_uB (k : ℕ) (f₀ : IntPseudoflow r n) :
    (initBlockState k f₀).uB = deadB k f₀ := rfl
@[simp] theorem initBlockState_blocked (k : ℕ) (f₀ : IntPseudoflow r n) :
    (initBlockState k f₀).blocked = ∅ := rfl
@[simp] theorem initBlockState_cur (k : ℕ) (f₀ : IntPseudoflow r n) :
    (initBlockState k f₀).cur = none := rfl
theorem initBlockState_remExc (k : ℕ) (f₀ : IntPseudoflow r n) :
    (initBlockState k f₀).remExc =
      (if decide (0 < imbalance k f₀ .source) then [.source] else []) ++
      (if decide (0 < imbalance k f₀ .sink) then [.sink] else []) ++
      ((List.finRange r).filter fun a => decide (a ∈ excA k f₀)).map NetVertex.left ++
      ((List.finRange n).filter fun b => decide (b ∈ excB k f₀)).map NetVertex.right := rfl
theorem initBlockState_remSrc (k : ℕ) (f₀ : IntPseudoflow r n) :
    (initBlockState k f₀).remSrc = (List.finRange r).filter fun a => decide (a ∈ aliveA k f₀) :=
  rfl
theorem initBlockState_remSnk (k : ℕ) (f₀ : IntPseudoflow r n) :
    (initBlockState k f₀).remSnk = (List.finRange n).filter fun b => decide (b ∈ aliveB k f₀) :=
  rfl
theorem initBlockState_remBwdB (k : ℕ) (f₀ : IntPseudoflow r n) (b : Fin n) :
    (initBlockState k f₀).remBwdB b = (List.finRange r).filter fun a => f₀ (.bip a b) := rfl

/-- Setup 4 BCPs for blocking flow: remove `excA k f₀` from BCP 0 & 2 and insert `excB k f₀` into
BCP 0 & 1 (`≤ 12 * k * B` cost). -/
noncomputable def setupBlockBcp (c : Fin r × Fin n → ℝ) (k : ℕ) (f₀ : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) : (multiBcpSpec (Fin 4) c).Client Unit := do
  let xsExcA := (List.finRange r).filter fun a => decide (a ∈ excA k f₀)
  let ysExcB := (List.finRange n).filter fun b => decide (b ∈ excB k f₀)
  let _ ← (do deleteListA (0 : Fin 4) xsExcA; deleteListA (2 : Fin 4) xsExcA)
  (do insertListB (0 : Fin 4) (fun b => π (.right b)) ysExcB
      insertListB (1 : Fin 4) (fun b => π (.right b)) ysExcB)

private theorem seq_deleteListA_two {c : Fin r × Fin n → ℝ}
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) {i j : Fin 4} (hij : i ≠ j)
    (xs : List (Fin r)) (s₀ : Fin 4 → BcpState r n) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
      (do deleteListA i xs; deleteListA j xs)
      (fun _ s =>
        (∀ l, l ≠ i → l ≠ j → s l = s₀ l) ∧
        (s i).activeA = (s₀ i).activeA \ xs.toFinset ∧ (s i).activeB = (s₀ i).activeB ∧
        (s i).weightA = (s₀ i).weightA ∧ (s i).weightB = (s₀ i).weightB ∧
        (s j).activeA = (s₀ j).activeA \ xs.toFinset ∧ (s j).activeB = (s₀ j).activeB ∧
        (s j).weightA = (s₀ j).weightA ∧ (s j).weightB = (s₀ j).weightB)
      (fun _ => 2 * B * xs.length) := by
  have h1 := costHoare_deleteListA (c := c) bcpCharge hB i xs s₀
  refine h1.bind (next := fun _ _ => B * xs.length) (fun _ => ?_)
    (fun _ _ _ _ _ => by ring_nf; omega)
  rw [StateTransitionSpec.costHoare_iff_ofFn]
  have hstep : ∀ s₁,
      ((∀ l, l ≠ i → s₁ l = s₀ l) ∧ (s₁ i).activeA = (s₀ i).activeA \ xs.toFinset ∧
        (s₁ i).activeB = (s₀ i).activeB ∧ (s₁ i).weightA = (s₀ i).weightA ∧
        (s₁ i).weightB = (s₀ i).weightB) →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₁)
        (deleteListA j xs)
        (fun _ s =>
          (∀ l, l ≠ i → l ≠ j → s l = s₀ l) ∧
          (s i).activeA = (s₀ i).activeA \ xs.toFinset ∧ (s i).activeB = (s₀ i).activeB ∧
          (s i).weightA = (s₀ i).weightA ∧ (s i).weightB = (s₀ i).weightB ∧
          (s j).activeA = (s₀ j).activeA \ xs.toFinset ∧ (s j).activeB = (s₀ j).activeB ∧
          (s j).weightA = (s₀ j).weightA ∧ (s j).weightB = (s₀ j).weightB)
        (fun _ => B * xs.length) := by
    intro s₁ hs₁
    have h2 := costHoare_deleteListA (c := c) bcpCharge hB j xs s₁
    refine h2.consequence (fun _ h => h) (fun _ s₂ hs₂ => ?_) (fun _ _ => le_rfl)
    have hsi : s₂ i = s₁ i := hs₂.1 i hij
    have hsj : s₁ j = s₀ j := hs₁.1 j hij.symm
    exact ⟨fun l hi hj => (hs₂.1 l hj).trans (hs₁.1 l hi),
      by rw [hsi]; exact hs₁.2.1, by rw [hsi]; exact hs₁.2.2.1,
      by rw [hsi]; exact hs₁.2.2.2.1, by rw [hsi]; exact hs₁.2.2.2.2,
      by rw [hs₂.2.1, hsj], by rw [hs₂.2.2.1, hsj],
      by rw [hs₂.2.2.2.1, hsj], by rw [hs₂.2.2.2.2, hsj]⟩
  exact ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₁ hs₁ =>
    ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
      ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep s₁ hs₁)).1) s₁ rfl,
    fun s₁ hs₁ => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep s₁ hs₁)).2 s₁ rfl⟩

private theorem seq_insertListB_two {c : Fin r × Fin n → ℝ}
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) {i j : Fin 4} (hij : i ≠ j)
    (wB : Fin n → ℝ) (ys : List (Fin n)) (s₀ : Fin 4 → BcpState r n) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
      (do insertListB i wB ys; insertListB j wB ys)
      (fun _ s =>
        (∀ l, l ≠ i → l ≠ j → s l = s₀ l) ∧
        (s i).activeA = (s₀ i).activeA ∧ (s i).activeB = (s₀ i).activeB ∪ ys.toFinset ∧
        (s i).weightA = (s₀ i).weightA ∧
        (∀ b, (s i).weightB b = if b ∈ ys then wB b else (s₀ i).weightB b) ∧
        (s j).activeA = (s₀ j).activeA ∧ (s j).activeB = (s₀ j).activeB ∪ ys.toFinset ∧
        (s j).weightA = (s₀ j).weightA ∧
        (∀ b, (s j).weightB b = if b ∈ ys then wB b else (s₀ j).weightB b))
      (fun _ => 2 * B * ys.length) := by
  have h1 := costHoare_insertListB (c := c) bcpCharge hB i wB ys s₀
  refine h1.bind (next := fun _ _ => B * ys.length) (fun _ => ?_)
    (fun _ _ _ _ _ => by ring_nf; omega)
  rw [StateTransitionSpec.costHoare_iff_ofFn]
  have hstep : ∀ s₁,
      ((∀ l, l ≠ i → s₁ l = s₀ l) ∧ (s₁ i).activeA = (s₀ i).activeA ∧
        (s₁ i).activeB = (s₀ i).activeB ∪ ys.toFinset ∧ (s₁ i).weightA = (s₀ i).weightA ∧
        (∀ b, (s₁ i).weightB b = if b ∈ ys then wB b else (s₀ i).weightB b)) →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₁)
        (insertListB j wB ys)
        (fun _ s =>
          (∀ l, l ≠ i → l ≠ j → s l = s₀ l) ∧
          (s i).activeA = (s₀ i).activeA ∧ (s i).activeB = (s₀ i).activeB ∪ ys.toFinset ∧
          (s i).weightA = (s₀ i).weightA ∧
          (∀ b, (s i).weightB b = if b ∈ ys then wB b else (s₀ i).weightB b) ∧
          (s j).activeA = (s₀ j).activeA ∧ (s j).activeB = (s₀ j).activeB ∪ ys.toFinset ∧
          (s j).weightA = (s₀ j).weightA ∧
          (∀ b, (s j).weightB b = if b ∈ ys then wB b else (s₀ j).weightB b))
        (fun _ => B * ys.length) := by
    intro s₁ hs₁
    have h2 := costHoare_insertListB (c := c) bcpCharge hB j wB ys s₁
    refine h2.consequence (fun _ h => h) (fun _ s₂ hs₂ => ?_) (fun _ _ => le_rfl)
    have hsi : s₂ i = s₁ i := hs₂.1 i hij
    have hsj : s₁ j = s₀ j := hs₁.1 j hij.symm
    exact ⟨fun l hi hj => (hs₂.1 l hj).trans (hs₁.1 l hi),
      by rw [hsi]; exact hs₁.2.1, by rw [hsi]; exact hs₁.2.2.1,
      by rw [hsi]; exact hs₁.2.2.2.1, fun b => by rw [hsi]; exact hs₁.2.2.2.2 b,
      by rw [hs₂.2.1, hsj], by rw [hs₂.2.2.1, hsj],
      by rw [hs₂.2.2.2.1, hsj], fun b => by rw [hs₂.2.2.2.2 b, hsj]⟩
  exact ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₁ hs₁ =>
    ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
      ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep s₁ hs₁)).1) s₁ rfl,
    fun s₁ hs₁ => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep s₁ hs₁)).2 s₁ rfl⟩

theorem costHoare_setupBlockBcp {c : Fin r × Fin n → ℝ} {k : ℕ} {f₀ : IntPseudoflow r n}
    (hexc_le : totalExcess k f₀ ≤ 3 * k) (π : NetVertex r n → ℝ)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (RefineBcpAligned k f₀ π)
      (setupBlockBcp c k f₀ π)
      (fun _ s => BlockBcpAligned k f₀ π (initBlockState k f₀) s)
      (fun _ => 12 * k * B) := by
  set xs := (List.finRange r).filter fun a => decide (a ∈ excA k f₀)
  set ys := (List.finRange n).filter fun b => decide (b ∈ excB k f₀)
  have hxs_set : xs.toFinset = excA k f₀ := by ext a; simp [xs]
  have hys_set : ys.toFinset = excB k f₀ := by ext b; simp [ys]
  have hxs_len : xs.length ≤ 3 * k := by
    have hnd : xs.Nodup := (List.nodup_finRange r).filter _
    rw [← List.toFinset_card_of_nodup hnd, hxs_set]
    exact (card_excA_le k f₀).trans hexc_le
  have hys_len : ys.length ≤ 3 * k := by
    have hnd : ys.Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd, hys_set]
    have hsub : (excB k f₀).image (NetVertex.right (r := r)) ⊆
        Finset.univ.filter (fun v : NetVertex r n => 0 < (imbalance k f₀ v).toNat) := by
      intro v hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      have hpos : 0 < imbalance k f₀ (.right b) := (mem_excB_iff k f₀ b).mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have h1 : (excB k f₀).card = ((excB k f₀).image (NetVertex.right (r := r))).card :=
      (Finset.card_image_of_injective _ fun _ _ h => NetVertex.right.inj h).symm
    have hle : (excB k f₀).card ≤ totalExcess k f₀ := by
      rw [h1]
      calc ((excB k f₀).image (NetVertex.right (r := r))).card
          ≤ (Finset.univ.filter fun v : NetVertex r n => 0 < (imbalance k f₀ v).toNat).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ v : NetVertex r n, (imbalance k f₀ v).toNat := by
            rw [Finset.card_filter]
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases h : 0 < (imbalance k f₀ v).toNat
            · simp [h]; omega
            · simp [h]
    exact hle.trans hexc_le
  have hunionB : (aliveB k f₀ \ excB k f₀) ∪ excB k f₀ = aliveB k f₀ :=
    Finset.sdiff_union_of_subset fun b hb =>
      (mem_aliveB_iff k f₀ b).mpr (isAlive_of_isExcess ((mem_excB_iff k f₀ b).mp hb))
  rw [StateTransitionSpec.costHoare_iff_ofFn]
  have hall : ∀ s₀, RefineBcpAligned k f₀ π s₀ →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
        (setupBlockBcp c k f₀ π)
        (fun _ s => BlockBcpAligned k f₀ π (initBlockState k f₀) s)
        (fun _ => 12 * k * B) := by
    intro s₀ hal0
    unfold setupBlockBcp
    have h1 := seq_deleteListA_two (c := c) bcpCharge hB (by decide : (0 : Fin 4) ≠ 2) xs s₀
    refine h1.bind (next := fun _ _ => 2 * B * ys.length) (fun _ => ?_) (fun _ _ _ _ _ => by
      have h1' : 2 * B * xs.length ≤ 2 * B * (3 * k) := Nat.mul_le_mul_left _ hxs_len
      have h2' : 2 * B * ys.length ≤ 2 * B * (3 * k) := Nat.mul_le_mul_left _ hys_len
      have heq : 2 * B * (3 * k) + 2 * B * (3 * k) = 12 * k * B := by ring
      omega)
    rw [StateTransitionSpec.costHoare_iff_ofFn]
    have hstep : ∀ s₁,
        ((∀ l, l ≠ 0 → l ≠ 2 → s₁ l = s₀ l) ∧
          (s₁ 0).activeA = (s₀ 0).activeA \ xs.toFinset ∧ (s₁ 0).activeB = (s₀ 0).activeB ∧
          (s₁ 0).weightA = (s₀ 0).weightA ∧ (s₁ 0).weightB = (s₀ 0).weightB ∧
          (s₁ 2).activeA = (s₀ 2).activeA \ xs.toFinset ∧ (s₁ 2).activeB = (s₀ 2).activeB ∧
          (s₁ 2).weightA = (s₀ 2).weightA ∧ (s₁ 2).weightB = (s₀ 2).weightB) →
        (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₁)
          (do insertListB (0 : Fin 4) (fun b => π (.right b)) ys
              insertListB (1 : Fin 4) (fun b => π (.right b)) ys)
          (fun _ s => BlockBcpAligned k f₀ π (initBlockState k f₀) s)
          (fun _ => 2 * B * ys.length) := by
      intro s₁ hs₁
      have h2 := seq_insertListB_two (c := c) bcpCharge hB (by decide : (0 : Fin 4) ≠ 1)
        (fun b => π (.right b)) ys s₁
      refine h2.consequence (fun _ h => h) (fun _ s₂ hs₂ => ?_) (fun _ _ => le_rfl)
      have hs₂2 : s₂ 2 = s₁ 2 := hs₂.1 2 (by decide) (by decide)
      have hs₂3 : s₂ 3 = s₀ 3 :=
        (hs₂.1 3 (by decide) (by decide)).trans (hs₁.1 3 (by decide) (by decide))
      have hs₁1 : s₁ 1 = s₀ 1 := hs₁.1 1 (by decide) (by decide)
      have hfil : (aliveB k f₀).filter (fun b => .right b ∉ (initBlockState k f₀).blocked) =
          aliveB k f₀ := by simp [initBlockState]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs₂.2.1, hs₁.2.1, hal0.act0A, hxs_set, Finset.sdiff_self]
      · rw [hs₂.2.2.1, hs₁.2.2.1, hal0.act0B, hys_set, hunionB, hfil]
      · intro b hb
        rw [hfil] at hb; rw [hs₂.2.2.2.2.1 b]
        split_ifs with hy
        · rfl
        · rw [hs₁.2.2.2.2.1]
          have hne : b ∉ excB k f₀ := by simpa [ys] using hy
          exact hal0.wt0B b (Finset.mem_sdiff.mpr ⟨hb, hne⟩)
      · rw [hs₂.2.2.2.2.2.1, hs₁1, hal0.act1A]; rfl
      · rw [hs₂.2.2.2.2.2.2.1, hs₁1, hal0.act1B, hys_set, hunionB, hfil]
      · intro a ha; rw [hs₂.2.2.2.2.2.2.2.1, hs₁1]; exact hal0.wt1A a ha
      · intro b hb
        rw [hfil] at hb; rw [hs₂.2.2.2.2.2.2.2.2 b, hs₁1]
        split_ifs with hy
        · rfl
        · have hne : b ∉ excB k f₀ := by simpa [ys] using hy
          exact hal0.wt1B b (Finset.mem_sdiff.mpr ⟨hb, hne⟩)
      · rw [hs₂2, hs₁.2.2.2.2.2.1, hal0.act2A, hxs_set, Finset.sdiff_self]
      · rw [hs₂2, hs₁.2.2.2.2.2.2.1, hal0.act2B]; rfl
      · intro b hb; rw [hs₂2, hs₁.2.2.2.2.2.2.2.2]; exact hal0.wt2B b hb
      · rw [hs₂3, hal0.act3A]; rfl
      · rw [hs₂3, hal0.act3B]; rfl
      · intro a ha; rw [hs₂3]; exact hal0.wt3A a ha
      · intro b hb; rw [hs₂3]; exact hal0.wt3B b hb
    exact ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₁ hs₁ =>
      ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
        ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep s₁ hs₁)).1) s₁ rfl,
      fun s₁ hs₁ => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hstep s₁ hs₁)).2 s₁ rfl⟩
  exact ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₀ h =>
    ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
      ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hall s₀ h)).1) s₀ rfl,
    fun s₀ h => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hall s₀ h)).2 s₀ rfl⟩

/-! ### Single-Vertex Strictly Admissible Step Query (`O(B)` cost) -/

/-- Result of querying an outgoing strictly admissible alive step at vertex `u`. -/
inductive FindStepRes (r n : ℕ) : Type
  | skipCursor (st' : BlockState r n)
  | found (step : AliveStep r n)
  | deadEnd

/-- Query BCP 0 for a single left node `a`, temporarily hiding its unique saturated partner `bm`
(if any) so the returned pair always has `f (.bip a b) = false` (`≤ 5 * B` cost). -/
private noncomputable def queryBcp0ForA (c : Fin r × Fin n → ℝ) (k : ℕ)
    (f₀ f : IntPseudoflow r n) (π : NetVertex r n → ℝ) (st : BlockState r n) (a : Fin r) :
    (multiBcpSpec (Fin 4) c).Client (Option (Fin r × Fin n)) := do
  let ob := (List.finRange n).find? fun b => f (.bip a b)
  match ob with
  | some bm =>
    if decide (bm ∈ aliveB k f₀ ∧ .right bm ∉ st.blocked) then
      let _ ← bcpCall (0 : Fin 4) (BcpOp.deleteB bm)
      let _ ← bcpCall (0 : Fin 4) (BcpOp.insertA a (π (.left a)))
      let q0 ← bcpCall (0 : Fin 4) BcpOp.query
      let _ ← bcpCall (0 : Fin 4) (BcpOp.deleteA a)
      let _ ← bcpCall (0 : Fin 4) (BcpOp.insertB bm (π (.right bm)))
      pure q0
    else
      let _ ← bcpCall (0 : Fin 4) (BcpOp.insertA a (π (.left a)))
      let q0 ← bcpCall (0 : Fin 4) BcpOp.query
      let _ ← bcpCall (0 : Fin 4) (BcpOp.deleteA a)
      pure q0
  | none =>
    let _ ← bcpCall (0 : Fin 4) (BcpOp.insertA a (π (.left a)))
    let q0 ← bcpCall (0 : Fin 4) BcpOp.query
    let _ ← bcpCall (0 : Fin 4) (BcpOp.deleteA a)
    pure q0

private theorem costHoare_queryBcp0ForA_raw {c : Fin r × Fin n → ℝ} {k : ℕ}
    {f₀ : IntPseudoflow r n} {π : NetVertex r n → ℝ} {st : BlockState r n}
    (a : Fin r) (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (BlockBcpAligned k f₀ π st)
      (do
        let _ ← bcpCall (0 : Fin 4) (BcpOp.insertA a (π (.left a)))
        let q0 ← bcpCall (0 : Fin 4) BcpOp.query
        let _ ← bcpCall (0 : Fin 4) (BcpOp.deleteA a)
        pure q0)
      (fun q0 s =>
        BlockBcpAligned k f₀ π st s ∧
        (∀ p, q0 = some p → p.1 = a ∧ p.2 ∈ aliveB k f₀ ∧ .right p.2 ∉ st.blocked ∧
          ∀ b ∈ aliveB k f₀, .right b ∉ st.blocked →
            c (a, p.2) - π (.left a) + π (.right p.2) ≤ c (a, b) - π (.left a) + π (.right b)) ∧
        (q0 = none → ∀ b ∈ aliveB k f₀, .right b ∈ st.blocked))
      (fun _ => 3 * B) := by
  let S := (aliveB k f₀).filter (fun b => .right b ∉ st.blocked)
  let P1 (s : Fin 4 → BcpState r n) : Prop :=
    (s 0).activeA = {a} ∧ (s 0).activeB = S ∧ (s 0).weightA a = π (.left a) ∧
    (∀ b ∈ S, (s 0).weightB b = π (.right b)) ∧
    (s 1).activeA = st.uA ∧ (s 1).activeB = S ∧
    (∀ x ∈ st.uA, (s 1).weightA x = 0) ∧ (∀ b ∈ S, (s 1).weightB b = π (.right b)) ∧
    (s 2).activeA = ∅ ∧ (s 2).activeB = st.uB ∧ (∀ b ∈ st.uB, (s 2).weightB b = 0) ∧
    (s 3).activeA = st.uA ∧ (s 3).activeB = st.uB ∧
    (∀ x ∈ st.uA, (s 3).weightA x = 0) ∧ (∀ b ∈ st.uB, (s 3).weightB b = 0)
  have h1 := costHoare_bcpCall (c := c) bcpCharge hB 0 (BcpOp.insertA a (π (.left a)))
    (pre := BlockBcpAligned k f₀ π st) (post := fun _ s => P1 s) fun s hal => by
      refine ⟨by simp [hal.act0A], by simp [S, hal.act0B], by simp,
        fun b hb => by simp [hal.wt0B b hb], by simp [hal.act1A], by simp [S, hal.act1B],
        fun x hx => by simp [hal.wt1A x hx], fun b hb => by simp [hal.wt1B b hb],
        by simp [hal.act2A], by simp [hal.act2B], fun b hb => by simp [hal.wt2B b hb],
        by simp [hal.act3A], by simp [hal.act3B], fun x hx => by simp [hal.wt3A x hx],
        fun b hb => by simp [hal.wt3B b hb]⟩
  refine h1.bind (next := fun _ _ => 2 * B) (fun _ => ?_) (fun _ _ _ _ _ => by omega)
  have h2 := costHoare_bcpCall (c := c) bcpCharge hB 0 BcpOp.query
    (pre := P1) (post := fun q0 s => P1 s ∧ q0 = bcpQuery c (s 0))
    fun s hp => by simpa [Function.update_eq_self] using ⟨hp, rfl⟩
  refine h2.bind (next := fun _ _ => B) (fun q0 => ?_) (fun _ _ _ _ _ => by omega)
  have h3 := costHoare_bcpCall (c := c) bcpCharge hB 0 (BcpOp.deleteA a)
    (pre := fun s => P1 s ∧ q0 = bcpQuery c (s 0))
    (post := fun _ s =>
      BlockBcpAligned k f₀ π st s ∧
      (∀ p, q0 = some p → p.1 = a ∧ p.2 ∈ aliveB k f₀ ∧ .right p.2 ∉ st.blocked ∧
        ∀ b ∈ aliveB k f₀, .right b ∉ st.blocked →
          c (a, p.2) - π (.left a) + π (.right p.2) ≤ c (a, b) - π (.left a) + π (.right b)) ∧
      (q0 = none → ∀ b ∈ aliveB k f₀, .right b ∈ st.blocked))
    fun s ⟨hp, hq⟩ => by
      rcases hp with ⟨h0A, h0B, hw0A, hw0B, h1A, h1B, hw1A, hw1B,
        h2A, h2B, hw2B, h3A, h3B, hw3A, hw3B⟩
      refine ⟨⟨by simp [h0A], by simp [h0B, S], fun b hb => by simp [hw0B b hb],
        by simp [h1A], by simp [h1B, S], fun x hx => by simp [hw1A x hx],
        fun b hb => by simp [hw1B b hb], by simp [h2A], by simp [h2B],
        fun b hb => by simp [hw2B b hb], by simp [h3A], by simp [h3B],
        fun x hx => by simp [hw3A x hx], fun b hb => by simp [hw3B b hb]⟩, ?_, ?_⟩
      · intro p hpq
        have hmem := bcpQuery_some_mem (hq.symm.trans hpq)
        rw [h0A, h0B] at hmem
        have hp1 : p.1 = a := Finset.mem_singleton.mp hmem.1
        obtain ⟨hpB, hpNB⟩ := Finset.mem_filter.mp hmem.2
        refine ⟨hp1, hpB, hpNB, fun b hb hnb => ?_⟩
        have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hb, hnb⟩
        have hmin := bcpQuery_some_min (hq.symm.trans hpq)
          (h0A.symm ▸ Finset.mem_singleton_self a) (h0B.symm ▸ hbS)
        have hwp : (s 0).weightB p.2 = π (.right p.2) := hw0B p.2 hmem.2
        have hwb : (s 0).weightB b = π (.right b) := hw0B b hbS
        simpa [bcpPairCost_eq, hp1, hw0A, hwp, hwb] using hmin
      · intro hnone b hb
        by_contra hnb
        have hem := (bcpQuery_eq_none_iff c (s 0)).mp (hq.symm.trans hnone)
        rcases hem with hA | hB'
        · rw [h0A] at hA; exact Finset.singleton_ne_empty a hA
        · have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hb, hnb⟩
          have hmb : b ∈ (s 0).activeB := h0B.symm ▸ hbS
          rw [hB'] at hmb; exact Finset.notMem_empty b hmb
  exact h3.bind (fun _ => StateTransitionSpec.CostHoare.pure q0 fun _ h => h)
    (fun _ _ _ _ _ => le_rfl)

private theorem costHoare_queryBcp0ForA_hide {c : Fin r × Fin n → ℝ} {k : ℕ}
    {f₀ : IntPseudoflow r n} {π : NetVertex r n → ℝ} {st : BlockState r n}
    (a : Fin r) (bm : Fin n) (hbmA : bm ∈ aliveB k f₀) (hbmNB : .right bm ∉ st.blocked)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (BlockBcpAligned k f₀ π st)
      (do
        let _ ← bcpCall (0 : Fin 4) (BcpOp.deleteB bm)
        let _ ← bcpCall (0 : Fin 4) (BcpOp.insertA a (π (.left a)))
        let q0 ← bcpCall (0 : Fin 4) BcpOp.query
        let _ ← bcpCall (0 : Fin 4) (BcpOp.deleteA a)
        let _ ← bcpCall (0 : Fin 4) (BcpOp.insertB bm (π (.right bm)))
        pure q0)
      (fun q0 s =>
        BlockBcpAligned k f₀ π st s ∧
        (∀ p, q0 = some p → p.1 = a ∧ p.2 ∈ aliveB k f₀ ∧ .right p.2 ∉ st.blocked ∧ p.2 ≠ bm ∧
          ∀ b ∈ aliveB k f₀, .right b ∉ st.blocked → b ≠ bm →
            c (a, p.2) - π (.left a) + π (.right p.2) ≤ c (a, b) - π (.left a) + π (.right b)) ∧
        (q0 = none → ∀ b ∈ aliveB k f₀, b ≠ bm → .right b ∈ st.blocked))
      (fun _ => 5 * B) := by
  let S := (aliveB k f₀).filter (fun b => .right b ∉ st.blocked)
  have hbmS : bm ∈ S := Finset.mem_filter.mpr ⟨hbmA, hbmNB⟩
  let Rest (s : Fin 4 → BcpState r n) : Prop :=
    (s 1).activeA = st.uA ∧ (s 1).activeB = S ∧
    (∀ x ∈ st.uA, (s 1).weightA x = 0) ∧ (∀ b ∈ S, (s 1).weightB b = π (.right b)) ∧
    (s 2).activeA = ∅ ∧ (s 2).activeB = st.uB ∧ (∀ b ∈ st.uB, (s 2).weightB b = 0) ∧
    (s 3).activeA = st.uA ∧ (s 3).activeB = st.uB ∧
    (∀ x ∈ st.uA, (s 3).weightA x = 0) ∧ (∀ b ∈ st.uB, (s 3).weightB b = 0)
  let P1 (s : Fin 4 → BcpState r n) : Prop :=
    (s 0).activeA = ∅ ∧ (s 0).activeB = S.erase bm ∧
    (∀ b ∈ S.erase bm, (s 0).weightB b = π (.right b)) ∧ Rest s
  let P2 (s : Fin 4 → BcpState r n) : Prop :=
    (s 0).activeA = {a} ∧ (s 0).activeB = S.erase bm ∧ (s 0).weightA a = π (.left a) ∧
    (∀ b ∈ S.erase bm, (s 0).weightB b = π (.right b)) ∧ Rest s
  have h1 := costHoare_bcpCall (c := c) bcpCharge hB 0 (BcpOp.deleteB bm)
    (pre := BlockBcpAligned k f₀ π st) (post := fun _ s => P1 s) fun s hal =>
      ⟨by simp [hal.act0A], by simp [S, hal.act0B],
        fun b hb => by simp [hal.wt0B b (Finset.mem_of_mem_erase hb)],
        by simp [hal.act1A], by simp [S, hal.act1B], fun x hx => by simp [hal.wt1A x hx],
        fun b hb => by simp [hal.wt1B b hb], by simp [hal.act2A], by simp [hal.act2B],
        fun b hb => by simp [hal.wt2B b hb], by simp [hal.act3A], by simp [hal.act3B],
        fun x hx => by simp [hal.wt3A x hx], fun b hb => by simp [hal.wt3B b hb]⟩
  refine h1.bind (next := fun _ _ => 4 * B) (fun _ => ?_) (fun _ _ _ _ _ => by omega)
  have h2 := costHoare_bcpCall (c := c) bcpCharge hB 0 (BcpOp.insertA a (π (.left a)))
    (pre := P1) (post := fun _ s => P2 s) fun s ⟨h0A, h0B, hw0B, hr⟩ => by
      rcases hr with ⟨h1A, h1B, hw1A, hw1B, h2A, h2B, hw2B, h3A, h3B, hw3A, hw3B⟩
      exact ⟨by simp [h0A], by simp [h0B], by simp, fun b hb => by simp [hw0B b hb],
        by simp [h1A], by simp [h1B], fun x hx => by simp [hw1A x hx],
        fun b hb => by simp [hw1B b hb], by simp [h2A], by simp [h2B],
        fun b hb => by simp [hw2B b hb], by simp [h3A], by simp [h3B],
        fun x hx => by simp [hw3A x hx], fun b hb => by simp [hw3B b hb]⟩
  refine h2.bind (next := fun _ _ => 3 * B) (fun _ => ?_) (fun _ _ _ _ _ => by omega)
  have h3 := costHoare_bcpCall (c := c) bcpCharge hB 0 BcpOp.query
    (pre := P2) (post := fun q0 s => P2 s ∧ q0 = bcpQuery c (s 0))
    fun s hp => by simpa [Function.update_eq_self] using ⟨hp, rfl⟩
  refine h3.bind (next := fun _ _ => 2 * B) (fun q0 => ?_) (fun _ _ _ _ _ => by omega)
  let Q (q0 : Option (Fin r × Fin n)) : Prop :=
    (∀ p, q0 = some p → p.1 = a ∧ p.2 ∈ aliveB k f₀ ∧ .right p.2 ∉ st.blocked ∧ p.2 ≠ bm ∧
      ∀ b ∈ aliveB k f₀, .right b ∉ st.blocked → b ≠ bm →
        c (a, p.2) - π (.left a) + π (.right p.2) ≤ c (a, b) - π (.left a) + π (.right b)) ∧
    (q0 = none → ∀ b ∈ aliveB k f₀, b ≠ bm → .right b ∈ st.blocked)
  have h4 := costHoare_bcpCall (c := c) bcpCharge hB 0 (BcpOp.deleteA a)
    (pre := fun s => P2 s ∧ q0 = bcpQuery c (s 0)) (post := fun _ s => P1 s ∧ Q q0)
    fun s ⟨⟨h0A, h0B, hw0A, hw0B, hr⟩, hq⟩ => by
      rcases hr with ⟨h1A, h1B, hw1A, hw1B, h2A, h2B, hw2B, h3A, h3B, hw3A, hw3B⟩
      refine ⟨⟨by simp [h0A], by simp [h0B], fun b hb => by simp [hw0B b hb],
        by simp [h1A], by simp [h1B], fun x hx => by simp [hw1A x hx],
        fun b hb => by simp [hw1B b hb], by simp [h2A], by simp [h2B],
        fun b hb => by simp [hw2B b hb], by simp [h3A], by simp [h3B],
        fun x hx => by simp [hw3A x hx], fun b hb => by simp [hw3B b hb]⟩, ?_, ?_⟩
      · intro p hpq
        have hmem := bcpQuery_some_mem (hq.symm.trans hpq)
        rw [h0A, h0B] at hmem
        have hp1 : p.1 = a := Finset.mem_singleton.mp hmem.1
        obtain ⟨hpne, hpS⟩ := Finset.mem_erase.mp hmem.2
        obtain ⟨hpB, hpNB⟩ := Finset.mem_filter.mp hpS
        refine ⟨hp1, hpB, hpNB, hpne, fun b hb hnb hne => ?_⟩
        have hbE : b ∈ S.erase bm := Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hb, hnb⟩⟩
        have hmin := bcpQuery_some_min (hq.symm.trans hpq)
          (h0A.symm ▸ Finset.mem_singleton_self a) (h0B.symm ▸ hbE)
        have hwp : (s 0).weightB p.2 = π (.right p.2) := hw0B p.2 hmem.2
        have hwb : (s 0).weightB b = π (.right b) := hw0B b hbE
        simpa [bcpPairCost_eq, hp1, hw0A, hwp, hwb] using hmin
      · intro hnone b hb hne
        by_contra hnb
        have hem := (bcpQuery_eq_none_iff c (s 0)).mp (hq.symm.trans hnone)
        rcases hem with hA | hB'
        · rw [h0A] at hA; exact Finset.singleton_ne_empty a hA
        · have hmb : b ∈ (s 0).activeB :=
            h0B.symm ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hb, hnb⟩⟩
          rw [hB'] at hmb; exact Finset.notMem_empty b hmb
  refine h4.bind (next := fun _ _ => B) (fun _ => ?_) (fun _ _ _ _ _ => by omega)
  have h5 := costHoare_bcpCall (c := c) bcpCharge hB 0 (BcpOp.insertB bm (π (.right bm)))
    (pre := fun s => P1 s ∧ Q q0) (post := fun _ s => BlockBcpAligned k f₀ π st s ∧ Q q0)
    fun s ⟨⟨h0A, h0B, hw0B, hr⟩, hQ⟩ => by
      rcases hr with ⟨h1A, h1B, hw1A, hw1B, h2A, h2B, hw2B, h3A, h3B, hw3A, hw3B⟩
      refine ⟨⟨by simp [h0A], by simp [h0B, Finset.insert_erase hbmS, S], fun b hb => ?_,
        by simp [h1A], by simp [h1B, S], fun x hx => by simp [hw1A x hx],
        fun b hb => by simp [hw1B b hb], by simp [h2A], by simp [h2B],
        fun b hb => by simp [hw2B b hb], by simp [h3A], by simp [h3B],
        fun x hx => by simp [hw3A x hx], fun b hb => by simp [hw3B b hb]⟩, hQ⟩
      simp only [Function.update_self, bcpStep_insertB]
      by_cases hbb : b = bm
      · subst hbb; simp
      · simp only [Function.update_of_ne hbb]
        exact hw0B b (Finset.mem_erase.mpr ⟨hbb, hb⟩)
  exact h5.bind (fun _ => StateTransitionSpec.CostHoare.pure q0 fun _ h => h)
    (fun _ _ _ _ _ => le_rfl)

private theorem costHoare_queryBcp0ForA {c : Fin r × Fin n → ℝ} {k : ℕ}
    {f₀ f : IntPseudoflow r n} (hunit : UnitDegreeInv f) (π : NetVertex r n → ℝ)
    (st : BlockState r n) (a : Fin r)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (BlockBcpAligned k f₀ π st)
      (queryBcp0ForA c k f₀ f π st a)
      (fun q0 s =>
        BlockBcpAligned k f₀ π st s ∧
        (∀ p, q0 = some p → p.1 = a ∧ p.2 ∈ aliveB k f₀ ∧ .right p.2 ∉ st.blocked ∧
          f (.bip a p.2) = false ∧
          ∀ b ∈ aliveB k f₀, .right b ∉ st.blocked → f (.bip a b) = false →
            c (a, p.2) - π (.left a) + π (.right p.2) ≤ c (a, b) - π (.left a) + π (.right b)) ∧
        (q0 = none → ∀ b ∈ aliveB k f₀, f (.bip a b) = false → .right b ∈ st.blocked))
      (fun _ => 5 * B) := by
  unfold queryBcp0ForA
  dsimp only
  cases hob : (List.finRange n).find? fun b => f (.bip a b) with
  | none =>
    have hnone_f : ∀ b : Fin n, f (.bip a b) = false := fun b =>
      Bool.eq_false_iff.mpr fun h =>
        (List.find?_eq_none.mp hob b (List.mem_finRange b)) h
    exact (costHoare_queryBcp0ForA_raw (c := c) (k := k) (f₀ := f₀) (π := π) (st := st)
      a bcpCharge hB).consequence (fun _ h => h)
      (fun q0 s ⟨hal, hs, hn⟩ => ⟨hal, fun p hp =>
        let ⟨h1, h2, h3, h4⟩ := hs p hp
        ⟨h1, h2, h3, hnone_f p.2, fun b hb hnb _ => h4 b hb hnb⟩,
        fun h0 b hb _ => hn h0 b hb⟩) (fun _ _ => by omega)
  | some bm =>
    dsimp only
    have hbm_true : f (.bip a bm) = true := List.find?_some (p := fun b => f (.bip a b)) hob
    have huniq : ∀ b : Fin n, f (.bip a b) = true → b = bm := fun b hb =>
      Finset.card_le_one.mp (hunit a) b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
        bm (Finset.mem_filter.mpr ⟨Finset.mem_univ bm, hbm_true⟩)
    have hne_false : ∀ b : Fin n, b ≠ bm → f (.bip a b) = false := fun b hne =>
      Bool.eq_false_iff.mpr fun h => hne (huniq b h)
    split_ifs with hcond
    · have hbm_m : bm ∈ aliveB k f₀ ∧ .right bm ∉ st.blocked := of_decide_eq_true hcond
      exact (costHoare_queryBcp0ForA_hide (c := c) (k := k) (f₀ := f₀) (π := π) (st := st)
        a bm hbm_m.1 hbm_m.2 bcpCharge hB).consequence (fun _ h => h)
        (fun q0 s ⟨hal, hs, hn⟩ => ⟨hal, fun p hp =>
          let ⟨h1, h2, h3, hne, h4⟩ := hs p hp
          ⟨h1, h2, h3, hne_false p.2 hne, fun b hb hnb hfb =>
            h4 b hb hnb (fun hEq => by rw [hEq, hbm_true] at hfb; cases hfb)⟩,
          fun h0 b hb hfb => hn h0 b hb (fun hEq => by rw [hEq, hbm_true] at hfb; cases hfb)⟩)
        (fun _ _ => le_rfl)
    · have hnot : ¬(bm ∈ aliveB k f₀ ∧ .right bm ∉ st.blocked) :=
        of_decide_eq_false (by simpa using hcond)
      exact (costHoare_queryBcp0ForA_raw (c := c) (k := k) (f₀ := f₀) (π := π) (st := st)
        a bcpCharge hB).consequence (fun _ h => h)
        (fun q0 s ⟨hal, hs, hn⟩ => ⟨hal, fun p hp =>
          let ⟨h1, h2, h3, h4⟩ := hs p hp
          have hpne : p.2 ≠ bm := fun hEq => hnot ⟨hEq ▸ h2, hEq ▸ h3⟩
          ⟨h1, h2, h3, hne_false p.2 hpne, fun b hb hnb _ => h4 b hb hnb⟩,
          fun h0 b hb _ => hn h0 b hb⟩) (fun _ _ => by omega)

/-- Query BCP 2 for a single left node `a` (`3 * B` cost). -/
private noncomputable def queryBcp2ForA (c : Fin r × Fin n → ℝ) (π : NetVertex r n → ℝ)
    (a : Fin r) : (multiBcpSpec (Fin 4) c).Client (Option (Fin r × Fin n)) := do
  let _ ← bcpCall (2 : Fin 4) (BcpOp.insertA a (π (.left a)))
  let q2 ← bcpCall (2 : Fin 4) BcpOp.query
  let _ ← bcpCall (2 : Fin 4) (BcpOp.deleteA a)
  pure q2

private theorem costHoare_queryBcp2ForA {c : Fin r × Fin n → ℝ} {k : ℕ}
    {f₀ : IntPseudoflow r n} {π : NetVertex r n → ℝ} {st : BlockState r n}
    (a : Fin r) (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (BlockBcpAligned k f₀ π st)
      (queryBcp2ForA c π a)
      (fun q2 s =>
        BlockBcpAligned k f₀ π st s ∧
        (∀ p, q2 = some p → p.1 = a ∧ p.2 ∈ st.uB ∧
          ∀ b ∈ st.uB, c (a, p.2) - π (.left a) ≤ c (a, b) - π (.left a)) ∧
        (q2 = none → st.uB = ∅))
      (fun _ => 3 * B) := by
  unfold queryBcp2ForA
  let S := (aliveB k f₀).filter (fun b => .right b ∉ st.blocked)
  let P1 (s : Fin 4 → BcpState r n) : Prop :=
    (s 0).activeA = ∅ ∧ (s 0).activeB = S ∧ (∀ b ∈ S, (s 0).weightB b = π (.right b)) ∧
    (s 1).activeA = st.uA ∧ (s 1).activeB = S ∧
    (∀ x ∈ st.uA, (s 1).weightA x = 0) ∧ (∀ b ∈ S, (s 1).weightB b = π (.right b)) ∧
    (s 2).activeA = {a} ∧ (s 2).activeB = st.uB ∧ (s 2).weightA a = π (.left a) ∧
    (∀ b ∈ st.uB, (s 2).weightB b = 0) ∧
    (s 3).activeA = st.uA ∧ (s 3).activeB = st.uB ∧
    (∀ x ∈ st.uA, (s 3).weightA x = 0) ∧ (∀ b ∈ st.uB, (s 3).weightB b = 0)
  have h1 := costHoare_bcpCall (c := c) bcpCharge hB 2 (BcpOp.insertA a (π (.left a)))
    (pre := BlockBcpAligned k f₀ π st) (post := fun _ s => P1 s) fun s hal =>
      ⟨by simp [hal.act0A], by simp [S, hal.act0B], fun b hb => by simp [hal.wt0B b hb],
        by simp [hal.act1A], by simp [S, hal.act1B], fun x hx => by simp [hal.wt1A x hx],
        fun b hb => by simp [hal.wt1B b hb], by simp [hal.act2A], by simp [hal.act2B], by simp,
        fun b hb => by simp [hal.wt2B b hb], by simp [hal.act3A], by simp [hal.act3B],
        fun x hx => by simp [hal.wt3A x hx], fun b hb => by simp [hal.wt3B b hb]⟩
  refine h1.bind (next := fun _ _ => 2 * B) (fun _ => ?_) (fun _ _ _ _ _ => by omega)
  have h2 := costHoare_bcpCall (c := c) bcpCharge hB 2 BcpOp.query
    (pre := P1) (post := fun q2 s => P1 s ∧ q2 = bcpQuery c (s 2))
    fun s hp => by simpa [Function.update_eq_self] using ⟨hp, rfl⟩
  refine h2.bind (next := fun _ _ => B) (fun q2 => ?_) (fun _ _ _ _ _ => by omega)
  have h3 := costHoare_bcpCall (c := c) bcpCharge hB 2 (BcpOp.deleteA a)
    (pre := fun s => P1 s ∧ q2 = bcpQuery c (s 2))
    (post := fun _ s =>
      BlockBcpAligned k f₀ π st s ∧
      (∀ p, q2 = some p → p.1 = a ∧ p.2 ∈ st.uB ∧
        ∀ b ∈ st.uB, c (a, p.2) - π (.left a) ≤ c (a, b) - π (.left a)) ∧
      (q2 = none → st.uB = ∅))
    fun s ⟨hp, hq⟩ => by
      rcases hp with ⟨h0A, h0B, hw0B, h1A, h1B, hw1A, hw1B,
        h2A, h2B, hw2A, hw2B, h3A, h3B, hw3A, hw3B⟩
      refine ⟨⟨by simp [h0A], by simp [h0B, S], fun b hb => by simp [hw0B b hb],
        by simp [h1A], by simp [h1B, S], fun x hx => by simp [hw1A x hx],
        fun b hb => by simp [hw1B b hb], by simp [h2A], by simp [h2B],
        fun b hb => by simp [hw2B b hb], by simp [h3A], by simp [h3B],
        fun x hx => by simp [hw3A x hx], fun b hb => by simp [hw3B b hb]⟩, ?_, ?_⟩
      · intro p hpq
        have hmem := bcpQuery_some_mem (hq.symm.trans hpq)
        rw [h2A, h2B] at hmem
        have hp1 : p.1 = a := Finset.mem_singleton.mp hmem.1
        refine ⟨hp1, hmem.2, fun b hb => ?_⟩
        have hmin := bcpQuery_some_min (hq.symm.trans hpq)
          (h2A.symm ▸ Finset.mem_singleton_self a) (h2B.symm ▸ hb)
        simpa [bcpPairCost_eq, hp1, hw2A, hw2B p.2 hmem.2, hw2B b hb] using hmin
      · intro hnone
        have hem := (bcpQuery_eq_none_iff c (s 2)).mp (hq.symm.trans hnone)
        rcases hem with hA | hB'
        · rw [h2A] at hA; exact absurd hA (Finset.singleton_ne_empty a)
        · exact h2B.symm.trans hB'
  exact h3.bind (fun _ => StateTransitionSpec.CostHoare.pure q2 fun _ h => h)
    (fun _ _ _ _ _ => le_rfl)

/-- Find an outgoing strictly admissible alive step from `u`, skip one invalid explicit cursor
entry, or conclude `u` has no unblocked outgoing strictly admissible alive step (`≤ 8 * B + 1`). -/
noncomputable def findStepAt (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f₀ : IntPseudoflow r n) (π : NetVertex r n → ℝ) (st : BlockState r n)
    (u : NetVertex r n) : (multiBcpSpec (Fin 4) c).Client (FindStepRes r n) :=
  let f := augmentFlow f₀ st.g
  match u with
  | .source =>
    match st.remSrc with
    | a :: rest => do
      tickSteps 1
      pure <| if decide (f (.srcToLeft a) = false ∧ .left a ∉ st.blocked ∧
          (ResArc.mk (.srcToLeft a) true).reducedCost c π < 0) then
        .found (.direct ⟨.srcToLeft a, true⟩)
      else
        .skipCursor { st with remSrc := rest }
    | [] => do
      let q1 ← bcpCall (1 : Fin 4) BcpOp.query
      let q3 ← bcpCall (3 : Fin 4) BcpOp.query
      tickSteps 1
      pure <| match q1 with
      | some (a, b) =>
        if decide (c (a, b) - (π .source - θ) + π (.right b) < 0) then
          .found (.deadLeft a b)
        else
          match q3 with
          | some (a', b') =>
            if decide (.sink ∉ st.blocked ∧
                c (a', b') - (π .source - θ) + (π .sink + θ) < 0) then
              .found (.deadBoth a' b')
            else .deadEnd
          | none => .deadEnd
      | none =>
        match q3 with
        | some (a', b') =>
          if decide (.sink ∉ st.blocked ∧
              c (a', b') - (π .source - θ) + (π .sink + θ) < 0) then
            .found (.deadBoth a' b')
          else .deadEnd
        | none => .deadEnd
  | .sink =>
    match st.remSnk with
    | b :: rest => do
      tickSteps 1
      pure <| if decide (f (.rightToSink b) = true ∧ .right b ∉ st.blocked ∧
          (ResArc.mk (.rightToSink b) false).reducedCost c π < 0) then
        .found (.direct ⟨.rightToSink b, false⟩)
      else
        .skipCursor { st with remSnk := rest }
    | [] => do
      tickSteps 1
      pure .deadEnd
  | .right b =>
    match st.remBwdB b with
    | a :: rest => do
      tickSteps 1
      pure <| if decide (f (.bip a b) = true ∧ .left a ∉ st.blocked ∧
          (ResArc.mk (.bip a b) false).reducedCost c π < 0) then
        .found (.direct ⟨.bip a b, false⟩)
      else
        .skipCursor { st with remBwdB := Function.update st.remBwdB b rest }
    | [] => do
      tickSteps 1
      pure <| if decide (f (.rightToSink b) = false ∧ .sink ∉ st.blocked ∧
          (ResArc.mk (.rightToSink b) true).reducedCost c π < 0) then
        .found (.direct ⟨.rightToSink b, true⟩)
      else
        .deadEnd
  | .left a => do
    if decide (f (.srcToLeft a) = true ∧ .source ∉ st.blocked ∧
        (ResArc.mk (.srcToLeft a) false).reducedCost c π < 0) then
      tickSteps 1
      pure (.found (.direct ⟨.srcToLeft a, false⟩))
    else
      let q0 ← queryBcp0ForA c k f₀ f π st a
      let q2 ← queryBcp2ForA c π a
      tickSteps 1
      pure <| match q0 with
      | some (_, b) =>
        if decide (c (a, b) - π (.left a) + π (.right b) < 0) then
          .found (.direct ⟨.bip a b, true⟩)
        else
          match q2 with
          | some (_, b') =>
            if decide (.sink ∉ st.blocked ∧
                c (a, b') - π (.left a) + (π .sink + θ) < 0) then
              .found (.deadRight a b')
            else .deadEnd
          | none => .deadEnd
      | none =>
        match q2 with
        | some (_, b') =>
          if decide (.sink ∉ st.blocked ∧
              c (a, b') - π (.left a) + (π .sink + θ) < 0) then
            .found (.deadRight a b')
          else .deadEnd
        | none => .deadEnd

/-- Specification for `findStepAt`: preserves `BlockBcpAligned`, returns a valid unblocked step,
advances an explicit cursor strictly reducing cursor length, or proves every valid outgoing step
from `u` lands in `st.blocked`. -/
theorem costHoare_findStepAt {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f₀ : IntPseudoflow r n} {π : NetVertex r n → ℝ} {st : BlockState r n}
    {u : NetVertex r n} (huA : u ∈ aliveVerts k f₀)
    (hunit : UnitDegreeInv (augmentFlow f₀ st.g))
    (hcur : BlockCursorInv c k f₀ (augmentFlow f₀ st.g) π st)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    let f := augmentFlow f₀ st.g
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (BlockBcpAligned k f₀ π st)
      (findStepAt c k θ f₀ π st u)
      (fun res s =>
        BlockBcpAligned k f₀ π st s ∧
        match res with
        | .skipCursor st' =>
            st'.g = st.g ∧ st'.uA = st.uA ∧ st'.uB = st.uB ∧ st'.blocked = st.blocked ∧
            st'.cur = st.cur ∧ st'.remExc = st.remExc ∧
            BlockCursorInv c k f₀ f π st' ∧
            st'.remSrc.length + st'.remSnk.length + (∑ b : Fin n, (st'.remBwdB b).length) + 1 =
              st.remSrc.length + st.remSnk.length + (∑ b : Fin n, (st.remBwdB b).length)
        | .found step =>
            step.src = u ∧ step.Valid c k θ f₀ f π st.uA st.uB ∧ step.dst ∉ st.blocked
        | .deadEnd =>
            ∀ step : AliveStep r n, step.src = u →
              step.Valid c k θ f₀ f π st.uA st.uB → step.dst ∈ st.blocked)
      (fun _ => 8 * B + 1) := by
  dsimp only
  set f := augmentFlow f₀ st.g
  unfold findStepAt
  dsimp only
  cases u with
  | source =>
    dsimp only
    cases hsrc : st.remSrc with
    | cons a rest =>
      have haA : a ∈ aliveA k f₀ := hcur.srcSub a (by simp [hsrc])
      have htick := costHoare_tickSteps (c := c) bcpCharge (BlockBcpAligned k f₀ π st) 1
      refine htick.bind (next := fun _ _ => 0)
        (fun _ => StateTransitionSpec.CostHoare.pure _ fun s hal => ?_)
        (fun _ _ _ _ _ => by omega)
      split_ifs with hcond
      · obtain ⟨hff, hanb, hlt⟩ := of_decide_eq_true hcond
        exact ⟨hal, rfl, ⟨⟨by simp [ResArc.inResidual_eq_ite, f, hff], hlt⟩,
          (mem_aliveVerts_iff k f₀ _).mpr (isAlive_source k f₀),
          (mem_aliveVerts_iff k f₀ _).mpr ((mem_aliveA_iff k f₀ a).mp haA)⟩, hanb⟩
      · have hnot : ¬(f (.srcToLeft a) = false ∧ .left a ∉ st.blocked ∧
            (ResArc.mk (.srcToLeft a) true).reducedCost c π < 0) :=
          of_decide_eq_false (by simpa using hcond)
        refine ⟨hal, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨hcur.exc, fun a' ha' hff hlt hnb => ?_, hcur.snk, hcur.bwd,
            fun a' ha' => hcur.srcSub a' (by simp [hsrc, ha']), hcur.snkSub, hcur.bwdSub⟩, ?_⟩
        · have hm := hcur.src a' ha' hff hlt hnb
          rw [hsrc, List.mem_cons] at hm
          rcases hm with rfl | hrest
          · exact absurd ⟨hff, hnb, hlt⟩ hnot
          · exact hrest
        · dsimp only; simp only [List.length_cons]; omega
    | nil =>
      have hq1 := costHoare_bcpCall (c := c) bcpCharge hB 1 BcpOp.query
        (pre := BlockBcpAligned k f₀ π st)
        (post := fun q1 s => BlockBcpAligned k f₀ π st s ∧ q1 = bcpQuery c (s 1))
        fun s hal => by simpa [Function.update_eq_self] using ⟨hal, rfl⟩
      refine hq1.bind (next := fun _ _ => B + 1) (fun q1 => ?_) (fun _ _ _ _ _ => by omega)
      have hq3 := costHoare_bcpCall (c := c) bcpCharge hB 3 BcpOp.query
        (pre := fun s => BlockBcpAligned k f₀ π st s ∧ q1 = bcpQuery c (s 1))
        (post := fun q3 s =>
          BlockBcpAligned k f₀ π st s ∧ q1 = bcpQuery c (s 1) ∧ q3 = bcpQuery c (s 3))
        fun s hs => by simpa [Function.update_eq_self] using ⟨hs.1, hs.2, rfl⟩
      refine hq3.bind (next := fun _ _ => 1) (fun q3 => ?_) (fun _ _ _ _ _ => by omega)
      have htick := costHoare_tickSteps (c := c) bcpCharge
        (fun s => BlockBcpAligned k f₀ π st s ∧ q1 = bcpQuery c (s 1) ∧ q3 = bcpQuery c (s 3)) 1
      refine htick.bind (next := fun _ _ => 0)
        (fun _ => StateTransitionSpec.CostHoare.pure _ fun s ⟨hal, h1, h3⟩ => ?_)
        (fun _ _ _ _ _ => by omega)
      -- Helper: deadEnd proof when neither q1 nor q3 yields a strictly admissible step
      have hdead : (∀ a ∈ st.uA, ∀ b ∈ aliveB k f₀, .right b ∉ st.blocked →
            ¬(c (a, b) - (π .source - θ) + π (.right b) < 0)) →
          (∀ a ∈ st.uA, ∀ b ∈ st.uB, .sink ∉ st.blocked →
            ¬(c (a, b) - (π .source - θ) + (π .sink + θ) < 0)) →
          ∀ step : AliveStep r n, step.src = .source →
            step.Valid c k θ f₀ f π st.uA st.uB → step.dst ∈ st.blocked := by
        intro hno1 hno3 step hsrc_eq hval
        cases step with
        | direct e =>
          rcases e with ⟨arc, fwd⟩
          cases fwd
          · cases arc <;> simp [ResArc.src_eq_ite] at hsrc_eq
          · cases arc with
            | srcToLeft a =>
              by_contra hnb
              have haA : a ∈ aliveA k f₀ :=
                (mem_aliveA_iff k f₀ a).mpr ((mem_aliveVerts_iff k f₀ _).mp hval.2.2)
              have hff : f (.srcToLeft a) = false := by
                simpa [ResArc.inResidual_eq_ite] using hval.1.1
              have hm := hcur.src a haA hff hval.1.2 hnb
              rw [hsrc] at hm; cases hm
            | bip _ _ => simp [ResArc.src_eq_ite] at hsrc_eq
            | rightToSink _ => simp [ResArc.src_eq_ite] at hsrc_eq
        | deadLeft a b =>
          by_contra hnb
          exact hno1 a hval.1 b hval.2.1 hnb hval.2.2
        | deadRight _ _ => simp at hsrc_eq
        | deadBoth a b =>
          by_contra hnb
          exact hno3 a hval.1 b hval.2.1 hnb hval.2.2
      have hno1_of : (∀ p, q1 = some p → ¬(c p - (π .source - θ) + π (.right p.2) < 0)) →
          ∀ a ∈ st.uA, ∀ b ∈ aliveB k f₀, .right b ∉ st.blocked →
            ¬(c (a, b) - (π .source - θ) + π (.right b) < 0) := by
        intro hq1_ge a ha b hb hnb hlt
        cases hq1_eq : q1 with
        | none =>
          have hem := (bcpQuery_eq_none_iff c (s 1)).mp (h1.symm.trans hq1_eq)
          rcases hem with hA | hB'
          · rw [hal.act1A] at hA; rw [hA] at ha; exact Finset.notMem_empty a ha
          · have hmb : b ∈ (s 1).activeB := hal.act1B.symm ▸ Finset.mem_filter.mpr ⟨hb, hnb⟩
            rw [hB'] at hmb; exact Finset.notMem_empty b hmb
        | some p =>
          have hmem := bcpQuery_some_mem (h1.symm.trans hq1_eq)
          rw [hal.act1A, hal.act1B] at hmem
          have hmin := bcpQuery_some_min (h1.symm.trans hq1_eq) (hal.act1A.symm ▸ ha)
            (hal.act1B.symm ▸ Finset.mem_filter.mpr ⟨hb, hnb⟩)
          simp only [bcpPairCost_eq, hal.wt1A p.1 hmem.1, hal.wt1B p.2 hmem.2,
            hal.wt1A a ha, hal.wt1B b (Finset.mem_filter.mpr ⟨hb, hnb⟩)] at hmin
          exact hq1_ge p hq1_eq (by linarith)
      have hno3_of : (∀ p, q3 = some p → ¬(.sink ∉ st.blocked ∧
            c p - (π .source - θ) + (π .sink + θ) < 0)) →
          ∀ a ∈ st.uA, ∀ b ∈ st.uB, .sink ∉ st.blocked →
            ¬(c (a, b) - (π .source - θ) + (π .sink + θ) < 0) := by
        intro hq3_ge a ha b hb hnb hlt
        cases hq3_eq : q3 with
        | none =>
          have hem := (bcpQuery_eq_none_iff c (s 3)).mp (h3.symm.trans hq3_eq)
          rcases hem with hA | hB'
          · rw [hal.act3A] at hA; rw [hA] at ha; exact Finset.notMem_empty a ha
          · rw [hal.act3B] at hB'; rw [hB'] at hb; exact Finset.notMem_empty b hb
        | some p =>
          have hmem := bcpQuery_some_mem (h3.symm.trans hq3_eq)
          rw [hal.act3A, hal.act3B] at hmem
          have hmin := bcpQuery_some_min (h3.symm.trans hq3_eq)
            (hal.act3A.symm ▸ ha) (hal.act3B.symm ▸ hb)
          simp only [bcpPairCost_eq, hal.wt3A p.1 hmem.1, hal.wt3B p.2 hmem.2,
            hal.wt3A a ha, hal.wt3B b hb] at hmin
          exact hq3_ge p hq3_eq ⟨hnb, by linarith⟩
      cases hq1_eq : q1 with
      | some p =>
        rcases p with ⟨a, b⟩
        dsimp only
        split_ifs with hlt1
        · have hmem := bcpQuery_some_mem (h1.symm.trans hq1_eq)
          rw [hal.act1A, hal.act1B] at hmem
          obtain ⟨hbA, hbNB⟩ := Finset.mem_filter.mp hmem.2
          exact ⟨hal, rfl, ⟨hmem.1, hbA, of_decide_eq_true hlt1⟩, hbNB⟩
        · have hge1 : ¬(c (a, b) - (π .source - θ) + π (.right b) < 0) :=
            of_decide_eq_false (by simpa using hlt1)
          cases hq3_eq : q3 with
          | some p' =>
            rcases p' with ⟨a', b'⟩
            dsimp only
            split_ifs with hlt3
            · obtain ⟨hnb, hlt3'⟩ := of_decide_eq_true hlt3
              have hmem := bcpQuery_some_mem (h3.symm.trans hq3_eq)
              rw [hal.act3A, hal.act3B] at hmem
              exact ⟨hal, rfl, ⟨hmem.1, hmem.2, hlt3'⟩, hnb⟩
            · have hge3 : ¬(.sink ∉ st.blocked ∧
                  c (a', b') - (π .source - θ) + (π .sink + θ) < 0) :=
                of_decide_eq_false (by simpa using hlt3)
              exact ⟨hal, hdead (hno1_of fun p hp => by rw [hq1_eq] at hp; cases hp; exact hge1)
                (hno3_of fun p hp => by rw [hq3_eq] at hp; cases hp; exact hge3)⟩
          | none =>
            exact ⟨hal, hdead (hno1_of fun p hp => by rw [hq1_eq] at hp; cases hp; exact hge1)
              (hno3_of fun _ hp => by rw [hq3_eq] at hp; cases hp)⟩
      | none =>
        cases hq3_eq : q3 with
        | some p' =>
          rcases p' with ⟨a', b'⟩
          dsimp only
          split_ifs with hlt3
          · obtain ⟨hnb, hlt3'⟩ := of_decide_eq_true hlt3
            have hmem := bcpQuery_some_mem (h3.symm.trans hq3_eq)
            rw [hal.act3A, hal.act3B] at hmem
            exact ⟨hal, rfl, ⟨hmem.1, hmem.2, hlt3'⟩, hnb⟩
          · have hge3 : ¬(.sink ∉ st.blocked ∧
                c (a', b') - (π .source - θ) + (π .sink + θ) < 0) :=
              of_decide_eq_false (by simpa using hlt3)
            exact ⟨hal, hdead (hno1_of fun _ hp => by rw [hq1_eq] at hp; cases hp)
              (hno3_of fun p hp => by rw [hq3_eq] at hp; cases hp; exact hge3)⟩
        | none =>
          exact ⟨hal, hdead (hno1_of fun _ hp => by rw [hq1_eq] at hp; cases hp)
            (hno3_of fun _ hp => by rw [hq3_eq] at hp; cases hp)⟩
  | sink =>
    dsimp only
    cases hsnk : st.remSnk with
    | cons b rest =>
      have hbA : b ∈ aliveB k f₀ := hcur.snkSub b (by simp [hsnk])
      have htick := costHoare_tickSteps (c := c) bcpCharge (BlockBcpAligned k f₀ π st) 1
      refine htick.bind (next := fun _ _ => 0)
        (fun _ => StateTransitionSpec.CostHoare.pure _ fun s hal => ?_)
        (fun _ _ _ _ _ => by omega)
      split_ifs with hcond
      · obtain ⟨hft, hbnb, hlt⟩ := of_decide_eq_true hcond
        exact ⟨hal, rfl, ⟨⟨by simp [ResArc.inResidual_eq_ite, f, hft], hlt⟩,
          (mem_aliveVerts_iff k f₀ _).mpr (isAlive_sink k f₀),
          (mem_aliveVerts_iff k f₀ _).mpr ((mem_aliveB_iff k f₀ b).mp hbA)⟩, hbnb⟩
      · have hnot : ¬(f (.rightToSink b) = true ∧ .right b ∉ st.blocked ∧
            (ResArc.mk (.rightToSink b) false).reducedCost c π < 0) :=
          of_decide_eq_false (by simpa using hcond)
        refine ⟨hal, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨hcur.exc, hcur.src, fun b' hb' hft hlt hnb => ?_, hcur.bwd, hcur.srcSub,
            fun b' hb' => hcur.snkSub b' (by simp [hsnk, hb']), hcur.bwdSub⟩, ?_⟩
        · have hm := hcur.snk b' hb' hft hlt hnb
          rw [hsnk, List.mem_cons] at hm
          rcases hm with rfl | hrest
          · exact absurd ⟨hft, hnb, hlt⟩ hnot
          · exact hrest
        · dsimp only; simp only [List.length_cons]; omega
    | nil =>
      have htick := costHoare_tickSteps (c := c) bcpCharge (BlockBcpAligned k f₀ π st) 1
      refine htick.bind (next := fun _ _ => 0)
        (fun _ => StateTransitionSpec.CostHoare.pure _ fun s hal => ?_)
        (fun _ _ _ _ _ => by omega)
      refine ⟨hal, fun step hsrc_eq hval => ?_⟩
      cases step with
      | direct e =>
        rcases e with ⟨arc, fwd⟩
        cases fwd
        · cases arc with
          | rightToSink b =>
            by_contra hnb
            have hbA : b ∈ aliveB k f₀ :=
              (mem_aliveB_iff k f₀ b).mpr ((mem_aliveVerts_iff k f₀ _).mp hval.2.2)
            have hft : f (.rightToSink b) = true := by
              simpa [ResArc.inResidual_eq_ite] using hval.1.1
            have hm := hcur.snk b hbA hft hval.1.2 hnb
            rw [hsnk] at hm; cases hm
          | srcToLeft _ => simp [ResArc.src_eq_ite] at hsrc_eq
          | bip _ _ => simp [ResArc.src_eq_ite] at hsrc_eq
        · cases arc <;> simp [ResArc.src_eq_ite] at hsrc_eq
      | deadLeft _ _ => simp at hsrc_eq
      | deadRight _ _ => simp at hsrc_eq
      | deadBoth _ _ => simp at hsrc_eq
  | right b =>
    dsimp only
    cases hbwd : st.remBwdB b with
    | cons a rest =>
      have haA : a ∈ aliveA k f₀ := hcur.bwdSub b a (by simp [hbwd])
      have htick := costHoare_tickSteps (c := c) bcpCharge (BlockBcpAligned k f₀ π st) 1
      refine htick.bind (next := fun _ _ => 0)
        (fun _ => StateTransitionSpec.CostHoare.pure _ fun s hal => ?_)
        (fun _ _ _ _ _ => by omega)
      split_ifs with hcond
      · obtain ⟨hft, hanb, hlt⟩ := of_decide_eq_true hcond
        exact ⟨hal, rfl, ⟨⟨by simp [ResArc.inResidual_eq_ite, f, hft], hlt⟩, huA,
          (mem_aliveVerts_iff k f₀ _).mpr ((mem_aliveA_iff k f₀ a).mp haA)⟩, hanb⟩
      · have hnot : ¬(f (.bip a b) = true ∧ .left a ∉ st.blocked ∧
            (ResArc.mk (.bip a b) false).reducedCost c π < 0) :=
          of_decide_eq_false (by simpa using hcond)
        refine ⟨hal, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨hcur.exc, hcur.src, hcur.snk, fun b' a' hft hlt hnb => ?_, hcur.srcSub, hcur.snkSub,
            fun b' a' ha' => ?_⟩, ?_⟩
        · dsimp only
          by_cases hbb : b' = b
          · subst hbb
            simp only [Function.update_self]
            have hm := hcur.bwd b' a' hft hlt hnb
            rw [hbwd, List.mem_cons] at hm
            rcases hm with rfl | hrest
            · exact absurd ⟨hft, hnb, hlt⟩ hnot
            · exact hrest
          · rw [Function.update_of_ne hbb]; exact hcur.bwd b' a' hft hlt hnb
        · dsimp only at ha'
          by_cases hbb : b' = b
          · subst hbb; simp only [Function.update_self] at ha'
            exact hcur.bwdSub b' a' (by simp [hbwd, ha'])
          · rw [Function.update_of_ne hbb] at ha'; exact hcur.bwdSub b' a' ha'
        · dsimp only
          have hsum : (∑ b' : Fin n, (Function.update st.remBwdB b rest b').length) + 1 =
              ∑ b' : Fin n, (st.remBwdB b').length := by
            have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
              (fun b' => (Function.update st.remBwdB b rest b').length) (Finset.mem_univ b)
            have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
              (fun b' => (st.remBwdB b').length) (Finset.mem_univ b)
            have heq : (∑ b' ∈ Finset.univ.erase b,
                (Function.update st.remBwdB b rest b').length) =
                ∑ b' ∈ Finset.univ.erase b, (st.remBwdB b').length :=
              Finset.sum_congr rfl fun b' hb' => by
                rw [Function.update_of_ne (Finset.mem_erase.mp hb').1]
            simp only [Function.update_self] at h1
            rw [hbwd, List.length_cons] at h2
            omega
          omega
    | nil =>
      have htick := costHoare_tickSteps (c := c) bcpCharge (BlockBcpAligned k f₀ π st) 1
      refine htick.bind (next := fun _ _ => 0)
        (fun _ => StateTransitionSpec.CostHoare.pure _ fun s hal => ?_)
        (fun _ _ _ _ _ => by omega)
      split_ifs with hcond
      · obtain ⟨hff, htnb, hlt⟩ := of_decide_eq_true hcond
        exact ⟨hal, rfl, ⟨⟨by simp [ResArc.inResidual_eq_ite, f, hff], hlt⟩, huA,
          (mem_aliveVerts_iff k f₀ _).mpr (isAlive_sink k f₀)⟩, htnb⟩
      · have hnot : ¬(f (.rightToSink b) = false ∧ .sink ∉ st.blocked ∧
            (ResArc.mk (.rightToSink b) true).reducedCost c π < 0) :=
          of_decide_eq_false (by simpa using hcond)
        refine ⟨hal, fun step hsrc_eq hval => ?_⟩
        cases step with
        | direct e =>
          rcases e with ⟨arc, fwd⟩
          cases fwd
          · cases arc with
            | bip a b' =>
              have hbb : b' = b := by simpa [ResArc.src_eq_ite] using hsrc_eq
              subst hbb
              by_contra hnb
              have hft : f (.bip a b') = true := by simpa [ResArc.inResidual_eq_ite] using hval.1.1
              have hm := hcur.bwd b' a hft hval.1.2 hnb
              rw [hbwd] at hm; cases hm
            | srcToLeft _ => simp [ResArc.src_eq_ite] at hsrc_eq
            | rightToSink _ => simp [ResArc.src_eq_ite] at hsrc_eq
          · cases arc with
            | rightToSink b' =>
              have hbb : b' = b := by simpa [ResArc.src_eq_ite] using hsrc_eq
              subst hbb
              by_contra hnb
              have hff : f (.rightToSink b') = false := by
                simpa [ResArc.inResidual_eq_ite] using hval.1.1
              exact hnot ⟨hff, hnb, hval.1.2⟩
            | srcToLeft _ => simp [ResArc.src_eq_ite] at hsrc_eq
            | bip _ _ => simp [ResArc.src_eq_ite] at hsrc_eq
        | deadLeft _ _ => simp at hsrc_eq
        | deadRight _ _ => simp at hsrc_eq
        | deadBoth _ _ => simp at hsrc_eq
  | left a =>
    dsimp only
    have haA : a ∈ aliveA k f₀ := (mem_aliveA_iff k f₀ a).mpr ((mem_aliveVerts_iff k f₀ _).mp huA)
    split_ifs with hcond
    · obtain ⟨hft, hsnb, hlt⟩ := of_decide_eq_true hcond
      have htick := costHoare_tickSteps (c := c) bcpCharge (BlockBcpAligned k f₀ π st) 1
      refine htick.bind (next := fun _ _ => 0)
        (fun _ => StateTransitionSpec.CostHoare.pure _ fun s hal =>
        ⟨hal, rfl, ⟨⟨by simp [ResArc.inResidual_eq_ite, f, hft], hlt⟩, huA,
          (mem_aliveVerts_iff k f₀ _).mpr (isAlive_source k f₀)⟩, hsnb⟩)
        (fun _ _ _ _ _ => by omega)
    · have hno_src : ¬(f (.srcToLeft a) = true ∧ .source ∉ st.blocked ∧
          (ResArc.mk (.srcToLeft a) false).reducedCost c π < 0) :=
        of_decide_eq_false (by simpa using hcond)
      have hq0 := costHoare_queryBcp0ForA (c := c) (k := k) (f₀ := f₀) hunit π st a bcpCharge hB
      refine hq0.bind (next := fun _ _ => 3 * B + 1) (fun q0 => ?_)
        (fun _ _ _ _ _ => by omega)
      let Q0 : Prop :=
        (∀ p, q0 = some p → p.1 = a ∧ p.2 ∈ aliveB k f₀ ∧ .right p.2 ∉ st.blocked ∧
          f (.bip a p.2) = false ∧
          ∀ b ∈ aliveB k f₀, .right b ∉ st.blocked → f (.bip a b) = false →
            c (a, p.2) - π (.left a) + π (.right p.2) ≤ c (a, b) - π (.left a) + π (.right b)) ∧
        (q0 = none → ∀ b ∈ aliveB k f₀, f (.bip a b) = false → .right b ∈ st.blocked)
      refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q0)
        (budget := fun _ => 3 * B + 1) fun ⟨hq0s, hq0n⟩ => ?_).consequence
        (fun s ⟨hal, hs, hn⟩ => ⟨⟨hs, hn⟩, hal⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
      have hq2 := costHoare_queryBcp2ForA (c := c) (k := k) (f₀ := f₀) (π := π) (st := st)
        a bcpCharge hB
      refine hq2.bind (next := fun _ _ => 1) (fun q2 => ?_) (fun _ _ _ _ _ => by omega)
      let Q2 : Prop :=
        (∀ p, q2 = some p → p.1 = a ∧ p.2 ∈ st.uB ∧
          ∀ b ∈ st.uB, c (a, p.2) - π (.left a) ≤ c (a, b) - π (.left a)) ∧
        (q2 = none → st.uB = ∅)
      refine (costHoare_and_left (D := multiBcpSpec (Fin 4) c) (Q := Q2)
        (budget := fun _ => 1) fun ⟨hq2s, hq2n⟩ => ?_).consequence
        (fun s ⟨hal, hs, hn⟩ => ⟨⟨hs, hn⟩, hal⟩) (fun _ _ h => h.2) (fun _ _ => le_rfl)
      have htick := costHoare_tickSteps (c := c) bcpCharge (BlockBcpAligned k f₀ π st) 1
      refine htick.bind (next := fun _ _ => 0)
        (fun _ => StateTransitionSpec.CostHoare.pure _ fun s hal => ?_)
        (fun _ _ _ _ _ => by omega)
      have hdead : (∀ b ∈ aliveB k f₀, .right b ∉ st.blocked → f (.bip a b) = false →
            ¬(c (a, b) - π (.left a) + π (.right b) < 0)) →
          (∀ b ∈ st.uB, .sink ∉ st.blocked →
            ¬(c (a, b) - π (.left a) + (π .sink + θ) < 0)) →
          ∀ step : AliveStep r n, step.src = .left a →
            step.Valid c k θ f₀ f π st.uA st.uB → step.dst ∈ st.blocked := by
        intro hno0 hno2 step hsrc_eq hval
        cases step with
        | direct e =>
          rcases e with ⟨arc, fwd⟩
          cases fwd
          · cases arc with
            | srcToLeft a' =>
              have ha' : a' = a := by simpa [ResArc.src_eq_ite] using hsrc_eq
              subst ha'
              by_contra hnb
              have hft : f (.srcToLeft a') = true := by
                simpa [ResArc.inResidual_eq_ite] using hval.1.1
              exact hno_src ⟨hft, hnb, hval.1.2⟩
            | bip _ _ => simp [ResArc.src_eq_ite] at hsrc_eq
            | rightToSink _ => simp [ResArc.src_eq_ite] at hsrc_eq
          · cases arc with
            | bip a' b =>
              have ha' : a' = a := by simpa [ResArc.src_eq_ite] using hsrc_eq
              subst ha'
              by_contra hnb
              have hbA : b ∈ aliveB k f₀ :=
                (mem_aliveB_iff k f₀ b).mpr ((mem_aliveVerts_iff k f₀ _).mp hval.2.2)
              have hff : f (.bip a' b) = false := by simpa [ResArc.inResidual_eq_ite] using hval.1.1
              have hlt : c (a', b) - π (.left a') + π (.right b) < 0 := by
                simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq] using hval.1.2
              exact hno0 b hbA hnb hff hlt
            | srcToLeft _ => simp [ResArc.src_eq_ite] at hsrc_eq
            | rightToSink _ => simp [ResArc.src_eq_ite] at hsrc_eq
        | deadLeft _ _ => simp at hsrc_eq
        | deadRight a' b =>
          have ha' : a' = a := by simpa using hsrc_eq
          subst ha'
          by_contra hnb
          exact hno2 b hval.2.1 hnb hval.2.2
        | deadBoth _ _ => simp at hsrc_eq
      cases hq0_eq : q0 with
      | some p =>
        rcases p with ⟨a0, b⟩
        dsimp only
        obtain ⟨_, hbA, hbNB, hff, hmin0⟩ := hq0s (a0, b) hq0_eq
        split_ifs with hlt0
        · refine ⟨hal, rfl, ⟨⟨by simp [ResArc.inResidual_eq_ite, hff], ?_⟩, huA,
            (mem_aliveVerts_iff k f₀ _).mpr ((mem_aliveB_iff k f₀ b).mp hbA)⟩, hbNB⟩
          simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq] using
            of_decide_eq_true hlt0
        · have hge0 : ¬(c (a, b) - π (.left a) + π (.right b) < 0) :=
            of_decide_eq_false (by simpa using hlt0)
          have hno0 : ∀ b' ∈ aliveB k f₀, .right b' ∉ st.blocked → f (.bip a b') = false →
              ¬(c (a, b') - π (.left a) + π (.right b') < 0) := fun b' hb' hnb' hff' hlt' =>
            hge0 (lt_of_le_of_lt (hmin0 b' hb' hnb' hff') hlt')
          cases hq2_eq : q2 with
          | some p' =>
            rcases p' with ⟨a2, b'⟩
            dsimp only
            obtain ⟨_, hb'u, hmin2⟩ := hq2s (a2, b') hq2_eq
            split_ifs with hlt2
            · obtain ⟨htnb, hlt2'⟩ := of_decide_eq_true hlt2
              exact ⟨hal, rfl, ⟨haA, hb'u, hlt2'⟩, htnb⟩
            · have hge2 : ¬(.sink ∉ st.blocked ∧
                  c (a, b') - π (.left a) + (π .sink + θ) < 0) :=
                of_decide_eq_false (by simpa using hlt2)
              exact ⟨hal, hdead hno0 fun b'' hb'' hnb'' hlt'' =>
                hge2 ⟨hnb'', by linarith [hmin2 b'' hb'']⟩⟩
          | none =>
            have huB0 : st.uB = ∅ := hq2n hq2_eq
            exact ⟨hal, hdead hno0 fun b'' hb'' _ _ => by
              rw [huB0] at hb''; exact Finset.notMem_empty b'' hb''⟩
      | none =>
        have hno0 : ∀ b' ∈ aliveB k f₀, .right b' ∉ st.blocked → f (.bip a b') = false →
            ¬(c (a, b') - π (.left a) + π (.right b') < 0) := fun b' hb' hnb' hff' _ =>
          hnb' (hq0n hq0_eq b' hb' hff')
        cases hq2_eq : q2 with
        | some p' =>
          rcases p' with ⟨a2, b'⟩
          dsimp only
          obtain ⟨_, hb'u, hmin2⟩ := hq2s (a2, b') hq2_eq
          split_ifs with hlt2
          · obtain ⟨htnb, hlt2'⟩ := of_decide_eq_true hlt2
            exact ⟨hal, rfl, ⟨haA, hb'u, hlt2'⟩, htnb⟩
          · have hge2 : ¬(.sink ∉ st.blocked ∧
                c (a, b') - π (.left a) + (π .sink + θ) < 0) :=
              of_decide_eq_false (by simpa using hlt2)
            exact ⟨hal, hdead hno0 fun b'' hb'' hnb'' hlt'' =>
              hge2 ⟨hnb'', by linarith [hmin2 b'' hb'']⟩⟩
        | none =>
          have huB0 : st.uB = ∅ := hq2n hq2_eq
          exact ⟨hal, hdead hno0 fun b'' hb'' _ _ => by
            rw [huB0] at hb''; exact Finset.notMem_empty b'' hb''⟩

end

end Papers.arxiv_1903_09358

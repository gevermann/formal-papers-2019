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

public import Papers.arxiv_1903_09358.CostScalingRefine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Fast 4-BCP Hungarian Search for `Refine` (Section 3.3)

Implements the 4-BCP Hungarian search with lazy potential updates and rewinding from Section 3.3
of Agarwal, Chang, and Xiao (*Efficient Algorithms for Geometric Partial Matching*,
`arXiv:1903.09358`, `main.tex:955-1122`).

## Main definitions
* `UnitDegreeInv`: unit bipartite out- and in-degree invariant ensuring no saturated bipartite arc
  crosses from `aliveA ∩ X` to `aliveB \ X`.
* `DeadPotStrictInv`: dead-node potential invariant `π(deadA) = π(s) - θ`, `π(deadB) = π(t) + θ`.
* `RefineBcpAligned`: alignment of the four dynamic BCP structures (`Fin 4 → BcpState r n`).
* `clearRefineBcp`, `initRefineBcp`, `refineHungarianSearch`: executable `multiBcpSpec (Fin 4) c`
  clients for preprocessing and one Hungarian search pass with rewinding.

## Main results
* `costHoare_clearRefineBcp`, `costHoare_initRefineBcp`: `O((r + n) * B)` preprocessing bounds.
* `costHoare_refineHungarianSearch`: `O(k * (B + log(r + n + 2)))` correctness and cost bound
  establishing `HasStrictAdmissibleAugPath`, `IsThetaOptimal`, `DeadPotStrictInv`, and the
  `+θ` excess potential jump when no strictly admissible augmenting path existed initially.
-/

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure

public section

variable {r n : ℕ}

/-! ### Structural Invariants & Alive-Vertex Partition -/

/-- Unit left bipartite out-degree invariant: each left node has at most one saturated outgoing
bipartite arc (preserved by `Scale-Init` and every simple admissible path/cycle augmentation). -/
@[expose] def UnitDegreeInv (f : IntPseudoflow r n) : Prop :=
  ∀ a : Fin r, (Finset.univ.filter fun b : Fin n => f (.bip a b) = true).card ≤ 1

theorem unitDegreeInv_zero : UnitDegreeInv (fun _ : NetArc r n => false) := by
  intro _; simp

theorem unitDegreeInv_of_isCirculation {k : ℕ} {f : IntPseudoflow r n} (hf : IsCirculation k f) :
    UnitDegreeInv f := by
  intro a
  have hbal := hf (.left a)
  rw [imbalance_left] at hbal
  cases f (.srcToLeft a) <;> simp only [flowVal_eq_ite] at hbal <;> omega

theorem unitDegreeInv_scaleInitFlow (c : Fin r × Fin n → ℝ) (θ : ℝ)
    {f : IntPseudoflow r n} (h : UnitDegreeInv f) (π : NetVertex r n → ℝ) :
    UnitDegreeInv (scaleInitFlow c θ f π) := fun a =>
  (Finset.card_le_card fun _ hb => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, scaleInitFlow_imp c θ f π _ (Finset.mem_filter.mp hb).2⟩).trans (h a)

theorem unitDegreeInv_flowOfMatching {k : ℕ} {M : Finset (Fin r × Fin n)}
    (hM : IsPartialMatching k M) : UnitDegreeInv (flowOfMatching M) :=
  unitDegreeInv_of_isCirculation (isCirculation_flowOfMatching hM)

/-- Strict dead-potential invariant: dead nodes in `A` sit at `π(s) - θ` and dead nodes in `B`
sit at `π(t) + θ`. -/
@[expose] def DeadPotStrictInv (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) : Prop :=
  (∀ a ∈ deadA k f, π (.left a) = π .source - θ) ∧
  (∀ b ∈ deadB k f, π (.right b) = π .sink + θ)

theorem deadPotStrictInv_recoverDeadPotStrict (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) :
    DeadPotStrictInv k θ f (recoverDeadPotStrict k θ f π) := by
  refine ⟨fun a ha => by simp [recoverDeadPotStrict_left_eq, ha],
    fun b hb => by simp [recoverDeadPotStrict_right_eq, hb]⟩

theorem isAlive_source (k : ℕ) (f : IntPseudoflow r n) : IsAlive k f .source :=
  fun hd => hd.1 rfl

theorem isAlive_sink (k : ℕ) (f : IntPseudoflow r n) : IsAlive k f .sink :=
  fun hd => hd.2.1 rfl

theorem isAlive_of_isExcess {k : ℕ} {f : IntPseudoflow r n} {v : NetVertex r n}
    (hv : IsExcess k f v) : IsAlive k f v :=
  fun hd => ne_of_gt hv hd.2.2.1

theorem isAlive_of_isDeficit {k : ℕ} {f : IntPseudoflow r n} {v : NetVertex r n}
    (hv : IsDeficit k f v) : IsAlive k f v :=
  fun hd => ne_of_lt hv hd.2.2.1

/-- Set of all alive vertices in `N`. -/
def aliveVerts (k : ℕ) (f : IntPseudoflow r n) : Finset (NetVertex r n) :=
  insert .source (insert .sink ((aliveA k f).image NetVertex.left ∪
    (aliveB k f).image NetVertex.right))

theorem mem_aliveVerts_iff (k : ℕ) (f : IntPseudoflow r n) (v : NetVertex r n) :
    v ∈ aliveVerts k f ↔ IsAlive k f v := by
  cases v with
  | source => simp [aliveVerts, isAlive_source]
  | sink => simp [aliveVerts, isAlive_sink]
  | left a => simp [aliveVerts, mem_aliveA_iff]
  | right b => simp [aliveVerts, mem_aliveB_iff]

theorem card_aliveVerts_eq (k : ℕ) (f : IntPseudoflow r n) :
    (aliveVerts k f).card = (aliveA k f).card + (aliveB k f).card + 2 := by
  have hdisj :
      Disjoint ((aliveA k f).image (NetVertex.left (n := n)))
        ((aliveB k f).image (NetVertex.right (r := r))) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
    cases hEq
  have hL : ((aliveA k f).image (NetVertex.left (n := n))).card = (aliveA k f).card :=
    Finset.card_image_of_injective _ fun _ _ h => NetVertex.left.inj h
  have hR : ((aliveB k f).image (NetVertex.right (r := r))).card = (aliveB k f).card :=
    Finset.card_image_of_injective _ fun _ _ h => NetVertex.right.inj h
  have hsnk : (NetVertex.sink (r := r) (n := n)) ∉
      ((aliveA k f).image NetVertex.left ∪ (aliveB k f).image NetVertex.right) := by simp
  have hsrc : (NetVertex.source (r := r) (n := n)) ∉
      insert NetVertex.sink
        ((aliveA k f).image NetVertex.left ∪ (aliveB k f).image NetVertex.right) := by simp
  rw [aliveVerts, Finset.card_insert_of_notMem hsrc, Finset.card_insert_of_notMem hsnk,
    Finset.card_union_of_disjoint hdisj, hL, hR]

theorem card_aliveVerts_le {k : ℕ} {f : IntPseudoflow r n} (hexc : totalExcess k f ≤ 3 * k) :
    (aliveVerts k f).card ≤ 30 * k + 2 := by
  rw [card_aliveVerts_eq]
  have h1 := card_alive_le k f
  have h2 := lemma_supp_size_pseudoflow k f
  omega

/-- Excess vertices in `A`. -/
def excA (k : ℕ) (f : IntPseudoflow r n) : Finset (Fin r) :=
  Finset.univ.filter fun a => decide (0 < imbalance k f (.left a))

/-- Excess vertices in `B`. -/
def excB (k : ℕ) (f : IntPseudoflow r n) : Finset (Fin n) :=
  Finset.univ.filter fun b => decide (0 < imbalance k f (.right b))

theorem mem_excA_iff (k : ℕ) (f : IntPseudoflow r n) (a : Fin r) :
    a ∈ excA k f ↔ IsExcess k f (.left a) := by
  simp [excA, isExcess_iff]

theorem mem_excB_iff (k : ℕ) (f : IntPseudoflow r n) (b : Fin n) :
    b ∈ excB k f ↔ IsExcess k f (.right b) := by
  simp [excB, isExcess_iff]

theorem excA_subset_aliveA (k : ℕ) (f : IntPseudoflow r n) : excA k f ⊆ aliveA k f :=
  fun a ha => (mem_aliveA_iff k f a).mpr (isAlive_of_isExcess ((mem_excA_iff k f a).mp ha))

theorem excB_subset_aliveB (k : ℕ) (f : IntPseudoflow r n) : excB k f ⊆ aliveB k f :=
  fun b hb => (mem_aliveB_iff k f b).mpr (isAlive_of_isExcess ((mem_excB_iff k f b).mp hb))

theorem card_excA_le (k : ℕ) (f : IntPseudoflow r n) :
    (excA k f).card ≤ totalExcess k f := by
  have hsub : (excA k f).image (NetVertex.left (n := n)) ⊆
      Finset.univ.filter (fun v : NetVertex r n => 0 < (imbalance k f v).toNat) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    have hpos : 0 < imbalance k f (.left a) := (mem_excA_iff k f a).mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have h1 : (excA k f).card = ((excA k f).image (NetVertex.left (n := n))).card :=
    (Finset.card_image_of_injective _ fun _ _ h => NetVertex.left.inj h).symm
  rw [h1]
  calc ((excA k f).image (NetVertex.left (n := n))).card
      ≤ (Finset.univ.filter fun v : NetVertex r n => 0 < (imbalance k f v).toNat).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v : NetVertex r n, (imbalance k f v).toNat := by
        rw [Finset.card_filter]
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases h : 0 < (imbalance k f v).toNat
        · simp [h]; omega
        · simp [h]
    _ = totalExcess k f := rfl

/-- Boolean membership predicate for `fullCut`. -/
private def inFullCutBool (k : ℕ) (f : IntPseudoflow r n) (X : Finset (NetVertex r n)) :
    NetVertex r n → Bool
  | .source => decide (.source ∈ X)
  | .sink => decide (.sink ∈ X)
  | .left a => if a ∈ deadA k f then decide (.source ∈ X) else decide (.left a ∈ X)
  | .right b => if b ∈ deadB k f then decide (.sink ∈ X) else decide (.right b ∈ X)

/-- Full cut induced by an alive-vertex subset `X`: dead `A` nodes follow `.source` and dead `B`
nodes follow `.sink`. -/
def fullCut (k : ℕ) (f : IntPseudoflow r n) (X : Finset (NetVertex r n)) :
    Finset (NetVertex r n) :=
  Finset.univ.filter fun v => inFullCutBool k f X v = true

theorem mem_fullCut_of_alive {k : ℕ} {f : IntPseudoflow r n} {X : Finset (NetVertex r n)}
    {v : NetVertex r n} (hv : IsAlive k f v) :
    v ∈ fullCut k f X ↔ v ∈ X := by
  rw [fullCut, Finset.mem_filter]
  cases v with
  | source => simp [inFullCutBool]
  | sink => simp [inFullCutBool]
  | left a =>
    have hnd : a ∉ deadA k f := fun h => hv ((mem_deadA_iff k f a).mp h)
    simp [inFullCutBool, hnd]
  | right b =>
    have hnd : b ∉ deadB k f := fun h => hv ((mem_deadB_iff k f b).mp h)
    simp [inFullCutBool, hnd]

theorem mem_fullCut_deadA {k : ℕ} {f : IntPseudoflow r n} {X : Finset (NetVertex r n)}
    {a : Fin r} (ha : a ∈ deadA k f) :
    .left a ∈ fullCut k f X ↔ .source ∈ X := by
  rw [fullCut, Finset.mem_filter]
  simp [inFullCutBool, ha]

theorem mem_fullCut_deadB {k : ℕ} {f : IntPseudoflow r n} {X : Finset (NetVertex r n)}
    {b : Fin n} (hb : b ∈ deadB k f) :
    .right b ∈ fullCut k f X ↔ .sink ∈ X := by
  rw [fullCut, Finset.mem_filter]
  simp [inFullCutBool, hb]

/-! ### 4-BCP Outer Alignment & Preprocessing (`O((r + n) * B)`) -/

/-- Alignment of the 4 dynamic BCP structures (`Fin 4 → BcpState r n`) with `(f, π)` between
`Refine` searches (`main.tex:1025-1086`; recall `bcpPairCost c wA wB a b = c (a, b) - wA a + wB b`):
* BCP `0`: `excA` (weight `π(a)`) vs `aliveB \ excB` (weight `π(b)`);
* BCP `1`: `deadA` (weight `0`) vs `aliveB \ excB` (weight `π(b)`);
* BCP `2`: `excA` (weight `π(a)`) vs `deadB` (weight `0`);
* BCP `3`: `deadA` (weight `0`) vs `deadB` (weight `0`). -/
structure RefineBcpAligned (k : ℕ) (f : IntPseudoflow r n) (π : NetVertex r n → ℝ)
    (s : Fin 4 → BcpState r n) : Prop where
  act0A : (s 0).activeA = excA k f
  act0B : (s 0).activeB = aliveB k f \ excB k f
  wt0A : ∀ a ∈ excA k f, (s 0).weightA a = π (.left a)
  wt0B : ∀ b ∈ aliveB k f \ excB k f, (s 0).weightB b = π (.right b)
  act1A : (s 1).activeA = deadA k f
  act1B : (s 1).activeB = aliveB k f \ excB k f
  wt1A : ∀ a ∈ deadA k f, (s 1).weightA a = 0
  wt1B : ∀ b ∈ aliveB k f \ excB k f, (s 1).weightB b = π (.right b)
  act2A : (s 2).activeA = excA k f
  act2B : (s 2).activeB = deadB k f
  wt2A : ∀ a ∈ excA k f, (s 2).weightA a = π (.left a)
  wt2B : ∀ b ∈ deadB k f, (s 2).weightB b = 0
  act3A : (s 3).activeA = deadA k f
  act3B : (s 3).activeB = deadB k f
  wt3A : ∀ a ∈ deadA k f, (s 3).weightA a = 0
  wt3B : ∀ b ∈ deadB k f, (s 3).weightB b = 0

/-- Delete a list of left indices from a single BCP instance `idx`. -/
noncomputable def deleteListA {ι : Type} [DecidableEq ι] {c : Fin r × Fin n → ℝ}
    (idx : ι) : List (Fin r) → (multiBcpSpec ι c).Client Unit
  | [] => pure ()
  | a :: rest => do
    let _ ← bcpCall idx (BcpOp.deleteA a)
    deleteListA idx rest

/-- Delete a list of right indices from a single BCP instance `idx`. -/
noncomputable def deleteListB {ι : Type} [DecidableEq ι] {c : Fin r × Fin n → ℝ}
    (idx : ι) : List (Fin n) → (multiBcpSpec ι c).Client Unit
  | [] => pure ()
  | b :: rest => do
    let _ ← bcpCall idx (BcpOp.deleteB b)
    deleteListB idx rest

/-- Insert a list of left indices with weights `wA` into BCP instance `idx`. -/
noncomputable def insertListA {ι : Type} [DecidableEq ι] {c : Fin r × Fin n → ℝ}
    (idx : ι) (wA : Fin r → ℝ) : List (Fin r) → (multiBcpSpec ι c).Client Unit
  | [] => pure ()
  | a :: rest => do
    let _ ← bcpCall idx (BcpOp.insertA a (wA a))
    insertListA idx wA rest

/-- Insert a list of right indices with weights `wB` into BCP instance `idx`. -/
noncomputable def insertListB {ι : Type} [DecidableEq ι] {c : Fin r × Fin n → ℝ}
    (idx : ι) (wB : Fin n → ℝ) : List (Fin n) → (multiBcpSpec ι c).Client Unit
  | [] => pure ()
  | b :: rest => do
    let _ ← bcpCall idx (BcpOp.insertB b (wB b))
    insertListB idx wB rest

theorem costHoare_deleteListA {ι : Type} [DecidableEq ι] {c : Fin r × Fin n → ℝ}
    (bcpCharge : ι → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) (idx : ι) :
    ∀ (xs : List (Fin r)) (s₀ : ι → BcpState r n),
      (multiBcpSpec ι c).CostHoare (multiBcpCharge bcpCharge) (· = s₀) (deleteListA idx xs)
        (fun _ s =>
          (∀ j, j ≠ idx → s j = s₀ j) ∧
          (s idx).activeA = (s₀ idx).activeA \ xs.toFinset ∧
          (s idx).activeB = (s₀ idx).activeB ∧
          (s idx).weightA = (s₀ idx).weightA ∧
          (s idx).weightB = (s₀ idx).weightB)
        (fun _ => B * xs.length)
  | [], s₀ => StateTransitionSpec.CostHoare.pure () fun s hs => by
      subst hs; exact ⟨fun _ _ => rfl, by simp, rfl, rfl, rfl⟩
  | a :: rest, s₀ => by
    unfold deleteListA
    let s₁ := Function.update s₀ idx { (s₀ idx) with activeA := (s₀ idx).activeA.erase a }
    have h1 := costHoare_bcpCall (c := c) bcpCharge hB idx (BcpOp.deleteA a)
      (pre := fun s => s = s₀) (post := fun _ s => s = s₁) fun s hs => by
        subst hs; simp [s₁]
    have h2 := costHoare_deleteListA (c := c) bcpCharge hB idx rest s₁
    exact (h1.bind (fun _ => h2) fun _ _ _ _ _ => by
      simp only [List.length_cons]; ring_nf; omega).consequence (fun _ h => h)
      (fun _ s ⟨hother, hA, hB', hwA, hwB⟩ => by
        refine ⟨fun j hj => (hother j hj).trans (Function.update_of_ne hj _ s₀), ?_, ?_, ?_, ?_⟩
        · rw [hA]; simp only [s₁, Function.update_self, List.toFinset_cons]
          ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        · rw [hB']; simp [s₁]
        · rw [hwA]; simp [s₁]
        · rw [hwB]; simp [s₁]) (fun _ _ => le_rfl)

theorem costHoare_deleteListB {ι : Type} [DecidableEq ι] {c : Fin r × Fin n → ℝ}
    (bcpCharge : ι → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) (idx : ι) :
    ∀ (ys : List (Fin n)) (s₀ : ι → BcpState r n),
      (multiBcpSpec ι c).CostHoare (multiBcpCharge bcpCharge) (· = s₀) (deleteListB idx ys)
        (fun _ s =>
          (∀ j, j ≠ idx → s j = s₀ j) ∧
          (s idx).activeA = (s₀ idx).activeA ∧
          (s idx).activeB = (s₀ idx).activeB \ ys.toFinset ∧
          (s idx).weightA = (s₀ idx).weightA ∧
          (s idx).weightB = (s₀ idx).weightB)
        (fun _ => B * ys.length)
  | [], s₀ => StateTransitionSpec.CostHoare.pure () fun s hs => by
      subst hs; exact ⟨fun _ _ => rfl, rfl, by simp, rfl, rfl⟩
  | b :: rest, s₀ => by
    unfold deleteListB
    let s₁ := Function.update s₀ idx { (s₀ idx) with activeB := (s₀ idx).activeB.erase b }
    have h1 := costHoare_bcpCall (c := c) bcpCharge hB idx (BcpOp.deleteB b)
      (pre := fun s => s = s₀) (post := fun _ s => s = s₁) fun s hs => by
        subst hs; simp [s₁]
    have h2 := costHoare_deleteListB (c := c) bcpCharge hB idx rest s₁
    exact (h1.bind (fun _ => h2) fun _ _ _ _ _ => by
      simp only [List.length_cons]; ring_nf; omega).consequence (fun _ h => h)
      (fun _ s ⟨hother, hA, hB', hwA, hwB⟩ => by
        refine ⟨fun j hj => (hother j hj).trans (Function.update_of_ne hj _ s₀), ?_, ?_, ?_, ?_⟩
        · rw [hA]; simp [s₁]
        · rw [hB']; simp only [s₁, Function.update_self, List.toFinset_cons]
          ext y; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        · rw [hwA]; simp [s₁]
        · rw [hwB]; simp [s₁]) (fun _ _ => le_rfl)

theorem costHoare_insertListA {ι : Type} [DecidableEq ι] {c : Fin r × Fin n → ℝ}
    (bcpCharge : ι → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) (idx : ι) (wA : Fin r → ℝ) :
    ∀ (xs : List (Fin r)) (s₀ : ι → BcpState r n),
      (multiBcpSpec ι c).CostHoare (multiBcpCharge bcpCharge) (· = s₀) (insertListA idx wA xs)
        (fun _ s =>
          (∀ j, j ≠ idx → s j = s₀ j) ∧
          (s idx).activeA = (s₀ idx).activeA ∪ xs.toFinset ∧
          (s idx).activeB = (s₀ idx).activeB ∧
          (∀ a, (s idx).weightA a = if a ∈ xs then wA a else (s₀ idx).weightA a) ∧
          (s idx).weightB = (s₀ idx).weightB)
        (fun _ => B * xs.length)
  | [], s₀ => StateTransitionSpec.CostHoare.pure () fun s hs => by
      subst hs; exact ⟨fun _ _ => rfl, by simp, rfl, fun _ => by simp, rfl⟩
  | a :: rest, s₀ => by
    unfold insertListA
    let s₁ := Function.update s₀ idx
      ⟨insert a (s₀ idx).activeA, (s₀ idx).activeB,
        Function.update (s₀ idx).weightA a (wA a), (s₀ idx).weightB⟩
    have h1 := costHoare_bcpCall (c := c) bcpCharge hB idx (BcpOp.insertA a (wA a))
      (pre := fun s => s = s₀) (post := fun _ s => s = s₁) fun s hs => by
        subst hs; simp [s₁]
    have h2 := costHoare_insertListA (c := c) bcpCharge hB idx wA rest s₁
    exact (h1.bind (fun _ => h2) fun _ _ _ _ _ => by
      simp only [List.length_cons]; ring_nf; omega).consequence (fun _ h => h)
      (fun _ s ⟨hother, hA, hB', hwA, hwB⟩ => by
        refine ⟨fun j hj => (hother j hj).trans (Function.update_of_ne hj _ s₀), ?_, ?_, ?_, ?_⟩
        · rw [hA]; simp only [s₁, Function.update_self, List.toFinset_cons]
          ext x; simp [Finset.mem_union, Finset.mem_insert]
        · rw [hB']; simp [s₁]
        · intro x
          rw [hwA x]
          by_cases hxr : x ∈ rest
          · simp [hxr]
          · by_cases hxa : x = a
            · subst hxa; simp [s₁, hxr]
            · simp [s₁, hxr, hxa]
        · rw [hwB]; simp [s₁]) (fun _ _ => le_rfl)

theorem costHoare_insertListB {ι : Type} [DecidableEq ι] {c : Fin r × Fin n → ℝ}
    (bcpCharge : ι → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) (idx : ι) (wB : Fin n → ℝ) :
    ∀ (ys : List (Fin n)) (s₀ : ι → BcpState r n),
      (multiBcpSpec ι c).CostHoare (multiBcpCharge bcpCharge) (· = s₀) (insertListB idx wB ys)
        (fun _ s =>
          (∀ j, j ≠ idx → s j = s₀ j) ∧
          (s idx).activeA = (s₀ idx).activeA ∧
          (s idx).activeB = (s₀ idx).activeB ∪ ys.toFinset ∧
          (s idx).weightA = (s₀ idx).weightA ∧
          (∀ b, (s idx).weightB b = if b ∈ ys then wB b else (s₀ idx).weightB b))
        (fun _ => B * ys.length)
  | [], s₀ => StateTransitionSpec.CostHoare.pure () fun s hs => by
      subst hs; exact ⟨fun _ _ => rfl, rfl, by simp, rfl, fun _ => by simp⟩
  | b :: rest, s₀ => by
    unfold insertListB
    let s₁ := Function.update s₀ idx
      ⟨(s₀ idx).activeA, insert b (s₀ idx).activeB,
        (s₀ idx).weightA, Function.update (s₀ idx).weightB b (wB b)⟩
    have h1 := costHoare_bcpCall (c := c) bcpCharge hB idx (BcpOp.insertB b (wB b))
      (pre := fun s => s = s₀) (post := fun _ s => s = s₁) fun s hs => by
        subst hs; simp [s₁]
    have h2 := costHoare_insertListB (c := c) bcpCharge hB idx wB rest s₁
    exact (h1.bind (fun _ => h2) fun _ _ _ _ _ => by
      simp only [List.length_cons]; ring_nf; omega).consequence (fun _ h => h)
      (fun _ s ⟨hother, hA, hB', hwA, hwB⟩ => by
        refine ⟨fun j hj => (hother j hj).trans (Function.update_of_ne hj _ s₀), ?_, ?_, ?_, ?_⟩
        · rw [hA]; simp [s₁]
        · rw [hB']; simp only [s₁, Function.update_self, List.toFinset_cons]
          ext y; simp [Finset.mem_union, Finset.mem_insert]
        · rw [hwA]; simp [s₁]
        · intro y
          rw [hwB y]
          by_cases hyr : y ∈ rest
          · simp [hyr]
          · by_cases hyb : y = b
            · subst hyb; simp [s₁, hyr]
            · simp [s₁, hyr, hyb]) (fun _ _ => le_rfl)

/-- Clear all 4 BCP instances back to empty active sets in `4 * (r + n)` BCP operations. -/
noncomputable def clearRefineBcp (c : Fin r × Fin n → ℝ) :
    (multiBcpSpec (Fin 4) c).Client Unit := do
  let _ ← (do deleteListA (0 : Fin 4) (List.finRange r); deleteListB (0 : Fin 4) (List.finRange n))
  let _ ← (do deleteListA (1 : Fin 4) (List.finRange r); deleteListB (1 : Fin 4) (List.finRange n))
  let _ ← (do deleteListA (2 : Fin 4) (List.finRange r); deleteListB (2 : Fin 4) (List.finRange n))
  (do deleteListA (3 : Fin 4) (List.finRange r); deleteListB (3 : Fin 4) (List.finRange n))

/-- Initialize all 4 BCP instances from empty active sets to `RefineBcpAligned k f π` in at most
`4 * (r + n)` BCP operations (`main.tex:1118-1122`). -/
noncomputable def initRefineBcp (c : Fin r × Fin n → ℝ) (k : ℕ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) : (multiBcpSpec (Fin 4) c).Client Unit := do
  let xsExc := (List.finRange r).filter fun a => decide (a ∈ excA k f)
  let xsDead := (List.finRange r).filter fun a => decide (a ∈ deadA k f)
  let ysAlive := (List.finRange n).filter fun b => decide (b ∈ aliveB k f \ excB k f)
  let ysDead := (List.finRange n).filter fun b => decide (b ∈ deadB k f)
  let _ ← (do insertListA (0 : Fin 4) (fun a => π (.left a)) xsExc
              insertListB (0 : Fin 4) (fun b => π (.right b)) ysAlive)
  let _ ← (do insertListA (1 : Fin 4) (fun _ => 0) xsDead
              insertListB (1 : Fin 4) (fun b => π (.right b)) ysAlive)
  let _ ← (do insertListA (2 : Fin 4) (fun a => π (.left a)) xsExc
              insertListB (2 : Fin 4) (fun _ => 0) ysDead)
  (do insertListA (3 : Fin 4) (fun _ => 0) xsDead
      insertListB (3 : Fin 4) (fun _ => 0) ysDead)

private theorem clearOneBcp_costHoare {c : Fin r × Fin n → ℝ}
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) (idx : Fin 4)
    (P : (Fin 4 → BcpState r n) → Prop)
    (hP : ∀ s s', (∀ j, j ≠ idx → s' j = s j) → P s → P s') :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) P
      (do deleteListA idx (List.finRange r); deleteListB idx (List.finRange n))
      (fun _ s => P s ∧ (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
      (fun _ => B * (r + n)) := by
  rw [StateTransitionSpec.costHoare_iff_ofFn]
  have hall : ∀ s₀, P s₀ →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
        (do deleteListA idx (List.finRange r); deleteListB idx (List.finRange n))
        (fun _ s => P s ∧ (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
        (fun _ => B * (r + n)) := by
    intro s₀ hP0
    have h1 := costHoare_deleteListA (c := c) bcpCharge hB idx (List.finRange r) s₀
    have hfinA : (List.finRange r).toFinset = Finset.univ := by ext x; simp
    have hfinB : (List.finRange n).toFinset = Finset.univ := by ext y; simp
    refine (h1.bind (next := fun _ _ => B * n) (fun _ => ?_) (fun _ _ _ _ _ => by
      simp only [List.length_finRange]; ring_nf; omega))
    -- Lift `deleteListB` over any intermediate state satisfying `h1`'s postcondition
    rw [StateTransitionSpec.costHoare_iff_ofFn]
    refine ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₁ hs₁ => ?_, fun s₁ hs₁ => ?_⟩
    · have h2 := costHoare_deleteListB (c := c) bcpCharge hB idx (List.finRange n) s₁
      have hh2 := ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
        ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp h2).1) s₁ rfl
      refine ⟨hh2.1, ?_⟩
      rcases hs₁ with ⟨ho1, hA1, _, _, _⟩
      rcases hh2.2 with ⟨ho2, hA2, hB2, _, _⟩
      refine ⟨hP s₀ _ (fun j hj => (ho2 j hj).trans (ho1 j hj)) hP0, ?_, ?_⟩
      · rw [hA2, hA1, hfinA, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)]
      · rw [hB2, hfinB, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)]
    · have h2 := costHoare_deleteListB (c := c) bcpCharge hB idx (List.finRange n) s₁
      simpa [List.length_finRange] using
        ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp h2).2 s₁ rfl
  refine ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₀ hP0 =>
    ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
      ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hall s₀ hP0)).1) s₀ rfl,
    fun s₀ hP0 => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hall s₀ hP0)).2 s₀ rfl⟩

theorem costHoare_clearRefineBcp {c : Fin r × Fin n → ℝ}
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (fun _ => True)
      (clearRefineBcp c)
      (fun _ s => ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
      (fun _ => 4 * B * (r + n)) := by
  unfold clearRefineBcp
  have h0 := clearOneBcp_costHoare (c := c) bcpCharge hB 0 (fun _ => True) (fun _ _ _ h => h)
  have h1 := clearOneBcp_costHoare (c := c) bcpCharge hB 1
    (fun s => (s 0).activeA = ∅ ∧ (s 0).activeB = ∅)
    (fun s s' h h0 => by rw [h 0 (by decide)]; exact h0)
  have h2 := clearOneBcp_costHoare (c := c) bcpCharge hB 2
    (fun s => ((s 0).activeA = ∅ ∧ (s 0).activeB = ∅) ∧ ((s 1).activeA = ∅ ∧ (s 1).activeB = ∅))
    (fun s s' h hp => by rw [h 0 (by decide), h 1 (by decide)]; exact hp)
  have h3 := clearOneBcp_costHoare (c := c) bcpCharge hB 3
    (fun s => (((s 0).activeA = ∅ ∧ (s 0).activeB = ∅) ∧ ((s 1).activeA = ∅ ∧ (s 1).activeB = ∅)) ∧
      ((s 2).activeA = ∅ ∧ (s 2).activeB = ∅))
    (fun s s' h hp => by rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]; exact hp)
  have h01 := h0.consequence (fun _ h => h) (fun _ _ h => h.2) (fun _ _ => le_rfl)
  have h23 := h2.bind (next := fun _ _ => B * (r + n)) (fun _ => h3)
    (fun _ _ _ _ _ => le_rfl)
  have h123 := h1.bind (next := fun _ _ => B * (r + n) + B * (r + n)) (fun _ => h23)
    (fun _ _ _ _ _ => le_rfl)
  have hstep := h01.bind (next := fun _ _ => B * (r + n) + (B * (r + n) + B * (r + n)))
    (fun _ => h123) (fun _ _ _ _ _ => le_rfl)
  refine hstep.consequence (fun _ h => h) (fun _ s ⟨⟨⟨h0, h1⟩, h2⟩, h3A, h3B⟩ idx => ?_)
    (fun _ _ => by ring_nf; omega)
  fin_cases idx
  · exact h0
  · exact h1
  · exact h2
  · exact ⟨h3A, h3B⟩

private theorem initOneBcp_costHoare {c : Fin r × Fin n → ℝ}
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) (idx : Fin 4)
    (S : Finset (Fin r)) (T : Finset (Fin n)) (wA : Fin r → ℝ) (wB : Fin n → ℝ)
    (P : (Fin 4 → BcpState r n) → Prop)
    (hP : ∀ s s', (∀ j, j ≠ idx → s' j = s j) → P s → P s') :
    let xs := (List.finRange r).filter fun a => decide (a ∈ S)
    let ys := (List.finRange n).filter fun b => decide (b ∈ T)
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (fun s => P s ∧ (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
      (do insertListA idx wA xs; insertListB idx wB ys)
      (fun _ s => P s ∧ (s idx).activeA = S ∧ (s idx).activeB = T ∧
        (∀ a ∈ S, (s idx).weightA a = wA a) ∧ (∀ b ∈ T, (s idx).weightB b = wB b))
      (fun _ => B * (r + n)) := by
  dsimp only
  set xs := (List.finRange r).filter fun a => decide (a ∈ S)
  set ys := (List.finRange n).filter fun b => decide (b ∈ T)
  have hxs_set : xs.toFinset = S := by ext a; simp [xs]
  have hys_set : ys.toFinset = T := by ext b; simp [ys]
  have hxs_len : xs.length ≤ r := (List.length_filter_le _ _).trans (by simp)
  have hys_len : ys.length ≤ n := (List.length_filter_le _ _).trans (by simp)
  have hxs_mem : ∀ a, a ∈ xs ↔ a ∈ S := fun a => by simp [xs]
  have hys_mem : ∀ b, b ∈ ys ↔ b ∈ T := fun b => by simp [ys]
  rw [StateTransitionSpec.costHoare_iff_ofFn]
  have hall : ∀ s₀, (P s₀ ∧ (s₀ idx).activeA = ∅ ∧ (s₀ idx).activeB = ∅) →
      (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
        (do insertListA idx wA xs; insertListB idx wB ys)
        (fun _ s => P s ∧ (s idx).activeA = S ∧ (s idx).activeB = T ∧
          (∀ a ∈ S, (s idx).weightA a = wA a) ∧ (∀ b ∈ T, (s idx).weightB b = wB b))
        (fun _ => B * (r + n)) := by
    intro s₀ ⟨hP0, hA0, hB0⟩
    have h1 := costHoare_insertListA (c := c) bcpCharge hB idx wA xs s₀
    refine h1.bind (next := fun _ _ => B * ys.length) (fun _ => ?_) (fun _ _ _ _ _ => by
      have hle1 : B * xs.length ≤ B * r := Nat.mul_le_mul_left B hxs_len
      have hle2 : B * ys.length ≤ B * n := Nat.mul_le_mul_left B hys_len
      have heq : B * (r + n) = B * r + B * n := by ring
      omega)
    rw [StateTransitionSpec.costHoare_iff_ofFn]
    refine ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₁ hs₁ => ?_, fun s₁ _ => ?_⟩
    · have h2 := costHoare_insertListB (c := c) bcpCharge hB idx wB ys s₁
      have hh2 := ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
        ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp h2).1) s₁ rfl
      refine ⟨hh2.1, ?_⟩
      rcases hs₁ with ⟨ho1, hA1, hB1, hwA1, _⟩
      rcases hh2.2 with ⟨ho2, hA2, hB2, hwA2, hwB2⟩
      refine ⟨hP s₀ _ (fun j hj => (ho2 j hj).trans (ho1 j hj)) hP0, ?_, ?_, ?_, ?_⟩
      · rw [hA2, hA1, hA0, Finset.empty_union, hxs_set]
      · rw [hB2, hB1, hB0, Finset.empty_union, hys_set]
      · intro a ha; rw [hwA2, hwA1 a]; simp [(hxs_mem a).mpr ha]
      · intro b hb; rw [hwB2 b]; simp [(hys_mem b).mpr hb]
    · have h2 := costHoare_insertListB (c := c) bcpCharge hB idx wB ys s₁
      exact ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp h2).2 s₁ rfl
  refine ⟨(StateTransitionSpec.hoare_iff_ofFn _ _ _).mpr fun s₀ h =>
    ((StateTransitionSpec.hoare_iff_ofFn _ _ _).mp
      ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hall s₀ h)).1) s₀ rfl,
    fun s₀ h => ((StateTransitionSpec.costHoare_iff_ofFn _ _ _ _ _).mp (hall s₀ h)).2 s₀ rfl⟩

theorem costHoare_initRefineBcp {c : Fin r × Fin n → ℝ} (k : ℕ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ)
    (bcpCharge : Fin 4 → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    (multiBcpSpec (Fin 4) c).CostHoare (multiBcpCharge bcpCharge)
      (fun s => ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
      (initRefineBcp c k f π)
      (fun _ s => RefineBcpAligned k f π s)
      (fun _ => 4 * B * (r + n)) := by
  unfold initRefineBcp
  let Q0 (s : Fin 4 → BcpState r n) : Prop :=
    (s 0).activeA = excA k f ∧ (s 0).activeB = aliveB k f \ excB k f ∧
    (∀ a ∈ excA k f, (s 0).weightA a = π (.left a)) ∧
    (∀ b ∈ aliveB k f \ excB k f, (s 0).weightB b = π (.right b))
  let Q1 (s : Fin 4 → BcpState r n) : Prop :=
    (s 1).activeA = deadA k f ∧ (s 1).activeB = aliveB k f \ excB k f ∧
    (∀ a ∈ deadA k f, (s 1).weightA a = 0) ∧
    (∀ b ∈ aliveB k f \ excB k f, (s 1).weightB b = π (.right b))
  let Q2 (s : Fin 4 → BcpState r n) : Prop :=
    (s 2).activeA = excA k f ∧ (s 2).activeB = deadB k f ∧
    (∀ a ∈ excA k f, (s 2).weightA a = π (.left a)) ∧
    (∀ b ∈ deadB k f, (s 2).weightB b = 0)
  let R1 (s : Fin 4 → BcpState r n) : Prop :=
    ∀ idx : Fin 4, idx ≠ 0 → (s idx).activeA = ∅ ∧ (s idx).activeB = ∅
  let R2 (s : Fin 4 → BcpState r n) : Prop :=
    Q0 s ∧ ∀ idx : Fin 4, idx ≠ 0 → idx ≠ 1 → (s idx).activeA = ∅ ∧ (s idx).activeB = ∅
  let R3 (s : Fin 4 → BcpState r n) : Prop :=
    Q0 s ∧ Q1 s ∧ (s 3).activeA = ∅ ∧ (s 3).activeB = ∅
  let R4 (s : Fin 4 → BcpState r n) : Prop := Q0 s ∧ Q1 s ∧ Q2 s
  have h0 := initOneBcp_costHoare (c := c) bcpCharge hB 0 (excA k f) (aliveB k f \ excB k f)
    (fun a => π (.left a)) (fun b => π (.right b)) R1
    (fun s s' h hR idx hne => by rw [h idx hne]; exact hR idx hne)
  have h1 := initOneBcp_costHoare (c := c) bcpCharge hB 1 (deadA k f) (aliveB k f \ excB k f)
    (fun _ => 0) (fun b => π (.right b)) R2
    (fun s s' h ⟨hq0, hrem⟩ => ⟨by simpa [Q0, h 0 (by decide)] using hq0,
      fun idx h0 h1 => by rw [h idx h1]; exact hrem idx h0 h1⟩)
  have h2 := initOneBcp_costHoare (c := c) bcpCharge hB 2 (excA k f) (deadB k f)
    (fun a => π (.left a)) (fun _ => 0) R3
    (fun s s' h ⟨hq0, hq1, h3⟩ => ⟨by simpa [Q0, h 0 (by decide)] using hq0,
      by simpa [Q1, h 1 (by decide)] using hq1, by rw [h 3 (by decide)]; exact h3⟩)
  have h3 := initOneBcp_costHoare (c := c) bcpCharge hB 3 (deadA k f) (deadB k f)
    (fun _ => 0) (fun _ => 0) R4
    (fun s s' h ⟨hq0, hq1, hq2⟩ => ⟨by simpa [Q0, h 0 (by decide)] using hq0,
      by simpa [Q1, h 1 (by decide)] using hq1, by simpa [Q2, h 2 (by decide)] using hq2⟩)
  have h0' := h0.consequence
    (pre' := fun s => ∀ idx : Fin 4, (s idx).activeA = ∅ ∧ (s idx).activeB = ∅)
    (post' := fun _ s => R2 s ∧ (s 1).activeA = ∅ ∧ (s 1).activeB = ∅)
    (fun s h => ⟨fun idx _ => h idx, h 0⟩)
    (fun _ s ⟨hR, hA, hB', hwA, hwB⟩ =>
      ⟨⟨⟨hA, hB', hwA, hwB⟩, fun idx h0 _ => hR idx h0⟩, hR 1 (by decide)⟩)
    (fun _ _ => le_rfl)
  have h1' := h1.consequence
    (post' := fun _ s => R3 s ∧ (s 2).activeA = ∅ ∧ (s 2).activeB = ∅)
    (fun _ h => h) (fun _ s ⟨⟨hq0, hrem⟩, hA, hB', hwA, hwB⟩ =>
    ⟨⟨hq0, ⟨hA, hB', hwA, hwB⟩, hrem 3 (by decide) (by decide)⟩,
      hrem 2 (by decide) (by decide)⟩) (fun _ _ => le_rfl)
  have h2' := h2.consequence
    (post' := fun _ s => R4 s ∧ (s 3).activeA = ∅ ∧ (s 3).activeB = ∅)
    (fun _ h => h) (fun _ s ⟨⟨hq0, hq1, h3e⟩, hA, hB', hwA, hwB⟩ =>
    ⟨⟨hq0, hq1, ⟨hA, hB', hwA, hwB⟩⟩, h3e⟩) (fun _ _ => le_rfl)
  have h23 := h2'.bind (next := fun _ _ => B * (r + n)) (fun _ => h3)
    (fun _ _ _ _ _ => le_rfl)
  have h123 := h1'.bind (next := fun _ _ => B * (r + n) + B * (r + n)) (fun _ => h23)
    (fun _ _ _ _ _ => le_rfl)
  have hbind := h0'.bind (next := fun _ _ => B * (r + n) + (B * (r + n) + B * (r + n)))
    (fun _ => h123) (fun _ _ _ _ _ => le_rfl)
  exact hbind.consequence (fun _ h => h)
    (fun _ s ⟨⟨⟨h0A, h0B, hw0A, hw0B⟩, ⟨h1A, h1B, hw1A, hw1B⟩, ⟨h2A, h2B, hw2A, hw2B⟩⟩,
      h3A, h3B, hw3A, hw3B⟩ =>
      ⟨h0A, h0B, hw0A, hw0B, h1A, h1B, hw1A, hw1B, h2A, h2B, hw2A, hw2B, h3A, h3B, hw3A, hw3B⟩)
    (fun _ _ => by ring_nf; omega)

/-! ### Alive-Path Cut Lemma & Crossing Candidates -/

/-- Potential shift `Δ = if rc < 0 then 0 else (⌊rc / θ⌋ + 1) * θ` making an arc strictly
admissible (`< 0`) while preserving `θ`-optimality (`≥ -θ`). -/
noncomputable def shiftDelta (θ rc : ℝ) : ℝ :=
  if rc < 0 then 0 else ((Int.floor (rc / θ) + 1 : ℤ) : ℝ) * θ

theorem shiftDelta_nonneg {θ rc : ℝ} (hθ : 0 < θ) : 0 ≤ shiftDelta θ rc := by
  unfold shiftDelta
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hf : (0 : ℤ) ≤ Int.floor (rc / θ) := Int.floor_nonneg.mpr (div_nonneg h (le_of_lt hθ))
    have h1 : (0 : ℝ) ≤ ((Int.floor (rc / θ) + 1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ _)
    exact mul_nonneg h1 (le_of_lt hθ)

theorem sub_shiftDelta_neg {θ rc : ℝ} (hθ : 0 < θ) : rc - shiftDelta θ rc < 0 := by
  unfold shiftDelta
  split_ifs with h
  · linarith
  · have hlt : rc / θ < (Int.floor (rc / θ) : ℝ) + 1 := Int.lt_floor_add_one (rc / θ)
    have hmul : rc < ((Int.floor (rc / θ) : ℝ) + 1) * θ := (div_lt_iff₀ hθ).mp hlt
    push_cast
    linarith

theorem neg_le_sub_shiftDelta {θ rc : ℝ} (hθ : 0 < θ) (hrc : -θ ≤ rc) :
    -θ ≤ rc - shiftDelta θ rc := by
  unfold shiftDelta
  split_ifs with h
  · linarith
  · have hle : (Int.floor (rc / θ) : ℝ) ≤ rc / θ := Int.floor_le (rc / θ)
    have hmul : (Int.floor (rc / θ) : ℝ) * θ ≤ rc := (le_div_iff₀ hθ).mp hle
    push_cast
    linarith

theorem le_shiftDelta_of_nonneg {θ rc : ℝ} (hθ : 0 < θ) (hrc : 0 ≤ rc) :
    θ ≤ shiftDelta θ rc := by
  unfold shiftDelta
  have hnot : ¬rc < 0 := not_lt.mpr hrc
  simp only [hnot, ↓reduceIte]
  have hf : (0 : ℤ) ≤ Int.floor (rc / θ) := Int.floor_nonneg.mpr (div_nonneg hrc (le_of_lt hθ))
  have h1 : (1 : ℝ) ≤ ((Int.floor (rc / θ) + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (1 : ℤ) ≤ _)
  nlinarith

theorem shiftDelta_of_neg {θ rc : ℝ} (h : rc < 0) : shiftDelta θ rc = 0 := by
  simp [shiftDelta, h]

theorem shiftDelta_eq_zero_or_ge {θ rc : ℝ} (hθ : 0 < θ) :
    shiftDelta θ rc = 0 ∨ θ ≤ shiftDelta θ rc := by
  by_cases h : rc < 0
  · exact Or.inl (by simp [shiftDelta, h])
  · exact Or.inr (le_shiftDelta_of_nonneg hθ (not_lt.mp h))

/-- A candidate alive path crossing `fullCut k f X` in `N_f`. -/
inductive CrossingCand (r n : ℕ) : Type
  | direct (e : ResArc r n)
  | deadLeft (a : Fin r) (b : Fin n)
  | deadRight (a : Fin r) (b : Fin n)
  | deadBoth (a : Fin r) (b : Fin n)

/-- Alive destination vertex of a crossing candidate. -/
@[expose] def CrossingCand.dst : CrossingCand r n → NetVertex r n
  | .direct e => e.dst
  | .deadLeft _ b => .right b
  | .deadRight _ _ => .sink
  | .deadBoth _ _ => .sink

@[simp] theorem CrossingCand.dst_direct (e : ResArc r n) :
    (CrossingCand.direct e).dst = e.dst := rfl
@[simp] theorem CrossingCand.dst_deadLeft (a : Fin r) (b : Fin n) :
    (CrossingCand.deadLeft a b).dst = .right b := rfl
@[simp] theorem CrossingCand.dst_deadRight (a : Fin r) (b : Fin n) :
    (CrossingCand.deadRight a b).dst = .sink := rfl
@[simp] theorem CrossingCand.dst_deadBoth (a : Fin r) (b : Fin n) :
    (CrossingCand.deadBoth a b).dst = .sink := rfl

/-- Reduced cost of the single crossing arc of a candidate under `π` (assuming
`DeadPotStrictInv k θ f π`). -/
@[expose] def CrossingCand.rc (c : Fin r × Fin n → ℝ) (θ : ℝ) (π : NetVertex r n → ℝ) :
    CrossingCand r n → ℝ
  | .direct e => e.reducedCost c π
  | .deadLeft a b => c (a, b) - (π .source - θ) + π (.right b)
  | .deadRight a b => c (a, b) - π (.left a) + (π .sink + θ)
  | .deadBoth a b => c (a, b) - (π .source - θ) + (π .sink + θ)

@[simp] theorem CrossingCand.rc_direct (c : Fin r × Fin n → ℝ) (θ : ℝ) (π : NetVertex r n → ℝ)
    (e : ResArc r n) : (CrossingCand.direct e).rc c θ π = e.reducedCost c π := rfl
@[simp] theorem CrossingCand.rc_deadLeft (c : Fin r × Fin n → ℝ) (θ : ℝ) (π : NetVertex r n → ℝ)
    (a : Fin r) (b : Fin n) :
    (CrossingCand.deadLeft a b).rc c θ π = c (a, b) - (π .source - θ) + π (.right b) := rfl
@[simp] theorem CrossingCand.rc_deadRight (c : Fin r × Fin n → ℝ) (θ : ℝ) (π : NetVertex r n → ℝ)
    (a : Fin r) (b : Fin n) :
    (CrossingCand.deadRight a b).rc c θ π = c (a, b) - π (.left a) + (π .sink + θ) := rfl
@[simp] theorem CrossingCand.rc_deadBoth (c : Fin r × Fin n → ℝ) (θ : ℝ) (π : NetVertex r n → ℝ)
    (a : Fin r) (b : Fin n) :
    (CrossingCand.deadBoth a b).rc c θ π = c (a, b) - (π .source - θ) + (π .sink + θ) := rfl

/-- Validity predicate: the candidate represents a genuine residual alive path leaving `X` into
`aliveVerts k f \ X`. -/
@[expose] def CrossingCand.Valid (k : ℕ) (f : IntPseudoflow r n) (X : Finset (NetVertex r n)) :
    CrossingCand r n → Prop
  | .direct e => e.inResidual f ∧ IsAlive k f e.src ∧ IsAlive k f e.dst ∧ e.src ∈ X ∧ e.dst ∉ X
  | .deadLeft a b => .source ∈ X ∧ a ∈ deadA k f ∧ b ∈ aliveB k f ∧ .right b ∉ X
  | .deadRight a b => a ∈ aliveA k f ∧ .left a ∈ X ∧ b ∈ deadB k f ∧ .sink ∉ X
  | .deadBoth a b => .source ∈ X ∧ a ∈ deadA k f ∧ b ∈ deadB k f ∧ .sink ∉ X

theorem CrossingCand.dst_mem_aliveVerts {k : ℕ} {f : IntPseudoflow r n}
    {X : Finset (NetVertex r n)} {cand : CrossingCand r n} (hv : cand.Valid k f X) :
    cand.dst ∈ aliveVerts k f ∧ cand.dst ∉ X := by
  cases cand with
  | direct e => exact ⟨(mem_aliveVerts_iff k f _).mpr hv.2.2.1, hv.2.2.2.2⟩
  | deadLeft a b =>
    exact ⟨(mem_aliveVerts_iff k f _).mpr ((mem_aliveB_iff k f b).mp hv.2.2.1), hv.2.2.2⟩
  | deadRight a b => exact ⟨(mem_aliveVerts_iff k f _).mpr (isAlive_sink k f), hv.2.2.2⟩
  | deadBoth a b => exact ⟨(mem_aliveVerts_iff k f _).mpr (isAlive_sink k f), hv.2.2.2⟩

/-- **Alive-Path Cut Lemma**: whenever `k ≤ r`, `k ≤ n`, `0 < totalExcess k f`, and `X` contains
all excess nodes and no deficit nodes, there exists a residual arc `e ∈ N_f` crossing
`fullCut k f X`, and every such arc corresponds to a valid `CrossingCand` with the exact same
reduced cost under any `DeadPotStrictInv` potential. -/
theorem exists_crossingArc_of_cut {k : ℕ} (hkr : k ≤ r) (hkn : k ≤ n)
    {f : IntPseudoflow r n} (hexc : 0 < totalExcess k f)
    {X : Finset (NetVertex r n)}
    (hX_exc : ∀ v, IsExcess k f v → v ∈ X)
    (hX_def : ∀ v, IsDeficit k f v → v ∉ X) :
    ∃ e : ResArc r n, e.inResidual f ∧ e.src ∈ fullCut k f X ∧ e.dst ∉ fullCut k f X := by
  -- Construct an explicit partial matching `M₀` of size `k` (diagonal pairs `(i, i)`)
  let M₀ : Finset (Fin r × Fin n) :=
    (Finset.range k).attach.image fun ⟨i, hi⟩ =>
      (⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hkr⟩,
       ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hkn⟩)
  have hM₀_pm : IsPartialMatching k M₀ := by
    refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_⟩
    · intro a b₁ b₂ h1 h2
      obtain ⟨⟨i₁, _⟩, _, hEq1⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨i₂, _⟩, _, hEq2⟩ := Finset.mem_image.mp h2
      have h1' := Prod.mk.inj hEq1
      have h2' := Prod.mk.inj hEq2
      have hi : i₁ = i₂ := by
        have := congrArg Fin.val (h1'.1.trans h2'.1.symm)
        simpa using this
      subst hi
      exact h1'.2.symm.trans h2'.2
    · intro a₁ a₂ b h1 h2
      obtain ⟨⟨i₁, _⟩, _, hEq1⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨i₂, _⟩, _, hEq2⟩ := Finset.mem_image.mp h2
      have h1' := Prod.mk.inj hEq1
      have h2' := Prod.mk.inj hEq2
      have hi : i₁ = i₂ := by
        have := congrArg Fin.val (h1'.2.trans h2'.2.symm)
        simpa using this
      subst hi
      exact h1'.1.symm.trans h2'.1
    · rw [Finset.card_image_of_injective]
      · simp
      · intro ⟨i₁, _⟩ ⟨i₂, _⟩ hEq
        exact Subtype.ext (congrArg (fun p : Fin r × Fin n => p.1.1) hEq)
  have hf₀ : IsCirculation k (flowOfMatching M₀) := isCirculation_flowOfMatching hM₀_pm
  have hcut := cut_excess_le_crossing hf₀ (S := fullCut k f X)
    (fun v hv => (mem_fullCut_of_alive (isAlive_of_isExcess hv)).mpr (hX_exc v hv))
    (fun v hv => mt (mem_fullCut_of_alive (isAlive_of_isDeficit hv)).mp (hX_def v hv))
  have hpos : 0 < (Finset.univ.filter fun e : NetArc r n =>
      flowOfMatching M₀ e = true ∧ f e = false ∧
        e.src ∈ fullCut k f X ∧ e.dst ∉ fullCut k f X).card ∨
    0 < (Finset.univ.filter fun e : NetArc r n =>
      f e = true ∧ flowOfMatching M₀ e = false ∧
        e.dst ∈ fullCut k f X ∧ e.src ∉ fullCut k f X).card := by omega
  rcases hpos with h1 | h2
  · obtain ⟨e, he⟩ := Finset.card_pos.mp h1
    obtain ⟨_, hf0, hs, hd⟩ := (Finset.mem_filter.mp he).2
    exact ⟨⟨e, true⟩, by simp [ResArc.inResidual_eq_ite, hf0], hs, hd⟩
  · obtain ⟨e, he⟩ := Finset.card_pos.mp h2
    obtain ⟨hf1, _, hd, hs⟩ := (Finset.mem_filter.mp he).2
    exact ⟨⟨e, false⟩, by simp [ResArc.inResidual_eq_ite, hf1], hd, hs⟩

theorem crossingCand_of_crossingArc {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    (hdead : DeadPotStrictInv k θ f π) {X : Finset (NetVertex r n)}
    {e : ResArc r n} (hres : e.inResidual f)
    (hsrc : e.src ∈ fullCut k f X) (hdst : e.dst ∉ fullCut k f X) :
    ∃ cand : CrossingCand r n, cand.Valid k f X ∧ cand.rc c θ π = e.reducedCost c π := by
  rcases e with ⟨arc, fwd⟩
  by_cases hsA : IsAlive k f (ResArc.mk arc fwd).src
  · by_cases hdA : IsAlive k f (ResArc.mk arc fwd).dst
    · exact ⟨.direct ⟨arc, fwd⟩, ⟨hres, hsA, hdA,
        (mem_fullCut_of_alive hsA).mp hsrc, mt (mem_fullCut_of_alive hdA).mpr hdst⟩, rfl⟩
    · have hdd : IsDead k f (ResArc.mk arc fwd).dst := by simpa [isAlive_iff] using hdA
      cases fwd
      · exfalso
        have hsupp : arc ∈ supp f := mem_supp.mpr (by simpa [ResArc.inResidual_eq_ite] using hres)
        exact (hdd.2.2.2 arc hsupp).1 rfl
      · cases arc with
        | srcToLeft a =>
          have ha : a ∈ deadA k f := (mem_deadA_iff k f a).mpr hdd
          have hsX : .source ∈ X := (mem_fullCut_of_alive (isAlive_source k f)).mp hsrc
          exact (hdst ((mem_fullCut_deadA ha).mpr hsX)).elim
        | rightToSink _ => exact (hdd.2.1 rfl).elim
        | bip a b =>
          have haA : a ∈ aliveA k f := (mem_aliveA_iff k f a).mpr hsA
          have hbD : b ∈ deadB k f := (mem_deadB_iff k f b).mpr hdd
          have haX : .left a ∈ X := (mem_fullCut_of_alive hsA).mp hsrc
          have htX : .sink ∉ X := mt (mem_fullCut_deadB hbD).mpr hdst
          refine ⟨.deadRight a b, ⟨haA, haX, hbD, htX⟩, ?_⟩
          simp [CrossingCand.rc, ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq, hdead.2 b hbD]
  · have hsd : IsDead k f (ResArc.mk arc fwd).src := by simpa [isAlive_iff] using hsA
    cases fwd
    · exfalso
      have hsupp : arc ∈ supp f := mem_supp.mpr (by simpa [ResArc.inResidual_eq_ite] using hres)
      exact (hsd.2.2.2 arc hsupp).2 rfl
    · cases arc with
      | srcToLeft _ => exact (hsd.1 rfl).elim
      | rightToSink b =>
        have hbD : b ∈ deadB k f := (mem_deadB_iff k f b).mpr hsd
        have htX : .sink ∈ X := (mem_fullCut_deadB hbD).mp hsrc
        exact (hdst ((mem_fullCut_of_alive (isAlive_sink k f)).mpr htX)).elim
      | bip a b =>
        have haD : a ∈ deadA k f := (mem_deadA_iff k f a).mpr hsd
        have hsX : .source ∈ X := (mem_fullCut_deadA haD).mp hsrc
        by_cases hbD : b ∈ deadB k f
        · have htX : .sink ∉ X := mt (mem_fullCut_deadB hbD).mpr hdst
          refine ⟨.deadBoth a b, ⟨hsX, haD, hbD, htX⟩, ?_⟩
          simp [CrossingCand.rc, ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
            hdead.1 a haD, hdead.2 b hbD]
        · have hbA : b ∈ aliveB k f :=
            (mem_aliveB_iff k f b).mpr (mt (mem_deadB_iff k f b).mpr hbD)
          have hbX : .right b ∉ X :=
            mt (mem_fullCut_of_alive ((mem_aliveB_iff k f b).mp hbA)).mpr hdst
          refine ⟨.deadLeft a b, ⟨hsX, haD, hbA, hbX⟩, ?_⟩
          simp [CrossingCand.rc, ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq, hdead.1 a haD]

/-! ### 4-BCP Hungarian Search State, Lazy Potential, Step & Rewind -/

/-- State maintained during a single 4-BCP Hungarian search (`main.tex:964-1096`). -/
structure RefineSearchState (r n : ℕ) where
  /-- Set of vertices currently reached by the Hungarian search. -/
  X : Finset (NetVertex r n)
  /-- Stored base dual potentials prior to adding the lazy global shift `δ`. -/
  stored : NetVertex r n → ℝ
  /-- Cumulative lazy dual shift applied to vertices in `X`. -/
  δ : ℝ
  /-- Ordered log of visited `A`-vertices for rewinding. -/
  visitedA : List (Fin r)
  /-- Ordered log of visited `B`-vertices for rewinding. -/
  visitedB : List (Fin n)

/-- True potential represented by `RefineSearchState`: alive vertices in `X` get `+δ`, alive
vertices outside `X` stay at `stored`, and dead vertices track `s - θ` / `t + θ`. -/
@[expose] def RefineSearchState.truePot (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (st : RefineSearchState r n) : NetVertex r n → ℝ :=
  let πs := if .source ∈ st.X then st.stored .source + st.δ else st.stored .source
  let πt := if .sink ∈ st.X then st.stored .sink + st.δ else st.stored .sink
  fun v =>
    match v with
    | .source => πs
    | .sink => πt
    | .left a =>
      if a ∈ deadA k f then πs - θ
      else if .left a ∈ st.X then st.stored (.left a) + st.δ else st.stored (.left a)
    | .right b =>
      if b ∈ deadB k f then πt + θ
      else if .right b ∈ st.X then st.stored (.right b) + st.δ else st.stored (.right b)

theorem RefineSearchState.truePot_source (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (st : RefineSearchState r n) :
    st.truePot k θ f .source =
      if .source ∈ st.X then st.stored .source + st.δ else st.stored .source := rfl

theorem RefineSearchState.truePot_sink (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (st : RefineSearchState r n) :
    st.truePot k θ f .sink =
      if .sink ∈ st.X then st.stored .sink + st.δ else st.stored .sink := rfl

theorem RefineSearchState.truePot_left_eq (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (st : RefineSearchState r n) (a : Fin r) :
    st.truePot k θ f (.left a) =
      if a ∈ deadA k f then st.truePot k θ f .source - θ
      else if .left a ∈ st.X then st.stored (.left a) + st.δ else st.stored (.left a) := rfl

theorem RefineSearchState.truePot_right_eq (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (st : RefineSearchState r n) (b : Fin n) :
    st.truePot k θ f (.right b) =
      if b ∈ deadB k f then st.truePot k θ f .sink + θ
      else if .right b ∈ st.X then st.stored (.right b) + st.δ else st.stored (.right b) := rfl

theorem RefineSearchState.truePot_alive {k : ℕ} {θ : ℝ} {f : IntPseudoflow r n}
    (st : RefineSearchState r n) {v : NetVertex r n} (hv : IsAlive k f v) :
    st.truePot k θ f v = if v ∈ st.X then st.stored v + st.δ else st.stored v := by
  cases v with
  | source => rfl
  | sink => rfl
  | left a =>
    have hnd : a ∉ deadA k f := fun h => hv ((mem_deadA_iff k f a).mp h)
    simp [RefineSearchState.truePot, hnd]
  | right b =>
    have hnd : b ∉ deadB k f := fun h => hv ((mem_deadB_iff k f b).mp h)
    simp [RefineSearchState.truePot, hnd]

theorem RefineSearchState.deadPotStrictInv (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (st : RefineSearchState r n) : DeadPotStrictInv k θ f (st.truePot k θ f) := by
  refine ⟨fun a ha => by simp [RefineSearchState.truePot, ha],
    fun b hb => by simp [RefineSearchState.truePot, hb]⟩

theorem RefineSearchState.truePot_shift (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (st : RefineSearchState r n) (Δ : ℝ) (v : NetVertex r n) :
    ({ st with δ := st.δ + Δ }).truePot k θ f v =
      if v ∈ fullCut k f st.X then st.truePot k θ f v + Δ else st.truePot k θ f v := by
  cases v with
  | source =>
    simp only [RefineSearchState.truePot, mem_fullCut_of_alive (isAlive_source k f)]
    split_ifs <;> ring
  | sink =>
    simp only [RefineSearchState.truePot, mem_fullCut_of_alive (isAlive_sink k f)]
    split_ifs <;> ring
  | left a =>
    by_cases ha : a ∈ deadA k f
    · simp only [RefineSearchState.truePot, ha, ↓reduceIte, mem_fullCut_deadA ha]
      split_ifs <;> ring
    · have haA : IsAlive k f (.left a) := mt (mem_deadA_iff k f a).mpr ha
      simp only [RefineSearchState.truePot, ha, ↓reduceIte, mem_fullCut_of_alive haA]
      split_ifs <;> ring
  | right b =>
    by_cases hb : b ∈ deadB k f
    · simp only [RefineSearchState.truePot, hb, ↓reduceIte, mem_fullCut_deadB hb]
      split_ifs <;> ring
    · have hbA : IsAlive k f (.right b) := mt (mem_deadB_iff k f b).mpr hb
      simp only [RefineSearchState.truePot, hb, ↓reduceIte, mem_fullCut_of_alive hbA]
      split_ifs <;> ring

/-- Alignment of the 4 dynamic BCPs during Hungarian search (`RefineSearchState`). -/
structure RefineSearchBcpAligned (k : ℕ) (f : IntPseudoflow r n) (st : RefineSearchState r n)
    (s : Fin 4 → BcpState r n) : Prop where
  act0A : (s 0).activeA = (aliveA k f).filter (fun a => .left a ∈ st.X)
  act0B : (s 0).activeB = (aliveB k f).filter (fun b => .right b ∉ st.X)
  wt0A : ∀ a ∈ (aliveA k f).filter (fun a => .left a ∈ st.X),
    (s 0).weightA a = st.stored (.left a)
  wt0B : ∀ b ∈ (aliveB k f).filter (fun b => .right b ∉ st.X),
    (s 0).weightB b = st.stored (.right b)
  act1A : (s 1).activeA = deadA k f
  act1B : (s 1).activeB = (aliveB k f).filter (fun b => .right b ∉ st.X)
  wt1A : ∀ a ∈ deadA k f, (s 1).weightA a = 0
  wt1B : ∀ b ∈ (aliveB k f).filter (fun b => .right b ∉ st.X),
    (s 1).weightB b = st.stored (.right b)
  act2A : (s 2).activeA = (aliveA k f).filter (fun a => .left a ∈ st.X)
  act2B : (s 2).activeB = deadB k f
  wt2A : ∀ a ∈ (aliveA k f).filter (fun a => .left a ∈ st.X),
    (s 2).weightA a = st.stored (.left a)
  wt2B : ∀ b ∈ deadB k f, (s 2).weightB b = 0
  act3A : (s 3).activeA = deadA k f
  act3B : (s 3).activeB = deadB k f
  wt3A : ∀ a ∈ deadA k f, (s 3).weightA a = 0
  wt3B : ∀ b ∈ deadB k f, (s 3).weightB b = 0

/-- Search invariant for `refineSearchLoop`. -/
structure RefineSearchInv (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f : IntPseudoflow r n) (π₀ : NetVertex r n → ℝ) (st : RefineSearchState r n) : Prop where
  thetaOpt : IsThetaOptimal c θ f (st.truePot k θ f)
  δ_nonneg : 0 ≤ st.δ
  δ_zero_or_ge : st.δ = 0 ∨ θ ≤ st.δ
  pot_ge : ∀ v, IsAlive k f v → π₀ v ≤ st.truePot k θ f v
  pot_le : ∀ v, IsAlive k f v → st.truePot k θ f v ≤ π₀ v + st.δ
  pot_out_eq : ∀ v, IsAlive k f v → v ∉ st.X → st.truePot k θ f v = π₀ v
  exc_in : ∀ v, IsExcess k f v → v ∈ st.X ∧ st.truePot k θ f v = π₀ v + st.δ
  def_out : ∀ v, IsDeficit k f v → v ∉ st.X
  X_sub : st.X ⊆ aliveVerts k f
  bipClosed : ∀ a b, f (.bip a b) = true → .left a ∈ st.X → .right b ∈ st.X
  reach : ∀ v ∈ st.X, ∃ u, IsExcess k f u ∧ StrictAdmissibleReach c f (st.truePot k θ f) u v
  visA_iff : ∀ a, a ∈ st.visitedA ↔ a ∈ aliveA k f ∧ .left a ∈ st.X ∧ ¬IsExcess k f (.left a)
  visA_nodup : st.visitedA.Nodup
  visB_iff : ∀ b, b ∈ st.visitedB ↔ b ∈ aliveB k f ∧ .right b ∈ st.X ∧ ¬IsExcess k f (.right b)
  visB_nodup : st.visitedB.Nodup


end

end Papers.arxiv_1903_09358
